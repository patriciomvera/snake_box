import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2440622 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (lf 10773132748219717271556) (lf 8707854109071898083468) (lf 132507057823917)) (node (node (lf 385041) (lf 15436636262) (lf 385041) (lf 385041)) (lf 128654538793122) (lf 119311441666201) (lf 16577781975)) (node (lf 86321931657349) (lf 311318) (lf 1843297) (lf 3162383)) (node (lf 990879889489084556) (lf 1026932878448541828) (lf 57731273498697) (lf 3211601))) (node (node (node (lf 2483101701) (lf 131951865233436) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 62127843418129) (lf 62129856897071)) (node (node (lf 1187857) (lf 15033172047) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 1810525) (lf 1144052860663447770)) (node (lf 87421443301523) (lf 67074370535450) (lf 6778806307) (lf 3277083)) (node (lf 14966595743) (lf 360328107062231048) (lf 62129453998121) (lf 3318163))) (node (node (node (lf 1122439) (lf 139649252048936) (lf 1122439) (lf 1122439)) (lf 127004935774371) (lf 6107619411) (lf 9372026984762097385646)) (node (node (lf 1812127763) (lf 16107044948) (lf 1812127763) (lf 1812127763)) (lf 62125695639569) (lf 68725718491165) (lf 69827176546366)) (node (lf 88520954912905) (lf 8523341855) (lf 59930162274341) (lf 3195179)) (node (lf 10625756950164884652048) (lf 8560262142083443769480) (lf 7449976939) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 12080242740) (lf 92918464454789) (lf 92918464454789)) (lf 468400752277356552) (lf 1761367) (lf 1007699)) (node (node (lf 46732801122323) (lf 138553766936676) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 69825498701911) (lf 139654890127584)) (node (lf 87421711769747) (lf 46734412161093) (lf 61029808365607) (lf 3178821)) (node (lf 6644097059) (lf 1053962173398220994) (lf 62129722712165) (lf 15436144742)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 99517145063587) (lf 778319) (lf 139104127590605)) (node (node (lf 647215) (lf 13893173320) (lf 647215) (lf 647215)) (lf 792728653582860428) (lf 1794139) (lf 8389615707)) (node (lf 702645114753925252) (lf 12416622745) (lf 53332555735073) (lf 3293455)) (node (lf 2214846491) (lf 1468229558850879559) (lf 62129454243881) (lf 3195219))) (node (node (node (lf 4630814725) (lf 98967321215016) (lf 4630814725) (lf 4630814725)) (lf 8412526037914533249156) (lf 62128917192721) (lf 69826438291503)) (node (node (lf 3288604689) (lf 15435874383) (lf 3288604689) (lf 3288604689)) (lf 4058562945784431853606) (lf 68725718605909) (lf 68727664902236)) (node (lf 1253401) (lf 4094074909) (lf 13060772241828668530722) (lf 3244321)) (node (lf 14966579351) (lf 119310502125765) (lf 128108608659625) (lf 3260771))) (node (node (node (lf 1122313) (lf 1409103) (lf 1122313) (lf 1122313)) (lf 1035923583015338118) (lf 14698602707) (lf 62129856716849)) (node (node (lf 10134659219) (lf 125358687682646) (lf 10134659219) (lf 10134659219)) (lf 11879702697) (lf 139103053766813) (lf 17114718431)) (node (lf 6789122479188201341064) (lf 1564857) (lf 486445941139210276) (lf 3178801)) (node (lf 10805813401) (lf 876623) (lf 7449960547) (lf 10470088732))) (node (node (node (lf 110511187435657) (lf 123157382692916) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123428) (lf 51682885648406) (lf 2023651)) (node (node (lf 29138736029701) (lf 139653412798566) (lf 29138736029701) (lf 29138736029701)) (lf 3557064724) (lf 69825364418591) (lf 3219847)) (node (lf 119857371898002) (lf 55530236715013) (lf 468430992672604198) (lf 3211591)) (node (lf 12013838499) (lf 7315529805) (lf 62129722662989) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 1827023) (lf 9298240007368016167116)) (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (lf 1062944631225090188) (lf 6376087635) (lf 1040507)) (node (lf 17044108140563) (lf 4228358187) (lf 53332488618016) (lf 3277077)) (node (lf 2080595991) (lf 8486430125394151096454) (lf 7584161893) (lf 3178845))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 56627600613411) (lf 132505178546321) (lf 132507192090855)) (node (node (lf 9731940489) (lf 16912449615) (lf 9731940489) (lf 9731940489)) (lf 12819226795) (lf 68725987057749) (lf 16980599021)) (node (lf 18143619751945) (lf 1423205656064065564) (lf 15772475619) (lf 3227941)) (node (lf 18144022470681) (lf 128106595147913) (lf 132506789388489) (lf 3195245))) (node (node (node (lf 40134925950981) (lf 15033794656) (lf 40134925950981) (lf 40134925950981)) (lf 57727112241189) (lf 51132995624981) (lf 4169459615997977296944)) (node (node (lf 12013723795) (lf 139652339056726) (lf 12013723795) (lf 12013723795)) (lf 132503030833321) (lf 1135030266232520908) (lf 2089213)) (node (lf 7969822190145161576584) (lf 1515681) (lf 1062977070778040484) (lf 3326257)) (node (lf 10805780625) (lf 1679555) (lf 4501501009324950700074) (lf 1597575))) (node (node (node (lf 7379454313395251101828) (lf 138550545711156) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034107016) (lf 9076798002144061571270) (lf 2056403)) (node (lf 46732801187861) (lf 101167217918116) (lf 123710025195735) (lf 3285391)) (node (lf 51131384569877) (lf 11953868503918762827780) (lf 9076870068535266394278) (lf 3342663)) (node (lf 1351717) (lf 7315628109) (lf 13429788193594314408012) (lf 13087473688)))) (node (node (node (node (lf 1597603) (lf 117658213859356) (lf 1597603) (lf 1597603)) (lf 99517145063557) (lf 62127843418185) (lf 62129856929895)) (node (node (lf 1433759) (lf 139651399532616) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 14832853203) (lf 16980599019)) (node (lf 5838675991) (lf 8254890011) (lf 8302034753247350751392) (lf 3326231)) (node (lf 6375596055) (lf 40136939708425) (lf 7047258153) (lf 3211615))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 3154436131) (lf 1728595) (lf 140203773485231)) (node (node (lf 1204243) (lf 14362001492) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 68725987057693) (lf 2089087)) (node (lf 17593863929864) (lf 1040447) (lf 59930162520133) (lf 3227943)) (node (lf 53328528777241) (lf 128107668906121) (lf 1080992019110461608) (lf 3244399))) (node (node (node (lf 40134926082057) (lf 16912842876) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 50583239802900) (lf 16175194321)) (node (node (lf 29138736029715) (lf 138553498501216) (lf 29138736029715) (lf 29138736029715)) (lf 16174686377) (lf 1826911) (lf 16980517089)) (node (lf 6107144219) (lf 1630403) (lf 1062977070777794724) (lf 3277117)) (node (lf 2617548835) (lf 1925327) (lf 15772442795) (lf 1106004))) (node (node (node (lf 112711552966797) (lf 1597524) (lf 112711552966797) (lf 112711552966797)) (lf 1342130966160039970) (lf 9076798002144061472918) (lf 1728691)) (node (lf 83418980840616371454885892) (lf 101167217803412) (lf 140202699612319) (lf 3178761)) (node (lf 88521223348365) (lf 125907571875973) (lf 9076870067985174806694) (lf 3260747)) (node (lf 29139809902597) (lf 13758931085) (lf 139104127639781) (lf 10201235480))))) (node (node (node (node (node (lf 286725) (lf 131951596797976) (lf 286725) (lf 286725)) (lf 10773348921001831055364) (lf 1695823) (lf 139104396091597)) (node (node (lf 647185) (lf 16107724912) (lf 647185) (lf 647185)) (lf 95119232770189) (lf 123709622395033) (lf 2056315)) (node (lf 99516339658901) (lf 4161060886) (lf 53332690051153) (lf 3211535)) (node (lf 990878240020267148) (lf 1630279) (lf 57731273498665) (lf 3244369))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 62128917192777) (lf 69826572574767)) (node (node (lf 2214731785) (lf 15034081376) (lf 2214731785) (lf 2214731785)) (lf 4228243495) (lf 53332555817045) (lf 2072701)) (node (lf 118207768879251) (lf 549473243426537498) (lf 7181492323) (lf 3326235)) (node (lf 10671579287) (lf 468414498119122952) (lf 7047028777) (lf 3342687))) (node (node (node (lf 1237127) (lf 12081004596) (lf 1237127) (lf 1237127)) (lf 127005338443943) (lf 5839151123) (lf 1974385)) (node (node (lf 5570224147) (lf 16912449620) (lf 5570224147) (lf 5570224147)) (lf 1369121227842846736) (lf 105180088500219139439820828) (lf 69827176415294)) (node (lf 119307280490633) (lf 17114325167) (lf 486445941139456068) (lf 3244331)) (node (lf 88521357631641) (lf 8560262142083443753096) (lf 7315742819) (lf 3187075))) (node (node (node (lf 92919001325701) (lf 13893009460) (lf 92919001325701) (lf 92919001325701)) (lf 128105521160357) (lf 52232641470487) (lf 811091)) (node (node (lf 15944596496389) (lf 139653278580836) (lf 15944596496389) (lf 15944596496389)) (lf 33538661720085) (lf 53332690001951) (lf 3162371)) (node (lf 120407194837147) (lf 55530505183301) (lf 61029808136231) (lf 3195205)) (node (lf 441375855776923683) (lf 1679437) (lf 68727060930667) (lf 16107233392)))) (node (node (node (node (lf 1204357) (lf 11544002588) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 909391) (lf 139104127590573)) (node (node (lf 1216014783430770704) (lf 13422461000) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1062946280693907620) (lf 6376104027) (lf 1024123)) (node (lf 810731505810817156) (lf 101716973658265) (lf 53332622934096) (lf 3326223)) (node (lf 2214846487) (lf 1468229559387799623) (lf 7047274569) (lf 3227987))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 101553310987325458780586000) (lf 110620845065368920025317422)) (node (node (lf 5436088337) (lf 15436734566) (lf 5436088337) (lf 5436088337)) (lf 11879702695) (lf 51133398294557) (lf 68727664902204)) (node (lf 18143619768341) (lf 8389107765) (lf 15504023779) (lf 3277089)) (node (lf 14966841503) (lf 110514274869385) (lf 132506789404873) (lf 3309923))) (node (node (node (lf 22541129293829) (lf 1695916) (lf 22541129293829) (lf 22541129293829)) (lf 1384489) (lf 14430134419) (lf 62129722499121)) (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 123709890863261) (lf 17114587327)) (node (lf 7969714099905612644488) (lf 1564849) (lf 130307766132933) (lf 3211569)) (node (lf 123705863938201) (lf 876635) (lf 8255299691) (lf 11275395112))) (node (node (node (lf 110512261177481) (lf 125356405981236) (lf 110512261177481) (lf 110512261177481)) (lf 8560081976655523119240) (lf 47834259308566) (lf 2023635)) (node (node (lf 46730922074117) (lf 138554572243056) (lf 46730922074117) (lf 46730922074117)) (lf 101716973740197) (lf 105784551419033653416149022) (lf 3227907)) (node (lf 1286173) (lf 55531042086981) (lf 495453140528185382) (lf 3227975)) (node (lf 15235063971) (lf 6241755205) (lf 68727060930637) (lf 92369177608216)))) (node (node (node (node (lf 1335431) (lf 10469629980) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 1958095) (lf 9298240007368016167084)) (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (lf 1062946280693858444) (lf 6376087579) (lf 1007723)) (node (lf 1677910035) (lf 4228358171) (lf 15101321437) (lf 3211543)) (node (lf 4228112411) (lf 8486466157489704943750) (lf 62129454227529) (lf 3277149))) (node (node (node (lf 10000375941) (lf 11274977320) (lf 10000375941) (lf 10000375941)) (lf 3154452519) (lf 8855446076609906966728) (lf 140203907735783)) (node (node (lf 14027071633) (lf 16913129596) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 53332555767837) (lf 16980599005)) (node (lf 17593863946260) (lf 1564735) (lf 15504007331) (lf 3309861)) (node (lf 53328528793629) (lf 114912455598217) (lf 132506789388457) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 15302230116) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663433) (lf 46734814781461) (lf 508967238280806448)) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (lf 11879686289) (lf 1008927827197264028) (lf 17114734817)) (node (lf 7969822190145161560200) (lf 1450145) (lf 8707908163813707907236) (lf 3178813)) (node (lf 15100813465) (lf 1794253) (lf 16040960235) (lf 13422878792))) (node (node (node (lf 1155085) (lf 139650057355316) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 8191327264458147414166) (lf 2056371)) (node (lf 46732801122309) (lf 101167217918100) (lf 140202833862871) (lf 3293443)) (node (lf 3394471143134332141588) (lf 11953940561512800755716) (lf 8781695141208057757862) (lf 3162443)) (node (lf 29139809902627) (lf 14027432133) (lf 13429788191944845590604) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 123155772080156) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 44535388905489) (lf 69826572574827)) (node (node (lf 1695903) (lf 688207) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 14832853147) (lf 16980599003)) (node (lf 5838659603) (lf 4228210715) (lf 1859683) (lf 3162395)) (node (lf 6375858207) (lf 44535120453641) (lf 57731139051561) (lf 3244383))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 6912532515) (lf 5839167571) (lf 140203773452463)) (node (node (lf 1543675923) (lf 15033172052) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 68725718556749) (lf 69827243532351)) (node (lf 101715094462613) (lf 8523341871) (lf 59930162520101) (lf 3309863)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 1080992019110232232) (lf 3285391))) (node (node (node (lf 9740061028098951421956) (lf 17047060606) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 468400752277372964) (lf 46734747664404) (lf 16175145137)) (node (node (lf 46730922074131) (lf 139653010145376) (lf 46730922074131) (lf 46730922074131)) (lf 132503030800529) (lf 53332690034775) (lf 2072817)) (node (lf 2080595987) (lf 1728707) (lf 1892455) (lf 3309885)) (node (lf 2885984291) (lf 1794243) (lf 16846250155) (lf 14362402902))) (node (node (node (lf 918820095555379332) (lf 14362894422) (lf 918820095555379332) (lf 918820095555379332)) (lf 96218878664867) (lf 9076798001593970114710) (lf 1126035161941164210)) (node (lf 86321931657363) (lf 4228177943) (lf 140202699579551) (lf 3211529)) (node (lf 121506572181645) (lf 125907840311429) (lf 1908841) (lf 3293515)) (node (lf 55528894308389) (lf 15906611405) (lf 130307900350637) (lf 117657945423896))))) (node (node (node (node (node (lf 286739) (lf 138548666662936) (lf 286739) (lf 286739)) (lf 10773348927598900822020) (lf 663631) (lf 139104396091565)) (node (node (lf 385055) (lf 16913031292) (lf 385055) (lf 385055)) (lf 97318390243469) (lf 123159866687640) (lf 8523849851)) (node (lf 99516071190661) (lf 4161060886) (lf 53332690051105) (lf 3244303)) (node (lf 990879889489035404) (lf 56630687899719) (lf 7584161895) (lf 3293521))) (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 53331750363153) (lf 69826438324327)) (node (node (lf 3288473609) (lf 15301640271) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 68725987057755) (lf 68727732019293)) (node (lf 118208171548823) (lf 67074236170266) (lf 6913024035) (lf 3178785)) (node (lf 12819095707) (lf 468418346611163144) (lf 132506789404901) (lf 3195235))) (node (node (node (lf 1368199) (lf 1597612) (lf 1368199) (lf 1368199)) (lf 783718705347707014) (lf 6107586579) (lf 62129856946257)) (node (node (lf 5570256915) (lf 17046683732) (lf 5570256915) (lf 5570256915)) (lf 1369155862660497424) (lf 105181121531399715726917660) (lf 69826371108926)) (node (lf 119309428007061) (lf 17114325151) (lf 486445941139456036) (lf 3309867)) (node (lf 10805829789) (lf 745549) (lf 8255283307) (lf 3219847))) (node (node (node (lf 110511187370117) (lf 12080283700) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289417) (lf 52232641372183) (lf 8188084306)) (node (node (lf 29139004497941) (lf 131956831289446) (lf 29139004497941) (lf 29139004497941)) (lf 4026966052) (lf 69825498701855) (lf 3187075)) (node (lf 120407060603027) (lf 55531042054213) (lf 495453140528414790) (lf 3227973)) (node (lf 11208532131) (lf 5436448837) (lf 68726792478821) (lf 16912539772)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 1712335) (lf 130307497500845)) (node (node (lf 1187975) (lf 117661166649416) (lf 1187975) (lf 1187975)) (lf 8707655931444491223180) (lf 6241869907) (lf 8523833451)) (node (lf 810733704834072708) (lf 12416524441) (lf 53332622934048) (lf 3178773)) (node (lf 4228128799) (lf 127008023060679) (lf 7047274537) (lf 3277139))) (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (lf 25841275035683) (lf 101553901283135817486237712) (lf 110621361578709332567638062)) (node (node (lf 5436219409) (lf 16107044943) (lf 5436219409) (lf 5436219409)) (lf 16040468655) (lf 68725718605853) (lf 68727664771132)) (node (lf 13745439023113) (lf 8389107741) (lf 15772459235) (lf 3326241)) (node (lf 8191210140627843104918) (lf 128107668906183) (lf 132506789404841) (lf 3342691))) (node (node (node (lf 22541666164741) (lf 1409108) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663461) (lf 14698569875) (lf 508967238281003088)) (node (node (lf 14161191059) (lf 131955757547606) (lf 14161191059) (lf 14161191059)) (lf 11879686313) (lf 139103322218653) (lf 9408965512754617893054)) (node (lf 7969822190145161576596) (lf 12416589985) (lf 128108474179749) (lf 3244337)) (node (lf 10805813393) (lf 1486246157188972620) (lf 7449960491) (lf 1409159))) (node (node (node (lf 110512261243017) (lf 126455917625396) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 51682885550102) (lf 2023603)) (node (node (lf 46732801155093) (lf 139654083887216) (lf 46732801155093) (lf 46732801155093)) (lf 101716973740181) (lf 105785658228184424395685918) (lf 3252619)) (node (lf 33537319477269) (lf 46734412128261) (lf 131407277777095) (lf 3260743)) (node (lf 11476983971) (lf 7315497029) (lf 68726792429645) (lf 11543969816)))) (node (node (node (node (lf 1335443) (lf 13892812828) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 4501428942933745877018) (lf 1007707)) (node (lf 47830433718291) (lf 8254906429) (lf 15101305049) (lf 3227927)) (node (lf 6375596059) (lf 1646665) (lf 62129454227497) (lf 3342685))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 8855446076609906966672) (lf 132507192058031)) (node (node (lf 14027202705) (lf 17046683727) (lf 14027202705) (lf 14027202705)) (lf 12819226791) (lf 68725987057741) (lf 16980484317)) (node (lf 13745371906056) (lf 516143) (lf 15772442787) (lf 3326245)) (node (lf 53328528793625) (lf 128107668906181) (lf 128108474212521) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 15436447846) (lf 40133852274697) (lf 40133852274697)) (lf 57727649128487) (lf 51132995510293) (lf 508967238012370992)) (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686381) (lf 1135030266232520860) (lf 2089201)) (node (lf 1269787) (lf 104465954111648) (lf 1044961022799544484) (lf 3195197)) (node (lf 8264866511433774596240) (lf 1925325) (lf 15906726115) (lf 1105999))) (node (node (node (lf 95118293082253) (lf 13423370312) (lf 95118293082253) (lf 95118293082253)) (lf 3154468899) (lf 9076798002144061571222) (lf 1859795)) (node (lf 83417800140907063963435012) (lf 828761849185206420) (lf 140202699612375) (lf 3326211)) (node (lf 88521223397517) (lf 11953940565911115702276) (lf 9076843046387410583718) (lf 3195211)) (node (lf 55528088969251) (lf 14832738501) (lf 139104396091627) (lf 10201194520)))) (node (node (node (node (lf 1089541) (lf 125354795368476) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 62128917192781) (lf 62129856929839)) (node (node (lf 1695919) (lf 1695828) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 14967070875) (lf 17114816747)) (node (lf 5838725143) (lf 34088887336986) (lf 6913040483) (lf 3195163)) (node (lf 3468267126628559306774) (lf 44535120437257) (lf 7584161865) (lf 3277151))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (lf 6912598055) (lf 6107603027) (lf 8855513644349823500462)) (node (node (lf 1812111379) (lf 15301640276) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 51132995575837) (lf 69826438225983)) (node (lf 119307280507029) (lf 8523341855) (lf 55531981545509) (lf 3326247)) (node (lf 53328528744465) (lf 8560226109437932765320) (lf 1080992018976014504) (lf 3309935))) (node (node (node (lf 9740205143287027277828) (lf 13087703092) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 468396903785332744) (lf 414377900465750036) (lf 8892402629997261095088)) (node (node (lf 29139004465171) (lf 126459138850916) (lf 29139004465171) (lf 29139004465171)) (lf 12148170915) (lf 69825498701915) (lf 2072801)) (node (lf 6107127827) (lf 1859779) (lf 61029942616103) (lf 3326269)) (node (lf 6644080675) (lf 1925315) (lf 9224444023324234498218) (lf 15033491552))) (node (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204361732267) (lf 123709622509769) (lf 17114783975)) (node (lf 99516071190675) (lf 507942) (lf 8265145767599913156766) (lf 3227913)) (node (lf 720662262378037388) (lf 918844288368394372) (lf 62129454243941) (lf 3342667)) (node (lf 55528088969221) (lf 14832738445) (lf 139104127639725) (lf 123155503644696))))) (node (node (node (node (node (lf 141839281831940) (lf 139648178307096) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552483) (lf 647239) (lf 132507057627309)) (node (node (lf 647199) (lf 17047249022) (lf 647199) (lf 647199)) (lf 130303739076749) (lf 123159866572952) (lf 8389615723)) (node (lf 99516339626117) (lf 12416622761) (lf 53332689952801) (lf 3260687)) (node (lf 1302559) (lf 1468220762757857351) (lf 62129454243913) (lf 3342673))) (node (node (node (lf 4630683653) (lf 11544100904) (lf 4630683653) (lf 4630683653)) (lf 8412490009117514285188) (lf 62127843385361) (lf 69826438324271)) (node (node (lf 5435957257) (lf 15302516836) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 53332555816989) (lf 68726792364093)) (node (lf 711652314142883974) (lf 67074370387994) (lf 7181459491) (lf 3211553)) (node (lf 14966579355) (lf 468418346611146760) (lf 128108608659657) (lf 3228003))) (node (node (node (lf 1630343) (lf 13423181896) (lf 1630343) (lf 1630343)) (lf 1035920284480454790) (lf 12470404365078758055954) (lf 62129856946225)) (node (node (lf 369309464572100627) (lf 123159664394326) (lf 369309464572100627) (lf 369309464572100627)) (lf 11879702701) (lf 105181121517887267174711324) (lf 572024230268092478)) (node (lf 119307817394313) (lf 139650795946142) (lf 468429893160960036) (lf 3326251)) (node (lf 10805829785) (lf 876621) (lf 7315742763) (lf 10201653272))) (node (node (node (lf 92919001391241) (lf 117659824472116) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 51682885648454) (lf 2056439)) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 4026966036) (lf 69825364451415) (lf 3195139)) (node (lf 119857371906203) (lf 46734143692805) (lf 495453140528414758) (lf 3342661)) (node (lf 11476967587) (lf 6241787981) (lf 68727060930661) (lf 17046757502)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 1695943) (lf 139104127393965)) (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 1062946280693907596) (lf 6241869851) (lf 8523833435)) (node (lf 1237015) (lf 101716906541208) (lf 53332622835744) (lf 3227925)) (node (lf 6375612447) (lf 7896134315035445444742) (lf 57731273269289) (lf 3342675))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 2751782947) (lf 101553901350691461298487312) (lf 110621361574202983892762670)) (node (node (lf 2951695242168969035784) (lf 16107823216) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11745452199) (lf 53332555767885) (lf 68726725247036)) (node (lf 18143619768329) (lf 68723570810909) (lf 15369789603) (lf 3178789)) (node (lf 1318945) (lf 119310502125705) (lf 128108608430249) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 14362706006) (lf 40133852209157) (lf 40133852209157)) (lf 22542605918217) (lf 51132995625029) (lf 508967238281003056)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 139103053652125) (lf 17114833121)) (node (lf 7969822186296669536392) (lf 1515697) (lf 1062977070778040516) (lf 3309873)) (node (lf 15100813469) (lf 1695949) (lf 7181459499) (lf 12080701492))) (node (node (node (lf 7379382255801213173892) (lf 131953475846196) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123400) (lf 122610110881991) (lf 2056419)) (node (node (lf 46731190509573) (lf 139654889193596) (lf 46731190509573) (lf 46731190509573)) (lf 101716973625493) (lf 105785658223678075989245982) (lf 3260675)) (node (lf 51131384602653) (lf 55531042021381) (lf 9076870068535266394310) (lf 3293511)) (node (lf 8338730055520019054755) (lf 5167947789) (lf 13429734148749317144652) (lf 98966247473176)))) (node (node (node (node (lf 1597587) (lf 10469670940) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 53331750395977) (lf 1957999)) (node (node (lf 1433735) (lf 138551887888456) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 14967087323) (lf 17114833147)) (node (lf 2080579607) (lf 8254890027) (lf 15101206689) (lf 3277079)) (node (lf 4228112407) (lf 44535120453701) (lf 7047258185) (lf 3162463))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 6912548903) (lf 8855446076609906933904) (lf 140203773485287)) (node (node (lf 7674638256168252833928) (lf 17047347326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 53332555702301) (lf 139105000063196)) (node (lf 17593863946248) (lf 516127) (lf 1876069) (lf 3211559)) (node (lf 18143888220177) (lf 119310502109321) (lf 132506789159081) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 16107536496) (lf 40134926016521) (lf 40134926016521)) (lf 57727112241161) (lf 50583239802948) (lf 508966138500743216)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 11879653521) (lf 1135030266232406172) (lf 2089185)) (node (lf 1946378259) (lf 1614019) (lf 1062975421309026468) (lf 3244349)) (node (lf 1335331) (lf 1794255) (lf 16040943787) (lf 1695879))) (node (node (node (lf 95118293049477) (lf 1695939) (lf 95118293049477) (lf 95118293049477)) (lf 7181000739) (lf 9076770979996205891734) (lf 1859763)) (node (lf 83418980732527781374738436) (lf 99517749035156) (lf 122610245099679) (lf 3350935)) (node (lf 121506572230797) (lf 125907840344261) (lf 9076870068535266164902) (lf 3244363)) (node (lf 55528894275619) (lf 15906480325) (lf 132507057873069) (lf 13892780056)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 53331750395921) (lf 69826572574823)) (node (node (lf 927837191354318982) (lf 14362992726) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 9224371956933029675162) (lf 17114816731)) (node (lf 10256777031044749778962) (lf 67074370535466) (lf 7181475939) (lf 3244315)) (node (lf 10805829783) (lf 468418346611163204) (lf 7584161833) (lf 3293535))) (node (node (node (lf 7231862348606289805445) (lf 138549740404776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144907794660253730) (lf 5704933395) (lf 9372026984762365821102)) (node (node (lf 5570207763) (lf 15435874388) (lf 5570207763) (lf 5570207763)) (lf 62125695688745) (lf 68725718556701) (lf 69827176546398)) (node (lf 119307817394327) (lf 8523341871) (lf 59930430971973) (lf 3162411)) (node (lf 10625473221738958618640) (lf 8560262138234951729288) (lf 1925227) (lf 3342703))) (node (node (node (lf 9740205152083120300036) (lf 109963242962996) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 468400752277372936) (lf 50583239688212) (lf 1007715)) (node (node (lf 46731190509587) (lf 131956697071716) (lf 46731190509587) (lf 46731190509587)) (lf 12148170899) (lf 53332690034719) (lf 1974497)) (node (lf 10404368998033204142098) (lf 1613893) (lf 61029808365639) (lf 3350935)) (node (lf 2886000675) (lf 1925339) (lf 1941613) (lf 15301927012))) (node (node (node (lf 253969) (lf 15302418532) (lf 253969) (lf 253969)) (lf 129204227498147) (lf 123709622509721) (lf 17114783959)) (node (lf 99516339626131) (lf 507926) (lf 9371954918371161129118) (lf 3326217)) (node (lf 990879889489084564) (lf 1026930679425286276) (lf 7047274597) (lf 3178833)) (node (lf 55528894275589) (lf 15906480269) (lf 139104396091621) (lf 125354526933016))))))
set_option maxRecDepth 524288 in
private def p2440622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbda4f4c3f90aad23de2ab86ed8442216a32dc0e713ad098e2cb82628cb3108c288426394220d941318697108202d444388b713160f8c45a86830ce60bdc06b89eb08b6117c0fa81fd0cc610f421f89b7000e1bac3768777079a17841bfc6db11d9098e1b28537072a02d434b8887116e262c1f188b50d3207c432d89710a92209447485df11ee098c42d821f00f20dfc200426384c60d943378667082a27a41cf8659070615ba508c0b50d2e2844506c21310b51dce33982f084c70d941ca82628cb727ac2a380ef01be198c28f8521000e115c37584ab0dda17c63bb83cc84c7196c34b857b0a6e02d444388b713160f8c45a86a30ce60bcc17b81f104c616f432185470a92198c28f84570db2236c25183cd0be21dca32dc57b01ae283432d8a11816a19cc507c30705e1196e06b86970af614dc44388b7131616f43018a0f10b6196c36c829311b601e44a78824941f035c506c1f113d5282e21d8456941314742a14a078a0a04ca2c9c3650b2615224eac0cf13a927ee07889ed896627624f5c5470cc6116a4f3c36512c927661b2845e93af06e409f494b86be117a09fc059027102d634b8873110e22dc4c586990cde27ec47b80b513da275c0f8813f1296238a4ebc2e901ae276209fc1f103f6216c4208079059a0a4a09ec66f0b6a154205ac697110e22dc4fd887313ce23443f380b5072227b409e40b58d2e221c45b898b13d61a5c44c887313f6279c4688887116e1a6447b86db11da16744c5866f0dba236c21189e9027a0e0c1cf835f06ca238c2ab80b503e2114c174413d8d2e226444388b70d3223dc36d88ed0dba236c2118873027a071409f84d91352143c0bf89d7140b035c501c1f105d104fe338866708e211ec0928486827b1a6c34b86710cce13fc238847b090e04f409f812302d205fa4f4c697116e1a64337866713d20e7c1c185750ade0adc31f49e98cde0d7c1b289e8940316a42a849ff80f206124fec0ed08b502d645b885b00f202d4200835f0a9a116c14980d706a6061205ac437012202d40f349fb8d2e27ec43949e78d2e279c4fdc82513f30ca448149e78d621a5c4fc80d708761a0c337866505d225940f8835f13cd27e635986b10d2e221c45b898b10b601e40c2835303920a4c40389f783e227d607682e893e70a440aa8273064927c619989ef857a0d524ecc0ed100e07244ec818493db1a5c44388b7131627ae307885a93d3153c47149e78a7a155c47149d7910e21cc0d780d70fce279c403810101f6231400d885b110e22dc36d88ed13ae1b7446d898b0cde199c03c8291052607b415e82cd10820ba40fd88e30aa2155c1af837708be22642dd85091399279e4438699116e23dc4c5812910b601e414881810526032c1638281001a042a4f2c75306611de63c986f1879a1bc43bc49d78cde15ec2c889d693c7216c4f0c0790525277e0898117000e1b9c374870301162776119833505f9276e15781ed0501276603c885a93af154447149d5834605a24e9c059026927461bc8554939f197c2a249cd8caa0e7c30b83830af1272e2d08423074927262958681071a169c2ba49c78b5209a24e2c583046e096a4e1c2370b1e09724e0c5e70d5526fe00380f70dc61f0c38649bd89e2112423849bb8596027a4dcc66d01a91b963728773079926de332844f0a8526d628e854493671f1437349b1872616bc1c749af8d0a1aaa4d6c38d12ee19d42ba49ab8b8217242a149a9834e127427f49a7887611a24d2c3a3014e0e7a4d1c0ed05cd2686348831e93230b344c8499f86720bfa4b9c30712e5267630f864c933719bc35b4999871a11ea4cbc52f0aa126563ba83cc9327173c1934991840e099a4c7c4b108bd1bde37b877c931b1384361498b8d321a6c1f0498986860d1404f498784de07941384985896214424c1c52b0a9d260610682f692ff08844bec60b0aa125ee10682f092f3084c16882708edb1eec3b64977871a1a0423b49758d161ab24b9c2cd042609c24b8c51d0afe151a4b7c01b12db0d5c1ac83be92d70a2414583ff00f525a6164809e92cf082417843f385ba0bc21c0c3c1077e0fcc1c049658876116a4b1c67f08e92586389871d8f8a1c724afc2df12bb03f4179495b859a084c183826692b30b3416c885692af09e43a0873692ab10e422d4953859a254610b85b504d5253e259845e8e831f143a0494d861a0b34133494b86ee155a4a4c21310a521e643c801a928f1f6444e809e928b16d4185821b04d9250e33b855492830ce4361493f8c42186449ec08b079a1c0c3e287749277055419049398a5616a42b849378346033c09349358a5615c2499c2370acd24c62ef86aa925f12fc356492d820605fa495c049026d24a6045805f0e021f0c37c492789421aa2492c7710e17022c37b870a924712e4286492183da092248fc35f08b5247630082210aa1246e0fd82e483cf0a4c14781e70501246608182f2922f01d414945f18dca1ebc2f84915800e022c37387c50e05244e00389118dda1baa487c44908f5243608782fe92171164484c0d705ed241e00383cd0dd61f043bb49058d161aaa481c0f105cd240638087c30e9123fe10982f091fb0d9422b43dd87ba006a47dc23705f923e608c846a91ef132426783e091eb08f43108566896f107425b851091e723c446e858511bd23c62c8857f11c9) (ReplayFast.packedGroup 6 0x10d620684348867103421941278086049a490c2af124118f6209863c848b01141224249808a092227fc41109fd18fe209863e8c83104c32044fd882213f21c9c35907250e3e1ac838e848f0114123439186b20e424d4c411135124de02189368dd72b243754b0d8c3e2c2e28e8566920728ac35646eb8656240c40986ea96130cbc25f8a6e960f1a041c6856e960b10ec08c846894630e345184b038b821afa383c707011526ce08f800713661c4a580c68514ce1b0417e82ff11f613842e08233023e18ac38c875f0f7d2bfe55087f695fb00a412e4afb887e199257cc11906012bde23d8af58cd2155a373c6e7000d2bce19582e480c301841334af18bbe2b62577c68515b12bb61b283a295d7187c3604ad180ce2642564cad10dae2b22572c23704b92b260b58ae506722b22574c61f12652b9e19589ae95cb22d437543c38b720f0a571c5990b3e237a570c64d0cae186c160893c8eef0f3429487770f821e9a56fc27f05152b762ef8ad495b713643664ad989621aa249dc93b02fd2b5e1b2839e95ab1a2c19586aa95a70d942a44ad182d6296c45086ea8def08fc1e686f70e792b3e06b8a2493e71a2c566418193e60602566c4b10d592a161958a8514dd2b1e19782e68dc7001c10186e30f861cba542c4bb09520cac17380f301c21144195868b0cca1aac17281dd0b86241a3bec4b1150a28b2375c32b0d160b9c4ba84510cca289407080f306560b940ee80070dd61f0438f86f50ebe1df434584a909762b1c1e683370b9e057c19247ad800e14a437a875f0f592b2e19c8a66959325d42548ac786561a2c17f831f0642289417281db01820644079891182be001c488871e8eeb0f3431587750f8a1eda562c32f0d592b0e4ea814c958301b40a94abf8d0a1aa255ec5e70d512aee3f581fb0ffd2ae60318148956f18042ac4ab58656246a559c43b087e047a558c559155216ea557ca8108ad135e34084d6955b14bc2ab4aa5954a022a1cbc50b072e119a555c7db09b211ca554c52b0d0215e2553c08b037e2a9638087c30e492a8e30082170ab12a860768a24953f0244047834688f308dc30f856a88e711cc3358478953b1a041c6847895371b943b04a99821e01240a54a97845608dc4e488548e0f1eec3834a9588520b0432a4a938bbe1aa2548c1fb10a52a1e543845e951f0fec2684a8d81da1162545c0ed0dd92a260878300950f0d7c2ac4a858cc21aa2541c5390cc92a0633184530a8d29fe197890294fb177c2ac4a7b894225d22a9c2170a56154a53cc499092e11c253bc7cb0b461f4a4b4c0f10dd90b5e16b896894eb1ab4539c66108ad29c621d846a926b108c32b44d78b4a24d226ac4d707a61352537c6850d5929b6087847494a314ac5284a6b821e136423a4a698882136c2334a678d0a1b0a532c7c30dc6001a3b2c7c10ec9298e14b82fc94c30cbc3574a5f823204d252ec06d04dd296e258897494b3044c09a46fd8f821bf252bc6af0d520b8c4e74a558962294e34586a894a319f4319856e949f11dc23c844909fd29363458a4b89721ab2524c30705f1291e3be83cc948b03941734a4383f616541304a418bbe1ada51fc0e5142928f621283a4875f11d41d7847a947721cc4bac32b12e928e633a8578946f21cc07688c4946b03b409c4a3386ca116a518c06d077d28be2918525120d28b625884589457198422c4a29822e044c48a4a2783f60ba2512c32b05cd28261b28a0894470164510c423074d287e22f86a906be177c2ab4a1d82320bfa50dc2d3058e027a50cc4650749240616189010115285e0dc8510942b0ca417347038e06022a506c51d0ac9278e34b80b51189262e03c82908d63022c3bf87c30e010c6e30789e082e708ac17e40b58d2e02d4339817310820c1c50682f086230ad41a34263896611620b9c0b50d2e098c4718599110e22dc4c583e3116a1a0c339831105ee0bc406b8309100e05cc18d81fd10b61ac40fa88250dd206e447bc6dd11b51ba609c813300a6277a358c60f069e278218dc2610dd2096a0b9c0b50d2e098c471867306220bc4184880705ee035c44388b7131622d415e86dd11b605cc41286b113c505ce0dc894f02720dbc12c8172862302d434b826311c616640f888f7142e0bbc50a417381ce06e425981390266116412980a513be198c17e81e306220c6c0b94a158d2e02d4184880704c6238c2cc8887116e262c35986db0dba0d4447688db10b628544ff8824942b06e40738a14942f02d434b826311c6166447b81f10fce221c33982f301ae00e436d86dd11da236c42d897b003603fc07e8825100e06e450ac4b30a22116432586630a8923de0f8869704c6238c05a8887116e262c1f187e70d0619cc130825b0dd20bcc01c8a1501fa23da50ac69704c6238c0f880b50ce61a0c44388b713160f8c130825b0dd20bcc06b86dd11b627ac1b7880700a600e406b87e7110e22d411789df026606e441280ff11ef006c106885a8dd322d41848807046608bc029804d13be0bfc19b808b0e061ba43738775000e036c21f80c702ba199428f83cc8ddb10ec22c4263816a1a5c1318899110e22dc4c5866f0c120ddc47b42638d2e221c45b898b04c6238c30480b50db61b7447688db0b3a108c3768a13108219cc337855705e20d7c18483a700b2201a509c673141f086c5074a118442)) (q (ReplayFast.packedGroup 6 0xd841c58bbb0cc92d6e3488bb916b6035c07680e701d620344cf8b1302561b7436d886910de06140398bb696b71a445e78b5b00a62d3c09a833902261b0c5e68bd10dba21a25e8c2e903e607e450e86e70f3213aa5adcb5b179f1a445df8b8f02652d6e3488bb916b60ce44cf8b130dba1b6c36186c105fa044c001886910de2f3430d8233162a2d5a5adc69117722d6a5e6c43d091611625e5cba901b603ac5d986e697532e4c5d44bc9837a2eda5e3c43d0946137424a4bc583b62f0e19883248f171a445dc878b027e04cc5c78bc106762ec436186c10c522cd45dec49317792e3e3488199171d2f0638087030ec21b9c21f845908b60fac1b9478b8d222ee45df81c1154a1ca4395833b12261b0421f86290c4e1e2c3324bbf831a063c3614aa5954a07025dec0c112212eee29187a49773102c20486be976f014c1608429015d2ed634884e5171d2ece0fa8521150219925b4c6570c9e10745b44bb18d220cec5d7c6230d812ea65d68b95175227aa5d6c1f503fa1b9c21f86650a7a116a5d5cb950a922ea61b587a49337266c2ab4b9b90622e6a5d3c83102fe06144c0807900ee1ea416f816505ee005c1438ba58d321ada5d1c6170ae12e860838b9f843e0be25cec5e90be12e6e0078019002e1ea25ccc3330d812e5e30f86be972b178428f8544972710f425184589723186c2f0864e971f0cf43614b8d86ee169c2a74b8b82aa136424f4b898d3217e435b482b801e20aa5c3cb8311952e162558458970710ec1314b17801e2c5a5c0c42d0dca1dfa217c42f0dea1e1a5bfc6090bf22cee4318b3a84c7039c1314b7d8d2226325bdc22513a12de63488aea96ef08841784b758ade15d415b863e96e70e3429589c90ade0adc31f82450ba607942a84b7181c203cc4834b6f89462db62578a4696d7109420b8b5096d3186c3d24b678a56195c32a85df0c2e153c2b7835f16cb0e0c1cf4b638de61dac1c44b61846e160c28e856896bf166c1b289ea96bb2d3c5adc2e903f22c4a5acc50508bd2d5e04587070e8a1c845aac27916a7057c1934b5189ba139449e4b4f80a606f409c4b4d80b216841304a39947211ea5a5c1390266014c5144b49809a09725a3c43f0226031a5a2c84b10ae180c58f4b158a0206e458a4b1f801e2c7a5a1cb1300a62d061608260967f005c3d84b3d887e116259dc019002e003c3e24b39837206d40de83310eaa1c0a59bc23305f92cd634886c1064e0a842e6808b0f7a18aa599c97b0fe12cc616e87f0965f014c09c4b2d85be03fc1794b2b821e267a594c41d12792bb62cd8aec964f1364592c38308e52c8e2e68b21800e1d1413c4b1f802e00643d349618182057c4b0811e963b01642d08423027e0e9c22a85109637177c32b4b1386722c4c4cf4b198032005c3ec4b178032005c3dd4b1581ce04e4099804d00a62c542598511080a2c4a58ac8a1162725b417e4b1180b2272a415c019105525b6119896c961f13642864ad18f3a13aa4d8c4931221265638f815e92db08bc514492186ce117a443c407124a0e2a442c5550aa20fdc1be488391a6166441b48819142245243fc2cd061a0d5243ec47308ea1a041c8487b8a3e1992384c4dd09c2291c37887090dea21e6290866490ef20e42f3883c90eb1abc35584ad09821a1c2f8485d901207ec40e45738ae619a42bb482b802e1f22407ca6512261cbc2f885ed0405006e3f1801a8fbb1f7441547f18fca203a3ecc7c70fe11f163e787c48f931f6443c47c38fb61f0a3e0c7e10f811eee3e487ba8f631f7c3d847ab8fce1eaa3d4c7cb0f511e9e3e687a68f431f4c3d0484580760df23ebc40f13610f863eb83e086b3011c1ac47d1808a24821c9c40f07250e3e207838e8723103c1c8475f8fae1d7a1c5c40707150e262038388870f101c1c343e18fa20f8200cc01907c1003e00783e0802f005c1f0401b9106006a415c87d0035203e442801a8fe31fc400d47c590ba006a3e1c87b00351f06440801a8f77203c00d47b190fe006a3d5c88700351ea6415801a8f4f211400d47a190ea006a3afc87700350f6e1ed801a86b30d6400d435b86b6006a1e8c3d100350d5e1ab801a86bb0d7400d46f58ebe1bd23aec75f0eb91d463af87508e8f1d7c3a3473d8ebe1cf239ac75f0e691cb63af872c8e471d7c39147198ebe1c6237fc75f0dfd0f363d083cc81171e8404540078f42001a3c2c7a10f091e7e3d0879e8edf1e843b7478b8f761e2a377c7bb0ddd1e363e0878c888f1f0422347398f821ce2398c7c10e611c563e087148e1f1f04387476b8f821daa3c4c7c50f111c163e287048f4b1f144ca46e78f8a1b9a3cbc7c50f611d8e3e287628eab1f143aa47018f861c0239fc7c30e7d1c6e3e1871a8f1f1f0c3cb45298f5614a23c6c7a70a511e2e3d485288f131e9429444478f16111a3bdc78f088d1c263c684468e0b1e2422343cd8ef60f32045c70901151c06380808a8de71c1404540078de6001a377c6ef000d1bd637a80068eeb102c3ba438192da0e02564c30d15a126b634089ac8aa716a42a949b58afe26d24d8c3591361260616e8980928b01b44a2462d881618b2216c405085918ae205862a8c5f102c31744ef881213ba275c40909d510ae202842a885f101421744ed881213b24bdc2dd12f50df61ab837c80e30104038406f808201ba21bc40d086d) (ReplayFast.packedGroup 6 0x1b0c3608bcd09d6186c21d8bc2986b1c2c3c387030d22195c3278c110856186c09f87a517ca2a92619c341067e1c0a616c22f060204b412f4ba983ea151255dc1b51337065c0994087810e308c36e87fd0db6200c2cf8bb517621a444cd80d717521fbc07887ed0fd206140bf807700f205545e38b190d6e1fd42ef860b16d21ffc55d82c117561c0a58cc7f70d321a6c58c4ba98dba1ff45da86910672267c17e822f0d862df405d84dd023e30b438980ef0dcd266e61186dd0ffa1b6c401859f176a2ec43fa8b9317521fbc17487ed03e22aec0f981f90c16266c1af845b08be10fc25786e70dea291c381861b152930c6214865497531b743fe86db1006167c5c98bb517621a443fa8c2d129e12cc1af8c3105821fb43818ba90ffe0884305899a98632ed45d886910fea2da41f683390d861b0430d864516a230be0dd8510985b1b743fe86db1006167c5da8bb10d221fd43f483390d861b045bc8b7d0c3630b45b482c10c921c045a88725095e06fc2884c2d8ff6200434084d90dba177c35b86710d3630b44f2817f13aa11ec23a838d090d30b62ef86b70d361a643fb87ed12f60d3c6154b698cae2da42148702985708344f080189853047c4cf4c27979a11645edcbf117b5308e368880696b7096c010825e93cb03fc08387d8850f1b9c48987030c3a17c2043cb5b010e039c075828711ee2db435c80d70b3e307c02982c104c2097c0f8822b05ee19dc33686730cf21b7435b881b0bbe0ce44cf88fb023205fc32b864f021e235446389a9084e185c2b8847508f60eb4447428781d6036c07380d7050e2794611808100a606f409b8c29184e16642d1858d0db6225446f88e506720bf408c822b13922332614c0810d22035c056850f0a22137422884af0db620840bf833911f6055436089930ee9309e348826104be076436d88210dce0ce411b817f0f6e1b040aa862b184b17341934c2381d6307a610c05904b927963488bb90b3e307c02981bd058210a4130825f0a1e195428881d909ba186c4f24c1f8d222ee45894c1d8946143260dc69117722cd460cc5250ad10a1e07380d7016a1adc368882510b606144c0828700ee1eac60bc2df05ed305626f850c8e3710b4288408796b61c6c0438b4f11ed021e04388f78da223da609c40508161952608c3e707ca117a3c9c1df04b5131626287930e0e18743784c0f8c16237a520c76506e51d7602681388eb70d6c1ae867a863b0afc15182a704b61504327408797260b845208087036a04fc0998139032e06640888191009a143c28684b3095e2f542cf875b0cbe1984349845b148e1b943ae86f50ec20dcc0fa85450c96096c19881df06391d6e1938321181e291c13b8331000e1d6a607c75d0661264e4c98664981b291c37286f50ec2302e43c837298131014204850e94832e4c05a82e117e62f542cf8afd057e290414e87a5180f10742578657178b0fb422f429d8b3e300c15f8b93178a197c330845b17e22fec52386e50ec20dcc5ff829d0c9e1bd42a08c0584ea08b40f14c03857e0164211825f18030a9432a429d97262fc43728761148e1d742cf82bf08b62fec131845906e62ffc32a864f0a121504099825b0662030414e82a306392ffe1538bfd854a0bf25e2c799057e167c5c98bf5087610fc2778bf917ee01345e24a418c3a29043274bc59726291c372876117892fe6119825e978b1d743918b930dea08b412f825b00b207d41b9894f02be2f125fac2bf1726116c5f88bfb0cca0afc5fc8bf497f70134014826097f308b40ee825a97eb2fd42e485c30c9d2fd615f86e50be21d845fa86550c9e108c29c837297eb0afc31082a50f1a14f412d4bf38da222d257ecb930e062bf4330869317872fc43d24afd8e0e1e7438187010ec21d4c2cf8ba917e6167c5d4871d17262fd4331843b09de2fdc3d28bf9009a04d409c81b902be2f0c2e385cd06621934190850905f62bf422f4bf98e3a2e4c373827717f2196c1b9894e97f3057c5e2822f03c52fde20e84af0a152fd638e8b9304c619945f8815f0f4a173c5e14bf3800a00045db4bf188b20fac22d4bdb8de21e4c2624791979a1c0438387910f3a13ac21d896508b20fac262471b8e362d3c5b68bad80a604e405580a9026a2d3c5e7859f0cae097c32a82610b822eb239bc6e70e6d2eb60ec869102262c0c3cb8bad0dce00a422f83f10be52c0e3cc8be28e372c0c38d8b6d8dba1b6c46b471b8d222ee438d8bda93cb1bd45b6471b97262f3c3488bb905c206e45f8833b0d861b0428286290542116421f8b35063e057c38d89e497e32f3c3488bb90e061c740dc8b9317d610fc5f7c15f17db1a445dc833911f62cd25f5cb931772116433284af0a0a1e942e486be96072c0c5e7869117722ec4383879d17d32f3c5f14be782de11625f2c43d02b212ac5e6849497c71a4419c8a1d0d862f865e684ea97bf234c5eec22110a12c0e3488bb916062f6e09c804d16252c0e5c98bcf0d222ee45d887030e3a1c043a9859f05c206e4581843f02be0cc45ecc33906412f5e34085a716e52c0e5c98bb908b212bc284850515c22c0c3d24bd1857a096a5adcb5b17a203b45e94bd1816a2f445e94bd58da20dfa5e9c6d110e52f4617481fb0da2216c4718bbb8c161ada5dbc59f17261c0c3798bc10dce1dac02c89d308460e9c1d2843f022a))) (q (q (ReplayFast.packedGroup 6 0x2ce65328261162b1cbc10249fd822e04cc0c682fe810f01340fe8260810b021c042857b0b32168c2c6859f11ce23ac47086d511de225c29586df11b20ce434886c116fa185c58388ce864709840ec825e810b021c461808511d60c8c36f86d511b22ed447744d7864e09e42e3851f1326114c2a1432391d62014458832310e203b436f86d511b22d74477432391d6201459c89fd01ae039c06d80eb104605fc19188e10daa23bc3488339143a23ec36082fd119e239c30b822b09ad0c8e0aa82e111d61b54477869106722ecc360891305361d0c3ab83310646173413c49fd91d622c44fe8b93169e1b54477869106721b0414d87070e422c545898bed0002057a59cc8eb167227f406b880501ce208c0c2807302fe055407580db11621b544778691178e0ce46168b130d820c9c4898053037a02bc2e6841f0be12ce6475880513fa23ac36a88ef0d222ce40268bfb0272117c282894096732d3c4588b12957706e409949fd8dbe236248bcb5b16251e2e2e0869386721b02042c087100a230c458808510e203b44d182e9065207e40f981fb0f162e4c48b81b5157628d4627813304b2244c0c88c070be21a4c19385cd0b8e193a48bc0ed13460ca417481f903e607ec3c58b4f172622c448b82bf04b21bcc09a891301862fc459c478b91b21b5c4778bad0f15245e4d18329104603b417481fb03e607e40f888590c8622c42808b93169e301c3708b391806245c52386e50dea1d8421f837313f9245e6018897172623842df861d122e193c32a86050bbe10541bb807908012ce63858bb70d26291a042c087010a216257ec6f313be08cc1804a238c3a193a14ec1f104c10216043880511860b8432188b1189a0214470822116720a7447786e10d222ec45d685010e0e1c0c3ce8339186d0a7645886b90dae23645c98a23057e301c57e85bf05392ce606b80e705ee208c16f82dd030a01dc3f84afd8d7223844588a231806225c603829d0d26187448b8bf50c9e181433185df06ee155c29588e7046a159a14ec7a50539245e6038c030d7222c4349891717ea208c21d894f096606e45fd83730a1a1d843c784ee922f1a7c14a87e5116622c4349861d17ea193c21c843b0bbe233c27a849f02c6286c48b809e94472d3c57e4421910e2c42042cc4d0c8622c404285bf08420afc16087070de61c0c3ce8a2311de1b8434883390a0230d2511cc4d11621ae436b88d914461a545e54a238f4a2fdc1b584af141613ba210c6431162288c47786e10d222ec428084211672035c07380db01d62ecc411891302fe0ce43a1815517cb09e41934b3997621a445d68be50f222502511c8b10dae23645118695087a2e4c13180d701d6208c0c28073185a2f245e589df0e060bfc1518300810b22c404282bf05822ce446c86d711de1a4426287070de61c0c3ce8339186b30dc06d80eb1766244a59cc2c1057e0b8432188b10a021b8435c8c4d0e161c0c59c83e3186a291c3498bca967322c430284891671313608b8c4b866e0bfa59cc2c1057e1c0c59c8bab972a2eac2f487a496730afc16086f303fa07d448980db15f9021659c808511b21b5c47784c50d2222c42108c4b01ce2f92625c8b1084210f45d8882300f2061406b810701fe2eb422d87f1154a0dbc0eb86e8810b021461ac43d1726098c06b89ff10452ce645886050912021446c86d711de1084262cb8f133d10865c88b3917222ec40fe81f51892195c2108c3501ce1312210cbad0842036c48344c58de6131406d8912810b190c28086e1144602140da8c4f18961ae44588b9504b609840268c4d0bd2291c11786f4989f036c0888132989b2e5432789b517561edc3174c4b80fe021445881fd03ea0cdc51482fe944722c46258b9504b609840298a230bd21e941198702989722c40fe81f51892195c21488b10c9e195c20e8287087e036c22c85090dd131262f485e10a82291c37a843f01b6116a0aec15d018d311e3278657054a1ac6358842a9803185c2ee4b39969a096c1308053144617a43d287810e0610ac6004a238c9e2eac1528702898b193c32b8c11098a2cf414346059166006400780170fe1021e04387f90c0a16642d1858d0b3e22f444588bf118217fc2958b8d17121adc34d882a8c0b1b443028c4710ca213459c86dd11761adc33786990d3620ac62482e903e207ec45e8a230aad312606b80e513fe205a59cc8c51762213444d85df0c16183c2fe88bd105607ec24482e90a8a036407485210dba244c45d8bb516d20b0437946058da2181459c8c478db6230259cc8c516722132511c35f06ee288c4454b398d6e1a6434d882b07c619cc33786dd11762ce445e82210aae0bc41fc8c45869e0a4a59ccbb10d22226c59c8c45172a0b045a88940988b226c130804d1887014c5894b3983e2310c17b80d7169d181630288bd0c162132302c84d0da223142ef82e11136181430785fd11822ec436e88bb176a20ac2448b6905821c0c385874118862e542a28549148e14841f5841d04f2142c32685110d7a2ce44d04c439136310a415c89d1055310e0fe8b1296331a6c34c87f7001e2c62620c35f0aad180e61d8602987f014c0db8138968b2d1461ec6050c1e2cfa61dc5ff0c122cfe4578019001e005c00d460391be229c3018019001e2cfa61ccc39181f18146074c3990ae17fc4294c379772) (ReplayFast.packedGroup 6 0x226c5e7873518da2a923c1c5e711361a2c5a78ba90d5212d425287830e6a2bf60da8509127a0afc32b47358272013439a478397522d3c44d8b9503fa1cd40da85090c9a195c143825914b11cd644d86e883131a2c633818913821aac35685e3097e12c4254873501b603ac58e8c5a8e6b2bf458e86e50ec2291c39182e117d6318439a8001009a2d6c09a818b02be0bec19047358e6a1cb43c186f498c31ddc1914beb858231aa3c1c005087e081422d878306e60b045a64afd82722c743bb4a9b83220c823bbc053009a2eb419b833512791c9e40d80ff020e1f72392cbcf1605173e02c83a482231a2c35484a918b2319c5f5811085532eb419b891315f909de61b8b4f153606d415441898d16319c17087770a6e09dc6308b1d0e4e036c075812b0312177c2f186a718b610f422b866506be146c2ab822117be1b5c4cf885a831303ac06d868b065a319c3548c6d095211443328c5b0a4e173c53281890e4a0702633c4bb0f5b17ac35447278d162c7419687270bc61a9c22f8459087a10fc52386e50e5a1d843c18053058204d41918c6717f61eb23c1cc6b0382319c0c589d28e4f1a2c3548c59095231b463587270cae1e0c3d283230f0201642154c6d858202ac32b472798b231ac62c864f0e4e17340c4c18d03120c9a635c2bf154a06340c5813504a60c0a630c5370d1612c40da81bd0d5217ac2f182a9026204ac29b82a901d6036c61b8c5b087a115c630876106e6300c21189cb0e06142c37384db110e08c41804c6194ca1c0415f8322855330dc22f8b93055130de20284090a150aa649e86e5057e300c3b08c6684ef14dc34582770bd6178c35382a918ae2c7407580db0a6e0b8462d843d08ae30dc02c81370f5a0c8c15f82c10c96046408b83a50cca149444347ad9226299437387430e5e08145a682bf05821c0c13c87ac986f14dc1b986650ec230dc5324c5f825a097262dca470dea30b61178c2d05fa0c0415f82c1032e24f262bc45918ba10f43b086e5163b22845dc86d711690aa635385e30bd614dc4c2850d18122c7421486450c962a6c07580db0a6e315c21e84df08ae319c3b08a650e0208b413a83350551315e07580db18be291a54dcb931536317213bc68b0d5212c425484bb18b214dc08880db01d611542288277148e1bd43328c3783c207745f1c25d16e704b4180427784ee016409b83a7084e30dc62c89de84ef199429385c90dea193c3268787058210aa088c13900a6013409f8c5b02220f343d286e50f7a1da43c0876108560dcc326865708b6259415f82530cc60e1c2b4862e822304e40298133027e044429382770ba218743d687010efe10ac32b825904a6078a3d6c19703220c9a088c13900a60134099813f02220afc5e08c4f032e0644532877f085630943264777865a1a2c3bb8c5718c217ac2f186a716e610f422c80db01d604ac180822f046e1eb43324b73914a0b8452387a50e6a1e645b988d30dae238c5d88bbf154a014c160825f04c2076410280eb17c52dce45286e50ec2291c0da81bd16e60afc6018c6708be036c075813118d30c8c37a4c6797f60dca630c8a50d161aa425884a90976234c36b88e317622efc55280ab15c1315e196868b0bce1aa425884a9097631645d48c5717521e0c15f82c1154a062c0c489d3026a013412c8545172a152433180c718191dde196868b17d6229440e87770bd6178c3538c6111a61b5c4718c67087a116406b80eb030a01cc19c899f16261b0409682c10c8a02ba633c8a5148e1b943b08c5d01b603ac632c6f5045e318e19c82fc98bb04fc62e4c618bc617ac4c28b1d0c96318421e8b9308ae036c07583730ec230b45324c61914a291c372876118ba036c0758c5f985a1bd262ec13908be01341b9477797d6229434586a9096212a425d88d30dae238c62d80d708a205fc0aa833905fa264c33288fb045e1dda62dcbb1027e04e45e780530d622b825f5c68b0bce1aa425884a909762fac62cc405081619325f5cba917d6315e06d80eb08aa150c28f890697d72fac5d4c52117511e0e32b864f01561c9c0c5818913a604d4215804d0f0531562ef86a718a7252c2ab47838f06244c21f80c68e4f070455287270c3a1e925f5c13f026604e4026805302220afc12c8545172a1524331893d189e3032088c6570c9e10ac3c187810efe244c3d281110c3a1c025d3c52b0b4e15425b9c8a512791ce604287390af620fc36886dd0db620dc41e859d0b2216144168839107621043488b73106a0ce44c64b738d022dca39cc833107e1b6c3f5883f107a1b4436e8841106e1ce406b80ed01ce2e9c4144739907e1ce45f581bd00aa04e25f5c423176a2ec45f58339133e04645bc812f110e0e925f5cbb1105e108c34886590a1e12bc5a889998c361a4a39ccb93176a2ec4417882d0e7210a40de850f027204cc26c84e1014a043c41a8b690caa177c30f86b7107619c433389988e7320b45da8bb10d2220bc38187390672267c08c8beb16f21b0c0878835087220ec26c8c518d02266239ccbb10de61ce409c892900060ce417e8b79047d2e9e4048ba7104d30de2938664986b18642b24c0786720bf450e822b1392233a5fac43b11f12f2e19c82fd046608bc34886c3179a267c0898bed14521c0c383804d0e3a1e7409c815f03722f8a5dbc74905892eb617e896d05fd)) (q (ReplayFast.packedGroup 6 0x1b5c4398bb1022a035c06d80eb030a05fc03a807700f2055413a87710ece291c21e849508ae139c1b9805916260b042138655074a187c1c5427582aa2ec42ef88630f9e218437a81d70f8a05940b080171436027c13e828b03e209d419e870b04ef014c160832284eb1b0419386470f25045622c845f179e315c21e843f127a02a4523805317f631a2039c8630f9e2184321850104ee1b8406b80db01d606140bf807300ea01dc03c81551792262408a8489087a125459d845709b2137c26d869d10ce19fc3668639013e05843e281d70dce2994381876118060dca08ac27701d6036c4308c5a82230624195832d10c21a2c63386a9096212a443485f10dae21cc08880db01d630b448941118d161aa425484b118ce0454636811083130cac34585e30d5212c443486d7133221ca0aec7390d1605740c4889b11821b7c36a88bb118a09d41e486ad07e212e425288170f16291c293833901ae24ea3c5c68b0f150f265da868b0d4e1a4c2e083390d8613741e4808100a606f4288841f015a1dd411b825e87930ce42e0889b0792022c3de88fb0c550f2644d83c884eb2ed444d868b0d561aa419684b5094a205c13a8a470e8e149c06b817f02aa0ce45f682fd064e020411782788a4f2ed444d8b4f0e160cec36083c9854a0a6c48b4275902e09d406b817f02aa0ce461286c084eb06045da889b169e1c1c390899f02262fba0c4c68b031209d435684bf09620fc425483c90a4e035c06d80eb1326277c20585ee93272c7436f88a113252c764568993948e135e5d986f487931a2c2e083c90dbe1b5434988da8793235c36b869311d909d60c485df0d160cb435383c904ea035c4c984d70f021b7c36a881b10a22f7c46d817f05aa0a2c57ec15504e6176e19c832689af03ac06d80d70d1617b42ed86df0daa228440d88db02fe2ecc0aa80070e8a2c4c19c808109ad176e45685da93271a2c0c4832d0d4e0f2413a80eb01b6035c61b8afd0f021b544c987770bde0fa42888b03837a2c4a2f7c5ef079a1eca57ec6a70d1617b42ed4acb858a097a3bbc68b09ba2f1c1898a668bb72ecc48985f1087a2a0c22b427588b2117c21e843f07da149c61b8b4f148e0f3439187b30bde176c1b78bb50dea24f40af833b04ea0c9a1e4c1890d4e0cb42ef868b0b82170c2f289df01ae117c1e4835f0eee1b7c4698bdf0e4e14bc62a49df8f021b543498993904a238c42d8185044201dc17b82df05ba1eaa3c0c82110ae237c0c2822100ee1de617b82df05ba006a1e4c3c908be2d3c1af87770daa1de45da8bca8ef3238c42d8221156e169449988e88eef215c46f82210aae14ac49988e483131a2c35586a9065a12c425484bb0312149c06b80db01d61ddc36f86d7115a23b46328a468eef228440d88510be2244c0c281d7175201dc3ee8bdf182d149e29386df0dae22b439288ec8a4f228446b87a50daa1e645f488da8313062406b84510eee1b7c36b882111da05fc0aa85268eef206c46b817f0daa055446d85278672264a0c4c3c90a4e1b7c36b88ed179e062402981350672044c3608b030b9a1c745a945278792235c42886d505aa236c5e7818900a604e409a80a904c2149c0f888d30c020a2c139833902260c9c581871d02bd1c963d287248e6b02a409c4627887a115a2edcb930dda2d3c4ec87a50f021e6421685110a1606d427741158f4a1e64523872d179e24f40e0833b027e04cc09c86c3009a13ac21d8965022a3032293c51f136d0aa6227866483132f3c5e541818676189c360415d8e721a2c0c4815d0d56177c2f3884d117a08840c080d705f20bdc1a7867705be0b741498557006e1f220c0c68b0d56178c2f586ad1136060425684b9148e22ec36b88c5176230fc5e7870a83031a2c355884d0bce22f411085e30bd6177c356889b102e060403982a91176130c36b848b15962312154cbc9094a2bf43bb81b502710576196884d102e057406b818502fe01dc15485e7117a088417b82df05ba1f22154c84d102e035c03c807700e6226c345852711761b5c4628abf0552267c19c812b05fa08bc5d8899f067204b45c781130d86122c2618b5707ce0b0405742a98b7e0aa2293c07900ee01cc44d868b17921aa425a84a5055216fc3bb8afd088b06d408b8136855320ac0b289810f9105761968817109a1a2c3518779117a088429385df0bd6178c353815d11761b5c462899f067204643608b7905fa22e430b88bf04562aa42958ba70706155c445835f00b20e8a0aec2211136190c2808b4f0dc21cd40da8afd02ba08bc180812f0646097432581dd0a161244332415d891206d45a785df1136057409a811913be22e433f82a916b60bf415e864b06662784145850b1056176c26c85d70d990aa611b8233117e221c5d389cb11150576026812f055211140ae4afd8eee24f43c1c2bf17f11cd644d850d0a2204e439a864b0eee08bc248825b03ba1992293c32d11361a2c35485270f0622ec36b88c506720bf41178b1c8f071a2c3548b4f096a12943bb8afd0271149e29388bb0dae2664462461d8c361b02293c3cb11362d3c29381b50a12193432b861d0b921c2c3328783022604643bd4783826a094c18045278796226c09981390e6a044c08c8117009a149c5d68665066a1c2c3bd4779865a179c3c188bb0dae23145d48b1c89871de42614b1d9762) (q (ReplayFast.packedGroup 6 0x4da65fc233045e245265ec24f026932ee0d48126997312c42864cb78bca07d44834cb582320e145384cb3826a32c606d80eb0dcd32be06d813482bb057409b417382e615d2656c4a519571a243564ca98d5a1aac1f88ca7894a17c2652c333035e0d52651c4e309b624f2650c0d905cd327e0fd8548993b188c30d893c993700b401c826c9933108c2c3899c924706e44914c97887228b264ac5870c421952649c587070a0e92648c57d0c3e2832586c57d1619323e32f86a8991b1adc33785509917108c2874c8988ee11c40d480c9024d321e575865f0ac93216010813899070e142b54c7198e2153a63ec68d18f9320621d8466973b17845ce4c7f8c3e2bac362868d16a131f6347893c98f70d8c1cf4c79821e11ca63bc6630ac931d634786be965310a45944c7381ca275a5b8c4a3095e2dc2638c03d06f931be1c2856498db108c2d0865498d703b45134c6987ea1562632c20f04460f72630c52b0ae9316e08784d910f9315e10d8a48985b0c0417e86ef032e1c5c08f4c298dce30963b48386937707fc17442db85b626ea60dc645073d305e1c3876b0be124962b38565046a2492602c5e1120d2496492838681c70134071813898071aa43438689148d2fe615b824497df0d942cd8bed8a86198c22b4bcf8642030418f83210b8e057c3918a46979312a435649438442250c5bb49bd8442089410889bc96070bcc17c82df05ba0884542c2250f4d26f64058b2d0f4d24fe40f8107179d218640881070f411fd607f82f68f1710a40de89848f03172433247778cae193c214841d127d113619c8b7c84eb0ce447d422d866e0cd43794115889a0b7c33d407380e6167c39c8781022a1fe443288c1045a1b7c45d422d8656226c34586d5118a29bc17384a504ea036407482e50d5607cc2e085c30459045608a87ef0b3e200c19587f50d162fb45428806822b167c4de859f0b321ddc3c589a302291e2e19581148eef1a2c5668aa10d162b6443084b10daa21cc3c587770bde0fb41f4845f0a2203ac58149bd954221ba441c159178d1e06039859f0b1a16642bd8781117a230445f852b123a21323c0c73900e6167c2c685990af62fbc2bd85990b4616342cf87810daa220c429884710b60ce450e82fd152e213a441c6df0af626f4441888f11aa2f7c3008ba6937b0b5436a84b1137a088448e8601156e0a4c33b852b0a5e00dc17b88e90f8229bc07f832d103d26f625882d50daa22944718a6f157e177c3bb89bd0c2e170432e85ef082a0fb4288845f0256267a4dec68b0d251e0642b88df11ca14ac44a88af0fc61a2c1108bc90aaa177c2fd860d06be0de456c88d7125e20843c080d701fe25941ab88cd003211f4340838d13792fa603e8be897df1ffc40088030a5624743f64bed8da62b343fe4beb914224f25f4c0ff03092f3e40f80ff0f812f2e295891c9793237c44a88e504422e9a481c4bf12052ebe21f845a96a70e2c1d24b35831606642864b1d8e821edc3154b1580a631b409c4b01809a04d2511c10701fe1f224f2c5c30cc9277e152829b04b524be345832d125d266631786549327147c2a14917912a23344e488e48f27198c2b4472594ca2c5231cc2bf1445149e0fa85211809135e2f88521122513162588a6e82bb0bec12f41118f4a30cc5d7893c80e71ce403987f90fea04443f7897509621ff454286d7100d056e1b781fd13d504463fa868b0222200c36f86d50ffa201c2588bb514de1aa43bb878b02b6267c19c80bb1601056e3fa845f0dda11641f6843f148e1c6461441118fea1a2c63381110d561ab42f385e3097e12c425487ed0ffe1fa43fe8a4704421b5c3a3815d100e27945d8833903ae09e418f4111865a1fb43f481110bbe1a9c2f387ff0442056c2ab835f02ba035c22f415d830a0bdc03b82df05ba1f620adc6770a5e279417b411182220cb43f487ed0d16319c3fa86a9096212a43fe8a470dae1d1c4038bb102ba09e40ad80d702fe0f260aa85da82b71fd43458c670d5212a45238bb10f4a056c37a84c50fea2b8438180ad014e109c3278b5b04c21fcc30f822b03fa00a440087ff12ca27243fd415b8d16319c35484a90002056a0aec1d7175227943ff8185044201dc17b82df0fb1056e5d886e50ec2291c3a387a5000a10fc13c845b0cca056c5708703015a029c21382610a7a0dca0adc33d02b60c9a088c68b0bc61aa425887fd0dae266440340738e720574039889b10ca044413ac32b0d16289417289750d56036407481f307e2001c48987450be2123c1928321053e09e2088c32b0d160f2c08888c10dbe1b5445d88c5135e289417285c10b86036407481f3045b1afc33286f509c21dea0c4c68b0223178c35540738d1601cc08889a30d5a21bc25881158dbe21a2088c0730d160cac196886f10c2203436f86d510d221cc2588bb50d521ddc3c5811107da0fa422f851101ae036c07581bd026205fc0aa811506761b043148b34822b1c0c04586e70e9e0b1419141118bde291c08880db01d6135a088c7a50ed2291c3918bb508b2117c3768b4f13b210fc1b7893d070e057c37a833b045a306a039c68b18ce01cc4d186ab0d5a21842f184bf096212a4421880d10d2291c36b88730e4a035c06d80eb030a05fc03a807700f209d2039c68b18ce1a8c195832d1086218440681890222179c353807310d2) (ReplayFast.packedGroup 6 0x9142bc40f987b2027404d83d702d2005414080cb01a602e40b3816b02e21a2c2fb859f0fee05543518643079e2ec46de88631096284445386110bce2ea435484a102ea07c45ca8d6507d603e458a8dbf1226357444e4dbf8bee2ec420185f10de6122c5c78bbf067a067207cc02708aa1bbc38880f882eb092c148817500e536f60b8868b0bee0cac512832505ca062407481db164136ee65f83009b7328a41804db782e2039c6dac4bf19e136662078411082628e20b8c8b302e2228c6d98d99113e2df46d84db3867236c636888b682e31b74459416d82e205b42864daf93f222726d6c1c906a936ae0dc850c97cf05b45f34da981c20b9a6d3c24b00e5369669d85f09b2f041417c41e38a42078a457c1ed048917de42588af1b2e17dc206841305aa19726d1c223041e1d7a6cec05d0dfa1bca6cbc8af1b2e20c42d985ad0b6e229c45588890daa1b7c36d88b7114622cc34288311b3a227210ac2151a81368610a80330525367e1098a489b3b12c4566836513b225c406b82e303e229244314d97915e365c36f88a29b371b9c6198bac9b2f365c4574d99881e104420988fb05fa0bfc455822b021e28e26cbcd970daa22da6cbc40f0822104c19c8c63133e2df447d822b021e227c51c88aa994b083410f875e931b13844c68ca50a1936560fd825c81bb03742f84d9392ce09222fbc8af10960f5c61e85f70bbe1a2c35486df114612c444e4d9181760c026c7c5b3043633426c6c473113d362e08983009b13041c3af4a398d0228e26c3c3d707b20f3c0e981c9114612e458b4d85899e132400c4d8389422a3444e4d81860e259a320c2b90c8135fe211864c9afb2b8c41e4d7b917a03b43ff4d7982060be26bbc4a9120d35d646e81fb10d935ce097825e9ae316540fe836f1ac935be4198599117929ae53586c2855b0ab431f4d6d81c21b9a3d9c3cd0f6617ca6b5c60f0bfa00626b4c86f15d621b26b3c5830b2a23926b2c5e70a9128f602b8a3c9ac7182c34d86b69ac319d42ab85510b6a0df26afcbb1176a2da448081bd014a04e2673c0ed1376339c1744d5d81d6056a6adc0db1679356632286230a22142c0de8b5098ab31543564d5786a201ca6aac61f15d627c43274d538962323c67885451aa3035c6a7c1f105f1353621c84589a9709ec1444d49922632a26a3c5971a8b0d946754d4384220bda6a0c077052534fe36182a70d7d1ef604587bc9a7b17b4350c4b50d5d0f763ad83dd07b61a8269dc1f903e6244a69cc119071534de106821f0fe12e8e11b83008c0f08ac5d145f78c0e17dc3024cdb8b221952660c66d02060c241794c4780a63302613c05514792d1e06d8b468c2b103c20985728c27184c1ea86148e131024384411197720442570cc5915c1304e6098c468f2310243c8477798261dda220c409184d0a1e2058286872f11041cb4ccb9812336a18ec59506392dae2048b6a993b102c64e4b29880a2ca2651c40919452d462048b50982f102460b4cc98b4a33225e4c8b51279204e409893c810b092c042420b8b52082a526c32d14992b7e2d38cca94131a245e448838d2a220a167c5fb15bd018616780608b03160450447f585be1fd25e3c68f178d2e362958b8c8c6316ac3184cd38bfe334a61ec5fd187930ee2fc8c3a963f212c58f47d7808e1f5a1c9c04707250e46023839095bf083c56f4d3582aa05dc1938273051d34b645b800f1a5930d621e843f0dea1dc45238387186934ce25084569a6319a44424abb82322aea2c3c4230b0e0e7a697c23715f134b645b8019002e1eaa63bc587070a31dc2354d2b8cd21542694c60b0525018610a8060875b11ec1d68474982f138426e8c1698c316a4630491f8a36198c48f855499cf07dc673438f808e0e3a64dc4e119150aae006802d193600ec1388555055614ac1244d2781ce27b2692cced1951348e21283a69a431a1435f4d0f903a041c6874d1f85be03fc17a4d1d837212e42884d1b842a09c23c9c79308d5346642c8d178656210a68ac21d04e1344e3428aea9a23082410c87aa92cf0b744b34d0f8f6203fc40e4d0d86722de22bec5e70af9342e619870309ca1b0a2bec51d0afa1512684c5e7157d341e2f38ad89a0b01b41384d0380d609c2680c571075a15e2562c68509722b1267fc07102a133f60a6802d02a133ee25f86ec8453002c00a822881cb03c407287f8841714ac10e820b06b215d267cc8e3113223144fd8872962f205458b45778d0216bc1c6857699ef12c45168cf10cc2315456642b585620ad40f74cf5813a0d1a4f4c3ff13d133ce10883f292bb0b7c184895c921f0f6c3e18359008619fc4874cbd997a0c02678ca2b0d5133be0fd80d905d133b634385e50d5533ae22d8ce98cc6150a673c541189210f422d4ce5894e13742864ce38d1a1992670c4230a15135e28f84d6948b0cbc5224cab895a32aa66fc16d02e2144266ec4a709ba142a1cbc4db072d067e0a9819f029d336e14c85110a1a02b40cd86f281bb03744894cd985360a5c2b34cd781ba0b9a66ac1f71225334e2d28982979716945e54ccd839a3332318c6310a622c1a668c2d9060e09a2667c121029133360e2809e87fb05fc0be83fd00f9332e29589c917f22c1a664c52b0c02085c2a84cc7814a029c32b4a518b4a2942662c0a70146143a661c119026e063450e4cc1837a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c27a86cc96a70df403c83f503092c9e1fa84d0838f07440e3809e92fb085c4be4b17802e1f6258ac8510bfa229a57fc069013d2bde07688c08faf15e43eb857095cf16741cf4ab993462312548c32b11cd293e19588ce94370cac4614a198b3a35fa4c4c10f164d24b62fc8556920b1dc45a948b7889619ea459c329104522ae007801700321f0a453c017001e00643ee48a38b461664448489f885a142a44ec0170032003c3e048898a5e19ea431c8870745212e2d1859f112920c6021804708ed1606469858111a920560cb81368fef18cc2b8475f9522209a399ccbb08e11a86288848b09dd18562ef855080e701cc6c242d780e60b5a2fbc0731ad5161e0398ccc85b701cc16d451980e630aa007c073001d005e0398016891f01cc50d401980e60062209c073131110460398a4e813f01cc04f440f82e20e2a206c17d030a126c0b4437b8c1a088c1bd85588807178449e43d9865627021ebc03713d20df21dacc3910b2180447543478a1a0f9c2874265870a161a0b3c35f0779051e053865481271a441904073812622cc0398db081f310a4617409b8d720d1a039c09b00e61ae467a4073812622cc1da88b7028e1b7413281670cda03e40398863060e23fc4254073828e1fdc0b385f7076a22dc34088ab0b0a024c45986dd1146199c039840307ae1adc2ef889d01da2e4c6af43d782ce051c34088ab0fee0ed445b8093116617dc6c186611b662baa1dac0930da222ca132c89f0fee228c2708b05113905c637a877082cf059c04988b30bee103c20884131b66051c3fb8a1d05fe227c087847b1b3219c445586cd16f222da0a3c093116636cc0b382ff021e05c443180f9061a024c4598db30bee103c20983d705ce035c1da814706aa1b4413288b70ae62de445541478bee03e403688890b3a0124087840f082206bc0e98147114611cc2118c8b1432227a1ebc17110c603e4194881510960f3e0e4887e876b05c443180f9061a05240e48daf102905c607c830d02e1059e115816682e336044ae875f0432365a0b3c093116636cc17e40dd81b203a437a4093913a1a2c2fb80f9125e205404986a912ea179c43183b5114d024e04988b709621b5c45140938bee1a8c32180f9081e103420884130d721b8404983cf061a074c1eb8863113a29ec28c847f0906227c4448167115614ac2d4856f0c2a08ac0b8830101ba34c40878ab887af227407c83cf061a0f5c04943cf812603e444e83d9097e20541e78aff113903761ec84bf102a024c375886301f20c1c10d80dc87b3024c34280f90d52177c42582cd0dd6218c1838a0f18ae259c16f8da10ebd0f3e43183b5860e0ed206ec96701b9024e2fb88a70bce024c57388628127229c07c83070bee179c32186b90d461b8434286a9113a128425f8815039e024c17c80ff020e259c3af409381f2024c1e78209042608645f4875e87af086c6bc892f10290ed610d8cf301ba315a0c1c5e3022105c607c82171095059e2fb861f0b0a1a141c28c770ad60bec5754127800e1ccc10040f980e620c206ecd1f1b11032e0378266818b17ac350409d8bd61aba039c0dd10c605c42fb80cb04960f5c1ec83cf0d1603141968b17013a229c2f386a90942227456c80731145027607c80dd10c605c4062884b079e0f5c1ec832d162e1a2c065824b013a177c35484a1091e041c03b8182813b03e406e886302e203144258ca5079e0f5c1ec832d162e0274093800d00ee0a041484127913a037443180f9194a103c04d8411079e1d7c16e8cf30a5e284418485510aae035c093835f06fa25941da8d8c818b05c434580dd10c617dc07c824b0d561ab42f384a1114e059c062801d091f1d7c67983091aad059e0b885f7109603e42f388a71b46177c06e8863013a0f640eb875f05020a2c1488033069e2c0a062c1710bee1a2c35585eb0d5a0624201889d095217c448981710bee1a2c35585e70bd606244ee8403148e0f343a38279064a03140608665060208dc29440dd82e21a2c19580cb0bee05c420183d707b20f3c35585eb0bc62894172897501ae07cc0fc84a101ba2c5c0bf8d87039e1fdc45180d91a9103760b8840319560372039c1cf125a01ca07cc17101f20cac0b885f7081e1044431890502ce035c06480cd091e22742ef85e70dda229c425845f113e08841af8af682cf241443180b902ce229c58a889c82cf0b7c0b34b158bee05c42cf84030bce2ea46b886a90dea197c601836b0a85241643180f902e2032c1eb83d9079e1284353848f120a2c5c0bf889d0962073c451490582e212fc44e448f87ae0f641e780fd01fe1fdc44e8db7162d03e60b885f7120a212c2f388a70bd6177c0c480b9002a100c04e83d905021a2c3568b1510c603e4172848f1b492c560058093079e0b7c508822101fe01ec1484905920a05c2308c5eb09821aba2bec2a304b505d625f8abe8197032c0aa83d7013605a405c80f912ba218a07cc1710d1617dc1958a25064a0c840c482e5004a076c14f8b20819705c42fb87f702aa0f5c04d81690d1602e406980cb02ea229c2f3892701f105d60b8868b02ea212c50888631b7a0c9414f832082eb0cac43181679422212a07cc0f9116e0f6404e809b07ae05a400a828102e2059c2fb859f0d46092c321840f079e104c29b85e70c22212c0ba81f10afa1514455851b0cfa) (ReplayFast.packedGroup 6 0x7840ec8544968b07e417445f5987a2d142fa88569d1b03b46738cea9d17323c2a24e898bbe33c2743c4a119e13a161b789069d07039c67d494b8942252a4aac9550cf5383621c847a875b11ec1d68390987712bc70646039876180c2fa88de9cb7282432f851d0a461ab472d86aa82cf01240b34e81885214423adce050eb518f62eb82b30c791d6e1f0875a9cff10f422c475b802e1d6a69bcd3705f1266e0c6899a9cfb28244834e7b996239ce73986649cf3389417c4dbf820e36fa73bc6890cc939d6083822505ed39ce0f0830086db03ac1b6409d89760272738c0a5146933b667688529cdf2ee434288b09cdb135c2a3479197b61e443614e6b88aa199429c86a8996f189c26b8547196e150a734c6c10d860a943c84e3386ce0e8a1fcc3f91c6531c663885509ccb399442b4979861616dc4bc4e6790da0e344334e658616084c4bd8dd792be375c17c46278952189a731c19905fd39861b2859715a60b8c6754e5f802200243ec497980da25e272ec2fd05fe08f411d8a289cb712ec2f74e598036083442b40c1818204ca72bc937093d395629185648ef7057c391877a8e0b13ac38287989ca713740af4c5b8d22316c4cf4d379a6e2162728c6bd0acd393e01e8356898313043564e4d814609826f3c5ed0a851d6e00780190eb5340e6f3810306160b7c6814e3992be259c71c82f88317062c17f436d86da117a6f2c19105fd3776436857710bd1bde30d86f699d30dac2f48ce892fb16a44be4c35887630d26b6c0f31ad92b4e2cb8ad2946316bc518440d841e103244fcc37113d37666f28dd89ab3186c6ac4bdb8d0a2f6a5b8c59b16e1355e2058ddc966f092c6ab4b0b867e2cda155c21d0555160e2c18b0a946312045184d6187a635826fac52b1be9358e2648d629a93040c6a44be98cfe2fa21dac5370769392e1848d78915f0abc457497d8a5625f222ec66308b9377e6ef8e1910a539262cf825e9a0738d417c4bdb8d1a1a3c3308bda9587340c42a47af8f5e17ca3cfc4bb0f3d05960b28ac29c8f18342fd8b3a9c8b150c4c985210dee0bf239dc73b047d390e3048b1e9c830a943ba4e2f904603fc7174c1183be08fa358c13118221ac271fc05904bd1ac602980590d61340e11082f919e624fa16dc5b705b6340c04f4ce999d211726a4c0fb1a9138f657588569c771ec44bd88529c7304143dd4e378422089400d4db3843636ca71ace350426082410c87a69c6b209c10f820d0f51181e63186070d81265e10889968bef0764631417b8052117a039c17b099201cc2fb827f052138be71788229c6700dc1be43dd85e20bcc5968039041a0f72718ca110cee24723aec0eb0eb938be08387f09c5b01642d182609c571794354479f8bda1aa239dc79f0e7538a615981e69c33133c70c4bdb97b628aa6f0c97b1bc1389e10c82090035389607f81070035388e16f87a687430e841d3858b071538862cd8cba9c3f12cc4a781390046017a70ec05704c1227e3858b510f0e227a70dc2a30acd386630486b680bf117c2888139014e30441ce842d00be385e37f87869c2b2bec29e8bae991b182c6464e13883a0a1a708ccc5026d383e22386649c1b0dac22f4e0b895e10742884e099726241a703c52d0aa13816267860f0d6d371634784dd0d850fae1f58dc49c070414700c22505f137fe185896712be34446cb87aa9bfb03f408287aa9bf737ec53849998f6e26626fdc769071137c66f88850990f187c64342f585be03f417a4df992be1f72496c52d125937de2cb89aa9beb16a42aa4df381ae0be26f8c21305f137be18582131af128362bf8a0c9bdb165c65d4deb8d2219926f4c0f31375379e1858918975f03845d74de5881610243624de3842e34aa6f0c81b0e4e2cb46b5cd6b05f129ae53582fe98b7316c3614ddf963e2e244294ddd965218ac3ba87bf083e1c2a6edc383147936be30f8dae9bb3327463e86c0967b038459e4dd7820a006a6eac105173d34ce1178d3298f308dc2c6856b06020e0c63c4dd381ae33da585c237161529b63368a6c9ba30e0c2b44dcf870200f41df4dbd83fa36f2536c67914da0bfa6e6cb5b00b92a161088a849b97084411287c08bff0e3434085a70a562f5c6e185fe92ff169c295897e9b9303c41748459087e34ea0b8c1710711371e377871101e937161f885489b8715d42b781e517f137061158c629a6302a46984dbf843e0bda14ac2fd05fe046c65f4245852a09126dec36f0a8d2c9e03b818502fa00fc24d8b269b6f214c1b288469b67089410887a887630ec41c84db181ae35326d7c5670cbe2e5a0a7c041029d369629685dc8e1f1c3c07b443188620f020f7c27303dd368e02b83a688d3065c2344d9983f617ba698c0ad0a1d335e66b8d309353137460e4497935213fc24b817e9b1b110c05d846a9b13082410c87dc9b0f25ec4284d858f9225ec42647298e5206fa6c1c4cf1a592bfe0208afe8bff17fc2d88550881b182c55641a5881a06940be4d7f841a35ae10f87dc9abf12cc4b44d4982021f12699c0bb137d34c669d82e499eb2eec4284ccd81e6244a3b7c76f0e752d8e2038b6296e307ec1b2854719762d7c28f852116e132ee1b28aaf13b12f3e69986b695372a6c5e74ca5805e00f41de4c7783ee1b9a615c0490291300e1d189a500b527be4f7825e962f003c00c8b1697d3)) (q (ReplayFast.packedGroup 6 0x4ac097853f0f062a9229fc8bf00d60c1c41d859f0612200445482c101560c8c32b85e31b4e128422f8e7f17f6241a28bc1411d8201ac183883b0b3e1404184880105c222a445f82ff06020a8c1178517154a0b0402980ab04c204d432b80eb01b6179c3924517826604dc3ae805301b632fa0a0c06b061231344004091822e06c4099406b80d6237445f8ac30282024419985170cda283c29f451780d62b0c46e814101220ccc45f85170a7f20ec0738cf3115230fc29f82f105be2eb400e87c08a7f088442a451780d62374679814101220ccc3f08a0f0436315c33c82df0f820aac01685b50722287417f82fd1196043c115847b04ce06ac16b41d1852e221a035c14101220ccc03588e710aa2e7c45f81d107871b7446a41d58d361a6444e41d181ce06e425988a90272117c28880490046029c17e8bad0456256c41d406b917e1a2c29b806b0b3223cc41d86df11aa12c40e880d71da501ae0a0809100d612c446a81d508a2113c67585e7073b1b7c47241d5895212ec34583331152199417f85210a3e044c483836f01d6116a035c14101220ccc03580d705f207c454082fd08ae01ac075868b03aa23a4137ca83157d07561b2836b0d160ccc45487e10826028462688790daa199417f8a2911ca317429c8297182501ae6ad868b06661f84376845908be232c21c843d06d60d941b782ff05fa224c087822b03aa20ec16488e9068a19fc20982d700d61b2c1d6826e85932afc3608e2b0bce39020eac33305fa22a41178ed083a32b6429f845e8283200428b88548123024446e8141100225746e5414181222b0c45f8883035e22a40a088d5170e11840c0c4b301ce04e4099894f172628ac2868a17073a029c08b802307ca0dcc3b0878f0e021b940c084ee82831b746b3409187863b1c42a888307861f840488587103e22fc0a0880101ce06bc09c80491b26256a048c141117e220c048809903a20be442a82c9103e075436e86df0dae239c47288e90e3712fc68442c982d605e46a5893e83a33b341e141418786220c3f081c7059221540e881c90426367c082814112d61f444ad43c390aa0f0c400851792ba25ec7628ec8878721545cf88bf107616646ae8537110606bc45480e7027230fc099813f009204644b688931196366c4f5825b06be0dac38d88d508fa1b7c28b83c28e3712cc13185110cc62eb42a282990c961c6c1624d9b81ce16646ae81af115207d43744b9f973e207a478cd5d04c2096c029822f1b35220e1aa88bf11e2220c561cac311b9220e15e88831acf24bc47348f1917e0d5415e888311ce24bc45f8355057a220c47388bf1ace235436f86d711d223c441d8ec7859a2152478c8e50bce23c445f881f057a22a455f84a1097612a46b88ba91722241c05c8da71d96392a6b3c68b18ba0b5442a4c5d9a0e2392441c6d10dba1b6c47488d511ca3174400895d1b9623744798bb111063b2c76348838966220c4728d671722195c28585110bd206ec5a84dcb9b9633cc7644d6791ca107421488a911e22e4449e8b510366143262ec8e511523b5c2118429083a3b5425980e70372253c6ad8a2b172604e40998023022e32743608c33067e0bec3b186e7125231740fa8d6704b53b5e50b8ed5903e3b1c5968eca942f12cc50b4ed39b3e2152768ce2b120d3b3e4ef87749d9b084c42a4ecb9d8a2152764c2f9020a1f02763c2f905e20b7449f4ec5843e08343e04b9f965a25ec49f8b9f0f81021e19c86850b32318c117899f189a0c9c36081130b9a09e459087450e82021c04587b7058218aa58ec22f163a09e2761c69f0d3a22724f2ca250d5a0fc473e845113c90e4e24083929d8324bc45f4e31804e0dca3c2c0eb13d51d262d88e308e371d243a787010f0a06d438d457d93be1b0414c857c9d7f06f40298511015a098275ec79f06ca32da746c237110d39f66d48e7c9c1301b42d7826c891b12343324ba18b2203b44fa81ff03ee3a341b58b3d1c1128062958a008277051409d847687b72cb44bd8ba107b53aee07d810101ae289c3d44eb9857e0b043834cff8896048c23b4cfd99fa33fa75bc30105fa065c08f4eb58676009419c899f18c6268436080bb03b22c8a459ceb5065622ca75ac871065a2032637c621046a15aa48ac237060223ec0cb87070e2e163c07680f301c2245408f852518dd3ace02b8eb18582097a48ac23711f60c0405d819712293abe19c8c5a8d271a443494ead8712046c5384eab8d161992237c46f071d2d8e08c843b08d62c141808a1d045e08dc119819b16c60e240298cb30ed136ee6268dba9c43166c6ae8e2116be036c736492181d6248271fc58f1c7d3aa64ac82149d4f0b0415f893c9c571a1c715433d9446205a0f7c2fd063e08ac0f74195867a0c840ca86c29cab186472a4ea58c122c5a751c5911ac90cee19d831f05421b023fbc67d0fed3a8632389c488cf10ec0b884e70be2241c3b5811b071211aa0b8c43b134e119c08d81709d3f1afc362829918f932ee1b2859713d603840798e6d1975053e021814e9d3b0894108835a8f67195432b85c10f65398e19b8e629d3716c4218481583f609823dec18d102918b620587bd0c593a66733885e9d2f02fc3324e078bf6381a74ac5e711793a4e10b892c9d2317c43448ca899ab07fc66a4e8f820e03fc3d54e6d895e128c22a8e6c987b) (ReplayFast.packedGroup 6 0x21b406b810105d21f040f880728243058409042bb8bfa01ac436809309422cf445487e1091e0a4c14781f104fa1b44174809f11d203cc0508bb5197e318a123c4211002207c1e7883b0392024c250877b11ca22a43f0817700ee01d43df87c1048e2774090848f013e09f42e482ba8243061c09081ad09b214342858429154d1efe2fe853504fe17742e4c6170d261eca0eac06b10da23540ea44218842172404984a10ef62394035886d11521efc21088bf13ea117c0f8835f11e6207c26484cf113a16fc4968ba111b923ce035832910d9235626788d48def10a41608656884301ac49f886c880731345a789dd0841024e45f877b11ca278447988dd0126100c2578ce8880701ac43689e111ba1dec47988e513ee239c3d98093140607dc0ff8b931152100c6758baf1809100e201881f00d621b44f088dd1aea20ec3bd88f30dee239445483650a8214f44498deb142a10ec4008a57119528563488bb1176a2bec50a8b69037a39c252bc1c9061a01b42408152812701ac436877b11ca278446e88f313ee239c201881f0f661bdc45480ed01c203cc40081c902fe05545e38093150239b422b836b09ae37aa049c15500d621b41718d7510aa20ec1e78333012527de25885e714ae05023d9c6d111d10506258814088071dec4f088f311ba22fc20188e911ba27dc3d94a158de6304c49e440380d621b407884b30ef623944a7836f19d22e4c5158b3d115228540d981bb15b6327428386550d82193414c8402942b01ac436877b11ca22a4288850d0852139464e8bf70d8127de3bd88e500d621b42f384b914c1278645f806b10da285440f86f710aa278452d88e693c301ac4368b890c16358c44e8079030a07241a9880113ee2782561c0f305cd285603589f910d909c6036830d04e11bde3bd88e50dee167c41d885511e6085c45f857b191a2e1c47346f78dee23a406b806b10da28943d9c6d111cd1bde45f806b01ae21b43bd88e5172621544548bb5142a382c5cf8ac30a2212cc40f87b311ba280c6ba81f7107631dc40083cf06661a445d88c630dee1b0263bc13919ce195c32680a5193931760528900940701ac174886c8f67239c035886d115214dc5dd860b0f66075415e8a0313c12b0e035886d0ef6239445f8bb5142a382c56180d7172622a421184290a06117c59e8bb116521bcc3b28c1306e600a41744c1399aa2e525fbc2e918ee30ca5cfc8bf170f01ac52d886c942b01ac43688bf0dd628540de8129117e1dec47280d71586141422f8507035e2ed45c988a9010a2ec44808b690caa0fb46ac4a15917e01ac436877b11ca035c561850508be0d7c59e8507176a2e4c42a88a91002285440f810101f61f045d8897503ae2a9c47380a9081a2da432a88dd0b820fb47424a1581ae01ac50a886c95872ed4035886d117e035c3bd88e5172621544548bf7158606bc56d81bd085234c4400850b09621ecc513883b0d221b0c199887e95b7327435f8e9f1456142432a4ac38ef6239445f8bf7176a035c5c9850f0852327434886be950733542f84999993a3a7c327496b89ba220a49fc0ed117d1efe3df88e68ef724fc3bd494180c6345249fc7bf0db6239a46ac329103d1efe035832b10d91dee45f86db13e6239a2e4c06b05ce21b21cec35f125905062f38cf080d722a40358309060e200441d839d11aa050447286db0daa239c4748685189a27745268339133e2df444186c1022613743c185c10b92173456c86650ef60c9a0a0c06b060e20ec1848801073a23540a088e70da223a458588a90f7e3134348833911061b0426e861b127e355c28847bf894201ac183883b0f1f0c2459b414182822152365c689094a1aa20a0c643073a01ac35186e10612200446a86cb069e0d240a084890d12129444e86a90bbe179c46e822105162784149863d103e27a449186690cde2b6a0a0c9410f7e190c1ce806b0d461b8435c830910022354183883b0b3e22a40a08b290f1e17ac3d28ea713311efe1ce88d50d0e178c56c88be8d9701ac1848801073a23542df86cb11d21b5447287bf128225ac6268b2892d70e7446a86cb11d21b4447386d511ca215434484a50d52177c2f388dd044214b42ab835f0c4e22fa4a0c06b060e277441d47bf80d60c1c41d894113ba1efa4a0c06b0d9623a436888e70daa23941ce88d510aa0f54761834f06921a24252850b0d52136426d85df0bce232c46e867f04421b342eb828a8f7f01ac183883b0d9623a436888e70daa23942cf830910020e7446a85bf11521e3c2f587a50f6e18bc32a8c4d1d4d1e3e32686570c5e0b043db87bf0f4a1c2c25a81b50a211b2e2df806b061220041ce88d5060e20ec454878f11ce1b6c34c88e5110613742728b0b165224fc28884a10d961ada49fcc63045e267c08983390d2206e40de8b5691071a444a0478f8d7216fc035830910020e7446a8307107622a435186850dc2190c4ee83390d82299c3c1c62b0f7e13742728d570eea12d428881bd0e15060e342842903051b2e2fe8854873b0e7436e88e68a7f277437989130a2f055c5a3439d873a145c36b833911d1145e760881f00d60c244008517117e0c1c41d8501039e05043458c670a7e1d74089859f05c21b2c160805306460984532872f1b4e128435485e704091b2e4548bac8a7f01ac184880102260c1c41d859f1152))) (q (q (ReplayFast.packedGroup 6 0x1f8c5ae830f18ee1f2c4a987de857703b4009800900221eac15d84d91972108215dc7db0026002400887ab0cfe011c02183bb08f6325c3f241838026002400887dd1cbe1f24085848702820e4c3ed804700821f5402184850fca12c465c85111ab6136420a81830f5619fc23d86790872116422b80d701d60d7c17b82f3077a07c4183857b0f963afc5d6819b0575060e20a84d90962011c02080130012010c0088685157e137427283e903061f8c24b843918a211ec017866d0a6a0ef41af845f01ae0bdc0f889710fbe1d243d345358b6e16c43e587df11f61af42c144979ab6011c02087d508b2115c33280eb06be135c1de85b10fbd1216085848707261f6c02283bb18c61a4434988830c2e13642428675087219ac68086650ac200ba242c04318a200bc30f86db0fc50eee009800900220f8215dccbf17c5091e33f847a842b016457241d180b238b44e181d104b90506085848702821f3c0098e5f077604bc0958113001200443ee81b5037a0e4c3ed80450faa0e543e48b93042a1f2c15d8247090a1f844e487df1aba07d465f8bad14520a6412f44858faa23ec11b825f05321c2c3818771070e15a4331852317850aee02285990b1a0aea123c0450faa097411b896d0fc235744e487de842b010402282468283004c72f83bb025e04ac00480110fba06d40de81af0216011402082e903e21f24243814105fa12143e584970faa16bc2da802f0fbe37a472e41418026397c174811307261f6c3ea800900220bec0a082150de60cfc3d5830f0daa1f8a187c0450b22161415dc7df13921f8210ac57b03e201140208d3b19aa1f2c3ef826b13920b6415d41418666004c17482e107261f6c00480110fba01143ea830f02821f9c29a833f0fc21bcc4e48214861f1f2c18789ee8283011402080130012004436a86d10fc61f940a087df12a61e9a29ac39503e21f543f3833f0e161bcc3b88d3b19aa0e1c3e587df0ad216d448f449784d60b343e644858faa07e44b643bb85fe0c04009800900221f7472f87c9077610463f28013002200244cf83e0877706f43ea81b505461c0c02280410026002400884b11ab625d43e787a712b61f2c1178cbf19622c021c9c10b08c212120a7c3890ede08fa086c1bd1c21042e1dd814f0026043472f800900221f740238043021610443ed847309b20e4c06b8047002600240088c891a9a1f22208c0d7002600240088abb0dda288c3dd410b821a0024008810a8777053c009810d1cbe002400887dd012a011c02184110fb611cc26c850d035e06e43dd83bb0f9e14d433f84968a6b011c00980090086004423b87c908722a321ddc0090022004c3ee810d1cbe053c023804308e6136428681b90f76142c20a81b5037a06bc04a80410faa125c33f84770f9219e421c8d5b05e60bdc22b8459060e07c41af802702621f2c1dd8cbf14ee0972208c08d012e02542088946886b03a44dd44118026043472f814f0012004420887dc88431b443f244118dda004c0048011160a13843d586d10fca138c21d81190daa1f8c3c58a1d0026002400887ab0da21f943ea83350d1639ec381414f8026002400887dd021a397c0a787db0f9212c458287e509c20f8636887aa829f011c021847309b2004c00480110fba1f2425887e5029e20c41c9c67f0725053e04a8047008619ac368841082972c1408c8a068277045c0da8132821b004c00480110fba010402187c9029e1f3c210814b02a2035c08682e90276128425887e5061a0f0e0f88097002600240088ebb0fbe1e9c5c48d630c160a044c583e0827700240a780110082010c210814b021a05ac06b815100261f2409487dd008e1f541e186ed08b228ac3ed843908e604ec26c867f0a161f9c0558bbf1a7e2a9a210c013002200243e4814f0f9e1f740d78435078603c421044358026004400487c90fba12cc210c1c90f75053e009801100121f243ee804100860c240a8814f035e072406b87bb09660f0e02380430dda2aac286439391061f9a15dc02f0b0a1f8a123c95b0f99085666a87de83ab0064140406b91661aaa017c02f117e239c03586eb10d9061e04981f905c9024e3458af30d5607cc4f2402f878601ac4368093094200bc4ba88e6805f01ac436802f05ce0b9436888e902431a4475a402f80d621b4548809300d621b446a806b10da0ca421088010126075440f84c9113a21542fe802f066604840c382cd042a1f0436880fb11d21a445be86c31a6a232c26c8a570896048c1c889b908f5061e04988bf0ef62394035886d066617f42508b3d0b7e22a441d859f030e091c2ee82730f661a445da8bb10d860c9c26e815f16521c7c39085111a761c1c75c8e4c848f01ac436851b0a5a1b4446e8d7511d2151c17484531bd5061e3bd86d10c8104862fe842110020724049877b0fc2005429a827f0b9217740d2864100ea104a017c09303aa1dec47284211002207c264889d117e01ac4368855048e0f3c41d859f0bfa0724250850111521f844ee82bb011e061c21a81210b9205f44ea85d903e2319417488dd0b722dc4449802f0f82075c29a827f1ada177414787030c2e0af4618402f805e32941c9814a8bb31dec472859f0bfa01ac436809309422cf44548291052609fc2ec82bd0f8200743df825b04c232fc21480a30a211efe035886d05c6314c6ba45c980d6) (ReplayFast.packedGroup 6 0x23dc45087e504d634341c9839111a6223c6738d468fc723645b688f71a1a1f8a3f2c2cd10a11f8e3f1822b0486071c17e833310fe21423f1c7e50fc6234c18688bb0fce1f1c44783651762220c4cf88511cc60b34133804907460e9c2328427110d1f9e18681f105d20b9406b80f1103607244cf810f02920124036888f06ca39841d386450d251f962c888d30fc71efc42847e1975e03cc26b4613846e0c0447d8197138a365414c80a51b390f6e1c1838d17ea233200ac01513020bdc71b8612801300241ed47df80123a723edc0091d5d1f5e0048e4e8fab002462d42db80120b6a1eec00907b9071e00481c685af002416b45878012161a247c009091d0d5e004835686bb00241ae47d3801225ba1adc00906b50f4600483d08fa3002443e44138012104a04fc009013d1f3e25886ae8f9b0e1c60c47cb9d2a23023e1c4e5177e1432363c6670ce60bc418383090f521b1c3ec47338e6611da363c0090d220ce41ad835d06b2318c4cf88fb143a08ac08781410f8611ec31ec61709b21b1a2adc55b0c7900be500802e8f8f382401747c18fee00ba1d6c55b0759181e303802e8f7f25f401747b39bea00ba1d8c55b07611dee6e1802e8edf25fc01745ff8bfe00ba3a4c939005d16062ad85808d0328c4017467d8fae00ba320ca9d005d18ee628802e8c6f156c6b445778aee00ba31acd01005d18ce630802e8417082c0174631979600ba2ecccc9005d05ce0b9802e8b932c1c01745bb96ea00ba2dcc983005d16be56f802e8b5b18c401745ab99a600ba2d4ca51005d169e5c6802e8b4b2e9c0174579980e00ba2bacb67005d15ce5eb802e8ae32aa401745538aa600ba2b7c9c7005d15b64e6802e8ac326b40174535939200ba299c977005d090e121802e84830904017438d871a00ba298c635005d14ae31d802e89ff18dc01744738a6600ba208c56d005d0ff633e802e87c31a0401743bb8b5a00ba1c9c5a9005d0e462d7802e8493169c01742478b5600ba0c1c55b0fa105162ad8248828315e4017410b8ae600ba04bc571005d02562ba802e812715bc017408d8c6600ba023c531005d0116295802e8087156c1c840418b4a00ba009c55b0b7500462548e7e801301143e78013001200443e4804113f21eea020c047008a1f3c08581cf00820cac0a240418026004400487c9008a1f3c02087d50086268c1738ac305ca1f1c0a4830d0f96024c09083e10fc9011e02287cf0216035c5128144808b025c04a808d128e05043ed810b0026002400883bb0f760e4c06b824711060ce434984d90c2e01140178b79030501160238045008628e2123c1cf0fb6025404680470026002402180110f5613cc33f8473048e243c23d847d02d219e43e9817f07fa128450888fd0fbd0e4e00480110026042c1c980130776042c0a087db0822397c08585010faa2f6c3ed8047008631344cf8c6311060ce43498be1022613645e682a50f361e643ce84730ed61c74383847d02be1f4c19380550b9a04e43d280ab090b0d841d044218bce351a208c041008611fc0e9830902a10eee0a087db0216011c021892f0fca0eec44184d9082211fc23944118216050449787e50776220c3498501008a01043ea80130012004472f80e7189a318c1528be10f4e1e744ad8707187e1f2a0a0c10b00260024008814107271b5c3d541418012004400981410f760b841c98e5f061f04644cf41838dbe1f8a0a0c1410f8e042c0e9804100860c240a480d719f6051636e87e482830464741841082170c3c1af8013002200243e487dd028a12cc0a081290216025c0238045090a1f3c0788d5f167a2b1c5c982e90fb61f940f8802909021e9c0c187d30f9627ec1b084210fbe16fc36d86d10c1618fc55844858026004400487dd028a12143368679149a1f9429a84ff0fb514d6023804308f6136444183ba89ff11341dd449786122c0a242c013001200443ee814106121f240a284b302160bcc17880d70dda1f6c24087d313da1f7c11087cc88431f5437889070e2e0f0e1178eb6848f011c02184390876091c3ed430f8026004400487c90fba05142598141008e01040218a0b0fb6253c22b80d701e210e43e7830905e6052433681af061d0516009801100121f240a087dd0f7605143f284b112ea0e4a187cb0f08f50516004801100261eec3e4814102161f743ea8393061e1f6c24087d307860c343e58b710fbe05140f882e90db61b443f387d50fc62c2c210802f0c3e270c02b891488431b443f38047008a2aa430b8692828b050408584810fa6004c00880090f921f541c987dd07860c343e58b710fbe05140e486db0f9a2d4c30585590aae14ac2dd43c382820e4c0e480410086052406b82e903e20f0c0c187cc878705041c980d705d207c408584810026004400487c9012a011c0218ebb07861f7c25084c9099e1e9c30586d108b213fc1be8af51c190e4e0e480410026010c3e78d4906120522187c0090022004c3ee844d07c10aee12d80a504b9060e0228041129905061c987db0026397c085800900221f740a087c9090e060c3e780ed146a04cc17480210576220c21084b1061d108626c80ed008e01043ea80430a222a3422f8415014e10e4331835f18a20ef4017857b1cba1af417d8566861f1f9407681331106045c5c9804500821f540098009002212bc28187a70db6)) (q (ReplayFast.packedGroup 6 0x181e258889a8b030b641f344ed880e102c2b244179812332c25a8ca687bb105c25a8510869b0ce4303426f950617ba0f7c33903dd021e4b889c307322d82039c3091ba9002600488bb103e20dc42888a1010e1ff40c388690612375449780731232206a043c08711760f74094826f11b6002440f883710a222840c3848710d2088413a83391106011450e84d9069a231c5368a10810f021c46b881f106e0f7444785a1117604a413788db00121a2c45088d30bce2afc2508da7035e0b221eec1291176021c46b8009103e20dc45084ed07ba234a276c26f11b622ec40f8837010e0e5413a8b630ae6231a137c4ed04dd061e195818689db1ae4004868b010e235c45d881f106e22842cf86e918ce24bc40d858117be392c39387fd0d5a1aa411b89dd189a178c17e8301062604643ee825f1d723a9c3ce843d09da12523eec009103e20dc029812d00222faa393c009117612a4250858117be021c46b881f106e24bc40d868b18ce167c4508e4b0ffa369c11b89dd189a06bc180875d022628bc2b386650c3211445978bea8b030024345808711ae22ec40f883718ce167c45085370bce14746b88581175230d433246e9903e20dc04388d70b3e002434588bb10a22284633892f10361ba41848dd51af207c41068bdf172a1f742f38d7101722ea46bb86a88dd3002404388d71176207c41b892f1036214445087fd07ba234c5ef80450dd20d34508807306a2214403b8009103e20dc3518b271b4e05f4018849b151e155a1a6c851001222ec49786e910361a2c40f883701ae1c9c1a68da70942287a1a6c34d10a91ba65818cf30e4d0f763458c670b3e179c6b88ba90d5212846d381af0dd2036c22a8cb6810f021c43683dd04df09bc43443dd9036214400486a306121b546608dd500e60f72137c8bb0dd60022043c87d10a222ec3fe8009103e20dc4508087035e1b5446d875d110203b413788690c62234a440c81f106e2284621813884df1a2c3cf859901b632dc22a845304dd0b263ae813f01b63af2043c0870daa236a043c8bb00121a2c43e87fd103e20dc42888a10dd6369c43484a1067218c455f8a6718c6277446985ed0592124c043487d903e20dc36a827511b521b645d892f001120c619686ac903f0024418885102d6207c4348d9f060e25ec39348558b0e05e46a5481f90aa1ff440f80ed117521564288009039237bc1e78869159e0024195868b066625d4250893a8017002c0808077034920ee2db8d049063206c49788ba903f289400447f7841209041dd8cd08f1f185c0a043f3860e0fca358c2410f8d17462da89d0819f033c0a643e7861a297214fc041008a1f02135c0450cf506de19c8aea80e70b7416f87dc801323645b687f7106e06dc3fe88bb001212842cf88d904d621a4428807301720b7c1f387f505ee206c06b845f08b20d7c331829f11a61b44305855711b62ba4022429f8b3e11643318a2b1cfe024461f88a10d62357467481f518922eb44408287120e0a7c2e846b18b3e039c4f5836b06de30fc0488e7f172a32fc753825a87cf09ac4348bdf03e21fdc41b81b70ffa22ec2cf88d9114223dc6ae8b4280e7214413588691afe21441f381b70012236413588690d621f744c0807302111ac6428800911b21ac426784c900ee2c5462246b1803a1fdc41b81b70ffa22ec450881b01ce30fc589883a87cf1fdc41b81b70ffa22ec46c826b10d222844bd8de10fba039c00e8c3f162623da0dbc26b10d20c244ae885112f60f9a004c83111b200244698b89114e1a6c67a40099062236442a869b0d6e177c13588690fee20dc41d88511062215400484890f1e25ec0db895d07cf207c6b541b787ce1fdc41b859f11762ea440d87fd1aba039c4508b0b169606dc04886b115c100263c7800890ab23644538b1517490f9e3fb88370b3e22ec5d4826b10d222841b585430a92198c0f881fd1616115c25e83e71036195c72582c1049a36e43fe483191b220c430788509077236436888da90631fdc41b859f11b209ac43486d10d6e236c339878f1062234c6c3826b10d21fdc41b878f05e207c417980d711762284393881f0ffa27ac1b78c3f162520c646c826b10d21adc33987f7106e1e3c5ee82f090030e3467f47f791b209ac43483071b021fdc40f880116d9207e1358869020a37e2400c26b10d20c1c6c088bb0fee1c9c0b587fd1002234c507866d0cf20b7c08482ab072616d4447848700861ccc65a88c6900309ac4348d810fee1c9c0b583071002177c42882cd11fe368416f8108900309ac43488d9060e36042c888bb0fee1c9c0b580d710020bc416f8109005a00cc428895b059a0a4c2fe89db05112006675836f06d622840f88d89172a151405c86630a422e1448347f784d621a41838df0836f04e409a81b714511f9e631899f047e044c39b47e586520b923f1c0f105d11e46115814084d722ec46c88f716da09ac4288bb10d22167c46c88a104ea318c3498339110608bc30d8e630e760ba41738a2703e2093c19488d3008a182c2ab85a506be223c1d384270f211cee07980f101c22c844d8832684d720dc3f187fd117603b446c8b6d11ee268c174826b009204d451a811702321f9419c8aeb0d821b0c17e862317c2076439d47e5914219845f38bda84d720dc3f188d911ee370445d87fd01da0ba40f8883716da) (q (ReplayFast.packedGroup 6 0x2e7246ec4ed1d4d1b8627686e091b713b46dd48d989da3a7a46bc4ed170123562768e2091a713b472d48cb89da39b2463c4ed196d22fe2768906917713b472e48b589da3912459c4ed17b522c62768d98915b13b463e44d789da135a14ac4ed052922a62768aa6914f13b461a48a589da339a450c4ed120122762768d24913713b45b7489389da342a447c4ed18fd22062768ca890fb13b465f487589da2a6a436c4ed124921a62768c4890ab13b45b4422d89da08b2428c4ed154921262768bac906f13b45e0482f89da30ca40dc4ed181917be27685ee898713b4261480f89da2eaa3ebc4ed12790f3627683cc8dcb13b437246f189da1bc23d2c4ed0f491dce2768a468e1713b4385470789da1c1a381c4ed0e05022e276808a8e0313b4380473989da25b22f8c4ed0be11bce27686f28b6313b45ab45ab89da203a2a6c4ed10e910de2768a2e880313b451442d389da24a2156c9e3055a09d42d842ad8b620b4c15681f113c61a6c34c8683080220ac00b801916761f5c19c85ab167e2c2c1748c63133e1a4c441822f171e186c39d44018b620b4c41b89e30d06199c338866f07c610242d3840110be0ce42d1834d13ba267c5da844d11060104087886709b21374437847b1bb63762200c8370b4e10242d882ad03e2278c34186670cde1ce417282e90652035c4268817069a01e4267854d0082061420081cd086d1ce620481f105d203b407080f3176a18de631899f089a08bc4d945b18b6218da359c393069918de41b82ad13c61a6c34c866f002e00645cd87d70a9e0e4c2d98d0d167d16c62d889e3055a085c34186670cde18dc36d83391c7a0d3231bc217072616cc68688568b630b4c41482ad03e220cc2d886b30c6d1b1e2ce882c8c6f0ba43f280d7101207244ff88268b6327d43f542d3855a1a6c34c86a3043618dc2d882d3173636cc4ae87eb0db620f42048423142e202459684cf10910b4e27686370b62278c169857b055a0884108822503e21e9c05c895d0fda0164716825d067209d46268a1d0082215c160881b197d16c616982ad0436278c34186c7105a09242d881b710791b1e15689e30442211c13a82488c6f0ab4110884c85a70ab41108211043620dc34d86990ce619bc351854f06be1f5c00b895d07ea0ddc2048739035e0d441798b2d01ae2134169894f101204fc3f442d3929e2042156c6c7055a1a6c34c8b3b0cde2dfc2ab837710be15442bd835f13c6199c33882d300820e4c437882918c61a4c115861702820e0c1c7839f07461f6c211805908fe1fba237cbb1176a0f26211839f074e015c44342d38d8e0ab44f186830db60ce431b42ad89da278c34b86990cde1a8c3b986db105e18244f485570aa20d7c1bb83f50af61024156832910ae211c2118bb517620e7c1d382d30026187c1258c5d0ca90b4e2768393104e016402b8887154e326a156c6830cce19bc1498291059a123c1698353069e0d2c156827313b6004c39c8141071e049467e846f079206b22b6c4230ad920be34d86990cde005c00c800f06ae20bc2ab477385ce278c09082e48d8f1b1c33786090aae0fd4351877314260c24424c3510e711b1e4f1869b0d32005c00c800f0d8d20de34d86990c1220be3058b1e903f28fc3fc481b909e08cc7468a971c66211a400c35310a914667438da6859f0b3c28c47dd84362522393c4ef09da1e6c3cc876b0f4a0e1c72a42f584360bd2276c72709da102c3ee44ed8e4e13b445847fd897220c23eece6f11691c9e3938bf28e9b22bc08546e998b226620c0c1b903010cee348833a8dc3063455341958d220652041c08319750f6634583d8831706340c5458f81062dc210ac58f04291b7e2c48c6e8b43168475946dd8496340a2c0c5b70b011b6624088008a0316cc55144fd8a021b82243c501090d134e28084d289a3140426844378a0210da219c501086513c628084fc89ab140426a400989e200220e9c1d3001111fe23f800888fb11f4004448389060022279c4f30011144e28980088997132c00446d38da600220e5c1cb0011133626680088daf1b7c00445158a2a0022367c6d90011102e36b8008839f073c00444098dba00221fdc3fb18d1101630485a681130f841c68094810702242ce8409105e020c62c85df1092101444d4407842e00ba202c407080a0e7c1af83650aa62292044c40b01120022205c407080a102c1af86cf15ce22b2367c409105e020c3678597114a176442446cf88160d7c2038405073d102e44d8407080a102c452859715ad102e204882f01060e4c37488b1008a102c20285ab0a9e22b42ef859d0c99102620384050b460e941cf835f11360d9445286cf001210245f988b10dd312c461b44098b46101420383a5073e0d7c44d8365114a1b3c00480830812102c73785ab0a1622b422a8c6d04b20ba2367c6e90d9e1c9e3488bb88d9f1b3c45a46e9916239bc45a8af3010607c412c8045081610142ab86d30bbe194445645cf8b46173a303c11908d913b620484050c0e142a041c89b0106002437488b509da14744528c37094212c4458869717762122041c08301131b7c45640838b0a101c205856b0dd222d4276851d0a4a08dc04480830816101436888b10caa0b0c3a6873106560b9c172802504051ba6276865f177113b637488ad0b0a13b2374c6e90db639ba374c6d51169) (ReplayFast.packedGroup 6 0x1d7a23cc58908f1288e06c887c943f0d7c53e4a158bf2390a509c24d0c9d1e4e3c98a690ad2046c21b40c3818604642234901842e2404694449f8346127a501c03b02a520ee168883a92e325c442d4a0180c6346a4ffc32b098927de036848302a127be2708dae93d31aac2f282e5125222024f2c4b104dd278e46986648b2b11cc12080888abb08ac2bd86170aba0f842ca49c98fde0cac402474180e20c3c3f447378d560fb41ba407180e2119e226840883c3120c560407190461a1439b880d089a0c240e986d710420ce44cf8c6311061a4c5bc8bb1021e047408d84631016186c3328dd503c2205c3a08c670142119c0a4814d1b3e120c03844678e6e203406b810501fa25943dd81d719e620744f3836f08cd1cde4e48737139b1b6c4104737902e1a8c4e6844d08763434441899f0d26318c6f58bb10236186c0f08441047e03cc39b49e18d1a1e024eac5990d0a1e7c73588c6939b11342048823030e205a4e4c823138f2bcc51282e30241271605588a90a1926e673a82110fb126ce3b585f093630b641aa4907861236b2482ce2b157e02ac2f385ed113d23ce36d886e8ba30c2418387ea843b08742e840ab8156143245bc0450aa1218e3808bb68433086452440ab8156142a328c13311e604d21e3c68514ce1b0417f861b03321bc456843a1897612a419c8a1d189a299c3498be10c360aa6378879c831b0b7c45b40098232045c004818d10e6226402c859f057e0b04443870b07421d9c200825d03ba07d447189b107460e9447784190c961a2c35482a906e90e8600488631131002644c80590b3e190c12582371a5e004c10a8e3f09be07c415f83c7022e0024385801d03fa00a43b888e3074219242b3851b11090f1e09a8025046e362c46d4009821e226469788d10c86092c0098043046e063443982bf0802085442d852503ae01642cf81f103ea238c70385670c920e9c1af85550ab219a433a86770c16183423d8a1111de34b426c8e8f0012248c412418d9132167c4d6818d046e085471f830109be19420c6c59f135a226402c818d0232330c09a830101b203b443e83c7058220520c6c59f135a226402c8905031a238c08b8113102a241c6ca49ad83f203a417449058b3e226402c818d135a1ce412e825f0ca307cc15f8400831b016409a813705fe0c0406c818d045e21f406e80ab12090f1e02c8119198604d409b830101d20364119822f12261bd443e87b90ece0b0405583a706ea0f1c1f6862f0ca1218e08c859f009a045c43182331d1a0e8c1b388c490c7167c0268b5b04ba0afc01488628f9b046408b86f308021dac3e649b191a20b2c42085ff1132016412f82bf110e272c47b49ad82322344089859f00a60b0426f8323045608dc37a85350ee222641c584270b9d26666798b2d1d1e38043d5498b85fe0bf4089822f0dcd1176077836f08ba36f24c1ce2b17521aa432f85431b7a0dac45f497f888a21f24bec45f06be0114744855692ef07f45a4497192be37544bd87aa8b2b011404b431d8b2a35744bb825b03ea362c489897109be1bcc4be843d1726128c0968457063a0c0a4bec8690cae384c327497792e2165412c8b9516e62e4c61d813b11b925c62ca84df1aba11144b7825f03ea0afc2008cb30e05137e0298eb0850f08bc2cf8d5d0e72137c1e583c7172a1784126824f0c9e111409a80db050d137e119822f12e221f437a81b51136143470584df117d25c621f80db17e22e4c09d87d692df1114130825d057e0b041178401195e21f24b6c67905be1cca4a9cd9515320c02400c64317a90ef62648d82859723146ff8807077a0b2c41280e7125e23bc2048abb03010ef64a9836511320dac1af8dff100e2004477840917aa0b2c2c8882501ce2aec25981b9142e02445c988d10272143420a8727071a01241c883bc9003254c1b28899125e20944b6885b1bfe201c497882506de0dac1838213059a367c06b8e8f100200446788355089e0ccc34582ff0cca044c26b496d8bbe179c42d895911da084c1458d9f0b6e334474781830481254e6ff880705962094073845f097e12cc4a0494d8b22179c675494191ee23ba165c307165a259c6888e8f05f109b62cb83650a8635142a489930cc6148401280df08ae1bd425584bd0ee5051610d830b001a018c4a0826d059605124a4c92f10490bd618582f48d5f040407d87aa84df36a450486ad14ea1abc34383ed04de0b92025c2c1009609823a0c7030b621d042498be48e3f0ce43488b211226176c4d0871f09260ca40af4947861233cc4af8e030f9124fe11085a4927b0cb465543d7808a16941eb8556927738a4147493992ba1f22458c3f509a1064e01281f31162171c192831f032602f4488492999aa14ec33280bf05cd249617383cd117e14a474b491f81e2253a48cccb10dd924563b6879c921f1674211821b044a084417582ef142207c43d38827017201645a68b11088a09741d382c103a221f408c80270269241e160887c920302c413345fd8eca17c213fc27f0bfa0a2a236c76306e1013e1c28423192611ac236804f0886138c47ec9130de523ce051885089db13b4748426f89da09ba0c3c4ed030d0b2627682c88fc313b43f0461389da184a478c4ed11e11e0e2768782830313b40c0453f89da14fa233c4ed08cd23a62768e7c91cf13b475c48e589da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34640908af282eb001c4ba8842813b001c42180c715e603b407080f305c6282404e8189117e17c40ec81dd0e2a0bf4180819715663aaa003c41b10a605d441380c701ae2c0c18487ed01ce072c207841b10a6031c06b82f705ba0b7c3d38b0306121fb4229885b03c21a2c0038175104e125c1bc88470b4601644ee8c4d08ae0e8c1d3843b0706221c2d4842710ad114e063840f0d4a035c0f0841b10a61a2c003804502ea209c58182f7061219b431387ed01d6039c1a6899f0d26318c0e5857b049204b41178abf108e29442e088be881f031c0f0841b10a61a2c0038175104e07c41088a85017225743f680eb01ce072c505884f0b5e211c2d18a6700b208bc20783a2800f031c22a835f0836214c0f08497150a02e40f0841b10a60d7c0638455092e001c0ba8827045e031c22a835f083607845498853150a07c42dc8249108e299c4ae87ec800f031c229802708aa0d7c20d885303c2001c35485df0b72010442b85e30a52199224bc0451526155a20dc175104e031c20d81f1004a07d424b845306d614f435289130cca1a9e34386890be11a9606d80df0e421fb224bc0c7083600940f88175104e16642288457097612fc463880b01b6392c3f644518cc610fc228441b82ea209c2cc80c71502106c22b8ea3096227f220dc175104e166406384551d160dac063802702ea209c2cc8a810bce179429c88570836125c57d86850daa216a24bc175104e08bc73b88be8837179c42b80c7004e05d441385991502364436a89d510b507860ba8827018e08dc2c68d9105ea078428e841b08a3379c463441b818e05d441382370b1a364417a81e10a3a114c75542f5803e009412e41e190a607840ba88270b1a08dc063845111f60c040cb849708ae10e4331843b14da15a442782a707060bd475b87170eda1c1c1c3841b1b45125e1af80d71606125c18487ec88a3214c0ba8827046e031c06b845106be2c0c18487ed0602125e2c6823701ae043c08c812d109e09740f882f70cee19b433c85570aaa177c1d6868b04ea2b64279885a88a307840ba88270b1a08dc06380d70c4e115c21b8439087615a4180884f07060bd424b87ec85eb043c2c6823701ae04ac096825d03e20bdc336847b09b209d442d8cb909e507860ba88270b1a031c06b845508a212ec25481e110a62c0c18487ed0d1603ac06d84370cc9078625d851d0a8636f43528afb118d05d6183824b018e035c497880b05f22cb471a414588a61992063c1450efa05146da840b10b61b5c42b81451016031c1d087ec818f051406382f50816216c0ba83070dae215c72581030fba086c0f08db712990e861d08abe85eb345c17a454f8c9e291c32642f585ea0b9c42142f59206051406386d710ae0bd418382e11412092c40582f901fe041c3d381d719e6214c676809d0d5616444a685f1139e0dbc398820085eb07c43ee8591139e27020bac1cf02ea202a063c14519e212c406389fc8397202c25884a1039e369a063c827028a33c425884bf1016031c0e78518818f05144138cf1097e202c25884bb094200442cf81cb05ea214c6a38d71129a289c5d48847089e210c24181030a9e22fc184817f029a055408780c68a9f1a1c43d42f5904e0bd40c3884284731c4c160824d0e063adc08e8300828b08e43f681450bce178c2f588530a9e209c00885f10d4e210c17ac95d150a0bd2353c2e705d21a9c59e8d3a8a9f2a1c0a242f59c9629720a2c8930bca214c2e0868710ae08e43f685df0a9e29f40a28843061a1b5442d8b09101607245cc89b0828b16cc4cb814505ea1e9a53ec8930bca29f42a7c8930bca214c2e085c310ae177c4138a6d008a01044fe854f131d29b62c6893293fb1b5c42b454f86be153a449c8570472224c0088a6d0bde27f441386d70b32056c34284b1145a1f0c21f863693fb224c11c801114da17c438a88570fda27f436b8581089a28b4115843f1d6d27f60088a6d0bde14dc42b8db7131e1b5a449c8930962216c42b8239002229b44c78a2d0dda17c42f7836506de10fc4278715108e244c75b822b045e08ec413808d0aed224e42d86d310ad1c86725880a84731c8400882388e43178c2e08693151d08e64fe88570dae29b44fe85ef15321c8434287a5131e28b4258836f087e017c45f81bd112608e463149fd9532209c390868514da1bc43ce87a50bce29f46898b97067e0d0441789fd0f1613aa54cc7210d0a29b4378879d0be21dac3d28a990bce2c2c42989fd15361b0453b8b4f105d2a6e427864304961ae430f8645071615cc2e7884693fb1134741811913fa194254cc72114da1e9442b85ef0dae16640ad8b4f152320bc42447218e422a3e42d86d510ad1c865478a6d0b3e1bc439083cd0e8a1a2c626892f13ba23743eb878b00a6137c328832302260bec5aa4a8f90b6209c36a8857150f179c5128843060e1f74497880b1a3e0be44b38a83820e1e9a53ec8530bbe0e4c017884305ce0ba435381f1150d00be3ee802e94ef1afc360834109d529b625d8bc494cf168c6104a61855a09aa52ec92f1015023e047806e94a30fb41f483a6948f02b44504a39865e28c6308832f1956335c0c485f0945f091c044459587221652514c4dd0d1e26a469f80ab0f8622a23afcb3d0b7e03b44fa8b9308be07c41af892d10a630ec66a85f0873b0ba422f81f1073a) (ReplayFast.packedGroup 6 0x211c003884d0db6215c211859d0f66210c0b5807f0cae19542ef86230c3e0f840f582ad1c3215d435b8393094213244138659163e062c1ce88a905c638720f5c07d0da2216c36d8857018e211c2ce884d0812108c32a861b0cae1ecc421807f10a636dc0418de90bd22ebc17181f7172622fa015c00703d61fb41a5802a83d701f40f584088dd303b46a341eb818e211c094833300fa213424381eb10a61b4436d83490696216c42b844d109e1ba4320884301da0bf44fa8403045607c42b788268c83001c5818cf3165a2a0a0f5c84d000e1db4426807d0c82158a003c80b018e213400388590f02210c3d987ed063e039c20481eb0301031e063807c8f0321d403f45b984960c1c52482f305be38d2063c0c7109e0c7e2dc840883cb21f418040c7863e11f4240884d0fda1f7442181e50eda214c3c08a0f18ae041c0634781863e11f442684810fda1f740f2800710b20e54230807f02d60cc43ab876b070e1db442986db10ae1b4442d882708f217fa3b6c00710b21b4442d81e90db6215c03f816b06621d643ab85910f02036c07589130eda0bfc17e812b03b226a47058b950de11db6368876c8f032e4c61d86f10d222e4430d85e111ce1e0436041e5863e12043f6884d08fa11841ca880b0966039c0dc81e510b606040f481330272098c4a7850d0a22043c011843909b2029c31d84f105a60cfc45d48758652202a3eec31f109a001c42c84810fda11f436886db10b6215c3ee8853067234341f0838d008a09240b94319917e0c645a347dd8672190607682ff086a0ba461d8b93022607dc45f868d0d86072c360431f863e190442b86db00f91b4e2cf861f0da5190668686910c820f841a6899f0cea1f72374c58510e919063748461072a15ec320824b0b6a0e44429861f0a3a23d443a8c9106820e1c2a7876b0bc217a44728c170d1e2e5a43ac61f190e0bfc4c486c48c83209c13a8883133e136408786408fbb043c29946d3846e1b4a3c0c33f0a9d1ba6204807d80fa21622d8c24307cd01fe18f807f0d4a210a18fc85b03cb01f4368885880ff213403f800710b101fe42681e508121b4436d885b10ae1e042c8831f095e128c2d8807f03d2327437485030c9907a60da834103d101fe0de842900fe143a2d8c409109a0c7c25984a3095e16c4368885b0bbe1adc341833910ea267a03fc429037a01fc04084a3095e331c4ce864d15c204e435e845511690c7e42681e508121b6c42b86d1063e216a3d3c1bd1d0116c642681e508121b6c42b86d110b6128418fcd5b06721a445d88c4d18c60c8418f869311062de424985cd03be355c50b8511037a16c23c0c84d03ca1024368885b089a214c0c082ad101638643c086b709922c7c29683390d220c7c349827318011e0620486d110b6113442982ad109e1ad450a844906721a441908b8b110507ae29b8db7129d079642687ed12ba1e040f88e35150a214c3d987dd01ae040c082880b0f4e075c0f581e5081216644a784b306d60dbc376884f17261164331843f0a8a244c45f88e50b82215c2c18a2e90f7120c0e981528fbb21343f6830905e619e433687b30da2216c20486db0d220ce4226885715d6213c1c68481165611da3d9c95d0f022a144298e3503e20c2442385a31b6e2b4c4f585df01ae0bcc5408673179d1e0618482f905e20414063476d8672216a390c1b901c613c62cc82370b062d846c583870ed2262c37382a703ea0c0415d87cc893b12740d3c1a709e11c7e30f8a6c8377195c0dd81b311411a96172812105cd172e3738a90891b1a144d785e50bda0b9453789290a7612342f843718b961e020bdcb3d0dce35b40bd82e8849b373472441e9822e3794272819c82eb0dc40138023027101f6003884c806b168c426800710b2102436d86d10b1e215c42d8853084611341568ddf0d6e12242ef8c990cae1934160861b133e11bc3488b8f06c20442015c175006a0ccc015812902d601f20d2c90d029101f642680e101e6001c03e88590e261024368871d05fe1b9c17e885b03be1a444418b8f1ca60c9a03ec84d000e216420486d105fe216c2268b8f023d00d60e488431c960c244af82f3034a07a401a87a6805721340ba83330392001c42c84090db61b441a4885705fe0ba408786a503e2052442380490b3a108c1d3835f1b6e24b41568e19163e13240c28a9f005601f20bac33302ea0c340818843109a035c003885908121b6c368885710b60bfc17e82e90d4a08ac0f8884704ce16742118049074e0d7c6db8d0d0f6505d60818843020203ec3d3884d01ae209c5138853000e21641568e1908121b6c36888fb10ae216c2cf844d05d2213c17e81750bfe0934423837d08462c6c55646d39b5e136463c46a5821e1a9441381c90da2216c226884f090205340a880d7020601244218a2710a617fc54b88fb0b1a27c412f46a583920c3403681510902213c2dcc44d0ac516a64268365189a16a408c85631106318c0f086928b53267c2b1c6d110b514f6345832b13d1125e326829b1141114e5a8833f17fa1b0220dc1b51829103e71586a90bda1dca0f0c2a50b2e37dc5b583a7073e01542b188868397318c152899f022610d46268a2705d2076438f86250fcd05d60f88a8505d2210a063c2dd1c4502763ef82f6800f027442b800710b605d425886d2800f001c06388430d46)) (q (ReplayFast.packedGroup 6 0xbf4087822b069a19d421c814110f20e3439d8a330fe50d3644184d906721a445758a6b0c76121a166c0070d2e201c19c8b190d321a0c338866f0812183c36d8803069a1fac16681eb0ce61fa403c828f1276276c5358d0d0c6a121a339c6970fd6201c33987bf11fe1e3a3dfc5d10f1f1fbc090c32905ce04843f2434d8f1e0d343f9478f88121a5c0f58697100e1a0c33786df867209d41c685bd98c61b04115878e869b0ab434b88070d0619bc2de8275069916f61ca8643049616f2362c5111152028c5a0462b81e6056a2c4c4230e0e2d443eb872b191633740df4565910e1c2c63d8772832712d40c944e58bbe1e242ab44e191fe001a234c48708e1107e112824913a1087e10f800688270dac539879e87df25ec00343419776001a14dc7bf000d09be32b829b0c99095e300800684ab16cc6f142178b6a085c13842518b12187c2118429083a1e041288daf0d8a1afc11a865f0cc21a3445685650f4a11a461242518b12187c2118429083a1384272886d0a462d4460b86de806f088c2ab80371a5106761c588870ed2015c52887a4821713941a08b351bca062c0ce40af89ca28f4385408d8b3202340578ae304a2042c4714251815e1b5457140af811a167c137822b046e15ec128884b118210ec02285990b46095c12a822f046618ac1fe8095012e0e0c27f852b081612c46408a0b09b2138c1ed8a71145a200c087811b004e071c37a887d0ece02841b98413013e0f8c1f683ef083e06b459f87cf015e058c5f388208c5710ec31588ec8f130884003462b8c56267a137c237008a08ac2bd87c104a202342cf86d7089a231425880070c6209bc439462b8d0a0bec360866513c218ac3c487b68edf04646588dfa84df0cac1374251811a167c128843111d515863b7800688cf0c244ae8cf31c6e375a218c46717a9094611b8045011a15ec11587c10db623bc085c44d0dad02362cf85a3046e08ac128810b122e023443a410b8b3215ec57188a30ffe2324481848107c202240858cff0ac211cc29887b1024a0194218809e811b08dc2cf85a30456245c022857b011a216442d886690b31bac45c408d846e0f8411585a3046e16642cf808d10b21a14022857b0699094611b8251116a22441f0886705d203b445c4891916a08ac11b85a30b32167c046885904a215ec45d8685120a011448b8095012e185c360834105f61b5c4488e98920b1664094825110d635ec17448bb8b46167c48289031175241648b88758db621d2481c59911460e3446448bb8b3215ec1258095008a21ac4fa8d6e916b08ac2bd8237116a228c2cc88c9071a042c30b85a30b3e02343498858916b08ac11b85a30b3e15ec022885b122d227e49f80069127083c003489184ae04d462380e91445005e2148702801f0064007801706b121d644b8535119d216e48e8006811b168c2bd829f11222324571838d011a042a42cc8d111c614d444c429f853e245a42bc47306b9214e623897e909f085c003484d96521932234c4e308d11eb6435859710bd03d63768a0b004e03d21c0c4b50f59008e21187a50fae1da41c589a5074a029401180a3070226143ed42a980220aa45f0484786722682421cd3f01561c0a2cdc4b1081e137469f890488a32adc00343c1868207921dfc59b06ca35742288456847b08dc49983010a4a1002027c385184e2be408c823b047a013a1c0c5e712690b5616a800681670f041c083bf0166280a413c0ab1a7e227a210c76b0de50ee62c48237174636bc4f78479021e13645928866874312c46ad86cb13050c4646686591119082675f88d683c30ee403740718a3a0d941b588a680d720740f088230bce1a2c035868b0bce01c43f480071b3e205c06b8ad90742102c4124071902e1a2c2f38ad90b72035c07e81050f7608240388421102101c60e9830700da27dc18881251032102c03882ca86230b5c133835508160c420f0c81d03c21b4441241e183c21022405c2cd000d078619c87410d22092c0f08d0d133e0bf44418bb517621a4c26e861b12c20c9c0ef8957182107863a0881906721a4457581e9133e0bf44418693022608ac30b861b0aee20440f0836506d20d8c38447ed8ed623923eeca3f10491f6e2fe83748f670dc43d2476d8eda14423c0c4dd18e91db6245850e8ebf128c22b475788ae10fc21e88be8dd30a9c70d4641855a13345dd45a989620ba40f88cf1143e263a2bac60b000d07be34881ee8ac71a445ec431f854a10020f5c807018f11343fd407f90ce11345e9407d889a22e201ac44d10cd00ae348834c800f01f420480c7108e00ac094807d0d46001c0b5807f006a210c19887570ed6121c18f86d10db6213c42d8857084607ac4298641060e209c2e786d3071507ae0638847005616a403e4035909a01f401a86db10ad00d60638847005601f4003803503d60e7442982ad1bbd0e7645286e883d700ac07681eb0296213c03e84490ac6031c01580ed03d6052c42781290697121c3ed41eb806a031c423802b084604a424380ed00fa001c4ec86ed151a142c429884f0872136415687d11cae377a01ac02b00fa001c25084c9099e1d7c58f402b805601f4003816b018e211c3f681c9109a1b4436d84090f66216c42b884303d60af41aa830d104e2c2c01a82c1094219640c588a883d701f43f684090da2216c226884f018e) (ReplayFast.packedGroup 6 0x23ec11b8301032e190c1f181f1047a09d45ea43e384b60aec1dcc29910c508f611e816d000e1804536851b027e0ed436a827510e50ed6184895d00e625ec1da423d847a0cac01b423d8daa182201bca6d0a46149432f82370b1a23ec2c1813f025200dc17382e51b220bd469d86e711020b9c6c887131d6e1134172807f03821b5411cc6d111d507061bf88ee80ff070414c8238806f05b4536865f027e08f40b6858d14da146c11b813f00fe0c244ae8cf3006e380c3f840378da215d41848cf312ba1b6c233803704b619540f882511bfa0be201bc2bd000e088401b83b586ae155a03fc16d14da148c28d858d11f608dc1808197027e092c43888f30c8615d4368887300fe1e0412883b90902195400988dd07c631c211ecacd042b251c432416d8b1a23ec1998a6d0cbe08dc2c1813f025205b44708215149616ec40e821110d508562c1816d11c223ec09f832b066608dc2c6886b0422293440e42119c96241c0f88bd0838331b412f864f0caa029c1f4824d0be61e5c37d416d8b061b4413a88e2827f05b46978421038208dc2c68d8b060229b42b588fb022e146c2928211053215341c38059042a07c409f8635076a08f46208d22847b0a6408b8862827f08dc2c6830102da34bc210856b1b16045c536852511f6084414c854d070e085402c865f038214dc256813f144200a411e442182da130421081c10a6e08dc2c68d8b060229b42b588fb0cbe1494256c58d046e084414c8117095a0e1c3b487710dce1c2c02682f50e6912b614c8117046e163410a8863027f016405480ad027e0e9c17a86f514ca1d9c397820501da0b8c39b4421846e16341808a6d11f6137c21081170cbe149429180591c7e08540f58139057e214411e8029074e106432587d7095a1aa2260c4c10c6b16340b6823709be190c0e0824b084229b41ca8e3f042a146c00982bf03e208f400e88848843163411b84df1b1629b42b583010a4a08441c38117057e1082304c27511dd130620484178dae23aa0e0c16d0382105c260454d8ed21dc4373870b05ea2d3a260c58311c21b6c46f4417846e163420b8d8b060229b42b584df0232045c2928211057e1bcc11e876b009a0e1c12e842300520e9a20bc583081223820e0c16d046e163426084171b1629b4180856b09be149408c811704220afc47386f308021cac3b5804d05ea0e1c12e813f005228841d381c10c9605bc647441782da08dc2c685831b1629b447d83010ad614942918119022e084414c854d082e06f4097808b0e9e2b2a20bc4170ed6244c1c382f5027d153636b88de898308dc2c68d8b14da160c180856b0cbe14942918119022e1ab435582110982234c45e44c187e2237450488bc842338fc5ad8c2883d704b409582f502ba0a64200416d842207ac402816d0fde27243048a310c1205b40f589c90a6e20143f78a6d19ae32ac32f85230a9a13042f7460982da07ac4e488050fde16ee2dd82370b1a2e8c17380bb14da0bd429288d3137d16ee11b858d17460b9c05d8a6d05ea062432f8525137e1ab425d88e884d736444df416d846e16340f588050b0629b42b5816d04d61fe22b2c70b0f0d09ae2c688fb046e0c040cb85230a4a198c170856504d61fca2b2c58d046e0e142b2845905ea16266c88c2c8acb0e1411b8301095212ec3d286e50e261cbc75b80010176116c1cc8205138509ae180839504d612a425d87a50ed20e1c08d88bf16b6237436b880284d70e54331845908ae0bd46c886f50ece0dcc1f68c8e82db16340f5880514da23ec11b8301032e15ac29286630cbe09ac3fd811b08ca1fe42588459159a143405582f502da244c39442cd9422001a135c1eb100a163453682370ad614943318461059a09aa269c2dd1a850b363fc8487096211641ca82f51b2230a2135c58d046e07ac402856b070629b4180810f0cc6160c3ff8c7909b23484403867f12da11dc22587f9044b1f7c258890a8423160c3ff41eb84ea308a04ec2cd0812159431a809d0c120fd436886db100e200c0f582110a3619dc0228a0f0b7508462ab818d042208943ec409d84d618d458b86d1100e0ce434882cd0a5a10240f5818d0db6200c575809d0cf20b743ec841f090e1f5204ec26b0aca18d458b86d1100e1a4419c86db1006102457584d3059a14b40f5818d0cf6283c4dc809d0ae62114496456584d60b3435b85650ffe17e4752426b859a09ac36885650db616243ff45bb8e3e1faa2c4c40903d6200c40383df0d220ce42c48aeb008a09241c685ba8b13112435b85df08121fcc2ce8423133a011408a87f9090e1ccc1c1869317622ed41cf83a50c360d84663858884d70b3420484990db61b442b28803100e1ffc348833903d62bac022826b022a0b743ec841f069518d63ff85658da20d3440342cd8cce0b320b9c38d07c205ca161c51d0c3e324447a8781070e1dc43b5875111ca19343278429058506762118565084628f4160819d0cad183e3f6838a869b001c19c869108121ae40f5844d0ff21b6c401859115d6220c5d88bb50d82371426c861b16520d343f7860f0c6a2cac31d46358ff21fcc243836516ca11c2307c3390d221644360861715d61ae40f586750872183c3f98365146611bc06b8d9f0fd5183e34886df0b920e443f5434d86721a44360861b0c2e2ed45d8888315d61fe435c81eb05fe))) (q (q (ReplayFast.packedGroup 6 0x83e004815d0252163411b88fb0666205c10888c3041e219210ac6191651057611b8c63047a00240ae89f9149a005c00382150da20c244af8dd5166508565e9887083d725743f8415d847a293400b86d11185005e11b8c63118a08dc6318017104a00244fc887302a30c244b8408b8dda2e4c22c8ab30e2e1c54383879b09de02aa00bc23718c6022c47788fb001204a42c6823d066e0ccc18089dd000205ac1088801068e21cc4768619000e231405a8e0b030e04bc10283150cca147429288e317761284288817b002d04be30c823711f60cdc18089dd025e29a43c988dd16b504be30c855f08ca199428786951651022e47d80090252163411b823d0666318c0a88a4d042900262c68237047a23ec19b830118c6277400081eb100e0024477868b011609ac097850304b21aa42e0862d00a602b40ae412f823201fc288876d0f361e6425a84b101861eca045c2370b1a06f4097808b04be1d3c162864309f9002611e823718c607ac40383010232362c12688250b1a23ec19b89dd00022f5426f822d0e0e1e7412c807f025e097c12e82bd001207c469d8395000e21cc3e6801d12ee1fd447187ab0c16358c1674259846e137c324842304b107ae126858d046e08f447d833713ba00040f5834707360eb43688804875b318c4ee868b0ff212c456c85110b821914053862c8737163411b89dd11f60cdc12681eb068e08f41808c630002097c1cd822d0e161c543fc8ab306e218b444d86490a210e6e16086d510050d1e45480a30152097a135c237066e143c1a3844704d6022c380874f0efe10b402c8aca83d708f411b83010232163408788fb066e0ccc63189dd0002185c1cd84d9084219fc5f486cd0cde19c434b896308f60eb41c1804307521b542b48b61072a198c29283fb03d6014c02687cc83d704e412e81eb03e2137c2aa88de87f706bc095812f0a0a369c22c825d09a222f40f883fa8843163436a86d1119a233c30c84df0d161c0c38383810f4a1e7436586450c8e35cc03f439b847a08dc2c688fb066e0c044ee80010da21b541cd850d04d6108425888ea8843163447d823d088e0d1c2868237060204646c589dd000209ac47584a50841111e0298d3102b9108619b822d0fae111c1b8439b800208dc2c681af037a04bc045825f0e9e0b14324850b070b12846d3426b846e137c2878c8b0c9209665ad87cc849b163411e8a4d11f60cdc11b830113ba000412c826b100a06e4071824d06271b54475426b8da209662c6823d149a23ec19b82370602318c4ee8001100e23bc0dc80e317aa09360dc82370c32137c25b87cd0fae108c3b6423d82de08dc631840b12810856412821110e6083e5128af303f207cc135416f82de08dc631840b118905be34588fb066e08dc1808c6313ba083c0b78c670816000430c82370b1a201c26f8bc9087a0044332852503d505be205816e841f102c0a84187887a2acc38c877282a324bc47d8333046e318c2c688250422061c4394001846e04fc01b800108fe05441078301021e318c47b81d3061223bc0a6810312922312107c13f006e000423f820e82a3054409f8037000211fc36b840b10de1b4c439420f89e631e2102c313032f07cc172415182a204fc01b800108fe29b463c865f09b213cc35f816f8dae23b20a8c13f006e000423f8461025208dc3698a6d18f214942798313065625020a3c1510192054a000c037000205bc02e82370b1a102420588ef08f22e8c2328dae80bb1024467400182de00dc09f8129046e163447d8a6d0ad60c0433181970002083c473871700ba0e1475b80bb0409017647d82370b1a0c040cb81470ad604fc0948037041e0afc38086f90e161dc412c82bd03a60ccc02e838705ea11941748daf06aa102c1848872841f051c32786550bd60e6c2158e170499051e1608146840b0e6422d88b8800304fc2c68237025205bc47d8301032e29b429285830d46097412f82c111ce0afc37987170e62083c75b80010176081452782e6841f163411b816f0ad6097c15f88fb0602065c16086f304ba29b4292865f0b0600dc09f811b08ca34ec48986bf05ea00a44b282150816238a0b7c20f047a05bc01b86d7027e00dc0e9858d046e320c44a886f09060c244608301021e053406b810319f6208211ec16f047a083e10788cc86270b9417381f90b1108f610788c1087629b432f832b13c5083e01b86d682df00dc20b816f04ea08e4476416f806e1b3a0b6c1fb05ea184a03fc6a10a1d00de01b816d14da148c29286630cbe163447d82370602065c2b5813f0252001c03f81f10442083c111825b07c6239c38b816f1d6e02e405d82e90f8905be0cb811b08ca05ba03fc23d006e05b453685230a4a198c32f851b0b1a23ec11b8301032e15ac2c1813f02521084233811b08ca05bc12d8b5b00fe1c920b7c2990582239c37987590626244c17a816f0c962ca43658495094e2d14198416f8a16143c0b788a888cf1634125846705320b043858771070e0e5421180130c2a193203fca6d0a46163447d82370602065c2b58583027e04a403f811b08ce0a6416082590e160cac3b887b5070e108c3268a510be5119e6368655070e10a43b886ff049901fe0fc8a6d0a4614942c688fb046e160c09f81290dce0cac03f4421866608dc2c6827511da08e4526832b10420844437423d8b1a) (ReplayFast.packedGroup 6 0x1a149c981000d0a464b98006851f2544003428d92b6001a13ec27d000d0a0e141800684f709ec0034285850a001a145c5fb000d01de03b800683cf079c003425b8522001a11cc28d000d089e147800680f301e400342238c1a001a110c28b000d084e1498006840f081c003420d841a001a0c6c223000d052e1688006819b03346a8898e819b12c4557898e802b005400dc803000e0c244ae807312f6006a00ac015004220f40948008802b00544758021107a23040a588df15c63574066866f0ce2199c34180b5183e318c19c899f00a608ac4c58a1d021e1da4466838b15da22541ed863b0c7a0502066c8c1002a23ac066818d04421adc204834f0942084c13184591042035c0038d410ef1084e010883d1182005447582210812052c57186d111da237c6ae81e90d6e12846ad829f021e10c4466812908721984331821303ea1b9c42184d90c76121c3e84221802a03344758129004220f41a886b501090636010883d11820054475814b15c6237c6ae81f10426146c3318221031a0f842ef88cd15a62d8a109c021107a35742a285df0da21adc0c688ed0812128421f81e91d7e084c4784221819a0bac0f88021107a230400a88eb02962b8c46f8d5d0cf610e40c685df15a62d8c46684490be90636010883d0da21adc4768409094207a46ad84591d7e21f462f829e829700544758045055a096c0a58e37031a08e20a5c8c1002a23ac12d82ad008a033411080d705da19ec20484390a6e116c1af855708b2180c0a58449119908860228021107a1de400e841f112a212c4ee8c4d044208bc6318bd48443008441e8059044a244c37a86f30ee210246238d39184d033600a88eb0252089c29b804519e6096c06682f905e2389416f8109007630e42ab40cd99e6088471b82df019a0bca12dc3e1047310c44664227844e0be417982df05ba087c00d4227804220f457188c111be357406b83ef1c4a20840488c3f0a2e14fc424887d03ea0f8a066c0390042006c11380cd14c108c62c687a5117e1d2c11885670576096c4ef82c4802b0054086c021002e20f200ac021107a04a40e58821021a073c1c2810d004220f446081cb104204a400a889516c60f6c46683e108fa25b400382c71b7e396411c42c788fa0f840e780ff089614cc23889370a2605fa11cc96d0fea0bdc6d88732802b008441e801511da230455f85df0396208408681cf0d0a0efc46f8007044225f41eb829101ae2bf40be410d804220f400a88ed0d0a23040e5882109622b642ef8239112a0efc08688df000e161c11082c707ae0a4a11cc8ed089a233425880210d0a1f0c2b98238853f311c43e83c1060504362ef8021107a230425886a3077e237c0038045044225f42ab83d701ae05f40c2849b116100564608021107a005444a8059044a0434466811914be03ac205825f988e236a086c10d0815089606d8a58821b008441e88c1002a225402c884b07fa04a42588487088a356c1df892111be04341c18c2710fa097c109c3b9109104360948021107a25b4109847108ee1364087810d11b5084e21c844b044900561fe86a3004220f41ca83db16c623342058213022e08e402282490b5e1dec16e89971ba6005211cc4b11ab6008441e88df15c6357420983a1118e150475f887d07c62122109c4b11ab6008441e830104560234117829f11be357462384131c5622fc20d887c839724bc46041439322001a02fc553000d008646080211042072c476833902862df402f880313f23994437405f80422084259824b01ce06e40c0894f06de017a0a1c8c10042208420481428397102c11c8021149a20820a1c92f11d50366109800680430084189886e80430b3c47584090286200c18a88ed059e23ac010816b0672318c34988831b8a08ac18c81f101b20b8c00389590396099c13488df181e16d44808ea900dd0c6657b82e881b30b9c06c80e90672158c6f285f712210c56460831310de1ae45ea86eb11d50c4e0108b2d12ce389c73c4021862623ac183886f0286200c46080ed0496001c174831511da267c63186931106044c0ec81cb0dc6237c01080290c822d6409c4315862608e203ac075000d0c4e183886f059f050c4018aa111810a2607686610d1a116c5f88029063109fe4598e6882870c34144810310de230416786eb11d6040407d801b01ae1b44476844d119a0ba40f8826b06660bf4115895904ce050c03687d5000e19e43358671089209fc3ad42cf8512040c43780d7081228944754289851223ac204828911d61b44476844d119a295c44a88c1039204a40b58007079e0ccc0d282ff05fa371402486910d262ed444182a512c20c9c0ef85cd16d609e43a187450ed612141e642898dba21bc37588c084d70f3c003425982460532126c0fd1b3d08f615382fc82db08dc0b68a26842b0a240034211887a137434783c50d7e188c5e387c310862e4c3af8ce101561bcc3b18027017a302c489420f8c3e00020aec6e50f5d04be346861c802f000411b858d13ba23ec1998337047a0024094801702ba0d1c368820f049a084412c826b0962128c2578313046e23ec19b830118c6277430c8215030e1f5c287812f0b421c9a135c337068e25d459e85110daa23ac324842904b634ec116425990e21a2c2588ad90a22191436a886e849b208c34584b115b2144432286d51041)) (q (ReplayFast.packedGroup 6 0x1d0419c83c6801301ac01c802f0412208c3428c670e820ce43498c6310320f1c2ae84a900122afa017c8250412102a004c06b104600e43458c6701fa203400485df0bce178c40e80450f1200bc2d28557076a2024408835f0fd231344ee80590c4e1f5c21383a6841301ac41180390d16319c07e880d00122b642ef85e70bc620740228789005e16942ab83b5116e2024408835f0fd231342bd89dd00b2189c691881283a7035c22a82f903e235920d7c5910b2635446a24105872201b42ca86d90fa503f6035845c80c71a1c2f18ad88073208401c86d5104900e60d78809104201ac41180090e82206410487e90072074c23f80630dd62032031c30d0fee018c3dd80fd04b1018e082806302a500e610487e900d6208c0d78809098a0cac01c880c841301ac41186850012082456c8c630d26220c15285c10f05082636b8820835f094c4068821035e09fc40e41af90421b5c129880d062e20440358823096238ac20985991042002436a88250d0a2afc3e1859b035e04a4184831f1452033419985411d9e1b020d7c06b104612c4715841309aa16643f48da71aba356c0d786f50a2226a4104431f80d6208c34282d50012091c258830900e626341aa8819038e0f841c686d90a62215c049431780d6208c258859906ca0efc06683090fd109fe00483b884a720840048253008a010413f81f104ae154213fc06b15e6208a129c24b00d6208c42e8af284632cd443e41e1910e2c4445440b185fe045c17e81d9025e09fc6e2828902221b04257836d063d02be5d9822f062e078a035c9cd08121b44412869100120ce43a0881907c201ac2cf8b0b05fa0bfc4418b8f1b8a1a4c097822b021e136430b80af103a0674408863b0cea1b7a057c59f0496206441280090bfe15c44088383015e11bc1b0877280d71d0440c83e10d22202403580450d6500e606c830b1c7100ce26d8c1c801312140048033101a0c1c13a8808806700e40198253104600243428485101a02c440e857f15b2074c36b8d55104100e60198253104600243428485101a1fa43a08ad9157e12ec01c881d1606035c62686931106189415440398afe14744db40338bbe12144068253104600cc41085e7103a33cc1678b0305be00e43dd40338bbe121440681e10066207201cc03900760bc433b8556806733cc16a82cf160626f416f821300661eea0f0c1e10fd2190c2ef825310460024242880d0afe14742f285ed05aa0ec42dc82f9101207c410f820d1aba1eec05c8231079e0ccc36b8355035e26a21e7cdc50dad0ec63f48253104615fc28e8643090a203406b8011076207c406c821f081a202408480b904610ec616a880d042600cc08482df05e10786129882300121a14242880d025202c440e857f0a3a17942f6807303c203f43dd81d70dae12c40668afb06de0f3a0f0c485101a01cc17c820d12ba1eea058ccf312ba380c3dd400981621fa400488250816094c4118485101a1b5400d8a550bbe179c40e82cf137a19dc1da40b1802e20241298823104a102c094800909621214406880b01b216e41f980d70dda116467888190872177c33f822104260c4c0c187bb04ce09a406483b10162078423b4009890a2034183830900122022242c25308bb1bac41142538db61b444108d0d104909460008ea1136908d62bf861f161a09443c0823519b6267416082530bc217a444787bd0fad0fa626f840087cb077426b86e2879f28a445f42c988ba037c31b41c1969e307a0c9c30709c104c636a80378c86200447786d7006e238c0988841032613044394131900223bc165887306562ae201bc6d7100223bc01b8841059621cc1958ca1090a33545794037900223bc36b8037036a06f42cc81c10d121b2c46280110c4e04c45d9854104ba32c413082970e0507062cc868b118a12c46ae8d5b0f3e38ac20786f50a4e2f220c9c32b032500de32181c1006e0b2436b84b50a220fa41f286a90cc2115c4624037918a190c25688730dae0b2c4208bd511de12c43438e2b0d52238c2e0803707710b2632184ad10e61b5c1658841059223145ea875d11de12c42888d5b117e08242f78a52841312c42cc83bf03ea0822164c6430382122436b84ad10e60b2c4208689094a1b2c28685df09b6124427988e30b320f3c16488c4879f234436b84ad10e60b2c420889909e2091c1c685ad118a34b4131882505aa01e41e744f18b3213c411b897689e712b443982cb1082130600b83b8895b2ae419584a7900223ba0c9ccad148a289456a868b12ea064c5794495839e0612247c15f0e3a1c0a242c89d1a7a1a9a13ec27d013d08b6489822c88f3171c1924467804220f222dcb351895037e21f80df08b1111e578855688631e242ba8556885b0a4c4af83c50f6110863c480d91071106e5ca854913d6151c2f488cb0a421d5a206c36f0f090f3e11383cf0e99093610f87b0800f093400343b5876a001a12ac255000d085e10b8006880f280400343fb9c8e001a1f1c83b000d0f6e6948006879f24ec00343c59baa001a039c073000d002e00580068783101c00343b98c62001a18dc31b000d0eb674980068737381c003437b8a02001a1a8c979000d0cde70280068633103400343158bb2001a189cda1000d0c0e1bd800680c3018400342d19286001a167cb77000d0b1e43f8006858b123c003429f9592) (q (ReplayFast.packedGroup 6 0x8462518210862f0cec2478320830b0614004417f82fe0022177c3b30cb90bb645785dc81cb039456342eb889a233a169c44d1ccd0b2e264800880f301e4004408d811a318a14cc66b0cea1a442de428790d6351442f427f823222e2129c30f1191062e1b2836b06de206a0aac0f1144d035627587990e3a1e940af80a78b9a176a01fc83f0fd6062c0028253107203542268835014e19b433c82df05da0b743d48a4d133e220c004810f09b201dc23a827f090e0ebc01f40a790721a140aa81b91246347425c8ce5157e38ac2f385ed050e235c0538909027105560f488390d0a20cc2588ad91ab6177c43b82d5044209cc34283390bb637140af8723081d035600282ef05d638d4342844d133e0ce43498c63106a043c6e282a5089603540aa85db03be173413c87450e8e0f3425a840e850f109422942538f120a1c3428a4d0012094c17b86770cf220cc223827f889a20d44cf8883021e136423a847b0752121a129c253020e03fc13f42878cd219b4166825381ae0bbc67b8832831720fc52680090d1620cc56c82530a6e062a129c68b15b2177c41c84210fea094c06b810719ee09fe29787a884a71fd414987a900ee066e1a7821283171b5443b416f81ae040c4f6800882cb0d94066413f889a20d2082ce630316322a01bc2c5042500a6374819b0a9d00160b288c5000a201c01b88ed0052164447185850b3e21042bd813f10e603b42d4829b11dd00a609f8873000a201c3ee813f10e60014403803711da094c173832b11de0ba40f880291082202c18d8105118a09ac471816f12960d02135c13b05d210d41ce88a503ee080c12c840105a604d212cc1bd198e28d2129c005100e04fc51b41058d321a6c6964029800a201c09f8873016a00a207bc2ad068102d60f9822f17c60ba2014c005100e04fc43988c5135a03b44fa8b4f197a212419a8400800b04fc4398129000a210407b88ef118a02d40b2825311c615d41a084a1167a04140788969123e0ba41af802903e207cc2ab86e7008a1c4c11b8eb6820b23140b2813f10e60414002884101ee23bc05a825311c60d042508b3d0db623b40948009077a16fc00b89dd08b627140e787151a760964174822f199909661a38eb70576382c651425381ee23bc09f887302ca2314082800510821b6c47681fb123637a45138251172a038446589dd015e085e22d8913039f1ee4379862f1529059607b8940820b03dc47780051082167c1bf4005800a23bc07bc165118901c61bc8680800b001447b400b89020f840824005918a0014477807111c60ab409f887301ee0d7c48f8009066e09ac0e4880b0016085c1be40f780e2238c00288ef01ee00240b7c2ad06820eb41de40f7827e27e4439407180e2002412580f708ce164446281cf11320d94510804902dd073e038800900da05be0e4830d04d60ccc17e81a50456050c3574071918a04fc439824b01ee119c6f485910a6e03c42598d5f129e33e4174845911a20d7c0fb80710d0103de2538005827e21cc1958005118a1f3c2f389e4800b04fc439832b000a27944624005827e21cc19582e705ca0094656824b025206240b784b9096a1b943868005096203da0b7c13f1475059609f86eb10e505460788b92827f05bc165884104a623bc0b28151100e00dc47681cf118a12fc0738091145633c461f897d0022319c2f1813f0c421f5a0e7c78902c905be0b2800902de0c244cc416f8012073c06b816509a60b2c4208807006e23b42cf825311de09643c487f5059a1eac33b868b02de007403b841f092a231444c84a118ce016435485df0bc61394109835f057a0c8c3ab41cf8012059413f80450f12231412c81cf04a623bc165884102ca0a6428c868b0942315213fc25311de0964165816f1081096612988ef02ca09fc06b828705de0c5c00482591d1d0c5e0a888070596210413f80d7169e00dc476859f02ca06e44eb8abb01c604cc44c88d10e7215cc09f86210f990a1e12988ef02ca2664526800884ff094c47782cb108205943c4815105260b34403867705be04c434580170f5623b420f859f1132231402c844706be288212cc8c50a5e33da129c1510596210400b8253113223141658841100e05942ff8b6311a1094e46282cb1082201c01b88ed0b3e10240b282ad00b2196c510800906be2664487892d077a0d020b2c2cb1082238c2cc81651132094c462836502a2201c5ea805914421022129c2cb108223bc0b2889911c61664462836504a6179c4768037100e0c2406686d684a7059444c88c511c60d9416588410b3209b45f78549001212840f88e4b062d0596471816502a2201c462803711da0b2c420859908123574626831d045e0a1c0de8053058210a44b786570eda21a20b2c8ef04fe231418b8165041a392c129800882cb23bc13f831700e60c244628dfd0f560c7c0048259039212c40bf848302c90c7e47788c504a712fc526868b0dae094a18bc8c5059621042cc8807006e23b42f383a10533231416588411b4e24bc14bc1cf001109fe25088ef04b31a2c129803702a2201a129cabd11d9082618683091051080e5ff864f052e0a6417e40fd86561232002c02515aa1a2c00280bd040611e4398888080d70b7444440398bbe0882004c009102d00be4058216801301ac4118039005e1a14004881d0bce1aa4254820918ce) (ReplayFast.packedGroup 6 0x2ec46e2812f03220c9c0ef82790e861c543c68afb023d026e08c8a8b140e2c12046c0ed16c6016452f4053809621ac4fc88bc80970234470840903ba026c10c883911be0234170804b01ae040c07f81071a1e1ffc16e813b169e083418b87030eaa014c198820f10ae07ba18bc09b0432277441c424d906e10044e9404b8526077404d821910722b8c46f808d05c2093418487ff07ce1ec405c82df05ee07c44ee8c4d00961c0c3aa833100a61a4419c8dc5062d014e04683f311c1012e029804b06d90f9e00e83090ffe077404d82191072237c04688e1166e12843d38c1f07e509860e384230cb20d8428581bd19460782126c2f905e60b7c1264219860e3604687821905e60b7c3d841dd811a1b6c470409b81361ffc0c088bc825b04b40f2409b861225740398e3a811b0f9c04687ff0612040c216408d81360c1c41c81dd15c604c404d830703ba023441c41dd813607741838839026211f460f809b03ba190c21e8307107204c40f4847d08e601345fd8261004a263c45e447d813610f4183883905c22d3c0de8c4700a6044c45e84b101d63afc2888725015a0c8a239c3b510c510f636b81dc88431a1425284dd06b510363eb88bf0226311a0eec8df0d46108423c809b060e20e43458c4d13ba0e0445e80b3802e12c4031878b0fae073c38183ad172610f43b28cb11d5610340ee8b11072e02ca210c40b117a026c183883904a6237a0f2c05303c90fb611788be86db137c160822f1671094e497868518ce318c187899f06721a4c6268883045e044c09782a901d605e61b6817c81370f9c0bc86d711be1a2c205833915d6094c0948297107210842dc880b1a1e041c1aa82dd048211cc15a828d011f09a404d8391011d05e61298a4d07da20e434586a308f210842dc880b117a2b642ef821302f201d41ffc34306a9094e1ff88c90232313412989dd0602102c1178c470e0622f4258891887ff0ffc23e83ed87da0ff223ec3ff13ba313400b868b0d46237c5718479070211f403188bc88fb11840e787650ed60e2c58888bd081b1e2c3eb83ad1c6200421ffc01707c2118434581290dae102c46f8339081a31344cf8883025e043c26c83ff043e08343d8844b1b4e145423a43ed889a23240948339133e1a4c4418dc5021e136423e82f901ae22f43be898f09620fb42e08d590bdd11f6210821f041a005c3d883e1089618ec243847487ff0be406b88bd18ce0aa203dc3ff00f5103614b83e7925e22f21c3c075013d0d6e3e1882685db19dc5bd823e84bb040c17c423f85be2cc210ec707188e014c08986ef045e07d412e421b8bce294a105c3871419071e02c83b082830f3c22e83bf05da05020a7c87101f727e44614071907e225c4708071005e011441f88970b6a02244678805118610ec08c8301160a29c41c18389012a1dc41e7873d143a0cfc35d8e73047d01c6470883f112e08ac03888cf005e2be4402407191c216d4038840c800716442c2859f0b3a2384022883f112e03ec0a78805000608ac1208af9119e11f40e38a890a65071e225821d06b5053e2ce88970b2223842cf802f107d01c6038800a800716142c888e1008a15ec2ce88970112233c2cf883f100a071c43888c30232011421d80ed17e225945fa8383071202543b483cf0ec628741b9833f0602000c0a741c784360c1c405826881f7167444b859f107e16444708585008a15ec24f8089119e03ec402844d02320f3c319838314e2230a07dc0450112233c0368945118621c423f844d079e0c340e383e71abe1f1c16b820b01f6333a24fc59d112e167c41f859111c200bc24f44a781f61fc224fc5850b3e20fc2ce88970b2223842bd840d900a090411580450602043c08c88cf0b92103410e87f0881b08ac225863b18c610320c0cb83030111fe02282430112233c22683cf08261d22232c5b1038d05363f281c9058e127c44b82e901ae0c3419982ff021e0534441869308ca020c461446588fe1b5c46188cf11d60d942c984651835127e17480d7061a01b443d844d119e12040a987e50391125651f8870868b000441f4343868a0d0c04f400f879e19bc1e383bf001e024a0d4c1a9093d124615289ab0ee905f63488327177a1b0a080c4d9021e18ea00fc027003e0ec2032c0650202054a0b5c38b134904260b5810880f705ac03d400982fa0022247c4cd0011123626580088387070c00441c5838a002203ac075001101de03b8008820304040044107820e00220bcc179001107360e680088393072400440fb81f6002207fc0ff0011040e0818008890b133c004417782ee00220b1c163001105860b0800888f31ae427e446f8d7218fa002c6cd0009102e205800488bb13fc002445389f200121a2c34500090d0e1a18004884f13d4002441f89f60012209c52b00091036364800487fb1b5400243f38da200121e7c3fd00090f1e34f8004877f1a7400243bd8cfe00120f0c1e110a10eee3e1884283a3198c45340b38b460742034c06901650ed619f8a62876712ec20943b18b3a28821d6c43d0ebd0ea6336896c873b011420f43718d320dc212ac25704a90dfe1f086d886f300846be43718bf236921b6c2a116450d06348857c86771b446868004866f0dc43eb4335830608e218fc7f9148a21920a5c14b0776101a0c8c19112c10c6e2588a750312031427680271481))))) (q (q (q (ReplayFast.packedGroup 6 0x113416a87ef0ff616e406c8307052200b4668803902820f84121844b0192067a01cc0070d0a060c01c8ad8807b002c25880070d0a119c025812900de00f4060859706ca37b456c853b0bca17b43e18a0b13b2115c1d68afb004a061c20787a5024e1bfc3b483bb03b2300c1828e510715030603784b1000e1a1442f80d91062080201ec30d05aa001c02583510b6e01b42c083e3080e261c115844d0f8a219c1bf8481007a14746e88dce80df27fc003400b88ce085c233800b0182119c025895902960e540b786db100a21c40d58d270b7203642ef8e2f020e084c11081ed00ea01bc146416f80961b6c438816f0b71052e23386db112e21c42db80d919a208ac63180068017119c00580c18db620fa041c691000d002e003895908ce012c6f4800b06ca27ec04183ad175e07c40fb81ab0bbe030411082730296268c0f482891222176a0d5c04b0b2e070a060c1290096001c04181f106ca0eb44fd844d061a07241aa8221066609cc17f81910d22176a005c007089a002c06086db119e06860f588968183012c0038de9089a14740a580ed134627d461d8b9303ee0a24060414b8db62012005c007089a068418686db0296233c00588968343012c0038de90a3a1a444fc8c630d260ce457d899f176a08ec0bc419f85b60ebc0d081ab06a9054e242819e828709040a14047872202242bb8047057211ba01dc30d0d021204005803b02a5047e2e4811f01120adc23742178db6230a105c6650d760bf20fec0e70372387a0f5c38d0201079e08187f882831fac3fb87d882030ce4441899f05320402098c33913ba1a4c6e28774807b012c2bf87ad0016050401e868081832bec37388bf0ed218941054099816a26b42e5401b800e113446780d70252012c2cc80830c56038454088cb112e28a422b848106d60fb44a940078036102c0f3804b000e026409880c10b32179c36586f702521a2c4ee8c4d07021aa43eb84a1172a2cdc6a740c181ae04ec00b80c100b2297c201413180360264098801483cf001c2058a4d0816001c3518099003604a40ba804b07fa0de423385e71aa620cc0eec5b901fe041c6c24175860e00fa00dc0070816293420580070132012c0ba85990036179c0ee821b09621fe20eec309020609740e481f1139e077403a828507fd006e04c83fd003505d620580070132012c2e883fd06f2119c2f38d5302571fe410c8832818316442f3868b0d520e0437b86cb17520e8409581fd02ea05b415f86390c9e22fc15082a7064e02f40604175837a1424137816d8fae1c0c2368992825b06d40de850908f904ae2f385910d9605d416b8b95037a127a06dc53d009502660258007081602641fe886f043612c443240998096001c55a8098810f07ec2cc80868133001c025809907fa119c1ec88648133012c003840b09620ff410d8466800f102c02583f3000e02641fe88eb118631344ee85991aba074418e821d16c608bc3ce81e701b604b4429887d025605b20f3cb4f18762e4c3eb8401197a2e520e8cd5d13ba0d9446a805903ea0894691840111b5026604c83f3100a069e039830907de07aa003c09907e6102c025883f0b72035c4618007100a069c1fe88eb06f2349c44b84b3037204cc5c18dab021e066446784d904c630ec5c984390879069e04c83f3034720fc2dc830707de38ba003c40b01320fcc2dc88c301ae0364405804b043201cc00384b30fe2075c1fe89ed11d60de444b8141129e0dbc1b581d108b105b6214807e82d325743d44141872209c2057c2fd1a660bfa043c08702d9026604c83f3029d0266205804b07e621c446183fd11d602644028c6b04d50266025840b07e60ff41bc88eb118621c4030883f03f62e54315891b144e09440708a811196106c1b581410bbe14e433286830132122405788be828307ec5ca8ba90406085a04cc40b07e621c4461804b07fa0de4030883f0c56289c07081fb119608c406b88eb04a2163c44b81c90282181404c8079057a0d3c16280091486068c6154141879e0f5422e814109a200140d3817e81330fcc03081c90c0a01e400482130452079c04c816880c3072418682c706660d0c17e80670456069414f8061094d08c6199834305fa0bfc050823088cb01541158ddc833f0b2c415415380da0e440cf815285af3a2c2848174833f067c16b8464895b0f3c2248427071a11ea0e1c365075a2fb425780b082c7070c0b1817e80ab16441b28423075a0ec41cf80550716221c3b588e504dd127e13787d684d703b42c8826a892f2cd427189a688ff37a46d482e503ee335445f88e5095e0dac5f640cb8426088403a80770306032a23ec4970cad10f6393863a82eb1b2c74585490a8a12d428f85fd02e910b647a87d686f3012c2c8837887cf005443743c5865a270218bc3c7077e1812185ca1b123508e630b800484330364185825c841b276c11c407b878a088403d82148403040c18482f883df10244024141808e0e340a041dd924e0612058c3650b2e351c2a485431326009429087e10dca1cbc10040538a161e6c0d984ee809722f402988e100961bac435405380a602c208fc5d50ba61722058c04b10d60fcc35288bd009621ac20483f3023e1b6c46f86a301da0ba419c8c63133e02c40ec8113169e06f464286e2823f1b6c46f88bd08120fcc22686910672318c19d899f176a) (ReplayFast.packedGroup 6 0x7d4407871281070f843fd407b80f6020c174807b8052012c2c8800704221a4407080f300f62e54540818b0835020e02581ff005216445c98c3b015a020c70a407b85c60384003804b005216441088cd508fe239428f868d028a264a037c643005211e4003402d80de001c34280290096341c016406f8052001c025868509622afc2f685e51a0e09d40984029811e012c014859900f601bc0038409118603f443283090dae036c12e87cb03e22afc5ca83eb0986122c441408f805201ec0378297000e023c4618da709422afc36b87ca811f0a5c2478da6805301bc419807b0096001c01482190dae102443288c11186179c50d89ae805301bc00384091186012c01480fd10c900a603788330812230c405807b052e001c36b85b9060e036446080ff020e0d5401488570f92090416e8143056a023a060c00718c61a4c58e85da8163087c08382f680df012c05880cd156a01bc06d86d710dd01be0668007009602c403d82970bce2afc2508da7000e02c40258599019a1a143cf85e717522afc254814d00de35c408080c1133e046c05d886703d60a1a080c00700f602c40258599019a1a143cf85e7157e12a46b8830904ba074c0d781f1133e220c5ca8b8f02020aa20a6c599193e115451340cd8812105c003807b0162012c06681fb0b322e543488bb11bd20ba40708bb302972c840a0c99f06722e3c0be412b98d6012a066c0cd0812069c43840cd80f60a5c0258007016216640f78d5d00f602142508d5b133e318c19c8c4d0d2608bc0bc40bf8e761102058c12b019a02fc02580b107b220a2058c141009603342f38007157e12ec254807b052e02fc37587ef01620c3442f8b2b13ed050602580cd0bce001c55f84bb0952001c342807b01a9033609580cd081220fa066c0070096164403d8297017e050409480cd061a0b1c204833305fe1a940a6812f021e0b8c4fb889706ca39845198b8f08be0fc40c3414183de02fc2048140819f1a4463187e703be033a0a0c00700962ec443880ed1a1a0ba44dd81f70fcd049e13980cf9106035424985da817f04ac05f804b0bce01ec14b8007157e128409383090432040c10081af105a05fc71a8483019d049e00380bf0d0a012c03d85e7157e12a425d81270ba203561878c4d133e220c349811301a9049e02580070bce06bc09387eb0fe6202c06c802902b5049e025859103a62534014836f089e012c0038685176221e43f340bf8812068c03dc00700f61024461868500961b5c1e288c080f7049c06d80bf024e01ec06dc6d7002901ee06d81ef01ce012c0ab85991aba01ec51580df1cfe33a40a0407b800e036c0f780e70096055c25584bd00f617840ac407b897a12ac003814b072a036c0f780e70096055c2cc8c3f1aba01ea0accc3f161602443eb414b81b607bc073804b02ae166461f8d5d02960d9402c8b5f13b2351c51983a714a207d40ac843f085d056606d81ef01ce012c0ab85991aba12ac0a58b5f04da07d4434415782ae12fc003804b157e179c0954157881204ac093883f01b20c1c02580db03de039c0ab89d9029616440ac4157881204ac06d81ef009616440ab80e7024e20fc18380d902b3056441f880b000e0244044815b872237041344159824e036440583070b72177c189823f05e1055e0a5812b00960d9425e84ab01b607bc07380070b2209b44f38a330bc22394330876b0f4a1e640488a770222187c0b5414b8812225a093c92f024d05060038c3f009616640608091022217845d4407b975201ec64e864d0c9e10ac15f856482571b5c233412781b607bc0668329134504060258007041e040447285f11752147c3468afb018104063b58ead0201036e00380db0dae0054025871b0812069a080c43b000e012c3b5891307121484117820b190103be4338e670201036e49789f9019b102443840ad809607dc0038cd50dce22fc472861b025e2e4432680ad105d0326077815a8183001c02588bf0dce04bc5c882c1105d02fe003871b00950226003804b0a3a187c47a854e80f7039c0d8899b189e04bc45f406f80961664003861f136a284c58640298096001c2c885e70d0a147430f8d1300522e5a034c685065a0ce4332819506421b0c0ab81590e0900f600380fd009500e6016800700161a1409480db10ca1ff4095402d80161a8c01680390dd620a40ba804b000e01bc416844d007a07ac41a4039805a002c0258039105208240378069105901be2cb816480d300b4003844d106a00e441480730412119c16a800b072a120401e824706fe0e3471a885700d2097404488af00f500f625880070d0a012c28e857f15b203342f285ed06b60dbc60b842115f615a411d88be807301bc005402d88ce0b5400584b1000e1a14025803d14b600b41b28ded15b207c42ef82210f86276422b83ad04e6035c05f840f0b721c8c3f78d2702be176a016c00b007a296c23382d50962001c016885f0fe616e406c8307157e07f42ef80cb020e03fc3fb87a0805b296c23382d50962001c02585b7005a2afc0fe81e90766177c2f28d5b007203241b78541018216e406c80d719a208845c9822b04e6078c45f40c1800e113406040c9800e11344c780d70b72030643382d3020100e602584b1000e0ecc342851d0afe10841ad840f182e1c8c3a38a0d0ad2057c314823b04f2176a016c5b7000e)) (q (ReplayFast.packedGroup 6 0x6c0c041fd803609320fdc371000d07de00d831a83eb111c003406b80d6001a0f6c431000d06360c6800683cf213c003402f805e001a0f2c2cd000d078e2b0800683bf15d400341dd8f12001a0ecc29b000d017e02f800683a7095400341d18782001a0aec01b02b9070e44980068373139400340f781ee001a0d8c2cf000d06be1ce800683570fec00341a587b6001a0d1ca61000d068600d87da833f0ab4003419d87ae001a0cac01b0dc5064600d89248317227c003417d880a001a0bcc393000d0116022800682df1694003416d8c66001a0b5c249000d05a62d7800682cf14d400341658ade001a020c041000d057e18a800682b7169c00341599d36001a0abc39b000d05561bd8006829b31c40034145910a001a0a1c319000d05061818006827b363c00341399ac2001a09acd2b000d04ce67b800682630aac003412b85a2001a090c01b0bdd046e2bc80068227006c3c64109803614a2080c451000d03f609e800681c70a3c00340e18516001a06ec555000d036e2a58006819b006c1b940c380360dd2060c223000d02be2a88006815b155c00340a78ab2001a051c52f000d023e29680068113216c003408784ae001a041c5b3000d01fe1bb800680f716d400340738772001a02acb03000d01461e383bf1675013608c89d3026a0e2402681e5088611aa025c38b110e1dac0de879b00fd00b611982bf1c9100a6433801d87c200aa00dc537000f0074003801b10ca002e184807307de24e2003c0070242002a00ec00b0036207c01686a30052001c025800b00361fe443281b9042e23041bc81e9096e339400e883301c62c2c023861b0bc2193437b842302d90076014800b00361fe40dc800700961a8c10b88c1096e0c1c2dc84e101ae0b7c09981090d220ce44418113003a04bc38440478fae09dc206402d803600b4461403980a20e8a016c029149a002e01c86a3005a006c01480070096002c2cc804719de07ec51380b5013203746238ebf05761e541f582fb1b8a131a023c01b000e00a422688b9005a012c0f4859900721a8c4328217002a08d45858883067207ac26e812f033a222a005c02d0052001c02580390036002c2c8883303d2011c432843500aa02241018c63187a1f9a02ac02d0096006c0238865000e00a421a85e90bc21a44441899f02261c22023c01b060e0772005c6a3001600a201ec0c3132900e601680290252006c01c8833007a21940ba81dc807b006c01e88c28073006c461802d0052001c0f4844d009601ec01c823709e2160c71f862910c634c435e88fa807300a400d88c300f6012c2cc8007089a22e404184a5096a1a4c0f58c6302621244445822f0b9a0da40a0402d80361fe4016804b0052001c00d808f10ca021c6868038805b00b436d83790052001c00d87f91182072422688b9011e219402a883310160c341638333025e371417e822b008e222c0518049034a281413340a38052108c02583a507620e2c1b189b2811f006c3fc81e700e60a4c49c40558096006c0148007005a1b6c4608b0b089a22e41bc81fb144e2e5402a888b0846041400f819d015e1db437080a90146205202ac1eb000d00b6016801b0ff100b60168029000e032401c402d80361fe400d88c3005a0152041c07b009600a40038abf1c5617b4098407b809600a400386850b32179c58583810d961bdc5da83391bb101560258029000e1a140e4859900360154432830908f2097432182d503e20d5419983410d2601ec4cf40558096006c185402d80521134003401b805200b402a800b003602b40418055011d020e02a804b005200b4005801b015a0f9c003844d119e020c32d81b901ce285c39088970272253c20a838d048e059a041c04b005200b402a800b0b32001c259810b0591006e014802d00aa002c00d80830256023e36d83e6810700a401680550016001c226869113ba1a4c19c899f04ea01ee6e28191014e0302037c7150786244a00dc029005a01540058007089a012c2cc88cf003609d40e881a0803700a401680550016001c226804b0b32201400d88710612040c69b8691176a277419c899f04ea02e431b8dc5032236f428f80c08037072402a802d000e012c014800b0b3207ec5138a810036147c67140558106001c0148055096606e407380f9145612dc3e18029000e012c2c88211193a1b040478111067e22845c8405580f601bc00380cd00aa0c1c2dc8d8109c2041c07f869318c619dc33683590c2e187c3c84055800e012c0148bb5011e020c226833b106a01540f5882c819b001c0258029176a023c0418829089a1a4c63188670c2e187c23240c98c8611e2047c007009600a42c88bb50422020c6ae8c63133e044c1178029009621f448988e50ded020e0478007009600a42c88083096603e41088bb1176a22843818b9110aa17a43d2408f8052001c0258591010612cc10880c901f2037c226808f02162c2c47e40ad82aa012a041c0ad000e00a403d844d00de012c3488bb1176a1a4c441833915d6186c26e80cd01060d32066c0070052113410480e1019a2ca406d40e180e608641f7816881b7012c014859106ca070c307839e819b001c014844d00961644161882910ce00ec42f40ad80f600a40038bb10d2200b42268c630d26220c19c899f045e186c26e81910bb60c8413c83310e7e1d4a047c5910786) (ReplayFast.packedGroup 6 0x3140c48cad022e0bd4206403190e2219441484b107fa21bc018806310ce1bb45058497004e00cc42f839706c21e9446e87b718da18bc04082a7052900ce43284b114161bb4013843b00c60e540fb803b19be2f9c20e80330be21d94066403b90ca20a4258859f0dda0e545b18027092e018c01d861713ba27140e784db0eca21342f580cc80772194414859f0dda0e545b1816b092e0f3c0228093012e0e0c01d8a691b1a382c378871101e900c61fe886f10ca20a425884610062217c2d186590846018c285818f009204a4526805f80ae0e2c3b8876b0e5a073c04081be80af28f40f08233057e08f4636403b905208ac1a3803b0489012642f886f105221940cb81c504461fbc1cc802d04c100c643284b110520ff40b4816710de08ac2cf8031149a00ee0eb89dd08b60c0404580bb05ea371a018c59f0d1627746268c67016500ae011802b006200ec37588cf1abe018440280ed013500ee43888670962282c1af803b00bd00c61258031008e08740af85df0042012453f84b300e2000c32c8423040606ea024c24b0dd6018403888050006108c07682590406195c09d88a0808f092c1ca86eb00e100c64388031043a00ee2ef8a54806305e402285c902ce1174115803103562a24256403183ce202c4ed82208057230c4328023005605e41e780450062222c1c7821d02be024c2ef80210c2e2862018c80b1172092c1e78045005e0ff43fc8021143a09fc180822b0546038c0b6867d00920e0c1d58617198604dc303805f037a141c2ef88a10ca500ae56e81e7101605e4022821d044216542e48167055e11741404023804600c40154035823e0862018c1df03c6067c35b804503ba07b40ce83f5108a06941a780548057008c0ef8023008e04a40ec80770db6067c022844d005600d409f88cd0b3e2c2c10886b70942042c018888d06220f2407081e106be015c160829d015900c6250859f02fa05bc0f887e3059622ac2df8b290d8900ae09481d900ee00ac03e803b0252011407b8031094207c459e810b05d2035c07880f303920b2c242814d0c6e06340e183e1105a1ea45cd8ce10896048c26c81a308f6034c2088009050607ea01dc19f0d6e12840858b3d0db6119c094803103e20ba407986368063067c35b8045015a0fe41fa837d108a0694018834f06a600ec162407d8db607fc42f88290db621bc585844d008a03dc250810b07920d7c1b380ad028606343e280b90c6d011e01181d900ee1b6c2268047006a04fc06388cd135a167c58580b501da07a45a781fc808f008c0ec80770db60f8410c8487008e1b6c10c83e101ee128403e81f1038606344fa87f30fb2200c670844b09b2068c068847480fb03dc2508b3d0db607fc02280ad06be0fe422f8099034a096c07682bd115e15b43f9404783fe067c43787ef10be07141118829032e08440f4838316160d9c1b086b714f2011c24285bf167501de43281df089a1b6c460807d033e01dc015888b0b3a108c08281d910662c2c35b84a10cb2142c26e808901c3108c02280f90de6221c66b839f19be0d7c10482e881131a8c0a981e10b7e015c37b8a5102b901de22686db118201f40cf87f903d21adc25081d910660864585888b18e619640de81e0807704940a4403787de25743d48e351b2d00ae01d82188047008c022847900820222011c03701c208a403b81d102b20f84011802b0436271c4618897107e084419c8883020a1a446318bb1046a04bc11784390e762fc4089cdeb022617c20acc17903ce202c186805f02b209a41fc83d5041901de01b807701c3177c06080e1042e2afc258882a80ef01dc10e8023138e230c0e0c805107e26b407681c0804725ac011407787c200dc022816b0b92059c15b81d500ee16b423c41d583ce202c02f822100fe175c0ea421d83ce202c10e805e83a3074410c4037843e00dc114c03500fa27fc1754159805e08a201bc03709120f7c1e9844902b208a411ac3e1004600ac10d89c7118620fc44b8c63133e041419c888313ba1a44117810f025e136439d847b05d20e0c12789ca80570114020802a845305e4405830d04510566022848102d617241c681670a660adc092846f15fe056404f422980be101c1be402390e21a1443284b107c211840228c63045200ac0f5845b0d2615ec020885f054a17044378381004500de01b821f810e11e201bc0370942087c063803514f6230c54588ce843f00dc24c821e845321945778870806f00dc11a85df006a08a41754235806e021c224811f069508a634289af15b2286a08fc04502d6047a111c7ef10be20a4588886e843f074410f41a989ee06a423a4101820208761fc821280ef01140b585c902ce0adc03b41c590ca1fbc42f865b105101de022816b0b920e340b3846f0ef622bc16a8220806f0f4c0e88223018e04fc01a8229046a369c10e81c5031a01dc01b4235958a31cc44b422982de07c417282e901da286a111c1d10892087e10c834a843b01141be80ad03e20b941748a1b01da272210dc9c711d508661f0804502d60e343bd816e842f030407086048417011404a8bf9012508260f880ac832f20a43f7885f038e21ba041c083004106461c08189032e064400f82e683ff212c233884b0d8d026623388951006016469180988037006c1b6400785da001a038c01b00e102ce00d80b28303))) (q (q (ReplayFast.packedGroup 6 0x74c1af80fd0442084c09c896508be060c13d8075119e1284071809f076e06a2013c00309120f7c07681e700f6092c01380210b0a343409d80290057177c101877704b22282014c003078e0f7c11080a7026a0a042ad835f056200144b28427119d009e00181e700f60554043822103060a0407182b305dd009640584b112ea000c25881e700f61fbc6ad868b15b2177c11080a7026a060c1af80e31416263c22b83b70756219c075843908ee11c408784d906020bfc055823b0459007600e8003002e20cc0ba807b003204aa00ec00311861fe44328a1b05ca1a2c5128975002e31346568ca1004a12d40ca84370476076c7558301007a0c9200dc1e700f603040254011802e20fa007c003002e20a2003c2df01fe0bca001c0070812001c001840a80130b7c07f81e48007004400380270012069c41f88c303de003c0738073002a000c5858c3f01221c2c3b887a3009a233c1c58be1006a225c02c89d30b9e00a420084190646192446c400f907e0a5c46181ef05c201cc00a8003001e225c02c8225010a1284490801b183d003e1ca800f16c60172004c0070022009c004892f00e60054419800b0ff20ce4196830f127a318c034812f0c220f341178108801300440138007005a00740b58041002a00ac3428297008a07740198da70942123455f85df03720674422825b15fa0022015c68518ce20b434280330fd603545d8862706ce033a00ec02d052e01140ee8157015e03742ef83f7006600ac3428b9b0fd6122400e8abe80670774100402d9066002c3fc802d02d6222c02c86d7002a167c34281dd00660d7c06d83f9074e096c20c81268067002c14b8045037200aa016c00b052e01140ee80af0bbe00ae1c28abe804f00ac008401d89760352008c01d004e0044003802d006500e60438100806703ec36b8a7f006320cc51c88c0805b009c00880fb004e004440581e701ca0c346e08164804f0044432892f10e10046008801d800e102a008c01d000e004401389c7107e00b44758b0b06721a444cf8c63110604bc5c7822f0e760ba422081f9087e052a016c0070dad009e0088023938e230a008c023003a001c438885f1052009c09488650d0a1b5c4378c670672267c631812f171e061c1178deb02120f34313801106ce02ec6e3402986ce00e2013c01d10e2001c41487ef10ca1b5c129886e8047007400380230dae009c4e388c3107e23ac58583390d2207ac4cf8c63110604bc02e811d08c608bc05f40278dae04a4432887110521a1419c886f18c607ac117899f110604bc4338c67023a061c27381128047001c00e8023004e046c0f74027852e009c53d8da715421faa013c16b004d008e0b58028803b001c2058023003a0c340bc80451016079c2038144803b008c0bc8007005200b40f78339008a287400e88ce805b1a14375821d143624c2014c0450fde0ce450e80288047001c2058007006200b40114031852e05e4186848300da051c03287d3040e1ac2016c179008e009e02287f9067228740b988b8804721c4017868510ca0e543f780ef087604645828a1d09d20cfc3288e730edd003e039811f0315001e01183f30062003c0118007005a01cc00a8033034e20fc44b8805007601640e38a5f02320894013825e80670774022813301ae015452a81dd0bbe06740cd402d808a230c419888b00160ff442587f9002a01640e38445005a0d7c01d81b914be1bdc00f86f30d161d941c080c2800f00cc0b583cf008a07740c580dd0bbe0d7c0248007042e07941e380d712a901262588a7315b100fe41f803f1be604ca019c833001606bc0b583cf008a07740c58157018220ac1e381150f920fbc0358499166d00c6007802b82f2011406c80dd00330c1c0c985b907de0b7c0988356801f008c1f9802b004600c4019883f001e225c46183fd11d6108c00c8d5f096637240a880530cb100661fe88eb0846230c2d180490cb2142c73180570876023450584db06c227744548019058205742e08c6c80af168c01d805f00ae0f2c1c5891509dd01261fe88eb0846230c2d184a3095e018421d89dd020a0122030c8c3095e128c1fe88eb0846168c4ee81050792113c024c01902ba170c2e2866480331bdc19b864c801f00c44618019119e357c41f88c307fa23ac00c88cf011a2014001816b079e07240308b3d14161bb424b835f004e035c118804913ba271426c800f08ba104c03881d7038605ec05387030bbe1bda038c8c304160e0c538810f050201c424d8177042e1344113814107a205841624071801206b41c3400f82d6003c060815a80c3230c1fe88eb119e0234402800302d60e5425084af13ba012406b82e912ca07c40fc81f306be03340b880a70ec2398c2ef86f70e0101260e4817f030a127403c80750686003c22e84130092181200cc16b008a05a42e48167038611741158301021e12b410b8019009701fc0534033804600ac0188a5b004600ac018883307fa2304019888b12ea129450d868b032100ee211805916221114016804a806700ac011803102d620cc1fe88c11472167c1e7803300761fe453d8acf039205fc0c2849d00f201d41a1800f08ba104c415804982c6027a007c3cf001e001201dc8b9008a26b413f8af9188e08ac04a83830c0e23e4731844310f900ce419846102d2059c0eb822b14360c0451289dd040a) (ReplayFast.packedGroup 5 0xc211880b03ce16143218025009e233c1de80050bbe085c32683c7084e08e2002c003077a084c110807500f2156c0168317000900b6213841f04fa1812012c24b0029008e00184230b0a322c096850a8043092c00688970fe60056001832b0d16289457989a315aa03140c48cad1942220407485ab07ca08ec57c8e0e801f00044388015001e007652680198006202c0f3830d03920b1c1a1806700ea099c0c18214802b000c008800d10be108c2c287ef1a3a013c433800f000600041de8011001a190c0218015035611242138468802b000c40581e7077a0034065821304420d2403a80790ab601440028427083e09f459d4013912e29143f9401180020ff401384668003006c0018001001a077c07b86db002223cc0098015090a0b2c59f808f02990006064801d003200040108a5b00510086001800d061a008404182d903ce0554043826907f20cd2000c871001a217c0948023000620a434284b10b161f0c55f844d000208dc3148625004a037c0168425185d00b600180010c5208dc23986f316b601ba012c68509621f0c514834707ba048200cc003003a006430f8585004a00b42118655005e083c08283b5114100be05480a5130a28d440240258006187c3c088710fde1a14633878b00c607a40884019803a006401180250381008e0068022805b00344e38896803300341f38019001d008e010801985b2006200ec003004600740018d0d0021008e01188648033079c01080830071005636d89f91181003600683f30036000c00686db0219004636d8020801b0044006802c8023003401a801100320052008c011107d005601d800d806a102c01f800d00060054184802f041e00da00ac03d0029003601f800d0082190c017892f0061010601a800d0dae072a01fc03f006a102a01fc03f007a006c00a403f801a24bc18f403d8dae00d601e8035005900c60188864807b00d440288c30302003201dc805092a003201aca4d001900ce00b87ea805b00bc014c027107d00360068027005100ae13a80028053000c36b84671a1a102a008c0030dae00444754027802e000a00dcd0d00050046107840a801b000c006801102060c242dc8017006d0046001800d005e004401384b1005e006a013c003005e007600b8832801b00740068019000600240ee8017007d00260048677014602c41ae401980f60064183812a801b000c00e800d00220096258801b92ea003a006c07b03ce006c012880510e200340ab8604801b000c24480ed03ce202c03d824b004e003401085851a1a04ec0158003078e088409a821304f6156c03a809f0686114c002400d800600340f38155010e)) (q (ReplayFast.packedGroup 4 0x40068043001206c2007c00d0fe6003c0c0888a800f000c002801708161a8c00081750d16001a008c00507fa119a002c01b0009002624383a8800b0014013800108ce1b6c41f8dc1027900160018017000a119c004800103ba021c16a822104e60cb44234009800a119c000800d03ba002404382d504260fe4056400f801a003c416400b800224bc0054007949a000400383ef1c6a0be417881070cee0cf41ab81f4801f000400683070b72259c003886080030004205802b0036119c00086d6800b1a140db8002800300041f980110002003c0028015002600a4013800302520cac3458a25020a03140c48cad13e6220400f81a10f4a1bf41d882650f32016c2778cc4802b005400c8003084616140a7832f097203140c48cad149603e4288865f03661f5c66c8c94802b003400e8896800b003c0088001000a00540198002802b000c2c28005002a0d1441f8621046e2e8c4d680b507d10056013801480270034013882c800b003400280030b0a053c19784b9002603145258189195a03e432c865f036610b2002c021000a201456e880b03ce0884139880513921a2c512818913e62204192801f017a1c3a002c0030846202c0f3824b0b0a190c0068005068602840e680750426177c060865704de008c21988a1016e06d40cc892a800b) (q (ReplayFast.packedGroup 1 0x4184803701b2002c1004007800a102c0018017000e000400488050fd602743368192801300141f9800300221614003800f009e00040ba88cf0006) (ReplayFast.packedGroup 0 0x3002e00240038001000a0fcc0d34009800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440622 : (runProg 6 (evenMask 217) (s2440622,get4 s2440622 0) p2440622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h3 h22 h27 h28 h29 h33 h44 h58 h60 h64 h93 h94 h96 h106 h122 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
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
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2440622 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z885 u22 22),Z1957,Z2792⟩,⟨⟨(R u7 Z305 7),Z4094,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1075 u69 69) u93 93),Z2258,(R u121 Z3039 121)⟩,⟨Z477,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2435,Z3382⟩,⟨(R Z702 u94 94),(R Z1763 u106 106),Z2650,Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,Z908,Z2027,Z2813⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,(R u7 Z1145 7),Z2329,(R Z3155 u93 93)⟩,⟨Z520,(R (R u29 (R Z1470 u25 25) 29) u157 157),(R u57 Z2497 57),Z3446⟩,⟨(R u71 Z740 71),(R (R Z1840 u44 44) u164 164),Z2666,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z947,(R u57 Z2076 57),Z2857⟩,⟨⟨(R u1 Z398 1),(R Z4136 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1201,Z2349,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z583,(R u27 Z1572 27),Z2560,Z3519⟩,⟨(R Z782 u32 32),Z1869,(R u37 Z2703 37),Z3854⟩⟩,⟨⟨⟨Z179,Z4023,Z179,Z179⟩,(R (R Z996 u28 28) u148 148),Z2170,(R u57 Z2924 57)⟩,⟨⟨Z450,Z4156,Z450,Z450⟩,Z1288,Z2388,(R u128 (R Z3311 u124 124) 128)⟩,⟨Z626,Z1723,Z2607,Z3632⟩,⟨(R u1 Z827 1),(R u101 (R Z1904 u69 69) 101),Z2754,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,Z892,(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨(R u7 Z316 7),Z4104,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1123 u94 94),Z2276,(R u57 Z3111 57)⟩,⟨(R Z488 u106 106),(R u96 Z1432 96),Z2450,Z3388⟩,⟨(R u7 Z707 7),(R (R Z1788 u3 3) u33 33),Z2654,Z3699⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3981,(R u1 Z45 1),(R u1 Z45 1)⟩,Z914,Z2031,Z2824⟩,⟨⟨(R u7 Z342 7),Z4122,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1151 u151 151),Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z546,(R u29 Z1506 29),(R Z2511 u33 33),Z3471⟩,⟨(R u71 Z749 71),Z1846,Z2677,Z3771⟩⟩,⟨⟨⟨Z141,(R Z4006 u22 22),Z141,Z141⟩,(R Z969 u91 91),(R u121 Z2102 121),Z2869⟩,⟨⟨(R u65 Z415 65),Z4141,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u96 Z1213 96),Z2365,(R u128 Z3245 128)⟩,⟨Z593,(R u128 (R u96 Z1639 96) 128),(R (R Z2567 u58 58) u178 178),Z3545⟩,⟨(R u96 Z796 96),(R u37 Z1880 37),(R u37 Z2712 37),Z3898⟩⟩,⟨⟨⟨Z185,Z4027,Z185,Z185⟩,Z1018,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨⟨Z454,Z4161,Z454,Z454⟩,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2401,Z3320⟩,⟨(R (R Z651 u69 69) u93 93),Z1728,(R (R Z2618 u59 59) u179 179),Z3644⟩,⟨(R u65 Z845 65),(R u37 Z1908 37),Z2765,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3968,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,(R u101 (R u71 Z1999 71) 101),Z2800⟩,⟨⟨(R u71 Z321 71),Z4108,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1127 u94 94),(R u37 Z2287 37),(R u57 (R u29 Z3118 29) 57)⟩,⟨Z494,(R u29 Z1449 29),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3417⟩,⟨(R u7 Z716 7),Z1814,(R u60 Z2658 60),Z3742⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,Z2056,Z2833⟩,⟨⟨(R u71 Z361 71),Z4128,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1169 71),Z2341,(R u128 Z3186 128)⟩,⟨Z557,(R (R Z1526 u22 22) u32 32),(R u121 Z2525 121),Z3491⟩,⟨Z759,Z1854,Z2685,Z3811⟩⟩,⟨⟨⟨Z157,(R Z4010 u22 22),Z157,Z157⟩,Z974,Z2124,(R Z2882 u184 184)⟩,⟨⟨(R u65 Z427 65),Z4146,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1221,(R Z2376 u106 106),(R u128 (R u96 Z3294 96) 128)⟩,⟨Z597,(R u128 (R u96 Z1651 96) 128),(R Z2589 u122 122),Z3551⟩,⟨(R u96 Z801 96),(R u101 Z1890 101),(R Z2722 u181 181),Z3914⟩⟩,⟨⟨⟨Z190,Z4032,Z190,Z190⟩,Z1022,Z2217,(R u121 Z2940 121)⟩,⟨Z459,(R (R Z1336 u94 94) u122 122),Z2409,Z3324⟩,⟨Z671,(R Z1734 u33 33),Z2642,Z3651⟩,⟨Z864,(R u37 Z1913 37),(R Z2777 u22 22),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3972,(R u65 Z33 65),(R u65 Z33 65)⟩,Z904,Z2023,Z2807⟩,⟨⟨(R u71 Z330 71),Z4113,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1137 7),(R u101 Z2307 101),(R u121 Z3136 121)⟩,⟨(R u27 Z503 27),(R u29 Z1457 29),Z2483,Z3430⟩,⟨(R u7 Z723 7),Z1822,(R u60 Z2662 60),Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3993,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z928 27),Z2064,Z2847⟩,⟨⟨Z387,(R Z4132 u106 106),Z387,Z387⟩,(R u71 Z1175 71),Z2345,Z3211⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u29 (R u27 Z1566 27) 29),Z2547,Z3501⟩,⟨Z771,Z1864,(R Z2695 u124 124),Z3821⟩⟩,⟨⟨⟨Z161,(R Z4015 u22 22),Z161,Z161⟩,Z982,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 Z2893 128)⟩,⟨⟨Z443,Z4151,Z443,Z443⟩,(R u96 Z1226 96),Z2382,(R u128 Z3304 128)⟩,⟨(R u29 Z609 29),(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3602⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),(R u101 Z2745 101),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z293,(R Z4086 u106 106),Z293,Z293⟩,(R (R Z1046 u5 5) u22 22),Z2221,(R u121 Z2944 121)⟩,⟨Z465,(R (R Z1340 u94 94) u122 122),Z2424,Z3351⟩,⟨Z689,Z1754,Z2646,Z3666⟩,⟨Z878,(R u101 Z1938 101),Z2784,(R Z3951 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3956,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z887 u22 22),Z1958,Z2793⟩,⟨⟨(R u7 Z306 7),Z4096,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1108,Z2267,Z3105⟩,⟨Z478,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2437,Z3384⟩,⟨(R Z703 u94 94),Z1765,Z2651,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3978,(R u1 Z39 1),(R u1 Z39 1)⟩,Z909,Z2028,Z2815⟩,⟨⟨(R u7 Z339 7),Z4119,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1146 7),Z2330,Z3158⟩,⟨Z523,(R (R u29 Z1471 29) u157 157),(R u57 Z2499 57),Z3449⟩,⟨(R u71 Z742 71),(R (R Z1842 u44 44) u164 164),(R u60 Z2667 60),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3999 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z950,(R u57 Z2080 57),Z2859⟩,⟨⟨(R u1 Z402 1),(R Z4138 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1203 u22 22) u32 32),Z2351,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z587,(R u96 Z1588 96),(R (R Z2562 u58 58) u178 178),Z3521⟩,⟨Z785,Z1870,(R u37 Z2706 37),Z3866⟩⟩,⟨⟨⟨Z181,Z4024,Z181,Z181⟩,Z1011,Z2183,(R u57 Z2926 57)⟩,⟨⟨Z451,Z4157,Z451,Z451⟩,Z1305,Z2389,Z3317⟩,⟨Z629,Z1724,Z2613,Z3633⟩,⟨(R (R Z833 u25 25) u145 145),Z1905,Z2755,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3961 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R u37 (R u7 Z1974 7) 37),Z2797⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4105 u106 106),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1124 u94 94),(R u37 Z2278 37),(R u57 (R u29 Z3112 29) 57)⟩,⟨(R Z490 u106 106),Z1434,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3390⟩,⟨(R u7 Z710 7),(R (R Z1791 u3 3) u33 33),(R u60 Z2655 60),Z3701⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3986,(R u65 Z62 65),(R u65 Z62 65)⟩,Z917,Z2033,Z2829⟩,⟨⟨(R u7 Z343 7),Z4123,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1161 71),Z2336,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z547,(R u29 Z1507 29),(R u121 Z2516 121),Z3472⟩,⟨(R u71 Z751 71),Z1848,Z2679,Z3773⟩⟩,⟨⟨⟨Z153,(R Z4007 u22 22),Z153,Z153⟩,Z970,(R u121 Z2106 121),Z2875⟩,⟨⟨(R u65 Z418 65),Z4142,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1215,Z2370,(R u128 Z3247 128)⟩,⟨Z594,(R u128 (R u96 Z1641 96) 128),Z2579,Z3546⟩,⟨Z797,(R u37 Z1885 37),(R u37 Z2714 37),Z3900⟩⟩,⟨⟨⟨Z186,Z4028,Z186,Z186⟩,Z1019,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,Z1316,Z2404,Z3321⟩,⟨Z652,Z1729,(R (R Z2619 u59 59) u179 179),Z3645⟩,⟨(R u65 Z847 65),(R u37 Z1910 37),Z2767,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,(R u101 (R u71 Z2000 71) 101),Z2801⟩,⟨⟨(R u71 Z322 71),Z4109,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1128 u94 94),(R u37 Z2291 37),(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u27 Z496 27),(R u29 Z1450 29),(R u128 Z2464 128),Z3424⟩,⟨(R u7 Z719 7),Z1817,Z2659,Z3746⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z922 27),Z2058,Z2837⟩,⟨⟨(R u71 Z369 71),Z4129,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),Z2342,(R u128 Z3187 128)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1553,(R u121 Z2529 121),Z3495⟩,⟨Z762,Z1857,Z2686,Z3816⟩⟩,⟨⟨⟨Z158,(R Z4011 u22 22),Z158,Z158⟩,Z976,Z2126,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u65 Z430 65),Z4147,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u96 Z1222 96),(R Z2377 u106 106),(R u128 Z3298 128)⟩,⟨Z598,(R u128 (R u96 Z1652 96) 128),Z2590,Z3598⟩,⟨(R u96 Z803 96),(R u101 Z1891 101),(R u101 Z2729 101),Z3916⟩⟩,⟨⟨⟨Z247,Z4033,Z247,Z247⟩,Z1023,Z2218,(R u121 Z2941 121)⟩,⟨Z460,(R (R Z1337 u94 94) u122 122),Z2414,Z3325⟩,⟨(R Z675 u142 142),(R Z1735 u33 33),Z2643,Z3661⟩,⟨Z866,(R u101 Z1932 101),(R Z2778 u22 22),Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3973,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z905,Z2024,Z2808⟩,⟨⟨(R u71 Z331 71),(R Z4114 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1139 7),(R u101 Z2311 101),(R u121 Z3137 121)⟩,⟨(R u27 Z509 27),(R u29 Z1461 29),Z2488,Z3441⟩,⟨(R u7 Z725 7),Z1825,Z2663,Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z932 27),(R u57 Z2067 57),Z2850⟩,⟨⟨(R u1 Z389 1),(R Z4133 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1177,Z2346,Z3227⟩,⟨Z575,(R u29 Z1568 29),Z2548,Z3505⟩,⟨Z773,Z1866,(R Z2698 u124 124),Z3823⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4016 u22 22),(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z992 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 Z2903 128)⟩,⟨⟨Z444,Z4152,Z444,Z444⟩,Z1227,Z2383,(R u128 (R u96 Z3305 96) 128)⟩,⟨(R u29 Z611 29),(R u101 (R u65 Z1703 65) 101),Z2594,Z3603⟩,⟨(R u1 Z817 1),(R u101 Z1898 101),(R u101 Z2746 101),Z3924⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4088,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1050,Z2222,(R (R u121 Z2945 121) u122 122)⟩,⟨Z467,(R u27 Z1358 27),Z2427,Z3352⟩,⟨Z696,Z1757,Z2647,Z3668⟩,⟨Z879,(R u101 Z1939 101),Z2786,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3958,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z889 u22 22),(R u37 (R u7 Z1962 7) 37),Z2794⟩,⟨⟨(R u7 Z314 7),Z4100,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1114,(R (R Z2272 u106 106) u124 124),(R u57 Z3106 57)⟩,⟨Z480,(R (R (R u27 (R Z1367 u25 25) 27) u59 59) u155 155),Z2439,Z3385⟩,⟨(R Z704 u94 94),Z1773,(R u60 Z2652 60),Z3694⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3979,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,Z2029,Z2817⟩,⟨⟨(R u7 Z340 7),Z4120,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),Z2332,Z3166⟩,⟨Z526,(R (R u29 (R Z1472 u25 25) 29) u157 157),(R u57 Z2503 57),Z3469⟩,⟨(R u71 Z745 71),(R (R Z1843 u44 44) u164 164),Z2674,Z3767⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4004 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z964 u91 91),(R u57 Z2083 57),Z2862⟩,⟨⟨(R u1 Z405 1),(R Z4139 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R Z1206 u22 22) u32 32),Z2353,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z588,(R u96 Z1589 96),(R (R Z2563 u58 58) u178 178),Z3524⟩,⟨(R u96 Z787 96),(R u37 Z1875 37),(R u37 Z2708 37),Z3868⟩⟩,⟨⟨⟨Z182,(R Z4025 u106 106),Z182,Z182⟩,Z1015,Z2188,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z452,Z4158,Z452,Z452⟩,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2392,Z3318⟩,⟨Z632,Z1726,(R (R Z2615 u59 59) u179 179),Z3635⟩,⟨(R u65 Z840 65),(R u37 Z1906 37),Z2758,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3962,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,(R u101 (R u71 Z1988 71) 101),Z2798⟩,⟨⟨(R u71 Z319 71),Z4106,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1125,(R u37 Z2281 37),(R u57 Z3116 57)⟩,⟨(R Z491 u106 106),(R u96 Z1437 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3412⟩,⟨(R u7 Z713 7),Z1799,(R u60 Z2656 60),Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,Z918,Z2034,Z2830⟩,⟨⟨(R u7 Z344 7),Z4124,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1165 71),Z2339,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z548,(R u29 Z1510 29),(R u121 Z2519 121),Z3475⟩,⟨Z754,Z1852,Z2680,Z3774⟩⟩,⟨⟨⟨Z155,(R (R Z4008 u22 22) u106 106),Z155,Z155⟩,Z971,(R u121 Z2109 121),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z422 65),Z4143,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u96 Z1219 96),Z2371,Z3263⟩,⟨Z595,(R u96 Z1649 96),Z2583,Z3547⟩,⟨(R u96 Z798 96),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2716 37),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z187,Z4029,Z187,Z187⟩,Z1020,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨⟨Z456,Z4164,Z456,Z456⟩,Z1317,Z2407,Z3322⟩,⟨Z664,Z1730,Z2626,Z3647⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),Z2770,(R Z3941 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,Z2011,Z2805⟩,⟨⟨(R u71 Z327 71),Z4110,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1129,(R Z2299 u173 173),(R u57 (R u29 Z3124 29) 57)⟩,⟨Z497,(R u29 Z1451 29),(R u128 Z2473 128),Z3425⟩,⟨(R u7 Z720 7),Z1818,Z2660,Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3991,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,Z2061,Z2839⟩,⟨⟨(R u71 Z370 71),Z4130,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1172 71),Z2343,(R u128 Z3198 128)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u29 (R u27 Z1564 27) 29),(R u121 Z2532 121),Z3496⟩,⟨Z765,Z1858,Z2689,Z3817⟩⟩,⟨⟨⟨Z159,(R Z4012 u22 22),Z159,Z159⟩,Z977,Z2135,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z436,Z4148,Z436,Z436⟩,(R u96 Z1223 96),(R Z2378 u106 106),(R u128 (R u96 Z3299 96) 128)⟩,⟨Z599,(R u96 (R Z1653 u94 94) 96),(R Z2591 u122 122),Z3599⟩,⟨Z806,(R u101 Z1892 101),(R u101 Z2732 101),Z3919⟩⟩,⟨⟨⟨Z287,Z4080,Z287,Z287⟩,(R u29 Z1034 29),Z2219,(R u121 Z2942 121)⟩,⟨Z461,(R Z1338 u122 122),Z2420,Z3327⟩,⟨Z680,(R Z1737 u33 33),Z2644,Z3663⟩,⟨Z868,(R u101 Z1936 101),Z2781,Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,Z3974,Z35,Z35⟩,Z906,Z2025,Z2810⟩,⟨⟨(R u71 Z332 71),(R Z4115 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1141 7),(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨(R u27 Z512 27),(R (R u29 (R Z1468 u25 25) 29) u157 157),(R u57 Z2490 57),Z3443⟩,⟨(R Z728 u143 143),Z1831,(R u60 Z2664 60),Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3995,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z935 27),(R u57 Z2070 57),Z2855⟩,⟨⟨(R u1 Z392 1),(R Z4134 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1182,Z2347,Z3231⟩,⟨Z576,(R u29 Z1569 29),Z2551,Z3506⟩,⟨Z776,Z1867,(R Z2699 u124 124),Z3824⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4021,(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z994 u28 28) u148 148),(R (R Z2142 u58 58) u170 170),Z2908⟩,⟨⟨Z446,Z4153,Z446,Z446⟩,(R u121 Z1270 121),Z2385,(R u128 (R u96 Z3306 96) 128)⟩,⟨(R u29 Z618 29),(R u101 (R u65 Z1704 65) 101),Z2601,Z3604⟩,⟨(R u1 Z821 1),(R u101 Z1899 101),Z2748,Z3926⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1053,Z2254,(R u121 Z3036 121)⟩,⟨Z469,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2430,Z3353⟩,⟨(R Z699 u94 94),(R Z1760 u106 106),Z2648,Z3670⟩,⟨Z880,(R u101 Z1940 101),Z2788,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3959,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z891,(R u37 (R u7 Z1971 7) 37),Z2795⟩,⟨⟨(R u7 Z315 7),Z4102,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1121,(R (R Z2275 u106 106) u124 124),(R u57 Z3110 57)⟩,⟨Z483,(R u96 Z1431 96),Z2444,Z3386⟩,⟨Z705,(R (R Z1787 u3 3) u33 33),Z2653,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3980 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,Z913,Z2030,Z2821⟩,⟨⟨(R u7 Z341 7),Z4121,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),Z2333,Z3178⟩,⟨(R Z540 u91 91),(R (R u29 (R Z1473 u25 25) 29) u157 157),(R u57 Z2506 57),Z3470⟩,⟨(R u71 Z746 71),(R (R Z1844 u44 44) u164 164),Z2676,Z3769⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4005 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z967 u91 91),(R Z2086 u33 33),Z2863⟩,⟨⟨(R (R Z410 u25 25) u137 137),Z4140,(R (R Z410 u25 25) u137 137),(R (R Z410 u25 25) u137 137)⟩,(R u96 Z1210 96),Z2354,(R (R Z3237 u59 59) u191 191)⟩,⟨Z590,(R (R Z1605 u91 91) u93 93),(R (R Z2565 u58 58) u178 178),Z3525⟩,⟨(R u96 Z790 96),(R u37 Z1876 37),(R u37 Z2710 37),Z3896⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,Z1017,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨Z453,Z4160,Z453,Z453⟩,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2394,Z3319⟩,⟨(R (R Z649 u69 69) u93 93),Z1727,(R (R Z2616 u59 59) u179 179),Z3641⟩,⟨(R u65 Z843 65),(R u37 Z1907 37),Z2764,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3967,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1126 u94 94),(R u37 Z2285 37),(R u57 Z3117 57)⟩,⟨Z493,(R (R Z1444 u91 91) u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3415⟩,⟨(R u7 Z714 7),Z1813,Z2657,Z3706⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z919 27),Z2035,Z2832⟩,⟨⟨(R Z360 u136 136),Z4125,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1167 71),Z2340,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z551,Z1519,(R u121 Z2523 121),Z3488⟩,⟨Z758,Z1853,Z2683,Z3810⟩⟩,⟨⟨⟨Z156,(R Z4009 u22 22),Z156,Z156⟩,Z973,Z2122,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),Z4145,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1220,Z2375,(R u128 Z3293 128)⟩,⟨Z596,(R u128 (R u96 Z1650 96) 128),(R Z2588 u122 122),Z3550⟩,⟨(R u96 Z800 96),(R u101 Z1889 101),(R u37 Z2719 37),Z3904⟩⟩,⟨⟨⟨Z189,Z4030,Z189,Z189⟩,Z1021,Z2201,(R u121 Z2939 121)⟩,⟨⟨Z458,Z4167,Z458,Z458⟩,Z1328,Z2408,Z3323⟩,⟨Z668,Z1732,Z2641,Z3649⟩,⟨Z859,(R u37 Z1912 37),(R Z2776 u22 22),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3971 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,Z2022,Z2806⟩,⟨⟨(R u71 Z328 71),Z4112,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1135 7),(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨(R u27 Z499 27),(R u29 Z1456 29),(R u128 Z2481 128),Z3427⟩,⟨(R u7 Z722 7),Z1819,(R u60 Z2661 60),Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z926 27),Z2062,Z2843⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,(R u71 Z1174 71),Z2344,(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u29 (R u27 Z1565 27) 29),Z2541,Z3500⟩,⟨Z769,Z1859,Z2692,Z3820⟩⟩,⟨⟨⟨Z160,(R Z4013 u22 22),Z160,Z160⟩,Z980,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z440,Z4149,Z440,Z440⟩,(R u96 Z1225 96),(R Z2381 u106 106),(R u128 (R u96 Z3300 96) 128)⟩,⟨(R u29 Z605 29),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3601⟩,⟨Z811,(R u101 Z1895 101),(R u101 Z2742 101),Z3920⟩⟩,⟨⟨⟨Z290,Z4084,Z290,Z290⟩,(R u29 Z1041 29),Z2220,(R u121 Z2943 121)⟩,⟨Z462,(R (R Z1339 u94 94) u122 122),Z2421,Z3328⟩,⟨Z687,Z1750,Z2645,Z3665⟩,⟨Z873,(R u101 Z1937 101),Z2783,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3975,(R u1 Z37 1),(R u1 Z37 1)⟩,Z907,Z2026,Z2811⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4117,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1143 7),Z2325,(R u121 Z3143 121)⟩,⟨(R Z515 u3 3),(R (R u29 (R Z1469 u25 25) 29) u157 157),(R u57 Z2493 57),Z3445⟩,⟨(R u71 Z736 71),(R (R Z1839 u44 44) u164 164),(R u60 Z2665 60),Z3755⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,(R Z940 u3 3),(R u57 Z2074 57),Z2856⟩,⟨⟨(R u1 Z396 1),(R Z4135 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1189,Z2348,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z579,(R u27 Z1571 27),Z2553,Z3517⟩,⟨(R Z779 u32 32),Z1868,Z2700,Z3825⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4022,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z995 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨⟨Z447,Z4154,Z447,Z447⟩,(R u121 Z1271 121),Z2386,(R u128 (R u96 Z3310 96) 128)⟩,⟨(R Z621 u5 5),Z1712,Z2606,Z3613⟩,⟨(R u1 Z823 1),(R u101 Z1901 101),Z2753,Z3928⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4092,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1056,Z2256,(R u121 Z3037 121)⟩,⟨Z472,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2432,Z3359⟩,⟨(R Z701 u94 94),(R Z1762 u106 106),(R u60 Z2649 60),Z3689⟩,⟨Z884,(R u101 Z1941 101),Z2790,Z3954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440622 ok2440622)
