import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116559775957036) (lf 286725) (lf 286725)) (lf 129205167055019) (lf 15906480269) (lf 16712016101)) (node (node (lf 1269909) (lf 131954818023496) (lf 1269909) (lf 1269909)) (lf 3959840803) (lf 423386199232135190) (lf 141303419363561)) (node (lf 10671595675) (lf 69823216672799) (lf 6241820749) (lf 1157561459784024256)) (node (lf 123705863954585) (lf 125908377247941) (lf 7181475939) (lf 3228009))) (node (node (node (lf 13745036271621) (lf 123157516910646) (lf 13745036271621) (lf 13745036271621)) (lf 3288719403) (lf 62128917192777) (lf 16040943843)) (node (node (lf 1745045) (lf 2031823) (lf 1745045) (lf 1745045)) (lf 252231819058266134) (lf 119311441764505) (lf 6577340466)) (node (lf 121508719763613) (lf 140200551866527) (lf 69825498701911) (lf 3244303)) (node (lf 8265006124671624741008) (lf 57729796874311) (lf 128108474425541) (lf 13422362631))) (node (node (node (lf 112711552868493) (lf 131953878499386) (lf 112711552868493) (lf 112711552868493)) (lf 16040452267) (lf 8855378520966094717072) (lf 69826572574767)) (node (node (lf 118208171548823) (lf 125359358771296) (lf 118208171548823) (lf 118208171548823)) (lf 34088820228122) (lf 136903761928345) (lf 1144052309766652090)) (node (lf 6375858207) (lf 35737886392352) (lf 9371954918371161129118) (lf 3326247)) (node (lf 1368103) (lf 119310502109321) (lf 495452590436827174) (lf 109961363914776))) (node (node (node (lf 3288473609) (lf 1695811) (lf 3288473609) (lf 3288473609)) (lf 106114751783085) (lf 50583239802948) (lf 9372026984762365821102)) (node (lf 252215324504653832) (lf 1564735) (lf 16846135515) (lf 1153061709118423230)) (node (lf 53330676293663) (lf 811075) (lf 123710025113761) (lf 3195211)) (node (lf 15637717129) (lf 1925339) (lf 1621357445551800420) (lf 109961632350236)))) (node (node (node (node (lf 2483101701) (lf 126455380754476) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 778319) (lf 16175145161)) (node (node (lf 115459056910484) (lf 14228774996) (lf 115459056910484) (lf 115459056910484)) (lf 1540244) (lf 423386199232135190) (lf 141303419347121)) (node (lf 14698373275) (lf 106115691405487) (lf 123709890978005) (lf 3227907)) (node (lf 123705863938201) (lf 1630279) (lf 7181459491) (lf 3285391))) (node (node (node (lf 10268844169) (lf 16644489270) (lf 10268844169) (lf 10268844169)) (lf 3154468903) (lf 101553310987325458780586000) (lf 132507057873125)) (node (node (lf 14295474325) (lf 123159530176596) (lf 14295474325) (lf 14295474325)) (lf 104465886920854) (lf 136903762043081) (lf 16779067602)) (node (lf 8117288054694580748428) (lf 9371810785588751483038) (lf 69825364418591) (lf 3195157)) (node (lf 2886000675) (lf 57729259970569) (lf 1062977070778040484) (lf 15033171975))) (node (node (node (lf 9961593105864873607174) (lf 109964048269376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 6107603027) (lf 110621361578709332567638062)) (node (node (lf 118209782210711) (lf 139653010145376) (lf 118209782210711) (lf 118209782210711)) (lf 855787295844155546) (lf 9150562459341049888920) (lf 8523726910)) (node (lf 12819112095) (lf 141300197728433) (lf 53332555735073) (lf 3211577)) (node (lf 10846928735012479320070) (lf 8560226109437932765320) (lf 127008828350631) (lf 117657945423896))) (node (node (node (lf 5436219409) (lf 15301640259) (lf 5436219409) (lf 5436219409)) (lf 12953460909) (lf 50583239688212) (lf 62129856913457)) (node (lf 88520954912905) (lf 69823350956091) (lf 9224371956933029675162) (lf 141304358969569)) (node (lf 35736342732817) (lf 55531042054213) (lf 123709890961569) (lf 3211601)) (node (lf 127555161342088) (lf 6241787981) (lf 136904835916005) (lf 117658213859356)))) (node (node (node (node (lf 4630683653) (lf 102266795671606) (lf 4630683653) (lf 4630683653)) (lf 26391299309580) (lf 1827023) (lf 7449960547)) (node (node (lf 46730922074117) (lf 15034081376) (lf 46730922074117) (lf 46730922074117)) (lf 34638441930803) (lf 999917878962176198) (lf 9445818464107210014896)) (node (lf 18143888187405) (lf 106115691372703) (lf 123709890928797) (lf 3326211)) (node (lf 106113677861009) (lf 98531217821735768159698950) (lf 128658297356515) (lf 3187075))) (node (node (node (lf 109961364504713) (lf 109963645616186) (lf 109961364504713) (lf 109961364504713)) (lf 7449468967) (lf 114912724066449) (lf 132507057627309)) (node (node (lf 47832447000599) (lf 16644735060) (lf 47832447000599) (lf 47832447000599)) (lf 104465886920854) (lf 136904298930389) (lf 17181909208)) (node (lf 2214846491) (lf 35738356228129) (lf 105785658223678075989245982) (lf 3162395)) (node (lf 1351717) (lf 468414498119122952) (lf 61029942616135) (lf 2031623))) (node (node (node (lf 1433759) (lf 117660629778496) (lf 1433759) (lf 1433759)) (lf 62126769446959) (lf 14698586323) (lf 140203907735787)) (node (node (lf 31337759301653) (lf 139653278580836) (lf 31337759301653) (lf 31337759301653)) (lf 1126004372998013082) (lf 6376104027) (lf 141304358887647)) (node (lf 12819095703) (lf 1153027620231151792) (lf 436900847076114464) (lf 3350935)) (node (lf 15503646887) (lf 745549) (lf 1044962122311188646) (lf 131951596797976))) (node (node (node (lf 10805715081) (lf 17046683715) (lf 10805715081) (lf 10805715081)) (lf 132504104607917) (lf 121510330671253) (lf 508967238012370992)) (node (lf 972861642219094152) (lf 69823350956079) (lf 53332555816989) (lf 141304358772929)) (node (lf 53328528744465) (lf 46734412128261) (lf 9445746397716005191888) (lf 3227987)) (node (lf 32438747504683) (lf 414375151351136268) (lf 16175145191) (lf 131951865233436)))) (node (node (node (node (lf 188423) (lf 12214460470) (lf 188423) (lf 188423)) (lf 6936768500368374268044) (lf 62127843418185) (lf 16040960235)) (node (node (lf 10537345173) (lf 15436734566) (lf 10537345173) (lf 10537345173)) (lf 31339772698647) (lf 999917328870719638) (lf 9445818463007429755056)) (node (lf 414348759850450956) (lf 105015911309487) (lf 995415378645057692) (lf 3178765)) (node (lf 7084274890716363292816) (lf 126458200178887) (lf 468429893160960036) (lf 11543085063))) (node (node (node (lf 42334217805837) (lf 117660227125306) (lf 42334217805837) (lf 42334217805837)) (lf 12819243183) (lf 123709085524113) (lf 62129856929895)) (node (node (lf 10671562903) (lf 126458199326806) (lf 10671562903) (lf 10671562903)) (lf 171528109367320) (lf 136903762026649) (lf 17114816731)) (node (lf 4228112411) (lf 35738289111088) (lf 123710025162911) (lf 3178785)) (node (lf 1417381) (lf 119310502125705) (lf 495453140528414790) (lf 100065759117336))) (node (node (node (lf 1187857) (lf 131954281152576) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 1794259) (lf 140203773485287)) (node (node (lf 31337759285257) (lf 16644964464) (lf 31337759285257) (lf 31337759285257)) (lf 12953559213) (lf 6107586587) (lf 140204578824383)) (node (lf 18144022470681) (lf 1153027620096835744) (lf 123710025212113) (lf 3227975)) (node (lf 11208532105) (lf 1794253) (lf 62129454243941) (lf 100066027552796))) (node (node (node (lf 14027071633) (lf 117661166649416) (lf 14027071633) (lf 14027071633)) (lf 132504104607889) (lf 990909030104334484) (lf 132507192107241)) (node (lf 32437673631771) (lf 69823216705591) (lf 53332555767837) (lf 141303419248833)) (node (lf 88521357631641) (lf 97926681079912863791333380) (lf 9445746397715736690848) (lf 3244383)) (node (lf 58827831877675) (lf 14832738501) (lf 136905372803301) (lf 102266124582956))))) (node (node (node (node (node (lf 1161964990027055108) (lf 117659287601196) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 128654538801323) (lf 1695823) (lf 15638241481)) (node (node (lf 1728661) (lf 16644636744) (lf 1728661) (lf 1728661)) (lf 12684927125) (lf 51682885648406) (lf 141303419363537)) (node (lf 12550643867) (lf 96111964126363120197550110) (lf 51132995575837) (lf 3162371)) (node (lf 123708011454623) (lf 116561924391109) (lf 6778806307) (lf 3342697))) (node (node (node (lf 40133852209157) (lf 125356540198966) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 53331750363153) (lf 16846282987)) (node (node (lf 10537345173) (lf 17046683727) (lf 10537345173) (lf 10537345173)) (lf 279253966913847318) (lf 123709622509769) (lf 2056419)) (node (lf 121508719730837) (lf 140200551833775) (lf 53332690001951) (lf 3260687)) (node (lf 8265006124671490523280) (lf 44535120453641) (lf 125909316706469) (lf 1695751))) (node (node (node (lf 112711552966797) (lf 16644522042) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 8855446076609906966672) (lf 69826438324327)) (node (node (lf 118209782161559) (lf 126458870415456) (lf 118209782161559) (lf 118209782161559)) (lf 32438948806682) (lf 9150593986187843240136) (lf 2089087)) (node (lf 3468267126628559306774) (lf 106115691421857) (lf 9371950412022486253726) (lf 3178801)) (node (lf 30239724199971) (lf 119311039013001) (lf 131407277777063) (lf 10201194520))) (node (node (node (lf 5435957257) (lf 14227767363) (lf 5435957257) (lf 5435957257)) (lf 12953460911) (lf 50583239802900) (lf 9372022478413690945710)) (node (lf 252219172996694024) (lf 35738356244535) (lf 14832853147) (lf 1153061708313116862)) (node (lf 18143888220177) (lf 1613893) (lf 141302345490593) (lf 3244363)) (node (lf 96768164659336) (lf 128657491869900) (lf 1621353597059760200) (lf 10469629980)))) (node (node (node (node (lf 4630585349) (lf 131952938975276) (lf 4630585349) (lf 4630585349)) (lf 26941055131685) (lf 909391) (lf 16712016073)) (node (node (lf 1220629) (lf 14362001487) (lf 1220629) (lf 1220629)) (lf 1343636) (lf 119311441748119) (lf 132507057660081)) (node (lf 981886983952629915) (lf 106115691405471) (lf 123709890977949) (lf 3252619)) (node (lf 106113677893777) (lf 56630687899719) (lf 15504023779) (lf 3309935))) (node (node (node (lf 110511187435657) (lf 139650191573046) (lf 110511187435657) (lf 110511187435657)) (lf 4228243499) (lf 101553901283135817486237712) (lf 132507057873069)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 12752183462) (lf 119311441666201) (lf 141303956185305)) (node (lf 8117414157133615939732) (lf 9371806279240076607646) (lf 105784551419033653416149022) (lf 3277077)) (node (lf 6644097059) (lf 57729796874249) (lf 1044961022799544484) (lf 15301640199))) (node (node (node (lf 1302673) (lf 12885549120) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 6107619411) (lf 110621361578709332299202606)) (node (node (lf 963870386419859607) (lf 126459138850916) (lf 963870386419859607) (lf 963870386419859607)) (lf 1126004373065261226) (lf 9150593986187843141784) (lf 8523595838)) (node (lf 14966595743) (lf 141300197728417) (lf 53332622934096) (lf 3227961)) (node (lf 10847144907794593103878) (lf 8560262138234951729288) (lf 131407143297191) (lf 123155503644696))) (node (node (node (lf 9731940489) (lf 15435874371) (lf 9731940489) (lf 9731940489)) (lf 11879686289) (lf 121510599237843) (lf 62129856716849)) (node (lf 119307280490633) (lf 35738356211759) (lf 1810525) (lf 141304358969537)) (node (lf 53328528777233) (lf 46734143692805) (lf 123709890896033) (lf 3244369)) (node (lf 127555161325704) (lf 5436448781) (lf 15638257893) (lf 123155772080156)))) (node (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (lf 24741830492172) (lf 1958095) (lf 7449960491)) (node (node (lf 46731190509573) (lf 15301640271) (lf 46731190509573) (lf 46731190509573)) (lf 31339772796951) (lf 999917878962176150) (lf 8892402629997261095088)) (node (lf 414348759850500116) (lf 140200686117047) (lf 123709890863261) (lf 3350935)) (node (lf 123705863905425) (lf 127008023060679) (lf 1876069) (lf 3219847))) (node (node (node (lf 1155085) (lf 12482895930) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 132506252353741) (lf 1080994218401956012)) (node (node (lf 47832447049751) (lf 139652204838996) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558553) (lf 123709622493337) (lf 16712007896)) (node (lf 2214846487) (lf 35738356162593) (lf 123710025195735) (lf 3195163)) (node (lf 55528357404707) (lf 468418346611163144) (lf 61029942616103) (lf 17046683655))) (node (node (node (lf 1695903) (lf 123158187999296) (lf 1695903) (lf 1695903)) (lf 35737416605713) (lf 1745107) (lf 140203907735783)) (node (node (lf 18143619768329) (lf 131956831289446) (lf 18143619768329) (lf 18143619768329)) (lf 12953559227) (lf 6241869907) (lf 141304358887615)) (node (lf 14966579351) (lf 1153027620231151776) (lf 53332622835744) (lf 3178821)) (node (lf 127005875364007) (lf 876635) (lf 1071984270166769830) (lf 16644243480))) (node (node (node (lf 11879456905) (lf 13422420040) (lf 11879456905) (lf 11879456905)) (lf 12953460881) (lf 990910679573217476) (lf 62129789599792)) (node (lf 972865490711134344) (lf 69823350956063) (lf 6241869909) (lf 141303956250849)) (node (lf 53330676293657) (lf 55530505150469) (lf 8302034753247350751392) (lf 3277139)) (node (lf 58827026571307) (lf 14027432133) (lf 136904835915977) (lf 16644276252)))) (node (node (node (node (lf 319495) (lf 13893025846) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 62128917192781) (lf 15906726115)) (node (node (lf 1253525) (lf 16107044943) (lf 1253525) (lf 1253525)) (lf 34638307581975) (lf 123709622509781) (lf 811091)) (node (lf 103914654638235) (lf 105015911309471) (lf 1826911) (lf 3195149)) (node (lf 8264866511433774596240) (lf 1646665) (lf 55531914428452) (lf 12214255623))) (node (node (node (lf 9887797112474236461060) (lf 123157785346106) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040468655) (lf 132505178546321) (lf 69826572574827)) (node (node (lf 12282175639) (lf 131955757547606) (lf 12282175639) (lf 12282175639)) (lf 1531963) (lf 136904298930377) (lf 17114816699)) (node (lf 6375596059) (lf 35738289111072) (lf 140202833862815) (lf 3309861)) (node (lf 15369347237) (lf 119311039013061) (lf 495453140528414758) (lf 102264782405656))) (node (node (node (lf 1140957193) (lf 16644571200) (lf 1140957193) (lf 1140957193)) (lf 11216124826914795126800) (lf 1744981) (lf 140203773485231)) (node (node (lf 2066179465188917542920) (lf 139654083887216) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 12953559197) (lf 423388948615282714) (lf 140203773386943)) (node (lf 35736342749213) (lf 565315) (lf 123710025212065) (lf 3260743)) (node (lf 15637733541) (lf 1925325) (lf 57731273498697) (lf 102265050841116))) (node (node (node (lf 14027202705) (lf 123158724870216) (lf 14027202705) (lf 14027202705)) (lf 8855301943827497320592) (lf 990910679573102740) (lf 141303419363565)) (node (lf 50031738724379) (lf 69823216705583) (lf 6510321741) (lf 1157564758855909568)) (node (lf 106113677910173) (lf 117111747322053) (lf 9445746396616225063072) (lf 3277151)) (node (lf 32438747488291) (lf 15906480325) (lf 132506789388489) (lf 105564659515436))))) (node (node (node (node (node (lf 872488965) (lf 123156845821996) (lf 872488965) (lf 872488965)) (lf 128655344107691) (lf 663631) (lf 136905372803273)) (node (node (lf 1269911) (lf 139651399532616) (lf 1269911) (lf 1269911)) (lf 12617810068) (lf 47834259308566) (lf 141303419347177)) (node (lf 14698127515) (lf 96114251522628260181950494) (lf 6241820701) (lf 3187075)) (node (lf 88521223381137) (lf 125358017413317) (lf 7181492323) (lf 3211631))) (node (node (node (lf 40133852274697) (lf 126456051843126) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 62127843385361) (lf 16040943787)) (node (node (lf 117108525703317) (lf 17047347326) (lf 117108525703317) (lf 117108525703317)) (lf 279253416822489110) (lf 136904298930391) (lf 2056403)) (node (lf 121508719730829) (lf 140200551833759) (lf 69825498701855) (lf 3293455)) (node (lf 2617548835) (lf 57729796874309) (lf 128108474179749) (lf 14227767303))) (node (node (node (lf 112161730035853) (lf 139650460008506) (lf 112161730035853) (lf 112161730035853)) (lf 16040452263) (lf 1728595) (lf 69826438291503)) (node (node (lf 12282224791) (lf 131956428636256) (lf 12282224791) (lf 12282224791)) (lf 279255615845777434) (lf 8265118743802991411352) (lf 69826438225983)) (node (lf 10805829787) (lf 141300197744829) (lf 1843297) (lf 3260721)) (node (lf 56628540137507) (lf 8560262142083443769540) (lf 128108608413863) (lf 13892780056))) (node (node (node (lf 3288604689) (lf 14362001475) (lf 3288604689) (lf 3288604689)) (lf 16174686383) (lf 46734747664404) (lf 1974385)) (node (lf 252219172996677640) (lf 35738356244527) (lf 16846151899) (lf 1148555359906676926)) (node (lf 35736342732825) (lf 46734412161093) (lf 123709890961617) (lf 3342667)) (node (lf 127555161342116) (lf 1679437) (lf 1621357445551800392) (lf 13892812828)))) (node (node (node (node (lf 2483134469) (lf 16644407340) (lf 2483134469) (lf 2483134469)) (lf 26941055082509) (lf 1712335) (lf 9150666052579048063176)) (node (node (lf 15944596496389) (lf 14362992726) (lf 15944596496389) (lf 15944596496389)) (lf 12617810068) (lf 122610110881943) (lf 141303419117745)) (node (lf 1286173) (lf 140200686117051) (lf 121510733455517) (lf 3260675)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 15772459235) (lf 3342703))) (node (node (node (lf 13490069641) (lf 105565599039546) (lf 13490069641) (lf 13490069641)) (lf 7449468971) (lf 123709085556937) (lf 132507057823949)) (node (node (lf 30238650343447) (lf 126458065109076) (lf 30238650343447) (lf 30238650343447)) (lf 12752183446) (lf 136903762043033) (lf 140754200363224)) (node (lf 8117414155484147122316) (lf 1581121) (lf 105785658228184424664121374) (lf 3227927)) (node (lf 3422904355) (lf 468418346611163204) (lf 1062977070777794724) (lf 15435874311))) (node (node (node (lf 1433745) (lf 13893107776) (lf 1433745) (lf 1433745)) (lf 35737416622125) (lf 12470404365078758056002) (lf 110621361574202983892762670)) (node (node (lf 1253401) (lf 131956697071716) (lf 1253401) (lf 1253401)) (lf 1126004373065261210) (lf 9150593986187708924056) (lf 69826371108926)) (node (lf 12819095707) (lf 141300197630113) (lf 436900847076114464) (lf 3277113)) (node (lf 12282355879) (lf 8560262142083443769480) (lf 1071984270166999238) (lf 125354526933016))) (node (node (node (lf 10805715085) (lf 16107044931) (lf 10805715085) (lf 10805715085)) (lf 16174686381) (lf 117112149942421) (lf 62129789796432)) (node (lf 720660063086346376) (lf 35738356211743) (lf 53332555817045) (lf 141304358904033)) (node (lf 53330676293661) (lf 55530236715013) (lf 141302345474209) (lf 3260753)) (node (lf 1400875) (lf 6241755205) (lf 136905372803303) (lf 125354795368476)))) (node (node (node (node (lf 2508919334607006007301) (lf 12214362166) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 26391299260428) (lf 1712209) (lf 7181459499)) (node (node (lf 1243008891927830532) (lf 15302516836) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 34638441930791) (lf 972895731106496662) (lf 9445818464107209818288)) (node (lf 414348759850500108) (lf 140200686117039) (lf 121510330736797) (lf 3178761)) (node (lf 123708011454617) (lf 117661570236615) (lf 57181383442500) (lf 10200743943))) (node (node (node (lf 24740957921293) (lf 13893058618) (lf 24740957921293) (lf 24740957921293)) (lf 11879702699) (lf 123709085556881) (lf 1067481769849749676)) (node (node (lf 10256777031044749778950) (lf 123159664394326) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 171528109367350) (lf 136903762026697) (lf 140754200363224)) (node (lf 4228128799) (lf 35737953509409) (lf 140202833862875) (lf 3244315)) (node (lf 55528357404677) (lf 468418346611146760) (lf 61029808365639) (lf 85772107743256))) (node (node (node (lf 1695919) (lf 125357211287616) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 14698602707) (lf 132507192058031)) (node (node (lf 18143619751945) (lf 16644882534) (lf 18143619751945) (lf 18143619751945)) (lf 12685107373) (lf 6376087635) (lf 141304358756543)) (node (lf 14966841503) (lf 9445602264933595480224) (lf 53332488618016) (lf 3227973)) (node (lf 126456052433063) (lf 12175328519692063703106) (lf 1071983720075411622) (lf 139648178307096))) (node (node (node (lf 14026940553) (lf 13893173320) (lf 14026940553) (lf 14026940553)) (lf 16174817457) (lf 990910679573217428) (lf 508967238012370992)) (node (lf 972865490711117960) (lf 34638576148527) (lf 53332555767885) (lf 141303956250817)) (node (lf 53330676293649) (lf 55531042021381) (lf 9445746397716005191840) (lf 3162463)) (node (lf 32438613270563) (lf 14832771277) (lf 16712016103) (lf 139648446742556)))) (node (node (node (node (lf 581639) (lf 116560447045686) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 53331750395921) (lf 16846266603)) (node (node (lf 14295441557) (lf 16107823216) (lf 14295441557) (lf 14295441557)) (lf 279253966913945638) (lf 119311441764553) (lf 811059)) (node (lf 103914386186381) (lf 140200551866551) (lf 53332690034775) (lf 3162383)) (node (lf 8265006124671624773784) (lf 44535120453701) (lf 57181383196708) (lf 12482723847))) (node (node (node (lf 9887797121270329483268) (lf 125356808634426) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745452199) (lf 132506252353681) (lf 69826572574823)) (node (node (lf 14429659287) (lf 16644751446) (lf 14429659287) (lf 14429659287)) (lf 34088820293674) (lf 123709622395033) (lf 16846250171)) (node (lf 4228112407) (lf 35738289045536) (lf 140202699612375) (lf 3211559)) (node (lf 1876133) (lf 114912455598217) (lf 468430992672604198) (lf 105563317338136))) (node (node (node (lf 3288473613) (lf 139650862661696) (lf 3288473613) (lf 3288473613)) (lf 11216124835161333678096) (lf 51132995624981) (lf 140203773452463)) (node (node (lf 144128933447761928) (lf 17047683198) (lf 144128933447761928) (lf 144128933447761928)) (lf 12684992669) (lf 14967087323) (lf 1153061709118554334)) (node (lf 35736342749209) (lf 581699) (lf 123710025179345) (lf 3342663)) (node (lf 15637815463) (lf 1794255) (lf 62129454243913) (lf 105563585773596))) (node (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 1761367) (lf 132507192107217)) (node (lf 1270064574955225115) (lf 69823216705567) (lf 53332555702301) (lf 1157564758855778496)) (node (lf 123705863954589) (lf 125907840344261) (lf 1859683) (lf 3318163)) (node (lf 58827831894059) (lf 13758931085) (lf 16175145189) (lf 109962706092076))))) (node (node (node (node (node (lf 1409359877) (lf 125355869110316) (lf 1409359877) (lf 1409359877)) (lf 128655344124075) (lf 647239) (lf 16712081641)) (node (node (lf 1728663) (lf 14227767375) (lf 1728663) (lf 1728663)) (lf 1540260) (lf 51682885550102) (lf 132507057856721)) (node (lf 120409073901723) (lf 106115691405495) (lf 6241755165) (lf 3195139)) (node (lf 106113677893785) (lf 125358554316997) (lf 6913024035) (lf 3260783))) (node (node (node (lf 9740205138888510980100) (lf 131953610063926) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449485359) (lf 62128917192721) (lf 15772442795)) (node (node (lf 14295441557) (lf 117661971955796) (lf 14295441557) (lf 14295441557)) (lf 105015642742935) (lf 123709622509721) (lf 1859795)) (node (lf 6936696433977169445004) (lf 7084410014100092207262) (lf 69825364451415) (lf 3326223)) (node (lf 2885984291) (lf 44535120437257) (lf 1062977070778040516) (lf 14362001415))) (node (node (node (lf 385041) (lf 12885450816) (lf 385041) (lf 385041)) (lf 16040583343) (lf 5839167571) (lf 110620845065368920025317422)) (node (node (lf 14429905047) (lf 16644833376) (lf 14429905047) (lf 14429905047)) (lf 138001528627387) (lf 9150593986187843240088) (lf 8523726942)) (node (lf 10805829783) (lf 141300197744801) (lf 53332689952801) (lf 3309873)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 131407143526567) (lf 116558433779736))) (node (node (node (lf 5436088337) (lf 15033172035) (lf 5436088337) (lf 5436088337)) (lf 132504104607919) (lf 414377900465750036) (lf 62129856913489)) (node (lf 119307817394327) (lf 35738356244511) (lf 14967070875) (lf 141304358969585)) (node (lf 53328528777241) (lf 55530505183301) (lf 141302345474265) (lf 3178833)) (node (lf 127554490237064) (lf 5436448837) (lf 132506789404901) (lf 116558702215196)))) (node (node (node (node (lf 4630618117) (lf 139649520484396) (lf 4630618117) (lf 4630618117)) (lf 26391299309604) (lf 1695943) (lf 1925227)) (node (node (lf 46731190542357) (lf 15033172047) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 119311441649815) (lf 9445818464107210014928)) (node (lf 18143888236565) (lf 106115691372719) (lf 123709890928845) (lf 3293443)) (node (lf 123708011454621) (lf 98531217785703672605851654) (lf 15772475619) (lf 3252619))) (node (node (node (lf 13490135177) (lf 12482797626) (lf 13490135177) (lf 13490135177)) (lf 4228243495) (lf 132505178579145) (lf 132507057823917)) (node (node (lf 47830836387863) (lf 131955623329876) (lf 47830836387863) (lf 47830836387863)) (lf 12282282134) (lf 123709622493385) (lf 17181909224)) (node (lf 1302559) (lf 35738356228145) (lf 105785658228184424395685918) (lf 3277079)) (node (lf 3615787041520735256611) (lf 360328107062231048) (lf 1892455) (lf 16107044871))) (node (node (node (lf 1695889) (lf 116561118134336) (lf 1695889) (lf 1695889)) (lf 62125695688749) (lf 14430150867) (lf 132507192090855)) (node (node (lf 18143619768341) (lf 16644866148) (lf 18143619768341) (lf 18143619768341)) (lf 1126003273486385306) (lf 1794139) (lf 69826371108926)) (node (lf 14966579355) (lf 869299194305052832) (lf 53332622934048) (lf 3277119)) (node (lf 15503581351) (lf 8560262142083443753096) (lf 1071984270166999206) (lf 126454038577176))) (node (node (node (lf 11879456909) (lf 2031683) (lf 11879456909) (lf 11879456909)) (lf 106114751766673) (lf 121510599237829) (lf 62129789796400)) (node (lf 972865490711134356) (lf 69823350956087) (lf 6510321755) (lf 141304358904001)) (node (lf 35736342700049) (lf 55531042086981) (lf 141302345375905) (lf 3342673)) (node (lf 25841543503907) (lf 5167947789) (lf 132506789404873) (lf 126454307012636)))) (node (node (node (node (lf 73735) (lf 109963377180726) (lf 73735) (lf 73735)) (lf 97318390292645) (lf 53331750395977) (lf 60480320978986)) (node (node (lf 1243039678521843716) (lf 15435874383) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 34638441930775) (lf 999917878962077846) (lf 9445818464106941382832)) (node (lf 414347110381682700) (lf 140200686117023) (lf 1008927827197264028) (lf 3227913)) (node (lf 123708011454609) (lf 126457663258823) (lf 57181383442468) (lf 10469212167))) (node (node (node (lf 24740957888517) (lf 116560715481146) (lf 24740957888517) (lf 24740957888517)) (lf 11879702695) (lf 132506252353737) (lf 1957999)) (node (node (lf 10256777044239291965446) (lf 125358687682646) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 171527639580696) (lf 119311307448473) (lf 17114816747)) (node (lf 6375612447) (lf 292768064398032928) (lf 140202833862871) (lf 3277083)) (node (lf 1315075282931302404) (lf 119310502125765) (lf 61029808136231) (lf 94568200896536))) (node (node (node (lf 113261375897744) (lf 126456722931776) (lf 113261375897744) (lf 113261375897744)) (lf 62125695672337) (lf 1761491) (lf 140203907735727)) (node (node (lf 31338296188949) (lf 139653412798566) (lf 31338296188949) (lf 31338296188949)) (lf 12685107357) (lf 6376087579) (lf 140204578824415)) (node (lf 1318945) (lf 1153027620231053472) (lf 123710025212121) (lf 3211591)) (node (lf 11879637157) (lf 1695949) (lf 1908841) (lf 94568469331996))) (node (node (node (lf 11879587985) (lf 116561655005256) (lf 11879587985) (lf 11879587985)) (lf 16174686353) (lf 972894631594852500) (lf 62129386946608)) (node (lf 1269787) (lf 34638576148511) (lf 6510321749) (lf 141303956119745)) (node (lf 87046200935750735069642768) (lf 97926090784102505085681668) (lf 9445746397716005126304) (lf 3211615)) (node (lf 58826892337187) (lf 15906513101) (lf 15638257865) (lf 100067101294636)))) (node (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 62127843418129) (lf 15906726059)) (node (node (lf 1286293) (lf 2031695) (lf 1286293) (lf 1286293)) (lf 279253966913945622) (lf 136903762043093) (lf 679987)) (node (lf 121508719730843) (lf 140200551866543) (lf 69825498701915) (lf 3211535)) (node (lf 8265006124671624773776) (lf 40136939708425) (lf 130307766132963) (lf 12885426183))) (node (node (node (lf 112710479126669) (lf 126456320278586) (lf 112710479126669) (lf 112710479126669)) (lf 12819226795) (lf 8265082710607389065360) (lf 62129856897071)) (node (node (lf 100615985504407) (lf 139652339056726) (lf 100615985504407) (lf 100615985504407)) (lf 34088820293658) (lf 136904298930329) (lf 16846119099)) (node (lf 6375596055) (lf 292768064398032928) (lf 8265145767599913156766) (lf 3227943)) (node (lf 15369347237) (lf 128107668906181) (lf 495453140528185382) (lf 10201096216))) (node (node (node (lf 5435957261) (lf 13422362691) (lf 5435957261) (lf 5435957261)) (lf 11879702701) (lf 46734814781461) (lf 8855513644349823500462)) (node (lf 252219172996694036) (lf 864795044787617948) (lf 14832853203) (lf 1153061709118554302)) (node (lf 53328528793625) (lf 680003) (lf 123710025179297) (lf 3162443)) (node (lf 11879620745) (lf 1925327) (lf 62129454227529) (lf 10469531676))) (node (node (node (lf 1237141) (lf 126457259802696) (lf 1237141) (lf 1237141)) (lf 3691405347) (lf 51682885648454) (lf 132507192107185)) (node (lf 1270064576834289691) (lf 69823216672815) (lf 6510321693) (lf 1157564758318907584)) (node (lf 106113677910169) (lf 125908377215173) (lf 6913040483) (lf 3342687)) (node (lf 58827831861283) (lf 15906611405) (lf 136904835899593) (lf 13892943916))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1e3838002931301dc4c44ad78d46173a56ac0c705592b4e29b8735886e128c2b8470981fa000c38487348ec30f5432387610f261e12568c51b09212b3e06482ac959b14dc3724acb8186125a564c02f01e92b1e1fa83ff0d292b16294852712a52b0e0e081e88e731ce40244ac18a960e7423f47458f121d1239cc71d0f221ce2317c62f037616b255fc04d00960caa55ec393092d1c8e3c4872293bf194c4ef8a80957720ec422852110712ae62f786530d2d14660868518956f026405c80ee956b0d8c0458466956707e415e4ab1888e118a557c413081e174a4cfc2ad055602fc4cf4aad817603b2555c30f05552aa60e682aa954f1a5c34c83ff0c320f8a552c6370d912a8e26f84dd09210c3e188830f00ad260e139898295431b8c37084130c460aac0e8865e953f0c8c1928056953b104c2068696953709cc02b4a99888e121254bc58b0b992a562c58a80952718941014a91820604aa547c277151b00b40f44a8b8896147423f47038f221c0c00147558f1e1d52544c6d305552a1e01781e8950b02ac24247178f1e1c5a541c4c10c1600bc1e74a818ca6173253fc5dd14fb0e2c1d64a7b892a125c22a854081d301c4074803094f30da446847658eca0f5253bc2d7134929d630c869694e70b541464a718d661ac430286fe94df02a423a4a6d88460eca4c3c2af055a090c4c34a6b855207641454a6985b60a12533c4c10c160f2e01783ca94cb16142c388ee94c713dc2314a6185660b8c19b4a5f8c0a12ec35a4a5d815a23e252dc1bd0b5529660e082ae94470da45114a5785ba0a1a52ac51b0931294e37b8a51894a1ac2527c4210ced293637a88fc949702c414f426184de098402b4a498842059c2aa4a47814211d2522c4b10d611c7e38f804894870e2c520c57f0b7128fe0548288947b10ac51dc0490ece1e4438e4a3980fe0a2a51bc1b1124928d604f87f4946701fc1444a3185c20ab2517c4210aa928b6045828a9457031c1574a2983620a2a3b1c76307a9289e0b2833a944b111c2304a238afe1652510c60b143f13043594a1d86d2286e2ef859c943305cc06f4a17895a1aca50ac4f91421153628d854c94270da44be4a1186d211a2507c4ad0d61283622388be941712fc3584a0981860ab2503c5eb0b51281613a8698940707042de40438086087a500c23d040d248e0c0892293ff09544fec2e3067127ee2fc86f50d5d27e60b9834093ef0644139835693eb0b4c143430580920c1439187890e9d27ce0a589f180ee015a4f7c0a108f127b6327858f0b9927ae2998455092127a6177833893cf188c35449e584ca015a4f1c1d10ba127860e885ce93bf1a8c36f49dd86261b7a4edc6090d31099e13c826700ad276605e84928ebf01dc11d80568e0b1c143af83d493af0a740e381c511f1275612c89d3884e19da0d1c3990bee0e520cec19d0096068a4e8c14f09ce15024e7c447090527362bf85ba9397195c13286969393091411d81e8938f0b8c19e456f828e15ba4e2c2f9053d270e131834f1383090c0f449bf86fe169a4dec44909e6119a4ddc63d0cd926e61c98498936f040c4b449b58ec20f524d9c9a50f6926c618f832100ad26be29b86e0935b0be442e430b86120c2a4d5c5210d9526660a282cd059e05244cc49a9863a0ab24d3c60b1335269604f828893470c5418b8056934313dc2aa499f839a015a4cec26503d1266e26086b4933308fc02b41998ae215ec0a58198932f06e413681ea932b0c94156475b8f121d6a4c9c6bb05a126461c98494931f12dc1bf898d813a114c23b498b813603b22b7c56f033d0c2e1858056930b07344c249898472261e0a48056930b0c3c154498384c6015a4c0c45108e925fe1e683cb07e60e1a4bec44708c925ee29b84928e671e4c3994979814225a24bbc1b9051525d613481b903c525ce2ff86b292e306e4403496f886e0f324b6c4c1096e22c24b5c0a712d3114c0444967837a0a1a4b2c0a7096e03c24b1c8a911661ba44584961898212ac45e495f8c0606f40f3495d84ea1a5a4adc6010d5d167e2cf86a892b3127c358495785f21b2a4aac63f0c72254e02483d50e3e25463c98760929f144423a494d8bd21aba4a5c1bd10f9252635585a508ed251e25c86b2928b113c24a4943837a2506050828a927f0a2404082cc927b1804359493b89f205b42a7493981420a2249bc6270b2124d622986a8926714842a7493183a20aac2e885d30b1e091c330492f88a21aa2496c44f092124ae04e892988a611d2493c1bd124b026c14549238326015a490c447123f141423147158092009c38e87910e292476054828c923709f4150491988ae1262393c75d0e2701243898726922f13fc2a749158306065c02b491386c61192488c277005207a2487c4ad10f124360b9833a921712e43584909837a0a2a483c43d0aed241622c86a892071644354490180fe0aba47fc0bb055d23f630386ae91f70464089803701f223e600180490e0e1e4c38f470b80061c26385870891ef02ac14f48f58706169a479c1b506de23ba478c43d04ee1a5a477c3d50eca1c4600187130e211d0e024825b0e3a1e443a148ed85b206360dc828682fb06340be805691d717c40e881e891d320c441e883711cf0da423048e5838e18fc2dd48e3883613f42aa44f189e214742a748e186fe11ca46fc09b0511) (q (ReplayFast.packedGroup 6 0x1aba60bc08f142930560c58c1384e60d62608c1db1201303e4188c09181b176c5114c0b8c0220f2604c5f5107d301e223845b11d1301627c8c03884230060b6855497ff059c06f4bfd8bea1aba5fdc47507f20e125fcc58b0ba12fde055851b09252fd641d849f1576153a5f9c4b708ed2fc6176816106752fbe30586b297db055c07a4beb811e247a5f4c25506792f9e5d287fa97cb127c4964be38486091436f4be18dd2294211ec23d04052f7e08182cc93cb09dc4f24bdd83720b541434bdb8e0e2d4a5ecc113023204e401e8bd78e361c7a5eac51b0af12f4e1c687590ec52f4621b83ce979f112c4774bcd84fe1c1a5e4c37f179216aa5e5c53712592f263538476978f0b6c3ed4bc58a421b1a5e1c1bf14ad2f062348b2b06ca254a5dfc08f0a0a11a25dec27d088e2b74558851d0d421184048858106de1c12138c27105b20d625ddc4f7088e2e6c5588b150fea022c5dcc2db05112ede25286ac976b165434d846097672dc41444bb1889213cc230413f85b204fa5d7c5ff175b12ec3594ae996222ba42d54bab9186294c45c4b6f96e62dba5d4c9a50fad2646063845713212e9e27b8468974b0b744d24ba3884e05c44d0415981f205640894ba188422e7e0b389a0973b19dc3378427083625525cdc4f7088e14845318483019e153a5ccc2f913552e5e37586ae972b10841da4b93850e0a240d8808b0b2e1a6c5314b918b3a16540d8869b050a022c23242f785ee0bd43874b7d911e2df25c7c09f0fdd09be0b984f70aaa11841f3842a827f0d4c1ac826f134504ce099813f0a9d04c6173813106752e363c28646826304c415f4b8b844e1d825afc27d015a2d7a5c4c69b0b792e1e32886b70db92e160e082aa97071d8c2c1870a96771dc45a98b3b12a52e0617c86c896ff1ccc07e4b7d8f52219c4a94b7b8fe20b744054b798fd60b744024b7782be02b40714b758c761b225b9c2db05b21f5a5b8c09f0fd52dbe1448287037e027c3eb4b6d880a10242a54b6b86be0d6c2304b47880a102c3364b1f963e2d1c4a94b698c7216e25b3c16f0e1d2d961f6876496c7057419d4b618ea61c942984b5f85ee0a7a5aec31305592d6e28d86ca96b310cc2bb4b57886e15da5aac0ab05592d4e18082ff0e3d2d460b58554961319dc58484270e3d2d3e0b6833a89db13b42a74b4d8032005c0714751880a102c33a43e987d20f9c23447058eca1c14388875305021d441bc4b4b880a10242a94b49883613d42a543ed88c60fb42324b4786be0d6c2324b4582ba0b9c19d4b4382ba04fc06f44d1889213442314135826a04dc3654b41881610243634b3f86be0d843504b298a4a2ca2584c6770cde106c5844b3d85f62cee32086c896730ba45834b3589762cd2518c0ab14612cde15582af068a28ca598c5f316612cd62f986b2966717fc598c4a90d652cbe31e86c6965b16042cb4b2b889213b42314b2985fa1b2a593c215041e00ec0fc87050e312c864618b2111712c9624782ae9647129424a4b21888e2c5258fc019002e0382064c0c909292c7617882f30e1d2c6e21587050ecd2c6617489aa962f05cc0b287ea819303242a08490962b023c27c84629627021c3544b118b1617a42d44b0f8b9a17441228660847708ec32f4b0d85d20ce2585c423082e2c02584c63b0ee12c1e31e86c8960b1c3c3ac838e960715fc2de4b018a3e14944a94aff83ea161c0d74afd89521ab257dc61300921e2c3234af98836254a57bc5ed0d5d2bd61c985cd0d4e1242393c1f111f10e46203872707212bce12a867695e3184c4a94aef8bd22bb62c58aeb8b5616a4574c3fb07052b9e27f816d022526d6433888f0f5223e24c9c43d0dda15ea3c9c43d0dda1a623c8c7130efd1e3e35f84e88f1316343544787863a264a3c0c3ff07f611e23bec5810d411d462c186a08347103c0d14399881e0e621cac40f07290e5e20783968723101c1c8438f880e0e3a1c6c40707190e461ae8390871f0d741c7438d86ba0e323a0c7510e8101263be804880071df4001470d8f121c323bac7890f0d1db63c4876c889b1e3c22647738f1e1e023a5c78f0e951cfe3c7873e8e5b1e3c39647598f1e1d623b8c79313691c1e3c987068e531e4c394471b8f261c6a38ec7910e391cc63c887308e4b1e443ba444d8ee21132390c7730899012639280488e3b1c74024470f8e420122001c70f00051c363868002954f2a745534a5d803229723b0c40b0ec129961b08a649333014c4cc4715802e1c5255bc179156d2a3e3048a8e8adf01e42b749c584fa27124afc02f12bd192e205864a8393006c0e441cb8036072a226c35f08991926205864888571014215437986b60de2323c40b0c8d1936205864c8a631024298452b881214aa296c4090a590dde1ad8376804f005c0134391803a0e421c7c01d071d0e3600e838c88531014214452f881214ba05bc019016d02d600c80b495b70c7456d4a5f8de6297a3afc4130ebd27ce20889f288831034220443f881a10fa221c40d08852a4e11e81d48cbf104c32f454188221502330c4130cc1150e20885428a7f104429f46638826198a120c2411525274620889d095cb0c4c377835695c718f44e64ae186261bc41ab4adf8726173256ec4470162120a391c72300912b6e35d86e492a30f2443a4249839e09221eac3d512a21dda56cc0b11071) (ReplayFast.packedGroup 6 0x211453d8c09105a0bbc6474a7b895a12fc25c8a7a98131ac43598c090dea1bdc42085c5107532464228c8f8d921acc646c5f50c0e20fc31e8840980f1ac44ad84ad097e12e441c883b180e20da53dca7b106d322e19c834117e20bac0ba8952991320f425f84b9107620dc22388e8990f1abc3738a7a990b17a4359436b888e0e2c54585bd08c20dac1b28a6499071bac4854c818dd61ac2632c5230a3a254a181c30311fa31944204c0789ee301a632c30317fa20fc357860b1062256c41e85d718ca288c41b4c6586061abc358890b09621eec41d8c65108a028414581db03720aac3fc82e118fe0c4c4164c7f82e62fa22e1c6b70d720aac29f86e30b86181c32f4c7d828e0ab2474c39b0b26116c27b88e898f717e43574c79895220c263bc97d08d220e427b84a51075307624682ac9407280c1574ad1907e18f43638c1d15a1303e3058c0e9817175c2fa8c0a98eb022c0478bb90fb531ce3058c6e98e31bac4228abb165d31be25a86b298db1904635c63b12a531a62238a6298cf0b841554c658bae17d4305883f1062246621089ba8b8b10842ee89ba8607246441686eb060611f437b8abb107617143dd8bbb106e028414482db0fb628c60b3891692330c0c48c82af14620a2c04580a1013e20dc49087da9233246451c8a3183a220fc0d881db037a20f42bf8c650afe165c2ec85db108220c43798a30923317143dd830308fa246419682ab018a01fc170828b036206f441e8b6f189220fc63388450d962c1c55d86f31081319e2bf8c658dce2104631c5d90b2d31262fa85d296df1b4c123832892330e641ca81a303a22cd45f783b9055607a441d82e10496123e0b9833c87571f6c5d287f8860717143dd88390606210437a86f3105a20ec0b98b6f0756181c359849f106e13dc2a7851b091e16fe0638918891f123c61c40d9874e036423443ab96de20c418188410dce211437a882d0b8a1eec379883b02e620e4147879d10663124355849f106e13dc48682f3068215542a7824b00d21b1458e872d18c6007c1d183ab11d607a441f81c10b7d318e05b80e298930c0c634884096df0c0c420883909521814359430396de0c0c41b4b9586d2177c5d380d917292dbe41c8c49105a1bac42286f71076127c35985d70e9e20c421085f5137620fa4f0c74f10610c0e41c8c49105a1bdc41d83030e9e20c42108b33107a1804599883d0cee19cc2ee8637107e162c4f04b338bbe19da3a7c4a917dd0c0e41c8c49105a1bac422824b060620f43a7883f0bb215fc5208a23137616541c48831082a0d8c254860b07891d3e2fa81d10d66079425481b1143a20c2181c24b0b8a1eec41c8c49105a1bdc41d84f70dd621145d1828f0f3a20bc4198601166620c42108ba10aaa152c0af851f16de1c8c3a7830318c62c1c31d86690722254c1b283ac98c719b42ee883f03a206f40f24b6f849e2dba624cc4918c6317c41d4c63989217143dd86b302e612a424f8831106e318621089a098bf12943594c498b8a1eec3558c49108a1ba441d81730bea314e41f85d70c1618044188397107a288c41b892d0a36310a624c6ab0d860cb433286ff0c16031c1968c608b8b171437b86e9097e1acc3058c630b8a1bcc42084bf0d66182c41885d70dd221146248c0b907e290c6054c498b8a278e25f8c228b8b20ec2e284b9106e12b441c84c1072a20c43558a7b0dce21044188421088e13dc6038a6308c21554045815713c6007c1cf80ed188b02ac54c49e3884229f441f858b13c529f62ee838b076529ee41c8447107613dc55d8ac108c1171641a86b314fa030c2fa85c510821b9c302839714f517163598a7d0b8a17d433286ff183e030c62f84968b8b030c41a86eb14f631142e282ae94fb1acc604883918d2210435985d71076182c418842118920e2c4168a7d18a620dc63383ad0aaa0d8c0b68c6508ed314e27b844718a529f641d88410c1620c41c584210bae111462984f714fa20da629c48507661554055801f18a529f6275883b09fe1f6c052847b06c621042eb842114f931a630386b298cf13ac27f847518cb02943ed4a418bb218f45204ae38bb22b8a631c8390186318663084970a720ab41578243065131862fa8396948718f45214c5f8daa0ab262ec51b125928c641d88450d6612a425a8839157620dc22389ab1462120a62dc57f18b30a2c62bc1b10b2d29be2758c5710762f1427b84ff107220dc3ed844f093e29ba62bc6f706a2315617086c898a7055c0794c498dd63124422863d01862f1441c4c5183622502627c2ef06753136053828a98970d8c2ca4c498c1620d46248191130d31262d78c45107220c41c585d7189212fc25c883b106e108427b83b3003e03b40458ab098930e2c35880f30dee007c41d8c4788420eca622c4ad106a1ac452986eb183e29ea621c4210aa531060458476987f01fc24a4c3d87f20e1a61dc66b0d9129ee24b8a7b02aa2b3a61cc39909520e5a247c395091e12b43dd82b3102230de0e882ae986b1c7438c803a9867177c2c5883c986303cc03f80f4985f111c23f49cd907e273441e4c2d889e11ca615c3670b2930a62908b0107220d9c1d64c278362007c12581e2984b1a6c2dc4c238bea1aca610c58f0d51307e3058396983b20fc2eb8389072e16e42ff857f10792be62138af898371a6c2cd4c198c16))) (q (q (ReplayFast.packedGroup 6 0x2b0e56182a096930dac4fc8ad190761ba465b8b7694ff0e7c38a40e19692038441c8a7f197e20da53fc0e110722d245f08ad110891ab62fa8c1e86571ba435640e1860620441b580b116920cac41680e302ae05943ed80e10116302c41b84b10a2211ec1b18c07108a1ba4356857b0bea181c3058415107e210453f8830980f0c0c4088c07065627a44164c0b860620445a4832b105a301c65b89e910892d26195882d180e0dac4fc883a8bc7127c359432b865621143758b490bc6180441e8c0f16ef291441b4b4986562114375883b15b220e435785d70bea181c305883f108220c41c58c4695b320ec65888370d5e1d3c6608830957f120c2438bc50d3e0e2431b82a1038216dc2e9883e8bc70dac1818811195212942588839106e02c4629432b865620ec2f18a531071178e195883b0dee0dac18188110162302c35a84b101c231d441b4549896220e4655883686570dac181881116ee0cac526884086570cac361836b0a92178c0b38bc68bc715142a78555157610844f045498a8a301c1b5830310221e74417883309ee13bc27d88370a9232c456c80e286572afc2f18837065609d44208835138621146038b088a9305c42a48c6d0ce52c2637b8cb1107220ec6388bc5107e18dc6468c7310620e5421085cd186619da2f1cabf0dee20ec1958275108220d44e1884504e6098c02b812f180e0dac3ce882f10662e8c2f18c7501ca2cac58486c7169231b2584c6c50a8e19ca2f1c32b04ea21041b58abf0dee20ec41a89c3108a13dc5d1827304c6015c0978c070f3a20bc4198c9b0d961b24583851f0c8218ec6368b090e1e2be43b989a1019e2e9c5e0836f0bc52afe55f832b106a270c422835305c232f43574c9b86d6314e63a80e0957f0cac41a89c304e6098c02b836b02ae060c0bd883b0fb613fc2a78abb1962330a4e1c27304c609d437589a306a627cc37086e30d6e2ff432f432b86d60c0c4088c53065620dc658883901622afc42286eb13860d6255fc30306d6314c1958837196220e440880b119360b841a789c382ae038a1a3c63b15f10cae629832b068e0d3c0ab836b18ea03921a3c3030dd6211441d836b019a20d41708c9b197a20e455f834700ae05540a889c3197607ac0ea8457093231d40de8ba7107a0da41c9883099770dac0668cba938732ec0f4434786061bac55f884505c232f41a3836b019a270c65dc74f00610cae629836b106a0d441ac815702920cac4d18c1519761f6a195c2e106d6033418188450656326c0268243107232f435a81e9195b12a40184c5386d620d437b8c5306a20d643ed82e102ae065c4d18845195a330e41b8cbb811e0392656c6f709622ff4654883f0c0e2c1c4204c538dee063c1ac4c07995a20e4629874f1976022c63a882d197e20ec60389091079301e41883031022301c64a884105de323c4224cc18c0e18044208c07107932fe3a78831094a1acc49e85d70bea20f4511883e99770dac6568839197620b4072833302e620ec2528a510d661ba44228cbd991a1b2265dc36b195a20e4529883b01ca32e61b5816719461f6a656cc53049632b44168cab98ea111c5588a630a0a20ec3ed86f7031e32aa63acc7506d532b6656884118a60dac1818811191e21141778c9b14be1bcc4188bfd191220fa656c36b04aa1fe465681b914ae289c3ed4cb78dd21abc65ac601181e20f2656c36b06062044058833301c5329e3748bfc98a720dc629883b096232b4422883710762b4441c84b10d66302e303860b1082302c4184ad18962113c4ac86b30de617d456888408aa719ac2a94c538a8a314c4168cb118e620e44188ca70dd6323c5fe8841107e108453e4ca7849615141b5883910620e5418188110162033455d8ca7107e17d45fe86f509061a7c15081c103d21744624858f0cc232ce02680309963127c4ac8c730d661bac2fa8397192d314e2a2836b02e632c441c849f18a532c61b581730606204405880e2995f323c4204c5390761acc2fa860718a62102656c6e90d6132ae16d835899531bdc35a4ca78716121a652c315122931c637b8c7099470b6c4d24ca181620e2c242869f0541327e0b98c9d89ee153a51dc26f0a4628ea64dc9ab1075326634f8484992f113c24f8be5128a30fc0a9847509ba150264ac90d06d532260588c8787162a624a7c0a9129d2636048870687570b7448e436b86d620c451087ba86d71eec1d5836b107612fc35985d70bea181c41f8841131a20e45f08845191a282c37b866f105a0cbc583498d86d620ec25f86b30c0220f430388410bea20fc2eb8c09148621121b5c36b107e17d44c68839190e32142c584b9106e13dc22381bd0b560d8c2304c8799121aca4c6c36b107e17d450b436b931a180450b898d06d620dc25c893c86d720e41c5898d060620443ce883309ee321c42085dd15320a641b54c878c0215146434c938dce1aba4c6c83d0bb615fc2ca836306d220dc25c898c87570eac3dd4c078bbe0da44748a7b8d3616521d5ca7b07360eac41686eb180d323e37388fc98131ba450543ab94f60e6c60386e90dce20ec42084210756324c64783331811324e2eb85f50c0220fc41e857f1446165c6288836991f251c4d08836981310841cd8677166619cc2eb85dd107a18dc359883f095a162c1ca85cc87570ce419d825502da0eaa53dc3031022) (ReplayFast.packedGroup 6 0x27c28f85250fd21b2408c8469044e190c02e83ef12a532ae6558caf935622a2655c44713562fac638cb710515303e305866518e21b0c6078c798d6631e43574c0f98e231cc305824b03ca0704357874f13ea1bdc003828705160b6c1a2807f055a303c17c8c91116a229c3f484f702ce326e61d8554981f1b0c6074c918162302a5fac30f17e931c63058c1918e232443a78c73117e22cc2238287192b0b6c5f587f4992319943598c7989761bfa638c60b0496079459286e90dd61d3c6398c7118f2213c4298c8d98aa214263cc2b304aa31d440f881d10421fdc2238beb18d21f640458c7785ba0a1263ac1cd153e2fd2638c88918af22344488c558516314e0458c6897eb2fd402b4c478826104436e4c3382ce153a60fc19b06ad303e40f882117762072605c27d05f20a92603c63d17892fd606282ac976f028440e4b838fee09544134b778c1600bc0f54b4986be0d6c2334b3788121c1c38587770a620ba415e833d044201743874b258c162c2601681ea95bf2be4335861695b31c8c39b80fd057d07f63b181fd0e1d2afe29a86b90dc1279e31e866f065e1b22039c1e500e6079a330c2ab048e1b4c1578087157e279c3304abf8b1e0aac3698660952b07445928c4893e3074415582af02a217d43598bfd155e01fc063828b05122cdc0dc8abb152a07a455f8c4913e22dba55fc3b9072927c62fa81d1055e2abc5fe80bb018e2cdc155807f051606e41448abb152a07a40de81b1010e054435982c706321aa402b857d005a0e5462489310c6e1bcc26289f115b21f5446488d1110a059c27f8abf18b12b6662a82aa957f166c1d2855493e327c43f54abb863a0b7a54ac1d105560abc0a889e5018e2ff42fa8931072a2cd437f4a6f8fca0f8a524c6c90c7619045998419084a2b1436549f18c0e23f437386b30fea127c5e287e8939b05144f849198bee0e4c2e9445988b20204274446594f61192474c5811705210605d89648e071c0c3a98376906703d40a380f0905f08942aa854f00d2050438747f98a6e12423edc1d105550ea60c583a88f3b193c2c78ade8aa709d40f245498c9e163c2e7404384da010a1d4c17b00ad0e8e03080630ced0dae2f38a94869714dc37686dc868f194c36e81550dbd0c0e3048696801700b41e4400786960c0c408836b000e0acc416834705b61f6c0058845172e182c4188c8f1082320465a88370962292441d434b860620441b58007056620b41a382db0fb6002c4228c8109fe141441d84b1106d0d1e181881106d6001c159882d001621145cb860b1062323c42086eb106a270c1a88359062a268c0ab8915182a20ec3ed82ff89fe28ba070c1d503c5002e181881106d6001c159882d0f3a20bc41980e106020bfc005824b04ea1fe442086f710762c2441b84f718ea2e6c5d188390e9e20c42108bc10c7619ca005c3031022001c07082950016175c2fa8601191a2732005c6b3060620441b58007056620b436180e105c21abc37b883b0dea2104005834f05b61f6c0b384ff1462155455d842118f1002e181881106d6001c159882d01c21abc37b883b0dea210417f8301052e20cc0ab8347106e31d463b8ba31342037400584210e290d1e181881106d6001c159882d0696055c37b883b0dea21043618cb117ea2c2455d855314dd03860708cbd068d0386070869f060620441b58007056620b43fc834912ce20f4181881106d6001c159882d0dee20ec36186cb19222aec3a7849f106223a441b40e1997a0c0c408836b000e0acc41680e1068e1fe40ef8349050d0d1e18188110d860dac00382b3105a1b2c3648c91068e20ec37b8bb70a910d1e361830310220dac00382b3105a1e7441788330a8a149428f8abb093e1abc41b86f509ee32e442085550c820d1a070c30310221b0c1b58007056620b436586c9192203840f481eb038206f4152883d0162034441c8a53093e12a41d4883a81c31b0c181881106d6001c159882d106a1e7441788330496098c13982750ff2015c42086f7025e190431d8b0910762aec3a78837106213dc63a8ba31781001e003830310220e8c07085d70bea181c305883f108220c448c882d13c30bbc58349198dee246441d43a9906e20c41b48ba681c30c0c408800701c2007c1b583a9049607a40e089e1105a0bbc62780d3054527861d186f70dea20ec4208abf196220dc56c89e0957f20ec00386c306d60c0c4088839157602c455f4ad9884232e44d043a98746001c070836b060620444f4882d0dee1bd441d8841161220dc5cd883918ea1d3c5d38831074e0ea433b4ad1849607a21d1cbfd107e001c07086af0bae181c300860b191a210441e883114820e8c33647f997fa20fc1258275108218f433780978bae1aba003c845000e20b437580971902323c35788410bae1804305883d10621fe460788368ff312c4527883a812f2114003882d0dd6025c41c8be115b1025e422882d0dd61abc300883d17fa20fc2bf83031022182c41885d70496038400f836b1942070462b81e2800f2b44419879d060620445a480e100c20dac0b9824b003e001c64a82eb05da1c7c38d8c8f108209543fc81b914ae07ac3ed860b09fe20c408c802311c600f2003c0e1000e0dac0b98b4900c20c0c408879d10662fc419d82eb0e3e1c5404b8555084232ba04bc72901c2001c27b84ff012d)) (q (ReplayFast.packedGroup 6 0x2ea211cc25d047213dc0b98447067a11844d082e106c6105452f81b918a9297e12e805f0566182c11c8a5f0e9e1fdc62a82ab03a22bc60ec83990791297e27b8173088e2fac5b58a6308c22e8c5a589a1193e022c04883e70a3a297c003828b036206f45788b2585ae0a22578c7d913e21fbc63187ec94bf2c9c0d88c548473297c30586af0dd2111c159832d00be199412e8af110422244592820917d61fac61988c303a2339c15782ab0472262413d809f010a0b84037833d0252035c275846298672fac6388bbb836206f45d6cc6311812c965f58b7895e32fbc25d8821050e0a240d881bd16e2230408689f118c6230a555c4bb17dd297e196805f04df19943058c78833b027c3f6405f8c161abc137805f19c6338465a8521033a1bd43de874518e632c251ec3630b351d162238c9d01ae298a0cec05f04de1f446708ce30d861bfc65a8521177632c425a80a11272114c23a82db09d630cc3f8405f84de09740ce87450fa21ebc44d88db0dd231cc46288af02e6111c27b8c55036206f40dc88cd00be202a48fc07f05591d160ce826f04ba297c64787d5119231cc4598c5509ee111c0b987b3114606c40de81b911a2203c02fc33d042a083c5318b1508c232742aa822b00be02441b785231869067613786c3065a0974305891f147a0acc5d686ff1042219c448888f0f521d1463981b1037222a44028447042a00cc1078aab067a0b8417482ad0556001c03f80c503b207340eb828900ae0b5c21d819d00f92aae198816f01ae04d436586c909a20fb41168af0947b1f4452f87ca923f148448f84f7135628ee198854e923f303c361874f18e6331404f828905ae2c6400347458c161acc1458c730976022c3a288a9088e247a3a2c08b02e61484634809f122e1f9a137c74f04ba182c3e48cdb1176179452f8c73116a229c0b984f704de22dc0de828b01160cf423482e106c60ab42d680ab0d12037400f81ea84df1d3c45d8a5f116a13dc64788bf19b605cc445839b04de0a2c045854f0a4a0cf42aa846905c20bc41ba82ad0156037403187148bcb0acc3a7881e84df06e40d8839b18e61d3c45a8cdb114e200c3d3888b02e613dc2a782150a4a0cf42aa82f100be0fac51e425d8c160e6c59281b11972306464d828f18e61acc0de81b90e9e12ec555825d116a336c45d88a7116e200c3d3888b066a323c1268253117e13dc2a785250e1e1c743968767016e09bc66b869f0d3632fa12ec60b0d6612ec0de825d1182337c466832f191e26ac468425d8c161acc25d81b918e606c41cd85e504ba338c19a8a3b191e22bc3d7889b0e8a202a678c71d0ece09ba51dc80f11461ecc4598745849a094c2238a3b19390976361839b036231cc0dc860b0d6612ec2f2825d115e2eec37f425d8c161acc0dc839b036231cc25d85e5051e1bd44d582e1044a0cbc15682ab056a213406281cd0e9a015c3a2805904b92df61fd83868ee718dc2e945e5911e1ea44548cb5118a20141978c8f049a094c46486c90d96149c294870f00921dcc3c58b7d0bca2cb43234b7d8afe190c2cd836f16f933b64288255100532ee427825510012aae1258c1919361994673860b0d6612ec3a78b25037206f463981b119da1bac55588d1118222ac65d88b69557092c3328ce70c161acc25d874f18c62aaa677c7eb16e22ee2555c6eb0496235c55588c3197622e2676cce918c633ae42b8255101133a642a8255100d2aae639860b111222b40e881e9005a2aaa673c60b0d6607440f483b919cb19842e94ce399562174373885899c31bcc37b885899bf215437a88cc99bb234c37a885699b7214437a88ba99af0374234806106ea1c5264dccb91936335c1598cd998e6207266bcc9b1832182c65c8cd70dd21bcc37b8c7899af1acc25a84a9109e22a43758cd599463312666c2f9160d326e30586b3164a306465c839b097612a40dc81bd199a326c2238cd510420acc42982db17d61faa66ac1b9037a13dc6688c69011e2e6c5b58b6d19a6323c5c188130f3e21543ee8bbd14ee001a5c1c2b31705334e42e82b3105533463758bba9937207c45a82b309ee214437586f505b60b4c45f88bb0fd2001c0b382f91935333666688650f4e222c40f88b5116e200c15984f710a20a2437586f50116027c45f88bb0fd2095c1278167174e2c54595854f06ea0dbc34d85251986254c6368ccf8e0e07dc30b4ccd888e3324144808b123f247c5b84ccb8512027c3ee4cc998a60a22663c44717d5331645988a70fce32f62908a30997332e43ea8cbd191e1f4265ecb2519721f543058cbd172e1ef2661cb530e3e330629286ca997f166c22f86a098c715fc6314cbd84aa06e43db4cb9983231cc3e38bef097612a43e587c909ee32e43e886f50f7a0cbc4d54cb98a4232e265dc52109ee32e65e2866b0a952c965928bef09761f2c25a87c7191b1d3c62a87c898eb1d3c3e44c0f98e61f1a592cc0f18e6182c12581e5164a1acc3a786af097632346558c750dce22cc45f8c55119131d642c889d11b60acc63a8826996f031402b4cab8dd61bd446d4c8d8c161abc12586b309761d3c6078c7303ca07045928cab196232d464689f50dea001c45d889d1922209c0e68bf4996b214c37a88c49963213c37a88ae99570cbc19a82b3195621943d3888b114e22d440f84f703a20a2c2a788b90116) (ReplayFast.packedGroup 6 0x77402b81530551170e1898aa10d621abc1ab8c7d13ba30742e149dd86260d5c63e8aa117fa1ac44ee865f07c2307429f4cd58a0a2ed2664c50b09d132964e18351194a0d62621c08b0511300601e88fd0fa2256c3e68bfd0f9e1ac435785d700be1f0460087cb0842288c3e389590f92309e1c5857f0b7a0ecc63186770382309a600c4b11707288c3e3403d80be1bac37386e9007a1f043de87d10f962e0c3e681bd17f6336c3da4bfb88422e225c1c05f0f8210842ef8b830f8e2e243da80a905120b743db825516652f5e5ee87b6971313fc6004b8388422aea5a3c2a709312aee33b833513412a2662584768dab2fec23b403d8daa017c5448b83171217d430085d7072e0a2c143803d15761ba416e8b4711821fb45d080a111552d1e3748b4711861fbc5dbc42119b12d1e37486eb14462d1c2108cd90fba2c5c4ea4b47814222a24eac57f0b2a0d9c1ad8a23168e10844ea866d19b2310c31c863f0fce1e5c28d8c6517ca1fa201ec28b01160a1c37486eb10e621243d0885f10f621fc43e81730afe2aec1048bdd05ba001c3f084ff15ce04640ac859513aa03ec1f7800f173a00f41288bd695770a2c14386eb19b62aea5c4c5f50c021ba437581b1037233225c1c5f50c02175c3738881119a234c2bf8b8303b60abc03f8c589707180437388cd0bea234c37488c5051602845c488ae95131b542fa86010dd21b9c37586c31512338c15988269513017c3ad8cd5176e017c3ad885310aa108466c87dd172a213c054828a8dab1ba437386eb00be2a2436a875b17062edc429828b0142213c5d08cdb0fb92ede159882108420a2c5db81731341336e04f828a9707017c3ad81b1037a06e466a8cdb05662e0c410882319bf10845994cdb8d66214c42a84210bbe2e54336884f0c6e127c1ca85970afa173266cc16709fe155266ac1bd0362335442b8cc510a93356159882318c62092668ca770fb91d6e42482b3102d1b5637486eb0daa06c40de81b919a20abc06383950eb63322668c1d1037206f40d886e90dd6332664a894b195f318c43f4c95992a23044658ce91953108464dc5dd0ced325663185df118633ac52746d58d661b54145427b83ca01cc13d4c8d839a0c8c15546d58dd20284041807f013e131415689f10daa30e424c4a898d661ba437386c300be338c46282b3104e2a2446681bd0516028426288af193e146c0638457013e12644f88c3895131b9c3598a89115e127c1ca875b0dce22044698c6b8bb6303e2bf8bbd81423162544c6e711021ba4462845b098a2e2446981d115122a525c4c4f714b7176c2bf8369142216640458a288eb71b9c0e88ce489171aec18e8adb05560ab40e6848b0cbe1884354472997121212195c4bb0655123e174848e8b83105400f83c8856b07442e7826f85560abc0a88b6e84bb15fc4a9870f0c86185c39f85c10352072211cc2f10c8a1b220f7c3fb0d31017e11c805f15561f2a02fc23900be1f543a787c9181e14844e780ab13560b8414b82ad0f71017e3a782390f92017c12e860b07362e5c63986af0f7a1f1c37487cb04de1ee464684f7088e1efc3ca87c3036206f40dc87cd0f6e08541078a6308c2318c007836f03de1d5c1c78a9908fe0a5c059833d02da151c0ba8673045a30d20f7c7290e0e02540f781f702da245c01a8c6484df0a3c15b8749056a09bc4d242b593e21f3c62a81b1037a318c3e6426f89ee111c3df879505ba0b5c3db800718aa06c410a820f08c2003c0fa870684731d3c12e860b047209bc14786b3056a31cc25d87490eb631ac42888470f3e213c4298cc918d2022c047898d05161f740d881b905ae1fec00381f5041d1d6e305805f0cca1b0c63c823904de0a3c15a874d0eb6182c35984bb0d5e31cc02f874f0736296c16d82d3068a27c400382ab03822ef464a88a7110e1e943f38caf0a4213fc17d82fd0a96109c3914c9585b6334445c87e9071a18f45f5869b0b812ef645a88a9198e1faa52dc60b04de1acc25d805f0e9e0a1c1448967036226944f8807f055a0b8452d8bad975a230a52dc9ab193622e2137c26f04721d3c305839b18e631ac42888470f3e212c427881310ba111c35786e910a613dc6648c69011e1f7416b800704fa1a842be8461177a0d8c52d885498d71d3c3058b970bca22fc45988c9088e3254664426f84721d3c1378813103e1794410874519b12f6e31e8cda84df017c5ed8c6b04dd179630585e498d71b0c3a7860b18e61abc37b8cd5115109be361826e97b71b0c02f86650c1631e4305874f00be09742f28bdb116a111c5f58cee97b713dc3a288650f4e222c65187e9011e059c635800717ba27d440181b1042a118c2a78039006a00dc34d84490a4a31b459d86c90c2e07dc5ed4c6b82ce0be45f586cb0892149459e86c91746238c63547458a421d122f2c4bb195108e602f825d056608e42f24cdb8bb219ba2f2cc7317de207425d88a902e631cc2f288ad067a0b841568cbf1156335e51c8cc58362318a65fc1bd147130ce31b86728bcb31cc0e889f105562e941708be9100108e602f874f04ba08e42f28bef097622d40b98c33197e07444f882ab05ba0b845f48802997f1d3c5f784bb116a05cc45c8c9b05160cf465cc2e1123d326e0d881bd18c622da619c287036206f445b89a513e2318c45c4abb80fe2aec1564a5f97ba)))) (q (q (q (ReplayFast.packedGroup 6 0x279a246c58b15d1108e2a286fe856f209c159885884df00f402f8607149a23f437982b704de1d6c6698a9b126a2774246842301a1123630381bd183e3074246442389ee2db41b48a111762118406b808f0d3e153c2aa86230a4a108c4d2862305ba0b5c003848f0f3e204c3fd82f9057a31fe0f88ad8891f0acc174848f0f361fdc1268ad8926b178c57085211462188c49c82d7000e2c64360cb991025188e3ec82b30fb90b1e0fc861684df188c15b88fd0de62934303803d00be1acc26283950c0e1acc37980a105160a240de81b9058e0b5c13786c107b21144286892f870a11e2360c92f09d611ac360860f18fe32540b98935192e10142a7852110f2219445c87a704722c2a64bc88511a2316c46b4c959092215462d885698ff21ec46088c318b7176c62d493582e61552360c6c1120524be4978c7f0d8224d263fc3db070a2d6e2298478925f1a9c2c8847907b60e12137c1d104de174a163c60713e20b7c229892f16b611e41c283db07f60fcc1634b5b96b6145a497c3e10d7e24ba5adc3db0f020fd4163c5910d520b1c15581cd03ae198c34946238c0e00f402f85e30c4622cc06382af055a07441708b5a8c470adc47e86f3149a00f402f862310ba232406382af03a20e5c2df851b193d188e31182e115a90ca622b80c7055e0ab404481cd029a0ca2311c60700be188c31b8a5b16b7115c063839716b6126263ec36508d1188e303803d00be1b3428d862314b627561cb85be80e701cc4ea4c2785162fac5c74623952a28ac0e686630c4618845c1c4570d512a560e88a2a94b72a543594749884605d42aa42b797060a3c01e87d511fa29343de805f056e1d243a58a5b0f8a1e543e182e1163a0ab41558059039a32da52dc6070d661bcc3e587c10f7e1f0c4d587c9093e1f1c27b8a5b0516022c508846916561f341b28c1f0ee21b2432187ce94b706f43e680c714b60abc0e887ce970700f43ea88fd0de61f2c52687bd00be1f0430387b905de2e0c3e786b3183e1f3461387c706d213dc23084690d36022c622ca290b35309e24f89ab0f91307e30386b3037a2c442c5867b0c5a16ac2e68395093e0e0a5c1c05f0c0e16bc5c187cd037a12342d78c1e891b07ac24681e6983f06f460ec607006201340ea80729707017c2d78397007a1f543dc8a4d0f7a23f437987cb0f82176c60087c9192e2e0a600c2ef13552e5614c85bc966f0d9c1b688ee960721343e282b310352aee1c58a238bb62c0a4eac03103cd123613281d481c30abc0a882aa81a321541598822807b034401e895b00be038464788810d5e2ff42eb88d30afe288c5de88ae89170da45da40e1991e2332068cc01007a256c02f86af0d622ff407080d110fa232c42a82b31046122c2588a51115622dc1c5848d0516076c62282ae891b256c45b844717d60672245c87d118210840b9848b098a028414581db03720aac40382e118fd122e24f89a111550346070803d0d621abc2eb8bfd0cca300402f80d108fa129424f81e30916001c4ea87a110be21fc43d884910ee12342bf817309ee2e4c1708abb18b22ed42a78be901160dd43fe846316560b7419e869f0fc219ac15e811902b216ec0d48b3693ab27544618a23115127562108b95109e22b40b9839713aa2ccc5d28cba8917122c18e8c1c83c71d6c4ee8b9515350346070803d01a2017c35884b117fa256c050828b036206e464a8cae81a300f45fe8c0100be034443f887710f2111c5f587e118c606c466d40d180be300401e8bfd0d5e175c35880e103c6131406888a7115a0e2c58181c119ae0aba60accc50515034635785d717fa034451188b881a30da435785d717fa288c44c8cd5191a1fbc0be8bcf05ba33ac5da8b3309d610542bb897d0a3603444e74bcf971e0a220f1c75b13ba288c0eec85705662092070c03d0d621abc2eb8bfd0cca300402f81dd183e03842588a5103c62f3c6528899144622225e7c8751949078e16c82db05a6001c0f18bcf0fd21f643f78c890fcd2f3e3f2881d114e200445688630f4a221c5e747e586d2023c23241e390ee21e466387e081c31ac460f86af0bae2ff40f188730f42217c43a887f10f6205c2bf88ed182a1ff40038c63036206cc0da88e50b2a038416d87e109fe059c66c88e3084e23ec047870281c32ff44e18ce706b2013403880e083c71abc2eb8bfd03c6224441088c311da201460a87e5000d3056169830d18f91f9613e87e4979f0e2c13e857f0d4216f42dc8c630b2a071431c81b506ce2f3a3f2c57f0f52223c4338c63036606d43508a230b2a22a41b38959116a0e2c5b48bce83c71abc2eb8bfd08422edc0f182db0fde288c3f38959184e1fa20f1cbb703c626943f241e3976e2ff460a87ef1386339c1ac804d00e2075466281e2982b3054673c9a318f933961ac8351062a0ea2623c6bb061a311c63ec9c306a1307e4ad887d112a307c4e1835906a20c5448a83a911822edc3f64c1f85b61fb460f88b7176e23042588cc71155307e252849f11822e844554ae190a20acc40f4a9b90420acc42949dd903a0acc427448d991a0ab42468aa0925f164449745c3871616e20eec313191a2a8420886af13ba170c1d481dd06ad27763588c8d06262a84208855f0a762a6c57045c38626277455084110b852776026805104c6307a2e1c3130d5e2a842e181dd84e6) (ReplayFast.packedGroup 6 0x2c0a029c8a10656206c1c1832d0cca103c02a80530822104c5ee8835064e075444c8bfd189217d40e085cd0d661a8c3728a9d11490756195881b17ba20d4171827d03aa22541c182bd041221843d1857f0bb2318c2ca8013034e06de001873b036d075619683830cca0154029804f0822104c450860106560f5c0de86b303aa2f74193827b03ce03ac0188c7907821b9435185aa84f717e468a41d58bf218041c1866500aa075413d413d93d20ce409e88a487af0f741eb883500a60cac02a832d064e206c1c18665081e104420988a114de1b944528b39113217d46248bfd0d66070454ec6ff097e2c0c67a4a6f8706228420784130d460a2c0d88c6311320f7e2fa85cc87af0f5c1eec90911290f5e1c1828b155e0e0c195881b065a0f741ef83d705122f7416b87ff14de095454e88a5027a2fa419c816d1606224460488a0953b0e0c12a832b10360cb417789e917d22c0c450816d0bea1acc25f889086570e0c1ee83df08220f5c209832b194a2b6c4528bdd1a121ffc1458255037a22545ed8a9c9a13104c20883df07ba0f5c1958ca515b60cb41c186651a32175c68488990bba228463c88749a33346462c88989a330e0c1ef83dd07ae0cac6528bdd0ffe0954209841115b62294685c63d0cdd315e31e888984aa19ba195c32b112a06f414583dd07be0f5c66d8a6f0116103c20880a10b7e2224490888c955f331444c432b87062abc68588990bb215fc6318b390b2a06c445288a1014222241b488750c161d3c1958c569a172abc62cc1d112012abe5578a9d953a2262557cc1507052a76207841303a22abc54bc5d50bae15f462c4949871611fa44ec0a7128e0a2c22989488f8b160c0d745f98bd22a5a1c1c89d1142104c2068a9d0706213437a86070d1d0e0e1c1889511422a7444e840d082617e430386930d1e092c37986e71122229419c89e905c227e440d87c51a16226415582ad0382030c68c888c942f02ac24345f99142227430388a1113a104c2068a9d0d1e1b9c45286f3112209bc2fc8a17111917e6033894711110e0e44e88a10826103454e85f90d1e1bd442686f311221a4c12583d71a4e0e0c4fc87c49a4f22744508a9d0bf20f5c1378383837a16b450f89470705349605d80f083bf077c145413d88220f5c209813c9a4706e45394d21836231322d2c47908ea16941df83849a3f06e41424d1d83620a1267ac27d19e92ee60548bb89a37028c5dc4d1781561262688c4110826345a54ec89d1a22228454e818c9a33019c4448c73157621d254ec26d0c0e2a7437a884d0dce2294379889107ba0f7c1eb8bdd05ba20d453782e916322d3c4468a1704dd25461b189509a2f0c4c3714d1580aa0752689c5af03a934464508d11113a0f7c1eb86350c0e2a5c02a8d1303a92a5e2078413152d344e0de860712b61a2437981eb1122323c452840f009e10442df893d111a019c4448cd5097200c2688c89d07be0f5c31a81bd07be0f5c31a85fd1a22228209ec2e105c604f43724d1191fa1a240f245538bfa06f42a94d0f8ee20934129871e9a1b05945304d0b8be234260e88aae983b232c60e88c09a0f178c63783949a0b03840f180569a0712ec25283949a03028c14245738a2215ca67fc4ad09820e5267ec7b30dd21ea267dc85d0dd2214a67cc8dd118e1bb446c4cf791a21b9c4664cf585f20a721fbc69707ee1a42184c6ef0ca21b8a100c6bd061208041654cf38c5216a2574cae90599276622b89d899df1c8c39780b699cf2344177882299af028c5924cd58c0a31ba39cc6f7148905de39c8176996f0b8417186e1187f1aec4214bc1889e30fc36a4b9d897e30a2560c02901d929b60128a6c8fcb0d743f24a5b8bea296a09ec6bb0d6e1ae4652406789ee2f14223852108fe118456089ab0466273c09e840b0032153c2a580670e1e1d641c783e70e3a1d9c31e842a8e0b0d6c3824b3b96822cea56fc40515bd2d265a48bc08ea31d445ce482f969620ba59bc35b166d2c2e2048b0a98db102c6364af9880a2be2632c40918c92b162048ac49603102458047e588121f92381c35b0e0504fe375813e858b0a041624cb58bb2290a021c63100852bfe1408afe810703340414391803a0e424ccc04b133132be6708cb48f3b17bc3ce4ca5906a0f8a64bc8a107c5210e0038842858b07d41624bd1897a2f425b4c4490e221d743b2838d16d129e653c8884992b01fc079437f86fe11da2b7c02f01ea0f342b780f097ff02c45ff4c298c0e1bcc35a4c258e261dfc2964c1f914a0f8a60ecc07116d2fe61f9844097a722c422788bc964715fc2ed859695d30b3c184820295c317741c58c2509092a6e46a862383a2188a49ac8a10c062fd4489c27316111f96290851f17a51d6e127866e8c4717ac5fc41718bbe10842a585250cda155431d864102e230a218cc57d0d36244c2d542b78b16173458783db0c3223d2131c30f159e015a0f1c1cd06320aaa0eec35106a6098c1d4408384de00f402f875b19a60adc0418bfd03ba256c06886231536301c570895903c5188e2ee8a5114862b82041c26f007a020c37f448d83622872041c08301a209bc15b805f0eb6177c24681b118c628740ee89dd0bea12c4359448d8516336c05086230fca2772041c05f0c0206f466d86230516028403f808313ba12345f58397088e2c8c570448f8bba)) (q (ReplayFast.packedGroup 6 0x22e41ef858b116e0da404d8c44867f0bbc3648c0105ae001c13e82bd057e08b419f4bed936e019c40f8b7f895a1ac435986cd8c0e1bfa12dc8df136e1bf442d806719861b3441488bd09ee0bbc364802f19f62d045bf816d067a155411387b11ab2356c12d4b7f85de00bc5bf8d59101a1fcc6ad80a317da0cf2661c06712c21b3627b8cfb168220a417786c90d9a08245bf816d067a155411387b104b52dfe16e87f28d9b13dc17786c90c6e1b2c5b586cd02da0cf42aa87b111062034125806904aa105420b88d91a5a1a5c2f888d48d9b13dc17786cb0a3e33ec5a087b1110620343f9874905ae210c13e82bd057e07c419fcb7f198502d627b8cfb16d60bbc36486cd0e5627a419f8227016a1c7c34f8bcd14c600442304c1b983611826b0c067117934063f981b91a01357e3a7884895e7177c2108af29abb1f843a787e89ab7092c12a81eb0c1223626acc2831605246648c81e711aa182458388d8816b0a7405a829e99f7149467d472f8aaa089c12d433f82ea0cfc0348554816b1b3405a872f0e4608c436446cd881610243664d5788ae02f435986ad092935562828cd70fd52fde5fb86ca883b2be432387610f1a10743894d5398da1b226a8c447016930ee2f98a1e9477028c077474794761b2a12dc069009230ec3a3825a98031f6460087e88e57006400d82a2812b1c3439580949a9f18dc0e085d29a9b201c1b487fc90230bbc17488109a9734946a4c02f1a8f029c6a2c28b037a03aa4dbcd45005226dc04d80bb0bf203ba6a2c9b71a49350e2ed88829a4b026c6924d41939e121c1c588769a73182469c4d3f805e180c1e680bb01e601e42fc4d3d8556285e0e08aba9143285c4504d3b8fde301c3f84d3988760f3269bc803180e202a69ac09b1a67030c078c0f101de01c42fc4d2f8a3e13b24dbcce5136e235c697809b097222cc2608885051616660d881bd0b322342697c8dd136f33944db84ad098234bc46188b510f602ec15781c1124a34c60de8abb118132d63008607118232d44624d2f936e339469884b9013634bc29084b909820a2c0de806710ee22ac1c585db01762282698c4ad1172026c25684c110f234a414581b1037a22dc2ccc57f0bb6166260ecc1d119926de4db88c69a570cec19c8065049a05da4dbc9b710b52a2e4848854936f33944db49d1924e233a4dbc9b712da019c4b049b791aa1ec4437889f072e220c4e888bd09860e2c22d8bc50c8619144db8d2b09fe2a2a4e8c09b13a134be03388ac914311fc34d86cb114216f24dbc0a5163226dc42141ff80520614076417982f207fa696c6c90472190c580459986d21662545c5210a9e2a2c0b0817512a6105c2a54d2b8fe612e43f34d29917a12e44534d2786ba0d7c432852108fd346600c801d090d34562908d1182da245a684c15b02d21c3a582c4071609341600c801d15321e9a67dc1610a9d33960e888fe856f17a415b41278206049a4dbc0bb136d274622b80c7011227442df4cad8d661ac42f686fe881b115c063840d0111329605f899498f31aec5ef4631832205fc02b406f80de04a2315c80d0c6218ac64b4bf58c5a18a464b4b518d7214f436e4b03817a03c256dc2e310850df61be85aa95af12b435a4aaf81de03d4060802900ad2a7e1758251067107fe0c2805683fb1b9c37488c48007000c3c541fb87de003c0fe870b03f607fc4a94a9d906a23aa537c50f192d294e35c83809487015c3ff8ace8c771ffc31d402b8056015a4f2c53f0dc9270e54780568ee70e243b945cf8ca617c44e141a38baa068c2e749cd8be2194c2e949c395ae0d2a4d8c1410609268e3168c96933f0b8437247898d6e1e224c4c6b70ca21b924c3c6b90b560e061c083e29307194c1a549518d761aa2498c65700ad248e3058884922b230460688c2914b229467d489586c62252452c6f70dd62322450c1c105c20aa244cc25513f12256275847a875f03541d7404f809e3412448c04f130522360278ce490eb013c4e641dd809e0772430c04f17e9098e0278262909b013c4e143a9809e0ea209fc04f027d20d602789e487c7013c1f14261809e0982187c04f061d206e02789888fff013c54f47a3809e26c239dc04f134518ee027899e8bf3013c4c34267809e099a209c04f1245104602789148617013c185440f809e24c202bc04f00ad05f6027817c881b2744249407b8946264203ac07500f607a2201c93d11950f7615782ab01560b84071833f003e2b421ebc8d50c0e234a1c1c5f5128d0d2639f8b1c865718ec30b427b82ea09641a041d5884e2d4209ec2d311bd03ae22986d4809f013c4504055888e239a029c1bd19b5013e0ea88950706103c2068413009e06c40298899189217d42e681d90afa165c2cd85df12a1014e0d881d5112a318c1c1404f83aa22541c18053109a27d441a804f0bae17d4305889910ea0a1c02a88a50c7a290c336888d0842294c448405580a6213416c87ff03aa225437580551a220b8440d827d0afe0e0c3d1840318c606cc35082bf057a165426c81f9166d013e029884d0d5e1bdc4488b97114a1acc027828705160d2409e81eb135603ac656888c83ab014c42683830c0217e40de8b97113222944848b07027b014c42689f5106a0b8417c891f1035015620884130dd61b8a029c38300a61ffc12a832b10360cb41eb813d0136) (ReplayFast.packedGroup 6 0x1943e587170e5e29e416b883b021a02dc40288670f52223c19c8b45049a094c389877f18e206c40de88c10d961b243a28bb11836166c29585010c222b123a2c7a9111e0dd41b789b5186a07d4109472f85c20ba4177883b10420b5c3f58b17011e2d5205bc2d5016e0ba441d4717865a231c02f826f10f61b0c37f8bfd12b6245237ec7170dfa009c361832d00ca1f2c39789a514f11cbe3e588c704de2ecc462816517d11c5e01382e105de02d441046fd804e0634402456f82de1c7a05bc2dd14f102d651982ac812f295c3ec4027804e025c05b80b481b3027c3f940b7836202da04bc6c3065a025c37e8027016a13dc3a382b3105214943a288bd113e1ec4437817303620a2c045855508d210541f4801301b21b2419e866b049601a446c8d551a5a17c41eb40d985c20bc415582ad159e0734055805701ba016406c8714816b025c19686c31a55025e01381b1012e02d405bc90d02e613dc17782f105e60a2c5a58c9f0aaa022c29089f9143201a405b40b589ee009c0d886c3065a01943ca87bf00ce1f244ea87c10e920a2c0458b2b0e2e001c174856f0d95025e27b802703620cb436180650e5e05cc15987450e8e102429280970516022c19e85550d92089c034866b016e02d406c80dc8e5f13dc01381b1065a1b0c03287950f7e019c3e489d50f821d243a3851f0e2e001c516856f89ee0ba4364851f0e92298c234869f06ca0af42b78d2d045a184c3b0471789ee33ec3e1879503620aec145828701160b5416b87b70f6a05b457380ff02321cdc106872305e20cf2013c6c3065a1cbc03284f7004e1c5c03387c913aa1f0413787d10dfe28bc210895b066a2ccc3e64717804e13dc361832d0e5e019415981730e8a1d1c2048525012e1b2419e8555044e01a433580b501b202dc06e808b051609bc0de87af1506233205bc01919dd025e196808302e613dc36182e1065e0ba436282ad108602ac2aa80b70cca19bc37f8096816f02d406c80dd0116023c14482d704de1fc205ac05f04de2202013c6c3065a019405a82e105de343c05a84f702e61554013806913f1009e64f852109ee05cc2aa8b4b05e60bc41778a5b169a2dac58e871f0e2e1cb405b8a1901c6023c048898d004e105c5858bed03ee084a52dcc9f0a420ba442182ef05c22f744018ad50fed27562548a70816b1b0c196872f00ca243403387c90e9e02d436586c90f72146c31b8a5b13a9356e11386c89aab2a9434b4cb588ae031c249472f80ca32d439782e105de343c41487451a932b5445e4d0f8f72019c56a87c88e5f1bf43978d2b02e6227c3d884f70d962fa429288d90d920cf42aa86370496093412984151506343c34b4d2b80ca1f4a397cd2b02e6227c3d884f70d9614943974d3197ba2032695c0650f6e13dc3a38525037234ac0b68a570f6934ae27b87950f861cbe364872f067932d60328cb505c20bbc4148ad51ac1343e2fe88ce996b24343e94a838e261dbc27b8555150610ac645c36918351e463c8852a96ab2d5406f4c77813e1fc25f6c00518692dfe04282ce95070f9c60d422f845e16ea15ac58b056915be364856f0d9529e658b833a8eaf0ba400346cd86de11a230ac4f5083615522b7c52518d90e3e388877e812b147c365406580ca2374366809484432fc41c7409580ca237445988c909ee21744db882b16fe22fc2238a6308c2022c1b180110442203c04a87f502da15541458415037a2a0c53c409590e21ecc066810d19ae2114171827d057a07d404a4221914621c43d9856f17ba1fd4422816d122e13c4171827d0aaa271c29182bd0d420f9c03482210c2a254a2b7c2dd11bd0f7e0518c76871f343c645429985aa237a149c3e50855096e54c8757071d019612d8065014e2fb422988c709720e0c46f856f08e9019612d8853136e208417788a9118e237c5bf88b5088e1b2c36485270a520a6465688c307322c1c11c88c50c0e01941ef87eb0a0a22a4223846105260d8c1e543df8146335c145883b037a09f41ef40658c86111c17787a910ce223c4f4833b1a560194282871f12a6275c5cac3710126119a4ebcbcd13ad0a6641082ef11521b2431b8447098233fc43d8d490526230c2fa85cd0afa162c35088c104fa0da441d8d5508c10a4e43d838b1152111c4108a99196a0a4c14c86a1172a34c42be8aeb11813526260887b19fe237c1778d490d92230c31b85f5189217340e0858b19ea230441d836919ae026c3f5828b0a0a35660d88c1a9a93130443d838b05de1ea4433888f153208e40598d2b12420cec049816913ae09fc4da4d2b85de1ea444780cd1a562de25cac38b0bb615fc5ca848487bf23042bf86a084b7096c6a480a708a62fb44288d5908ea13ac1ef456f873215bc60043df8a42029c2a7815707bd356625c885a9a93096c4db8bed1a921b3648586cd128d15be4d3802f0c1615bc09080f49a9320a41778d3b935622f2661c38b0bd623525f6c0a70942113c23b847517da0fe414481210a2e13744ec4c459a761fa2600c28b037a1b525f6c0a707bf352407a433f870a30b212dc25b109e26dc40e82ef11622dfc4d588a684b7096c19f806716fe214219fc25b1442096c46f89b7019a2fb41778b7f072a13dc03380b50f4e222c43c87470a3e14943a4833f09ee1b2431b806710ca1e9c0b6833d0aaa089c58586110c86))) (q (q (ReplayFast.packedGroup 6 0xb7c64b82d10a662d1a027c0b7016a01ec46c82b31052013c2f881d105560abc17080ab14561dcc45e404f816e233c17980b711aa0174013807b11b2220c21b8609009d123e3048835081e07340f24101818a0404044440f8c1220d45848056825f0b5c5ef404f816a02dc46a82390afe0acc4148027051606c42cd836f06ea0d8c44188d5025e0b8436486cb0c86146c027825d894632d2027c3631106227c3d8886f117a0e642238527158a0f24382805903b2013c421412f85562b54578405d811602dc05a807b11b2220c30482b31052227c3d8825d041206e4136899717ba0a1c0f2802d10860b740e682e90fe6015c0b28505025e0cf411c811900ba1d0a12ec0b7101a02d405b808b0566227c3d8886f081e1b24365864309a2123c2d880d9047205942828b6b0232044c01c813b04b9123e2bf889f0f6221bc2cb8595036623ca207c2b3197220a2179c0b711aa02dc565407b816a02dc1598829004e151403d81bd05160bcc62c88d485e706f4145808b050e227c3d88b39160e2cbc11c884305e60cc45ee82d7101a1fcc282811302322ac426b80350f2101ee05b80b5091e220c33282b31052009c36188cf14e223540e885f700f60abc20788bd01560e2454c448f816a0acc05b8829091e23540e882af197e02d415980b71052123c46a81d105560b8444f87b110de233c24685df0d9219045d987f301b20a1416e83df101a035c5f447478bbe0a2c04583de816f0cb405a80830d860334013826f00be06b405b887f110229c443e894b127a1bee14584a510f2111c5f5809f0fc102de05a80cd004e09bc05b81bd127a0a2c252808b0df622ec4908c768df71bec05b472f8156321a37dc32d016a020c0de828b0116009c49e84a50d86033413781ad091e22e44908b8e816f1b0c01380b5065a020c066826f035a104c05b828b036206e450e88cb19d2177468544139a56234a05bc08b016a1b0c013832d0106033413781ad016e129435985d707be279c46543df86d2119205bc0cd04de022c05b88b71242067205bc3690bbe25f439740b5804e02d43a3891914b23404013845b07be2bb44af802f097a02da1efc02707be220c25e85f7005e30c40ab8413067a073c56843df9052233c2d7802706d20f7c37d87f30312028c3b080ef017a009c41488cf06d20f7c46c86fb0fe616bc3b08d0f005217c41cd8395117a111c52481d9156e174c32a80568ec3233c4378027094e22f42238a49036206e44068bb118361b242cd85010b021d845c5822d041d292605188cf10de0a1416b8bb1108609f435082bd0d9211842c0822d0a021d8237dcd35004d0f7e467889f0f6221bc19680270d86199437d86c90c8212345248bb30fe6062405183df050a203416b825510862ccc4ab841517a92ece2ef83690a0a2ecc2ca869b0b06119c04981b70e1634245f44a49891a0da42538c71117a1fcc44f87b110de0f7c40682551491343e0c480a301e902de0e78413016e03d2576c1bd0bd62bb2680c027016a24644f18a5897a30da452485270a522ed412c850118d92966361845b0f2a1efc3e187d304de17d402f87d10d661f0468184a5056e1f243e68a4906d2177c12a8d0f0f6e1ed416e8b90923302d46808a5911aa249c5658883005e009c25e8b07119e23642bf860912de2f441cc83630d92166c31b81b1123207ac11b8835082603040794d358d96146c6388d0f13b222f2687c44717ad31c62538bd7088e22f252ccd01016a009c5ce84bf14b22fbc43f8b07110129660138b9d097e343c52c893d1a6a234c465836910d6225c3d68447065a2f5c63887ef149233ac16e82889a6b009c25f893d160e009c5ce8d2b981a2332687c027097e355a52ccb9d097e22e449e8a589a0302d43e787d304de2c1c3e84cfb805203d252cc8b714e222ea51dca5914451d1e3a38a3b017f2a6c672802711aa21fc25f8bee805712f420980ef01ea02fc0154a9b8736009c5738395192a2a6c677c4bf1279325664a8ce511a9325657384bf0d66308c2eb88cb117231c45148bb298e3022c05189210fdd2f5e282846097670da42ce45038a060dbc2304b6b82d2094c19e4ae7894e34d251dca3b0e8e009c5738b1c92df18244b74b1d910612f40178d2495cf1d1c4938a3b159730344674a838fe6203416e8d0094e317644f34a3b8e8e02d401384bf0d662fbc356802714161bcc583888114161bcc25f86cb0a362b2c45d838b14762a640c980ab0bf128ee1c58a99015628ec07787f10116248252dc35d06c216e252bc44712911d1e3a387d28ee72a643b986c8922b14e465a483b83a2308c681866118911d1e05a80270d8609bc3e881ad160e1f3a0d6c5f51846340c20741278de62bda05bc1cf0826325205ac0b7065e0bbc01380b50e8e20443cd8819102a24940d881bd1046026c10a8033041e06b43ec82d70312049a0d6c2f305e200dc01c8035163a1c2c2c181f7035a254c22486a08e8f1c5c05a474581460a2a397c8bb13ce22e205ac7d3016a06c4137805f037a1f443e08a1d0f9902d617487bb016e02d416b87b50a0a28b43e1879506620bcc17882e90232044c01a871f0e66118c37ec4d901fd02d617787b905c202d205bc2ef05d202dc37e871710220b543fb471785c202ec15646fd8f760b543db40b791be0ba45eb87ba804f1b0c19680270dfa) (ReplayFast.packedGroup 6 0x69c0e9c4b91a95069e361832d19ca22b40328b9d19de22bc05a88aa82d300ac3e381690fa505de60387c882d305a4359893d0c0e1f343e880b518461f3a0b4c4b1093e1f2c3e485211a221ed451f82d716321eea00ec01d003616f20adc09b01dd04c60da870a822f09f467a82bd0d9208c430987910c8e1d043c6402b822e210c05b802b105209f444f87b10fa6009c2a2804f13ae069c0ad8a830672313c129824d026205da0adc27d009e02fc19d815b02d233d415e86c913d2088c57d41a7816e00ac41487d3004e275c0e987f3034e107208bc0b7005620a44eb82bb016e227c43787b10fa627442d78299004e151402780bf067614140ad81690d921b2c4f482270e46012438f877b0e6e1e2c32383d30c2214ac22386a1179a03fc0498467001e045a4e8c0b70fa6235414c81d3816e227c43787b10fa6009c027833b0a0a056c0b486c90d9608e4321851b03a622f425389d8883b274444141d38e3e111c20e8b95158900ae05b87d313c202dc01385af1536220c47f81d3013600aa4f0c0b711aa1f4c0138b1d13a330344e849d785d2210c05b87d3053202dc17788290fa60b8450488bd004e111c58e8bd706d227424cbc8f30e7e1e424a5c8e70a020f7a0d6c1ad0dfe2ff23c8c27d0f2233d21b8c37108d1246609d86ca91d3112426d472b888e2da20dfc1bf01d501ee046807a80b7005c02d441d8e56275a03dc36d00f50ad6205841c84b317ac15a4127824e096202dc05b17d90d861b088e8835b049c0d6483b895a355a3ccc01d16091d5e0168d388e5b1294614464183222b022b7c2d91a3d13461fe8384834f12f40d34349816e02fc46c425f84be015a088cb4309a22c7a05fc04f017e044451382f1016e20345d287f28223044405f40978372025a088c2ef05d20b8405b804f108620a408887f305ae1f6c46a80b512ce233a09bc7f305ae203406c8d1e822305941a082551a6102fe05b804f004e151408880bf026d0bc612a8338826f1ec444f81368533335c3f940bf816e013c19d816902b62d0458386c90672190412a87b10fa62034387872d0e7e02fc41482991086271467a827d1aa2072c0d586a0834f00bc687411185e20bbc17480b7009e009c43787b1113e1f4c421882915ce22f422388df05aa0b5c40687f304aa0d04684850517ae118c00881110e1608540d38210816f009c05b86fb0eae15bc05b804f004e116c361879910760bbc196876111a6289c1a48ceb149120ee3b088248f33180412c8c5f117206f42238c268eaf116c3618027016e15bc67787610f9d15be05b80270ade1bee379895a8adf009c05b856f0c02164c55586b319de1f044a586fa8adf02dc300802718be24642b787570f322c1c644882680e718040de80728f330bbc408882717ba18f42ee88890fed1d5e45d89e1103d15be48c80b7009e15bc3cc8757144e06f466d87f08eaf013c48c883b0adf22ec31e85dd1112200c2b78bdd0eae289a48cc0b70c02009c62f80b7004e246467787d113c21ee248cc0b7004e33bc3e887c910772c1c3ccc2e10e5e0ab23b9c61b0b21104e22384128cd724640ae8c4e8adf200c5d287e8816f15bc05b46698de623f22b7c607004e1bcc357441387162a1451d43df86d2177c2328595012223a212cc83b17f906760ae856e816b176431e8c6317b619b412c8251080a2b8c364801b034a0bbc05a40d58e7e072205bc04f004e1b0c20980b70f5e226c466819d000e0ba451383df01aa234c0d68c23168a209c252891911750f7e3f88b7b13490676466889b0f5e013c01386c317ba202c06a88d3035a308c41384a5189e22ec0ae891881ab009c6068aab110102de209804f004e067400380d505d2289c1968b0d016e33a206ac95f000e0ba40278027144e2d0436486cb06720cec334866b0ee61e6406a8aab0372336c3f040d586d20f7c06a83b48f330954334832d19d61e6459a8c230ffa12945e88cec92bf2ce4003419d865a2f744af8ce9068205940ce495f92be2aac5ee86c30e8e21fc0d687fd102e09544f4495f97ba29dc4f3874f0bb218f41968bdb111233b466387d68827013c0138413000e257c46687d1097e2fbc6118a711101257e0138b3912be1f344f188ca92bf2ce4174804f004e15144af84bf17de308c43f88970f5a21ac64a8a4904a22ecc09b495f85d2013c01385450f2a1efc3e187cf026e2cd43e08b3d1765104e5558bdd12be265c6118a5908262202538cc0d11a5296619689e710fe33ac64a8a4893cf279c43e87fd04aa2f6a524c9e91049279e31e85dd181a222440349978d861f043e887cd0f6e095460689e90f9e06b43dc495f897e1f043e887cd0e8f12343a3491981620bbc19c8d5b04a61c3c39f8a4b054609fc0e5491582ca023c06f48f382ba2d9a3c8c2bd035306a40e5477386b60d842ca40b78fda0b7405b4761990a2ebc68182b6826f1b2436583390676190409b825902ed18be66b87ec8b6310a433943498fde06fc16e8b8f050906763f682d7016f067414440b58692072203dc037036a008c00a404f816a0acc05b8829004e01ec46c804f00ba220c179c1bd091e0a2c045809f0fe6141455888bd0946245202ec1bd0516022c14385fd019a0cb41cd807303a2027c1cb87f302ca14144908beb117a1114089846901ee0d8c2d685ab0c5e18b431486a3047a)) (q (ReplayFast.packedGroup 6 0x2f4c015890d0676231c0b2831a866b0d242fe802b05660bbc44f87b1037a08c419a841d921a0cec19c815d02de0934391877b0a561b2a19ac4cf1762325c1b1862d0b590c6e3f9849b129d08e6068805d10520bbc01582b30092220c45e83950756330c1d5841d071623520dfcb0704710176068804911060174458894300910176015802700ba0d220b4c4f300cb1124231404981a200ac02488c702e60194035c8290566313a032c0d10092231c032884305d201ac0b488b10d860cb43b141698056013c486406b81a2019442182e9009234ec463406581a2012446388cf110601ac0328169169e1fcc2d08791116105a63d8886f009e2b540f188b1063624e402b82d700b21fcc6888b89082e2a5469688d480cb01ac0688065119d01ae1708ad501a2220c46781691179012606888cf0056012442182e900d622c419a866b105209f452588bd17a6126c0df466b81a2233c024884300d622c4361832d0ec6034445e8335119e0124421806b11620ba4441886f065a161449c880d05be0bc419c85110152114c145847903621b2c33586c8866b0344467832d0056012442182e900d622c415988290d861d8c2c2880d12720b7c28880a908a611e41b1828b0362166c34e88bd113e1ec43b0816502ba05bc19a86cb041e149c63f476381420ca23b0c0d1119e0124421806b116224e4174888310de0cb445e8585101a0b7c5f485110152114c145847903621b2c364833d0cd70d8c1c2859b1646149c1f28581171516160dc894080d70344441802b00d620a415980bf05d2303408b406b80d603442d08882847308e43a1406b81a2013c441802b06d22efc3f980bf11b20ba406688bd088e1184275833b0672055c1258c0d11aa30dc0e888eb010a2404018806b0251012606888830b0a20a42a288cf009204de41482ef00560acc09b404985de00ac159889f0f62313c178833902ca05740b7824d0fe6012439186cb0d920b5c3c5877b0ec219ac32383d30a551d866068b23116206c448e458581a2233c06888830b0a019423e85a111622f4c24d81ac8df715fc62545a1952a303446a4137944e04da032c28f01a2220c44f886f117a0e545ee880d0d961b24293863700ca23540e88901152e174a032c57f0bb608e455d8b230c8616540d9836700c91616068888305c235240b4c2e10fb623542ed857f071605a445042518b0a16e2068c251128603421d5c0b107550f76196808284a30944068802b0d860cb405b895b0dfe03340de88a902e6180414583dd103a24f417784c515de2bac36583970d4e01fc52a43dd819a09bc35984c515aa0cfe170833a84a30344128884305d20cfa128c251067f1bec36180b7115e1d8458388ac84a30bbc12880b7103909464ad81270de602dc43b88af115a2f742ee8c571001088e3ed88c2837f2fdc4e241ad81423002068c223067e09440158223037e2304361832d035a339c068890c835b22dc0158223037e230406686c3065a34543f68a3f05ae210c174890d04de06b460e43ab9932292a0dfc4b11846232c43e8c29119a17740df8c57100d0cfe111833f04a3094424f86ad0d650cfe1ee822300560cfc2d0832d010612c461187ad112e22e4412866b189e20240b281b907561fba19fc02b067e1686196802b010616843b18b1702e6269445a882105ae02c44e288428ec720441968083121a1d8a408c2ef10221f643c8c2d7147d1686196808302ca168468a8763989e20822d0c81f116a0bbc5a7433f896202d419f8165096230a422985a0867f02d4196808318520cfa1eec2230f220e541ee8763132e21fa3b1c8790056033405a8763110221ec13785211a2224343f082e9147e0b5c42147918d860cb40648127072e127c063894487bb088c1ca83dd0ec61e444af8997865a2ff461b87db13e207440a88a3f18920b5c5b7495f91721fbc46187bb947e0b5c58c88428f2304344f888b91a2a230a362c453129d06fe05081be87bb00ac3b183dd0bb615fc05a86c50f76257c3c88d3d05c224323c8c7910fd1257e066826e8f771fac3c8c597015228a2362c5db118a22ec1c5852111410f7605a802b0f2205942ed857f019a1eec688826f0c0e0f745a781c10d8a16ea3ddc10d0056176c06688b5071609bc2bf88a10b721b1453c4791918a345445d476389621d060508d448b43253c3f8433f989e209a064c49f019232b41cb4251893e2f02064c49f089e2f9406483d909ba0cfa111c2510056033405b822310ee22ac454826f02e61684627881c8b43181c01580cd04de02dc1ee833b0382074417088ad055a15fc2ed8a23015616541cf80e284a319a4111c02b065a02dc3d28887115622bc111881d13ba0bbc178880117ba210c4af89e9189e09444cb4223816e22bc361832d035a088a20ec0b10d92353c15142318b1a33ca0d3c50914dd05a636285b881ab11cc2d086a880cb03543b1402b82d200ac11888b1034e20a417780a712121b0c19680650966029c2298475119e0a6407a81570ada15ac19e824b083a23646aa85d70be20f5c2bf8a88883b2fa44bb880c846305a4361832d0462019425c80a708a6242423a8299121615b407a4299805e1b520dfc1bf051508c601581690d860cb403284bf173a33bc61188af1156088e05a88ac834f00ac361832d02d2069c4588d4b096626da0d3c02b02d2) (ReplayFast.packedGroup 6 0xf441e980b1088e11f4175833102de2b746828111033a02444c68bcd03561a82000c02b02ca00640b9816f02ba0ba447982e900d6107416581ed002e09fc0008211041e30d40d2850107de0a840678468802f1c2c108800d041d002615d82e10056033400482b30ae616240478505027232740a08555055a02ac06e801700c60c14119822b0a0a023c2aa8c9d156200ac109423d90e21d8c4364213811e2fac1af869b0892185c29883e907a904e6066802b05c2149c00482b30ae61624282808f065e0aec10986bb0d7a1afc22e87b3183e0f940898119027208f401a83048427331c282808f04120aec17082e90426044c08c8139006a00e4182823d827214140478beb08d21bf4112876d0e6d084e1b889a90556084c11e808505a108f6312823c8427084c1f64589803224fc16b87f5007a1fca2b9c2b307ba20a2023c047046616c2112c047046619cc33783a50851006635d8a350cd5002600485270576245400c834104a60894282808f022604e438f87330dfa2faa004c009068110764378867083a21c2297c06b127d0fb64638acd117901ae15d82d700d61fd43f5840d0fe50e4667c82ef935e22f2040c2ef08ba24fa004c0090a4e08941298255057600ac0408b4d13623272040c2ef05c21174166808105de0a2202dcbdf0fe50026293822504a6095401582ed00b6002422380b11562121423080e3012229fa004c2ef00122d3464e87130efe14c46218b2a85df0b5c3fa87f1191e1fca16ac6c511750026170845d05d2191c38982cd0efe03dc29783ed0011084e0fe86de835706ac150400986e20b8422e864705960b54174800905de084a1b8c8bf1192236c39688dc85df02441b8421385c2117432382cb03da0ba438987830e3e0b5410482ef0e0e09042c481b104260fac1f7846118361a6c0d781c5053617841c880e3075a1c52004c1ed0e2608243b2860f047a00240458091186a15ca02dc2ed0a4e08941298255005613dc279805b15ba2d34612405b89ee117417082e900b5117635d88c911b619a446e405b8e261c7c28084f309ee0824170864705aa0b2c3b2860f047a1174004c1ed0412033406f80e500b6084c0d8800914ba1c540d9839b0482162446e807311a116261468b7101b21ba436f445d812211744c682ef0b121a823b1cc8f10dd1b1664788bc8cd71aec59287f485ab219c438886505aa21b2323c2bb05ae01ac3fa87f105aa1faa2b9cd1d0425149e01580cd0a4e2f74294c80f007a2032293c527044a0d02293c2f3000b0d0448a80190a0a023c072811908d2018400283ef17b11076432840d8dd226ba1f6c4f311d10d260b483ed12a50bce1a48a5e85df09fc5e689b510de21c443282ef10d90ba63d887b30f5233f417487a685df1b9c174c6bb135d0b5637689ae858b1fdc3ed8808837f0a040fa82bc816f00b403e406b90720b5c3f44049853a0a7c0e381c514b9010e0fc86430c2d00ae05b802b0086231c0b9806b009202dc02188c7004e1b0c49c81bf135622f44a08283081906fe05b8043118e009c17082e910861e443f98d151a91012605b8043118e009c024849d117a34543dd87f28087010c0248027095e03fa09bc1bf095e17ec4df81370c52069a0dfc4af0d4e16340d388e0826f114c47040ff8c0606f40508bc8816b0b5449c4043816e233c021880d0b0a009a021c0b5016e012401384af0056010c41482ef189e0bc4365815702ca236428d87f3086e15ca021c0b7016a012401384af0056010c19d81650d8a1fca021c0b7008502d601380b7016a161440640b5804e012425786c512720cb410482df016e00ac0138939016a0acc4148049095e0aec3c887f302ca2dac19e824d128206c4141845308ea11dc27581a706c6183c2cd80ff132215fc46a40ff913e1ec443788bd0d96149c29487130e3e1ccc07f811500721d9205ac0b700560acc4148043804e012425782e10fb62b5446a83990afe02d446c84370c120f141b18c510b35009e05b88b1004e010c05b88b1016e04dc015804f144e014c3f94137816e02fc46c804905de0bcc4144043816e22c401380b7116202fc46c8049119e00ac162847d094619ac3c588290566289c3f9841d101a04dc0dc82dd1086010c0df88d507261e744f58c96837f00ac15980b7113e1ec44f4833b168a05bc0df441d80560acc05f80b7113e1ec44378c4f067209340ae816f033a1c4c3c686c9083a0f4c22486470afe1a8413f8bcd131a1d8a3c5c66b0092128c23e80b71162233c015899111aa15fc0278a270fe629dc421878b174a20323c5c04f016e227c3d8886f00560ce4126833b083a0674279844906691d8e1ba89bc8cd702dc17082ef15aa20a2162c0b7009e22f4223802b113e1ec44378beb0fe6269416b82dd108620341748339049a094c365833b168a149c0ce87130e6603f422382c1058a07e44c68b64866b118c068c6a10502263205bc0490e9e02dc0248c73066a2aac068866b05111d861bd83e28cd7229c04f866a866b01243058c6f00921d3c19a80b7114e22a458c884305ae19ae68a87e68b4310dc3ab819886930b5c16a87d6866b2aac024431b927222c211cc0a91521034605b88a880bb23f4457404981a2017441482ef009200ac1598239101a00ac5138bc30fe508e6068805d10520bbc024802b056608e423e83351162))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32344218529007623645f4825502ba035c112800d917a0364223828b001a06c40f8820e844b05f429b8a43044a18dc5a886dd0d6e325c28984350aed08963378673082a15dc2bc84eb094611a41d2888280771fcc646817d007608ac06c85130a1604941458c970582194421e8277044a23c201dc5370076290a115c22b0a6a14ec02b8835087a264c264823d0c12006432887930802325a182c4f50d990bce64787f085df17b464942e98dda2b4a160cc970ffe1adc04b419d868e0c9a004c02500460122002c005000200240ce82c105d224343f542e993e21fbc3748aab12b61f8420987ec85cb0c7415542c1991e1fc43f48d5d17c21fac58b8c60833b00240028c8f0fe200043ec819d05e21f5c5ee827f8542210a0cec0090fd2067410887ea801300140008009134a2434647827f05822de213fc27f134a000464786e90d6212ec37482dd194e256c17282f110121ff4209880685cb2334440841311a509fe00089a5121a09fc5bc8c8f05830bc4462427f97c21ba436288bb12b62aac45b874710f1002613f89a505ae0b744218001088e0a8440a879b103200243fb42a1816209f414f427f800a00044d282d705ba210c4868c8f04fe067440f880313fe22ea13fcb79118a27fc410419d97c200160d5819d000908960f0807c834b18b42fd868e833b00043f982d71086243446382dd101a1ec4437889f191a0694223800980020cec19c8b4502de09340ce873300120af4160869d01fa13cc19a41a58fe622f429b8a4300760bc446c403b8dda00ea002c0010fe620a416b82dd1086203413e8a4b0002210c48688c7005620a44ff8cf911b209f43f9832d117a14dc00282250d4a1ae435b8c970a26069439a817d0486173c1cb88f709310016000890d118e00ac67c800505dd06ae4d287f2807705f4483803b0a16325c35b81aa847b1824478422b96ae13242ba42258a6e0d2c3288247064e05f40a681a5192e1154664421387fe15da108c001121906ae36e865107c606962898b588273203412a8cf8825f21145ee880e80c3018438a41118c162bf2040c209048101ae03582ac807f13e408940058d6e1ae446c88bd0fe600fc64b400185c200ac0008005108a0b9417382e3010100fe37685370866144c37185770cae05f201dc17d0a26241a002c03b05c20014000884305ce0b9435b86b908b60cb406687db191a0aac15681c1015602140978ad50732069401e8c8f122a04e4144828b022206c40dc81db03b206f416f86b3018a0f8c2628057073610c41e48059007e0fe40948157175a13dc2a780e3143202442048714822300ac11e88c50f5e226c0b98110834b0e640e0845b11aa131c45e88c718d2022c14581db03b206f44bf88cf1576220a09cc08b14322dc2097c2e1000a00ec15682ab005604bc09c87db00d6235445e8447034a2fac06c828a834b06c40de8c63119d01ae374806b0d5d04e61708ad5000904be3ed812f191e1ba45558be111a622ec4ad888108262332097c5450556323435b86b9192e236467c843315aa22f42238beb01b21fcc145851302fa076c0eb85770dae0fda088c34101c6037c030808b01221c3c3a1828b0e1607d40d881bd05021f1457f88ca800b000442182e310520b8c088882102e620642b982e5191e209c44c800482230b8c3748c8f12b61abc41388230c161d1c40b40b78fb6234a04bc6ed0dc21b7c29d893080770004170884305ca0b9c171803b0056020641588dd0556116c0668081119205cc27b854f0aaa105404b88bf088e31a4230808b06c60a2c3ed81db03b20e6435983c90989025e46484f711461ecc196847d13aa22143a487130efe14c4595808b0651020601588dd010222fc2238beb0fea20ac46e87db1556235c442859919b5021e60688d0810300ac5288c5f0de6236c01589230c021d1c468406b80fe01aa031cc8f104d00ee000884305c60b8401d808100760ab40558063012e2b5404380cd007a06e448a828b0fd6314c3f4409780760ab4031832d15aa021c16f8a32810f0ab43ed8087018a336c35481bd0b220f8431089e481030b8417282e300c60f7440c882102e613dc2a7851b0dc21b9c1a0882704aa00163fb8005012d018e20686e90dc2146c03182ad0d5e01fc155806b83b60a2a031c6e9103e1abc5fe860b104a295c40b403b905200ec3f9808f0a0a011e5588d48807720a419680cd0076231c0b984f70a9e146c37086e50e021a0c340865311aa116c56a82ad117a131c1cc80ab088e1214230838b06c60f14441403b905200ac22d80cd15aa22f401d866505560ab40e680ab0fb6273c28d86e50cbe1884589403b8a8a33e446c86e10dbe2afc32b86510a7605f464b80570866144c01f857b0992006641a80b6801b05bc0ce871b001208440068016801307e40fa898d0691000617080010812227c0048c9f111d002601588a30d7610344458009198e1f8a004c2d718f10006004816500020bca006c50107de1182000c009066605cc0b7815d02ca0aec170802b000202040318019060a08ac11984470422083c339866f001a0fac01d87190e361c943b48225008e2ec44be83a10a5a033c2404019803204bc3cb406385c2006429740178422083c006803a80030024198833305c20bac00080b108fa0bac0b9816f02ba00ac56e8d0515321c8c1ae877b0a5a) (ReplayFast.packedGroup 6 0x7444e640638002294444c88a880c30a6c511400d80a600340318061026e13fc44c8001100205cc6398a2f0ff904de44c87d680c3000409b800100c220040fd8804826f1f9c0fd87ea80c700340318c8f1015018e006813b02ba05bc03181730d8600040cc8c8f115e1ebc436889b119a0d04129824d0d662fc4389871f093e12d43c68cd9146222ec44084170a3a2ffc09b8221011a192c2c08cce833300046478943115d05be303860b0c0217d4413886d11362334440813707ad057602982f2827700040fe86af0c0e057204bc8a9093e22d2006c053101a1fcc006806182ca02da006c097119e203402987f3105223640068b4f05c20b8c42186bb00c2235432986e5024f146c51840619052014c4068097119e00343f984ff169e0b8c42181650682093412987b1113e2fc438e876705c21c3c12588d910de00042d7857f024e04dc09d80b117fe038c046806082771aec46c88bd17a61aa409d816f0dca19442c8416f8a361b442a8841508561a4c1f2861b0c6904ee46c86e10dbe146c29e86510aa20a4c64b41378afe05941a0824d04a6176c591807b171216540d983a714ba038a093c86f0f62175c30485950b2e220c1b681b30e15003646c87f31052000445886c3065a03344638cf9024e04dc46a865311e2003409d8395086e12bc4e5819900ae069c35b83468277194c4ef8a810ba61e8c3518be303390036329853716a22e1c0068c96826f1fcc09386c319f2231c46c800111620cb406685af026e220c21b84af02760e642d0896f078a142423881df154d04ee29b82e9170e069a09bc5af0002231c1cd839700f604ec02d82e3187e04da093c001118e049c46c816f0be2182442188d511060e5c09d838b0d7601ec09b83aa827722c445e8bd309361fe209bc001118e049c361816510de227c3d882e105d60bb41c88ca1038a23e401280e2812f014c3f9880d02ca025c05bc2550681025e0de81651052000445888d90bfa025c27f8b4f05c20b8c421854f0a3632dc11880b70dca090433d82d10b5a04241c04097800222c40de88d90bfa08c405b86c3118e33e404b40b78d46261a04bc001116204dc09d88d50bfa025c17080b682770dac4c18394816f220c0008829116216bc1cb8211117a016e1c583aa80a702dc000805b0276014c403880103f620140b98c8f10160a3c054828b0362318c19d82e1058902de09d805b041e31cc6478053042605cc054828b03622264466888106762c8c17080b68427323c0fd800102ba095419c82e1044602a45dd828a841f04ec647805b0276000419688af1976083c4fc88a8841f22bc17882e100d701ac155413b80b60004458893901520a2c22981bd119e083c35186b90d6e325c28a813b0afe23543ed81d10db228ac0d1420f8202000445886a90afa04ec28885150a1a047c46383e312d205cc31080c7067614fc4cf413b919e06c451e847880b704ec02d820f0fee2264031420f827624341718a771085016e09d882902e6016c42182e31219016e08686bb05ae0cfc02d413b8276000453b8843041e20740fd8820841f083c4028c8f13fe2312107c001041e07ec400420f80021ba447e89ff02b904ee41488c70276210c13e82e30002049c14f413b8002231c45885110276055c107421189362f2a107c2d7047105be13e82e3053d025e36f8abf012e194413b89a30f2504ee53b88430276210c0008c8f02ba05bc0fd882113fe20120fdc6e9148905be000832d103a32ec530415d83fa22bc52288c4827720a4097c2e30675049e45880ab016222f45e9849b12f5021e0e68323056100161c7852c800300ac002800111ba0334137832d024e021c4684127800a00ac00088dd019a09bc02f88850e8e236a043c95b037a24f402986ff051612943fa808b124222fa000c02b000a04ec002802b11ba05bc45f815d11b604bc41581271556235c4428087000a00ac0ae88db00020cec19c816504aa1fd45e1880e825f0014000802b05420bc4097416f800a00ac46e84a517de24f4611888511a2303446b415d8056001446e802b000a19a409dc211119100ee1b485df1762165434d894a800b0334002803d007504e621d89da81af2b2c441404797d6111c51588bc800b00ec437889f0f6215cc002808f02ca00042828047063a1ffc421805908c61a7c22482bd023205640fd8468807700140b280010675003621986530be20fdc371868f1036084a002c0cd000a00f401d80050ae60004015845b065a03343f987b1113e269416b82dd108614a40068701118e19940b984f70a9e146c19e855504a6093420a813b01160a2c0d881bd041e233c45e8c1b088e148c1b48cf0801b033400285730fe6269416b884300560b74294886f113e1ec401d8001065a151467c813917d205740b780d7044a220c006853704b908960b482250a0231f2112c86f113e1ec41ef88cf04b223542ee89550cdd00ee00280cd007a00ec0028573000200ac22d80cd0fe61ec444f88c7134a05cc27b82d705ba210c294854f17d2146c46c833d0aaa092c129824d082a04ec045828b036206f44678c1b06d2083c1b18883098e182455c83990789083e6468a430096115c0638cb50112133408d811d003104ee0b484630d3e0afc09d8ad880770014066803d000a15cc000802b08b603343f987b1113e21bc4d282d705ba)) (q (ReplayFast.packedGroup 6 0x18c4076426f81362ab20fdc0bb1351074e0e981fb115a09bc42b8001064f237c3e7426f83f622b419386eb11ae02fc13788c2864f074c143828918221aba137c1d305122e3c0e988df065a33740fd88ad03a60a1c14487cf00fe0ab415782e103b61acc5d089ab10fe12a445c41fb9272074e0e988c304de22b439c81fb066909be0e988c3017e282c35887cf04de00043f782db10ad02fe37486f70de6235c42b80bf11a509be0e988c3097e12943e78cc71171074e2a281d3115a0cbc16d87ef09f22934469826f064e21fc5d087cf095a22e42238c6911ce0cfe0458909119509be3598bef0806175c1374327898212a459087ce84df122c43f41d3867e1fbc639887f03a61f3c5db88d3149a09bc1938856867f003416d833591ae00ac42b432f90ae00ac46b80010f9e0cbc199c8cb09ee2884647887f11a60cc61b485df17690cbe00089270f9d0cae05480a3115a00043e743298dd61b82193c02b00d6235a192c7cf064700f403542ff8bbe165217ec58b140d0bee2ef82f38012216a178c1f906550ba622b80bd09290b161ac835103220c2a160c2bf057a03e439342b18c0a266a153c259052712e46a384b917dd09762258b370b29096652688ae84a312e46a34241800201ac45988bf12b2237211ec66f0cee18f421088a4822f148c24340b5844a020c3de4009801223f442c4009995e002405a8117044a213c3de828905ba032208bccaf044a02d442787bd013e032611087dc816b03240048ce3195e02d441686c1022d032667088590dce08943de8caf19c608f43ee8221109e059c27f894319aa032211ecba5001108e62908adc819324cc0648850845b0b5c3ee4009844a1ef40048ce3195e334411287bd044213fc0b3884f1266045e09b8850801300246578939109e08846654009905a1fec1168caf19c608943de86c110a2204c17c827d10b21e7c425884704de1d3c424811719ea0af409286c90d9600242d985b703f22c2c1d9422d90b20b7c6718caf0472213c66a89430152212442a828b03622c8c42b85ed0bc608b4428423990b20b7c11588510dce027c194422d93560b8469e87db10ad08ae657806719c50896112884f08a60894427890b113a21544a385d70972029c23b8363146e1672112c92714422154424809b044a282c6708a2914390896424836910a613dc6068857184612b451288508443023c2828469162a331c110885a84471d543b5422190a2059c48b851b0a0a15540478221015603741d38d5e844321442228555019a124c254884908420e9c42c826f01c9084e21d869684231484243420f85fa246415f41e38c7209420efc2ab151e1ffa0d3c08f17fd068601588b300021f520bec4ad1279049617d82bd045a1b2208fc3d907c218d208ec0b9131502ce241847f01661e6208dcae3160e0704633406f897231cc36a4019810a03b2006c0a900322d6c054828b003200342d1845302350036054828b0032047c63980a905160a2400c8bb9024a0dec646800d08a6040423a85a500ae12741e084af077601bc0e881d703c601f408e896904220a9c1f18989041d01be15781e9010a01ba092c0a90516006408fc4d1070a0fcc00681de823711e43c48a530d5100662298a3f023e14542868511015205f408083e312d21adc08d80c70d52078c31086e5003211bc1c28bef024905f628a850d0f120f8a092c0a9147e047c28a850d0a222ee436a810107c625a464686b7018e015c354839903c61d5c38086210db9006619280a908a61ffc23c8477003204940638969023e0a22092c0a90512145428683e308a61adc35486210a220c9429f86dd01520a2c0d8811b05c22ee4361811f12d202ec26581a7024a338c42a8c6310ad049601e82dd00d61edc17887d0803302a422984790a2a14341f186b70d52188428884771772003424e84b50a7e1b74380843b147e049400c411b8d6e3082006c0a917720a24646828b05ba046c090817902fa114c0d8847508f20d8c4b48101001a031c0d084cb00ee01c41df837b03d20a9c0e881e3041e08444c483e284231ae4274420f8e022a820f1c53f09ca0f84481400d896a323c01e81e3001a1f043e587b70f9a2bcc3e841e39092216450d885483bf04a404282ad055e1ffc0eb81d900f9069e64784ca833b06f42fe81ea833310642128d5282df0bb45b1415d85d6093419c406b80d6161400640b78d5a2f92035c06b011625dc006406b816e003400086c3019a2f74421815d103a2e943f3816502de01ac4b18b4f02ca0b845aa416f82ca000464788af17c21d3c45482ff10ed057600082e304fa057452588a682bb0b8c000815d121a258a0aec47d00021ac4528890d012d02de00680010b0a22c2031c36d00460ec202ec0a114e5014e1718b4e801b0574006805300ba018c63989f10dd22c5c4a180b70dce1b0c469888118d633da09bcc73093e113c0d6406380a6057402e81fb162e1abc639895b11fa018c05bc137016e20145db87fc826f04dc3f540638bae0174006815d00a627c41eb8c0f119901760ae86c3000220040318001001a057402e80530fce0594066806b8d5e1ac430584c5067e01aa02ec00110020574361805d00c71b9c4b18899115d0176000815d10020004031805c82bb014c00088b1001a0cb449c82df03c626a4042878708a6080c31389508277) (ReplayFast.packedGroup 6 0x97e135825e88cf0da4233869b05fd004e00988c68b9309a416c83508b8f280410e442985be24e2111c3e706ee088c21445b784fa1a820c8c19119f50b1616982c48b4312ac2d045b38942351a2d8c02903d516be05d809b130a1904318830f14d603b22d2c4c112e50fe61fc83f5079d168e1c786de872f0cb40fec8a512b5025e60684f48027004c3e5892500261f2c0d881bd1182025c0fe852f10f60e0c50e88a883fb06f44608cc5012f025c47e88c4812f32bc0fe85a480770d8c5df4013812e22a40008853007623044b3801312b624241a2891e8027025c454800110a6259c16c880519461fac0de89f5000e18045cb88c90f52219c4478821149a231466380128077025c454800110a6328c3f5803b0e9e331c45a403b91520004429887b149a00ec46240979286230404b85a310a602841458a4d0362318c462409789ea250c460845b093e12d404b887b072a0f4c20685a3127202844298caf068a0b4c14585df0992001c0d888210b2e02c42be83968b4b00ac464439790420e5c0e0840d0b46302c45245a3819a00ac19188c88b430e4c1744599871e1b72160c3d7073108de0df82c080771ea444788670075018622d80ab0b3208dc25c84b5096222ec3e888810162018441385d70c020f4c466857f0716280a030c0ab046e22ec0588827065a1abc6718bb9118a02ac11b88bb00c210922ccc8af015608dc27a88bb065a1ac46718061195d08de24f85e30d5a2512030cc730a4202ac440838b0d960b844a182ad119a0184413407786a608dc0a3807700ad16460508780854f236415387d08b1f0d741ee85aa8b17149409a854e883b1bd4355841c8b131274248400b8c1210ec00545518d3e118a2a4c5df06d229ec15a453d85a6210a11dc5af047514c62d78936816f2bdc05b452f987602da17ec2fd016d04ee09d80b685df0bbc05b452b93da02da294caf5016d149e67280b68a2716bc3b94507986e02da27acc23016d13ce31180b689a316bc62242b7856e02da264c7db016d11fe54e80b68347068c05b4383870602da237cabd016d11764dc80b688ab2bbc05b44318cc202da212c9f1016d107e2d78c38883b2c3c05b4419966202da209c549016d104662480b6881b2ff405b4403990a02da1f7cb11016d092612480b6839f073c05b43ed8b9602da1c9c393016d0fae32a80b687d3197405b43e58cb202da1efc64f016d07460e880b687bb17a405b43d78be202da1eac5eb016d0f4e2fa80b687a317dc05b43c18be602da1dfc5ef016d0eee2d78a92876316bc32f43a18baa02da1ccc5d3016d0e5e2e880b68723173405b438f8ca602da1b8c5c9016d0db62e380b686d7163c05b435d8b1602da1a6c5af07310d2e2d78662868f16bc306433f8b5e0e5a199c5e7016d0cae2f680b6864b253405b42b589ee239a13cc6290d1d08d613a85fd0d31074e37786e0833709cc185416b88de11c407a411186a60d6413c830a817f12e435a40b791aa02fc05b88570056235c08888ad00021f3c60488c312120cca05fc0b710ae00ac46b8111115a00043e78c091186022c63480b710ae02fc01588d7022222b400087cf1812230c66b87ef046a1b9c4698c05144221fa05fc8d5017e044614980b710ae00ac46b832511a902fe45688d5016e215c01588d700021f3c60488c3066622b405b8857017e1fbc1958908817f20fc05b885711aa00ac46b80010f9e302446180bf11a613dc0e9882502da271c517824b10fe06f45bb40bf816e215c46a802b191e235a05bc11102d6235c05b8c0911a902de0b588d7022202dc05f82db0fde230c27f819b11aa2e5c2608c830bae21fc456848b067e31a20cdc16b11ae320446a416b816e02fc169883f03a6209417c819b0222235437b8a0a822302fc3e7811111ae074c41282d3107e0be405b816b033726ac461416b817e0b6c3f780b70f9e331c456873911a9044605f80b711aa0b6c3f7811111861bc45228cc71159044605b80bf0336234c16d87ef176e21fc66388ad11aa043e25a8c80816f066c46980bf05b61fbc45c80b711ae23543758bab046a256408887cf115a2e8443f40b7917202fc16c88090336234c169883f03a6209413e82db0fde21ac3d682f9068e330415e8125057e1b2c36481f901f6146c15a88d509fe225c3d680b7115a1d3c43f855502d6043c5a440b7816e178a1a3c89710d61eb4009c2f904fa255c15f80f901f614ac15e81bf024a1ddc3bd877f03f21c443b88723006e141c12b841f07e2004c10a43278a0a122a11aca0f117102fe1a3819b11a6235405f88c3050e06c449c88ad0bca287443f419b949a235205fc23511aa0c9c05f82e1112e21ac3d6819b11ae2e5c1eb89390c1622b401d887e8337066c47e88d2846b235419380bf05c20cb466e86eb0dee235c461819b979e26ac5db819b1171077618b889082c7058c08c40bf868e24e4456823511be1f3c05f834d112207740c187ef118623545908111182e21fa05fc8df0f9e24e4456823506a202fc1d484110fde2354461832d19ba2c845db819b8e9e21fa05fc35111be24e44568235134a0144026819b017e23521a4c0f9057d08d649c8235068f259c4654235915a0d4c5e788d50a0a0cb405f8cdd0dd6230c46b806711721d3c198887e842f085c11a8202866b0d641a983111121074e0e988d4865f))) (q (q (ReplayFast.packedGroup 6 0x2c41cb8cd3194229b40e281c70d550e5e65187f511fa236c35884b10e26025c5db87d4834f025c3ea800110ba20ac38788d119461fd438888dd072e32ac0d38ba111091c46468895b11b91c3e38783690e222374389c9230d5d1c46415870f06d2221446e81a7812e1f54000885d1946229402f874f0fea069c45f470f8e1e1fd404b8bbf0fa91c3e04b87d50002328c42e47058c1210dc1e746ff839e267223fc1d101c211fa04bc09711b907fe1eb81d10825025e49288df03fe249c51088851166234404b885d05b629343fa88db066314141984097836207fc4938a21110a22cc468809711fa287446d41ff924e029c229806f11b9026605d809903fe040402b46d1897e24f2013c8b112b6009a2d3c1bd0bfa18ec13b86d087e7169c1f9868e85530b4c41b40c58622031415446f3924e1f1a2ccc5350b3116c641a85b100ad14b60c185390025012602c8048885f15d41fa8012804f22c4379802685e3182c25d86b4804f22c44558027100222bc21788b30a5a20dc206857f0bb218f46318d0b14822cbc2ca82f10cda06d412b839d07ce1f94111452d915e22c437f884f115627d40d88c63081910be37f884f116214b441b82d3085d14b645886ff109e2e5c3058027100222c437f884f172e175c45588af0f4a218c43b852d084219b433b82270496095c2068c630afe18e40d9859506ce09744538a0f0f8e2edc3f382db111909762bf825d18ca2522296c6ff109e22c42fb88a7190212fc3e386c3115e22ac0138801081a00f463181b1036a06cc296881d14722d72296c87707161e9443180b1090a112c385877916be14b46a046ff916200ac45986ff115622c4457802710021ac425f896d15e621da35ec3231161085e1a88353112226640a286bd0592085c4fa4701805e026c58146f991220d5a37bc30f032e0cd2378c0fb0d0109861a88353030622420eec187111a07741a9423f837207441eb826d03c9087e0c1819704c21cec1a8421b843e086c0368149047d009e01388ed109d009e37886f7115e22c45d286af0fce1be401386ff86461f1a37cc8b117f6182c43b46f791621bce5268c8f109e1bc601588b28ddb03a41ac46e98306065c02b46d9886e0f3236bc43d002509c62f88270847f08fc02b45f58c1217d2368c1eb005218ea349c6990da61a4a362c8350d2d1b0625d84a507290f7e05386d48657139c2a04097910a2344195832d0846221446888db097e025c6a388b2812f123404b432b8bde0cac4598607128d0cae1b4809709ee356204bc0970e8a1fd204bc32b11b6301425f809686570da42f784f9181a0cac3598461095a283213cc3df04f116262278588804f009c4588963046d01ae015825500d6203a355c38b084229f424380230a461a7638585e6846f12fc35840d381a608da12ec0d304b91a0e0698b1a8d03034c477404981a6012233ac0d3129519ce06988f286c3034c1b0466b81a61caa334c0d3166d05c606981708cc7034c5a442f781a60bda330c0d316a5197e06989528cbb034c382465981a62c9a32ac0d30ee1194e06987128c9f034c391464b81a61c7a311c0d30e39179e069870e8bab034c53245d381a62972279c0d30e29102e06988fa881313cc0e88a2b0729101e0de897081e718fc127867481a7034c44f40c1894600bc0ca80f306ae030444844058872065c00943ad894e2762069c40b0d5e17543118873113e0eb432786af01a61f0c44f85e71286176c44940d38812101c2e9862310e6192c44583ad0f86121c20283b301a62d2a327c40b113d0eb62e9862310e6227c2048407080a12e405389470bae0eb444a854a8c9704dc44f4647893e13d2312c3c10d65188e639889e8ba7188c44f85ed0bd2174a311c89f0c4312c4358460d837a08c2302c50907c516261c985888bf715d403c85708bef129435845f5886e1a622a2c4bd032a15ea20ec6eb083908f62ee823c885f1bac623416f856605ba191c0cd0645069621781a485631bd415844c38a8a130a266c5450999131e2a284c6833f15140cf45178a8a145a265c545099513162a284c48af31514380443f8a8a10fa221c545088515062a285408a7f151429f40138af2004a2bbc577002515d62ba80128ae315c4009457b8af6004a0c9c1930025065e0cb80128303060400941838306004a299c5330025142e28580128adb15b400945098a12004a2b4c569002506560ca80128abf157c009449b8936004a253c4a70025128e2518012897b12f4009455d8aba004a2b5c56b002515962b28012886b10d4009443d887a004a2b0c561002510e621c8012886f10dc009455b8ab6004a2acc559002514e629c80128ac7158c009453b8a76004a29ac535002514de29b8012886710cc009450f8a1e004a216c42d002517ce37680128a23144400941898312004a2abc557002517c637c80128acf159c00945ef8de6004a259c4b3002512fe25f80128bdb1bdc00945eb8de2004a252c4a5002512c62588012831f063c00945e98dd2004a257c4af002512ee25d80128bcf179c2eac5d5110d179e1e98409080e178c4458487015602c428388188bab175400984f716d9179627b854a8bc31bac4cd440b881610142eb86070cda226a2eac89f0dd21bdc2e9c8a30056212a2e8ccbb115d173e2aa854f00d231922e6c2b719fe100a2e5c4310821) (ReplayFast.packedGroup 6 0x1e46318357066a236418782db087a0112021c00d008e073406c80e111ba0704020800b0fa604ec45e81391086010c4b381a7119e2b8c46c4043827622f4131804b00b223744a088b10f6221bc16c82db101a1fcc047850502b2074c467893511062fac5df81690d3e1a6c1b281250086197a0e9cae311b230342478882836f176c193413b928222c4223813b05b62fac3f9413b928222c409d828481b3038446e8047001a010400580d9117a14840db894118aa22c20dbc7d3117a0d340e081d903b606f44678abb110606dc5dc8a310fe506de263897e81b3038446e81391086003413180590082011c0e087b110de03640d881b9037a20344678ad50afe0b8457f8b290d961b242cd851f0c8a190c2f3865f06e61c2a06cc26300962b5417080d90d96236428d848f067e16fa09cc00d060e2b52070c00d06262b540eb81d3009600345ae8093008e073418980e10082070445e807f0a7e15bc0db88d915ca1bbc038819d119e047c55d81391105075e0068047039a21820e9c00d00820c4c0498047039a2d740e0800b0fa6075c57286ef0612074c1d480710d4a1ae43f9819d192e233c0ef88bd00fe331c55d88b111061e0409c41df801a0c4c56a41d791b206de006804116ba01fc60a8909119d03862f580e0834717c4070c6e906ad03661708313160e237203cc5f101b1011e0068041008e06c40de88cf0afe2c8c2cb88830bae01e206ccc6311b1011e005828b128222c43e9804701b1031666388bc801b002c3e9885b000222c4050828b0372002c3e9885b000222c449c802b11ba003402081bd08a60b7c4d48951010a14c43c3409381262244188800b0fa62b3c45e80c503ae0384458828b0277331c06c409380161f4c42d80011162024c070c1d71281024e070825f10b600ac46e800b0fa60b9400081fb1161010600580410fa6216c00088b1127200ac46e81d105ca00342c282de8083021c0208882810f07441e8807985560c441878891151901061cd8409119e01e44a081d1055606c41cd8409119e01042ef81d105c20c4c46e8a2b0b2e15f455281a280f3002c3e988b1008201e4045808f0fe61234534407986d2177c232404191b208fc46c81d10a0e01fc515804110b600ac46e813b03be0e52020c8bd03a20f5c070883503ca06f426482e108fe07fc187831300e201d40358289068a1a644d5863507fe1782005c08711b2002c0e883d7036d002e04388d9043a220c30481b7039a010403c809908fa0d3404985af10b600ac46e8ca5040e20d402b843b001602ec5be86930559087604388d90132024c4678a1711fd081e2d7885b005623740fdc00d085106de2d7885b00562374488863a82f3182416a40938b5e216c01585a711b9021e02085af10b600ac46e863b005202ec15682e10176203412a809b01da055c19e40798b5e216c01581fb11b901061c385af10b600ac46e80bb03f6021c31d899502f200a4135806d008201e404e845312d2042c1ec83e10d72138c103892f037607ac2cf821c80f3026423e85af10b600ac46e83870c76064c01484c31a4901060dc85af10b600ac46e81fb0c760e1c03c80410176021c0bc87f3032600a44b288b10132111c421847d11fe0744135899504121ec443781eb081e180c46c88cf0afe1c440498c630d420a040db4041813211f447f81d1069a09ac01483c7079a34fc1c281db00810e1e2d7885b0056237405d863b0052262a195cc6512750b5601784bd0db10abe38580930815030e07d80f90cbd026616a80c30a0e0abc156809b039a34cc255833f1a66129c0618457013202242df814d09ce0cac4d4810a85ab23fc49281db05aa287c45e4385870a21041c3404187b60fec02085c68e3b027407542d58e3a21e449388b7117a0b544a388a70a9212fc2f486b48e3b16bc428802b117d1c663f480670fe9134626887f48e2b258448788828e270274458471192da31a445e46f78326060402b4439832610e400946ab84a609342f3457b895e10dc2bd45e187b210cc2bb81550a8516a625e8ac888030b4c4b342a98552213a116c40105a608b2200cbc710590e5e1ae85a8850700bc25b80f4835b13245c28ae2834f09d40d385f106a1069e2f886f68203328c3ec40b78782178203ec6f5016d011603e86990802011204bc0a1148e11e4257838480d701ac04b87d5034e00044598939065a0e5c0d881bd0506234422988dd18e622140d6849f072a1aac3c88b230202132420681d116de1042355c1a711ba01ac04b87d5000222cc1cb8c73110a06f446889390506316c2124397812e1f540d38001128222ca0d3c85d19461fd442e80970faa1aac46e88a50bee0e5c0d3802684c70c3c55482628d571aac46d88dd195623f2387c1d114551aae04b87d5176e221446e80970faa31cc3a788b3034f331c45f406b812e1f540d388b30d5601ac42e8ca30fea23744528cab18e62edc442406b812e1f542b9870f034e22cc41588710f66237409b88bf01620a84422879117ba1fd4407815d02de0d04125806b04a6236c325860701be038c046801f179a2b0a150c2e305411c3e0d388b3012e1f5438787f50152328c42e81730a22237425889288e1f1aac04b87d502ca059c42e85ed11b91aae46e81a7116620ac04b87d510e21ecc4ac840d0d621c4c47e86af117e12c446d85d70716)) (q (ReplayFast.packedGroup 6 0x87e0d0884e80fb087c03e421b843601f2104c2090ba10ad62e4807c823f082408f405d80ba01f2153cd1f00f906360c6807c84db15bc03e426984122ba209fc13f00f909664ba807c848f0824319422b841218d210bc26900f9080e1048202840b0824102421184120b7a0dcc26d00f906de0dc807c83370b7403e411785b201f205fc2d3058a066c10b406391da01f2030c247076100f646c803d10b20e1c19187d11442018412888ae80c300f41c3885906461f44510883b00c600f41c385e91176220403088cd10b20c8c49387d080c700f442c838706461f444d38a0f12b61ac444088bb119a12fc030c447056900f603087d11442018c08b803d00c21f441968ca30fe222040db88cd02fa02fa08bc03d00c21f4419684f5095a02fe11588ba80c700f40308ca30fe214143e889a7141e22044ad88bb00aa2332030c03d019a328c3f8839d00c2256c4664061807a033465187f1073a023c28280610bee2ac445d4061807a328c3f88061182e2202030c03d019a328c3f8839d183100f612c803d104e018465187f080c304dc45d8c731102018408684250716018c65582110bd9018e09b88bb18e6220408684250716018431084870422146c05f403d84b204dc45d8061065a21b43d782a719c6236c4ad862118e61abc485840d007a233444085d70fa20e2c6508a6d038e0714031870b022e179a153cca30fe2096409b88bb054e32f421fc5ed0c410fd62ba83f508810e761ce88d888772f7403e439d8fa2023c00088590bda13dc6638b1508d222ec34d83630e9e220450a88cd037a01cc2c781c119b20e941ce85bc817f02fc46d43a38cda195432f8785074629f43264219843201f2161c6f1058510a617189ac881f0654138c27100f9102e329876e881300ac3de437d837a0df21f9c62d07e5101e0508d2300f90f662c2807c86031ef41ec83010fa200ac3ea86e718f50f663de84ff07b21f042038c030fa1101e0158c8f0fa90f663e384ff17de12a43e48447037a0ca6516846286030c0463987c086032fec3de42278cee089c3364143886e0ca209ac525060204cc48c81350285096e058898d04b50ebe116828887530be4367438791b600ac004438591a200ac42a437b886e15121b9c0010f9906463e48001114d027625a860b14ce00bc1bd83cd088602740c8434f89ee21da0ddc1bb00f901d634b83f7087e01d40268d12868b0d1452687d0868b019c3e4874f0f8215243e6845b037a019c3e4874f13f61f043e885c508a90cd611287bc86531bdc009431184fa0be415e430f8c320e42184c3af174d0c1e1ae83dd07210bbe0b6834084bb263432541e38e0e19820e4c1d3039103ce3f687f301e617b4178840d0fc2043e3108c0d0fcd03ce3f687f30fbe1e5c177893916e60c1c3fa86eb172e043c641840d12b2175c3f087b50afe318c3f4859508420e2c0d9836701e6078c536825c860f0c1c17082f9035a1f62183cb0713560f4c2f187e885df1fb43f385490fc235743058a21172e1ed45cd87f485cb15fc1b4836f0cd502be1c58949090e112c057865e85ab126c49642b189aa134c2a542818a3e1b1a119c16102ea192a117c233045d09ae15f81bf0de1097e4a18854847f095c4e9421d8c7a0e343ae89bb0cde01a43298301160d081e006882883ff06540f341fb839e2a1a0f3c09b0b5102b60af83010159077e1698216829f139c0a7853e83bb113c24d84748167319405940ad815a2464292814283b7029c14141d7817a03ba0e9c73f0bcd008e011869c834f02ac320413b8be20d4c09d835080ef01dc1a8413b8306099a09cc5f10be9038624d8c2c81271aec2f985a280fb203403e80e101261bac09c409381c204ec0498423034e01f409d816709fe20340708093101e202c51789330ffa1d3c40141cd896a1892070c0e1101623f440640e181c21ff4406860b0d5e2032070c0e10ff6199409d807d101a07344038549100225642068d37101e074c426888d176e1f5a0e9c07d027603843fd8bb716e507364ad880c81c3038403e413b901a04ec2f686b1101a04ec2f6895b100e203425288030962200425d87fd027601f4509808b011e2dcc14441a796e62ea209dc07d027303843fd40d98c7219ba05fc31306521b8c35b83b1048a0aaa03ec07d0f6d024e06c880c80fb203403e80930c0e182c300880b0ffa201c05f880f027217a42a488011a42318a05fc07d101a024c30088070afe182c30386ad0bae02fc09d88011a9a165209dc4bf1a8d02fe405863d0ffa34dc2568549100231743634093901a024c03e81a7039a1fec0e98801017e178c09d41d383a6203c2c984f703ae202c15886f51a9a2b5c512880283af152457187fd038200bc66281e683a71bac09c41cd834e2034049802b101e04e43738947101620042a48a210ff9069e493880682771bd43758d37101d01f6406807d100e16941c1840708a901f6406807d0a5e1ff203ec80d070620041e980930a92202c177880f005601f43fd4093901a12fc35a85e90bda024a09cc95b100e269c3fe890b1002323c358880b0a9212fa070c80d00560c8c40740d98dce1bd4049c80f00561fea03cc2db03b9011e058844c808b00dc01a827d01a5010e17082f90a7a0d3a020c2bf09b21a82006c0410126003402381cd01b21ba402181b1037207640ed81bd119e) (ReplayFast.packedGroup 6 0x1f4c11887d0898321bc118886c80ef0aac03b82ac83df10cc0f74323811e059c08c429d85c60a72104c20911610b5e16b80f284130824015806b06461bca104c02b00d60cb445584c1116208c44578209004e17a42618cdf10ed130e458802b00d60c8c51087c68983130409f87c6898300ac35e806a89532694079444b8be601aa1d1c53700d5058e13a85f1084901e6035807901e613fc2d7882304fa1eac43488cf046208dc6418a0f172e233443e88ab116e175c21084470d42112c2a5866d0c221184113852306ca0e8a07ec12501fa0afa069c27d008a058c0694219822e085c10c44a58d3e046415e803503ea07c42e9449d8b4222f2225c44b01f6147426d400b908613044b684470b6e002c414448f82ce023c5df836301ca170466c440b881610aa246c4a30a66004a241c5ab05160d8c0458ba688ff1434079411185a60442232c259042e280410c44638a12143c1f1442d8ae210b41f14457903a207c66387b888ab0b4c1a9409384620e74035885b05c20b8c0498842889b08c4221c6650be20e7467c443b83ea07e434041dd828e01fc0ee80ca88531bdc2538aae884b06541ac40c3857a0afc0f880c2883f06ec42443ef832221421cec02b10b502a605480f2871b255c290843e86ff0e2c39442f1889e12741bf423780361304640417d8b3201aa08dc4f71915006e118803d02fa006c08d806a83130624079411b8056033419a82371442046a10ec20b0a4a2b7a08dc0670a921c5435985d707a61e842bf811b14822c1c117821d102d05f600d845b046201ac0be84c1095a12fc01e83830b9a18f45e282f0870721f445b84210a421792178c5c50e290ba62f682f082fb2884035802b044a05f411b4029805230c20bec4f5067e01ac1748231007a08c42e28881180e21e200dc06b005608c400d84c1097212b425f8877115e213c69484210a42152c27f813d9a3603ca00dc06b0056089400d85ed1216009a04ec2310079006e118813d02fa00f4035802b0706027435a801b0c0221520bec027027b08c4211817d027a210a0bec06b005605f46588231084616bc27a8ccd103905f61188423013b08c4035803d0706006c1c18231007a301c2e2809d02fa0d6e3a7887c813b0e0c118834d013a21e200dc57f0bb216542e285d90afe18f41b1835b073a2b8c00d8c070b1616e43638b07050219b43a8838d0a8e1d64417439d89d613fc23d80a5814a03ca1c3c51101e5063e0c780f2846f17b411b42138bda17da079c0f30fe504ee3048212822317c4088813a86f7165c2ca81b503661c0a0ebc4a70136075a194c51d09d90c1e2f8837a856f090c6894293846217a425d84b10d820ada11cc41f0d6503ce07987dd00561fd419187b505260c1c3f680f30fba08e401587f506461ed43f3832914421f82194c2310a921fc211cc0f30fba00ac3fa83230f6a043e2f4823681e703cc2f6840d060e1fb407985ed05e21f842f6810e81e70cb418382310fe203cc11c87e10fda15243f38309845a24e211cc60b061210940e687d90fce1d3c5cb8a210fea08e43da430984621fc4305839b1aba2e5c60387f4860f0c1c184830f8bda256a184c30f06121f9a187c3070c022e5c0de82310bc6341c268830b86ba100c192841d061e0fba184c3070c022e5c3fa82310fe206f422d84f70e32019c0be874f1aba1ed42108a2f0b8a0adc2c7838906c60c22183c2310fe21f7401587f506461ed40be86d114421f841ca842100fa095433b85dd18660c1a172cc65185e120c09987988387070c0d740fd81fa1ccc32542d9806207a2088c30b032e044211cc2390fd108c6647866500d600ac5268008843f1f1c27b8a2483771f04000887683431c2c17b418d9a2607a2064c5fd046102d62388c3c80fb018c1ec80b5004e0b6403e809f031a032419a418d87b202d40138001031a04fc47e87d0831b0b6404f818d07b202d4013800105b2026c3da418d80fa0f6405a802700020b6404f808b034206341728a0f0b4a0ca20d0c0010a92068460c87c08343283c35884c1065106360b684f700021f3435884c1145e21f205ac3d900fa04fc0dd81a1070e018c10f80b503190e1e09f83d90376068403e87c7066a0d143ea41bb827e1bac16c808b07b201f40c6819b03760c8c05a884e83771f1c17287cd18d231d40dd43859026207400087b8865313dc634887918061fa2064c00101910c0600486f500790b1616288aa85cb0c043da42df86ea0b920ddc7c1191e152401e413f836e249205ac19b019101f605a85e90c4202d42f486b100fa06ec19a80b50bd2009c16f819b094a04fa0ddc0b50bd2009c11b82df033600043da8505070a129425d87c90f82111c02a87cd03760ca21c2c5e90d610b7e03e80b50bd218843588027094a12ec25f8287036206ec16283730512022c16f43738002002450e884885bf1f2450987c0858b0dcc42a413f8002214466387dc80fb02d42f4811700fa04fa05ac063016a0b1419a86b117ce129425887dd10a20b766638026858b188435884bf034102d605a843b108502d616282d9011617bc2f6838710ba089419a80b510262f9c3ee82dd0a0a331c42884a505be24f41c242df88ce046c20c884885bb17b4050821e816b17b414780b5085209f442e83350bde0e1c5258b0710a2129427a42d9836e0a2a162c02b00d5)))) (q (q (q (ReplayFast.packedGroup 6 0x18a418c80b5017202f409184b30a32028c14441238e3a146405180f503c20a1205ec3ff07c218a418c80b5009e02e43428687064a08c4091801307fe0e7444183a3017a351c45e80ef0e5e1362091c3ff0966129c26c851902460a2c0f080ed0156220c64388bc864b058c16d815b0966146212cc317062a015a05cc3190c5202d41f083ff017217c413a81630d2e15940adc2db02a71c7428c40b9889a0c6431480b5009e02e42b2874109a6136205ecd470a32028a05cc0b90c3a08c434b8835017a155c1ce85a2817b004c0a9815a816b08c43048181029a02f405a41818c1210dc2f8895c816b12f401785a9016a1c120a6c0830fa502e60c080b8817b06042b680b98ad61b12027c31907ae013c05e85f10896159c2b68083081202e401785a9016a096205cc083081200a405c40bd829a18741f083d706320ffc0aa83250d1615ac21e8565086e02e41ac82db0e82146205cc0830812026c07780b9017a015c1ca81cf07310c961eb82310d2e09d41ce415587ae168c2cf855902aa1b120a6c3ff02fa013c1ff822b03720f5c11881b703ca073c1ce86e904e1013e0de83ff0c5205f418c8325029a17c404183e30a12136402789250f7905361eb81e5039e0d740be869703d615ac21e843706ae015c0a8814d006225ac575417d88960a1c0be83e2864b0ffc13a88350d1207ac29d826c83d708c41ce40318d2e07ac21e8030863b15142cc431984620032136c2870b45096621b83bf079d03a63048553045609b4074825885ff22f466384c285f7210c45e8c9109850a1e288850d07c5097e1f583ed1385097627e803906ce0fc2092c2f9024a0c440df8b8103f21c1c5c6425b87ae2812116c00910b508961c782c08443113c24d83a3092507f6255834c814b12cc052838708e902be284898080d30c742cf4009801201a426c8bef0e81002603484d9096a127c25c84b1072a21443de80af001202c40e88812801302bc004806909b212c425a8849084212e43de849f072a07f41e981d11026020c3368cd90c6e02a41cc83af0382246a0fec06909b212d442482fb04bd0746118840d03a213242118535082102be03484d9093e214425a8849001212c425c87bd108e1e7c0fe825f0bba10842bf85950cda0d9c31c838b0bba29b463280ae83fb01a426c84b5109200242ee84b10842089a0afc23103a2172a048c49502a61502039c36b07ca168c1d083a3072901a6034807307ba0d7404881bd0905033e2238799090902460398069081a0a4c27a407380d2103442a83350012211c3cf807306d20bfc5d8869b0ce901ce067807310aa01f4004833500d208b44248221174613dc1e081fd0462211c3cf84f5083221442238c6908c202441b7815f10260a2c28381d1015610c41cc8389077212040f4851d049606c432c415f888e16dc2c1825a80e72154034815f109201cc110c4bb09e907f642a8069066a027c0af88490c4a088425d415f86620022067c28900d20cd4067885508060c9404f82210525033e144828703620cd403484f5013e01cc25d837280e7088419a4069866a01cc0348221095101a6034874f10a2111c19a807300d20e6c03e80090f3e13dc110822d14c6118404881fd02be0ca428e80cf139d07f6428844714c6022c27b846106de2a2a0afc65d0baa07e431c861681a3027c1d740738b4e01a6034807303fa01cc22d80d102bd01862d180610b41057e11284c5127903460398069001221242ee833500fa211c3cf8601037a08f4143842109ee088433b822d0496093c12b81eb0cda28bc00f863902be0ed41d9864b0cc6117c2da80d080e701cc424423d914a17da034c84900d201ce606885480d308c44ad8423066a01f41128009108e1e7c4ad88a50c7a2c1c59781410c0206f42d3884900e6177411e81c10cda16ec034824f0632161c12e45a789762fba181c835060516962a2859e8a2f10dc2bd86090ae2052c263883514ea1d82108cb3f0d0104360868210833f04340cf4129821a145a085c10d021503ce09480f2825b04b4079412b825603ca0cdc19b01e5142e28580f282f705ec0794121824203ca091c12301e5062e0c580f2830b06140794187830e03ca16dc2db01e5027e04f80f28147028c07945158a2a03ca082c10501e5040e08180f288471b0c21145418d8615021a5c6c30695150e361854280d71b9403545a38dba01aa2d0c6e100d5167e36f806a8b331b8c035453b8a7601aa2c2c5eb00d515be2f4806a87cb0f9403545478cb601aa18fc31f00d50c86190806a862f0c5c0354315862a01aa1f4c3e900d50c36186806a86270c4c03545458cae01aa29bc65100d50e3e1c7806a8a6b1b4c03545338db601aa18ec31d00d514c6377806a8a431bac03545118d7201aa286c6b700d513b635d806a815f3464057443985660a82110c00104410c8e27c8322853b09f414e430b87ba0c2a0a1c4bd0285025e2298096848300ac12042778d7e241210cc1b7043104ee13b813a827309d409c4333897a10e213cc33304f1139e2fe860c89c70f5c37f421b9036086a087c2310c55006e087801a855308c45fa422984120aa205bc0b7003506a611481a8810715cc04144db9906006a26cc209109d0df6301837c8107020c42d44d38462035a1a4c88304622202173c2e7069113463d882310f5d131e29a806a8987) (ReplayFast.packedGroup 6 0x50c1a440ef80aa22f206bc8bd088e00440c480a30b52220c1ca80ef0582015427585770866035c1c7826c8583146c29d855d106a25240ecc38f07ae1a5a077c0f501de02ac643838f05820764492404f845a004412a801b117a20a4223804f0a0a0154441802f0632079c0ab86f7138e0cf442182e109da0c742eb89c900d50c76444863700d50c6601784bd0a36079c0ab856106820cf414b848907120f341e385d70df60f42027c44700361ec433280110312028c2d4888303c20da42458bb109d61404027884304fa287435081b506c1013e16b804e84bf097c11642d587460eb20c9c1930dad09be21b826f0be90b1609f87d284bf04fc26c800100fa1f4a0bcc55b063e151c2cc4143886e05e41a6814304be0c0a15bc4af015e0f8c3b0850f08f50aae2b78cf8828701440a140738a1a01ca14fc32100ad0a76276831f0b4909c61898aa90dd109be0018570828714ec0a1425d8b0a1882109c2590b41084613a80bc8413029c0ed84b301d503c629985768023004446740dd803e037203bc31300ed02ee0cb8c1280f309cc12c40118022215407882db00f2136c3e6843f046223345db8c7310f901e6008885505a620f416d8231119a22ac10480bb0f9a08dc43e82110706148403c4211895a283c27a85c50a41082600888550426006c45b8cc70f9903c6008885511be1f3449c82891156027c05d8213198e22da05dc231119a2edc5f5887d088e1d3c45b401184e2233c11888cd04aa004405d80f10f9a05942b9834081e3233c008801b02da08c446684ff145e288443e40bb802202ec45b8099119e08c4466802b065a1f3416289590ade2edc1ad40bb919e09c411888cd04aa004407880bb0f9a07460b28340825b15bc31040f1919e09c411888cd04aa004405d87cd02ca0cf4170805f09920ab4155887d0bba02ac0e0837e8177233c1388231119a0954008801b02da1c5c19e4011865a0044162825d04e202ec467809d18e6095443e8d450962127c210839519360742073c479012e040c1fe812c817700443e6857310460cb4162825d05120b5c41e827d05c6233c09b8a4b116d0046196825d0022114c03788ce802309c4196825d0f560824467801b0c5e027451080bb09ee20f443e882304fa0b8c210883b057e152c45b84d7057a289455881f503f200441b2821081770a2c05d88ff01e20764073826e84e301f4467425d814602a41624185871e01aa091c259050e048a073c0e7030a17e2121c41704b907ee37882be83cb0e8c2d041e1807a233c2ef8882838f0e3c2cf415386ba0e5c12383e50a1a04ae1c880470729048e1c785310b3d043e189858506ad02d608182cc80d307ec318404f820604aa024c0010411011e1d185a280830e8c16a4003809e0ffc118866510de1ec422680b5021e325c154860f0c3a186430f88cf0246012402080691052011c44185a30ab6155c1d188bd02a60e1c0aa8d470bb615fc261807b1942170c0e281c7000619220a9c2311162146407482d701462dfc0774047846211341ff80b5192e18640918041086e054c023859882a70c8418140478a760c0a020c84302a610dc11880b50552233c024885b02460ffc64b86190c3a11343d8804f0cca00343048155060620a434b857f00a214ec13e82e3053a092c2db814300820a7c0e38337098603a4023867282a708c405a82a9119e043c024885b02460ffc64b86190c3a183c22687b110de220c00681551052176c2bf8b2304fa0b8c2ca81b3036a01041b38680809306e40918231016a0aa4467810f089a0ffc13a8111017a210c28c804912720d0c0f041238462048a05ac231016a048e1ce81b9017102d627084dd089a02d42d140498462054c441886f0be2013c332800d04ea048c4148357098609f4170825900f601220f0c5f10ab60c7437440b98172048e2f883ff04ea02f40918519064a18a4302412387c2048a05cc1530be20ffc11880b9004e14243d882a9119e220c64b800d021e24e42bf85db0c1e20a4169884305f209f40df80410cd2165205cc0b503c217c413a80b883c3054c11881e11a86233a0f0c4eb0462233c245888282a70f5c0a941b9816a06020a9c1b90be202d41ff8275030202f428c83e102a6249401841b98be202d405083d704ea06046a285650d2d02d630c83ff0cf608c464b8509004e02d40748619024502d61188319105219ec1ff8619192e1424013850b09be138426e804f016a1f4c091c153124902d61188111108609f430c8c970cfa19fc33d8cc7117a02d42a2838f0dd2068c24682e1053e0cfc68b40e984621994261800110b5013e02786790cfe0ffc30c815303ca091418c8231192e138405a8d13071d02d61188619192e19e433f815303ca09141a5836d1209013e118844307fe02d4074804f0246103a027c3ff016a08c4027839d0b32137464b404f87fe02d4074804f0372048e493822a809f048c02783ff016a054c18c82b703c9054e0de822b036d048e07480b507fe17f4115813e81d302d418c83ff046205342f8827502461ba42b586970bfa03a411582430569048e0c082750be209c411580b98bfa06f401840b586320ffc11883e10c3a186c05c814d0be209d405e8519016a11ac35440bd831e0b6c1ac40b5863218a405a8740817318a41ff8319016a0f8405c81890ad2054a05cc3ff07c2)) (q (ReplayFast.packedGroup 6 0x3d407685e70e2a002c055873f0afe06a4152401784fa0b8c15e81f5057e0da408d8bb1036a082c3848161138d004e1168059000a00440098207002e01bc0548c7304aa2bcc3e0881702e60a2c19e81b105c2318c264406f84aa13641c285490376017c19c82e1013e305426440178026081c00280110146288400b84d90a92205c1458cc50a4d004e116805904aa0044002828f002601bc05287d3029a27e2052c0a918e60a2416b8843051e27fc2b98af30f8101be00980a900b20044116800511be0b5c42182e3002e2fa40ab8af30506220a00bc0a908a601ba009c22d00b20954008800509b2000405287d30f2a15240dd874f00be064454f827b06720d044fe821f04660b84421836f0e36004c0f68016814b004426c822d00b2095400280a311be0b5c42182e304fa02943d88549138e220c0ab817502c200bc15e80f501da07c40fa87150156179c00582a50e7e15fc0e540a580222884514827d05c6095450e834f0f42217c4e38c6302ea13d415e871503e207e460d844706de0b9202ec6390cd1016e0998523139d0166116804f00020f6426c40538002136410381b701ae0acc029805d1085011e093806a805315f4354401b905208c4413401389da0b5c1654005800a161400880cb003600a42cc804700b6029445e8cc7116202ec2578059007a004c3748547015e050c64b40af8a22142422c80ae802716142cc863706ae10bc2ba80130496142420a8c97027e176433840bb800a161410388bd016203342cc80bb03061ba40cb875f07d209142a2834705b102ee2c2835704ea09cc01e80bb0a1e15dc5fc85a10d4a27ba05dc8830b3218dc22085770a12325c570813e814b016c02380cd0052004400280cb003600342c285a10d4a14442868c97014a22c403988830946124c248805900fe0e4c60a803c814b126c28780da80e7023c2828a1080b700a40028585031e0b6c1a9405984ea09ba023c02900220014065801b040e16143e9819506a61be402388bd05b602944218059116212cc05381db085e15d4057815a80b3111c28285b70afe04fc2d08511192e10bc25e805b08c1011e0ca835704ea27dc253852d01820fd2014c011000a032c00d82070f6221bc2c282e1061a0c5c12c8843112201640cb827d0052011c45e80b1017602f408b8cc711620a940e0810f0a1e181430780c300e612bc2024073910601cc2bf85db1855043e2bb8435012d042e15e82bf03e206a407c81d2808f033402c88430036003410387b110de161405d810f022e0154458849b0082101419f804680ab09f40478505057a07e436680c28053001412c81970022032c00d85850fa60ccc4418055117a00a425988b1088e0da45eb810b0009043e2c280bc80ab004400280cb003609642c2833311060c542538429032617ec045803d09d6119c389401b865a08f404e82e904ba08c42c2810f0b321684286840d003608ec2ec83b106ae01440c7805505ba229c193887880ab05543e387c10a0a0152087c32d047a161418b8259112202ec087818902f1043e08782e904ba16143e387c1181a1032087c197097e00a2085c585062e224405e40cb800a14ec44880cb04e2043a065c00502d6066c0e883a30a76076445e81dd198e22c426382bb02160334065897883bb001429d88910b0a063c16d835483b316140ef884283a314ec2c286f90abe1ac20cdc16b019a14ec1d180cb000a224426380110b0a0c3412c80bb02f2062405e810b198e25e445841898b0a09740138cc705b505e62c288bd013a0974174840d017a009c43c85d9064d05ae29d80050b0a05ac37c81950abe1ac43e9416b800a0e8c29d825911221614008816b0fa6130c12e82e90f8e1f042ef8327017905ae0cb8011112210940f38029096612fc45888bd1106111c1b484610a0a0b6a0aac7c9032a1be20a1c50f085904fe28683e50b3d041e170830d04fd039e05580b1044222f2023c49b01b6143c2848c970a1a0f9402340db874608840ee8574814b0c3422a40938a1a325a02dc3691105013e03e82c4800b013c002812d040d001609f80a5009e08b4147812d0fa60534002847d0482050c67c4005851e0294027822d027e04b40a687d302860aac116804f027e0044052812d0fa60a3c0a688bd028600f40738005095e182421b805b069a024c1e282e31086036c34785f50a6e20d415b87610a7611b423881070f1d036e25780da80b710dc0ec805b049634344214093886e182425787d302ca22f4058834d079a007c04940db8006145a049c4370c120cdc06d824b011617d434b8619056d016e2768437071e076414e81550b4627cc2bd4005825a22f4147814d0f6221bc3e98883072a016c058809305da0e2c650807b038a121424384d50009016e05882a30382016c11240e7845a013c052812d0fa60a3c0a680e70542210a0a1c9ff04aa210c0e880e785ae0e1c054845301cd04fe09f807d040d04fe052804f045a0a3c09f81430fa6053406b81650676101c56d41438ade256209fc0a5009e08b403e87d301df22f421c84071085035e0cd80a9054d029602784b3027e029c46f845308ea11dc052829908c605ac08686f70ada05e2044c6a70111013e11684d90022013c00087d30ade103460c8c0d0375013e12f84d905aa013c00d800c809f0044027803d013a0aac06b850501de) (ReplayFast.packedGroup 6 0x18e463289590f9100ce16d80170a4221bc3d88207127222c427b8019108613b418680b4803317642bf827d176a0064631401785b6005c139889104b205ec1a9401f801614c400f802d90860c340ef401f84620044002800b0afe001c33284c3040e14c413a8017009a22c400f84ff02ce16dc26884c1005a220c2ed807b1646090c2ca81b306c61c3402d80330c6e2b1c02b83e10251015e0088665098213442ed807b04862c8c0d980330c6e08ac34a841519b100ce13e857f058e16ec14a81fa805b0014005853104ea005c0b38231001a18240198545031a00b412c805706ae051c0a28978809b13fc0b3866509a21304047807302d22e9c191830502b20d241ba8035006610ec02a86370c2e0bd432f401f809a143400f404d8462004400286650982001c2618207001614c413a801709fe059c13e84d1003e183c29b8033110601ec591824303660132019c2750a62182409d869704b200ca00fc2310022001433284c1000e130c103800b0a6209d400b857f09fe16dc5af80591162059c222800d09a2007c44185db00f62c8c121859503660d8c386805b00ba18dc5638c97099e137439081070b3101762ed827d0afe0b1c2dd85b903f60e7c14d80e280b7111423984790996022c23e811301f61c8200fc005001614c413a801702ce007c2c8822a803f182434886990a8a063400f83c3077a3104072405989fe059c0478073174e0c8c07280df06ea00d425282f509e5005e16d835106b2062c12c400780220014005801700b600f42ec857f0b5e0164003842100de14843d885491162237c053845305a62a2442184a10b6e22f455d85950cda0ac40e2805c80df10842ec857f017e210c13e806f0a92009c63186770cda1a8448581b3036a082c31c835f04861ec4161406f830e0b6c1a9807906b1001e441852109b61ac405f80270e2a001c22385b680b719942988349164630340d88c4d004d0166103881709b6152440e40178022005c01e8a3718c5005e005802f0b5e09d4298860900b2005c0c6817f0a8a1a44289800b0a6215142cc82750c120fdc3488005023e08ac29f850d1705016613a85310c12005c1ab405181560372026c59f05c207ea005c00b045900a61bd801385be2c52005c00b00b200140b68011002600a412a8039009a028c26c82ef067a2bcc17087c10ae613242bf85d917790136026825109b1013612a816d09f2013427a8527180a1c5440b82ef1712109c19e805b052e0bac067404d84aa05b42ec8c050f42217c17780d90cee109c20d833d111218fc026881706560262026c291009900e633281e1149e220a014c16d007a02742608349040e003427f8029098605345138b8914621d24097815d05c2146c42184ed030a15fc2ed8b230b2a01ec0d983a70ba6038a014c09d040e0d2426884c1007a00e426c80a711be114c08684ed051600a40d88b890b2e0e942cd403989fe05b41b48c0d014a245c60d83d7071e210c28d81b109da01ac190831f0b61004e005800502da016400880130072095402384d918e6081c3e982b305dd011e00087d300be0d0201cc39b02da00f404e84c109a2130c0748207001a020c27f82ef025e0934129884309da289c0b782e10bce192c01c838f008d00e63aa857f0072045408c80f7011a0b445e6870b03da06cc0e281ae807300dc01c820d06ee166a009c00b00b2004400984d9014e237c229810d17e613b41b1828b005206c42cd401380b2004c12a80050cca002c0b68a21040e15e44e3884309da0cf417085a10a3624ea026c57f0bb2318c2ca801983660b7c3504013805e002c02c8005007a182400984d912da029c46f81db125620cc086819f07f220d42768a8f0eae04a400c837104ed004e002801100b2027400584ff040e00f426884c1073605b404d80a5108613b4009804d071e1274223893b1712016c281851b00d60b8419e8b6b049a102a026c03d0c1200bc00c88350d1a20cc044896106c6289200cc09d001a00f4304802f03d2063400b83bb009a0144168819f0031004e02c800b000a05b426084d1013a081c27f80a5108600bc01e801309da0e3c0e384e302760a7a009c059001600140b684c109a2027410384ff014a210c276802f007a026c006806f04ca20d4009809f07760b44042887501d901be04e800d007a1824017801700dd02964e3827d05c60af4173824d04a607d415786aa8147116c60281ba813f05440a480ec81130f3c0fe83c880df13e4304802f001a06340288545060600ce2cc84150a99005e4e0818c802700bc30481e9106a04740a581490b41002e02c8005045a004c01e809d040e003400580e90986053426c8173025e210c16b845309da040c35482cd059e0c7c31382028017004400280590026028c00588df08a6005c0ed84b7024211d200bc059045a02741038011000a130426888df05ae210c171827d057a0afc07b80a3007a0d2400b820b16460f5c1c785b3072a08941c881c1011202ac1524017840e237c16b884305c609f415e81f503e20afc07b80a3067a055c0ba81610bce04c4591821507ae00cc079851508fe325c2958413072a073c2508aae801708b404e84c109a2081c05184d909ee237c16b884305c609f415e81f103f2005c1a4802f0016271c03788bd0e2a2c0a037ca2506de173a005c84304fa0b8c0ab817502c2))) (q (q (ReplayFast.packedGroup 6 0x32f445340339a4e13fc0ea834517d634140b3808f06461a6c22488e301ca00dc6368b3b09e607cc30b402f800a001c0088021005608b431e857f0bb2318c5ed8b2f003a19b452d875b0b2a095c10583e70c2e2c041744021805e116c0028007002200d43d8886f073600ac1168207007212bc02183d1127207fc16987d310860be459e8045037e008445e80b10066302c12b81cb042a1cf40da87068087001400380110c7a15fc2ec8c6317b619b42ca81b504ae088a01cc207005e00143d8886f005608b4016893905a6210c4ab8b990a36162445e402f806a22c428280050f6221bc015822d040e00bc01c83d103fe1f4c0478cc7117a128c1c9801510860b4c01082e10086224429c846f0a52021404082c8808700ac11682d305c2098402181570dd2158c0898201092203dc352826880431b2c364851b0c6e14a200ac08f0a0a001400882f901a6015402281b506ea008400a4039800a001c0088c6317b62c1c0d981b504ae078a017c2071162001400380350f6221bc033802d07a200bc24e87d2806b0014015822d00720ba401a4039800a00ac1168051006a001c002802b045a0b6c11b874f136600e40438101009a229c5cc80d0809b00ac6828ba301a202b44ab82f904fa012e28f80fc8073001c002863d00722f1445340398022001c2ec8b92806b00140158029045900b60028007002218f42bf85d918c62cbc472866f0cda0a0410e4007807a00b400380350462013445880390be2001413a83d7014203ac02580b90aca096a025c0a108a611e40f780968073012c008802d069215fc01c85db00f6001411884d1098200d400382070222210c13e82f9156616541b3826a80a30b6c49c404d805a0d2401c801100e6012a016c0350462013401688b0809b001c21b80350be200e40668231000a012c17f84a30a5a099c103826f0302146c08886370752210a025c007006a17c41084039806a08c43e98007032a08c401c8209116100e600380390692058c16d8231032a00441b4850503ae289445e4039860e06e409c403583d60012016c0070be2001421b8181027206e4257811f0c3215ec2b88761030603842a1401f84fa0be4188801f1701001e01e8011000a00b400384c3197a13fc0b3823109a2130401582f3040e00d4458893905a6210c17c8095008a06fc08c808d00721c342bf87210b6d00d60028011005a13fc00384c302ce1344260808f17d601cc1918b9f1a5e162c2a883050d3600dc01a842b0d061dac3b3870b0c4606cc0fb81c280731344260884304fa0492016c00500560bcc16d82310355004e16d84a8800f00f41188207000a08c401582f30072026c01688b11272004c22986d505a6001c6948b99108500b6118800500560bcc016801109fe00e404d84d10982019c24e834902360da423081b1036a1a7c14281250a7900e60028231007222c449c82d310862e644ab88bd0a3612844ec4039800a08c40088067181a22f438a8701110500b6002802b027a0bca00fc61304d5005e2888092801706dc10b8117056a0d641868259043601b403882190c3e1192002c00500c6002a003c4a10da90016003800b000a004400f803d002e00b401c852110de1ec410387d309fe059c5db888307a200bc458893903aa15544718a3105a6146c4218589117a02c4278852300660bd457c8581058e199c1bd4039881a21bc3d882070fa613fc0b38bb711060f4401788b1127207542aa8a3105a6146c4218589117a02c4278852300660b8417a859915f218dc2c082c6806709f408582a4805f2edc441816709fe023c5f589a1198e32742348445082a22f428d83630726117402883c8805b0014003801f007a005c005832d019a00bc15c874d006614843d8820709fe00b445880a708a6004c1ef888303c200e42508421047e093c2a588bd0a46193a019c0cd00160cb40028007003e00f401782b90e9a1dd43a58017081a02fc3d88207108600b413e88b1014e004c44181e10072108411f866d049e0bdc559864c805f005c008801f007a002c00380050066148443787b1040e13fc01688b1014e114c00983df1106078401c84a10842090c11f824f117a152c6328a29165900b6002800b000e00442a4802d1106210c24e802f09da0c3416982cd08fa111c042814f14c601ac04583e9065d00ce00b801f007a002c0038005081a02fc3d88207108600b445880a70026220c0f08039084219b411f824b0c6e00cc09f8357040a0924318403384fa0b8412c810b034e0a8a016c00504fa13fc00887b110de001c2a48883093a111c0ea85030efa02cc17a80c2802f002c00b852100530b6c0d5401f8016001c0028531071e0f5c13a869107ee047c143822b0246168c1b5804b170614fa00cc5af1039004e01783d112da0a0c419889100d1001e003800b000a004400f857f007a176401980190a4221bc3d887d300ae210c631859505a606cc009831a803300b401480770066013402b8c1900b200645db8816805300cc02685d90afe0b4c4218057183201645db8cd918c61e8420d81b30052165202ccbb710bd006660c85d90afe00645db8cd90f42106c1bd401989f2305c3d0801880af17642bf886f0f62081c13e8c63036606d4472823f03421c1c15f80f90c9501362ec87d30f7e1e5427f8c190f8210842a48243047e19b4113854b004e) (ReplayFast.packedGroup 6 0x14c004c0030459001e257805c800b0064001c00301220012001c00700060c4c156807f00d1001e00385af0005001e002804d00020014003833f00120044007801302ee130a009c013176e0272007c001000e0cfc00280090022004c3e08cbd10f100260028013000e0cb40078300800b0034001c02b000a00242c2804d00061f4c00b8009002a22f466380211161006e28484e8802b000401a80050b0a0e8c00a806100862e0a001c005001219940014017802e00260008005000e004c00d804d0fa6220c5db80090079006e00280070a4214c43e988d9176e220a00ac001000e0cfc352828b00fe1262004c03900a209d403a85451a25000e003803904ea019c0018cb30345000e298827500ce00241a180028013001c3768288800b00ac00a8009010e024442180051051002600a8007007a17c401a80390112014413a80310012000200bc091005100560158001002a171404e803d00360004003833f010e01440e0884305f60be4365851b181602ac24b84cd08a6126200ac007102e001c1a48007010e0014418401197ca113c24f85e3002200542728056800709d42c28259087a024c34b800301e1002e04080550089001e00382e90002001c0098017032a00b40058585003e009c1a68505117a111c25e85a9156a007200fc0070b0a065425e8013074615d4217803b0a31007601983ca802f001c00980210016161401387d3011e005c49088bc802f002c003858509460e8c202825903ca1a8c03d80168017002c0008207010e3334421400b800e00f4000807300a20604004c2450695001e00382370002001c017823100261d3c11c800918e600f431e8bc5114e1f2402f848e800f00ac003801300421f4c06288b0800f002c0198035000d002e005847d00260e6c04387b110de1f4c41488b11086023c0b384ff177e153c0b48063173e0c8c0ac83e7006e007c5b0801c8017028404140098a421aba002cccd0003002c00080090009000600080190ade1032004c00104620084005803d0a5e012c26c807d001209540b68046801700041e9802100da1abc359800b00b2002c00083d30d661abc290808d0462008401e804b001f016c1a284f903aa023c0b38beb177e2edc1918a310c2a00fc007801d0f4214943a987310c462cf437e405b90ee2edc3e3400b806a002a02cccff072210741ed861900b5002e00083d30015012e000804b081a15bc2f680188097008400984d900020f4c03680350129002e0358085076e1aca002c02100da01c401a80588003001442d8021000222c2002c0970016001201dc5850a22131c1998212801700d400589250fa5002e1ce807100da00d40258029004200ec458400580de01c4036803500960fec0328585001600144898099048d01961c783d7089601e421b806500ee05f204cc259027d01e604c806d071e112c03c8286813301b41c7844b0255025e01088b1012e216c000c00100561f4a04bc021116201b403880350052012c01583630fa6023c5d3406f806a01ba01cc039007900160a98004812b120c0024093846a0012048c30f00090236149800481130324002408788020012042c30b0009020e178800481030aa4002407b86fa001203cc3f3000901de13c800480e7139c002407187aa0012037c2fd000901b61ae800480d7163c002406992120012033c19d000901960d2800480bb03fc002405b91ea001202ccaeb0009015e06a800480ab0e0400240518aa60012026c95b0009012e2d58004803b00741bc40458b5a0012021c58d000900e62fe8004806b06f400240338c060012017c5ff000900b64c780048057249c00240219286001200ec59300090066015822c802b2a8c008c0910921001e4898262800b0014015822d00c600bc002802b045a001c00880150bda10342bf85d9003a2b8c5838b2f05c208bc0a081df1086318c5ed8ccd0366095c0e44015800e0014017802b045a008400a84db003200b421085c5081a0f4c683815f0f723364080402d800a004440b81ad05c226ac583864710f100660088007000a00bc00a8021026e0e5400c85df0842171433683d30c6e0e442be8bbc803300ac11684db0f8221e41c68cbd061100560178005005608b40108007002200542ef84210a9200b440e8019006613d428380c7098900ce00389bb000900b60088007002a15243d288630842177c002802b005a00cc3e3817109fe13bc27d80d112ae19dc336852504ae31b2019c02f000a00b427a8011000e00542a488df095a34a45cc8228805b004400380150a921e94431802c802b001c002802b045a00840088877069e005440b85af0f8206b45cd82e110f22c1c38740158022001c002802110be1e84017802b045a00b427a858b00661f045d18015108627d416982890362022c60d8a63060a01941ba8c6d167600d434d8616806b07cc0fb869c802b001c0028ba312ae09f400a82f9009500ce0338714805f001c0028011005e0084441866503c21ec4437802b045a081c49c802905a6210c17c827d057e0af40df8b75041e03ec0cc86691666082c2ce402f8022001c0108883116219940f083270022001c0108883116200141b4866503c200ac11682db172100860108033005e0732019c005004200ac11682e900420014015822d005e02dc0038035073613fc043874f00be115c09a80330f8e)) (q (ReplayFast.packedGroup 3 0x24008800100921f4c2b7804c800300440028001025a1f4a000c011000a04b40508001000e220c0018009000a004419f8041117a0e2c006886f0f62081c01a80e719422a7c14681c507560bb4171884305ae059407180250045000e0508003006a00e446c80730016114400880050a22131c00d800f051a004c084810c802700d401c88d900e6002c2288011000a144426381050035001e003801180060004004800f004201242618255002232a420f40118006008426c800900921f4c034808b14c6111c3a783ee801b000c006814c801f003c000804f00fa00240248207000a001c19f804101dd003e001807d009e) (ReplayFast.packedGroup 0 0x2b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h54 h58 h59 h60 h61 h62 h64 h73 h84 h90 h92 h122 h123
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u190 := (R (R u62 (R (R (R (R Z3180 u30 30) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u130 := (R Z3332 u209 209)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4008,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1064,(R u101 Z1941 101),(R u84 Z2688 84)⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z4110,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R u57 Z1253 57),(R (R Z2192 u44 44) u171 171),Z2890⟩,⟨(R u73 Z626 73),Z1572,(R u62 Z2346 62),(R Z3316 u126 126)⟩,⟨Z791,Z1755,(R u57 Z2493 57),Z3795⟩⟩,⟨⟨⟨Z152,Z4043,Z152,Z152⟩,(R u7 Z1132 7),Z2028,(R u101 Z2738 101)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),(R Z4127 u60 60),(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,(R (R Z1365 u59 59) u155 155),Z2253,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z694,Z1595,Z2388,Z3385⟩,⟨Z809,Z1824,Z2570,Z3915⟩⟩,⟨⟨⟨Z289,Z4061,Z289,Z289⟩,(R u71 Z1171 71),Z2060,Z2815⟩,⟨⟨Z526,Z4147,Z526,Z526⟩,(R (R (R Z1471 u30 30) u61 61) u157 157),Z2269,(R Z3155 u126 126)⟩,⟨(R u7 Z725 7),(R (R (R Z1632 u30 30) u64 64) u160 160),Z2432,Z3506⟩,⟨Z917,Z1859,(R (R Z2620 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4082,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1210,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2856⟩,⟨(R (R Z570 u44 44) u140 140),Z1553,(R u101 Z2310 101),(R Z3260 u123 123)⟩,⟨Z768,(R u37 (R u1 Z1678 1) 37),Z2470,Z3663⟩,⟨(R u84 Z1012 84),(R u101 Z1901 101),(R (R Z2669 u20 20) u60 60),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4012,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u37 (R u7 Z1973 7) 37),(R u84 Z2692 84)⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z4115,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R (R Z2196 u59 59) u171 171),Z2900⟩,⟨(R u73 Z644 73),Z1581,Z2356,Z3321⟩,⟨Z797,Z1765,(R u57 Z2506 57),Z3823⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4047 u60 60),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1141 7),Z2033,Z2780⟩,⟨⟨(R u90 Z485 90),Z4133,(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R Z1388 u89 89) u92 92),Z2257,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨Z700,Z1603,Z2401,Z3413⟩,⟨(R u1 Z823 1),Z1834,(R Z2589 u122 122),Z3925⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4067,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1177,(R u57 Z2070 57),Z2830⟩,⟨⟨Z538,Z4152,Z538,Z538⟩,(R Z1494 u89 89),Z2273,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z739 71),Z1647,Z2450,Z3582⟩,⟨(R Z938 u20 20),Z1867,Z2636,Z3952⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4091,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1219 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2866⟩,⟨Z583,Z1557,Z2325,Z3296⟩,⟨Z772,Z1726,Z2474,Z3690⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 Z1907 37),Z2675,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),(R u101 (R u71 Z1999 71) 101),(R u37 Z2712 37)⟩,⟨⟨Z455,Z4119,Z455,Z455⟩,Z1342,(R Z2217 u123 123),Z2907⟩,⟨Z663,Z1585,Z2368,Z3327⟩,⟨Z801,Z1791,(R (R Z2537 u81 81) u97 97),Z3866⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4053,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u7 Z1148 7),Z2050,Z2795⟩,⟨⟨Z503,(R Z4137 u60 60),Z503,Z503⟩,(R (R Z1393 u89 89) u123 123),Z2261,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u7 Z707 7),Z1612,Z2408,Z3441⟩,⟨Z864,(R (R Z1842 u44 44) u164 164),Z2600,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4071,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1191,(R u121 Z2096 121),Z2834⟩,⟨⟨Z549,Z4157,Z549,Z549⟩,(R Z1499 u89 89),(R u37 Z2278 37),Z3245⟩,⟨(R u71 Z748 71),(R Z1654 u92 92),(R (R Z2459 u64 64) u176 176),Z3613⟩,⟨(R u84 Z952 84),(R u37 Z1875 37),(R Z2644 u123 123),Z3956⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4101,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1223,Z2161,(R (R Z2882 u54 54) u184 184)⟩,⟨(R Z596 u92 92),Z1562,Z2333,Z3300⟩,⟨Z776,Z1730,Z2482,Z3701⟩,⟨Z1025,(R (R Z1931 u54 54) u166 166),(R u84 Z2680 84),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4039,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1123,Z2023,(R u101 Z2729 101)⟩,⟨⟨(R u73 Z467 73),Z4123,(R u73 Z467 73),(R u73 Z467 73)⟩,Z1349,(R Z2222 u123 123),Z2911⟩,⟨(R (R Z678 u30 30) u142 142),Z1590,(R Z2380 u126 126),Z3372⟩,⟨Z805,(R (R Z1817 u67 67) u97 97),(R (R Z2565 u58 58) u178 178),Z3901⟩⟩,⟨⟨⟨Z267,Z4057,Z267,Z267⟩,(R u71 Z1163 71),Z2055,Z2807⟩,⟨⟨(R u73 Z520 73),Z4142,(R u73 Z520 73),(R u73 Z520 73)⟩,(R (R (R Z1420 u20 20) u26 26) u60 60),Z2265,(R u121 Z3143 121)⟩,⟨(R u7 Z719 7),(R (R (R Z1628 u30 30) u64 64) u160 160),Z2415,Z3469⟩,⟨(R u90 (R u84 Z901 84) 90),Z1853,(R (R Z2615 u59 59) u179 179),Z3943⟩⟩,⟨⟨⟨Z334,Z4075,Z334,Z334⟩,Z1202,(R u121 (R u73 Z2109 73) 121),Z2843⟩,⟨⟨Z560,(R Z4162 u60 60),Z560,Z560⟩,(R u90 Z1537 90),(R u37 Z2294 37),Z3252⟩,⟨Z759,(R Z1658 u92 92),Z2463,Z3645⟩,⟨(R u84 Z999 84),(R u101 Z1891 101),Z2648,Z3963⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4106,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1228,(R Z2168 u122 122),Z2886⟩,⟨Z602,Z1566,Z2342,Z3310⟩,⟨Z785,Z1735,Z2486,Z3753⟩,⟨Z1032,(R u101 Z1936 101),Z2684,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4009,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R (R Z1072 u69 69) u81 81),Z1958,(R u84 Z2689 84)⟩,⟨⟨(R u73 (R u65 Z422 65) 73),(R Z4111 u60 60),(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R u90 Z1331 90),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2893⟩,⟨(R u73 Z631 73),Z1574,Z2347,Z3317⟩,⟨Z794,(R (R Z1760 u66 66) u97 97),(R u57 Z2497 57),Z3800⟩⟩,⟨⟨⟨Z156,Z4044,Z156,Z156⟩,(R u7 Z1135 7),Z2029,(R u101 Z2740 101)⟩,⟨⟨(R u90 Z478 90),Z4130,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R Z1366 u59 59) u155 155),Z2254,(R u121 Z2939 121)⟩,⟨Z697,Z1597,Z2389,Z3386⟩,⟨Z810,Z1825,Z2577,Z3918⟩⟩,⟨⟨⟨Z293,(R Z4062 u60 60),Z293,Z293⟩,(R u71 Z1172 71),Z2061,Z2817⟩,⟨⟨Z529,Z4148,Z529,Z529⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),Z2270,Z3211⟩,⟨(R Z728 u143 143),Z1635,Z2434,Z3545⟩,⟨Z928,Z1862,Z2627,Z3949⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4085,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1213 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2858⟩,⟨(R (R Z571 u44 44) u140 140),Z1554,(R u101 Z2311 101),(R Z3262 u123 123)⟩,⟨Z769,Z1712,Z2471,Z3665⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z2671 u20 20) u60 60),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1077,(R u37 (R u7 Z1974 7) 37),(R u84 Z2693 84)⟩,⟨⟨Z440,Z4116,Z440,Z440⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2200,Z2901⟩,⟨(R Z649 u69 69),Z1582,Z2359,Z3322⟩,⟨Z798,Z1773,(R u121 Z2516 121),Z3824⟩⟩,⟨⟨⟨Z185,Z4049,Z185,Z185⟩,(R u7 Z1143 7),Z2034,Z2783⟩,⟨⟨Z493,Z4134,Z493,Z493⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2258,Z3095⟩,⟨Z701,Z1605,Z2404,Z3417⟩,⟨(R u1 Z827 1),Z1837,(R Z2591 u122 122),Z3927⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4068,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,(R u57 Z2076 57),Z2831⟩,⟨⟨(R Z544 u67 67),Z4153,(R Z544 u67 67),(R Z544 u67 67)⟩,(R Z1495 u89 89),Z2274,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z740 71),Z1648,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3583⟩,⟨(R Z940 u20 20),Z1868,Z2639,Z3953⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4093,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1220 84),Z2144,Z2869⟩,⟨Z587,Z1558,Z2329,Z3297⟩,⟨Z773,Z1727,Z2476,Z3691⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 Z1909 37),(R u84 Z2677 84),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R u101 (R u71 Z2000 71) 101),(R u37 Z2716 37)⟩,⟨⟨Z458,Z4120,Z458,Z458⟩,Z1344,(R Z2219 u123 123),Z2908⟩,⟨(R (R Z675 u30 30) u142 142),Z1586,Z2370,Z3328⟩,⟨Z802,Z1799,Z2541,Z3868⟩⟩,⟨⟨⟨Z247,Z4054,Z247,Z247⟩,(R u7 Z1149 7),Z2051,(R Z2803 u126 126)⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,Z1400,Z2262,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u7 Z710 7),Z1614,Z2409,Z3443⟩,⟨Z871,(R (R Z1843 u44 44) u164 164),Z2601,Z3937⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4072,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1196,(R u121 (R u73 Z2100 73) 121),Z2837⟩,⟨⟨Z551,Z4158,Z551,Z551⟩,(R u90 Z1527 90),(R u37 Z2281 37),Z3246⟩,⟨(R u71 Z749 71),(R Z1655 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨Z961,(R u37 Z1885 37),(R Z2645 u123 123),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4103,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1225 84),(R Z2164 u122 122),(R (R (R Z2883 u54 54) u64 64) u184 184)⟩,⟨(R Z597 u92 92),Z1563,(R u62 Z2335 62),Z3307⟩,⟨Z777,Z1731,Z2483,Z3703⟩,⟨Z1027,(R u101 Z1932 101),Z2681,(R Z3977 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4040,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1124,Z2025,(R u101 Z2732 101)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4124,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1358,Z2250,(R u57 Z2926 57)⟩,⟨Z681,Z1591,Z2382,Z3373⟩,⟨Z806,Z1818,(R (R (R Z2566 u54 54) u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4058,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1165 71),Z2056,Z2808⟩,⟨⟨(R u73 Z522 73),Z4143,(R u73 Z522 73),(R u73 Z522 73)⟩,Z1447,Z2266,(R u121 Z3144 121)⟩,⟨(R u7 Z720 7),(R (R (R Z1629 u30 30) u64 64) u160 160),Z2418,Z3495⟩,⟨(R u84 Z903 84),Z1855,(R (R Z2616 u59 59) u179 179),Z3944⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4076 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1205 u20 20),Z2117,Z2847⟩,⟨⟨(R Z567 u140 140),Z4164,(R Z567 u140 140),(R Z567 u140 140)⟩,(R u90 Z1538 90),(R (R Z2299 u61 61) u173 173),Z3257⟩,⟨Z761,(R u37 (R u1 Z1666 1) 37),Z2465,Z3647⟩,⟨(R u84 Z1000 84),(R u101 Z1892 101),Z2650,Z3964⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4107,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1232,(R Z2169 u122 122),Z2887⟩,⟨Z609,Z1568,(R u62 Z2343 62),(R Z3312 u126 126)⟩,⟨Z787,Z1749,Z2487,Z3754⟩,⟨Z1034,(R u101 Z1937 101),Z2685,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1074 u69 69) u81 81),(R u37 (R u7 Z1962 7) 37),Z2690⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z4113,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2896⟩,⟨(R u73 Z632 73),Z1579,(R u62 Z2348 62),Z3318⟩,⟨Z795,(R (R Z1761 u66 66) u97 97),(R u57 Z2499 57),Z3820⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,(R u7 Z1137 7),Z2030,(R u101 Z2742 101)⟩,⟨⟨Z479,Z4131,Z479,Z479⟩,(R (R Z1367 u59 59) u155 155),Z2255,(R u121 Z2940 121)⟩,⟨Z698,Z1598,Z2392,Z3388⟩,⟨(R u1 Z814 1),Z1830,Z2583,Z3921⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4064,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u71 Z1174 71),Z2064,Z2824⟩,⟨⟨(R u73 Z531 73),Z4149,(R u73 Z531 73),(R u73 Z531 73)⟩,(R (R Z1473 u61 61) u157 157),Z2271,Z3231⟩,⟨(R u71 Z733 71),Z1636,Z2435,Z3548⟩,⟨Z932,Z1865,Z2630,Z3950⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4087,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1215 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2859⟩,⟨(R (R Z572 u44 44) u140 140),Z1555,(R u101 Z2316 101),(R Z3263 u123 123)⟩,⟨Z770,Z1723,Z2472,Z3670⟩,⟨(R (R u84 Z1018 84) u92 92),Z1905,(R (R Z2672 u20 20) u60 60),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4014 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1088,(R u101 (R u71 Z1988 71) 101),Z2694⟩,⟨⟨Z451,Z4117,Z451,Z451⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2203,Z2905⟩,⟨Z652,Z1583,Z2362,Z3323⟩,⟨Z799,Z1787,(R u121 Z2519 121),Z3825⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4050,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1145 7),Z2048,Z2791⟩,⟨⟨Z499,Z4135,Z499,Z499⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2259,(R (R Z3099 u122 122) u123 123)⟩,⟨Z703,Z1606,Z2406,Z3425⟩,⟨(R u1 Z828 1),(R (R Z1839 u44 44) u164 164),(R Z2593 u122 122),Z3929⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4069,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1184,(R Z2086 u9 9),Z2832⟩,⟨⟨Z546,Z4154,Z546,Z546⟩,(R Z1496 u89 89),Z2275,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z745 71),Z1652,(R (R Z2457 u44 44) u176 176),Z3585⟩,⟨(R u84 Z948 84),Z1869,(R Z2641 u123 123),Z3954⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4095,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1221 84),Z2152,(R (R (R Z2880 u54 54) u64 64) u184 184)⟩,⟨(R Z593 u92 92),Z1559,Z2330,Z3298⟩,⟨Z774,Z1728,Z2477,Z3692⟩,⟨Z1023,(R u37 Z1910 37),Z2678,Z3974⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4036,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),Z2011,(R u37 Z2719 37)⟩,⟨⟨(R (R Z461 u9 9) u26 26),Z4121,(R (R Z461 u9 9) u26 26),(R (R Z461 u9 9) u26 26)⟩,Z1346,(R Z2220 u123 123),Z2909⟩,⟨(R (R Z676 u30 30) u142 142),Z1588,Z2373,Z3351⟩,⟨Z803,(R (R Z1813 u67 67) u97 97),(R (R (R Z2562 u54 54) u58 58) u178 178),Z3895⟩⟩,⟨⟨⟨Z261,Z4055,Z261,Z261⟩,(R u71 Z1158 71),Z2052,(R Z2804 u126 126)⟩,⟨⟨(R Z515 u9 9),Z4140,(R Z515 u9 9),(R Z515 u9 9)⟩,(R (R (R Z1416 u20 20) u26 26) u60 60),Z2263,(R (R Z3104 u92 92) u122 122)⟩,⟨(R u7 Z713 7),Z1623,Z2411,Z3445⟩,⟨Z883,(R (R Z1844 u44 44) u164 164),Z2606,Z3939⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4073,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1197,(R u121 Z2102 121),Z2839⟩,⟨⟨Z557,(R Z4159 u60 60),Z557,Z557⟩,(R u90 Z1531 90),(R u37 Z2287 37),Z3247⟩,⟨(R u71 Z751 71),Z1656,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩,⟨(R (R Z969 u67 67) u81 81),(R u37 (R Z1888 u5 5) 37),(R Z2646 u123 123),Z3959⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4104,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1226 84),(R Z2166 u122 122),(R (R Z2884 u64 64) u184 184)⟩,⟨(R Z598 u92 92),Z1564,Z2340,Z3308⟩,⟨Z778,Z1732,Z2484,Z3750⟩,⟨Z1028,(R u101 Z1933 101),(R u84 Z2682 84),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4041,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1125,Z2026,(R u101 Z2734 101)⟩,⟨⟨(R u73 Z470 73),Z4125,(R u73 Z470 73),(R u73 Z470 73)⟩,(R (R Z1363 u59 59) u155 155),Z2251,(R u57 Z2927 57)⟩,⟨Z686,Z1592,Z2383,Z3382⟩,⟨Z807,Z1819,(R (R (R Z2567 u54 54) u58 58) u178 178),Z3907⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4059,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1167 71),Z2057,Z2811⟩,⟨⟨(R u73 Z523 73),(R Z4144 u60 60),(R u73 Z523 73),(R u73 Z523 73)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2267,(R u121 Z3149 121)⟩,⟨(R u7 Z722 7),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2420,Z3500⟩,⟨(R u90 (R u84 Z905 84) 90),Z1857,(R (R Z2618 u59 59) u179 179),Z3945⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4078,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1207 u20 20),Z2124,Z2850⟩,⟨⟨(R (R Z568 u44 44) u140 140),(R Z4166 u60 60),(R (R Z568 u44 44) u140 140),(R (R Z568 u44 44) u140 140)⟩,(R u90 Z1543 90),(R u101 Z2304 101),(R Z3258 u123 123)⟩,⟨Z764,(R u37 (R u1 Z1672 1) 37),Z2466,Z3651⟩,⟨(R u84 Z1003 84),(R u101 Z1895 101),Z2653,Z3965⟩⟩,⟨⟨⟨Z386,Z4108,Z386,Z386⟩,(R u57 Z1248 57),Z2170,Z2888⟩,⟨(R (R Z621 u5 5) u9 9),Z1569,Z2344,(R Z3313 u126 126)⟩,⟨Z788,Z1750,Z2488,Z3756⟩,⟨Z1038,(R u101 Z1938 101),(R u84 Z2686 84),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4011,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1075 u69 69) u81 81),(R u37 (R u7 Z1971 7) 37),(R u84 Z2691 84)⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z4114,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2897⟩,⟨Z641,Z1580,(R u62 Z2349 62),Z3319⟩,⟨Z796,(R (R Z1763 u66 66) u97 97),(R u57 Z2503 57),Z3822⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4046,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1139 7),Z2031,(R u101 Z2745 101)⟩,⟨⟨(R u90 Z482 90),Z4132,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1384,Z2256,(R u121 Z2942 121)⟩,⟨Z699,Z1600,Z2394,Z3390⟩,⟨(R u1 Z817 1),Z1831,(R Z2588 u122 122),Z3923⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4065,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1175 71),(R u57 Z2067 57),Z2829⟩,⟨⟨(R u73 Z535 73),(R Z4150 u60 60),(R u73 Z535 73),(R u73 Z535 73)⟩,Z1477,Z2272,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z736 71),Z1642,Z2444,Z3550⟩,⟨Z935,Z1866,Z2633,Z3951⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4089,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1217,(R (R Z2142 u58 58) u170 170),Z2865⟩,⟨Z579,Z1556,(R u101 Z2317 101),Z3295⟩,⟨Z771,Z1724,Z2473,Z3689⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 Z1906 37),Z2674,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4016,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),(R u101 (R u71 Z1997 71) 101),Z2700⟩,⟨⟨Z453,Z4118,Z453,Z453⟩,Z1341,Z2205,Z2906⟩,⟨Z653,Z1584,Z2366,Z3325⟩,⟨Z800,Z1788,(R u121 Z2525 121),Z3854⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4051,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1146 7),Z2049,Z2792⟩,⟨⟨Z500,Z4136,Z500,Z500⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2260,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z705,Z1611,Z2407,Z3427⟩,⟨(R Z833 u145 145),(R (R Z1840 u44 44) u164 164),Z2594,Z3931⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4070,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1186,(R u121 Z2093 121),Z2833⟩,⟨⟨Z547,(R Z4155 u60 60),Z547,Z547⟩,(R Z1498 u89 89),Z2276,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u71 Z746 71),(R Z1653 u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u84 Z950 84),Z1870,(R Z2642 u123 123),Z3955⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z4097 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1222,Z2154,(R (R (R Z2881 u54 54) u64 64) u184 184)⟩,⟨(R Z595 u92 92),Z1560,(R u62 Z2332 62),Z3299⟩,⟨Z775,Z1729,Z2481,Z3696⟩,⟨Z1024,(R u37 Z1912 37),Z2679,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4038,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1103,Z2022,(R (R (R Z2722 u54 54) u61 61) u181 181)⟩,⟨⟨(R (R Z465 u9 9) u26 26),Z4122,(R (R Z465 u9 9) u26 26),(R (R Z465 u9 9) u26 26)⟩,Z1347,(R Z2221 u123 123),Z2910⟩,⟨(R (R Z677 u30 30) u142 142),Z1589,(R Z2379 u126 126),Z3353⟩,⟨Z804,(R (R Z1814 u67 67) u97 97),(R (R (R Z2563 u54 54) u58 58) u178 178),Z3897⟩⟩,⟨⟨⟨Z264,Z4056,Z264,Z264⟩,(R u71 Z1161 71),Z2054,Z2806⟩,⟨⟨(R Z519 u9 9),Z4141,(R Z519 u9 9),(R Z519 u9 9)⟩,(R (R (R Z1418 u20 20) u26 26) u60 60),Z2264,(R u121 Z3142 121)⟩,⟨(R u7 Z714 7),(R (R Z1627 u30 30) u160 160),Z2414,Z3446⟩,⟨(R (R Z885 u20 20) u26 26),Z1846,Z2613,Z3941⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4074,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1198,(R u121 (R u73 Z2106 73) 121),Z2841⟩,⟨⟨Z558,Z4161,Z558,Z558⟩,(R u90 Z1532 90),(R u37 Z2291 37),Z3251⟩,⟨Z758,(R Z1657 u92 92),Z2462,Z3644⟩,⟨(R u84 Z997 84),(R u101 Z1889 101),Z2647,Z3961⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4105,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1227 84),(R Z2167 u122 122),(R (R (R Z2885 u54 54) u64 64) u184 184)⟩,⟨Z599,Z1565,(R u62 Z2341 62),Z3309⟩,⟨Z780,Z1734,Z2485,Z3752⟩,⟨Z1030,(R u101 Z1934 101),(R u84 Z2683 84),Z4000⟩⟩⟩,⟨⟨⟨⟨Z141,Z4042,Z141,Z141⟩,Z1128,Z2027,(R u101 Z2736 101)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),(R Z4126 u60 60),(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,(R (R Z1364 u59 59) u155 155),Z2252,(R u57 Z2928 57)⟩,⟨Z688,Z1594,Z2385,Z3384⟩,⟨Z808,Z1822,Z2568,Z3909⟩⟩,⟨⟨⟨Z288,Z4060,Z288,Z288⟩,(R u71 Z1169 71),Z2059,Z2813⟩,⟨⟨Z525,Z4146,Z525,Z525⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2268,(R u121 Z3150 121)⟩,⟨(R u7 Z723 7),(R (R Z1631 u64 64) u160 160),Z2430,Z3501⟩,⟨(R u90 Z908 90),Z1858,(R (R Z2619 u59 59) u179 179),Z3946⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4079,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1209 84),Z2126,Z2855⟩,⟨(R (R Z569 u44 44) u140 140),(R Z1550 u126 126),(R u101 Z2307 101),(R Z3259 u123 123)⟩,⟨Z765,(R u37 (R u1 Z1677 1) 37),Z2468,Z3661⟩,⟨(R u84 Z1008 84),(R u101 Z1896 101),Z2659,Z3966⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4109,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R u57 Z1250 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2889⟩,⟨(R (R Z625 u5 5) u9 9),Z1571,(R u62 Z2345 62),(R Z3314 u126 126)⟩,⟨Z790,Z1752,(R u57 Z2490 57),Z3757⟩,⟨Z1041,(R u101 Z1939 101),Z2687,Z4007⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
