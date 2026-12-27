import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2446910 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 85772107743256) (lf 286725) (lf 286725)) (lf 100617059377319) (lf 778319) (lf 132507192107185)) (node (node (lf 918828891648401540) (lf 109963377180726) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 8255168603) (lf 3260675)) (node (node (lf 1253401) (lf 17046683734) (lf 1253401) (lf 1253401)) (lf 12416639145) (lf 1603340847750594596) (lf 3277117)) (node (lf 18143888220177) (lf 55530236715013) (lf 68726792478821) (lf 3285391))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (lf 1333088032240467976) (lf 101553901283135817486237712) (lf 203417839222834)) (node (node (lf 1695919) (lf 123157785346106) (lf 1695919) (lf 1695919)) (lf 62125695672337) (lf 123709890863261) (lf 3211535)) (node (node (lf 7969822186296669536392) (lf 136355548954736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228341787) (lf 1612345298024710182) (lf 3424585)) (node (lf 15100813457) (lf 126457663250566) (lf 139104127639725) (lf 3449251))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 14832836757) (lf 8389615723)) (node (node (lf 11879587985) (lf 17046683715) (lf 11879587985) (lf 11879587985)) (lf 8855234388183685070992) (lf 105784551419033653416149022) (lf 3522845)) (node (lf 88521223397525) (lf 69823216705567) (lf 136904835915977) (lf 3359063)) (node (lf 55528088969221) (lf 8560262142083443769480) (lf 1957999) (lf 10201653272))) (node (node (node (lf 110511187435657) (lf 100067101294636) (lf 110511187435657) (lf 110511187435657)) (lf 95119232770189) (lf 66526426882073) (lf 69826438225983)) (node (node (lf 1253525) (lf 15435874383) (lf 1253525) (lf 1253525)) (lf 34638307581975) (lf 123710025179297) (lf 3424553)) (node (lf 6375596055) (lf 140200551866527) (lf 9150634525732254580904) (lf 3514795)) (node (lf 125905692565637) (lf 6241755205) (lf 132507192058031) (lf 1695879)))) (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 1827023) (lf 132507057856689)) (node (node (lf 385055) (lf 123157516910646) (lf 385055) (lf 385055)) (lf 12819226795) (lf 68725987057755) (lf 3350935)) (node (node (lf 48929945346057) (lf 136354475212896) (lf 48929945346057) (lf 48929945346057)) (lf 136901614297257) (lf 130307766132901) (lf 3326271)) (node (lf 10625473221738958618640) (lf 15369576645) (lf 62129722662957) (lf 3408241))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (lf 128104984289445) (lf 132505178579089) (lf 25233924184)) (node (node (lf 3288473609) (lf 136351925076026) (lf 3288473609) (lf 3288473609)) (lf 132503030849709) (lf 16980353181) (lf 3326223)) (node (node (lf 10404369013426501148690) (lf 139654620758136) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104466155389082) (lf 130857454854310) (lf 3162443)) (node (lf 6644080675) (lf 44535120453641) (lf 139104396091597) (lf 3187075))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 129205167022243) (lf 52232641372183) (lf 8523833435)) (node (node (lf 1543675923) (lf 125357748158536) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 139652943691934) (lf 3277089)) (node (lf 121506840682637) (lf 11732696719070832476190) (lf 132506789388489) (lf 3490135)) (node (lf 95119098552483) (lf 745551) (lf 69826572574823) (lf 11275395112))) (node (node (node (lf 1155085) (lf 11543371820) (lf 1155085) (lf 1155085)) (lf 1062946280693907620) (lf 66526426767385) (lf 1720444884026638398)) (node (node (lf 1220741) (lf 16643981391) (lf 1220741) (lf 1220741)) (lf 1396149973036613654) (lf 1013431976714764448) (lf 3522861)) (node (lf 10805829783) (lf 12416589985) (lf 7449976939) (lf 3424613)) (node (lf 30239321546787) (lf 14832771277) (lf 8855513644349823500462) (lf 15301640199)))) (node (node (node (node (lf 2483101701) (lf 13892780056) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447494) (lf 62127843418185) (lf 1085498367919587504)) (node (node (lf 1187975) (lf 136351656640566) (lf 1187975) (lf 1187975)) (lf 16040583343) (lf 53332555702301) (lf 3482023)) (node (node (lf 10330573011789929414664) (lf 131956697071716) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 2039993) (lf 127558718357668) (lf 3195205)) (node (lf 123705863954585) (lf 15369543813) (lf 68726792429645) (lf 3539313))) (node (node (node (lf 73735) (lf 13892812828) (lf 73735) (lf 73735)) (lf 8560118009301034107016) (lf 132506252353681) (lf 136904835801273)) (node (node (lf 5436219409) (lf 1695811) (lf 5436219409) (lf 5436219409)) (lf 11879686313) (lf 53332690034775) (lf 3277077)) (node (lf 1286173) (lf 8389091373) (lf 130857387475110) (lf 3293515)) (node (lf 11476983971) (lf 12101460473106039095304) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 11274993704) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 12617996333166656798742) (lf 1711436586065690716)) (node (node (lf 10109040946669330530323) (lf 138551887888456) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1507492) (lf 53332689952801) (lf 3309861)) (node (lf 990878240020267148) (lf 17114325179) (lf 128108474212521) (lf 3277149)) (node (lf 125905692565667) (lf 1925325) (lf 69826438291503) (lf 12214919222))) (node (node (node (lf 86321394720901) (lf 125355869110316) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 16711885001) (lf 17114579134)) (node (node (lf 30238650343447) (lf 17046683727) (lf 30238650343447) (lf 30238650343447)) (lf 104465954168982) (lf 6913040483) (lf 3359031)) (node (lf 14966579355) (lf 12752126112) (lf 16040960235) (lf 3408231)) (node (lf 56628540153895) (lf 13758931085) (lf 62129856946257) (lf 16107044871)))) (node (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 53331750363153) (lf 1085497268139327664)) (node (node (lf 1302663) (lf 109963645616186) (lf 1302663) (lf 1302663)) (lf 62125695688749) (lf 15101305037) (lf 3178761)) (node (node (lf 88520954929289) (lf 131956831289446) (lf 88520954929289) (lf 88520954929289)) (lf 12416524441) (lf 61029808365639) (lf 3227975)) (node (lf 15100813469) (lf 98530627489893313900199942) (lf 139104396091627) (lf 3252619))) (node (node (node (lf 1122439) (lf 126454307012636) (lf 1122439) (lf 1122439)) (lf 96218878664867) (lf 1777861) (lf 136904768684216)) (node (node (lf 14026940557) (lf 15435874371) (lf 14026940557) (lf 14026940557)) (lf 11879653521) (lf 53332690001951) (lf 3473689)) (node (lf 51129505521685) (lf 1564735) (lf 128108608659625) (lf 3178833)) (node (lf 55528088969251) (lf 128107668971721) (lf 9298240007368016167084) (lf 3383707))) (node (node (node (lf 84122371432581) (lf 131952670539816) (lf 84122371432581) (lf 84122371432581)) (lf 90673421184014633310388236) (lf 66526963769431) (lf 16980476124)) (node (node (lf 1243008891726479364) (lf 15033172047) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1499191) (lf 12986944728738600517664) (lf 3309863)) (node (lf 6375612447) (lf 17114325167) (lf 136904835670185) (lf 3408225)) (node (lf 15369314469) (lf 5436448837) (lf 132507192090855) (lf 13422362631))) (node (node (node (lf 95118293049477) (lf 138550008840236) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 123709622395033) (lf 3187075)) (node (node (lf 47832447049751) (lf 15435874390) (lf 47832447049751) (lf 47832447049751)) (lf 1515703) (lf 6913024035) (lf 3522871)) (node (lf 1318945) (lf 581699) (lf 1941613) (lf 3539303)) (node (lf 88859811084653856798556166) (lf 8707854109071898083468) (lf 1657386792662171696) (lf 16912449543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369177608216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 909391) (lf 132507192074417)) (node (node (lf 918828892453707908) (lf 12214460470) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 6376087579) (lf 3285391)) (node (node (lf 18143619768341) (lf 125359358771296) (lf 18143619768341) (lf 18143619768341)) (lf 12416639129) (lf 1603336999258325028) (lf 3309885)) (node (lf 53328528777241) (lf 11953832472922519257092) (lf 59930565189677) (lf 3309935))) (node (node (node (lf 13221568645) (lf 92369446043676) (lf 13221568645) (lf 13221568645)) (lf 1333091880732508168) (lf 123709085556937) (lf 2039929)) (node (node (lf 927837191354318982) (lf 125356808634426) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695639569) (lf 139103322218653) (lf 3244303)) (node (node (lf 7969822190145161576584) (lf 138554572243056) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911211163) (lf 1612349146650951718) (lf 3457353)) (node (lf 8264866511433774596240) (lf 1646665) (lf 139104396091621) (lf 3473785))) (node (node (node (lf 22541129293829) (lf 94569274638376) (lf 22541129293829) (lf 22541129293829)) (lf 129205167038635) (lf 14564237461) (lf 8389615707)) (node (node (lf 14027071633) (lf 13422420040) (lf 14027071633) (lf 14027071633)) (lf 3959873587) (lf 105785658228184424664121374) (lf 3440927)) (node (lf 88521223397517) (lf 69823216672815) (lf 136904835915945) (lf 3408215)) (node (lf 55528357404677) (lf 8560262142083443753096) (lf 62129856929895) (lf 10469212167))) (node (node (node (lf 6198790635083801870468) (lf 102266124582956) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 130303739125925) (lf 66526963769417) (lf 1720444884832075870)) (node (node (lf 10537312389) (lf 15436734566) (lf 10537312389) (lf 10537312389)) (lf 1396149973036711974) (lf 123710025113761) (lf 3457321)) (node (lf 6375858207) (lf 9371806279240076607646) (lf 9150666052579047833768) (lf 3539297)) (node (lf 15369281669) (lf 7315628109) (lf 140203907735727) (lf 704519)))) (node (node (node (node (lf 10872733828) (lf 10201096216) (lf 10872733828) (lf 10872733828)) (lf 6715398561535624495238) (lf 1958095) (lf 132507057660081)) (node (node (lf 647199) (lf 125356540198966) (lf 647199) (lf 647199)) (lf 16040452267) (lf 53332555816989) (lf 3391749)) (node (node (lf 18143619751945) (lf 138553498501216) (lf 18143619751945) (lf 18143619751945)) (lf 136901614297241) (lf 128108474179749) (lf 3350935)) (node (lf 10625756950164884652048) (lf 13490495621) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 132506252353737) (lf 25233924184)) (node (node (lf 5435957257) (lf 138550948364346) (lf 5435957257) (lf 5435957257)) (lf 11879702697) (lf 139103053652125) (lf 3440913)) (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 12550750362) (lf 1071984270166769830) (lf 3195211)) (node (lf 87650737709102135901454371) (lf 44535120437257) (lf 139104396091565) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 109962437656616) (lf 22541666230281) (lf 22541666230281)) (lf 1053937981860438178) (lf 1540282755513507910) (lf 8523833403)) (node (node (lf 3422724115) (lf 126457259802696) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 1843297) (lf 3293473)) (node (lf 720662262378037388) (lf 12819325111) (lf 132506789388457) (lf 3539287)) (node (lf 11342749859) (lf 876623) (lf 62129856897071) (lf 11543085063))) (node (node (node (lf 24740957888517) (lf 13892943916) (lf 24740957888517) (lf 24740957888517)) (lf 1062946280693907596) (lf 15101272265) (lf 140203773386943)) (node (node (lf 1237015) (lf 16644694136) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 1013431976714698912) (lf 3178801)) (node (lf 12819112095) (lf 104465954111648) (lf 7449960547) (lf 3506533)) (node (lf 56627600613411) (lf 15906513101) (lf 9372026984762365821102) (lf 15301927012)))) (node (node (node (node (lf 4630585349) (lf 10201251864) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 1302673) (lf 138550679928886) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 68725987057693) (lf 3522821)) (node (node (lf 10330573015638421454856) (lf 136354743648356) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12416524441) (lf 129757741613220) (lf 3227973)) (node (lf 15100813471) (lf 1026932878649892996) (lf 68726792429613) (lf 3359091))) (node (node (node (lf 188423) (lf 10469687324) (lf 188423) (lf 188423)) (lf 32438613270563) (lf 8265082710607389065360) (lf 16712007896)) (node (node (lf 82209907429036952849055752) (lf 704579) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686289) (lf 69825498701915) (lf 3375385)) (node (lf 2214830107) (lf 8389091357) (lf 132506789404901) (lf 3342667)) (node (lf 93469629776035) (lf 12101460473106039078920) (lf 130307497500845) (lf 3441021))) (node (node (node (lf 79790579942186610048679940) (lf 123156577386536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703013) (lf 1540282755446259734) (lf 16980476124)) (node (node (lf 1220629) (lf 139651399532616) (lf 1220629) (lf 1220629)) (lf 1507476) (lf 53332555800657) (lf 3326245)) (node (lf 990879889489035404) (lf 12819292335) (lf 136905372803273) (lf 3318163)) (node (lf 15369281699) (lf 1925327) (lf 110620845065368920025317422) (lf 12482723847))) (node (node (node (lf 95117487743109) (lf 126455380754476) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 14564270233) (lf 140203706269886)) (node (node (lf 47830836387863) (lf 17047347326) (lf 47830836387863) (lf 47830836387863)) (lf 101167352037526) (lf 7181475939) (lf 3424567)) (node (lf 12819095703) (lf 104465954111648) (lf 15906726059) (lf 3424615)) (node (lf 56628540137507) (lf 15906611405) (lf 62129856946225) (lf 16107233392)))) (node (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 62127843385361) (lf 1007715)) (node (node (lf 1433735) (lf 12482895930) (lf 1433735) (lf 1433735)) (lf 62125695688745) (lf 16980386013) (lf 3211529)) (node (node (lf 88520954912905) (lf 136354877866086) (lf 88520954912905) (lf 88520954912905)) (lf 16711622825) (lf 61029808136231) (lf 3342663)) (node (lf 10805780625) (lf 98531217785703672605851654) (lf 132507057873069) (lf 3375481))) (node (node (node (lf 1237127) (lf 131951865233436) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 1810629) (lf 136904768684216)) (node (node (lf 10805715081) (lf 16107044931) (lf 10805715081) (lf 10805715081)) (lf 16174686377) (lf 69825498701855) (lf 3490073)) (node (lf 6241394717) (lf 34638576148527) (lf 136905372803303) (lf 3211601)) (node (lf 55528357404707) (lf 8560262142083443769540) (lf 8855504637150434525356) (lf 3441023))) (node (node (node (lf 92919001325701) (lf 136350717116456) (lf 92919001325701) (lf 92919001325701)) (lf 97318390292645) (lf 53332287348761) (lf 16980476124)) (node (node (lf 10537345173) (lf 15034081376) (lf 10537345173) (lf 10537345173)) (lf 34638307680295) (lf 12986944728738332016672) (lf 3326247)) (node (lf 2080595991) (lf 17114325151) (lf 9150666052579048063176) (lf 3440993)) (node (lf 125905424130181) (lf 6241787981) (lf 140203907735787) (lf 13422878792))) (node (node (node (lf 112710479093893) (lf 139649520484396) (lf 112710479093893) (lf 112710479093893)) (lf 7449468967) (lf 136904298930329) (lf 3195139)) (node (node (lf 100615985504407) (lf 16107044950) (lf 100615985504407) (lf 100615985504407)) (lf 12416639145) (lf 1876069) (lf 3178813)) (node (lf 18144022470681) (lf 811075) (lf 62129722712165) (lf 3441003)) (node (lf 88859811120685952352403462) (lf 1695823) (lf 1657386792661942320) (lf 16912539772))))) (node (node (node (node (node (lf 1106053) (lf 94568200896536) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 1712335) (lf 132507191877809)) (node (node (lf 253969) (lf 13893025846) (lf 253969) (lf 253969)) (lf 16040468655) (lf 12765696389844770185242) (lf 3293443)) (node (node (lf 13745439023113) (lf 126458870415456) (lf 13745439023113) (lf 13745439023113)) (lf 16711622839) (lf 13134568224772871192612) (lf 3326269)) (node (lf 53328528777233) (lf 13758963909) (lf 68727060930661) (lf 3342703))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (lf 1333091880732491784) (lf 132505178579145) (lf 25233924184)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 11216124826914795126800) (lf 16980353229) (lf 3260687)) (node (node (lf 7969822190145161560200) (lf 139654083887216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12752216234) (lf 131407277777063) (lf 3490121)) (node (lf 1335331) (lf 44535120453701) (lf 132507057823949) (lf 3506553))) (node (node (node (lf 22541666164741) (lf 100066832859176) (lf 22541666164741) (lf 22541666164741)) (lf 102816082649251) (lf 120960776175764) (lf 8389615675)) (node (node (lf 14027202705) (lf 13893173320) (lf 14027202705) (lf 14027202705)) (lf 3691405347) (lf 140202833862815) (lf 3522847)) (node (lf 121506840682651) (lf 69823216672799) (lf 128108608430249) (lf 3424599)) (node (lf 10773096719422698307588) (lf 647245) (lf 69826572574827) (lf 10470088732))) (node (node (node (lf 7379382255801213173892) (lf 11543273516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130303739125901) (lf 53332287234073) (lf 1720444884832075838)) (node (node (lf 10537312389) (lf 16107044943) (lf 10537312389) (lf 10537312389)) (lf 1396149973036711958) (lf 123709890896033) (lf 3522857)) (node (lf 86441664369572614550798358) (lf 12819308721) (lf 9150666052578913616040) (lf 3375461)) (node (lf 8412490009117514285188) (lf 100344827939109294114897932) (lf 140203773485287) (lf 1106006)))) (node (node (node (node (lf 1089541) (lf 109961363914776) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 1712209) (lf 132506789224625)) (node (node (lf 647215) (lf 126456051843126) (lf 647215) (lf 647215)) (lf 12819226791) (lf 68725718605853) (lf 3416479)) (node (node (lf 84628054144109948558278664) (lf 139653010145376) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1515689) (lf 129757943210180) (lf 3547567)) (node (lf 10805829789) (lf 125907571875973) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123428) (lf 123709085524113) (lf 25233924184)) (node (node (lf 3288604689) (lf 139650460008506) (lf 3288604689) (lf 3288604689)) (lf 132503030849705) (lf 1135030266232406172) (lf 3490065)) (node (lf 10604478619) (lf 104466155389082) (lf 127558852591782) (lf 3244363)) (node (lf 11208532131) (lf 12101460473106039095364) (lf 132507057627309) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 11274936360) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430763) (lf 1540282755513507862) (lf 8255266875)) (node (node (lf 1812127763) (lf 131954818023496) (lf 1812127763) (lf 1812127763)) (lf 12416491669) (lf 53332690051153) (lf 3359011)) (node (lf 990879889489084564) (lf 12819325103) (lf 136904835899593) (lf 3391835)) (node (lf 125905424130211) (lf 12175328519692063703106) (lf 69826572574767) (lf 11543830572))) (node (node (node (lf 42334217805837) (lf 11543429164) (lf 42334217805837) (lf 42334217805837)) (lf 1062946280693858444) (lf 16711950553) (lf 17114710238)) (node (node (lf 30238247673875) (lf 16912449615) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 1013431976446263456) (lf 3211569)) (node (lf 14966595743) (lf 12752191664) (lf 8255299691) (lf 3539301)) (node (lf 30239724216359) (lf 14027432077) (lf 9372022478413690945710) (lf 15435874311)))) (node (node (node (node (lf 1409392645) (lf 123155503644696) (lf 1409392645) (lf 1409392645)) (lf 1384489) (lf 53331750395921) (lf 1085498367919390896)) (node (node (lf 1433745) (lf 139650191573046) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 12839366271999406604316) (lf 3547567)) (node (node (lf 10330573015638421438472) (lf 138553766936676) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16711622825) (lf 1062977070777794724) (lf 3293509)) (node (lf 10805813401) (lf 1630279) (lf 59930162339885) (lf 3391859))) (node (node (node (lf 319495) (lf 123155772080156) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 8855446076609906966672) (lf 16712007864)) (node (node (lf 10805715085) (lf 15033172035) (lf 10805715085) (lf 10805715085)) (lf 16174686381) (lf 53332690034719) (lf 3408153)) (node (lf 18143888187405) (lf 8388976669) (lf 136904835916005) (lf 3391821)) (node (lf 1351717) (lf 128107132035269) (lf 139104127393965) (lf 3473789))) (node (node (node (lf 79791760533807327459983364) (lf 125355600674856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 1777753) (lf 2072812)) (node (node (lf 15944596496403) (lf 704591) (lf 15944596496403) (lf 15944596496403)) (lf 12349374612) (lf 12986944728738600517712) (lf 3211559)) (node (lf 2214846487) (lf 12819292319) (lf 136905372803241) (lf 3342687)) (node (lf 11611218085) (lf 15705161932) (lf 110621361578709332567638062) (lf 12483354682))) (node (node (node (lf 95118293082253) (lf 131952938975276) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 16711884953) (lf 140203706269886)) (node (node (lf 47832447000599) (lf 15033172054) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552431766) (lf 6778806307) (lf 3473719)) (node (lf 14966579351) (lf 12349472928) (lf 16040943787) (lf 3457383)) (node (lf 56628540203047) (lf 14832738445) (lf 62129722499121) (lf 16643981319)))) (node (node (node (node (lf 78582687194285503361908741) (lf 136349643374616) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1333091880732508196) (lf 62128917192721) (lf 1007667)) (node (node (lf 1433759) (lf 13893058618) (lf 1433759) (lf 1433759)) (lf 26941055115281) (lf 15101304989) (lf 3195149)) (node (node (lf 6789122479188201341064) (lf 138553901154406) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622809) (lf 1612349146651181126) (lf 3375433)) (node (lf 123705863905425) (lf 98531217821735768159698950) (lf 139104127639781) (lf 3408249))) (node (node (node (lf 1368199) (lf 136349911810076) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 1810581) (lf 136904768684216)) (node (node (lf 11879456905) (lf 16643981379) (lf 11879456905) (lf 11879456905)) (lf 132503030800529) (lf 69825364451415) (lf 3522841)) (node (lf 6241361941) (lf 34638576148511) (lf 132506789404873) (lf 3244369)) (node (lf 24741763391493) (lf 7969930299079227113608) (lf 9298226494919463764140) (lf 3506559))) (node (node (node (lf 110512261111941) (lf 138549740404776) (lf 110512261111941) (lf 110512261111941)) (lf 97318390292621) (lf 66526426882121) (lf 2089087)) (node (node (lf 10537345173) (lf 15301640271) (lf 10537345173) (lf 10537345173)) (lf 34638307680279) (lf 12986944727638820388896) (lf 3375401)) (node (lf 6375596059) (lf 140200551866551) (lf 9150666052579048063144) (lf 3473761)) (node (lf 11611185285) (lf 7315529805) (lf 132507192090799) (lf 1695751))) (node (node (node (lf 112711552966797) (lf 102266795671606) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 1117015867454455960) (lf 3227907)) (node (node (lf 86871620378758) (lf 16643981398) (lf 86871620378758) (lf 86871620378758)) (lf 12416639129) (lf 59930162274341) (lf 3195197)) (node (lf 53328528793629) (lf 1613893) (lf 68727060930667) (lf 3211631)) (node (lf 100616656707747) (lf 663631) (lf 1657386792527724592) (lf 17046683655))))) (node (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 1695943) (lf 132507057856721)) (node (node (lf 647185) (lf 12214517814) (lf 647185) (lf 647185)) (lf 11745452199) (lf 1810525) (lf 3326211)) (node (node (lf 18143619768329) (lf 131956428636256) (lf 18143619768329) (lf 18143619768329)) (lf 101717107875993) (lf 1603340847750348836) (lf 3277119)) (node (lf 53328528744465) (lf 125907840344261) (lf 62129722662989) (lf 3375473))) (node (node (node (lf 11074117765) (lf 100066027552796) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 132506252353741) (lf 3080313)) (node (node (lf 2214731785) (lf 131953878499386) (lf 2214731785) (lf 2214731785)) (lf 11879702701) (lf 14832738461) (lf 3293455)) (node (node (lf 32437673631771) (lf 138555109113976) (lf 32437673631771) (lf 32437673631771)) (lf 12752216218) (lf 130857454854342) (lf 3539273)) (node (lf 2617548835) (lf 40136939708425) (lf 132507057823917) (lf 3539321))) (node (node (node (lf 40133852209157) (lf 102265856147496) (lf 40133852209157) (lf 40133852209157)) (lf 129205167055019) (lf 48934106488855) (lf 8523833451)) (node (node (lf 7674638256168252833928) (lf 13422477384) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 123160269275294) (lf 3178785)) (node (lf 121506572230805) (lf 11732412989545260630046) (lf 136905372803301) (lf 3473751)) (node (lf 10773348923200854310916) (lf 876621) (lf 62129856929839) (lf 11274616839))) (node (node (node (lf 7379454313395251101828) (lf 109962706092076) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 792728653582860428) (lf 66526963769369) (lf 1720444884831944766)) (node (node (lf 1286293) (lf 16107823216) (lf 1286293) (lf 1286293)) (lf 1396146124410372118) (lf 1013431976714764496) (lf 3244331)) (node (lf 10805829787) (lf 12819308705) (lf 1925227) (lf 3391845)) (node (lf 1368103) (lf 14027432133) (lf 140203773452463) (lf 15033491552)))) (node (node (node (node (lf 1409359877) (lf 10201194520) (lf 1409359877) (lf 1409359877)) (lf 8486322021408760414342) (lf 53331750395977) (lf 1085498367919587536)) (node (node (lf 9961593105864873607174) (lf 131953610063926) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 68725987057741) (lf 3449251)) (node (node (lf 10330573015638421454868) (lf 126459138850916) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1515673) (lf 129757943210148) (lf 3178821)) (node (lf 10805829785) (lf 15369609413) (lf 62129722466349) (lf 3482023))) (node (node (node (lf 1105927) (lf 10469629980) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 132505178546321) (lf 25233924184)) (node (node (lf 5436088337) (lf 13422362691) (lf 5436088337) (lf 5436088337)) (lf 16174686383) (lf 1826911) (lf 3391763)) (node (lf 12483543195) (lf 3959791645) (lf 1071984270166769830) (lf 3260747)) (node (lf 11476967587) (lf 12101460469257547055112) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 40134926016521) (lf 13892911144) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064422562) (lf 1540279456911376406) (lf 2072701)) (node (node (lf 3422740499) (lf 136352864600136) (lf 3422740499) (lf 3422740499)) (lf 12349374612) (lf 53332690051105) (lf 3178789)) (node (lf 990879889489084556) (lf 12819325087) (lf 136904835899561) (lf 3178845)) (node (lf 11611185315) (lf 1695949) (lf 69826438324327) (lf 12214255623))) (node (node (node (lf 9887797121270329483268) (lf 123156845821996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 15101272217) (lf 17114710206)) (node (node (lf 47830433718291) (lf 16913129596) (lf 47830433718291) (lf 47830433718291)) (lf 104465954168998) (lf 1013430876934635680) (lf 3309873)) (node (lf 12819095707) (lf 12752191648) (lf 109412288176133265261609002) (lf 3359079)) (node (lf 56628003282983) (lf 15906480325) (lf 1974385) (lf 15436144742)))) (node (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 62128917192777) (lf 1085498367650955440)) (node (node (lf 1695889) (lf 12482797626) (lf 1695889) (lf 1695889)) (lf 26941189365801) (lf 12839492372788972978204) (lf 3383707)) (node (node (lf 119307280507029) (lf 139653278580836) (lf 119307280507029) (lf 119307280507029)) (lf 16711622809) (lf 1892455) (lf 3211591)) (node (lf 10805813393) (lf 56630687899719) (lf 132507057873125) (lf 3539315))) (node (node (node (lf 581639) (lf 125354795368476) (lf 581639) (lf 581639)) (lf 10994736881380318601250) (lf 1810649) (lf 16711876792)) (node (node (lf 11879456909) (lf 15301640259) (lf 11879456909) (lf 11879456909)) (lf 132503030833297) (lf 69825498701911) (lf 3424537)) (node (lf 2214830101) (lf 173726729863196) (lf 128108608659657) (lf 3457357)) (node (lf 24741763391523) (lf 114912455598217) (lf 9298240007368016167116) (lf 3359103))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234853) (lf 53332287348809) (lf 2072796)) (node (node (lf 15944596496389) (lf 1695830) (lf 15944596496389) (lf 15944596496389)) (lf 1343636) (lf 106389051217826615441096736) (lf 3227943)) (node (lf 4228128799) (lf 17114325175) (lf 132506789159081) (lf 3375457)) (node (lf 11342749829) (lf 1679437) (lf 110621361574202983892762670) (lf 1105987))) (node (node (node (lf 112710479126669) (lf 136350985551916) (lf 112710479126669) (lf 112710479126669)) (lf 7449468971) (lf 136904298930377) (lf 3162371)) (node (node (lf 47832446984211) (lf 15301640278) (lf 47832446984211) (lf 47832446984211)) (lf 104465886920854) (lf 7181492323) (lf 3506487)) (node (lf 14966841503) (lf 565315) (lf 130857723322538) (lf 3506535)) (node (lf 88858040197222780681601030) (lf 15906480269) (lf 1657386792662171728) (lf 16644104312)))) (node (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (lf 10920688686960707141640) (lf 101553310987325458780586000) (lf 811059)) (node (node (lf 1695903) (lf 12482953274) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 139103322218701) (lf 3162383)) (node (node (lf 7969822190145161576596) (lf 139653412798566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 1612349146651181094) (lf 3408201)) (node (lf 15100813465) (lf 113263121064070) (lf 130307900350637) (lf 3424633))) (node (node (node (lf 1630343) (lf 138548935098396) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 1613973) (lf 8523849851)) (node (node (lf 14026940553) (lf 16912449603) (lf 14026940553) (lf 14026940553)) (lf 16174686353) (lf 69825364418591) (lf 3195163)) (node (lf 85837127537679366701088780) (lf 69823216705591) (lf 132506789404841) (lf 3342673)) (node (lf 55528357437477) (lf 8560262138234951729288) (lf 9298240007367613317292) (lf 10200743943))) (node (node (node (lf 92919001391241) (lf 139649252048936) (lf 92919001391241) (lf 92919001391241)) (lf 130304007577771) (lf 48934106505241) (lf 69827243663423)) (node (node (lf 10268876933) (lf 15302516836) (lf 10268876933) (lf 10268876933)) (lf 30239992635415) (lf 123710025212113) (lf 3408169)) (node (lf 4228112407) (lf 140200551866543) (lf 8855486620552901755048) (lf 3490145)) (node (lf 15369347237) (lf 5436448781) (lf 140203907735783) (lf 1105999))) (node (node (node (lf 918820095555379332) (lf 12214362166) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702699) (lf 6376104027) (lf 3252619)) (node (node (lf 100066162565254) (lf 16912449622) (lf 100066162565254) (lf 100066162565254)) (lf 16711622839) (lf 1603340847750594628) (lf 3244349)) (node (lf 53328528793625) (lf 55530505183301) (lf 62129722712109) (lf 3244399)) (node (lf 127004935774371) (lf 647239) (lf 132507192107241) (lf 17046757502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24b622c84671025 0x24be24584b109b1 0x24c6209849109b9 0x24ce0fa85cb0a3d) (w 0x24d607a845b089d 0xb8a49bc1d70015 0x7c428f89398c3e 0x24de0e589369277)) (q (w 0x158249ec32304d5 0xb9249fc1d503be 0x1ec43ce49418de2 0x189c4a2c7af1287) (w 0xc3448686928f 0x252624d86528d0f 0xf3433e87990e59 0x12941ea494b8006))) (q (q (w 0x253e4628653129b 0x253c4a8c5a907a9 0x253e33688c50bb6 0x19f6001867f0cf9) (w 0x23c33d87ab0d41 0x155431a467f8006 0x25563dc86f092a7 0x1d944abc7b90edd)) (q (w 0x6fc0f885010a3e 0xc5431a495989e2 0x257617f863492b7 0x1e6a4afc30d06d9) (w 0x10c4275496192aa 0x259623a863692c7 0x1ec43d7430b8616 0x25a624c83d492cf)))) (q (q (q (w 0x9b413581af049d 0x25b62aa895a92d7 0x19c24b7c5930a01 0xc5c4b2497186ae) (w 0x25d607a88c692e7 0x25de2d381df0a1d 0x1e5634687950c41 0x2324278851f0ee2)) (q (w 0x18d4425854703e2 0x212a4bcc96d0622 0xb0c4bc497b92da 0x19c41a888990c8a) (w 0x19b42ef88cb0b82 0x25c4440894f11a2 0x25f63cd862692f3 0x28a4bfc6f10d2e))) (q (q (w 0xdc24c0c1930342 0x6c41094983856a 0x261e1a88670930b 0x189a4c4c49309b1) (w 0x1aa24c5c68d0f3a 0x1c6c344c08f0d12 0x263603a826c8d53 0x76446484f112dd)) (q (w 0x8ac49f8867036a 0x203249fc8cb045e 0xc3449f805f12ea 0xb8c0f381f11096) (w 0x226415f82c305ca 0x1d9c1ad83510146 0x1e7434b868d0de2 0x178c19c86270f36))))) (q (q (q (q (w 0x177c46587db118a 0x187c173468d919e 0x39c16b493f8a3e 0x25d6095832692df) (w 0x25c4440868d0ce1 0x253c46889790cda 0x1a5c3c986208d1b 0x253e23088c68f27)) (q (w 0x25e60e981e30015 0xf524c7c1f10a3d 0x1e843a249918b5e 0x1bca4c9c7bb0e8b) (w 0x196a379c7bb0f42 0x16744c849958952 0x265e25b84d89323 0x1a5e34b87410899))) (q (q (w 0x1e7a4ccc9570f35 0xac005499b8f42 0x1ede3dc87b6933b 0xb4a37cc6950df1) (w 0x1e843b9499f81c2 0x26860ef82d08ee7 0x144a4d1c7b70f0d 0x1ec43ac49a5887e)) (q (w 0x1d843af49a78f5e 0x26a629a86348ebf 0x25324d5c4a90cad 0x26b632a86570b42) (w 0x14424d7c5470c65 0x5cc07e49b18872 0x1caa4d9c2ef05e6 0x23c1e686a10f56)))) (q (q (q (w 0x1bc43dc86b2936b 0x26de3dc87868de3 0x4b24dcc4410cad 0x25e416b49bb82e2) (w 0x26fe3db8756937b 0x18da4e0c5350c65 0xaec30b49c385fe 0x271e15d822e938b)) (q (w 0x2a4e4c0e10889 0x1e843b449cb8faa 0x27361c4850c8ed3 0x273e23885590c79) (w 0xe2428849d1862a 0x2a4eac55113a7 0xc3411549d78f9a 0x2a4ecc2b103aa))) (q (q (w 0x1eac35f49db8fee 0x277622c86288d7f 0x1d9a4efc57107a9 0x1a3c3ad498b9316) (w 0xcbc45549e189ba 0xc9a4f2c33513c7 0x72c16849e786a2 0x27ae3d8876693d3)) (q (w 0xaac05149ed8f12 0x1d9e4a1876693df 0xf02360c6950d81 0x8ba4f8c405080e) (w 0xbb24f9c2ab0402 0x5ac05149f586a6 0x8044fa49f78506 0x27e61a780a293eb)))))) (q (q (q (q (q (w 0x99c13483f700fd 0x27f61ab866e93f7 0x27fe0cf847b0245 0x10d2500c4f10a05) (w 0x10d61e083bf070a 0xb42501c4710c71 0xd5c1784a0583aa 0x262e4c58a00940f)) (q (w 0x1892504c93705a9 0x1a443d14a0b8f3a 0x283e2ef866e941b 0x15e4508c4870ca5) (w 0x28560e782d09427 0x285e0ef85b10a1d 0xf5250cc1cf05ad 0x126c32b4a1b8b32))) (q (q (w 0x287e14480a2943b 0x28a510c23f04d1 0x26dc3b74a238402 0x8bc0d682308edf) (w 0xd641ad80a2936f 0x289e3db87ac944b 0x111250dc5a91435 0x154c3194a298712)) (q (w 0xcac0b58a1e9457 0x28b60b38a1f864e 0x27e2517c4b70ccd 0x91419249f9869a) (w 0xd7c1b080a2848b 0x28c639583cc86c3 0xb5a519c5c90bed 0x1e7c3144a3581c2)))) (q (q (q (w 0xcfc172468f8d1e 0x178c1568616946f 0x28ee30e86669473 0xa4451ec28b0649) (w 0x17f251fc5710bd6 0x13c42804a41883a 0x19e439483cc9487 0x30414280a28cf3)) (q (w 0x291621780a28e53 0x291e15f82af0145 0x28a524c5970a19 0x3ec05142ad855a) (w 0x29362ec85269497 0x28a527c53713a5 0x1c1a528c16d0182 0x1d02529c6a50f02))) (q (q (w 0x151c31a47418f72 0x295e0f8822094ab 0xb9a52cc1f10439 0x18aa52dc033006a) (w 0x3d44804a5d88c6 0x29860f882e294bf 0xec2531c4690c5d 0x1d8435d4a65882e)) (q (w 0x43c533c7a50d77 0x299c0884a698c5e 0x299e028846914c6 0x29ae14381b1049d) (w 0x29b60f6833b05c5 0x1cba537c07d04d9 0x1d44341c3cd0d06 0x1d460de82248e5f))))) (q (q (q (q (w 0x54a08cc1190455 0x14408a4a7180fa 0x1b7a53ac18314e7 0x1e3c35c4a7793d6) (w 0x1cb41e64a798dc6 0x29ee20b84dc8e5b 0xb5a53ec5330a1d 0xc341684a7f83be)) (q (w 0x1e843704a8183b2 0x2a0e18886348dc3 0x1894542c7671485 0x25864b0862a950f) (w 0x23c39c87a90d3d 0x1a4634886e29513 0x18bc371ca0d0dc5 0x18ca545c21d141b))) (q (q (w 0x5c40974a8d8a82 0x2a461608370951f 0x1472549c0e705a5 0x1a840474a9589e2) (w 0x1a5634a86bc8d43 0x29d235bc7a10d6d 0x119453d46bd88ca 0x29ee2e0861494eb)) (q (w 0x28a54bc18309b9 0x148254cc2b3054e 0x3d41724a9b872e 0x7f60fe89b2953b) (w 0x144a54fc2071365 0x19fa550c37d0af2 0x452551c0f101da 0x27843cf4aa581a6)))) (q (q (q (w 0x2a9e20b89e18c5e 0x18a2554c20105dd 0xec23d7c7af1286 0x118448049438832) (w 0x18f618d863c9557 0x13c452c8a770a01 0x2ab617f82f094b3 0xf32557c5a70a29)) (q (w 0xc3416747338e66 0x2ace23e84449563 0x19255ac9570db9 0x46e05d801f0236) (w 0x1c724fac30113e9 0xeb42258ab78e82 0x2aee2ef85269573 0x1e7e3cf87a10f15))) (q (q (w 0x1c4a55ec33905c5 0x19dc00147138f32 0x18fc33346778f52 0x2b06258844a957f) (w 0x2b0e0e4823f04cd 0x28a562c5750495 0x15242864ac78faa 0x2b2e20b85fc9593)) (q (w 0x2b362c9858d1221 0x2b3e20584050c2d 0x1e6a568c05f018d 0x18942278ad38e82) (w 0x27be15c89ee95ab 0x238c339833914c1 0x102c2048885109e 0xd541a980a295af))))))) (q (q (q (q (q (q (w 0x2b6e0b980a295b3 0x277a56ec5c10cc9 0x277e30b861907e6 0xbc417780fb1445) (w 0x102c203852e9447 0x2af60f38abc95bf 0x2b862ed859b0c29 0x185a571c17906e1)) (q (w 0xdc2572c53d0bbe 0x16b430a4ae786a2 0x22b425b889e95d3 0x14f44464aeb9142) (w 0x1a963c086a495db 0xd24529ca53011d 0x2bc614d82a315df 0x2bce0f885c90a45))) (q (q (w 0x2bd6204840509d9 0x250619c87b91281 0x1b1a57bc5e50cdd 0x624363c69f0f52) (w 0x17042984189811e 0x1b1e363808e95f3 0x2bee1a88975148d 0x2bf625f84bd1369)) (q (w 0xc9a57fc3510ce5 0x2bec5734b01825a 0x2c0e2b8866e95f7 0x18fc31389450ca1) (w 0x2c162ed866e928b 0x9aa563c89d158d 0x92a583c3f307ea 0x940414b0987a2)))) (q (q (q (w 0x17c568812507ea 0x20e3db879a804b 0x174c39587ab0ef9 0x8fc19243f5879a) (w 0xadc15480a28e57 0x13ac30286728553 0x1ebc3284605898a 0x27da3d7c63f0efb)) (q (w 0x90413449f78182 0x171415189b48483 0x892568c5f70bfa 0x19ec0014b0b8156) (w 0x2c3607a82e68cf7 0x23a529ca53068d 0x3d422646a58d4a 0x2c46278851e961f))) (q (q (w 0xd5c1b94b138b92 0x51e0a3812c962b 0x2b1208dc0390235 0xf41074ac58516) (w 0x17b620585ec841f 0x1322263c409098d 0x102c2f544c98812 0x84e01e82128bd7)) (q (w 0x17a2105c03d0415 0xf410645e98816 0x84601e8210841b 0x3fa4c2c2871309) (w 0xec07e40ff8076 0x10ce202843281fb 0x18a032c03900c9 0xe403340638072))))) (q (q (q (q (w 0x29462048a5080cf 0x19d2394c40b0e51 0xff420f435d86ba 0xe6601b8398883f) (w 0xe721cdc0370735 0xc4029439d806e 0x156018805480a7 0xe0a02bc03100ad)) (q (w 0x1004261438386ee 0x130620084c08987 0x174a2ebc4030bad 0xff421045d38806) (w 0x175620185d48843 0x7da0fcc03503f1 0xd40fd41f7806a 0x27fe18e89fe83f7))) (q (q (w 0x28da4f9c30113e5 0x27c5164a378586 0x28fe2058a3e945b 0x2a8a1fac40307e9) (w 0x2b3c4ef4aa38066 0x288e1838a2293bf 0xa340c6810005 0x1a2c00e40038d0a)) (q (w 0x76349801c8d0b 0x23a345c6a3011d 0x1a9c04746938d3e 0x1a7e35680b2811f) (w 0x342059c6ab0165 0x1b0c0b240d18d5e 0x59636281648d47 0xf320d5c6cd0355)))) (q (q (q (w 0x1cd41f243cd8e62 0xf9639b83e48d4f 0x15ba242c74d0909 0x1e5c310456f8ef6) (w 0x6ae3dc81aa8c43 0x1dd2355c78f0e45 0x1e3c3c646ad8f1e 0xf963c783e48d5f)) (q (w 0x1d22361c7610e49 0x1d8434f46c58ec2 0x1a163d886848d3f 0x1a9a068c7b101a1) (w 0x1ec424246a78f62 0x1b363d08720890b 0x1b92374c70d0dd1 0x1c3400e46e58e1a))) (q (q (w 0x5963868164803b 0x1a72349c7a90d25 0x1eac37e469d8f56 0x1c363d587108dfb) (w 0x28c233dc7ab0cf5 0x1e6438c47118f56 0x1b5e3cc86d68e33 0x1b2a340c7810d01)) (q (w 0x1d4c38a46cb8ea6 0xe3a980028e2b 0xf32047c753011d 0x1c2c36943cd8ea6) (w 0x1b6e38586da8da7 0x1c22382c70b0e09 0xde41cc47098e16 0xe6e1bc839a8733)))))) (q (q (q (q (q (w 0xe621cec3790739 0xffc1cd439987fe 0xe761ff839c8737 0xe7a385c7e10015) (w 0x101c1d0439f880e 0x1c8601e89848743 0x2a391c7d70015 0x1f7c0054725805e)) (q (w 0x1cd63f083d48e63 0x2a39bc7db0015 0x1ffc00547498f92 0x1d4e3f5800a8e9b) (w 0x2a3b0c7c50015 0x1f9400547758fde 0x1e063e8800a8ef7 0x2a3c6c7c10015))) (q (q (w 0x1f9c005478f8ff6 0x1e663f9800a8f2f 0x2a9a3d0c0991459 0x1c2c05147a988c6) (w 0x2afa3d5c23b047e 0x3fc08e47b1896e 0x28c09583288f73 0x13cc3c947c593f2)) (q (w 0xa9c15987c48fcf 0x117423488128f8b 0x26144a7880c930b 0x208423488d2929f) (w 0x22042348806930b 0x28c622c88d6945b 0x24b447a84611029 0x22242338806954f)))) (q (q (q (w 0x1e34230877a962f 0x231423188da9633 0x2c7651888da9637 0x2c7e46d84671021) (w 0x2c8639187310cfd 0x892591c31105a5 0x14ec3194b25837e 0xffc354839c964f)) (q (w 0x7a40db82209653 0x7b414b82229657 0x1b843c54b2d9546 0x17f2598c5fd165f) (w 0x7a45514b33853e 0x2cde2578670966b 0x299259ac1ed1669 0xb8a532c05108ca))) (q (q (w 0xcfc1618a37166a 0x2cee29d86349673 0x1ae259ec4131369 0x254443a4b3f8d56) (w 0x17044ac4b4190d6 0x2d0e022822092b3 0x2d1611984f90355 0x454087804b1545)) (q (w 0x2d260288224968f 0x2d2e02581870229 0x2d3625984bb1369 0x14825a7c1e70441) (w 0x1b343c54b5189e2 0x2d460f88b5096a7 0x2d5634587190735 0x1c425abc5c90cc9))))) (q (q (q (q (w 0xa142f44b598b8a 0x198c4c9844a96b7 0x14b414785ea96bb 0x28bc4434b5f8a4e) (w 0x2d8e17f82d096c3 0x28ba5b2c5350a1d 0x27b42fc4b678c96 0x2da601589ca93db)) (q (w 0xf525b5c7410d65 0x5cc07e4b6d910a 0x79c5b7c2ef05e6 0x2dce2b885e896e3) (w 0xbcc06980eb0221 0x88c0da81e705aa 0x6fc2804b75844a 0x1b9434a8b7496ef))) (q (q (w 0x2de63b6850296eb 0x2dee21086790e71 0x2df61ca85c10a4d 0x2dfe01980310221) (w 0xbda5c0c53111c5 0x2a6217bc1e701d6 0x2e0e1ba836f06aa 0x14a25c2c9a30bf1)) (q (w 0x2b225c3c21d03ce 0xd043334ac9870e 0x15ec27985008683 0x2e2e2e486629713) (w 0x21e40ee81cf0f1d 0x2e3e19c8664971b 0xb3a5c8c355148d 0x213c1ea4b9383ba)))) (q (q (q (w 0x2e5e2e68664972b 0x17f42fc841316b1 0x192c25d834096b3 0xa8c20e869e8683) (w 0xdec3c9469f8096 0x100c20086629733 0x1b1e363818a9737 0x2e760ab81590ccd)) (q (w 0x17e234fc1870d3d 0x9e413e821d09fa 0x100c2fd44fd8536 0xbe41694b9f87fa) (w 0xcc01881129743 0x2e9627c85209747 0x2e665cc82c310fd 0x1cb25d3c0510441))) (q (q (w 0x19ec33e86a10b8e 0x87400882228b8f 0x2d6420e86a09753 0x61426e4b598bfa) (w 0x2eb607189ca9757 0x14025d7c2f905a1 0xd0c3504bb18372 0x3ac1784bb3868a)) (q (w 0xa541b84bb5889a 0x2ee60258224976f 0x254648888df12a1 0x16bc5ddc8e707a9) (w 0x16d45dd4bbd8b46 0x60408a4bbf8b56 0xa741124bc18096 0x25465de89509787)))))))) (q (q (q (q (q (q (q (w 0x107a5e2c8ef07a9 0x17e42fe827b1512 0x2f1e1ab82ee9513 0xcf41724bc985f2) (w 0x1140e082249797 0x2f3e16182e4979b 0xb920e3c6cf038d 0x872367c2e3166a)) (q (w 0x291a5e8c1b703d2 0x1d42302c3710c0a 0x2f4433e8751808a 0xdd45c8836e97a7) (w 0x1d042274b9185f2 0x2f5e19f884497ab 0x237445b87e91369 0x2ec627a8bb097b3))) (q (q (w 0x2f6e1fe84030bed 0x135252dca5b0f9d 0x275a5eec3fd0802 0x78c0ef8bdf83a6) (w 0x12525f1c2d117c3 0x171433244958e5e 0x2f9602883ae8e5f 0x2f9e0bf80f10225)) (q (w 0x2fa63fe88c11369 0xa925f5c0ad0229 0x7ec10f46ef8dde 0x2fbe103852897db) (w 0x2e5c4da4bf18a7a 0x88a5cbc7111766 0x20ac4da4bf385c2 0x13d433e4bf58f86)))) (q (q (q (w 0x176c3364bf78e5a 0x71e33b81c697f3 0x2f2e16180f11795 0x13fa536c2c314d9) (w 0x9d41fa4bfb89e6 0x9ec13a821c97fb 0x5540b084d897ff 0xdd41598a2482c3)) (q (w 0x177430a4c0186de 0x300e2798b768bbb 0x1a2a4c6c2b31319 0x2a72602c33d0676) (w 0xcfc1618b670de6 0x301e2b587928de7 0x1cda604c2ff05a9 0x1dd2605c82d01c6))) (q (q (w 0x2f7a606c83901c6 0x77c5574bdf83c6 0x303e147820a955f 0xdd2608c59316ed) (w 0x2df43314c13856a 0x2df63a087b70896 0x304a60ac4b70cc5 0x1adc3ad4c178622)) (q (w 0x112c55b83b09833 0x198c4d185f6956f 0x306e18889a09347 0xade15b842915d1) (w 0x10a63bb86c50895 0x1bde37b86c50899 0x2ba607a846105d2 0x1a6a60ec1bf14b1))))) (q (q (q (q (w 0x19ea34dc3830e1a 0x296260fc2c5058e 0x30860df829f0b12 0x308e07980ef0cfd) (w 0x292a601c5831805 0x2b6417782f10412 0x18743324a4b8606 0x11406b8114984b)) (q (w 0x1aa63548398984f 0x1aa2614c3110c6d 0x1aa628f851d03de 0x30ae1cc87190e59) (w 0xab2616c37d0779 0x6c412542ad857a 0x1c5c1cc42bd850e 0x224a618c67b185f))) (q (q (w 0xeca619c87d0c8a 0x7645584c3580a2 0x30e62d18654986f 0x30ee0f181d31395) (w 0x44a4c8c89d1321 0x14453cc22514f2 0x26464c88654987b 0x43a61fc6c50eed)) (q (w 0x22744a64c418306 0x2dae5b5844e929b 0x227a621c2fb03f9 0x74c4e94c4588be) (w 0x31262388632988f 0x1952625c4711131 0x29e2626c89d1436 0x16844a64c4f81ea)))) (q (q (q (w 0x18da628c6550cae 0x3a44e54c5388da 0x31561cb8bd49397 0x1142586c1f11619) (w 0x315e1d8811309a2 0x1bc617386f10221 0x65c62cc2b906e9 0x10a6214851c98b7)) (q (w 0x28cc3b7c76f0a39 0xd6c2634c5d8b92 0x15c462fc66d0cde 0x31744568657129a) (w 0x22642788417072e 0x22842a785591146 0x31344538a83143a 0x253644f86550af2))) (q (q (w 0x11c44e18c2110f9 0x145c4a688470abe 0x31444318c4d114e 0x253654189911146) (w 0xce4280861f1539 0x1b7c1b7895513d6 0x29e411281790dba 0x79c4d946df81ea)) (q (w 0x17f43c886e5043e 0x30a431886df10fa 0xa7c0df8051082e 0x150c2a088471132) (w 0x2644451894d114a 0x314432a88630af2 0x202422d8c4d114e 0x1f54541889f12e6)))))) (q (q (q (q (q (w 0x2a324a6ca1d1142 0x16242fc499188e2 0x29e620b85fa9367 0x195a546c4af0cd9) (w 0x150c31a4c4d890e 0x31863a0844a98a3 0x25944044c638eae 0x183c14285ec98cb)) (q (w 0x255c28e42858c32 0x31a62a98c4898cf 0x3d4635c45b0899 0x2cf620e8b3c98db) (w 0x8aa637c6490cc5 0x36c1694c71852a 0x140c0208c2c81b7 0x31ce32489b4985b))) (q (q (w 0x2d5c33486471699 0x284c2fe4c758b92 0x31ce3238c729427 0xb4a5b4c1cf16d1) (w 0x186c28e4bad975a 0x105c26d4c7796ae 0x30fe61f845098f3 0xb5a63dc5df0a61)) (q (w 0x6d45d74c7d836a 0xb42640c50118ff 0x115c5b54c83836a 0x15a42ea4b6b872e) (w 0x1eec640851d157e 0x1d141a389eb0d5a 0x1e1438387430e8e 0x134434486a508a2)))) (q (q (q (w 0x13c45b5811302fe 0x10644538a551146 0x115c3e9889b082e 0x7bc1828051072e) (w 0x253445581f110fa 0xec45ea871c868f 0x1441cb8457068e 0x1a543618c56868f)) (q (w 0x1e6c3d387a50e82 0x115c1a388a90c56 0x1df21a3c051072e 0x311444c47078c36) (w 0x161445147438ab2 0x19444d384d48efb 0x2dae1cb83b0934f 0x106c5b58b530bf5))) (q (q (w 0x79c291441b809e 0x14be2a1852e96a7 0x16144318c1b1145 0x306e4a688ab0b1a) (w 0x93a622c1831311 0x28ca62bc2670ae6 0xe5c62e4c81882e 0x229444c84f1082e)) (q (w 0x22ac2c285430ab2 0x17144da4c5d929a 0x186c3284c858b9a 0x18d2644c4ff190f) (w 0x32361848c8b8a9e 0x27f2647c16905e1 0xc244a94c918c06 0x1f5462189ca8613))))) (q (q (q (q (w 0x30241138bc69887 0x228462e88ad1886 0x18dc185846d113e 0x3234451895d05fe) (w 0x30261cb844e978f 0x228261dcc3b16c5 0x2da45d74c4388da 0x272a5b4c8631742)) (q (w 0x2e8417f87d5153e 0xe8c61d855f0616 0x312c4538bc712ba 0xbca54fc2ff0c6e) (w 0xd1e0f3834701d6 0x1dc44f58c1116d1 0x22641cb83470a42 0x2534455889f09e2))) (q (q (w 0x22942a9896d108e 0x2954451895d0a76 0x18dc62182ff153e 0xd1e17f8c6505fe) (w 0x18e254fcc6309a9 0x5e41b54b698a6a 0xc746324bc78672 0x121c2224c3b9012)) (q (w 0x37408f4c4386fa 0x1df44534c4b832a 0x253445585550a9e 0x317664185008efb) (w 0x2e165ab85c91709 0x19f2631cc1f05cd 0x2fcc0894c6581aa 0x13625f9c6950dca)))) (q (q (q (w 0x31aa4dfc667137e 0x2bac51787bd0d8a 0x21f461d80f51142 0x22ac31f865d068e) (w 0x307c35047bd929a 0x31ae29d8aba95d7 0x1ab4173861f0a41 0x113c3a587470df2)) (q (w 0x1ab607a845f072e 0x7c461d8899113e 0x30a23a3c34710fa 0x1d1e3a38c8d88e2) (w 0x444649c0d305a5 0x1ad44f58c5c992b 0x229c0288c1b192a 0x264429d88a31132))) (q (q (w 0x229461d86351352 0x116c188861f0e8e 0x21f461d80f51142 0x227c1888c53068e) (w 0x317610b81108d6b 0x19fe0f681e90cfd 0x44c2fe86af0d71 0x32660c382a3192f)) (q (w 0x13f433084b915dd 0x2a741d985f718f2 0x1a4435586af0eb6 0x1acc35c86b712aa) (w 0x117c20b8c990226 0x2bc227ec0f500a2 0x1d0454e844d096e 0x325235bc0f512aa))))))) (q (q (q (q (q (q (w 0x17f435b86b30622 0x14422f84170d5e 0x161427e817f01ea 0x14d4451894d1156) (w 0x14ec45385411132 0x227c5418747114a 0x1f4c1a3887d0d6a 0x1c4235bcc3b1136)) (q (w 0x19442e28489091e 0x2bbc31f84b71346 0x2a7417381ed0d42 0x5fc35b86f50f6a) (w 0x226c20b8c9909fa 0x3d435a87d3112e 0x117c028834710fa 0x30ec44f85411132))) (q (q (w 0x229c29a88a30b0a 0x1d1c4528a830a76 0x30a227ec94d1156 0x13f627e88a108da) (w 0x1be408981571539 0x114235ac0f50d2a 0x115431b46b7872e 0x1d1e34a81128deb)) (q (w 0x2daa3dac33906d9 0x5e420b8113167e 0xdd44538899114a 0x116c4a989cf18a2) (w 0x21f4188889f01ea 0x13f44238c3b068e 0xc6c31b489b852a 0x226c4508af188da)))) (q (q (q (w 0x18f244dc4fd108e 0x211c61d84550e86 0x2e14453474389fa 0x18f445285550efa) (w 0x211c18d846d18a2 0x2534455863f09fa 0x68451288ad192b 0x1f541b683750672)) (q (w 0x211c18d889b113a 0x105c64b4c9b89fa 0x1df4453889902f2 0x18d44a989cf06ea) (w 0x326c450889f01ea 0x30ec1a3887d0e86 0x13f4423831b1136 0xdbc52886708e87))) (q (q (w 0xae4155831b144a 0x63419a88288efb 0x218c15c82ab0146 0x1d0c3ea889d0562) (w 0x253445584fd108e 0x132c3de889e939f 0x1ef464a88a08f7b 0xc6c44d836f0672)) (q (w 0x1f5444e877d115a 0x273c27e88470e86 0x314439082668e87 0xcd443181d513b2) (w 0x289462d80b51052 0xc6c3be837506da 0x22ac44e87d5115a 0x13f44238347129a))))) (q (q (q (q (w 0x20a23dec7430082 0x218c0e58335175a 0xd8c14689d90456 0xd1c1b6837502d6) (w 0x1ef432e87430082 0x253445584fd108e 0xdbc19c8b84868f 0x306c19a8829031a)) (q (w 0xae445388630146 0xa5415d82b10556 0x18fc44e87d5068e 0x22ac27e88470f7a) (w 0x150c4ad4347929a 0x211c1a388a50e87 0x13f4423831b09fa 0x13f63b3862a868f))) (q (q (w 0x136a3dec3970895 0x19ba3eac0ab014e 0x226e2ef866d02ee 0x253605480ab0bf9) (w 0x29124e7c5990ca9 0x28a522cae51136 0xc341164bad831a 0x65c5d6422d8576)) (q (w 0x306e2d4865a975b 0x14cc4bb4c3b8956 0x32562ef852892ef 0x325e18380fb0245) (w 0xe0a64dc7670a01 0x291233bc6770e1e 0x226c5078a4706b2 0x226e2ed89fc8e1f)))) (q (q (q (w 0x291624584b309a9 0x327609b813d09b9 0xbd264fc4670c51 0x2b6405182f581f6) (w 0x328618c82b90556 0x13525fbc4f317ed 0x12cc26c4ca3882e 0xe7c55d4ca58916)) (q (w 0x32a664d862a994f 0x31741734cab8c3e 0x9062cd824098bb 0xd8a656c1d305a1) (w 0x2102657c09f0142 0x452658c8ad0666 0x286a659c05108ca 0x186c5ae4a1b91d6))) (q (q (w 0xe5c22b84b70852 0x2d76016800a8853 0xbca418c83107a9 0x17642984cb5840e) (w 0x102c204866c996f 0x1a8425d86669973 0x16145214cbb9766 0x32fe2f1866e997b)) (q (w 0xd2c1b64cc186b2 0x4a624181289987 0x120e0e581d70f31 0x1d32662cac50ce9) (w 0x274a663c1cb03ae 0x75c3c64cc983b2 0x3336074800a9997 0x333e01d803d05e5)))))) (q (q (q (q (q (w 0x1e323b7c76f0bed 0xe5c4094cd181d2 0x3d461f851c99a7 0x75c3c74cd5872e) (w 0x1d6c26b4cd78396 0xdb41ac8bac99b3 0x8d42b74cdb86ea 0x18fc33142358b86)) (q (w 0x337625b844a8adf 0x337e1bf83811295 0x136a670c4f11535 0x3a416a4ce38832) (w 0x339e0eb82d099cb 0x1962674c5c90851 0xd2c17744ab8956 0xe7e01f839e99d7))) (q (q (w 0x1952676c4b710a1 0x33a44284cef8b3a 0x1abc57c85f699e3 0x33ce25b844c95f3) (w 0x33d62c482990bf1 0x30ae25b84b31855 0xd3419581af0495 0xfe40a2812c99ef)) (q (w 0x96c1318327018e 0x1ce039802d0042 0x48a12dc8f307a9 0xfe6049805f01fe) (w 0x310267cc1f10d59 0x1952620c0f508b6 0x2cfc0894cfb8b42 0x2cfe20c81870762)))) (q (q (q (w 0x37c67ec1d705a9 0x3406372821c99ff 0x1882681c23b0649 0x11457546218df2) (w 0x6c41064aeb8096 0x54c03c874c9a0b 0xd1e1a388a89a0f 0xf521d0c03f0741)) (q (w 0x22741ea48a991d6 0x342e43583d49a13 0x2efa5dec59d1779 0x24c3d04bbf8b42) (w 0x2d065df8b408f43 0x2b22594c0371651 0xb245a24ac98b4a 0x33262a88cc8968b))) (q (q (w 0x2fd20fec00903f9 0x23c45f44bf5905e 0x19de1bb867697d3 0x10d2615c4011855) (w 0x10045a6443593e2 0x1c963928b2093e3 0x308a57ec40115f9 0xd433f4b218066)) (q (w 0x2cf61fe8b3c8cff 0x28125a6c4031909 0x117c66a4a05861a 0x32161bb8cde9847) (w 0x2baa59fc465167d 0x100c2e34aeb8062 0x326620e8c988b8f 0x2b42544cb9f1511))))) (q (q (q (q (w 0x2e6c5cb4ad197b6 0x16e41e885be972f 0x16fe18a8c8a8b73 0x2cfa615c3791855) (w 0xa8c20d404d809a 0x2cfe0258c988837 0xcb2544c0351511 0x166c5e2432d8ae6)) (q (w 0xce43384c998b5a 0x337e2d9851299ab 0x2dda686c30305e1 0x2f12687c4f109fa) (w 0x270a688c5a50b2e 0x154c5014d1388da 0x345e02881129a2b 0xdbc14180bd15b5))) (q (q (w 0x2db2141c03906ea 0x2b6e32a8c3b0b32 0x2db268cc4870f5d 0x9b468dc5ad0b36) (w 0x218415a81dd00f2 0x2b6c449887d0662 0x65c03881529a3b 0x347e2b9832480e3)) (q (w 0x185c6878aed1565 0x2c5c311830d108a 0x34860e7878095db 0x224a691c4a716d9) (w 0x165c2874d258952 0x8f611e826a9a4f 0x34a619282490f01 0x34ae4fc82470651)))) (q (q (q (w 0x27e4696c2470649 0x22545128b049a5f 0x2d82698c7d1110a 0x2d8664f879b0f6e) (w 0xdf41da8c351101 0x2d8440343b5881a 0x225431f8375061e 0x2025b0c3391112)) (q (w 0x5bc167814b004e 0x291c15a82bf06ca 0x39c3e8888516c2 0x30d6253849d1a4a) (w 0x34a4699c1e305ad 0xcc42c9887d1116 0x21841878b170f5e 0x121c61a898306de))) (q (q (w 0x348c24e8d2501ce 0x2c8c4484c35912a 0xdd261ac0e7186a 0x34c61888d31057e) (w 0xdd41b782bf1449 0xad419888609a6b 0x103454684d49a6f 0x1d7c32885790c2a)) (q (w 0x18bc3ce87a512ce 0x34d41878b171a6e 0x21f46198d311122 0x30d432e8afb0bb6) (w 0x193c24387d1110a 0x12744448d231a4a 0x15e411e8860951b 0x224458b87af0662))))))))) (q (q (q (q (q (q (q (q (w 0x330444a82d30622 0x5145238d2b10fa 0x6545d681970292 0x1f444428a8d031a) (w 0x348c69280e7090e 0xd346964149893a 0x2a360478782847b 0x61c619c04b0225)) (q (w 0x199c13e8662986b 0x34962ed86729a47 0x3472695c5990cb1 0x34b60a4814d0256) (w 0x5240a68d2f025d 0x2db444287d10146 0x5240a980811a5a 0x34be0e982d69a5b))) (q (q (w 0x224c430833110f9 0x5240a983f70956 0x9143c044ab9a5a 0x12ac4fc812b0146) (w 0x1ec0a687d1110a 0x39c696814902a6 0x2d846948b6c80f7 0x54c03b865d057e)) (q (w 0x1ec0a480e700e2 0x916430833110fa 0x914448831106e9 0x258a122c07b057e) (w 0x52404982450992 0x2db2122c65d00f6 0x1dc12288931a56 0x1ec0a480e702a6)))) (q (q (q (w 0x225457d812e848b 0x24c073814d048a 0x5243e8888500f6 0x1ec690896e80f7) (w 0x346c49e42459a3a 0x22144fc8075029e 0x1ec15a81490fa2 0x1ee03d8983048a)) (q (w 0xca40a18d1b04d5 0xc441b641438476 0x22342f08aec848b 0xc3442281bf1486) (w 0x2c5c317879d13d6 0x222c122889105a6 0x15e41f783eb0b4a 0x347c5b681490282))) (q (q (w 0x6540cc814310c2 0x1ec5d6818d148e 0xdb20a1c7d1110a 0x1f44442818d148e) (w 0xee455944ab80f6 0x185430883b5088a 0x28f44488b17100e 0x1e94361830d108a)) (q (w 0x22244038891193e 0x2eb40ca8141148e 0x6340cc87d1110a 0x5240a1807b0956) (w 0x18420a1c4ab0622 0x287a0a4c61707d6 0x50c0cb87d1110a 0x2c4585414380f6))))) (q (q (q (q (w 0x72c0eb8780876b 0xcc456d88928773 0x3482255c14310fa 0x25bc25588611a3a) (w 0xd9c54941438286 0x27b203dc07b0286 0xd3419441438b92 0x258e1a883248957)) (q (w 0x2d224f6c99b0c4d 0x135250fca630dc6 0x192425986630be2 0x2b6e2528b6c947b) (w 0x250a576c33f05c5 0xfcc32b4943809e 0x141a58bc6551617 0x16cc1ea4b618b0a))) (q (q (w 0x34760e7896e9a37 0x346a690c0f51a2d 0x105c5984d1b8b3e 0x2a143134d299692) (w 0x34ae2538152950b 0x87a696c5851289 0x2332698c27b04ea 0x50c5214d3799f2)) (q (w 0x280e501839e8287 0x102c204866d11e5 0x34ee18689e89a73 0x128e0cc84a309d5) (w 0x34f6203840b0a61 0x27642ab811b1825 0x46e116830d1562 0x25fe161897f15d9)))) (q (q (q (w 0x23cc28b862115ad 0x22140f882c312fe 0xb4418882f911d6 0x13c408d884f0c8a) (w 0x2e0447785a711be 0x93c12681af0362 0x2841e9840b113a 0x124c418424f880e)) (q (w 0x67c0ca88db0c43 0x18824bfc3d3079e 0x13ac19188db029e 0x101420483cf06e2) (w 0x235a191c48707a6 0x11a4089862181ea 0x5e44bf881100a2 0x25bc4184b818646))) (q (q (w 0x259c5c086509a7f 0x189c3d3879d0d2a 0x2b7c29e88c50c7e 0x82c69c88e311ce) (w 0x23bc2bc80a1042a 0x239c127823f110a 0x13ec2de826504be 0x2b3a5c0c3d3079e)) (q (w 0x118446b4d418a7e 0x2e046a0884e9a87 0xf3c27d85bd04be 0x2e0647188e707a6) (w 0x169c29982bd15bd 0x101c2934d4187a6 0xbe41b64d458816 0x23ac5c08d478696)))))) (q (q (q (q (q (w 0x16f412f824f11be 0xf3c47388e31a82 0x14ec2934b8187a6 0x101c2058b811a83) (w 0xb9a5c0c8e711c6 0x19dc6a4c2c701da 0xf84191897f1022 0x7c43ee863f0ca2)) (q (w 0x10242058afe8647 0x2ec40e083229a97 0x27ac4b38a4309fe 0x189c3cd879d12aa) (w 0x145c47585610746 0x352c47988df09e2 0xc441684323909e 0x99408d83231a9b))) (q (q (w 0x145c6a388850e42 0x15e4131825f0b4e 0xb5c074870a8237 0x93c08d8b8084cb) (w 0x97c56788ef11ce 0xcd469f411b91ce 0xc8e1e983cf049f 0x121c418819909d5)) (q (w 0x10241e78651066a 0x1c8631f83d3080a 0xc8a567c2bb159d 0x46c435824b035e) (w 0x46e05083d311de 0x1d0446b80f51811 0x2214408879b08d2 0xb4417d83130c4e)))) (q (q (q (w 0x155c2aa88c511d6 0x14fc56f4acf959e 0x23aa567cacf11c6 0x34f44718a851a9a) (w 0x2b3c42781bf0af2 0x254412582bd035e 0xf4c08d8bbf1682 0x1c2a08dc8e70142)) (q (w 0x34ec18682d103ae 0x2b3e015870a857b 0x2b7e2a581d90459 0x238a5c0c52711c5) (w 0xaf44274d3d950a 0x353e0ea896e9a8f 0x23ca6a8c3570ce5 0x191431f8d0906ba))) (q (q (w 0xf4c20483cf0816 0x2e8467c888486bb 0x20440d180e711ae 0x27c04b84cb12e6) (w 0x354c23688da9aa7 0x185c31b8553118a 0x102c15a8c170622 0x35044714c17880a)) (q (w 0x239c203840b182e 0x29644714c179a8e 0xa544ae88851a8a 0x15e4202840b0c2e) (w 0x2c8a6a0c86b037e 0x32bc32b832b028e 0x9161228cb9013e 0x3f2657c34b0649))))) (q (q (q (q (w 0x7940d682f3022e 0x27c5b182d30056 0xbfc31b84fb042a 0x16f46a08609048a) (w 0xf4c1e784fb182e 0x45e6a3811b11ce 0x45c46f85471505 0x6d4191411791ce)) (q (w 0x189c3d386e5043a 0x32b4567424583e2 0x2a0e17c8ba1175e 0x2212567c19f15e9) (w 0xa545c082451506 0x101c202840b0c2e 0x169c5de88ef10d6 0x45c4758d4711ce))) (q (q (w 0x2a0e0da896e848b 0x115457ac49b09cd 0x18925c0c4050812 0x290c4f5879d163a) (w 0x2e045054b1d91be 0x238c5218b1d13d6 0x21ac2de81bf1a8a 0xf3c2058617056a)) (q (w 0x237c2bc83d3080a 0x2e062498d3e963b 0x82c0038d1d13f5 0x28404b81b5175e) (w 0x91458e4c17842a 0x45c4758d4711ce 0x1e40ee8266848b 0x194424988310e16)))) (q (q (q (w 0x2c6c312879d12ce 0x2c761e983cf11b6 0x20c4028813d0229 0x5e44bf81991022) (w 0x121c27384eb08aa 0x1e7434a89670ca2 0x101420483cf0f4e 0x2c74313835d07a6)) (q (w 0x354258ec8c506ba 0x2c726a0c4090816 0x102c29e8531040e 0x31fc5214b1d880e) (w 0x238c313879d13d6 0x11ac2734b1d963a 0x102431f8651090e 0xb0c44e4c7f880a))) (q (q (w 0x2b5e4428d4b15ae 0x31fc3288b8111b5 0x23cc31f83d3079e 0x158452181b515ae) (w 0x1e6c4aa821511c6 0x237c3ce89eb12ce 0x99460b81b295af 0x34844084b81836a)) (q (w 0x11bc22a817911ae 0x101420484e709d6 0x1ccc3828336982f 0x140428384f306fe) (w 0x22c41fd831f1702 0x351c08d860904a2 0x239c29e88c50af2 0x1ec446b4705848a))))))) (q (q (q (q (q (q (w 0x1224382889d067e 0x121c60b88db0926 0x2c74442863f0ca2 0x15e408d8d470c12) (w 0x14f4462811711d6 0x2b5c69c824511ce 0x1edc34a89eb12ce 0x2c743cd87a70f3a)) (q (w 0x23bc1e983cf0b7a 0x351c122860911be 0x23ac47385790236 0x45c4758627022e) (w 0xb841d382208237 0x12dc517844d0896 0x2b5e24d8c168e0b 0x2c6c30d870511ad))) (q (q (w 0x14f45bb8507118a 0x1d043db86e513d6 0x1e6c3d3879d11c6 0x6fc46d8627150a) (w 0x2c763d2862a8e0b 0x2b5c46b86bb08ba 0x231429e8d3c9703 0x32e447987051702)) (q (w 0x237c0df88eb110a 0x305e0df8a849703 0x235a63fc0e11741 0xa741d389f10896) (w 0x79c10e8221052e 0x300c283837f0a62 0x1e743a086e513d6 0x2c6c315879b0f4e)))) (q (q (q (w 0x1f74203840b11b6 0x101e0df88c51162 0x2ec414b829d1641 0x27ac5928113184e) (w 0x1e7402886950dca 0x5e431588110f4e 0x139c275845d08de 0x128c24d883111ae)) (q (w 0x238c29e88c5080e 0x2e046a088f3182e 0x10241e7811b1682 0x22c41fd83d3080a) (w 0x45c4758d470af2 0x45e46f88e7048a 0x46e0e781dd0e15 0x1424435832311dd))) (q (q (w 0x91408b85a7177a 0xd2c1b7411791ce 0xcc44188d09032a 0x9161e983cf066a) (w 0x1362191c1170ca9 0x101e25b8a2f178e 0xce4203897f06d5 0x912203c63f145e)) (q (w 0x21ac19188ef0606 0x10142058615056a 0x892122c11711ce 0x1524462805104ae) (w 0xa54390859311be 0xad44358d4111e6 0x1e744b387a70dca 0x252447744a38c56))))) (q (q (q (q (w 0x91440884a31293 0x101408b840b0c2a 0x39c5d044a391ce 0x23ba5c0c83112ff) (w 0x45c62284d91422 0xf4c1e78b810306 0x350c31587a50ebe 0x28466a088f3096e)) (q (w 0x235a5c0c65511dd 0x294a508c8111422 0x236a529c7dd07f6 0x20446a184a31422) (w 0x2d9c46b4245848a 0x189c3cd87b7067e 0x2042251c8851a72 0x152451a88c500a2))) (q (q (w 0x88c0da81bf11be 0xad44358295043a 0x237c2c987049423 0x28440f888e30a66) (w 0x1e9c37282b510d6 0x1c166a588f30c4e 0x12dc5e3c2e10899 0x14f458d88d7145e)) (q (w 0x1edc3a081f111c6 0x23cc31f86270f36 0xf3c2518d091a96 0x91444284cb07a6) (w 0x101a58dc8e711d6 0x1e6c3db8459061e 0x23cc31387a50ebe 0x235c26587051a96)))) (q (q (q (w 0xf4c1e784a31a12 0x101e4738245110a 0x307c11080170221 0xd0c1a28cbb15d6) (w 0xfec17382e9186a 0x1884382c8b10fba 0x2c6c2038811163e 0x34246a588f30c7e)) (q (w 0x1edc34a86e50946 0x189c3cd87a712aa 0x91444283d3079e 0x2bb2203c4cb11d6) (w 0x1b9450844a38586 0x2e02508c6270f4e 0x2842203c117080e 0x221429988e303e2))) (q (q (w 0x23cc4a387209423 0x284446f85931972 0x18544a482b510d6 0x102c122840711b6) (w 0x23ac08b88e7080a 0x213c15d8614848b 0x239c202840b048a 0x7c41744245822e)) (q (w 0x1c8654e88d6880f 0x239c202840b0c1d 0x183a122c245022e 0x101420582450a8e) (w 0x235a4a3c11711ce 0x14ec6a2494999f2 0x912508c24511ce 0x3cc5294aed92ca)))))) (q (q (q (q (q (w 0x34c42288a2f1286 0x1edc37286c30662 0x1db43b584290e82 0x13c4608835d0eca) (w 0xe5c0288465037e 0x3ce25b8cf9110a 0x23cc079832311dd 0x237c67c88851a82)) (q (w 0x238c2aa884f128e 0x183c2a988c50a76 0x91430a82b510d6 0x239c20281170816) (w 0x3ce46b8aed1022 0x213c67c8d131109 0x3cc46d88d70aaa 0x154c462853b11c6))) (q (q (w 0x102c20281170c1e 0x2b3a191c8e7048a 0x236c191881108f6 0x2312079c24501e6) (w 0x20442a988e31292 0x183c4428a11109e 0x102c182831b063a 0x91408b88e7080a)) (q (w 0x5e41ba40f381e6 0x6c60d8820a822f 0xdd2122c1ad16dd 0x2a4c08d81a30582) (w 0x28404f809705a2 0xc4410a80f30bde 0xc8e1888c5312e6 0xb3a1aec3170c6d)))) (q (q (q (w 0x4c4096476b81be 0xac3d5824a91c7 0xf4c5d78ba1035e 0x1f84050809f012e) (w 0xdaa04bc34b064a 0x2e3c17847ab832a 0x43c49880eb169a 0x1f741a08183194a)) (q (w 0xd0632580f31162 0x2f041a08a1d11b5 0x2e84069897f1062 0x1edc34a875f05f2) (w 0x18bc3cd87a70f4a 0x22741e983cf1a86 0x23bc65c88f3012e 0x204204bc32311d6))) (q (q (w 0x136204bc09718fe 0x267a1a0c13d026e 0x2bd446d47dd861e 0x101420484551462) (w 0x1e9c34a8ad68fc3 0x139c235862f118a 0x221420284090936 0xc8c47587e1012e)) (q (w 0x19cc47948c591de 0x10242058339067e 0x235c5b38d3891cf 0x18bc3cd87b711ce) (w 0x25c44288c511b6 0xc8c47588ef0fc2 0xb6c16e870491cf 0x1e6c3db89550c3a))))) (q (q (q (q (w 0x18bc3d386e50d2a 0x25c44288c511b6 0x23cc19188eb0fc2 0xf3c4738d0915fe) (w 0x23bc205840907a6 0xb8467988d68e0b 0x236c317879b0e82 0xc8c47587e1118a)) (q (w 0x102c2048aff11e6 0x239c68488ef110a 0x251e04b83d3079e 0x1c144a3862105cd) (w 0x2214317879b12aa 0x23bc19188eb0fc2 0x36c0964621812e 0xc9c3108811061e))) (q (q (w 0x239c684809f0672 0xc9a310c3d3079e 0x4b408d870599ee 0xf4c18780db05a2) (w 0x28bc46b4947813e 0x251c40887210c3a 0x342457f88f30c42 0x1e6c4aa87b711ce)) (q (w 0x1f8446288db0c5e 0x102c4778097110a 0x23ac1e98409079e 0x17cc11240978646) (w 0x51c4a282d7036a 0x236c57584eb090e 0xd9c46b87b1097e 0xfec04f84050812)))) (q (q (q (w 0x1c843d386e51162 0x173455f888512aa 0x189c3cd87b70cca 0xc8c47580970c7e) (w 0x237a079c0f30672 0x1c2c43581d31822 0xb44169802b0236 0x187c3ce89eb01e6)) (q (w 0x189c3cd89550e42 0xd44442809711e6 0xc8c47583390696 0x46c12540f39022) (w 0x28605083d3035e 0x27c096832512de 0x19fc17340f381e6 0x27c079812e8647))) (q (q (w 0xfee18f812e81e7 0x251c684409f813e 0x3cc1e983cf013e 0xf4c1998d3e813f) (w 0xcc4435811b079e 0xcaa079c097113a 0x992202c0f3013e 0x3cc08d8405047e)) (q (w 0x21ac12780968237 0x25e1e783d30236 0x25c0508cf70651 0x27c1e980f30236) (w 0x1b440e24097909e 0xaf404b40038006 0x27e2be8b96812f 0x28616a81cb0015)))))))) (q (q (q (q (q (q (q (w 0x2eaa079c6870e35 0x12dc37b411b883a 0x12a42528830849f 0x20fc2538bc484cb) (w 0xf6c26d42bd84ca 0xdf41df43cf89b2 0x101605d806287a7 0xeea204c03d0a59)) (q (w 0x314117440b8716 0x8c1c940c5817e 0x15f604b83d48047 0xf52310c0971359) (w 0x54a1eac0971606 0x1f41338b070056 0x1b46097814a8d0f 0x2c5c32a85a104b5))) (q (q (w 0x28e04b80a28def 0x2602385c09713f1 0x25c5234721812e 0xaa604b82a88fc3) (w 0x2bea408c0971445 0x25c512484f812e 0xd8604b836090d7 0x2b62442c09713ed)) (q (w 0x25c3e2489d812e 0x22c604b8a988f8b 0x2e42462c0971705 0x25c30248d7812e) (w 0xab604b82ac8c0b 0x300246dc0971495 0x25c38748df812e 0x239e04b8bac8e1f)))) (q (q (q (w 0x32823bec0970ef9 0x25c4b448eb812e 0x23ce04b8d3491df 0x346a4a3c09719b5) (w 0x25c4f74949812e 0x25e04b828292d3 0x210c2d085b51729 0x2606252857c8507)) (q (w 0x2994366818319b1 0x82a4d6c41708ca 0xce417649ef835a 0x27e60af811293ef) (w 0x2d02508c4710c6d 0x288e2f786550b32 0x1112512cc4d09b1 0x81c5b7438b8716))) (q (q (w 0xafc21789de9463 0xe3c2d98514948f 0x27f62f289fc9497 0x15f2529c42109a9) (w 0x129412d4a998b3a 0x16742d7857c959f 0x2b662d0857c95af 0x492576c5e50a61)) (q (w 0x14d42964af588de 0x2bfe56c886e95f7 0x21dc2d6859b1151 0x66c0c780a2960f) (w 0xe440f085129637 0x2c7e15f861883c3 0x144a475c20511d5 0x75c4ed4b818b3e))))) (q (q (q (q (w 0xfd43314b838396 0x78c4ed4b8f9a46 0x840334b9183a6 0x24c0b5811d00cf) (w 0x2d561ff8b549757 0x11325d6c18519c5 0x1e6c3124c0182be 0x32860f1878e989b)) (q (w 0x2eac16a4cb983a6 0x336e0ee879699b3 0x52e368816f0295 0x15f2368cad30899) (w 0xdc2284ce38b32 0xe5c4164cf78066 0xde466e88b29a37 0x34863ea822499bb))) (q (q (w 0x20f2682c2871a09 0x74c3cb4d3588ea 0x31843cd4d3983c6 0x1a3e34787ba9a7b) (w 0x189269fc6d10c51 0x35061cb8d3d9a7a 0x1dea6a1c75f0f49 0x1e5a6a2c1cb03ae)) (q (w 0x113a6a3c1cb03ae 0x2c426d40c98192 0x35462a489cc9a97 0x354e1c485490775) (w 0x15f26aac4f11821 0x35445648d578b2e 0x354625b88f89593 0x240a6acc7d50445)))) (q (q (q (w 0x33a443a4d5b9a72 0x20b26aec86d10ce 0x357e41c883b19d2 0x338422b8397187d) (w 0xe5c22b844a987f 0x358e01c81209ac3 0x15461c48551077d 0x2e2a6b2cd430c49)) (q (w 0x255c3db851f0c36 0xb5401d89369717 0x1e8a090c0e10242 0x359e1d786ab8d56) (w 0x16c01c80e10141 0x1d2202dc3070242 0x147a050c1e303a6 0x14aa090c7950cbe))) (q (q (w 0x352a6b4c5c103ce 0x16645ca4d4b815a 0x142628486549ad7 0x14b429381ad181d) (w 0x3ce079839a981f 0x326a1c9c0290725 0xba264dc6290c36 0x1dd26b6c033006a)) (q (w 0xb5a6b7c1d303c6 0x7743ba4d7183ba 0x35d604980809ae7 0xb8a510c1cf1441) (w 0x9c413a8d77984a 0x2c460f88b109af3 0x4b25c9c0df1725 0x35cc168416f82de)))))) (q (q (q (q (q (w 0x17245c54d7b942a 0x35f630d85029717 0xfd43c284150d11 0xcaa20acb3d0ba6) (w 0x328a0b7c32502de 0xb5a651c4b708ae 0xc4c06d4d7f99b6 0x360e6a282ce9b03)) (q (w 0x20ca6c2c28d0649 0x145c1d04d5f9abe 0x255c3db8c769b0f 0x166412d4c778b92) (w 0x19fa2d4c5a91b13 0x25e4527404f809e 0x37c0f182ce9b17 0xf841f185069b1b))) (q (q (w 0x16d62da865a9b1f 0x2d326c8c7d50225 0x1cfc5294d938b16 0x332a529c68913e2) (w 0x141445b4ccb8396 0xb4a6cac37b06ee 0x38c3a44d9785f6 0x366641188431a3a)) (q (w 0x19426cdc1ed15d5 0x38c3c74a27944e 0x264e4c98a3a9b3b 0xfd26cecd9d107d) (w 0x74c2874d9f8ad6 0x368e2cd857c9b43 0x210c0ee81cf0e91 0x72c0eb89d69b4b)))) (q (q (q (w 0x36966d281d583aa 0x2826d3c4f116ed 0x75c3b040a183b2 0x2e0c42d4da99046) (w 0x6fc2c481429b57 0xb444ce82d28287 0xde41bd851c933b 0x74c0f187989b5b)) (q (w 0x36c63478b569b5f 0x36ce0ee81cf13b5 0x19526dac41115f9 0x745bc4a1b9436) (w 0x7603581c3008e 0x185c30c85990bd9 0x36de6d282d096f3 0x34746068d7305ad))) (q (q (w 0x13063aa84c09ae7 0x13fa6dcc0510445 0x21b26ddc37706f6 0x366416b4dbd81ea) (w 0x370630f86ce9b7f 0x21ca07fc09301fd 0x19f26b9c8391ae6 0x36fa6e1c1bd036e)) (q (w 0x2c5c6714dbf9b4a 0x15cc0b74dc58caa 0xbdc0894dc78b76 0x372606f878e85ef) (w 0x6c26e5cc1f05c9 0xfc41c941b1850e 0xe4e2d18d10850f 0x33fa1f8c5ab1931))))) (q (q (q (q (w 0xdc5aa43138626 0x8d632682348b47 0x2eaa2d5cd1d1a0d 0xdec5fb4b5582e6) (w 0x5ce0b98cd89757 0x7220ac4030829 0x24c039401d8702 0x294e5ee8a5280e7)) (q (w 0x50a11ac57f0469 0x35c00e4143853e 0x2fde4f48da8803b 0x5740ad8a3b05c9) (w 0x35da0adc7b712aa 0x1edc4aa85cd03da 0x2e7430e82e482bb 0x309454e4c9982aa))) (q (q (w 0x2e62612c9550f6e 0x53a44bc8970c96 0x1b6c3c24cd98256 0xdc01a85208db7) (w 0x341e549880099ff 0x384688cb9105a9 0x36a60b480fc9aef 0xba2027c049009d)) (q (w 0x3d44aa8c251ad2 0x37361c083ae9ad3 0x18ca6e7c0e90f31 0x1d043de4dd18aaa) (w 0x3756074878e9ba7 0x54a6ebcd9d05a5 0x3d447f4dd981ca 0x377607a8bd49bb7)))) (q (q (q (w 0x26c26efc4f70a39 0x1e5a6f0c535181e 0x3a44ed4de381d2 0x379e2d285149bcb) (w 0x20cc4138cf91071 0x37ae2d08dc69bd3 0xb4a195c5730655 0x264c6364ded9372)) (q (w 0x23da127c24f153a 0x15346244993953a 0xa3407e8aac9893 0x37be17f8b6f013a) (w 0x274a6f8ccdb12dd 0xeec05f80630042 0x21d21ddc389077e 0xeea1dfc799039e))) (q (q (w 0x93a4e9c4710a9a 0x260432b424f896e 0x3d422d824e9be7 0x265a6fac8fd049f) (w 0x7cc551499788b6 0x37de17182e503ea 0x1e32633cc670f35 0x11743124df9800a)) (q (w 0x379e1c38de69bf7 0x23b26fecbab0a05 0x26d25cdcb9b0c7e 0x34ca3f1c8b30fc6) (w 0x6bc5624d3381c6 0x6fc680876c9bff 0x23543f14d019aaa 0x38060b884c68fc7))))))) (q (q (q (q (q (q (w 0x2d12701c1b5143d 0x8725a2c1b703d6 0xa2c2f44e05837e 0x331c1684e078aea) (w 0x37be6f7820c998f 0x19f44a584b50d15 0x290c49981c30376 0x2dda25ac58909e2)) (q (w 0x166448849339b82 0x18aa4a8cbbd12a2 0xd8465f49999332 0x186c2804bbd8146) (w 0x166443a4cbf8ca2 0x19d25a0cbbf1682 0xa2e1af83250516 0x275a5dfc9490a25))) (q (q (w 0x170461140e381c6 0x1b146044dc1895e 0x38261cb8ddc9813 0x19c2705c3931245) (w 0x23f26e0c66f1b82 0x116c4844e0d88b6 0x384611d85e89c1f 0x2692287c59f0a1d)) (q (w 0x58c22649a59292 0x100c54685d49c27 0x11744cc8ce0951b 0x27e60ab89f89c2b) (w 0xbba70bc2f905dd 0x152c1184e19835a 0x38457a4e1b83b2 0x23f4707881c95eb)))) (q (q (q (w 0x14f41d04e0f954e 0x33f270ec3c3077a 0x11844284cfd85f6 0x4bc0138d749c3f) (w 0x15926bac14d02a6 0x388629685310bbe 0x4526b1c03b1ac5 0x32c3c94e2381aa)) (q (w 0x43c089800f01b2 0x19a41398c728197 0x7c449f4e258cc6 0x389e4ab89550b92) (w 0x168a702c29f1c09 0x38a6226844b01f2 0x2dba715c4b7161d 0x141a6f7c2ff1bde))) (q (q (w 0xe142be47678ece 0x239c11d84aa9c5b 0x38be3858d1e8957 0x20026efc5c31bbd) (w 0x1e7c3124e3192de 0x347403c800a9c67 0x131469282c09c6b 0x39c0a94e378126)) (q (w 0x38ee25b84509c73 0x19ba71ec42f0c2d 0x1cf271fc3251c0e 0x16043284e418e26) (w 0xa6c4da4e438c82 0x3a46b84e458546 0xb9c13e8aea9ae3 0x391e0f884071622))))) (q (q (q (q (w 0x2ef43388171064d 0x1094142436186c2 0xb0c5e58322884b 0x1cec21084d68647) (w 0x338455a822089af 0x11443a286a2956b 0x88a093c4b9024e 0x7bc29146a38546)) (q (w 0x23bc22247458b96 0x23da477c46b1c5a 0x66c3854e4981ea 0xec2725c37506da) (w 0x1a84207867b0092 0x252a024c943136a 0x14020dbc1b7037a 0x3dc0244e4d8e0e))) (q (q (w 0x13dc49c82e704fa 0x148c25c861f09f2 0xe5c6b08a9b1582 0x2c4112404983e2) (w 0x2a6e0c3804b09ba 0x113422580ef01e5 0x35862c284fe81e7 0x1142727c46111f1)) (q (w 0x2cac5964e518b46 0x394e255814e965b 0x1dd26ecc0791bb1 0x263272ac1dd039e) (w 0x22c4051807518ae 0xb4472a8872931b 0x384122877498af 0x35bc1684e578056)))) (q (q (q (w 0x396619888729adf 0xdd41b7835512d1 0xb4472b8ba09cb7 0x8dc12c4e5785f2) (w 0x35be6b7890e846f 0x339e4f48ce70ee9 0x1dd472ec0e905a5 0xc9419788a48eeb)) (q (w 0x2a4c43981af1072 0x1dd63ba8a1505a2 0x13d40f482330355 0x8ce157836c8357) (w 0x247a72fc99f1031 0x191431f88a506a2 0xcd454988389cc3 0x2412731cd7b10e6))) (q (q (w 0x3996731891d143a 0xd3c0a3832b0e09 0x24720a3c2d305a2 0x24ca195ce631be6) (w 0x339c20e8857184e 0x238445c818309ba 0x1e6c4aa848708ce 0x1e744f587a70d2a)) (q (w 0x223431387a50ebe 0x12a441c47059cae 0xcac2cc89190e0a 0x1dd419c86550af2) (w 0x397c7328e63123a 0x398c32b891c8657 0x23e2195cc570656 0x1c1672b888d049e)))))) (q (q (q (q (q (w 0x247c1a883311149 0x397c3ba83390e0a 0x18d2382cd7b10e6 0x17bc27d8a110abe) (w 0x1dd6195891b19ce 0x2472499c2711651 0x1dd448c87051b8a 0x1c1462989048e0b)) (q (w 0xcae6b7832b1236 0x246c1878e4f1031 0x43a382c32b0622 0x318a3bac0f102f6) (w 0xe6c2d1871703da 0x444022844f18a7 0x3d45e0877514ce 0x314c14d8e0298af))) (q (q (w 0x307c22786a105ae 0x22e43f6867f05ce 0x246c186885711c2 0xc3c40c80f50622) (w 0x339e72b888d0656 0x2d820c0c1811865 0x26f4487855d07a6 0x1440da88cb08d6)) (q (w 0x5ec08982d70082 0x35406b818119ce 0x23e407a8c5701a6 0x1fbc3f687050742) (w 0x17bc18788191172 0x1a543cd874112aa 0x189c3ce89eb0f4e 0xc4448d830d10ae)))) (q (q (q (w 0x1061958e57111a 0x107c1e383df046d 0x17f4373873d143e 0xa7c5e98bd1036a) (w 0x1fb46b982d70b1a 0x1b9437484cb1172 0x1043d186af0f4e 0x20645e580850112)) (q (w 0x189c3cd8955061e 0xc4448d830d10ae 0x2261958e57111a 0x1d0408781590899) (w 0x3c43d386950f36 0xb1c7098a9c82f7 0x25540bd80d30112 0x246c313879b0e82))) (q (q (w 0xc3c40c80f10622 0x23e472b888d0656 0x8de05686c68113 0x35cc0da829f1515) (w 0x246c186885712de 0xe8641c832b0622 0xa8c0258a830449 0x1fb41d082790d8e)) (q (w 0x132c187881911c2 0x215c31387a70dca 0xcac188891b061a 0xe8604480411072) (w 0x3c62980c919cd 0x44c06980510096 0x206445c87ed021e 0xcac1868857061e))))) (q (q (q (q (w 0x892064ce57111a 0x44415180d318fa 0xba40f68aeb0d8e 0x23e406483a1153a) (w 0x206447088b90fda 0x1d044aa84cb061e 0x1e9c37286950f36 0x246c18688570c4e)) (q (w 0xcac72b888d0622 0x23e2020c0890082 0x2064020808981ea 0xcac72b888d061e) (w 0x246c18788191c9e 0x62a020c32b0622 0x299c364811301ae 0x168c352867f15d6))) (q (q (w 0x1c2c48f80a5097e 0xb0c0f688a506a2 0x2a74174844d058e 0x25543a08ddd0d2a) (w 0x1fb4314879b0f4e 0x3d447088b90fde 0xe8626588570672 0xb0c1e3c9611539)) (q (w 0x128471b857c87a7 0xdc430282af0fc2 0x23e41d087ef0332 0x246c02089190e0a) (w 0xc3418788190622 0xf7e72b888d0656 0xf7a250c5a3089d 0x44c41c81791306)))) (q (q (q (w 0x3d442b804b0302 0x246438288f90742 0x2064188891b0082 0x2234195830d061e) (w 0x35c19143df9cae 0x44c08886c701aa 0x1a541ef84a100a2 0x1e6c3d389550e82)) (q (w 0xf4c19d833d0c56 0x215c47088b90fda 0xc4448d84cb061a 0x206447c80f50e0a) (w 0x395c446832b061e 0xafc1b04323923e 0xe843f7872106e2 0x10448c870511f2))) (q (q (w 0xc3c40c83111236 0x395c446832b061a 0x330419188a5123e 0xc8e48f80411232) (w 0xdc419dc9750fc1 0x24641d087ef0332 0x28dc452830d0082 0x1c14314879b12aa)) (q (w 0x23e407a83111236 0x395c446830f1032 0x21ca19ec32b0646 0x23ba1b0c983066a) (w 0x44c02888cb047a 0x34c1b081790e42 0x229419e883918ae 0x25543a08695146e)))))))))) (q (q (q (q (q (w 0xc8c314879b0f4e 0x1c1447c80f50742 0x1fbc3f680411232 0x215c18788191172) (w 0xcac188891b061a 0x2472020ce57111a 0x21ca020c041143a 0x243a191c32f15b2)) (q (w 0x37ac2be433d9532 0xcf427d8323114a 0x338c32a8b171072 0xc8e4d58655162e) (w 0x1ebc73083d5123d 0x1e744b384870ca2 0x119c191891d0c52 0xc3c40c8041120a))) (q (q (w 0x15e419583111236 0x3984581891e867b 0x124c1b0c6510f5e 0x15e41b043a18af2) (w 0x26d40448c3486c3 0x258c4528bcb14da 0x215c47088b90fda 0x1a543cd8955061a)) (q (w 0x241423386290f4e 0x246c18788190082 0x395c446832b0622 0x133456885d28113) (w 0x29b419f8abf0cca 0x1e6c3db89551796 0x119c31487a30d5e 0xf4e31f8489091e)))) (q (q (q (w 0x9dc14b806904b1 0x6d465d8e390cca 0x25bc05281970672 0x229419b8e2f064a) (w 0x22448f863f07a6 0xf3438886fb0f06 0xd8424784890cf2 0x159c2b983a11072)) (q (w 0x1fbc3f6833d0afa 0xc3442b88e11172 0x1e9c374879b0f6e 0x119c314879d12ce) (w 0xc3c40c8041120a 0x223419583111236 0xc8c48e85791cae 0x1d0471588f88113))) (q (q (w 0x241423386290f36 0x246c18788190082 0x395c446832b0622 0x4bc263828a84b3) (w 0x38e40a8818d11ce 0x1fbc249883901ce 0xfdc1f98041120a 0x16e20a8c259123e)) (q (w 0x38e44bc88e71982 0x9441fb83f312de 0x247c3f78131066e 0x19e437d864504b2) (w 0x194432188b90c82 0x18a43ce896702a2 0x246c187881908ce 0x104482832b0622))))) (w 0xf5c470891d0af2 0x4ef 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163421384845592134983488684036),(14,30528992835895347489480709),(17,1026932878649893001),(18,300845505733192607123278528083850012336273),(32,15436882022),(36,267918647371447309154721435133505508640005546861469702),(38,3578997151557035933713),(39,1582208708279871308746537518120969),(41,9740061028098951421956),(42,9740205143287027277828),(43,9740205152083120300036),(45,118759538106521),(49,756688309946753156),(50,900803498022609028),(51,900812295524974729),(56,990878239617589381),(57,4219248810406530747288944932692101),(61,132503366246454),(65,3137913),(68,130307564601446),(71,14942214005766452543494),(75,101165808410761),(79,34894767858756870346269597942798771540936076951558),(80,15369281576),(81,95668115996806),(89,126940162754778232313184264),(98,8560230603689764896913),(100,465557791212324659104428415390837779972118),(101,68627075040465081945364075459824001046),(104,15384809751750262292499),(109,12349317273),(113,774708206886887468),(121,465523227511554482182240438307168861601796),(126,10604445847),(127,12215050385),(139,12349472801),(140,455615133428830169469295992983),(141,106389641527147773028442129),(144,1032550196310799577941149106214),(147,16118674516359951631117386919283236886),(148,10404391531424638001170),(161,4685981958111746170921),(163,8744752091471887663276),(164,1085498367650930864),(165,7047493993659207155852),(168,8744792631560953970781),(173,15237582596125317390363),(174,124826276857146030959222825),(176,12986944727638819987479),(178,130869688240410236721250326),(183,12550750364),(185,60453338465722316868493460),(189,113944505517479178828718100),(192,84628054184644544429211665),(196,193132549993065123368197554182),(213,8376885248029760738274355913719843),(216,100067035119783),(219,17614096554156082120578501895277133830),(227,247607956756579826726766428164),(234,11342749740),(240,129757741424773),(251,10846928735012546469922),(252,10847144907794660253730),(253,10847144912193109418018),(254,828762948092846232),(261,819750800968704162),(262,1035923583082487970),(263,1035927981128999074),(264,1035927981531660455),(265,1035927981531652258),(278,1085495064887869604),(281,132503903338671),(282,126941380505638513257439277),(283,237708063404263600999889076230),(286,15772115119),(288,8892389086209070366883),(290,828762947824410776),(295,4685909891718998056985),(300,15436079206),(301,139653681873022),(306,139103926198300),(315,9298226492718896619622),(321,1139541009127276584),(322,76775681939150651088748752),(323,125357748953229),(340,1085464828586475654),(342,1085464828318040198),(347,1085498365838729361),(350,128657692524572),(378,7010591510957521100953),(379,693303852728149318016837033992),(388,136905372393641),(389,16711606425),(393,11342651525),(401,16980426854),(405,15436546150),(406,1067482317055287450),(413,8892186430273421025414),(416,12986944728738331598869),(419,12483231802),(430,16711876761),(449,1459208065542299652),(453,990910678767403141),(457,132507057823868),(460,179226167279687),(461,179227241021511),(462,179227241136199),(463,1638599),(474,1333110022674350097),(476,100066900877366),(477,70126147119322284827148440),(479,1080954629137498156),(483,36573253062146761549037593),(487,12986944728738331992096),(498,128452353245149422426816524),(504,132507057365116),(506,277332120402588647808542720046),(508,65288783480757152201777297),(509,10604470331),(514,756693258285949060),(515,11437445230550092947478),(516,127558852591751),(517,8560262142083443769477),(522,18445188629502782599727253331441336326),(525,279807698138960988214537822225),(527,12396644407632368042000),(528,12396716465226405969936),(530,628946386445522133719029752009),(532,4685968447312595968073),(537,1008921229187940496),(538,594281344819634413499311063176),(577,131952738082928),(578,15385134048311526514714),(586,262472305979671133941301526556),(593,1396185707433091110),(597,6899861494824130789510),(602,17979801728363969059749907581038529624043351179343772709421062),(608,15052975561944064507934),(609,12913288357932669026334),(611,15034212510),(612,17047478430),(619,533621239635716111398738961430989110509584),(638,23958855768),(644,139103859155109),(647,1058473471150235812),(663,9187550532425552830630),(680,8449581673792694198408),(695,1720444885033402462),(702,1917132),(721,3763460089245669244944),(724,1144053409748197502),(725,76774906892132091799175294),(730,139102986543277),(732,1135039063399366828),(735,16711983273),(739,153826074712310752356334116195437035700228),(745,13503521126143666995246),(746,13503584177088541573166),(747,13503584176538450182190),(750,8892393622246639665327),(756,1080995317913796782),(757,1144046262788374702),(758,1144045712696983726),(784,2072749),(798,136904768684201),(827,22972247214591635689095172),(828,14352044320389790793794),(829,14499438098204019703812),(830,14647012050793696116740),(831,1582191373794258791636246970105860),(832,14794586003383372529668),(833,14794766178158820032578),(834,126033025614159698469126149),(835,61963942288379895728021637),(836,15089787958356128956422),(837,14610172612439680614406),(838,1148550411030429768),(839,25703686232),(840,3481897),(841,14351918195407746891782),(842,3547417),(843,1860038329056813078),(845,1193495687527440388),(846,3219725),(847,129661463554701342867070988),(848,14462598659850004201478),(849,10920981420936486068232),(851,126034501605920164077404172),(852,487302628405056773691409991461559163027462),(853,3088713),(854,3800421132487614578713),(855,3481969),(858,1072082673599152034199323746312),(859,103366958029716727928528918),(861,3514649),(862,84628386370159656615223316),(863,3219739),(864,3547421),(865,3514697),(866,3514711),(867,237708063293524588113074192390),(869,3318049),(870,3449161),(871,51509167028041400470556865141441429508),(872,1697908742471475222),(873,3350821),(875,3252519),(877,3006759),(879,250465768680495079185226786873766932848648),(880,3449129),(881,3088681),(882,3547433),(887,14905473641656705450000),(888,217894071489092187435565219848),(889,4685909891718796730393),(890,16711614553),(891,139654956687486),(892,3547447),(894,3219773),(899,4612231013362572165208),(900,3350847),(901,105015910989958),(902,3219781),(903,1148550411634417798),(904,14499618272979467206722),(905,3252549),(906,3318085),(908,3252551),(912,123706736386182),(913,10872717379),(914,401132468977764085492573405188),(916,1076457628526428294),(917,104466155413667),(918,14610298737421724516418),(919,14093884496544566960190),(920,10872717391),(921,15053020595190753755202),(922,15705145479),(923,109962035494984),(928,3383639),(929,16711999657),(930,13208377720163478659113),(931,15975276702193544249352),(932,92369849450536),(934,139648849444990),(936,10920688689159931633669),(937,125355198283876),(943,3514721),(944,89070911914012),(947,1697916439925129252),(948,3449189),(949,101166076862597),(951,34156213174254881468973126),(953,3449191),(954,84628054247696038992486420),(957,10872717398),(958,1148554806056788102),(960,100066430844982),(966,89070643478552),(967,138549337817212),(969,227057339220018),(970,229256362475570),(971,123156175028320),(972,131952268050544),(975,3088753),(976,12550676639),(980,4464621025928092917792),(981,855785096082595993),(983,4686036011203349413976),(984,14093884498192760496190),(986,12349472831),(987,3383679),(988,55617303037778584380014728),(990,12618036868861905264713),(994,6899879515820582477958),(1002,12986944728738331500553),(1006,153),(1008,132503030710406),(1009,32039855021072293331976208),(1011,1860053723494785074),(1032,7010586999660439797894),(1048,128656551936028),(1063,9408924947917143515270),(1077,140200551514246),(1090,105015240040582),(1099,1860088912900251715),(1101,140203907702967),(1102,105015642554502),(1108,136355146989688),(1112,97318390186118),(1122,828762948361257094),(1131,132503433379974),(1133,1040432129505362054),(1135,1148519071660376198),(1137,10604470301),(1139,95668317429894),(1141,8523220018103743357062),(1145,1148550408479965318),(1174,83571004678233),(1175,106389051204313617468227613),(1176,106389641527145573267013661),(1177,30830781559936236193562640),(1178,12618009843414642122777),(1179,11342749830),(1180,1396170314471628838),(1181,108210298332287599078989865),(1182,71333670855769177309012108),(1183,108210298332287598609088534),(1184,1860091653155864598),(1185,99135496273106796059893777),(1186,572025880273846364),(1187,1148519071861678214),(1188,15906676909),(1189,2150158270771006118228631549427716),(1190,1657386792527208457),(1191,109961364316249),(1192,139104126632036),(1193,136905372401833),(1194,3383607),(1195,3383655),(1196,72237302682620305099563049),(1197,16712007849),(1198,16712007863),(1199,12752126121),(1200,20871848024),(1201,17114292394),(1202,16711614617),(1203,3416445),(1204,97318121750662),(1205,71335257271255916770336908),(1206,16712081577),(1207,1343645),(1208,17114579127),(1209,2039961),(1211,132506655170733),(1212,15369281670),(1213,1121528811788763176),(1214,3375225),(1215,1499293),(1216,16980459741),(1217,132503903248544),(1218,9371846792941266739289),(1219,17114579131),(1220,106390084249006641569333277),(1221,544992186539212836),(1222,460566289270626827545013887110),(1223,13208364209366475661353),(1224,16711999689),(1225,93700163185825423884173337),(1226,16980476061),(1227,106390158035981836828803097),(1228,24093073496),(1229,3449209),(1230,12349358214),(1231,1507481),(1232,15369437357),(1233,38387896287285699708436560),(1234,125905692557461),(1235,309521886043776935682948923472),(1236,136904701681848),(1237,2072733),(1238,2292152473993411412333976445231129),(1239,136905372770520),(1240,127558718529700),(1241,13577312605488040771629),(1242,2150158270771006118235229424582662),(1243,8560118009301034098824),(1244,16980320405),(1245,14966554779),(1246,15369142406),(1247,314473645795076575262272897056),(1248,136904701681880),(1249,16711876791),(1250,1085498367650955433),(1251,8892375579807966347400),(1252,120960776175769),(1253,102265454239802),(1254,129757943210185),(1255,16980517099),(1256,16711753897),(1257,9187509983536232071320),(1258,125907571646628),(1259,94568872706092),(1260,95119098560648),(1261,136350314561656),(1262,206716306989143),(1263,1085495068377874608),(1264,4464548965585007542304),(1265,1135009369000615965),(1266,138550947717149),(1267,17114292378),(1268,12349415587),(1269,3416421),(1270,3448953),(1271,819750800968704165),(1272,2576128492272046993798200480104454),(1273,1044935730609332360),(1274,100617059377302),(1275,828762947891413055),(1276,10330573032681254363144),(1277,53199119402195294268555396),(1278,140203505017015),(1279,1121520012542263432),(1280,1603338098971279396),(1281,136904768544952),(1282,1417385),(1283,140200082071702),(1284,101166412365958),(1285,27918278744),(1286,19932323928),(1287,140203907670206),(1288,16711753912),(1289,13577943111084603473968),(1290,12349448355),(1291,139103792046253),(1292,11611168916),(1293,139104865886328),(1294,2072801),(1295,4464440855001540362265),(1296,1062952328209211555),(1297,16980516908),(1298,12987647291929871974432),(1299,1724947384947802204),(1300,1031445275444060308),(1301,136905372664009),(1302,7379517368187006689334),(1303,14093884496543493054526),(1304,1040432681274597528),(1305,13577375657532561612880),(1306,1343641),(1307,1396185707433091094),(1308,9408924972659376513193),(1309,1720444882952634419),(1310,7748752016770159237532205502390360),(1311,1144046262788399291),(1312,13577312604388260708369),(1313,1603340847884836900),(1314,106390158035981287140491293),(1315,1085495068377817233),(1316,1085496718383685828),(1317,1044961021390069924),(1318,1085496718383702214),(1319,127008962584740),(1320,1004400035360940166),(1321,263409273004556988532299159350387844598478189591920646),(1322,136905372770488),(1323,10920936392636995239944),(1324,32644797613767974040444964),(1325,170436516528135),(1326,206716306989129),(1327,1143983578275848215),(1328,11437445230550093021225),(1329,206716306792473),(1330,99136086609449551411879961),(1331,4464440851152175808532),(1332,4464508400198784040980),(1333,128655344099495),(1334,1396148323769245737),(1335,8707786537483153735837),(1336,8117490725474308169876),(1337,84628054328766330044620820),(1338,106389641527147772021833753),(1339,2924841),(1340,13577312605487772540976),(1341,1085497266528452719),(1342,1085497268072390820),(1343,15369347220),(1344,1876137),(1345,1286181),(1346,544994935452770340),(1347,4464598511229095051300),(1348,61146779985815408301875306058614030352),(1349,4464508408995950936100),(1350,311994743918519630106273644550),(1351,14966800539),(1352,72542559723346664550039696),(1353,1507485),(1354,1612349146651205702),(1355,106389051208817216625811481),(1357,7140141070308490657255802391437329),(1358,11437373172956055093273),(1359,29319919527920164951162950),(1360,125905088127045),(1361,1582191373794443236556237485244420),(1362,10330847766002486419464),(1363,123155503849561),(1364,855785096552505513),(1365,1143983582705557529),(1366,136901949841558),(1367,1085495068914647213),(1368,11342741652),(1369,74961665948353913049776276),(1370,255046176679795860156679749640),(1371,28413003779757911432544264),(1372,28413003779757911432544324),(1373,1148550411701772486),(1374,1396220899052937266),(1375,1720444885033271358),(1376,12618009845614873600070),(1377,6899875012220888047756),(1378,131403183644834),(1379,837765198806908986),(1380,16175112393),(1381,13577312604388260913200),(1382,1080989263283986477),(1383,1144053409278304382),(1385,3088727),(1386,544983939262496790),(1387,16980484325),(1389,1139539363417735222),(1390,1720506457818873918),(1391,132506520461478),(1392,9408924974308643963053),(1393,12752125985),(1394,9408924972109620912304),(1395,140200283340960),(1396,36573474423075646063558681),(1397,1582191373794627758048966672064521),(1398,1148547113099509926),(1399,311984466277949301900057903110),(1400,16711950505),(1401,108203546837467420802080809),(1402,1013411081966788744),(1403,140203505017022),(1404,128456891621620396894027856),(1405,1121523316177813670),(1406,2576128491667288936085706539925510),(1407,9335119977567713230892),(1408,104466155290780),(1409,140203639267518),(1410,140203907702974),(1411,1117025214644813868),(1412,923333592666693794),(1413,16980484301),(1414,93695551441256352714137625),(1415,12617996333166656675865),(1416,13208364209366676987945),(1417,13208440776058035019814),(1418,1148519072331595936),(1419,2072781),(1420,729666711377092697),(1421,95668317397126),(1422,28723585112),(1423,1085497268139327633),(1424,1764762774112797123438590556241924),(1425,2039956),(1426,10920927381589718278152),(1427,136905372786904),(1428,3763523139640452431888),(1429,10920720214357323309064),(1430,402907283746125264517656203410067324731396),(1431,3023145),(1432,1337631218984419376),(1433,13577312604387119833129),(1434,1582191373794258791633498526580740),(1435,17114316895),(1436,51510160895823749418672850371321397252),(1437,136905372786872),(1438,2292174757820739162940200003551238),(1439,279807093454690226723447029777),(1440,139104126631980),(1441,10920657160113913798661),(1442,15237474508084322050083),(1443,3122224120148755144278218918196238449356472324),(1444,10920801280799883427865),(1445,84628386437713650757304337),(1446,2576145827663652890332513010057222),(1447,1333157301674344456),(1448,13208332683067693391913),(1449,1612380483202375750),(1450,495233748711197223085636001940),(1451,14093884496544566927422),(1452,4103509998749566675668713971934376837274386438),(1453,1080995317913796785),(1454,108312969625734),(1455,9372026982013452738758),(1456,13134644792563807584292),(1457,16711606436),(1458,1121526065091354788),(1459,14093884482798926413883),(1460,1121523316177961144),(1461,99135717634043377827258376),(1462,128656552149046),(1463,101167352037528),(1464,101167351922727),(1465,1080995318115123374),(1466,1072111691360746265140613292040),(1467,13134568224772871004201),(1468,628950013407439410043406385326),(1469,2271892346101135253292025345753104),(1470,1022608598670229541841816715351),(1471,1261056275853246471),(1472,1058471819668201636),(1473,136350784594040),(1474,38387896287284599861002288),(1475,89469292346623755039350820),(1476,1603343596932341796),(1477,15237582624166085640230),(1478,138549539078188),(1479,63473212966840620113051787593081520194),(1480,136354811125880),(1481,101166680842373),(1482,128656552034344),(1483,4259615216634763967248433248561690547450937350),(1484,1860086709849972795),(1485,210023633379407),(1486,1720444884831445023),(1487,202317723459632),(1488,1499284),(1489,1261056276323049479),(1490,1612345296145399843),(1491,10920801276951391404057),(1492,1333091880732508165),(1493,250093812170447533423001124868),(1494,106389051217824415410790417),(1495,1499300),(1496,1603340847750127651),(1497,118479416146543790589607942),(1498,103370168168561747126059095),(1499,12751994929),(1500,10920688686960572833809),(1501,131957100478576),(1502,9408924947917009191046),(1503,125907236135076),(1504,84628054184644544429195281),(1505,10920675176161690656776),(1506,138554170245244),(1507,103366625961301252025802791),(1508,17114259622),(1509,1396148323769114649),(1510,10920927381589449711621),(1511,1396149973305188374),(1512,10920720216006859235363),(1513,65968943047493840774076926791644233734),(1514,1860035030454681622),(1515,6715371517390891737128),(1516,564532698138107373520033136656),(1517,202317723697231),(1518,1585320401323098191),(1519,125905625456684),(1520,15369281580),(1521,15369437228),(1522,99135164164157825475747865),(1523,84628386437721347741392904),(1524,628911625031406149845175746576),(1525,84628054220671142089334792),(1526,49187399125021451172422494496911278088),(1527,1071984270166646947),(1528,8892402627246401446051),(1529,8782501254870698537471383854850056),(1530,386269332112014665571836854288),(1531,6789163018182319210524),(1532,140203907703006),(1533,1603340848153272388),(1534,277332120402588647808542720049),(1535,1333126515751460900),(1536,12617996333166656741407),(1537,1603340297994346537),(1538,119686534117683002794442758),(1539,1860053723763269682),(1540,15827770334388765138966),(1541,900808995915759644),(1542,1035916984737120284),(1543,8560329690579020873893),(1544,13134644785966536302633),(1545,132503500595360),(1546,14093884496544365551703),(1547,4464598511229094699049),(1548,2892057),(1549,139104395952333),(1550,32644797613767974040477737),(1551,14499438109751106387972),(1552,4169428086949006385193),(1553,272377942098623961824756162585),(1554,124826276843648976442286105),(1555,84628054184646193965113349),(1556,2040024),(1557,38387305919409498479984711),(1558,7221072671868525058050584337481737),(1559,215510050996295),(1560,212947450041573385342862540804),(1562,84628386437713650757320721),(1563,15369314452),(1564,16980517093),(1565,139104395829405),(1566,217899511581506993818880385046),(1567,255046177048825342514161827862),(1568,84628386433217747979804692),(1569,118757188673605),(1570,106390084249006641569308697),(1571,127558718398627),(1572,16711983305),(1573,972878685119127702),(1574,27649843288),(1575,1785067463312683745274795909128200),(1576,136904701313193),(1578,15237474524030059487254),(1579,255943102419682752242497213097217598865274060237078534),(1580,101166412464273),(1581,101166412439697),(1582,51513264129248584031846933647941877780),(1583,17114710240),(1584,1860038329056813126),(1585,973114565064546966433114931204),(1586,982944339723124794798035222532),(1587,1697917539571220550),(1588,16712081609),(1589,1148554810352263366),(1590,12618009847264073670681),(1591,1720444884026638427),(1592,6789163018732612681777),(1593,2576170576490284032236265043787782),(1594,4259615215139179625607818890244983145778774022),(1595,15237582624166085443646),(1596,106389641527148872540430368),(1597,1148550411634393254),(1599,1499289),(1600,111225861386506744732852297),(1601,1507365),(1602,2150185509078721673959301611405318),(1603,1711436585126092892),(1604,114861087508179586625798212),(1605,136904567095465),(1606,2040009),(1607,855785096552390815),(1608,1148550411768488113),(1609,1507349),(1610,1148550411701772454),(1611,65288746528717261757423752),(1612,115463853326514027334213663),(1613,4538444037067868143652),(1614,12986944725439259844629),(1615,206716306989081),(1616,1135033011253035132),(1617,106390158108042179981795401),(1618,106390158035981287140098077),(1619,9408924972660920221830),(1620,4464598510129382096932),(1621,4464598510128710705188),(1622,15369437347),(1623,12550856874),(1624,1144016570403504253),(1625,84628386370159656816549908),(1626,1040432681274597526),(1627,1085496718316322982),(1628,138553834381436),(1629,65139919988403118505392991128179048454),(1630,13134644792563942072356),(1631,114861087508179586625798180),(1632,17114734767),(1633,102816686727344),(1634,9408839381174296338594),(1635,139650326143102),(1636,15369576617),(1637,92919806754840),(1638,10872856710),(1639,12349530247),(1640,89070643617816),(1641,684603773108674584),(1642,17114579007),(1643,138549807849596),(1644,8117409653534122811532),(1645,1008901435361083488),(1646,1540300898059354179),(1647,1031437027764445348),(1648,13208332683068834390054),(1650,12349374597),(1652,4685981958111478079561),(1653,102816686727334),(1654,756674562896945192),(1655,16980467941),(1656,50779570405772536815624232),(1657,12618144956902229598230),(1658,13577312605488040763437),(1659,1540282755513507847),(1660,3800421132487614603289),(1661,16980467885),(1662,100616656552069),(1663,196819494387719),(1664,37782732347126299540922406),(1665,104466155430061),(1666,126455314186407),(1667,101165270532120),(1668,128656552181818),(1669,128656552067116),(1670,104465886814358),(1671,36573991003988746660323369),(1672,1117018614018506872),(1673,16711950519),(1674,136905372541112),(1675,84628054328766330044620822),(1676,8154032906459895660632),(1677,7379400247656378327068),(1678,11611168925),(1679,130307900031163),(1680,7140141070308564444235945855975441),(1681,1720444884831944751),(1682,1148550411903025342),(1683,1085496718383685796),(1684,279807093454622676578401026073),(1685,923325895078477964),(1686,4686036011203685032028),(1687,15369265300),(1688,10920972417035967692808),(1689,15369216133),(1690,977366891315003420),(1691,594271669280497854515320791065),(1692,125909115117664),(1693,1384611),(1694,544987237864628294),(1695,544987237864628246),(1696,4464575988282283450441),(1697,3088737),(1698,11342749782),(1699,123156645060704),(1700,1396146123604959251),(1701,12986944728738331762705),(1702,2039972),(1703,11611218077),(1704,1035897740129476703),(1705,8892362086603887812806),(1706,13134644787066249257001),(1707,132507057823948),(1708,7140141070308564444235945855991825),(1709,123156376092768),(1710,72542928649196196112113708),(1711,72544035579957352780800028),(1712,13134644792563807830084),(1713,972878684850651271),(1714,23690420312),(1715,13909241388481083113480),(1716,8377209640309139866940777389547545),(1717,9335137999113048883240),(1718,170428463505415),(1720,1417349),(1722,544755279365331172319833596052),(1723,1117018614018547832),(1724,115463853326514027334344751),(1726,1603349094087557156),(1727,1008901435159642208),(1728,11342684313),(1729,101166412365910),(1730,102816082641063),(1731,1630311),(1732,9372085532657234575486),(1733,127008962584710),(1734,125906430664837),(1735,1603336998922854436),(1736,7140101456227307312058351917121553),(1737,21104030014093996532936746896204103686),(1738,1603406818917769252),(1739,12282306708),(1740,756686653967630364),(1741,1582191373794627735529869023584265),(1742,1134996176539451420),(1743,277332120255001184419984195630),(1744,129757943210147),(1745,132507057619117),(1746,11073323048),(1747,13134568225872583958569),(1748,10805772439),(1749,136350515789864),(1750,196819964190787),(1751,131956764614768),(1752,38387896323316145659248702),(1753,136351053029496),(1754,172882219891447854267765631997889447329798),(1755,12348391464),(1756,10920801280799883444249),(1757,195720318328899),(1758,774649375430483991),(1759,92361929850908),(1760,631406847812446314865657045017),(1761,119988322769654200953618438),(1762,2072817),(1763,72544293960501566587109532),(1764,1134996176808091772),(1765,973114565064578500976355360772),(1766,99135643847059385736036357),(1767,131952268189808),(1768,136905372663977),(1769,15237474527328661594185),(1770,138549337956476),(1771,1135008272039772188),(1772,990887036516016261),(1773,1134975279509479447),(1774,15237406969484752117785),(1775,1612350796187099206),(1776,75264155698216344906809512),(1777,123156175167584),(1778,136350314700920),(1779,8892375604549394178212),(1780,69519949945285684618297369),(1782,16980320440),(1783,9187514477238241476760),(1784,1008901435159715936),(1786,74958086829587016817500185),(1787,51509674117993261889263145027350167556),(1788,89070643503128),(1789,206716306907209),(1790,59152694558651509091994531376534700036),(1791,131403183644837),(1792,15034212507),(1794,10920981453922304860198),(1795,131957436235947),(1796,124825391300854247319855129),(1797,1135037413594202224),(1798,1116958684795838489),(1799,136354475475033),(1800,72544367774513752840708267),(1802,4464575992130506924070),(1803,12752183462),(1804,855785096552423587),(1805,8892362069009554022536),(1806,8892303535410215682184),(1807,756671263824740377),(1808,631424381959782739940690165926),(1809,84628054144112147782852616),(1810,519972560380924870417445831067690667737094),(1811,124826276857168570947543062),(1812,6936836652629889282319551539036176),(1813,103367843486943064868970521),(1814,15705120965),(1815,1067482316853608582),(1816,90170154254360),(1817,24764162136),(1818,95118293049478),(1820,120957017759884),(1821,103367843486943064869093398),(1822,8892402627796157202577),(1823,1148549861811404987),(1824,2761029),(1825,1711436585059000412),(1826,18777495598732707710884511605890203654),(1827,3992255357787822668268944271536083128413241353),(1828,1026875694313054231),(1829,842274297200451718),(1830,881451091367652223018865459236),(1832,56826565858344053000761761258908336144),(1833,66497819940297229514932358),(1834,126455448379494),(1835,15436537958),(1836,1035922480684646459),(1837,828762948092821638),(1838,1507461),(1840,1035932926045282406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446910,get4 s2446910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21cc33985ad1c21 0x20e46228335095e 0x3984452896304ee 0x247c0a886510c8a) (w 0x15e404483d104b2 0x1e943af879d12ce 0x119c191891d0c52 0xc3c40c8041120a)) (q (w 0x22619583111236 0x68a0a8c4af130d 0x18542f68095013a 0x27a12cc2b506e2) (w 0x17b204fc63f083a 0xad412c8615069a 0x12ec439809f1232 0x247c3d78335194a))) (q (q (w 0x1374452840d02a2 0x60c2498333188a 0x1edc45c87ed1072 0x18a43d2875f0f36) (w 0x24142338323123a 0x246c18788190082 0x395c446832b0622 0x5461eb83d10112)) (q (w 0x22415a8e5514dd 0x3544482425982a2 0x1f8213bc91f0082 0xfa41f6836919b2) (w 0xa161e882850c22 0x10343068ae309b5 0xa2c19d86148517 0xcfc2e088a5050a)))) (q (q (q (w 0x9dc55f856f0672 0x1d7c3cd87b70fde 0x241423386290f4a 0x246c18788190082) (w 0x395c446832b0622 0x247448f81510112 0x9fc19242778646 0x38e471a80770582)) (q (w 0xd941b4830d0fde 0x1a7c5a640778656 0x2afc33280690966 0x22945e5833f1c72) (w 0x22e43f6836900ee 0x25543d2830d10ae 0x119c314879b0f6e 0x2464253863f07ae))) (q (q (w 0xc4448d8041120a 0x2234195830f1032 0x5405940699cae 0x39140c38b4b0096) (w 0x17145a6894b082a 0x199407681e90966 0xcfc51b84a3157e 0x5631f8bcb14da)) (q (w 0x17145a68e451771 0x2afc33284bb0966 0x122420a40778c7e 0x19842e284d909b6) (w 0x2cc60a88f88167 0xd0c1a2837102f2 0x25bc0da80770672 0x18fc3d2875f0dca))))) (q (q (q (q (w 0x9dc48c815100d2 0x1edc3d383d7123e 0xc8c48e86290f36 0x246c020890508ce) (w 0x206418688570622 0x395c446832b061e 0x1a63f688b911c2 0x29c203bc3511c7d)) (q (w 0x24c16080e7094e 0x2d6c33984c7013a 0x3d4064817906e2 0x1a543a0830d11f2) (w 0x22945e583d10f4e 0x54403485ef00ee 0x119c314879b12aa 0xc3c40c8041120a))) (q (q (w 0x395c44683111236 0xd644b540b38656 0xcac03e80b306ca 0x17bc03b83d10112) (w 0x229472c815100d2 0xc8c48e85ef00ee 0xcc448e40b380d2 0x65c5de42778646)) (q (w 0x21ca142c84f031a 0xa14452827704b2 0x54403480b31232 0x2c142be40698fde) (w 0x1141d840b380d2 0x10bc5948aa31196 0x185405281e9081a 0x21ac54e82e505c6)))) (q (q (q (w 0x176c059833906ca 0x238445c87ef0afa 0x1a404487a50d86 0x22945368bcb0586) (w 0x119c314879b12aa 0xc3c40c8041120a 0xc4448d830d10ae 0x2ce1958e57111a)) (q (w 0x247c19f8b6711f1 0x18a43cd87b70166 0x2064020890508ce 0xcac188891b061e) (w 0x2ce4528e57111a 0x54247858b0f5d 0x1e6c3db89551336 0x119c31487a70d2a))) (q (q (w 0xce454e88f8802b 0x18a43cd89550586 0x10448288a508ce 0xc3c40c83111236) (w 0x54672b888d0656 0x5e447c80f50191 0x2f2c3d386950e82 0x119c314879b12aa)) (q (w 0x241445280b31232 0x2064188891b0082 0x395c446832b061e 0x168c5608b3c8193) (w 0x1e142eb8a790bf6 0x23e407a8c350d12 0xdc414a857d0ace 0x246400a81510192)))))) (q (q (q (q (q (w 0x22945e58a6d0166 0x215c47088b90fda 0x1e6c3a08955061a 0x1e8c35787a70d2a) (w 0x119c191891d0c52 0xc3c40c8041120a 0x223419583111236 0x247a00ac0691cae)) (q (w 0x163405b81531a32 0xb04606891900ee 0x9fc12487e110e6 0xc942be812b0486) (w 0x1fbc1b48365064e 0x1044828467061a 0xc3c40c83111236 0x4c4191891d0656))) (q (q (w 0x1eba03bc069002a 0x1edc6c98b97091e 0x34c2059c6290f36 0xdf45948513036a) (w 0x158402883b30762 0x1854206842f1196 0x170405989190c22 0x19943d884b30976)) (q (w 0x1c2c48f80a5157e 0xdc419c8e6106a2 0x1fb42b3823d11ce 0xc3442b88b90fde) (w 0x1e9c372879b0f6e 0x247431487a50d86 0x10448284670646 0xc4448d830f1032)))) (q (q (q (w 0x22472b888d0656 0x1a42be8077002a 0xd442ba8672802b 0x2b7430a407792c6) (w 0xc9448c833906ca 0x21cc1ee8243013e 0xcd425987af0976 0x15f403b891f0c7e)) (q (w 0x137445284af081a 0x60c2498333188a 0x22403480151072 0x1e6c3d287b70ebe) (w 0x1fb4191891d0c52 0x119c72b888d1172 0xc4448d8041120a 0x56195830f1032))) (q (q (w 0x2cca020c34302b9 0x122432840698b1a 0x15ac3ca40898c86 0x2ce2d68da2813f) (w 0x392a05bc54712b9 0xafc38540c98632 0x8ca0a8c36f06ea 0x5440cb88e70e16)) (q (w 0x5060a084aa82bb 0x5f45a68e250bf5 0x12dc24884db175a 0x5f620b8a451946) (w 0x8ce20e82a30bf9 0x1ecc124c9eb197d 0x96631389ed0f3a 0xc9a13bc2910bd9))))) (q (q (q (q (w 0xa2e33882859376 0x223a191c6db0bad 0x206c42c88fb1a6e 0xcee29887ee8657) (w 0xcf63e882f9199d 0x1cd21b0c59d0e69 0x2c5c1b043a1894a 0xc3c6b143618caa)) (q (w 0x2c6422a83cd81c2 0x1fea1e9c009000a 0x5e451243d58cae 0x1fbc63d87f287af) (w 0x29fc3f5898b16c2 0xfc01e896f036a 0xf4c314879d13d6 0x43c267844c87bf))) (q (q (w 0x1e6c3a0833d01ea 0x1d32250c7a70d2a 0x1422684b70ce2 0x2400287970012) (w 0x131c19c87e50e82 0x1f9407a879b0132 0xf346fc83d30c52 0x362255c33d0012)) (q (w 0x3c34086b1027a 0xb1416384cf0226 0x1f5c0178a9d18da 0x1e5c3f2833d01ea) (w 0x12842558009000a 0x255400287970fca 0x1e9c34a879b0e82 0x241e68df90c52)))) (q (q (q (w 0x107425a40d987a6 0x5426c84dd1262 0x310406a87cd0fe6 0x16842cc8aed0306) (w 0x1cd43b087eb0ace 0x195c25289ab06c2 0xbc00480050caa 0xfc01e87d70fbe)) (q (w 0xd445804361867a 0x2440988333158e 0x52250c09b0132 0x142c3ed852d072e) (w 0xf7c18681e51452 0xdf416982d7126a 0xf40048005088a 0x18a43cd8741007e))) (q (q (w 0x19421efc33d07a6 0x349430e87f30be6 0xce41738a8b127e 0x6d43e4840703e2) (w 0x255416982d7061a 0x1e744b3879b12ae 0x5419e83d30c52 0x12ae01f803d15da)) (q (w 0xf7c2538735098e 0xd843fd84a10ec2 0x1e6c4ab80050f2e 0x1e744f587a70d2a) (w 0xf4c31487a50ebe 0x37e419e80f501b2 0x36604c8009079a 0x1e5c06c8cf30ffd))))))) (q (q (q (q (q (q (w 0x18a43cd8741000a 0x37e419e80f507a6 0x137206cc009079a 0x3643f24361830e) (w 0x3104073876081b3 0xcf4004800507bf 0x143cb87e501a6 0x37e431487a70d2a)) (q (w 0x3641e98009079a 0xf36715833c81b3 0x1faa250c1871b21 0x440098503186e) (w 0xf4c314879d13d6 0xf3466a874c8023 0x1d0407a844d095e 0xf4c6fc86290f36))) (q (q (w 0x240028797067a 0xf42a2852c896b 0x1f7c6cd44cd807e 0x1fba285c33d0fae) (w 0x133619e81f5099a 0x32c243849307a9 0x61c05586b109ba 0x133400887250d02)) (q (w 0xb14163850b0f92 0x2a74174861d0c3e 0x1d7c3eb802f096a 0x25543d386950f4a) (w 0x36423e844d0972 0x1e6c3a080f50c46 0xcf41e98df90c52 0x4600480050f2e)))) (q (q (q (w 0x1d84065c30d1525 0xf5600280090306 0xb9c13c81f10b45 0x34aa25ac0f5153a) (w 0x258c39a824b04c2 0xb0c16b84ab158e 0x1fec1ea87c9096a 0x60c26787611356)) (q (w 0x440898179030e 0x24d422684af0972 0x3d404d80990122 0x11f41e6874d0746) (w 0x1e9c34a862301b2 0x18a43cd89550e82 0xcf41e987971bf2 0xf7a008c009000a))) (q (q (w 0x143cb801101a6 0x37e431487a70d2a 0x4619e83d30012 0x88206cc1df1701) (w 0x1445a48a571266 0xf560288a56879b 0x463ee80110fc9 0x8821efc4a70e69)) (q (w 0x18a2054ca8b0152 0x2c2404044ab87a6 0x6644b78e3904c2 0x2440048005093a) (w 0x2c343e442618136 0x24187830d1bf2 0xc3c57a44cd867a 0xf4c22644cf833e))))) (q (q (q (q (w 0x3d4255879b0e82 0xe400884cf1bf2 0x15163f2833d0012 0x187c575827d0a3d) (w 0x5ec26681f1080e 0x29fc0698c570222 0x1f5c3ef802f1342 0x255c3a0895507a6)) (q (w 0x12ac3d386950f36 0x442678df901ea 0x1f243f2833d0012 0x133601c803d13b2) (w 0x315c088817b1c8d 0xf4c3eb87df005e 0x1e6c4ab874112aa 0xcf407a87a70d2a))) (q (q (w 0x13b41b38b008abb 0x1fcc3ed846b0856 0x1944089858500a2 0x34c09e813705a6) (w 0x13343e487eb0aba 0xf419a89d713b2 0x12bc3d3869507a6 0x37e43f280f50a8a)) (q (w 0x1e744b38039099e 0x2b1c19e80110956 0xccc04c80910136 0x133600280090ec2) (w 0x130c1a487090ea9 0x2a74173816304f2 0x133430e863f0902 0x132c00287610666)))) (q (q (q (w 0x3d4255879b12aa 0xe400884cf1bf2 0x15143f2833d0012 0x44c11b822484f3) (w 0x30941748bff0a16 0x1ffc19c84bf153a 0xc344b183250f92 0x25bc5498261036a)) (q (w 0xf4c3ef802f158e 0x4c43d386e50d2a 0x37e43f280f50a8a 0x25540048039099e) (w 0xcf426584ab0f36 0x24404d809904f2 0x39c0a683fb0022 0x26413c849d0332))) (q (q (w 0x28743fd42378022 0x271a008c011046e 0x155401e80390636 0x1fda11bc0110fee) (w 0x1fda130c0110c6a 0x1f9213cc01112ca 0xf4e6fc834999f2 0x9842a987db04f2)) (q (w 0x8dc63580150f92 0xfc00887f7067a 0x241e942618012 0xc5c3fb4279867a) (w 0x543e483d30022 0x1fdc19e823718d6 0x984004803f0022 0x98463487da84c3)))))) (q (q (q (q (q (w 0x1092130c0110fee 0x14b21fdc3d10aa6 0xfc01e84258a76 0x52240c0110fee) (w 0x25cc11b87c904f2 0xfec3ed80110fee 0x443fb82610902 0xe1e1c3850c84c3)) (q (w 0x1fec65e81b51a99 0x27ac00887f70caa 0xcf40f88b130ee2 0x1fcc1c387eb07f7) (w 0xf429580150ffe 0x9841e885eb007e 0x33a43f243878136 0x1401d89ff0f2e))) (q (q (w 0x443fb80390012 0x1f6c1e984818ffe 0x242958015070e 0x17ac19e803f007a) (w 0x9843f9809b07a2 0xf4e32a87fa870f 0x1fac2a683490fb5 0x443fb833d07f6)) (q (w 0x15bc1e943498ffe 0x1f943b984b70f76 0x1f6c2a687eb1626 0x1f044ff84810f2e) (w 0xec2e481f10692 0x1fdc01c8009000a 0xcec19e87ff0022 0xfc01e85eb070e)))) (q (q (q (w 0x9843f983d10136 0x4461487f68077 0x14d41c7850c8677 0xcf43f28cf90fde) (w 0x10221a4c0110fee 0xcf467c87ef007e 0x1b744a08372870f 0xa7c61e822502f2)) (q (w 0x2443e682c1037e 0x1443f982150136 0x29c21c7c33d01ea 0x60c069876107be) (w 0x14089811102f2 0xb921e9c3d10012 0xf4c359895519aa 0xcf407a8051071e))) (q (q (w 0xb0c4c38ac6871f 0x131c1c38631071e 0x24002846d0f2e 0xcf404d80990122) (w 0xec13080110fee 0xd243f5833b08aa 0x32343fb403b8fca 0xee01d87db0022)) (q (w 0xd2600889730fed 0xee01d83878f82 0x1f240088af10fed 0x31443fb438f8076) (w 0x14bc3f743df8022 0xf43ff85eb19d2 0x443fb809b007e 0x31c42fe43fb8fe6))))) (q (q (q (q (w 0x1d943c38cbd036a 0xcf401e80391bba 0x1fac2c283df002a 0x102600887f71916) (w 0xfec1ef85e90cd9 0x1e5c13083d10136 0x1fdc18d8009000a 0x1f9401d87c90022)) (q (w 0x26e1c78099098e 0xf46008895b0fed 0x1f6c2ac84710869 0x24401f80390136) (w 0x1f2413080110fee 0x1fba01dc38f0076 0x8dc3e48279084a 0xe1c080803f007a))) (q (q (w 0x2bea048c0110fee 0x443fb803f007a 0x1f242a783d08137 0xcf404d801519f2) (w 0x1022130c0110fee 0x33e41cb87c90636 0x119400887f7067a 0x1d0c3fb4279882e)) (q (w 0x2be435c438f8022 0xe3c3e4805107a6 0x9842dc82790fde 0x11942bc803f007a) (w 0xcf401d87e501ea 0x1fcc3fd8417070e 0x2400287970122 0x24601d83f30cae)))) (q (q (q (w 0x2443ed84710779 0x443fb803f0072 0xe601d83eb07de 0x443fb846d0675) (w 0x5201cc0390077 0x145c2b140919352 0xcee29d801484c3 0x156a1c3c5330029)) (q (w 0x145c107438f8a2e 0xf4e28b85ec841f 0x521efc5df0029 0x14b400a43fb8a4e) (w 0x109629480148813 0x5221ac52b0029 0x145c10944818a62 0x83628b820c8427))) (q (q (w 0x52108c5170421 0x14dc00a44ab8a7a 0x130e2a08014897f 0x52266c5170ac1) (w 0x14e400a44cf8a86 0x149e29f80148a17 0x157a294c5350029 0x81400a452b8a2e)) (q (w 0x14b62ec8014840b 0x52297c5e50029 0x149400a45318bce 0x14ce2f080148a4b) (w 0x52103c2070029 0x80c00a41ff83fe 0x82610480148407 0x5229ac9c10029)))))))) (q (q (q (q (q (q (q (w 0x2aec00a4537949e 0x14ee57280148a73 0x5229ecb870029 0x2fc400a453f97de) (w 0x150e5b280148a83 0x522a2c8db0029 0x1c3c00a455b96fa 0x157e5b480148abb)) (q (w 0x522b0ca0f0029 0x29f400a45639322 0x17665af80148b43 0x522efc9770029) (w 0x32dc00a45e1994e 0x179e3a180148bcb 0x522f4c5171a09 0x27f400a45eb95da))) (q (q (w 0x17ce57b80148bdb 0x52302ca310029 0x32d400a460d91d6 0x190660780148c63) (w 0x52321c5171abd 0x145c5bc46819b16 0x1a966b480148d3f 0x52358cb270029)) (q (w 0x378400a46b9949a 0x1b6e28b8de88d93 0x52373c51716e5 0x388400a46e9992a) (w 0x1c1628b8dee8df7 0x381a384cb3b0029 0x145c13b470f8a2e 0x1fac04d801484ef)))) (q (q (q (w 0x26e11b87f2802b 0x1cd211bc0110fed 0x115c3bd45178bd6 0x24002803b0f2e) (w 0x1e3467c85168bd7 0xf428bc74d12e6 0x8dc01c833d007e 0x24002877b0e92)) (q (w 0xe84096832c8e7b 0xd1c32a86571356 0x1e3412786f30672 0x4404c873d12e6) (w 0x1dec11b803b0f2e 0x26619e8009000a 0x173459f83451369 0x93c244848f0b8a))) (q (q (w 0x1e344d389a301ea 0x12dc00a89730b0a 0x1f7c017863f19d2 0xcf43bd82370fae) (w 0x1e3c20b85eb0e92 0x1401d87970132 0xfc01e85170012 0x1dec11b8039067a)) (q (w 0x5600280090e92 0x1e3467c85e50e69 0xcf401f803d0692 0x1e643bd87490072) (w 0x560048005002a 0x1400a8c8d0e6d 0x102200ac2370012 0x8dc01f803d099e))))) (q (q (q (q (w 0x33a43bd402f802a 0xf61e880148073 0x310409380d50e49 0x2dac3b080470306) (w 0x1acc38e89ab068e 0x37743c7833906a2 0x370402681f503e6 0x3d4356839704f2)) (q (w 0xcf4008874d0ef6 0xbc2a7875309e2 0x1cdc232809b082e 0x1e3401d87970ab2) (w 0x2400280150692 0xbc01c803d046e 0x26c01e85590e6e 0x24002803b0f2e))) (q (q (w 0x19ca002c015046e 0x2a004c5e306b2 0xc341ba400b800a 0x3ac4fb8c768023) (w 0x17e200ac39718aa 0x2e7426c402f853e 0x1ec44740398976 0x1cc051403b904e)) (q (w 0x1a1c136893d0476 0x1e409581451162 0xf600283e907e6 0x2f040288b2d0221) (w 0x2e9201fc6e50d2a 0x1c84573404d8732 0x1ce12f823b000a 0x279a03dcb171775)))) (q (q (q (w 0x25bc14240999c02 0xdc413f824b035e 0x2c0c04c807309c2 0x39c4dd407386a2) (w 0xfcc1f78073088a 0xd444f38b031776 0x1ce4b183510ce2 0x21d204cc2810415)) (q (w 0x14051409b866a 0x49e002870a8147 0x1f820f9c00514a1 0x1439441f5800a) (w 0x92e00282a8846f 0x213a12fc0051021 0x144354279800a 0xa16002888484ff))) (q (q (w 0x1f12154c0051139 0x14458432d800a 0xd2600288c4867b 0xab21d0c00511ad) (w 0x142a242ad800a 0xfbe00288de87a3 0x239a204c0050ab9 0x143be44e1800a)) (q (w 0x151600285e08a2f 0x23ca2aec005126d 0x144a345e1800a 0x1ace00289688bd7) (w 0x2c6a385c0051999 0x14306471d800a 0x1c860028a088c1b 0x1a02392c0051379)))))) (q (q (q (q (q (w 0x144ce4681800a 0x1cd60028b5c8e53 0x38ba39ec00512f1 0x147294743800a) (w 0x1df6002898c8eab 0x542064c0050191 0x140ae4151800a 0x506002814082bb)) (q (w 0x229a002c0051cb5 0x98c2dc407380e6 0x1c6e782d71b5e 0x1e162528bba84c7) (w 0x98e131857300f5 0xb5c6d781dd0b71 0x1f0603d80071b9e 0x1d0a3e2c0e502dd))) (q (q (w 0x1ec447d407180e2 0x1edc4918d1f0672 0x127448386510f5a 0x18fc0b78071090e) (w 0x15e449187c5124a 0x12a407280708e87 0x39650e890680e3 0x1f043a1807102dd)) (q (w 0x74c4b7407184c6 0x1e640b78d1d0b72 0x93c47d42638ae6 0x3960728caf111e) (w 0x98c07287dd1035 0x24942b98d1f0672 0x229c038807b01cb 0x9442dc407b80e6)))) (q (q (q (w 0x1c41688daf077e 0x8fc68e816e84c7 0xb5c6d785b8877f 0x26c49145b99432) (w 0x124c27589068137 0x259c19486511376 0x99c3ce836506d2 0xfcc1fb83eb0c4e)) (q (w 0x26c11f89490b6e 0x16e407382cd1076 0x3942bc83111242 0x1e6449289230c7e) (w 0x229c03d807104c6 0x94c111407180e6 0xac456140738442 0x26e06f879880f7))) (q (q (w 0xa040b480c10145 0xccc45340c186de 0x98e1a8828a81cb 0x189a1fbc0f5146d) (w 0x2d4c00a45b78106 0x16e64ab85c9072e 0xdbc1ba82bf0551 0xd4c38e47438606)) (q (w 0xc9a3e0c74306da 0x2a9c31547c5824e 0xf7c62f47c98f3a 0x17c154825e8f9b) (w 0x48e02f812284bf 0x19522dcc5b91899 0x12fc4e647d192a2 0x1e5c6a38ce4897f))))) (q (q (q (q (w 0x1f6e12a85068faf 0x36323efc3df0cd9 0x28646bf42fd85fa 0x2bfc19788348fc3) (w 0x33ec2cc8dc71142 0x195c4c0859d162e 0x167648589ab0caa 0x63e3e0818f03e9)) (q (w 0xac188824503c9 0x21ba122cd4d1646 0x1cf44d847c1866a 0x28546f182d28fcb) (w 0xcd454988348fd7 0x1fac43747ed8b3a 0x2e123f5c3110fda 0x1fbe31f858d053e))) (q (q (w 0xcf412e812b0ea9 0x18fc332425d865a 0x9e627082788eab 0x1c823f9c4c30c71) (w 0xc3c3f647f781c2 0xa044f747ed90de 0x1ffe255839e8ff7 0x17841b6819b04fd)) (q (w 0xcd44b788348bc3 0x107a408c86f0b3a 0x20661ec83831c82 0x12c40c8b611ab5) (w 0x1abc3a8822500d2 0x1e743d186e513d6 0xa7c50f86270f4e 0x214c40881b510de)))) (q (q (q (w 0x1fac48487ed102a 0x20446a389070b3a 0x213e18687209073 0x8b242bc1cb1561) (w 0x7fe0e581ff0a4e 0x25ba116c7c10b39 0x1f0611688351a72 0x6d452189eb0f91)) (q (w 0x167443785930fda 0x1fac48487c11206 0x1f26116883512de 0x23d23e6c8390f9a) (w 0x12ac707847f0ab6 0x121c6c78ab3092a 0x300c283865106fa 0x1e6c3ce89eb12ce))) (q (q (w 0x1f34486863f0c4e 0x39c46c88b510a6 0x24241168839106a 0x240c2c987ed0fd6) (w 0x1f242ce886f0f82 0x1f5a2adc811036a 0x39c2ad830d10ae 0xb52116c22d106a)) (q (w 0x9e4145455b85f2 0x12c34542799982 0x8b23e0cbd30446 0x2cc11647c99a9e) (w 0x1f3618687d68167 0x8fc4fd80b50021 0x1f34003807b0392 0x1ee3e4822d0562))))))) (q (q (q (q (q (q (w 0x167403d83331141 0x257a03dc7c9106a 0x4644fa47c98562 0x178208cc71d0402) (w 0x99a100c2b5061e 0xc3c5c9432d865a 0x1f3622f8b6a8bc3 0x1f5e6ec8d0309c1)) (q (w 0x1fb61168d1d1be1 0x8b40e789a51431 0x309c5a348118f2e 0x16144a2813b1c1e) (w 0x10434a88111206 0x2434313879b0f4e 0x258c06988151112 0x8fc50c8a35175e))) (q (q (w 0x22d43cb81a5039e 0x24242ce822d11b2 0x20d403d88530fd6 0x1ee1168d710fda) (w 0x1e5e07383331069 0x1ee2ce807b1142 0x1ec50c8cdb05ae 0xe9c5a8407b845a)) (q (w 0x241a3f5c98b14ae 0x1672059c07b0166 0x2cc510459d8f2e 0x241c11682b51bc6) (w 0x1f842ce88a100f6 0xd0c57e407b845a 0x21ea059c6650cc6 0x123c26e422d8dee)))) (q (q (q (w 0x15c4286459d881e 0xe7a286c3fb0bb2 0x100c28e46f78ac6 0x112c46a479787fe) (w 0x1ef622e87bc8fc3 0x23523f6c95712f9 0x2b4c6fd481188b2 0x287403d48158f7a)) (q (w 0xff40288ab6906b 0x23a241cc40107fe 0x117c46a48538c66 0x21ae07a845090af) (w 0x1dbe2c284f10edd 0x15542a788e511ba 0x153e20183ff07fa 0x1ea437cd1300f5))) (q (q (w 0x116c435447788ee 0xff442b83b090d7 0x1aac315485787fe 0x11a402883b10d57) (w 0x221622e88d490e7 0x22262318e3317b5 0x1f82446c33915c5 0xffc314879b0e82)) (q (w 0xaec06447e18802 0x1ec4088bdc8193 0x1d7c32b84870936 0x1ea408c6270f4a) (w 0x66403d446b88d6 0x11b6236807a8333 0x1ea23dc47b00f5 0x11bc03d449b8936))))) (q (q (q (q (w 0x127624e807a88df 0x1ea211c42300f5 0x126403d449f893e 0x109e213807a8933) (w 0x1ea262c4c500f5 0x10ac03d44df89be 0x10b6216807a8857 0x1ea271c4e300f5)) (q (w 0x139403d44318862 0x11e623c807a89cb 0x1ea0cfc19f00f5 0x64403d41938326) (w 0x6860d0807a8323 0x1ea0cec19d00f5 0x139c03d44ef89de 0x13a6274807a89cf))) (q (q (w 0x1ea275c4eb00f5 0x132c263407b89da 0x10ce2658432898f 0x12b223ec4cb08f9) (w 0x132c0d144ad8996 0x1618080048347 0x63a265c16b191d 0xd4413c418f8606)) (q (w 0x46618c811884f3 0x2dba267c54f099d 0x6ec0d542ff85fe 0x55e0ab8c988357) (w 0x28c0fa85330c2d 0x13bc0b681a109db 0x11643f1454f89ce 0x20442b188e8913b)))) (q (q (q (w 0x22964f6878a9143 0x2392458c59911c9 0x126c2be85991112 0x2c5c32a86570af2) (w 0x22c2444c8a11186 0x203c2be8bf5135a 0xffc4b9849b0952 0x23404580870802)) (q (w 0x121c1e583c9078a 0x195c2f38655109a 0x228645088c3162e 0x2226450888911d1) (w 0x1952450c45d0fc5 0xffc63048b195ae 0x22e662688b58802 0x203a462c47b0c6d))) (q (q (w 0x112c22d88cb92e6 0x13c43cb87770d8a 0x204447488b111ba 0x10041ff88d5106a) (w 0x127c32c48119112 0x18fc2db8662893f 0x204447684010806 0xffc1fe876e8cb3)) (q (w 0x1dbe40888ed0806 0x17da444c46d1851 0x161420183fd114a 0x204447688e511af) (w 0x236e44488e891b3 0x1ea46cc8dd11b2 0x19cc13f81a10172 0x77c134826d0e1e)))))) (q (q (q (q (q (w 0x15e42c6829510d2 0x100c1fe85f7173e 0x2294472881111da 0x1c3e46c888911d2) (w 0x1a04461845d1a79 0x235420083ff0e1e 0x1c3e46c888911d2 0x23a4387865911e1)) (q (w 0x22d43cd470f9112 0x1c3c22a88b8914b 0x1c3e46a888911d2 0x2366478868f1735) (w 0x298a46fc79b1bf5 0x203c46188b50f36 0x11bc23588e911aa 0x2292470c45508da))) (q (q (w 0x23a4452cdfb08ba 0x239e470870f0d62 0x23ae213849909cd 0x22c04388e70fc5) (w 0xf2c1e483c5011a 0x289c5cd48e79186 0x19cc2bc88f10c7e 0x277c29682850c1e)) (q (w 0x139c03d84870afa 0x23ac47384ab0856 0x2044476870f11c2 0x155c6aa884c91cf) (w 0xa14570861710d2 0x1ec2be85db0ce6 0x238447588ed0856 0x23c43b889eb0e1e)))) (q (q (q (w 0x1e5c3b987bb1736 0x204447388dd09e2 0x1e5c4ab88de8ee3 0x1dc446187e309e2) (w 0xf14046808b010e 0x237447383cb0792 0x235461188ca8ee3 0x13c420084031186)) (q (w 0x28ac4e1888311ba 0x1c3c473877111d2 0x26bc474477191c2 0x1524524857c8ee7) (w 0x1c3c47088eb0712 0x221446147e38ee2 0x20445fc88d8910b 0x1c3c3b987e3110a))) (q (q (w 0x23ac2be88e10ee2 0x2352387c70f11c2 0x74c3984771914a 0x11b43b9473183c6) (w 0x2b24461877111d2 0xeb455085f68ee3 0x1e943d186c30d5e 0x100c1ff83fd0c4a)) (q (w 0x23404580871142 0x1cc41e583c9078a 0x203c625882e875b 0x114c230833501d6) (w 0x17dc3c38741116a 0x100c1ff83fd0b1a 0x114e40888ed0802 0x114c43481df177d))))) (q (q (q (q (w 0x22e4230880e83bf 0xe2446a81df061e 0x236c1d688c308d6 0x23720efc77111ca) (w 0x204447681df11ae 0x5d40fa89de875b 0xc3c0cf811f09de 0x1e5a229c42b01c2)) (q (w 0x6fc29e473189e2 0xab4125884d10d2 0x12ac29d83df052a 0x255c37284c50e62) (w 0x19643cd87a711e2 0x77c46e842b0c4e 0xeb61d688e50e1e 0x23541d688a51185))) (q (q (w 0x196624c84ee875b 0x220c4078cf911a9 0x21342a989731186 0x154e4e186b11ba2) (w 0x158c461805110ad 0xc54407884d1622 0x255c366863706ba 0x16142fb87870f16)) (q (w 0x220c429855311ca 0xeb4474846d1386 0x100c1fe81df11ba 0x1f820efc81111da) (w 0x2340458087113a 0x77c1e583c9078a 0x34543b788e4862b 0x11c43f9831511d2)))) (q (q (q (w 0x23a21aec31511d2 0x274a1d6c3150622 0x2f642af89d11b0e 0x21c08083ad06ba) (w 0xf241e2808d0116 0xc5447484710796 0x21e18a88e91196 0x38455c8c43153d)) (q (w 0x10041ff83fd08ea 0x235422b831511d2 0x22e0ef80871186 0x23b426788391099) (w 0x115c18a88e91022 0x77c04388c311aa 0xeb431a808b101e 0x1ea043c31511d2))) (q (q (w 0x1362045c42d0342 0x1b9c339408d9a86 0xdbc15d82ab03e6 0x77e186865506da) (w 0x7ce2e582990bf5 0xeca18ac2bb06d9 0x14821aec4170d56 0x1d0a16fc61f05be)) (q (w 0xa7c50f418f831e 0xf160d082a8875b 0x2a8a1e4cb750f4d 0x21c59c43cb810e) (w 0xffe0438b4687fb 0x1cb2200c0870d15 0x21c59a4403810e 0x11d6043869288af))))))))) (q (q (q (q (q (q (q (q (w 0x1a82047c087011d 0x21c34444cf810e 0x1a2604387328aa7 0x1a0a345c0870e21) (w 0x21c33c4683810e 0x125604384948cf3 0x2eca349c0871369 0x21c36746a1810e)) (q (w 0x1ac604386c68d57 0x2d62363c0871809 0x21c35446cf810e 0x1b9e0438b208d53) (w 0x19fa387c08715dd 0x21c63a467f810e 0x1cb60438cba8e23 0x2baa398c0871909))) (q (q (w 0x21c0c44733810e 0x1d0e0438baa8313 0x13a3b7c08718e5 0x21c6fb404f810e) (w 0x1dce0438dfc8ee3 0x6da3cbc0871295 0x21c5bd41b7810e 0x1f8e0438e248fc3)) (q (w 0x122407c0871c8d 0x21c01f4049810e 0x5f6043817c807f 0x2512043c0870f81) (w 0x12645b647c18b1a 0x20be38683829023 0x15a41cc0e11431 0x1c4c20140578d36)))) (q (q (q (w 0xdc2426c3830d37 0x2652429c1a1057e 0x194a42bcc3b1b12 0x24922d4c49b0b52) (w 0x126412d48699872 0x6840c984ec9107 0x384187811e89db 0x22760d78734910b)) (q (w 0x185a2dbc5b716ad 0xa2405142ad855a 0x22860cc83708513 0x6f414b829d0795) (w 0x1441ea8db91656 0x10c403d48a583e2 0x22e62c98a84916b 0x125e24b86790e9d))) (q (q (w 0x962046c08d0c5d 0x20c33142598b0a 0x64c0d080a28e9f 0x92e12586149187) (w 0x49c33284310b82 0xa22465c339069e 0x9b413480b502d6 0x10c41ef86148513)) (q (w 0x235619c827f14c2 0x253400983ab1031 0xa7c11285070bfa 0x1aca1d5c589037e) (w 0xc341b6836f0326 0x1b944f583aa9033 0x27b43d3879d0f16 0x1c3439643ab8c4e))))) (q (q (q (q (w 0x1074009861b0706 0x2ddc28384170826 0x1b944f585fd044a 0x1e743c587bb0082) (w 0x189c4f6879b0f4e 0xa7c0df85890756 0xe0c38a878291af 0x105c20980130bae)) (q (w 0x8945ff8c030a0e 0x1b944f585fd0bf2 0xeac3d3879d0f16 0x6fc2c4862713da) (w 0x20622ebcc21053e 0x5c4263471586a2 0xdbc3d086b291b3 0x12023d0c30d06da))) (q (q (w 0x385246dc1e7072a 0x12dc6a048dd83e2 0xaec4ef48e188ba 0x30b411248e58aae) (w 0x1e9c3ce86e513d6 0x23a62ab8a3891cf 0x23ae0c6834f06e1 0x7d2476c1270649)) (q (w 0xbe41d08cc30996 0x37ec1cb8c668997 0xa8c021822491df 0x126e24d86528087) (w 0x13ba329c30d198d 0x1a8a478c46b1106 0x7045a146a38096 0x23d6253825a91e7)))) (q (q (q (w 0x13841a687d70e99 0x16ae47a8d1d0b56 0x8ec1f580c70145 0xac343801f04da) (w 0x1f40a7812b0e9a 0x16ac0a0825b1a3a 0xcb20a0c8f504ba 0x1d34121807903ba)) (q (w 0x4920a0cd1d0282 0x7a433d414f8e3a 0x307c6e582e301da 0x6fc2c48ca884b7) (w 0x1c64026425d89e2 0x3d407884010796 0x355453b83d4809b 0x19e434c432d837e))) (q (q (w 0x16ae549882687d7 0x19e63b081dd19c9 0x1ac45a683430cc9 0x5ec0878111014e) (w 0x1edc3e1882b01ea 0x29e3d386950f36 0x352a33cca150cf1 0x67c1b94687896e)) (q (w 0x23d638e836a8faf 0xaec29384350406 0x80e41d85c10632 0x23e625b86871ab1) (w 0x88c1108dc30549 0x100426d86eb0752 0x208c47c818908ea 0x189c3d386e50406)))))) (q (q (q (q (q (w 0x112c22680f705c2 0xe7c22e81010f7a 0x348c3e1882b0746 0xd1419c8c15096e) (w 0x1dbc3af86c5145e 0x23e40c48c79079e 0x1b9407a82e11002 0x1edc25b875f0f4e)) (q (w 0x11643e187a51056 0xd0c1a286270f36 0x1d0422c84b7089a 0x10a101c6270f36) (w 0x1dbc3cb83f50036 0x105426a83b307c2 0xb8c13d81e9009e 0x192432380f901ee))) (q (q (w 0x28bc22686691476 0x1f0c41580490406 0x1edc4ab874112aa 0x1b0c3d386e50f36) (w 0x116431387a50ebe 0x17f42e94043896e 0x1c64345877f07c6 0x10541cd84d50e2e)) (q (w 0x1a1c32486470896 0x1abc66e8a2f0cd2 0x1e8c3a087b70ebe 0x1164317879b0f4a) (w 0x1352042c085096e 0xf8424b4203815e 0x2143ea81850766 0x135426d86c30f62)))) (q (q (q (w 0x9ec225851b082a 0x113407c8a3b05c6 0x1d0466e86690c8e 0x1d7c32489551ada) (w 0x1edc51786290f4a 0x7e2042c4b708b2 0xecc02780530002 0x1dbc34c86d907c2)) (q (w 0x21423a808f1c52 0x1b0c3af841509aa 0x112c13d87a50a36 0x192432382e30c52) (w 0x19a451d80f901ee 0x35b466e844d145e 0x11644aa87410f6e 0x2772000c24f096e))) (q (q (w 0x205a000c0010f36 0xb42027c8551b02 0x21642e805399ae 0x328a07cc7dd1005) (w 0x1c2a0c2c4591aca 0x7e618682d313d2 0x3e21e7c2e10d2d 0x2c5c6b540f983f2)) (q (w 0x146460a43f58caa 0x12dc22584158c36 0x113224bc7b70e82 0x125c09082dd85ba) (w 0x1e6c3ce874112ae 0x3e428cc1f10c5e 0x3e600084b708b2 0x3e42fec0f51a7d))))) (q (q (q (q (w 0x327a07cc4b708b2 0x1164324c0f50da2 0x1a1c6904697896e 0x1e6a34cc4b708b2) (w 0x116425b8629079e 0x301c3f143cf8002 0x2914248876f0d16 0xea426a84db0312)) (q (w 0x1d0467b8cdd0f6e 0x12dc3a0844b096e 0xf3c110821d1c52 0xd0c1a286990d42) (w 0x1e9c372869701f2 0xb7467b87a50ebe 0x4314879b0e82 0x19ea1e7c459096e))) (q (q (w 0x86c15281bd1656 0xd0c25b8e288d8b 0x624248876e8da3 0x6a426a84db0f2a) (w 0x2ea4111867b0752 0x112c07b82e10d8a 0x11d437586d1089a 0x33741a183450d42)) (q (w 0x6a625b82dd19ee 0x6a41d4cbc711f1 0x1e7434b80f90002 0x1e943af87a70dca) (w 0x12dc314879b0e82 0x6120d4c3cf08b2 0xd143b78e2907c6 0x33dc66e80010686)))) (q (q (q (w 0x31e21e7c459096e 0x1d7c3db817d0312 0x33743d186af0f4a 0x12dc3cd874119ee) (w 0x12dc3cd87411c52 0x12dc0d483a902fb 0x3e40008343068a 0x1d7c3d386e50d2e)) (q (w 0x18a43cd87410f4a 0x80c26c41a988b2 0x211c18a88a68407 0xc3c1868802862b) (w 0x80c20e8a128753 0xd1425b817d0d0e 0x1a5c07c80010686 0x1e8c35787a50ebe))) (q (q (w 0xdc20bec4590c4a 0x200c40d82bb07ae 0x121c038865a87af 0x103c71443e38192) (w 0x159c2e98c150ede 0x1e0c038865b0f0a 0xf8c26a8203011e 0x12dc67b8cdd0192)) (q (w 0xd0c1a28319062a 0x1d040be83d70f6e 0x18943d2875f0f36 0xcfc07c86970352) (w 0x116425b80010672 0x4b40b381508193 0x2164187832701b6 0x5f41eb80c9108e))))))) (q (q (q (q (q (q (w 0x6a431287a50ebe 0xce425b84590d2e 0x15f2064c001067e 0x116428c40db87e6) (w 0x294a07cc001096e 0x1ebc10185850b22 0x3d40c4412d9c86 0x10841cd84db1c76)) (q (w 0x1a4c39c871b0b9e 0x12dc23a8553169a 0x5f6155871c82cf 0x15a420784850d25) (w 0x2eb43d784d50266 0x12dc22c84931312 0x2c3c0c441338c7e 0x12dc22c84d90406))) (q (q (w 0x6260008343068a 0x1a640508585009d 0x1a1c0c381b50d9e 0x12242478b9712de) (w 0x41a1834508b2 0x6a6587881e809f 0xce4027836f061e 0x33dc66e80c90002)) (q (w 0x116425b8c7902f2 0xaae3d08822809f 0x419c804f0086 0x20240c38b96809f) (w 0xdbc1878489091e 0xcfc19c804f1156 0x33740648001068a 0x12dc63c817919ee)))) (q (q (q (w 0x1b943af86af08b2 0x1e943d187410f6e 0x1714312879b0f4e 0x432f8459030a) (w 0x123c04f8b8e809f 0x1d7c16e81890912 0x1e743d287410f6e 0x216407c862f0f36)) (q (w 0xce425b84590f42 0x1fc449180010cbe 0x229c064804f1176 0x13e000833f009e) (w 0x27e491868f0add 0x17ec2fb8687079d 0x1edc3af86af182a 0x1e6c3d287a30e82))) (q (q (w 0x27c67484170c4a 0x32425b8459009e 0x27e18787aa809f 0x7d404f8649103d) (w 0x22ac41f83270256 0xce425b84590ade 0x27e000833f0192 0x1a3a0c2ca931045)) (q (w 0x367c3c9431588b2 0x624244848f102a 0x1e943af865f0686 0x1d0416e8cf719ba) (w 0x12dc00086290f36 0x17bc06481a908b2 0xc3c0278315013e 0x12dc314879b0e82))))) (q (q (q (q (w 0x10c411404f88b2 0x6260278a92813f 0x27c0d4cbf705a1 0x10e02781890086) (w 0x21416883351b49 0x4cc2b7404f842a 0x1edc3af8cdd19ee 0x1e6c3ce87a50e82)) (q (w 0x21625b84590c5e 0x10c0008343068a 0x1a5435e881e813f 0xb4c3d380d301c2) (w 0x13c04f885d0c5e 0x13e02180c908b2 0x217407a81831a2d 0x214187830d103e))) (q (q (w 0x116431487a70d2a 0x3240008343068a 0x482021c04f0086 0xd142d184970a36) (w 0x1d0416e89570686 0x10c225804f896e 0x1e943af82030f3a 0x12dc314879b0e82)) (q (w 0x207a042c00108b2 0x2142b7809f8fba 0x32425b84d90306 0x1e943af879b0f6e) (w 0x207a042c4590c52 0x48606980e11882 0x3d407c84a11ca1 0xc3c186881f10ba)))) (q (q (q (w 0x214249812105a6 0x1e943a086950ebe 0x1164314879b0f4e 0x41a18345096e) (w 0x12d2042c0430192 0x1d7c250845105ba 0x3d44aa87410d2a 0x207c3cd87a70f4a)) (q (w 0x32c187885d0c52 0x3e622c883f1526 0x3d4250804f08a1 0x100a090c741096e) (w 0x4ce2b5839b0e32 0x123c2448795082a 0x18fc021804f0406 0x33743d2875f0f3a))) (q (q (w 0x15bc000874105ba 0x1164314879b0f6e 0x74c3c6404f896e 0x23e40b341899a66) (w 0x62440b812d091e 0xea418788011c62 0x13c71d8ac105c2 0x337467b856f0242)) (q (w 0x1a5437289670ebe 0x1e743d287410f6e 0x1164314879b0f4e 0x10c04280f90686) (w 0x12dc00083450192 0x1e6c3a08e3a8243 0x341c07a8c9f009e 0x116407c8121133e)))))) (q (q (q (q (q (w 0x3240008345096e 0x4ca000c0850086 0x10e32f8793092e 0x305438b86470d15) (w 0x10e3db80430736 0x183a027c5af1061 0x54441440858856 0x3e633c88248193)) (q (w 0x20d2090c1af02dd 0x29fc412412d8002 0x4ce2c2858d106e 0x12f40208e271c51) (w 0x29c411804b00a2 0x20dc0698a810222 0x1d042c2858b0266 0x1e6c31f87a70d2a))) (q (q (w 0x170405940a781ea 0x10ac2c885810c2a 0x14453f882d106e 0x43c08980d30096) (w 0x20641b8882302f2 0x29c41d88cb056a 0x1edc3e1882b0af2 0x18fc41487a70d2a)) (q (w 0x3d43cd8955146e 0x1a0c25e844c814f 0x2ce2808d8f09e6 0x19f406982c718b9) (w 0x2cc0da81c105ae 0x2ce23080f51762 0x43c0bd804b0315 0x2a0406988230222)))) (q (q (q (w 0x1e9c34a80f514fe 0x2cc50288228267 0x1c0c3658133106e 0x1ebc19b86ff0e02) (w 0x20ac0008251014e 0x1a543a084610f86 0x20fc3ce89eb0f4e 0x1e6c4aa8a37025a)) (q (w 0x1f7440080f50c4e 0x2ce18681a8814f 0x12f424a41339046 0x6fc6018d8f089a) (w 0x42c987af0266 0x27ac3a084611056 0x1e6c096883f0f3a 0x1f7440080f50c4e))) (q (q (w 0x44a099c0a7104a 0x14414b829d0d62 0xd0c17441679692 0x44462e8733042e) (w 0x5be0da82d701a6 0x389c1dd85491075 0x208c340846b1b0e 0x55c0b7816682f7)) (q (w 0x5ec41680510226 0x4cc41b8a811046 0x20ac00080a7104a 0x1a543db84610f86) (w 0x1e6c4aa87a70dca 0x1f7440080f50c4e 0x10c426484ea814f 0x6644758371024e))))) (q (q (q (q (w 0x39c0a64133893a 0x66409981f50256 0x11846264133893a 0x59e013896e82af) (w 0x2a3c6ba842709d5 0x664073814d12de 0x3474005416f893a 0x38e40b3816f02f7)) (q (w 0x13ba0b3c49d0332 0x626235816f8856 0x28a0c5c461078d 0x64405141a9885a) (w 0x7344ea4191833a 0x8ac02f83d0833b 0xc1c102860d0aba 0x85e263867480bf))) (q (q (w 0x462115c39715a9 0x2102002c00502fa 0x2e0c00241198c86 0xb86197834682fb) (w 0xc1c4fa871d0239 0x5f6185817c823b 0x188c185c18f071d 0x73418ac05f02fa)) (q (w 0x76c18a43c7800a 0xc5600283c70e6e 0xf3e0cf846f0249 0x17c00281db0615) (w 0x17a0edc17d0c46 0x13ba185c17d11c2 0x1f5c1548431004a 0xc1c0e481cd071e)))) (q (q (q (w 0x8a40be862300be 0xaa2012c19f000a 0x7260cf87d7116a 0x7243cc80151899) (w 0x325c06e80250992 0xc2c0cf846f079e 0x8a40be830708ba 0x197402f8005044e)) (q (w 0x76c18a80051a8a 0xdcc263819e802b 0x3ec1ab83070ce2 0xf1c3a6835705da) (w 0x8a418381db002a 0x16a00ac005044e 0xbd200ac01508e6 0x6b44db86b306aa))) (q (q (w 0xdaa012c005060e 0x3ec359822f05d6 0xc1c005802b023a 0x944f9871d000a) (w 0x1a32002c25f002a 0x73c00540158cd6 0xdf44c5402583ba 0xe7c240405b888a)) (q (w 0x1ba41ef84ab00bf 0x4761028b6e81f7 0x9da0bec331068d 0x72630b86190ae2) (w 0xdca0e6cda905e1 0x5d450341db9186 0x36ac6f28ab0840b 0x89e42d830d13d2)))))))) (q (q (q (q (q (q (w 0x8a6402897310ed 0x18d2117c177098d 0x21da12fcb151922 0x38c5d042778622) (w 0x11b443b40e3904a 0x9dc31b887685d7 0x14245d7427785d6 0xbd65a0865485d7)) (q (w 0xc1e1888ded1851 0x3a44eb430b90ee 0xcec37b8538862b 0xe3e549882486d7) (w 0x9dc1148a750306 0xe3a1e3c8770622 0x21e413b83c70926 0xe3e43b83110616))) (q (q (w 0x11941d986cd0eb6 0x8a40288277082e 0x21dc1888c92878f 0x1b9c08b810c87af) (w 0x2b2c14a829b0546 0x21c42c28bb10702 0x1b343578b6b0122 0x1d74436869513d6)) (q (w 0xe3c3b187590eb6 0x1194185887910ca 0x8a40288277082e 0xf5c1e388770622) (w 0x45e1998862821b 0xdb42f58351104a 0x179c6ae887b0a2e 0xe8c08688430636)))) (q (q (q (w 0xc2c43c827710ee 0x6b417f410d8bde 0x8a40808b6301c6 0x284443b40e390ee) (w 0x21dc188810d10ce 0x33e43648534821b 0x132c08b80e284ef 0xc2c43c8cf910c2)) (q (w 0xc44384822910da 0x38e086887510ee 0xc440718d1510cd 0x38e086887510ee) (w 0x21dc071896d1085 0x1fca071c10d10ea 0x15c42a1410d88e2 0x8a61fd85d90c82))) (q (q (w 0x331217fc73d12dd 0xc9409581af098e 0xe3e1a8830b864e 0x37fc19243c788d6) (w 0xc921ebc3510cde 0x1ec21f1c445113a 0x21e422c86290106 0x20e07184a9093a)) (q (w 0x1edc4f58d7d145d 0x10564ee879b0f3a 0x15e430d8add0aed 0x1edc4f585070a06) (w 0x6bc313879b0f3a 0x11141be87351c5a 0x39c0da868110e2 0xbe4430447581c6))))) (q (q (q (q (w 0x11d423584858002 0x21b40718a930106 0x21b21ebc3d710f6 0x21c4071805b0106) (w 0x39c1a883e280b7 0x11d41c7849c88eb 0x6d4392805b10f6 0x21ea02dc3d701ce)) (q (w 0x11ac4368485078e 0x16e54980e300b6 0xa1c20a819902a5 0x21c4041844506fa) (w 0x27ba041c86d01c6 0xa1e37d81b11b0a 0x21ec4bf88610fd6 0x1e9c4ab86e50106))) (q (q (w 0x21b41cf8dfb0f36 0x188c438855d1b4a 0x219c07381b501c6 0xa1a041cbdf00b6) (w 0x188c4bf886111ba 0x21b4438886701c6 0xa1e6d2855d073e 0x1e4c22780cf0e61)) (q (w 0x262c1cb85cf03d6 0x8840f3848109e2 0x12f440285c100a2 0x18fc55f846f0cca) (w 0x1edc3a087cb0f62 0x18ac3d386e50f36 0xfea067c0e308aa 0x2a142f78565147e)))) (q (q (q (w 0x21e44ca85791682 0x3694143887b019e 0x6d407186230aba 0x21b4438808310ce) (w 0x16e5ef805b073e 0x20e24e846b07c5 0x2c72067ce5d13ad 0x1c2c16b42878d76)) (q (w 0x3840fe870a871f 0x7f617d855d05aa 0x38a17dc1b5169d 0x12740c443d78c4e) (w 0x67c0c444158332 0x121621884ea88eb 0x25fc412834b022d 0xe840618614822f))) (q (q (w 0xd542f781f51682 0x16dc30240c38552 0x45c43c80c310ea 0x17044cf8ba1062a) (w 0xf5c3cd87b70cca 0x192c071833905f2 0xd5c43d834b10c6 0x2ebc0d683148187)) (q (w 0x30e0618e171742 0xdb208bc19303e9 0x45c1b640c18182 0x7d41b8411786de) (w 0xf5e4cc898e862b 0x9fc1998c5b1049 0xc3438a881910c6 0x3c00b8220892f)))))) (q (q (q (q (q (w 0x21b407a8804801f 0x128619c8560802f 0x21b226ac5270a89 0x1264685451788ba) (w 0x145e28b80e28a33 0x19ba28dc4af1029 0x85a29ac66d045e 0x43a0b8c67502e2)) (q (w 0x113229cc13d0276 0x1cc46b04543895e 0xc344f480ce8a8b 0x164434440cf9086) (w 0xeba2b4ce430ca2 0xb1433e8731008e 0x1c646a482e3073a 0x1994201827b0ba2))) (q (q (w 0x44f883430966 0xb6c110404788c6 0x210c0da805b00a2 0xb0c43180cb12de) (w 0x32e41280c310c2 0x2a4a16dc27f1521 0xce4041439d861e 0xe1416b8d7500b6)) (q (w 0x11ac073849d088a 0x12d449a40838332 0x1a543a08da5186a 0x3d41618bcb0f4e) (w 0x38c314879b12aa 0xe8c1c2c0c310c2 0xe74402845510da 0x25ba25ac96f08d6)))) (q (q (q (w 0x21ec25a8863078e 0x38c235886d0002 0x38721e3c0c310c2 0x1cd40518021085e) (w 0x4ac0d7824713ae 0x964193832510ea 0x12a425388791a16 0xce443883e3090e)) (q (w 0x25bc0da805b0e4a 0xe1202dc0e701c6 0xe740418805125a 0x16c43183a301c6) (w 0x13f4500405b90da 0x91e215807a835f 0xe0c00c80130229 0x56c25d81648033))) (q (q (w 0x15b4603415b81e2 0xe0e372822282cb 0x13a427784c50351 0xd6410b41a99186) (w 0x5b416d4217813a 0x77c33984c70126 0x131c33641df842e 0x2c5c6858571106a)) (q (w 0x17ca10bc35b0caa 0x342c2b8821703be 0x17bc32a8835162e 0x384030814e83bf) (w 0x16c4b74061861e 0x53e61383fe80b7 0x6e417380a90099 0x96c33d8c1f04fa))))) (q (q (w 0x2d446a483990e2e 0xb9a10bc1f11622 0x25543a082db85ba 0x7c43cd82dd95d2) (w 0x23a429d88430c56 0x3d423088750856 0x132407180c310c2 0x64c46184af03ea)) (w 0x21b4215818909ce 0x38590ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,572023679639806007),(1,163421384845592134983488684036),(2,12282306713),(4,140203907596463),(5,1327236),(7,1333088032240345093),(8,11812544672),(10,9408924976507130470472),(11,774702702482784279),(12,802269773511268712308472545305),(14,30528992835895347489480709),(17,1026932878649893001),(18,1417381),(23,13577312605488510509097),(28,945892580172179104599559045151),(29,100063074762780),(30,66800715541046731430125701),(31,589383682495798378569314784425235984842756),(32,15237582624162864029737),(33,37726427249775362689528655533120538207825244446770),(35,157162158239518346177591175070529959768289024766745091038830002182),(36,32704913009209876605800956437195474138309761245190),(38,3991973598836543706267232717907113371662073860),(39,9335119983066949582876),(41,138550814515324),(42,9740205143287027277828),(43,22972247214594934089785348),(45,972888031974629420),(47,130855306838118),(48,972888032108814481),(49,756688309946753156),(50,900803498022609028),(51,900812295524974729),(52,13577366650331427348521),(56,131957301051450),(57,1333090231465066504),(59,140203504943291),(61,999917878492004448),(65,905318093638336556),(66,8892402629997261037664),(67,3300600133066815493287998084172159690492493830),(68,1711436585126076507),(69,999917878022119520),(70,4464548966684787671072),(71,1823983139865886726),(72,136904567095398),(75,101165808410761),(76,819752450236145826),(77,1080952981279645808),(79,16912449560),(80,15369281576),(81,11678236816),(83,5755956174676348559388),(84,89464975159887706387152913),(89,92919201857564),(91,136905372770487),(96,104465954037911),(97,12282331180),(98,8560230603689764896913),(100,8892159393830839730204),(101,89466856660234728311586841),(103,11543085096),(104,15384809751750262292499),(108,129207985799341),(109,15906717917),(113,11543707692),(114,1080966173539827741),(121,465523227511554482182240438307168861601796),(124,101165539098652),(125,140203907137638),(126,10604445847),(127,12215050385),(134,136902688047206),(139,132503903338592),(140,76775644883490027472691228),(141,106389641527147773028442129),(142,828762948092756070),(144,102815411495068),(145,65288783422205408773849233),(147,12819325072),(148,10404391531424638001170),(150,1139480532833984567),(153,1144046809053896800),(160,1144017121300422782),(161,4685981958111746170921),(163,8744752091471887663276),(164,1085498367650930864),(165,7047493993659207155852),(167,381130873798179934303072853734262124519444),(168,132503702012064),(171,226507516207129),(173,8783305935240596738044418047860761),(174,132503702012061),(176,12986944727638819987479),(178,227056601096242),(179,132503634681952),(183,8892321554206771380320),(184,1148548759615135841),(185,60453338465722316868493460),(189,11611119748),(190,102262970974253),(192,84628054184644544429211665),(194,101166344372252),(196,1085488469965537376),(197,4464503913093844582425),(199,16174735513),(200,95668317397088),(201,10805829728),(204,10805813344),(206,125907571646627),(207,10805780576),(208,10805715040),(209,5940563246247708852321),(212,9408830388270638940256),(213,1022569000003632902621381337123),(215,4464575992130573991972),(216,100067035119783),(219,2150158270166174178968100162125830),(227,247607956756579826726766428164),(228,76775681921121956176199783),(230,855785096552390808),(234,11342749740),(237,855785096082735200),(239,1148557004744040492),(240,129757741424773),(249,13577312601638340780077),(250,16174686366),(251,10846928735012546469922),(252,169),(253,10847144912193109418018),(254,1499305),(255,132502493880422),(256,140203907195033),(257,12986944728738600517649),(258,1148540512875503775),(259,100616522457190),(260,100617059360870),(261,819750800968704162),(262,783718705347706983),(263,819747502366670951),(264,819750800968704103),(265,819750800901554279),(267,2194765611098959631999663781142547876599447844327285374980),(275,16643981352),(276,5152348606011197904620631839015014),(277,4464575984983681343510),(278,139654956302380),(279,14966841441),(281,13577312604388260651025),(282,126941380505638513257439277),(283,131403519107230),(286,15772115119),(288,8892389086209070366883),(290,9187505470039255220376),(291,8892330561406026121312),(292,126044536783330444550307876),(293,8892402629995650195614),(295,4685909891718998056985),(300,4612231016111485452324),(301,7971754517009027080008749750992900),(302,36574175471429483755839529),(303,9408961006402587254944),(304,9150666052577034305639),(305,17114292380),(306,139103926198300),(315,41376866530884010656958995229128859673),(316,17114734779),(319,17114325136),(321,1139541009127276584),(322,12819243169),(323,18858582104),(324,8707723487088370548897),(325,140200484757660),(340,12819292304),(341,855786744006901788),(342,8892402627796626907294),(347,1085498365838729361),(350,128657692524572),(365,6937351635686232000508961772322838),(366,8376934776210650726860905557205014),(367,13208332666024256495639),(368,102262634815517),(373,139103859155127),(378,16979460140),(379,693303852728149318016837033992),(381,1333157309995884552),(382,125906363555973),(383,1876125),(387,2072825),(388,136905372393641),(389,77076031605448318909653089),(393,11342651525),(394,132503903142046),(401,10884146518071693852718),(405,72542928694254735662645351),(406,309516143387771241327747211289),(413,136905372803174),(414,11879686302),(416,12986944728738331598869),(419,12483231802),(420,101167352094880),(430,36574175444400738159591432),(432,106389051208817216625778705),(437,140204444622950),(449,1950085029682266120),(450,544758906696192309277290233881),(451,132506789388390),(453,990910678767403141),(455,1343650),(457,132507057823868),(460,179226167279687),(461,179227241021511),(462,1286297),(463,1638599),(464,16174735520),(468,12415467544),(469,4464621028127384379433),(470,36574175336290705454956569),(474,1333110022674350097),(476,100066900877366),(477,70126147119322284827148440),(479,12550774947),(482,105015642693728),(483,977391631601999916),(484,933462406960783674351911378952),(485,163424709612943488351884935172),(486,49183180312028507539387515983102156816),(487,828746454008922208),(488,100615582777446),(489,1144045712696524903),(490,89464311009554755215458329),(491,36574064790963392231170089),(495,140203907735654),(497,8117540274417870086292),(498,128452353245149422426816524),(501,1193512181409873986),(503,140200081989792),(504,132507057365116),(506,139104395526184),(507,11437553330685313736729),(508,65288783480757152201777297),(509,130857454583910),(510,6287861433851449305176072557559812),(511,381130873798179934303072853734261856043012),(512,1783450743219552262),(513,1783483732595408962),(514,756693258285949060),(515,11437445230550092947478),(516,140203907424358),(517,8560262142083443769477),(522,132504641314912),(525,279807698138960988214537822225),(527,12396644407632368042000),(528,12396716465226405969936),(529,114912724066400),(530,130857454321766),(531,132505178579040),(532,4685968447312595968073),(533,132505178546272),(534,114912455172192),(536,132505178087520),(537,941364485729419361),(538,1071984267951915110),(553,72846340925453086657552480),(555,163424709428498565612926271492),(565,14564270176),(566,16711884896),(567,14563876960),(570,1085488469965480032),(571,136903761928288),(572,119310501748832),(573,136903761535072),(574,1117012018022514785),(576,130855172620390),(577,131952738082928),(578,8892330563602297790560),(586,32040076413534073833144348),(587,9408614189644900991020),(588,14832738400),(589,16980476000),(590,14832345184),(591,139104060285024),(592,140203906613311),(593,1396185707433091110),(597,132506789159014),(598,1135028615823720545),(607,129757741654118),(608,15052975561944064507934),(609,136904835670118),(610,140202699120736),(611,14966571105),(612,17047478430),(613,16174768311),(614,9150634524630863642727),(615,1765436344710070278),(618,1148550409553780838),(619,533621239635716111398738961430989110509584),(623,122610379268192),(624,11678261405),(625,122609573568608),(626,121510061940832),(627,999920078052524128),(628,999920078052130912),(629,999920077515260000),(630,8892375593001568485472),(631,990910679237263456),(644,139103859155109),(645,128108473950310),(646,76775645027645354099114086),(647,1058473471150235812),(651,94563973275692),(652,1053963820383076396),(653,1004369244270026825),(658,131407277252710),(659,132506788896870),(660,136904835899494),(661,8855486619451510816871),(662,132507192090726),(663,140203773485158),(664,140203772993638),(665,132507191599206),(666,17114710113),(667,125907571605606),(668,10330595564423152345110),(670,89469292346552836539359268),(671,1071984266945257574),(672,8892402610752518905958),(673,1540353674013499414),(674,484582861975025270312319733964407476207622),(679,72846340911942288244785248),(680,8449581673792694198408),(681,1841997538375368710),(685,12282265748),(686,1384613),(687,1121522215793655910),(688,140203907334246),(689,16711753830),(692,1010273924621969207202721513538),(702,1917132),(718,106390084249003342296588320),(720,1085497267937640550),(721,3763460089245669244944),(724,1144053409747288160),(725,101167284011036),(730,139102986543277),(731,4686022500404802936894),(732,3732416491514145200980609972494409),(735,16711983273),(739,153826074712310752356334116195437035700228),(746,13503584177088541573166),(747,38085627938888943636160553),(750,8892393622246639665327),(751,132506520494182),(752,11611086981),(754,1085496716101468262),(755,16711491686),(756,94019519832167),(757,140200082014365),(758,140203504623718),(761,140203504681062),(766,4464535452587034861593),(770,828762947690102886),(784,2072749),(792,828762947690086502),(798,136904768684201),(800,8560181062994285076582),(809,17047036030),(812,972891882479943776),(827,22972247214591635689095172),(829,14499438098204019703812),(830,14647012050793696116740),(831,163424709428498568361369796612),(832,15369576550),(834,126033025614159698469126149),(837,1769972933713297474),(840,3481897),(841,262470491963644309505084358662),(842,3547417),(845,1463728159052103746),(846,3219725),(847,628950013407439397946630979687),(848,14462819345579271913478),(849,10920981420936486133777),(850,8377209630332882304871629257629721),(851,126034501605920164077404172),(852,59485184131476656944725157582402093062),(853,6287710403957583072697317876432900),(854,3800421132487614578713),(855,3481969),(856,29015916919841163728519174),(857,11879653534),(858,1072082673599152034199323746312),(859,103366958029716727928528918),(860,1085496718383431782),(861,3514649),(862,84628386370159656615223316),(863,3219739),(864,3547421),(865,3514697),(867,14610105065593773359110),(870,3449161),(871,500916747894234213338466006974054342574086),(873,3350821),(875,3252519),(877,55011880640527521374502937),(879,250465768680495079185226786873766932848648),(880,3449129),(881,3088681),(882,3547433),(883,215421515808933400127878594564),(887,14905473641656705450000),(888,217894071489092187435565219848),(889,4685909891718796730393),(890,16711614553),(891,16711737446),(892,3547447),(894,3219773),(898,9187302799809015119975),(899,4612231013362572165208),(900,136905372401766),(901,1327253),(902,3219781),(903,38083487868848175575072774),(904,519972560441794387891505622361117085007878),(905,3252549),(908,3252551),(912,12349415572),(913,10872717379),(914,1876116),(916,1507490),(917,104466155413667),(918,7951650389209365051915210374381574),(919,14093884496544566960190),(921,163424709797464981081071755273),(923,109962035494984),(926,1876133),(928,3383639),(929,30529029805961730265759748),(930,13208377720163478659113),(931,15975276702193544249352),(932,92369849450536),(934,139648849444990),(935,1697926886695223390),(936,10920688689159931633669),(937,125355198283876),(938,1720444885033402430),(943,3514721),(944,89070911914012),(947,1697916439925129252),(948,3449189),(949,101166076862597),(951,314473947251642101741538902022),(952,6287802012729674287392267459231748),(953,7220787909991565470433678442151940),(954,84628054247696038992486420),(957,10872717398),(958,56221470858230813909303453),(960,100066430844982),(966,89070643478552),(967,138549337817212),(969,227057339220018),(971,262470491963644302907209203716),(972,131952268050544),(975,3088753),(976,12752216233),(980,4464621025928092917792),(983,4686036011203349413976),(986,12349472831),(987,3383679),(988,55617303037778584380014728),(992,4686036011203684958253),(994,12550619280),(996,12752101545),(998,99135717629535929439035400),(1000,16979460196),(1003,855785096082563168),(1005,13134536681430249218084),(1006,153),(1007,140203907596390),(1008,277330608654923735874344075280),(1010,15571132633),(1011,1860053723494785074),(1014,2941049),(1015,38388006967746290587639849),(1019,12349415577),(1021,819752450236145829),(1023,132506789142630),(1031,487335859104958818182990511001542955548681),(1032,1053963821054165046),(1036,12752068704),(1047,1769956439830863876),(1048,128656551936028),(1050,2072672),(1052,11611168921),(1062,32039854976034099578814468),(1063,1384596),(1065,132503903019104),(1067,1144053409747542142),(1076,1144053408941981808),(1077,103366736668787292517097497),(1079,16711606368),(1081,4464472393944773500953),(1089,1144042963044647008),(1090,118757994471574),(1092,2039904),(1094,11811676193),(1099,1860088912900251715),(1101,140203907702967),(1104,104465417085024),(1106,6003848280394318659732448968122391),(1108,136355146989688),(1112,2072805),(1116,4612231010613926928420),(1121,11678261344),(1122,136901546942560),(1130,51512757447872853857340108229342281769),(1131,314473344153948986817225498630),(1132,14966546529),(1133,130848729391143),(1134,36573806527533112722120745),(1135,226507516207177),(1136,4686017986908497043529),(1137,10604470301),(1138,1085489020191449257),(1139,62644250816882361441922880426691862564),(1140,9408924959464767217833),(1142,12550750352),(1143,4464607518428148457545),(1144,76775423558614682814103648),(1145,10920927377740957687813),(1146,855785096082735257),(1174,83571004678233),(1175,106389051204313617468227613),(1176,106389641527145573267013661),(1180,1396170314471628838),(1181,108210298332287599078989865),(1183,108210298332287598609088534),(1185,99135496273106796059893777),(1186,572025880273846364),(1191,109961364316249),(1192,139104126632036),(1193,136905372401833),(1194,3383607),(1195,3383655),(1196,72237302682620305099563049),(1198,16712007863),(1200,20871848024),(1201,17114292394),(1202,16711614617),(1203,3416445),(1206,16712081577),(1207,1343645),(1208,17114579127),(1209,2039961),(1213,1121528811788763176),(1214,3375225),(1215,1499293),(1216,16980459741),(1217,132503903248544),(1218,9371846792941266739289),(1220,106390084249006641569333277),(1223,13208364209366475661353),(1225,93700163185825423884173337),(1227,106390158035981836828803097),(1229,3449209),(1231,1507481),(1234,125905692557461),(1237,2072733),(1240,127558718529700),(1241,13577312605488040771629),(1243,8560118009301034098824),(1244,16980320405),(1247,314473645795076575262272897056),(1249,16711876791),(1250,1085498367650955433),(1252,120960776175769),(1253,102265454239802),(1255,16980517099),(1256,16711753897),(1257,9187509983536232071320),(1260,95119098560648),(1261,136350314561656),(1262,206716306989143),(1263,1085495068377874608),(1264,4464548965585007542304),(1265,1135009369000615965),(1266,138550947717149),(1267,17114292378),(1268,12349415587),(1269,3416421),(1270,3448953),(1271,819750800968704165),(1272,2576128492272046993798200480104454),(1276,10330573032681254363144),(1277,53199119402195294268555396),(1280,1603338098971279396),(1281,136904768544952),(1282,1417385),(1283,140200082071702),(1285,27918278744),(1286,19932323928),(1288,16711753912),(1290,12349448355),(1291,139103792046253),(1292,11611168916),(1293,139104865886328),(1296,1062952328209211555),(1297,16980516908),(1300,1031445275444060308),(1301,136905372664009),(1302,7379517368187006689334),(1303,14093884496543493054526),(1305,13577375657532561612880),(1307,1396185707433091094),(1310,7748752016770159237532205502390360),(1312,13577312604388260708369),(1313,1603340847884836900),(1315,1085495068377817233),(1317,1044961021390069924),(1321,263409273004556988532299159350387844598478189591920646),(1322,136905372770488),(1324,32644797613767974040444964),(1325,170436516528135),(1326,206716306989129),(1327,1143983578275848215),(1328,11437445230550093021225),(1329,206716306792473),(1330,99136086609449551411879961),(1331,4464440851152175808532),(1332,4464508400198784040980),(1333,128655344099495),(1334,1396148323769245737),(1337,84628054328766330044620820),(1338,106389641527147772021833753),(1340,13577312605487772540976),(1341,1085497266528452719),(1344,1876137),(1345,1286181),(1346,544994935452770340),(1347,4464598511229095051300),(1348,61146779985815408301875306058614030352),(1349,4464508408995950936100),(1350,311994743918519630106273644550),(1353,1507485),(1354,1612349146651205702),(1355,106389051208817216625811481),(1357,7140141070308490657255802391437329),(1358,11437373172956055093273),(1362,10330847766002486419464),(1364,855785096552505513),(1365,1143983582705557529),(1366,136901949841558),(1367,1085495068914647213),(1368,11342741652),(1370,255046176679795860156679749640),(1374,1396220899052937266),(1375,1720444885033271358),(1378,131403183644834),(1380,16175112393),(1381,13577312604388260913200),(1382,1080989263283986477),(1383,1144053409278304382),(1389,1139539363417735222),(1391,132506520461478),(1393,12752125985),(1396,36573474423075646063558681),(1401,108203546837467420802080809),(1406,2576128491667288936085706539925510),(1411,1117025214644813868),(1413,16980484301),(1415,12617996333166656675865),(1416,13208364209366676987945),(1417,13208440776058035019814),(1419,2072781),(1423,1085497268139327633),(1425,2039956),(1426,10920927381589718278152),(1431,3023145),(1432,1337631218984419376),(1433,13577312604387119833129),(1435,17114316895),(1438,2292174757820739162940200003551238),(1439,279807093454690226723447029777),(1442,15237474508084322050083),(1444,10920801280799883427865),(1445,84628386437713650757304337),(1448,13208332683067693391913),(1450,495233748711197223085636001940),(1456,13134644792563807584292),(1462,128656552149046),(1463,101167352037528),(1464,101167351922727),(1471,1261056275853246471),(1476,1603343596932341796),(1477,15237582624166085640230),(1478,138549539078188),(1480,136354811125880),(1481,101166680842373),(1482,128656552034344),(1484,1860086709849972795),(1488,1499284),(1489,1261056276323049479),(1491,10920801276951391404057),(1492,1333091880732508165),(1495,1499300),(1496,1603340847750127651),(1498,103370168168561747126059095),(1499,12751994929),(1501,131957100478576),(1503,125907236135076),(1504,84628054184644544429195281),(1505,10920675176161690656776),(1506,138554170245244),(1508,17114259622),(1509,1396148323769114649),(1510,10920927381589449711621),(1511,1396149973305188374),(1512,10920720216006859235363),(1513,65968943047493840774076926791644233734),(1514,1860035030454681622),(1515,6715371517390891737128),(1520,15369281580),(1521,15369437228),(1522,99135164164157825475747865),(1523,84628386437721347741392904),(1524,628911625031406149845175746576),(1525,84628054220671142089334792),(1526,49187399125021451172422494496911278088),(1529,8782501254870698537471383854850056),(1530,386269332112014665571836854288),(1533,1603340848153272388),(1534,277332120402588647808542720049),(1535,1333126515751460900),(1536,12617996333166656741407),(1537,1603340297994346537),(1540,15827770334388765138966),(1541,900808995915759644),(1544,13134644785966536302633),(1545,132503500595360),(1546,14093884496544365551703),(1547,4464598511229094699049),(1548,2892057),(1549,139104395952333),(1550,32644797613767974040477737),(1551,14499438109751106387972),(1552,4169428086949006385193),(1553,272377942098623961824756162585),(1555,84628054184646193965113349),(1556,2040024),(1557,38387305919409498479984711),(1559,215510050996295),(1560,212947450041573385342862540804),(1562,84628386437713650757320721),(1566,217899511581506993818880385046),(1567,255046177048825342514161827862),(1568,84628386433217747979804692),(1570,106390084249006641569308697),(1571,127558718398627),(1572,16711983305),(1575,1785067463312683745274795909128200),(1578,15237474524030059487254),(1580,101166412464273),(1585,973114565064546966433114931204),(1586,982944339723124794798035222532),(1588,16712081609),(1591,1720444884026638427),(1599,1499289),(1600,111225861386506744732852297),(1601,1507365),(1603,1711436585126092892),(1604,114861087508179586625798212),(1606,2040009),(1609,1507349),(1613,4538444037067868143652),(1614,12986944725439259844629),(1615,206716306989081),(1616,1135033011253035132),(1618,106390158035981287140098077),(1621,4464598510128710705188),(1622,15369437347),(1623,12550856874),(1624,1144016570403504253),(1625,84628386370159656816549908),(1628,138553834381436),(1630,13134644792563942072356),(1632,17114734767),(1636,15369576617),(1637,92919806754840),(1640,89070643617816),(1641,684603773108674584),(1647,1031437027764445348),(1648,13208332683068834390054),(1650,12349374597),(1652,4685981958111478079561),(1653,102816686727334),(1654,756674562896945192),(1655,16980467941),(1656,50779570405772536815624232),(1658,13577312605488040763437),(1660,3800421132487614603289),(1661,16980467885),(1662,100616656552069),(1663,196819494387719),(1664,37782732347126299540922406),(1667,101165270532120),(1668,128656552181818),(1670,104465886814358),(1671,36573991003988746660323369),(1672,1117018614018506872),(1674,136905372541112),(1677,7379400247656378327068),(1678,11611168925),(1679,130307900031163),(1681,1720444884831944751),(1683,1085496718383685796),(1684,279807093454622676578401026073),(1686,4686036011203685032028),(1687,15369265300),(1689,15369216133),(1690,977366891315003420),(1693,1384611),(1697,3088737),(1700,1396146123604959251),(1701,12986944728738331762705),(1702,2039972),(1705,8892362086603887812806),(1706,13134644787066249257001),(1707,132507057823948),(1715,13909241388481083113480),(1718,170428463505415),(1720,1417349),(1723,1117018614018547832),(1724,115463853326514027334344751),(1729,101166412365910),(1731,1630311),(1735,1603336998922854436),(1738,1603406818917769252),(1739,12282306708),(1740,756686653967630364),(1742,1134996176539451420),(1744,129757943210147),(1746,11073323048),(1747,13134568225872583958569),(1748,10805772439),(1750,196819964190787),(1751,131956764614768),(1752,38387896323316145659248702),(1753,136351053029496),(1754,172882219891447854267765631997889447329798),(1755,12348391464),(1756,10920801280799883444249),(1757,195720318328899),(1758,774649375430483991),(1759,92361929850908),(1762,2072817),(1764,1134996176808091772),(1765,973114565064578500976355360772),(1766,99135643847059385736036357),(1767,131952268189808),(1768,136905372663977),(1769,15237474527328661594185),(1770,138549337956476),(1771,1135008272039772188),(1772,990887036516016261),(1773,1134975279509479447),(1775,1612350796187099206),(1778,136350314700920),(1779,8892375604549394178212),(1786,74958086829587016817500185),(1789,206716306907209),(1794,10920981453922304860198),(1796,124825391300854247319855129),(1797,1135037413594202224),(1798,1116958684795838489),(1802,4464575992130506924070),(1803,12752183462),(1804,855785096552423587),(1805,8892362069009554022536),(1807,756671263824740377),(1809,84628054144112147782852616),(1811,124826276857168570947543062),(1813,103367843486943064868970521),(1816,90170154254360),(1822,8892402627796157202577),(1825,1711436585059000412),(1828,1026875694313054231),(1830,881451091367652223018865459236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c420384af05b5 0x129e2498a9685b7 0x49225ac1830f51 0x56a27ec479033e) (w 0x20920adc17f068a 0xbd229dc3330106 0x4b443d41df83be 0x30c43080e303be)) (q (w 0x389c421412d90da 0x161443886811502 0x21e43ee880501ea 0x30c430886d025a) (w 0x10ac2a1807a83bf 0x1e6c3a081df10ea 0x121c23586270f5e 0x118428c823d1186))) (q (q (w 0x1f7440280f501c6 0x4b443c853b10c6 0x8f6061886110da 0x1d042f982db1085) (w 0xd4424b807712aa 0x8f4315887b0f36 0x1f74402846101ea 0x21b406188610a32)) (q (w 0x21e429d886301c6 0x20c1454077825a 0x21e429d886306a2 0x14e44a2423d825a) (w 0x201407a838503be 0x1a5404188250fba 0x2184312879b0f4e 0x21ec235886d0186)))) (q (q (q (w 0x21e40718077047a 0x1f744024077825a 0x21b4071807708c2 0x16e1e3805a80ef) (w 0x1f744028c41104a 0x218403b87a70d2a 0x21b2041c86d0186 0x77e071807713ba)) (q (w 0x8f610a8da51561 0x113c38b898f0735 0x1c3c30f8c1f04fa 0x12e433f82e905ce) (w 0xccc62280d501ae 0x210c61a805b104a 0x1f7440280f5047a 0x255c34a875f01a6))) (q (q (w 0x1e9404189550e82 0x11640ef879b0f4e 0x4b443c80770002 0x21943e583a310da) (w 0x16e07180c310c2 0x44c0da8457174d 0x34c06b813705ae 0x36f4088407780a2)) (q (w 0x1b9434a805100ee 0x1f74402862f0f4e 0x218402d88670a2e 0x1de43280e30186) (w 0x1a5403b8dbd0301 0x30c430862f0f4e 0x38c02d88670a2e 0x209406787dd100a))))) (q (q (q (q (w 0x1dc1ce801680ef 0x2e9a00bc0c310c2 0x30c43081ed1506 0xe74402805b10ce) (w 0x1dc073823d1086 0x33e17f80768107 0x17dc15181650d25 0x16141bf8acb0112)) (q (w 0x105c1d980cf10e2 0x1e744b388650f96 0x1e8c35787a50d86 0x1b9404181310196) (w 0x20140288be70f36 0x18bc3d38695073a 0x1dc073823d1086 0x145c07180c310c2))) (q (q (w 0x21ea067c05b10ce 0xce419f81f10ac2 0x1bf417282e7066e 0x21843e584cf002e) (w 0x8f442180cb0186 0x4c402d886701ce 0x20c03b839d100a 0x36f461a401790ea)) (q (w 0x1445f380cf002e 0x1e6c4aa839d100a 0x18bc3d386e50d2a 0x1dc073823d1086) (w 0x145c07180c310c2 0x1ac200bc05b10ce 0x3d435a8113015a 0x25bc0da8b4910da)))) (q (q (q (w 0x1b940658083002e 0x18bc02887a70d2a 0x1f2c073823d1086 0x38c09880c310c2) (w 0x219c1ce88050a2e 0x19ba00bc07700b6 0x5c43c405b86a2 0x2cc45a44017825a)) (q (w 0x118c40e40778b12 0x12bc275408388ca 0x32e372853c8187 0x2084067c0011025) (w 0x4b600088fa81c7 0x17a0b2c2a11481 0x175a0c0c2070a82 0x94c52141df91ae))) (q (q (w 0x12cc637428b84aa 0x160c2ca868a85b7 0xe16053883285eb 0x33ec132439b904e) (w 0x2ca1cec0170cae 0x11b431b40b3842a 0x14d218dc31b078f 0x352404344978ae2)) (q (w 0x1e1c3c889550dca 0x1fbc2fc8343068a 0x17240f8858d053e 0x145e38c8400810f) (w 0x80e1018d2314a5 0x5a28cc4a51835 0xe0437342b5856a 0x14ee2c28aca8a73)))))) (q (q (q (q (q (w 0xf2a29ec0f51811 0x255c4c7893f09f2 0x131a2a0c1f112aa 0xc14102c971040a) (w 0x150e09b8112898f 0xd14350867f18c5 0x8a629482288ad7 0x2221a4c349002d)) (q (w 0x1e6c3db8489147a 0x1e943af879d12ce 0x1874021844a8adb 0x1d0460a82db0cd2) (w 0x1ea021c4b70f6e 0x55422641918322 0x12e4600415582b2 0x29743cf8aca82b3))) (q (q (w 0x8d627b82348adf 0x17e22c5c3190fad 0x10f416b45af8b1a 0x2fc4db82128ba7) (w 0x2fe21980c5012a 0x1704062c6170292 0xa7c20b80768427 0x33e4384892300ef)) (q (w 0x6fc03b45d9837e 0x2dc13b889280ef 0x18e213bc85d1246 0x8a428683050872) (w 0x9dc2f78ce90a52 0x23fc32e83a3073e 0x389c36e8e048453 0x28ac491427783e2)))) (q (q (q (w 0x31242b1891504ee 0x11c447f885d01ea 0x270c449427791a2 0x9de468847104ee) (w 0x2dc455a42298452 0x6fc03b89230e12 0x9dc0288229122a 0x217418283c711fe)) (q (w 0xc442ec42298202 0x9dc48a889311fe 0x35da114c22910ba 0x74400b4277861e) (w 0x176615f861283a3 0x32b46d7809b059d 0x30ac3a2409b861e 0x12ec35484f713e2))) (q (q (w 0x105c20e8413096e 0x56461744bb8b92 0x191c3b7851d0d16 0x19a433181ef0c36) (w 0x1edc16d84bb1716 0x1074209874112ae 0x1892209c5c9082e 0x10ac0c8441d8e9e)) (q (w 0x14766e987568323 0x5a2d3c5a7002d 0x285400b45f381b2 0x183e0c4894e8c1b) (w 0x15e42c68be10a25 0xade15b80168c27 0x13c433785c111dd 0x12ac276461d86ae))))) (q (q (q (q (w 0x2740d144ed8856 0x28546684639812a 0x2cca321cba105f2 0xcbc40446498b12) (w 0x260432a8573195e 0x190c00b89ab1002 0xa7c4d946438cae 0x1996238852a8cbf)) (q (w 0x34ec6688ccb1561 0x201a33cc8030ceb 0x20d432e864301c6 0x38c29a882081c7) (w 0x15f432a8571106a 0xa341b640e3962e 0xe7c24089ef0ff6 0x19d4220852b059e))) (q (q (w 0xc4431b863508e2 0x16642b880e3103a 0x190c58b86550afa 0x38c677857c81c7) (w 0x38e32b84a50cae 0x2c422ccc29f002d 0x111c40946758fda 0x25544ab893f0a46)) (q (w 0x111e0f886270f36 0x95e12b82551515 0x124c17fc2ff1001 0x144c2bc87068d07) (w 0x1c9466881d30d06 0x204c024880d0712 0x19d440b87bf1016 0x255c3d286c30e82)))) (q (q (q (w 0x18ac3cd895507ae 0x126071881f088e 0x9cc20f85530e7d 0x17dc2fc83db0162) (w 0x152440d86130e0e 0xe8c23583890776 0x334c40640b18f7e 0x57c1ca80490162)) (q (w 0x1abc53082e70a46 0x1e8c30f895512ae 0x111c31583d70f36 0x38c40f8675102e) (w 0xeea024c1f1042a 0x118447b40b18a92 0x2fcc13983ca8777 0x1b940828103001e))) (q (q (w 0x36e45d48c308207 0x2c44724893e820b 0x55a1e5c95512ae 0x3c5a5415792ae) (w 0x1c5c38d867b0aa6 0x1240f883ca87af 0xa6c28b43cb92fa 0xdc082839901e2)) (q (w 0x263c291893f09f2 0x25544ab8d491b5a 0x23fa20fc1f10d46 0x12343284447906a) (w 0xecc20885f50d26 0xa6c35885410036 0x36e41ea8103022a 0x13e427b846900a2))))))) (q (q (q (q (q (q (w 0x107c01980f10c36 0x36b44c7893b0d46 0x1b944b386c3127e 0x1e944aa89570d2a) (w 0x189c3cd87a70f3a 0x23c377410383e2 0x29cc00781c6811f 0x229404780ad815a)) (q (w 0x1b9434a81f107aa 0x104613980f10066 0x154c022800f17d5 0xe6438b871b0cf6) (w 0x9cc07886950822 0x7c43728033020a 0x2c406c8bba801f 0x253c1c48cdf0712))) (q (q (w 0x6d433d81bd002e 0x4241cc82210e2e 0xe54007845508d2 0x148c49d803309f2) (w 0x352449f8dad131e 0x1e9c4aa89570dca 0x13ec0f882150f36 0x12422381030796)) (q (w 0x253c05888fa81b3 0x3643158d8708aa 0x12410a84470206 0x258449f40b18796) (w 0x7c407a846102ae 0xd7400d854081b3 0xf2c27d800f015a 0xe6445283d500a2)))) (q (q (q (w 0x24ec082827307ae 0xcc078898f09f2 0x148c3d386951a92 0x3640588467141a) (w 0x255449f80491b5a 0x18bc3cd895703e2 0x12406c80b108ce 0x16642fc400f8fba)) (q (w 0x2a2019c5790b62 0x447f4049836a 0x2c65df8016815b 0x1f5a06ccc13002d) (w 0xc3c1f74103861e 0x55e19e83708213 0x9ce40080f51065 0x19cc262833d1142))) (q (q (w 0xf2e14e8a8c86bb 0x3ac0cf846f1109 0xb0c3cd895505ce 0xf2e14f83ca87df) (w 0x19ba0abc157002d 0x298419c800f0b82 0x1046161879b12aa 0x2fd20bdcdd902f5)) (q (w 0x107e41f8089091e 0x12360258d4b17e5 0xdee1bc837b0a41 0x20841618a5f05cd) (w 0x1e6c4aa84a30822 0x128e3ee841183e2 0xc3c5c988390f1d 0x13e6071881e89ef))))) (q (q (q (q (w 0x1cba251c4a30c4d 0x172400745178c8e 0x15062e4841c8a47 0x5a133c267002d) (w 0x120c558423b8476 0x5a241cd3b1b9e 0x15ac17445999442 0x1ca2d8cc350cfe)) (q (w 0x12c5e1407380a2 0x17d664d86508097 0x5a159c2b3002d 0x73c00b41dd83ba) (w 0x16b62d68016839f 0x5a2cdc59b002d 0x9a400b426d84da 0x16ce2d9801684d3))) (q (q (w 0x5a03ec07d002d 0x944126426b84d6 0xb0612882c0849b 0x792040c2510101) (w 0xac400b41e584a2 0x8fe11f80168563 0x16ea03cc079002d 0x9442de45bb84a2)) (q (w 0x167e2cf80168b7b 0x5a121c243002d 0x8e400b42a7854e 0x1d603a80168473) (w 0x5a309c9fb002d 0x286400b461b93b2 0x19ee1288ac48c8f 0x5a19ec33d002d)))) (q (q (q (w 0x2abc00b4683942e 0x1a264c180168d0f 0x5a120c241002d 0x347400b468d8e56) (w 0xfc61f880168d1f 0x5a34bca4b002d 0x143c00b46999b66 0x1aa63be80168a1f)) (q (w 0x5a01ec03d002d 0x9440a345df8bbe 0x1ad64d28016828f 0x5a362c7c9002d) (w 0x94412242018402 0xefe1df8016848b 0x5a364cd71002d 0xa2400b45e18bc2))) (q (q (w 0x7860f080168513 0x5a2dac5b5002d 0x92c00b46cb940a 0x5060a080168497) (w 0x5a128c2510615 0x188400b4025804a 0x42608480168617 0x5a1aec35d002d)) (q (w 0x13dc00b417b82f6 0x2c0ee82d6802f 0xefc00544f78c8e 0x33e448043bf8d92) (w 0xcee41088950676 0xd1a310c1370221 0x941c746d18666 0x23fc67c88d0871f)))))) (q (q (q (q (q (w 0x2c385838a8db3 0x1b9e0708cd08717 0x2002374c68f071d 0x207a375c82d0db6) (w 0x310236cc8930db2 0x1bbe0c189971832 0x32ca37dc0251a99 0x23da37eca751832)) (q (w 0x152c693470199f2 0x1c1e24188588e07 0x97a0e4c1c906e5 0x97e1828a071b52) (w 0x232218ec31d11e9 0xdac67c870b98d2 0xc721b5c81711ee 0xdac445431d9982))) (q (q (w 0x21521b5c97306ae 0x76a1b5c36b12da 0x8166608305040a 0xc164458701102d) (w 0x25cc2b082050e16 0xdae4b6885506d6 0x1b62301c6030c69 0x2172380c6fb0662)) (q (w 0x97c380870b8662 0xc44384896d0746 0x188c37d8279068e 0xf1a12fc9730caa) (w 0x18d412f85ff0a6a 0x14d4444425f8622 0x8161ab820484f3 0x9e412f80150639)))) (q (q (q (w 0x3d43da82e8802b 0x1de400a86f9101a 0x81444081f11622 0xc4452a836b118e) (w 0x9e41ef85c104be 0x31a44bd401598d2 0x9e4301825f002a 0x155442a40158622)) (q (w 0x109c32c42058a8e 0x9e62d68b9484bf 0xcea18ec3310df5 0x288c42f8973048a) (w 0x18d4646801511a6 0x544958a5512a6 0xac09081e486d7 0x14d610a82d105a6))) (q (q (w 0xe8c4b98dc50db1 0x250c29c45478e12 0x30fc3bb86c3075e 0x2dbc0d281e719c2) (w 0x14423282150e0a 0x9142a34539872e 0x1bec10a84fb12e6 0x26ac68a882c8a8f)) (q (w 0x1bec10a836b0452 0xb82114c54709f6 0x1bec11481310a6a 0x207a114c4fb0c46) (w 0x25cc11482e19b8a 0x25cc4a988028453 0x84c61145358452 0x274425b889311a2))))) (q (q (q (q (w 0x23fc2aa82bb0612 0x14d4114836b10ba 0x1a7a109c70909e2 0x146405f81c90c72) (w 0xaec18484711356 0x25cc00a85551ba2 0x8a410983f50e12 0x7262f787d0817f)) (q (w 0x295448a4213817e 0x18dc23680bf0426 0x84e19a86fa817f 0x20b40ae831d068d) (w 0x345405f86230426 0x25fc2658cb082bb 0x18d44b6885f0676 0x544b9815d017e))) (q (q (w 0x49c0d08150802b 0x25cc52a830482a3 0x81431a422982ba 0x147462242058452) (w 0x25fc41b422988ca 0x2fc1e384b70452 0x57410280b7002a 0x1c2410280b711ee)) (q (w 0xdd4144836c816f 0x1da46418a42840b 0x5431f86510f66 0x2dc37d85930e12) (w 0xc740644229817e 0xf1c11484931526 0x2ab437540c9817e 0xaec14281691046)))) (q (q (q (w 0x5741d1897303ea 0xf1c11484930e12 0x1baa064c0c9017e 0x20ac41983a30a72) (w 0x155418480c482d3 0x174406481691046 0x20cc25b84290b82 0x1c2400a83a312e6)) (q (w 0x8a4249815d016e 0x5654980bf078e 0x2fc37d83351a0d 0x217200ac973002a) (w 0xc4400a40b78db2 0x2fe11d8268802b 0x44c028841511a5 0x1a54480846101ea))) (q (q (w 0x5449486270f4e 0x2252062c65310be 0xb42062c0c512fe 0x29cc46940c9804a) (w 0x10c444188f10c1e 0x34c309859b0342 0x191c11f8599039e 0x31408086c9071e)) (q (w 0x24a431387a70d2a 0xad4329885f002a 0x34c555814e82bb 0x210446081a50c8e) (w 0x29b43d38695018a 0x1e6c4aa815d115a 0x24a4329885f0c4e 0x1d320aec38f002a)))))))) (q (q (q (q (q (q (q (w 0x2e845d780e9039e 0x5760ae8169912a 0x57406283351081 0x11f2062c5a91256) (w 0x111438980190746 0x121c247837d0806 0x300c283808901ce 0x27ac4b388410ca2)) (q (w 0x1e7419a8c9b0d2a 0x230408086270f4e 0x217c0df892908ce 0x2e8444a415d8ca6) (w 0x2e9c08980d308ae 0x12c460805114e6 0x8a6329885f037e 0x213424883d909b9))) (q (q (w 0x1ff448080f30962 0x210406284671182 0x8a400a892910ae 0x1a54372875f184e) (w 0x1e6c3d387a50e82 0x300c2838bb10c56 0x21042338d0f037e 0x3140ae892b10ae)) (q (w 0x194c42f80151252 0x27ac3ce8c9e82bb 0x5449480c502ba 0x122c25884d682bb) (w 0xc1600c884d0e1a 0x3bc184c0d5021d 0x13d425880f281df 0xc1450085030ee6)))) (q (q (q (w 0x240407786e50096 0x1e943a089eb0ebe 0x327c3cd87a70f3a 0x309c0df88c10ffa) (w 0x1654329885f08ce 0x210406285ef0b06 0x5742c9892b10ae 0x327a079c0151252)) (q (w 0x3cc11486910f46 0x119c329885f184e 0x210400a8929018a 0x5742c9892b10ae) (w 0x1aec3d28c9e81e7 0x5449480c501e6 0x245c2f7886881e7 0xcd4495415d81e6))) (q (q (w 0x954044415d82ba 0x34cc0e9874c8453 0xc16420825592de 0x3ce079891702ba) (w 0x57610b81f111e5 0x43c10bc0d309ed 0x240407a81688677 0x189c3d386950676)) (q (w 0x24a4062846701e6 0x60c41a40c5802a 0x3ce06288571082 0x217a063c0c70551) (w 0x74405841698ca6 0xbe419a80d88163 0x4cc0b340d9912a 0x1a5407a86208267))))) (q (q (q (q (w 0x59c0bc80d882cf 0x234c4c280511202 0x40409988410312 0x217c31387a702f2) (w 0x314079892b0ca6 0x90206cc0151252 0xcd415a838f039e 0x24ac441849d1082)) (q (w 0x5ea06cc0d901e6 0x29b42a98569090e 0x23043fe897f112a 0x504456864512ce) (w 0x7b4545413392aa 0x2fa44bf8297112a 0x300c28385f507c2 0x119c09981bf0b26))) (q (q (w 0x1e743cd896713d6 0x34433f41338c4e 0x89454581070216 0x3460c3817f08ce) (w 0x6d413680790e99 0x2f3412d832101a2 0x29b4161808f099e 0x1ff44bf868f112a)) (q (w 0x22b40c3817f1182 0xad40c188410282 0x4cc04485790b26 0x259c3d386e502f2) (w 0x1e743cd89550bde 0x61c0c188410c4e 0x24ac06c80c502fe 0x5a400a892901e6)))) (q (q (q (w 0x1e412a891680f3 0x36406281831082 0x2e42a4843280f3 0x1854308826d07da) (w 0x17045f085a7056a 0x1bb2062c5df001e 0x114152804d18c6 0x8840548a8b0062)) (q (w 0x1360f8837b17fe 0x11342038163101d 0x86c0e3810501ea 0xb146a4837b008a) (w 0x1160f8861f0a42 0x23c1cc80f51869 0x2f9c111827507ae 0x187c1628521008a))) (q (q (w 0x1160f88d4906f6 0x1c3c0bc84af0919 0x57c13e83710ce6 0x11453082e70672) (w 0x17040f886e50d2a 0xdc5a887e8808b 0x25542f780448153 0x1e943af87a70e82)) (q (w 0x128c00782b500f2 0x18a43cd89570152 0x294219404588ce 0x9d404786170292) (w 0x1446dc84cd17ce 0x85400a85ef0746 0x132068c5c103e2 0x3c05480d1008a)))))) (q (q (q (q (q (w 0x1e6c4ab89550bde 0x18a43d386e50d2a 0x1aa2022c2b508ce 0x2a61ef805b0d1e) (w 0x20a441582c30d55 0x311425787de81a3 0x119c31487a50ebe 0x20dc0e080d081b3)) (q (w 0xd6405280a901b2 0x12842b0835b04fe 0x18a43cd8955036a 0x3ce1ef805b08ce) (w 0x2d245e58a6d011d 0x36441688290f86 0x1e6c4aa85ef014a 0x119c31487a70dca))) (q (q (w 0x29b46a5808e81b3 0x20a43e18b491796 0x19cc2578c45105a 0x25542f780d904fe) (w 0x1d7c3d386e50f36 0x16c23386290f4a 0x52a06cc40907be 0xd9c03a80a9059a)) (q (w 0x15841ad827f06b2 0x16c07980d90bd6 0x1e415a804507be 0x1f40a94045818a) (w 0x166c2d6883080b7 0x2d24138808e80eb 0x1d8203ec419174e 0x1dc1ce40a9847e)))) (q (q (q (w 0x280c21c850c818b 0x208c26386da81b3 0x18da079c8010166 0x41618886231a6a) (w 0x1b843c5853b078d 0x20ec37d829f0622 0x2c940598823002a 0x20b4082880100a2)) (q (w 0xa7c18886350986 0x208c37d80151076 0x11ec37541058166 0x14ec295863b12ba) (w 0x13ec14f83110746 0x41465e87690f16 0x2cc41186fb037e 0x20b2082c0151076))) (q (q (w 0x20ca082c105191a 0x1b3420b80510f9a 0x15344168acb0f16 0x41441b83110c6a) (w 0x1bec14f858d1112 0x5441d80b31046 0x41c69a8800820f 0x41e18886230c6e)) (q (w 0x157c294801501b1 0x20dc083809081b3 0x2002082c311020a 0x20b41e38965018a) (w 0x208c00a883b021a 0x20dc082883f0166 0x3ca062c3110122 0x18dc06286231a6a))))) (q (q (q (q (w 0x11c441640f38622 0xf1c188863701e6 0x284408c40f38622 0x3cc44480c50622) (w 0x27e434940c5802a 0x8642bd85870e22 0x7bc2fd8a330546 0x1724589841305b6)) (q (w 0x1f9a079c7b712ae 0xe1442041058c9a 0x30442c98c86820f 0x422085c96713d6) (w 0x38427b4109833e 0x46623f8662821b 0x4ce2d9859f1061 0x19da0a0cbe10d69))) (q (q (w 0x140427f81c30376 0x18604a80608293 0x144c3b0843f0c8d 0xcc40998be103c2) (w 0x209a099c2631052 0x20cc39e80a7175e 0x4cc42080c5107a 0x4ce0a88116814f)) (q (w 0x52e0538cef107d 0x20fc132804f0cb5 0x1582027c14b014e 0x230c0c4882d0c3a) (w 0x12641ab804f106e 0x20f4419889b1062 0x3ea053ccc1018a 0x25546aa8561157a)))) (q (q (q (w 0x189c3ce89eb0f36 0x31441e80a7104e 0x20d441f804f106e 0x255403a88d481f7) (w 0x31441e86270f36 0x1d607d80a7104e 0x17041f7835d05cd 0x1d42b0800f03e2)) (q (w 0x1e6c4aa82c301f6 0x20f405388270c4e 0x8ec4b14075818a 0x15841b88d551186) (w 0x189c3ce89eb06a2 0x13c41b80c5107a 0x20a207dc835107e 0x19ca03ac0fb00ea))) (q (q (w 0x355413f84c507be 0x1d415a82bf03ea 0x1e744f58835107e 0x20dc062883d0c4e) (w 0x11ac1234075809e 0xf7c54a88331a36 0x2433988c30b82 0x20f4313879b12ae)) (q (w 0x260278837018a 0x10ac47488e50351 0x346c26a40fb88d6 0x9cc230845101f6) (w 0x200400484af1066 0x189c3cd87410b16 0x31441e80a7104e 0x2603a88230576))))))) (q (q (q (q (q (q (w 0x9cc23783190245 0x230c16182e501d6 0xd441ac827f1052 0x1d441180090672) (w 0x1e6c4aa80a7104e 0x26062883d0c4e 0xd5c4148bcf104d 0x1e6c4aa833906a2)) (q (w 0x1d6062883d0c4e 0x20fc4e782bd0cad 0xc340228822814f 0x197410080f91002) (w 0x20f400480a70662 0xbe407c40fb818a 0x3ec19888270247 0x5c44f340fb814e))) (q (q (w 0x2407d882906a2 0x2c441a882aa8013 0x2f2407d88271052 0x1704278851f03ce) (w 0xf7c313879b12ae 0x20dc062883d0012 0xbe41cd4009809e 0x20f419880fb81f2)) (q (w 0x29c0048841018a 0x20f40048106814f 0xac0f24107818a 0xbe45d78ba11c32) (w 0x2cc08388270696 0x48c0538829009e 0x2104062883d0736 0x267c5b740098012)))) (q (q (q (w 0x235c0f3882705f2 0x1f0c05988231c0a 0x20f431387a70dca 0x20dc004883b018a) (w 0x31441e80fb009e 0x77c2f68826814f 0x162415e88231b4e 0x193c1ce86570166)) (q (w 0x189c3ce89eb0f86 0x31441e804f106e 0x29c42080091076 0x79c70280f881f7) (w 0x1e9c37282f91792 0x20dc062883d0c4e 0x2104004883b009e 0x1b1c0684107814e))) (q (q (w 0x19f437f8337063e 0x20ac6a488f30d46 0x1e9c372879b12aa 0x1e744f585851762) (w 0x3e418788010c4e 0x20fc083882703be 0x20f4004883b01f6 0x1f0c0278837018a)) (q (w 0x1944082841e81a3 0x255432282c31796 0x189c3ce89670f36 0x200406881ed0b0a) (w 0x209c0ef80f9061e 0x20ec07d883f020e 0x20dc062883d0012 0x2a2068c7c3009e))))) (q (q (q (q (w 0x34441489630d92 0x209c0ef80a71082 0x20f4004883b020e 0x1f0c0278837018a) (w 0x189c3d186af0466 0x20fc004883b0b0a 0x20f4027883701f6 0x230c0ab40a9818a)) (q (w 0xd44338823b098a 0x118422640d192c6 0x1d04257883304e6 0x20ec0ef81091002) (w 0x2a43e1804f106e 0x1e6c00480a71082 0x209c062883d0c4e 0x3e60598823020e))) (q (q (w 0x14c42fc88c3176d 0x1d2082c6730b82 0x104407c810504e6 0x77c08480d11052) (w 0x208c08380a9104e 0x3ec41f85850166 0x2441d80a71082 0x1e8c357804f106e)) (q (w 0x1f0c062883d0c4e 0x13e18688468013 0x300c5d8832303f5 0x1b944f58e0517fe) (w 0x16240df87a70f3a 0x1e2c2fc862700eb 0x162414f89ed150a 0x2c8c49440a7837e)))) (q (q (q (w 0x24aa054c00901ce 0x1bec31b83351372 0x2ce05489290622 0x24ac31a8509059d) (w 0x30f2062c3110426 0x914469889514be 0x6fc31b8455191a 0x60c05980c5122e)) (q (w 0x249414f83110152 0x1bec329885f002a 0x24a2054c1011252 0x2082054c0a91112) (w 0x2a649480a912e6 0x32c2059c6e90011 0x24ac1c7868f077e 0x3460cc8008818b))) (q (q (w 0x2492062c22d0189 0x194c42f87fd03be 0x1e449280a70152 0x194c42f87dd1042) (w 0x1e648b80c50152 0x29e23584ed02dd 0x6d4054c96f0011 0x3e610b86bc818b)) (q (w 0x1e432b8cef159d 0x416073800881f7 0xefa03cc30500f1 0x3ec4958079066a) (w 0x24ac03c81311962 0x1634565407981f6 0x127400440fb853e 0x4264d58008820f)))))) (q (q (q (q (q (w 0x22091c68f0011 0x33a447f40dd81ba 0x33c4425414b91a2 0x25e04b811e82a3) (w 0x1f5a08fc0a105a9 0xe24058415783ea 0x57e22e88508163 0x20d2030c06107a1)) (q (w 0x1c1c06c8c4902a2 0x2f5a06cc079002a 0x116c24389bf048a 0x20d432b84b70306) (w 0x2432589731006 0x36442886fb1356 0x1d2206cc0790622 0x59e65680a119ca))) (q (q (w 0x36637d80d90e15 0x195458b84970b75 0x59c236831d10ba 0x1bec00a83111852) (w 0x366311834701b2 0xb4407481210e91 0xc4406c82d31526 0xd4412882d681b3)) (q (w 0x21740738331108e 0x39e42e83350012 0x2e543a4803d00b5 0x279c09884e11b32) (w 0x258c11d823f0486 0x2459b8c44807b 0x1d7c2338351007a 0x216c4018c9f0f4a)))) (q (q (q (w 0xccc082403d81b2 0xf4423805b89ee 0x214201ec85d01ce 0x39e17c88450002) (w 0x1e2023c419008d 0x36442d803d01ce 0x39e00a8706807b 0xccc19a83bf108d)) (q (w 0x59e1a286ce8243 0x14020b4c0410d9d 0x17720b7c4f30b06 0x19f20b8c8c309ca) (w 0x187c16582c9003a 0x23dc1fb888a803b 0x3a43bd417b9146 0x666211857c830f))) (q (q (w 0x99a0d4c101129d 0x6ee30d82b114d6 0x222c0e0c00111ed 0x186239806083a3) (w 0x224a0f0c42f0bb1 0x382a0fdc8ff0002 0x1a542d8420192a2 0xd143ab876312aa)) (q (w 0x93c62280d701aa 0x12dc22d80f50dde 0x25fc00442198926 0x8b62178b1e844b) (w 0xbe41d083c5022d 0x54e0a98008848b 0x2ac2123c2b104cd 0x17142d7425183ae))))) (q (q (q (q (w 0x72e0e5875284ab 0x96e1ec83dd0a0d 0x6d410d8aa505ad 0x98e12185768437) (w 0x9962e185cb1679 0xbe470b80c105e1 0x9c600a8a1a8183 0x22ea139c4a50b69)) (q (w 0x206a13fc8bd002a 0x23fa151c81d002a 0x33e447e42a588c2 0x1fd400a87f08553) (w 0x233c00a88cc8557 0x105c2c688d0857b 0x2722165c5fb0bf2 0x3d416e42cd88de))) (q (q (w 0x1a0402f42dd88c2 0xc760748cfc860b 0x379a190c6fb0d31 0x13ec10043238a92) (w 0xcde00a8b068403 0x91a142c2850511 0x120c195424783aa 0x6ae16481aa8513)) (q (w 0x15a164c46914e5 0x11e40c840578026 0xcae1bb884c8323 0x372a13ac2750795) (w 0xd0c6bc433b9ada 0xd7623984528697 0x1e21b5c66b00f1 0x176c03c438587be)))) (q (q (q (w 0xe662f18078871f 0x1e21abc35700f1 0x14c403c435186a2 0xd661ac80788737) (w 0x1e21adc35b00f1 0x14bc03c435f86be 0xe862628078873b 0x1e21e5c67300f1)) (q (w 0x19c403c43d78cde 0x1e6336807887bf 0xf4a1f0c65d0991 0x19741b143d38cba) (w 0x4ae095800886c7 0x220a2c1450011 0x65400443ed8952 0x65e0cb8008832b))) (q (q (w 0x220c6c18d0011 0x4c403f4009829a 0x53609884ac80ff 0xf5a098c1310345) (w 0x166c12541a38732 0xf5c117807887df 0x17e1ce805e845f 0xf2a1fbc5c10795)) (q (w 0x10262e0832711b2 0xcd4169c10505a5 0x105619a81048823 0x9b220fc335020d) (w 0x41c22244298ae6 0x117c1d7443381ba 0x12ac04243af872e 0xb5c20a8002810b))))))))) (q (q (q (q (q (q (q (q (w 0x32ac27f81b50036 0x118430f82c5058e 0x1e744f585850316 0x12ac71e40038c4e) (w 0x1b41bf83e48037 0x265a036c5950922 0x5f449343e59a86 0x10564f785d282fb)) (q (w 0x10e61c283d706b2 0xe140fa835b07ad 0x2a60a680a888a3 0xfec054842b073d) (w 0x2a630b8dc5035a 0x166c0be892d13c1 0x514194857d002a 0x5e4272830f029a))) (q (q (w 0x1844243837106da 0xa346e28617081a 0x2a60d880a90416 0x254049836310a5) (w 0x64406e81728127 0x12ac1e1414582ee 0xd5c1eb414d8856 0x6461ab83de82e7)) (q (w 0xdd4157814503e9 0x282a08bc19f022e 0x5d444241458216 0x182c237819f00f6) (w 0x5d60cf837503ea 0x185c118843100c9 0x82e1f98d5680cb 0xf5c26f81770559)))) (q (q (q (w 0x2712118c52700f2 0x28a156c5570856 0xdd2194c35b06b2 0x15c406d43c381a2) (w 0x2174007889288a7 0xea4007880688af 0x230c06381da88cb 0x1ae410486090c0e)) (q (w 0x5341e7839f16de 0xb540058021004e 0x10f421d84370302 0x8606d845305f2) (w 0x20d400a841f124d 0x253c3d789e2818f 0x121c41a8325018e 0xa3408181070af2))) (q (q (w 0x12ac2938439082a 0x166c35c85e50c12 0x31e01080db0ae6 0x23440df876714c5) (w 0x36e40f885d122a 0x2a2081c7ff018d 0xd7403140998132 0x1c21d814d00c7)) (q (w 0x11ac03d8099148e 0xe7c21584ed055a 0xfcc0638103084a 0xf02003c02108a6) (w 0x11ac523807b00c6 0xcd419b40218856 0x343a031c579128a 0x80448a83f10352))))) (q (q (q (q (w 0x17bc031881f124e 0x2792031c579002a 0x21741f8830d0266 0x121c003810700c6) (w 0x25141134099906a 0x5408380630132 0x1c2bc8487106a 0x18c187817480c7)) (q (w 0x4cc41a89e480c7 0x2a62cd857c8133 0x26608383f30132 0x230c6c3840b0041) (w 0xab42158617055e 0x5dc1b8402188d6 0x20d44f280a8818f 0x62a081c10707e6))) (q (q (w 0x2144423814d8586 0xd440814175908a 0x31c1f0810387ae 0x1824235842b00f6) (w 0x31e22980070042 0xa4c10781ad0ba5 0x230c1b3857d0ae6 0x182415683f3018e)) (q (w 0x1c010809905f2 0x86031800788a6 0x20d40be83511a3d 0x541f988a9066e) (w 0x3dc0fb40218042 0x1dfc22786d70cfa 0x9ec2ea81c30e82 0x23bc54381a70f36)))) (q (q (q (w 0x117470a8dfb072e 0x217411884f111fe 0x17bc3fc88bf11a2 0xcd40108579106a) (w 0x16f42b88567020e 0x245204cc83507e6 0x41c41a8099066a 0x2a204cc3f30152)) (q (w 0x2a6083833507e6 0x88428383a70895 0x1d0437289eb095e 0x1e9c3ce807903ce) (w 0x343c315805f0f36 0x15c40df88ff08ba 0x23445e283f1122a 0xfcc2bc80990152))) (q (q (w 0x861058021106a 0x17fc010842b13bd 0x1c03181030c02 0x1e9c09b8746800f) (w 0x2174317805114ce 0xc340d488d101ea 0x207c47f80851126 0x27943ee82450266)) (q (w 0x2f142968107000e 0x20d400a89270932 0xbe41aa83728043 0xe3c03d845707c2) (w 0xa5430a81710b82 0x1c230862b11ce 0x10ac2788015124e 0x6fc24c8bc508d6)))))) (q (q (q (q (q (w 0x361c41a88ff10ba 0x27ac14540638042 0x10ac278879d11ce 0x361c42e81bf08d6) (w 0x189c41a88d10042 0x21641a8015124e 0x18e41a8063103d 0x6a431786e307a9)) (q (w 0x6fc449806311a2 0x249c40f802110ba 0x18e1228835002a 0x23fa042c3a30109) (w 0x2174493889311ba 0x63c00a883511a2 0x860318021010a 0x1ec30a83e106d5))) (q (q (w 0x7f44494063800e 0x2661df88aa810b 0x31e02882f7174d 0xcaa07bc2530fb5) (w 0x27a46ea410387b2 0x5c611d8324826f 0xb3a0bbc35706e5 0xe141eb4181971a)) (q (w 0xdcc1cd82c0831f 0xdca0e1c18f07ae 0x12c41f541db857e 0xf6420b844d00aa) (w 0x87c60185070c92 0x1d0437289eb0d5e 0x1e6c3d3879d0f46 0x25cc49385890c4a)))) (q (q (q (w 0x245409281bf08aa 0x3406f82fd00b2 0x81c47f80eb0f1e 0x22fc70b8d0d03ce) (w 0x248c14f80a50202 0xf440cd835703b6 0x36002885d0606 0x14453186e31649)) (q (w 0x166214826680ab 0x53c3558c650d8d 0x6fc53681ab0096 0x1b9434a879b12aa) (w 0x103c03640df8f4e 0x1a546ed8c3480db 0x66e42e8c9f0f4e 0x8841e68dcd0cfd))) (q (q (w 0x14407680f101ea 0x6ae1438c2681e3 0x76e2a483890d0d 0x18ba0fbc329031d) (w 0x7f622c818307ca 0x80a046c1830119 0x1edc3d2875f0072 0xe841ef42018f36)) (q (w 0x9c03f42038d66 0x5c2104c26b04d2 0x73c3a9417186be 0x75c0e5420b83ba) (w 0x75e07482508397 0xb4c18382131229 0xcc4451420f8622 0x8c60d08c58843f))))) (q (q (q (q (w 0x230a11dc18b11ed 0x94e1b6836f054e 0xb42135c1970145 0xd5c060427b8416) (w 0x9ee19a827a8183 0x28e3e2812b0145 0x16ba13dc27b05a5 0xa1e2e4862d0f3e)) (q (w 0xeb402583451511 0x23dc0da8abf05ba 0x41424a82d708fe 0x1a412a83db066a) (w 0x22dc56687c1053e 0x1e9c372879b0f6e 0x244431387a30d5e 0x83c48982f91116))) (q (q (w 0x95613d830d10aa 0x1a34145c6c90ea5 0x56c0b4428d9146 0x17e42e0808907ae) (w 0x170412a83d682d3 0x1e8c3578acd0bf2 0xa7c10789130c4e 0x244413d830d10aa)) (q (w 0x1fa4566829f02d2 0x259c3d3879b116e 0x189c3d186af0f3a 0x244c17c888b1222) (w 0x9ec1868855041e 0x9ec17c81d082d3 0x2ca0e8c20f1226 0xccc146429382d2)))) (q (q (q (w 0x28a0b4c1690526 0x3444298371055e 0x5a419a81d10147 0x4ac0688314851b) (w 0x170400783848527 0x244c156c3d7054f 0x138c30a42af841e 0xa3415742c186e2)) (q (w 0x222c186885502d2 0x53a146c27b05f2 0x1a545e88bd301aa 0x8a434942af8dca) (w 0x3b461a4229853a 0x2f4417bc6930f2e 0x8a623382290ea2 0xa5c0f68d4917a5))) (q (q (w 0x87a114c4030452 0xeec489421f851a 0x134007428d841e 0x232416b84ed036a) (w 0x44c087805101a6 0x1a5437288f701ea 0x1e6c3d3895512ae 0xdc40bc828d0c56)) (q (w 0xbe4445830d10aa 0x17bc107891304f6 0x1360b4821f056a 0x88c146c34b011d) (w 0x70402243158cfe 0x244c0b4821f009a 0x215417c888b041e 0x264a022c27b061a))))))) (q (q (q (q (q (q (w 0x7441a888a30586 0x222c64f879b12aa 0x83c489827b05f2 0x8ea026c0450672) (w 0x244c1a888a30586 0xce417c888b041e 0x18520b4c27b008a 0x5ea054c4eb0152)) (q (w 0xd940548431024e 0x17044aa804d06ce 0x1edc33384af0eaa 0x11419c86270f36) (w 0x9ec17c81690c7e 0x99a0bdc20f1226 0xe5421a81b113de 0x6a42b280510762))) (q (q (w 0x103421680b91192 0x98a0d8c8551226 0x11543d7857d0af2 0x13ac03d84870932) (w 0x228c093834d0362 0x9542db80b30666 0x1704257817b1222 0x1edc36187550cce)) (q (w 0x18fc313879b0f4a 0xd941b3804d02d2 0xbe418680450672 0x116107891304f6) (w 0x1361e583a102ad 0xdbc1ba835b03e9 0x205a0abc30f032a 0x11602281698fba)))) (q (q (q (w 0x13f2031c06309dd 0x25e0cf8479012e 0x1c42033c0bd00cd 0x18c419c835703de) (w 0x195c48a40bd85da 0x656243817b808a 0xbc2e384b911ed 0x22dc3f487970afe)) (q (w 0x6c449788f68363 0x60c26c89310236 0x3b4184411b88ce 0xa7c6138bd10236) (w 0x222c42a84670306 0xc3c17c830d102e 0x1a54488820f1226 0x1e943af87a70dca))) (q (q (w 0x6c60ca87a30d5e 0x7b408d80d507fd 0x6ac14f88b717a2 0x2f208dc18308ce) (w 0xac087875301d6 0x46c4458ba101a6 0x2a6c498821d03ce 0x22dc3f484670306)) (q (w 0xa7c0da820f1226 0x5a416881cb10aa 0x1e6c3db89110362 0x1d7c3d386e50d2a) (w 0x6543d186af0f4a 0x83c3178912817b 0x119c0b440bd817a 0x83c48980bd0237))))) (q (q (q (q (w 0x1140e48914817b 0x46c31740bd817a 0x1d4a08dc20f1226 0x5a618785e10c1a) (w 0x7b407681c70439 0x34c0a78a690536 0xa2c61381a50c8e 0x46c3d386950dca)) (q (w 0x22dc3f48baf1116 0x5a440b818308ce 0x2f448886cb10aa 0x2f4105820f1226) (w 0x11448a80bd1446 0x24541f6817a817b 0x94a05ec0bd008a 0x20d208dc349078a))) (q (q (w 0x1160228915017a 0x2f632b81470ca9 0xf5a0a3c35107bd 0xe8419e416986a2) (w 0xcf20bdc3df06e2 0x6561ba836f06b6 0x166c0d8c5ad0af9 0xc0455488c28383)) (q (w 0xe840c841c786ae 0x71c0bb86b30393 0x6c0fb41778602 0x68e1af81a2838f) (w 0x207a0e5c3171189 0x32c3d341d1906a 0x7be22f8c3c8197 0xb0c105c18b11fd)))) (q (q (q (w 0x87e141849a841f 0x43637d810d1039 0xdbc5aa80670f71 0xc3c16783c3012e) (w 0x28a033c0d101ba 0xc44448409786a2 0xedc01140a38b56 0x10cc27783cf07ce)) (q (w 0x34423780dd0606 0x190416b423b820e 0x20212ac565073e 0x10b421182d7005a) (w 0xb623584ef088a 0x25c0c7835b025d 0xb4467832d04aa 0x216c4938891103a))) (q (q (w 0x19c00481531112 0x2cc08381050182 0x5ea040c04501a2 0x25e1a881711186) (w 0x1b42097c8c306e1 0xaa4467417b812e 0x249c0bd808084c7 0xca40e1417b9112)) (q (w 0x11bc07f88848387 0xd5c1b740ff833e 0x238a13dc19f0606 0xa0e1ef83270742) (w 0x2224493833502f5 0xe841fb40818102 0x5ee14a833d0bf2 0x6560cf830f0329)))))) (q (q (q (q (q (w 0x25c0ca83331011 0x6540e8428b8166 0xbb61ce83d68537 0x19a145c28b0535) (w 0xcc4404429b85b2 0x952180c3510536 0xa540168a59031e 0x41c082837102a6)) (q (w 0xb6431180d10602 0xa2c0df80810b26 0xcd41454301808a 0xcd403343018602) (w 0xa2c16c83011006 0x7444f2829a8603 0xa6e18083510516 0x308418780ff0385))) (q (q (w 0x67c022885d05b2 0x3fe145830103a2 0x248c153830f0099 0x21740e8829b01fe) (w 0x2042026c0810602 0xdc207fc88f071e 0x30440341c381a2 0x65602681950517)) (q (w 0x65419a823b00cd 0x224a033c04d0516 0x13403381d104f6 0x227c2308b0e809b) (w 0x22c0d44067895e 0x164684408b88aa 0x13a41f480b9004a 0x299a02cc1a100f6)))) (q (q (q (w 0x226407a80510a86 0x22c02c846b113e 0x1a54059833300ce 0x189c3cd87a70e82) (w 0xd6c19e832906a2 0x16402d887c80b3 0x166040804d06a2 0x5e40f68217029d)) (q (w 0x227c1b8846105ba 0x25c25783a1067a 0xa541cd812e80b7 0xf2c2e085f90cea) (w 0x36ec5d8833300b6 0x1e8c34a89eb0d5e 0x189c3cd87a70f3a 0xccc43e405b8b0a))) (q (q (w 0x2cc02d809700f7 0x114040804d00b2 0x10ac03140598182 0x115423081a911f6) (w 0x2f345cc86aa80b7 0x19145e58a6d011e 0x1b946b680670586 0x1e6c3d389550e82)) (q (w 0x18e19c805b0c56 0x19e15384310151 0x23c5e688bb0d55 0x229c1618bcb14da) (w 0x25543728d6d00ce 0x22c315879b0f4e 0xcf41a8833900c6 0xca40d080a506b6))))) (q (q (q (q (w 0xadc1f78b6c80c7 0x13aa033c43106d6 0x10c403380a901fe 0xcf40d08063111e) (w 0x18e022835b0652 0x19e1b881711185 0xa9c16083ef0361 0xe8419e846111f6)) (q (w 0x694459867c811f 0x2c07a80ed0802 0x3a45e0810f0eea 0x2e8c61384f701a6) (w 0x23c31587a70d2a 0x9bc27181790386 0xe8419e83711186 0xfbc2d68b6c811f))) (q (q (w 0x23c44783990496 0xcf41b888c309c6 0x30403183df0742 0x166040804d00b2) (w 0xce41a8835702e9 0x23e199884680c7 0x1abc0bd81c300ce 0x18c2c286270f46)) (q (w 0xfbc5ca4067808a 0xca41b58431056e 0xfbc13c40978742 0x230c27183990496) (w 0xad404b83710742 0x4ba04bc0670e0e 0x25c03183cb0732 0x1640338707056a)))) (q (q (q (w 0x21f202cc04d0102 0xd441ab87d303be 0x197c2e083d70662 0x23ea031c9ed0f16) (w 0x2202033c88f153a 0x12040f38ba71272 0x304403381c7073e 0x1e744aa86e513d6)) (q (w 0x18ac655879b0f4e 0x6fc2c9805b1a1e 0x6841ad833900c6 0x16e1ab836b0652) (w 0x229c447814d11f5 0xce4031805b03ea 0x16e1ad835706a2 0x32ac447818b11f5))) (q (q (w 0x2a2033c1bf0b26 0x19c218838503ea 0x68402d808b1a1e 0xce41ab835b0652) (w 0x17f202dc0630b26 0x223c47d806788c2 0x11402d82ac8117 0x296687818e812f)) (q (w 0x164c04b888708c2 0x18c257808b00b6 0x11402d83df008a 0x1d0417c8bb48117) (w 0x23ec230862b0f36 0x1184198889e812f 0x18c25780970996 0x164022805b0116)))))))) (q (q (q (q (q (q (w 0x25c0528081009a 0x16c0318593095e 0x13402c808b008a 0x20404581910102) (w 0x214202dc059009a 0x211a031c4af00ce 0x18e0318331028e 0x16c03180c11089)) (q (w 0x166026808100b2 0x12bc02dc06711fd 0x83c45540639126 0x18c1ef833906a2) (w 0x13404080591126 0xc641fc404d8182 0x8c202cc1a108de 0x18e0268329061a))) (q (q (w 0xdbc1b68193046d 0x854199804e8103 0x22e10181c2809f 0x1e8419a804f04a5) (w 0x13e031804d0116 0x742031c31b124d 0xce447f818b00b2 0x224c1a888ab0586)) (q (w 0x134027832900c6 0x1340bb804d1032 0x15c42dd404d906a 0xf5a027c655162e) (w 0x16611883290102 0x18e4488015111d 0x62040c01511f5 0x140424784f30d36)))) (q (q (q (w 0x1e9c34a8e4d0a0e 0x1e744b3808913d6 0x3222045c4670c5e 0x22426e8e430206) (w 0x1440788112812f 0x2a63578648814b 0x1ada027c04f045d 0x41439040b981ea)) (q (w 0x52402b8e228207 0x1abc27f893102ca 0x1e8c34a89eb0ebe 0x18b43d3879d0f4a) (w 0x13c42c484670306 0x4be4b9892080af 0x224a0a3c32f10f9 0x540274149866a))) (q (q (w 0x36442d414d809a 0xf7c0b6826a81b3 0x5b61a881a306e2 0x5c6387833b099d) (w 0x9420bac30d0205 0x89c31b800b0882 0x195c06c830d1a76 0x18d4332863682ef)) (q (w 0x62e490817b8622 0xa7c0bd8c1d1121 0x5dc10a82710316 0x30432a8579008a) (w 0x6460cb832882ef 0x1d7c67f8a7500ad 0x18943cd87a512ae 0x42433c84670306))))) (q (q (q (q (w 0x195c24384f10e0e 0x1343ee81771b8a 0x15e40bb8c17008a 0xdd202bc0450caa) (w 0x1dc20bbc36d0322 0x5da0c8c2c30d8e 0x36418682bb066a 0x64e02b8015124e)) (q (w 0xd1c0cac3510f41 0x2d1433e8190832f 0x23cc14a816d068e 0x7c452c804b1a92) (w 0xaac13f80c100c6 0x6464aa81bf0bde 0x132c031895907ad 0x644197834706a2))) (q (q (w 0x35543b2876d0dca 0xa8c49385930326 0x1f7402285ef002a 0x6341b7419180ae) (w 0x5dc15c86b30652 0xcbc06c818d861a 0x249a0c9c0d9032e 0x7c4680817b82f6)) (q (w 0x62c14f80c10146 0x15c0c88193042a 0xcd40bd418b808a 0x6440c982150316) (w 0xf40c2417b80ae 0xcbc0c6c18d0317 0x64e18e878e8323 0x21740c881951155)))) (q (q (q (w 0x1f7402b818d066a 0x2f2c455418d809a 0xa544aa827502da 0x343c545879b0b06) (w 0x1fe440f8467193e 0x22e40f8800f037e 0x6fc2f780c10076 0x248c233825c82db)) (q (w 0x5b445c8191903e 0xb0c06f416d837e 0x3ac184867681bf 0xd5c17c82f1018e) (w 0xc7c5a280df028e 0x16543cd81bf035e 0x1a5461386e51a1e 0x60c2338c9f0f4e))) (q (q (w 0x132c156889281bf 0x22fc06f88ab06a2 0x6440b687f9103e 0x5ec0c6816d066a) (w 0x13402287dd00ae 0xe1422881c680af 0x134c03a862e81bf 0x1e2c034802f0bae)) (q (w 0x6fc2c989ed04b2 0x1d66e2804e805f 0xc340294147809a 0x51c0ba833500a7) (w 0xf419a818482db 0x51c0b6885d0fba 0x534490416d809a 0x54491414d9b8a)))))) (q (q (q (q (q (w 0xcd40ab417b924e 0x5340bd812f031b 0x13403a817a825f 0x5360b4817c80eb) (w 0x193c02b8015070a 0x1b7c447417d80ea 0xcd40bb80c1052a 0x115415e88fb00a2)) (q (w 0x248418886370ac6 0xa8c03a859302fa 0x5b40df8057025e 0x27940ab4075808a) (w 0x15c6e2838502d2 0x12ac11681f6825f 0xa540658c9e82af 0x32e1c284ab038e))) (q (q (w 0x1aac0bbc88d0149 0x255434a86e50d86 0x1e941c08295053a 0x36c02a879b0f4e) (w 0x854060889314c6 0x23442338cab117e 0x6fc097881f0196 0x3714022804d02da)) (q (w 0x5dc17240cb80ae 0x1a5437286c31bb6 0x1e9414a829d12aa 0x298c02a879b0f4e) (w 0x6fc06088930586 0x55c4688467117e 0x4bc40f80cb0af2 0x37141c281691156)))) (q (q (q (w 0x1140b68057009a 0x32c02789228197 0x634065c075009a 0x8a40bf80a481b7) (w 0x1f4c44c84670096 0xcc4044848f1012 0x42c3618dbb1806 0x1a5437289eb12ce)) (q (w 0x1e9c3ce87a512aa 0x164c0df86270f36 0x55e060803a825f 0x37c06d812f066a) (w 0x5b402b838502d2 0x13403a80cb008a 0x37e247822881b7 0x42c4478c030112))) (q (q (w 0x1a5437289eb12ce 0x1e740828ba112aa 0x60c0bf879b0f4e 0x206c233808b0c5e) (w 0x5b40df83a30fba 0x13406580450b26 0x1d406d87f11176 0x2f9c60182288117)) (q (w 0x27ac4b38489091e 0x5144aa86950dca 0x1443cd87a70f3a 0x2e8440d888f14c6) (w 0x118c19a81050fba 0x22ec3f8808b119a 0x13403a80cb01b6 0x249a03ac04502da))))) (q (q (w 0x22e08281091646 0x1342b1804f124d 0x13e03a85ef00ae 0xd5c70b852507ad) (w 0x60c47f8c4f1126 0xc4431a86f500a2 0x51c49388d1103e 0x1343ee808b009e)) (w 0xa7c02281bf00ae 0x27c16d00ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,572023679639806007),(1,170161290326067853981411204608570226319366),(2,12282306713),(3,132507057758304),(4,990879889287708700),(5,1327236),(6,623977093801350236118639714349),(7,544996034964021289),(8,11812544672),(10,2040049),(11,138548733771820),(12,802269773511268712308472545305),(13,8892402610752048996454),(14,65964987994955614200198914575127748614),(16,72845934849334901295808557),(17,1026932878649893001),(18,1351724),(22,66498336390579549551460397),(23,2555893131644107285411963175542825),(25,111230510524526194458476585),(28,945892580172179104599559045151),(29,100063074762780),(30,9297992271449855631400),(31,589383682495798378569314784425235984842756),(32,15237582624162864029737),(33,68623971420793585531051429210366738498),(34,1867876),(35,157162158239518346177591175070529959768290536034731605014274580486),(36,89466598622010819255517201),(37,10920675176161690722321),(38,15301853280),(39,1026889992595505197),(41,16912818300),(42,36573732614434585961635865),(43,125352782127149),(44,101166412185696),(45,9297717526030170120217),(47,1058455874735947878),(48,110513200767078),(49,100063612108854),(50,328071750950673539705895417675384823513184),(51,544987237797257241),(52,13577366650331427348521),(54,128452095013248739093880861),(56,131957301051450),(57,10920801279150616002585),(58,125352782200877),(59,34155881083305462564462617),(60,15973728382),(61,837769594638090269),(62,402912933593926429467952157338321343946758),(63,918813498284212253),(64,16711024726),(65,1116976276981882953),(66,138549807513654),(67,21104030014091577094719889767741464582),(68,1711436585126076507),(69,8322482204),(70,36573585135081780601397273),(71,837761898056581149),(72,136904567095398),(73,8892168413123984744544),(75,4237626208299881196426090625484814196402290692),(76,138546787074092),(77,131956764516464),(79,16912449560),(80,15369281576),(81,100063611633692),(82,29964084456705926595331154315251137732526836228112),(83,1085488469965062240),(84,15680241424941718020137),(86,9297731038480131956791),(88,125907571597356),(89,360476),(91,76169706153098623186862183),(92,846782120179439435190509166617),(94,1139515721636053037),(95,8707705472689995284524),(96,1499262),(97,990906277969002591),(98,303132),(99,49187115389203436296807182495226527769),(100,1507372),(103,5608382222087343235096),(104,10805313564),(108,11275272232),(110,10268876828),(111,156338501972502585652287432667386914969749696778311932178040299526),(113,16979787800),(114,1080966173539827741),(115,16711024680),(119,84628054391811776824156179),(120,3657725123664745065941477715673078997010538512),(121,37729114731857815948842153324800687219456979705862),(123,1603336997244903469),(124,84628386370161306688004121),(125,111225787599524400567001129),(126,10604445847),(127,72241472002579081741467702),(129,12349415452),(130,1220636),(131,14831845404),(132,2072604),(133,15385147562958698946601),(134,8053424152),(139,8892159398228685226012),(140,14093884496544365518939),(141,101167351463980),(142,828762948092756070),(143,125906430623784),(144,92367365668893),(145,10939105308),(147,12819325072),(148,10404391531424638001170),(149,102815008776220),(150,8855009179061231296567),(152,5940563244048148340765),(153,132503702012000),(155,1135008272509739132),(160,15369150508),(161,4685981958111746170921),(162,37783396429937145226305577),(163,139103522766893),(164,1135007165279739933),(165,76169705905376451808256097),(166,9298276036707542302765),(167,381130873798179934303072853734262124519444),(168,60452489658759507140681768),(169,990879888884989980),(170,1540279456911073311),(171,69276749185052),(172,12618009843965538852895),(173,130881457555898974932819993),(174,267915724011103470703083957659002426342706035684483078),(175,756671263825010728),(176,12986944727638819987479),(178,13577312604388260683793),(179,4103509998749566675668713529199012117788082182),(180,15973441662),(182,125352781652008),(183,1603340297994346532),(184,421971071661679958629577355545015834689540),(185,15973408894),(186,1384476),(189,138546787582064),(192,1135008271100248108),(194,101166344372252),(195,10872856662),(196,1085488469965537376),(197,9297915701456405856284),(199,132503902863462),(201,1135007722754031740),(204,128656887849056),(205,5111583205454585791623961614950417),(206,125907571646627),(207,10805780576),(208,10805715040),(212,109959283679257),(213,36573252854964684270542853),(219,2150158270166174178968100162125830),(221,70729023397449733048959020),(224,16175177772),(228,100615985283168),(229,16711360608),(230,855785096552390808),(231,11074297900),(232,83571205996568),(234,11342749740),(235,1384581),(237,132506520723500),(238,11074052140),(240,8892402629997261037713),(242,8412471993069535789101),(247,215423631502936233269082136598),(249,13577312601638340780077),(250,16174686366),(251,132500815855718),(252,169),(253,9297978738109106298977),(254,38387859321730061236936729),(255,132502493880422),(256,34438048593005913104278377149184980470786064662534),(258,1062950678941696044),(259,100616522457190),(260,71334150421572197374328861),(261,76166901973221561438978073),(262,783718705347706983),(264,819750800968704103),(265,16711131165),(267,360469),(268,21104029974472660134309260254442102790),(269,84628054220679939323330585),(271,1139503071144280104),(274,1499164),(275,16643981352),(276,156338501972502585652287432667386854087858564723310012639110963206),(277,4464575984983681343510),(281,13577312604388260651025),(282,15495773987504701005869),(284,96218744381484),(286,11342610476),(287,102815814148140),(288,8892389086208466378796),(289,129205167022124),(290,16174735456),(291,93469830905900),(292,126044536783330444550307876),(294,1053944579064422445),(295,4685909891718998056985),(296,11342610565),(298,614090803447341611704311251046),(299,4464603006578626732070),(301,1603336998117548068),(303,1085486271210717280),(304,9150666052577034305639),(305,74960780054225076477042713),(306,2292187139034779041122569016295430),(307,792727003912568876),(308,1062946280492531756),(310,1062946280089681964),(312,16980516984),(313,16980221996),(315,136354811027576),(319,8053981251),(321,855786741994094621),(322,1062954526427062316),(323,314474553374970576212446281773),(324,8855337975371818467431),(326,63476924660177486879786558898615484422),(329,8892186430271944130588),(337,83570937692184),(338,1134975283939188761),(340,74957828498595596609069081),(341,8053981191),(343,39556314877979828955367764669441435166964694851590),(344,11879653420),(345,11879456812),(346,16174686252),(350,109959216758856),(356,84629271813875194875027476),(357,911200038619882200685124911149),(358,120959433646176),(361,1507356),(365,1720444884026663003),(366,124826055410662497419837465),(367,13208332666024256495639),(368,132501352710168),(373,139103859155127),(374,129205367980134),(378,14499631789826468495405),(379,1716474333248014073769080401348312858821565081522404376580),(381,1333157309995884552),(382,125906363555973),(383,125904282157080),(386,130857252995174),(387,2072825),(389,2072620),(393,11342651525),(394,2341885183022151876882009854867114588810666289831098761220),(398,12282306693),(400,11073945644),(401,1085493418036633764),(404,12818972798),(405,3911115109379162546180),(416,12986944728738331598869),(419,12483231802),(424,12819325054),(427,12819292286),(428,12819226750),(429,12819095678),(432,106389051208817216625778705),(433,7047494005754975993983),(445,196819494133798),(449,1950085029682266120),(450,132507191197798),(451,132506789388390),(453,120960776216738),(457,132507057823868),(460,132507191599230),(461,131403384602726),(462,131407411134566),(463,1638599),(468,12415467544),(469,4464621028127384379433),(470,36574175336290705454956569),(471,99135717629532080812793864),(474,1333110022674350097),(476,100066900877366),(479,1531948),(481,101166881701916),(483,16711614560),(484,933462406960783674351911378952),(485,130856783429758),(489,1076488965479981159),(490,89464311009554755215458329),(491,15973466238),(495,14899724414),(496,14966571135),(497,8117540274417870086292),(506,139104395526184),(509,130857454583910),(510,6287861433851449305176072557559812),(512,1783450743219552262),(513,1783483732595408962),(514,756693258285949060),(515,11437445230550092947478),(516,855786741994217569),(520,12349055021),(521,68623971428221527998218611217848934406),(525,279807698138960988214537822225),(526,4686022500404601536600),(528,12396716465226405969936),(531,132505178579040),(533,132505178546272),(536,132505178087520),(547,8322285654),(555,76169042007237383523516519),(562,55919534456633100803563544),(565,14564270176),(567,14563876960),(570,1085488469965480032),(571,136903761928288),(576,130855172620390),(577,16107511920),(578,8892330563602297790560),(586,32040076413534073833144348),(588,14832738400),(591,139104060285024),(593,544992183720534057),(595,106390084249003342497554457),(597,132506789159014),(602,36574175444402937182527513),(605,59485528957200231372036462875813158918),(607,129757741654118),(608,15052975561944064507934),(613,16174768311),(614,9150634524630863642727),(615,1765436344710070278),(627,999920078052524128),(629,999920077515260000),(631,990910679237263456),(635,1212460),(636,10201563160),(645,128108473950310),(647,1058473471150161964),(651,1720444884228071486),(653,1004369244270026825),(657,4686017992406457573417),(660,136904835899494),(665,132507191599206),(667,125907571605606),(670,129661094579312764018679833),(671,1071984266945257574),(672,38387896323316145659297880),(674,484582861975025270312319733964407476207622),(679,72846340911942288244785248),(680,8449581673792694198408),(681,1841997538375368710),(685,12282265748),(686,1384613),(689,16711753830),(692,1010273924621969207202721513538),(693,421971237815191811144269818851914223239172),(694,113945944534685604280754264),(695,4464621031975742414896),(716,1062952328209129516),(718,106390084249003342296588320),(720,1085497267937640550),(721,3763460089245669244944),(725,101167284011036),(726,132507057627180),(727,13577366650333440639021),(732,3732416491514145200980609972494409),(735,16711983273),(747,38085627938888943636160553),(755,16711491686),(756,94019519832167),(761,129207985799212),(770,828762947690102886),(774,12349366316),(792,828762947690086502),(798,136904768684201),(800,8560181062994285076582),(801,139100503080984),(804,13577312600538829135913),(815,13577312605488040747049),(828,10200875032),(829,131403116462125),(831,163424709428498568361369796612),(832,15369576550),(833,139103792046124),(834,126033025614159698469126149),(836,132503903141932),(837,1769972933713297474),(838,104466155331628),(841,262470491963644309505084358662),(842,3547417),(843,1044961021389996076),(846,3219725),(848,14462819345579271913478),(849,10920981420936486133777),(850,8377209630332882304871629257629721),(851,126034501605920164077404172),(854,3800421132487614578713),(855,3481969),(856,29015916919841163728519174),(862,84628386370159656615223316),(863,3219739),(864,3547421),(865,3514697),(866,12752068652),(868,1089580),(869,1384492),(872,102262970974237),(873,3350821),(876,76169706153089825214619689),(880,3449129),(882,3547433),(883,10872856600),(888,217894071489092187435565219848),(889,4685909891718796730393),(891,16711737446),(893,2039852),(894,279803768724151291762180300820),(897,1085496718181867684),(899,16107044904),(904,519972560441794387891505622361117085007878),(905,3252549),(913,10872717379),(914,1876116),(916,1507490),(918,7951650389209365051915210374381574),(921,163424709797464981081071755273),(923,109962035494984),(926,1876133),(928,3383639),(929,30529029805961730265759748),(930,13208377720163478659113),(932,92369849450536),(936,10920688689159931633669),(938,1720444885033402430),(943,3514721),(947,1697916439925129252),(949,101166076862597),(953,7220787909991565470433678442151940),(954,84628054247696038992486420),(957,10872717398),(960,100066430844982),(966,89070643478552),(967,138549337817212),(969,227057339220018),(971,262470491963644302907209203716),(972,131952268050544),(983,4686036011203349413976),(987,3383679),(998,99135717629535929439035400),(1000,16979460196),(1006,153),(1008,277330608654923735874344075280),(1010,15571132633),(1019,12349415577),(1032,1053963821054165046),(1047,1769956439830863876),(1050,2072672),(1063,1384596),(1077,103366736668787292517097497),(1079,16711606368),(1081,4464472393944773500953),(1092,2039904),(1099,1860088912900251715),(1108,136355146989688),(1112,2072805),(1121,11678261344),(1131,314473344153948986817225498630),(1133,130848729391143),(1135,226507516207177),(1136,4686017986908497043529),(1142,12550750352),(1143,4464607518428148457545),(1174,83571004678233),(1175,106389051204313617468227613),(1176,106389641527145573267013661),(1186,572025880273846364),(1191,109961364316249),(1194,3383607),(1195,3383655),(1198,16712007863),(1203,3416445),(1209,2039961),(1220,106390084249006641569333277),(1227,106390158035981836828803097),(1229,3449209),(1240,127558718529700),(1250,1085498367650955433),(1253,102265454239802),(1257,9187509983536232071320),(1261,136350314561656),(1263,1085495068377874608),(1264,4464548965585007542304),(1268,12349415587),(1269,3416421),(1270,3448953),(1272,2576128492272046993798200480104454),(1280,1603338098971279396),(1297,16980516908),(1300,1031445275444060308),(1302,7379517368187006689334),(1303,14093884496543493054526),(1307,1396185707433091094),(1325,170436516528135),(1326,206716306989129),(1329,206716306792473),(1330,99136086609449551411879961),(1331,4464440851152175808532),(1332,4464508400198784040980),(1338,106389641527147772021833753),(1340,13577312605487772540976),(1341,1085497266528452719),(1347,4464598511229095051300),(1349,4464508408995950936100),(1358,11437373172956055093273),(1375,1720444885033271358),(1380,16175112393),(1389,1139539363417735222),(1391,132506520461478),(1393,12752125985),(1396,36573474423075646063558681),(1401,108203546837467420802080809),(1406,2576128491667288936085706539925510),(1413,16980484301),(1419,2072781),(1425,2039956),(1431,3023145),(1439,279807093454690226723447029777),(1444,10920801280799883427865),(1445,84628386437713650757304337),(1456,13134644792563807584292),(1462,128656552149046),(1463,101167352037528),(1471,1261056275853246471),(1476,1603343596932341796),(1480,136354811125880),(1482,128656552034344),(1488,1499284),(1489,1261056276323049479),(1491,10920801276951391404057),(1495,1499300),(1496,1603340847750127651),(1501,131957100478576),(1504,84628054184644544429195281),(1510,10920927381589449711621),(1514,1860035030454681622),(1521,15369437228),(1522,99135164164157825475747865),(1526,49187399125021451172422494496911278088),(1533,1603340848153272388),(1534,277332120402588647808542720049),(1537,1603340297994346537),(1541,900808995915759644),(1555,84628054184646193965113349),(1557,38387305919409498479984711),(1562,84628386437713650757320721),(1570,106390084249006641569308697),(1571,127558718398627),(1578,15237474524030059487254),(1586,982944339723124794798035222532),(1599,1499289),(1600,111225861386506744732852297),(1609,1507349),(1613,4538444037067868143652),(1614,12986944725439259844629),(1615,206716306989081),(1616,1135033011253035132),(1618,106390158035981287140098077),(1621,4464598510128710705188),(1622,15369437347),(1628,138553834381436),(1636,15369576617),(1641,684603773108674584),(1650,12349374597),(1652,4685981958111478079561),(1653,102816686727334),(1654,756674562896945192),(1655,16980467941),(1658,13577312605488040763437),(1660,3800421132487614603289),(1663,196819494387719),(1668,128656552181818),(1672,1117018614018506872),(1683,1085496718383685796),(1684,279807093454622676578401026073),(1686,4686036011203685032028),(1687,15369265300),(1693,1384611),(1702,2039972),(1705,8892362086603887812806),(1715,13909241388481083113480),(1729,101166412365910),(1731,1630311),(1735,1603336998922854436),(1738,1603406818917769252),(1739,12282306708),(1742,1134996176539451420),(1744,129757943210147),(1747,13134568225872583958569),(1750,196819964190787),(1752,38387896323316145659248702),(1754,172882219891447854267765631997889447329798),(1755,12348391464),(1756,10920801280799883444249),(1757,195720318328899),(1759,92361929850908),(1762,2072817),(1764,1134996176808091772),(1767,131952268189808),(1769,15237474527328661594185),(1771,1135008272039772188),(1773,1134975279509479447),(1775,1612350796187099206),(1778,136350314700920),(1786,74958086829587016817500185),(1789,206716306907209),(1796,124825391300854247319855129),(1798,1116958684795838489),(1803,12752183462),(1804,855785096552423587),(1805,8892362069009554022536),(1807,756671263824740377),(1813,103367843486943064868970521),(1816,90170154254360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2446910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141c044848f0655 0x259c08587511712 0x1e443c486e513d6 0x32e14f8589037e) (w 0x32c32f85c10299 0xe8c3278563103a 0x207469488ce81b7 0x1f7406d8b230217)) (q (w 0x16240df8057020a 0x134022816d053e 0x13c19a8075009e 0x207c2338a8a809f) (w 0xd5c70b800d03ce 0x15c2eb81471126 0x5b414f8045037e 0xbc0268075009e))) (q (q (w 0x15c0b68075009e 0xc2c006c04d008a 0x13e29e88fe805f 0x2ec12385730375) (w 0xd441948285016a 0xac418686c506ea 0x4dc11e405783aa 0x2d642e8075861a)) (q (w 0x340178017103d 0x119c6ed810e802f 0x2ee64f87a70d2a 0x224c0598183042e) (w 0x36e37d892705f2 0x4be06d81050301 0x60c05d80d30301 0x36c37d8927025e)))) (q (q (q (w 0x60c6498a68826f 0xd5c17880eb025e 0x119c06d81371126 0x1bec0178927002e) (w 0x92200bc00d009a 0x20bc5fd402f92ce 0x2ca06dc693099e 0x24b4086412f801a)) (q (w 0x170423241378fba 0x63c06083d706da 0x51e1a8810d056a 0xbc0da86e705ad) (w 0x1a340a3881b0b0a 0x1e74199880906a2 0x124c3ee81370c4a 0x5c026810d025e))) (q (q (w 0xf2017c00d008a 0x4de6db803d861a 0x3400b864f009a 0x1b420a3c02f0202) (w 0x1a341a3414d86a2 0x13dc37d8de50666 0x3400b812f029a 0x5b61908bae829b)) (q (w 0x1bc09f80cd0251 0x108439d869d0d7e 0x29a40b080970b22 0x1b0434a86bd1696) (w 0xccc0d589eb0f4e 0x2624249879d12ce 0x1e943af84a70306 0x85c037c4670c5e))))) (q (q (q (q (w 0x161453a8096819b 0x124c0c181ab019a 0x27ac4b3875f025e 0x119c317879d0f4a) (w 0x5c0178147029a 0x36022804d001a 0xdc4193812b03e9 0xbe34586a0802f)) (q (w 0x23fa026c0ad0075 0x33600080979b8a 0x1e4a094c8351245 0x192c0228403003a) (w 0x254098401d801a 0xdb405e816b06c6 0x9c40bd40bd8022 0x4fe00a8226825f))) (q (q (w 0x38340a3ce2b11f9 0x53600687ad0e82 0x1d0470681470019 0x1a846fa4147802a) (w 0x1d94025816f0d16 0x22424781470dba 0x2e84031814d0ca2 0x9fc09f81bf020a)) (q (w 0x543ee82a30556 0x4bc31f80450b26 0x4be0978335001a 0x248409fc31105a5) (w 0xcbc0384147825e 0x51c097817b0caa 0xb3a097c147066a 0x51e0da81bf007a)))) (q (q (q (w 0x4240828ba10099 0x201a026c00d025e 0x2e843ee80cf819e 0x586006812f020a) (w 0x300c6558a5b0451 0x36540c584670b26 0x1b940ad89eb12ce 0x122424789550d2a)) (q (w 0x1ebc3cd87a70f3a 0x51c5d0803b193e 0x4042338175020a 0x134327859302c2) (w 0x136006812f008a 0xdb42b8829107a5 0x51e15d89c50c32 0x224a066c0cd0019))) (q (q (w 0xb840668dc518fe 0x5ac09840cd825e 0x51c008836d085e 0x462ab82bb061a) (w 0x2f615d830d0179 0x40400682d900a6 0x5bc036801c828f 0x272c0da87370e46)) (q (w 0x365c5d784cb063a 0x40469d8011017a 0x33fc3ce89eb0f46 0x3294278879b12ae) (w 0x11431287a50ebe 0x214233800d0306 0x64c4494011828e 0x51c0088dc503fe)))))) (q (q (q (q (q (w 0x46066804d025e 0x2e9c35e81eb18c9 0x28042ca84030656 0x1dca00ecc031b4e) (w 0x7f407784910656 0xce44f88668817b 0x1b4063829717fa 0xfd442e406d80aa)) (q (w 0x28041bb801c818f 0x1d7c67f8ca5184e 0x255c34a86e513d6 0x1e6c3d3879d0f4a) (w 0x119c00684f10c4a 0x7602281bf0306 0x23fa056c0ad0019 0x1fe40d583a3017a))) (q (q (w 0x1e744f587a70d2a 0x327c3d2875f194a 0x119c0068183008a 0x2f403688d0817b) (w 0x300c65280ad1126 0x1b944f5875f0096 0x1fe445f87b70d2a 0x1e9c3ce87a50f46)) (q (w 0x7464f8dc50f36 0x60c00880c7037e 0x4bc02280cd08ce 0x221a008c04d001a) (w 0xcd4008404b80c2 0x4b44474011809a 0x32026c1051742 0x3ac318406d825a)))) (q (q (q (w 0x2e840698dcf021e 0x74036888f05f2 0x1e9c34a804d0306 0x1f7440d8467193e) (w 0x4bc0088707001a 0x4441a817a8023 0x11d401182cc803b 0x97c09287f70042)) (q (w 0x67c187846f01c2 0x8e008804503a2 0x8c161833f0415 0x20d418681331156) (w 0x214008800d003a 0x16a026c011106a 0x73202dc4af106a 0x16c44982f906a6))) (q (q (w 0x11ac0c484e71186 0x20d402280210856 0x8c080801d009a 0x23bc47f405b8022) (w 0x15e414a86110b82 0x23442668a8700aa 0x188c278805b0352 0x21740df8023003a)) (q (w 0x440228835009a 0xdfc12d86a680b7 0x2bf409a813905ea 0x19c26786b1097a) (w 0x3c408888ff02aa 0x6fc45f87f9014a 0x15414e829700a2 0x1b9434a879b0e82))))) (q (q (q (q (w 0x300c3d286c30f4e 0x34315879d13d6 0xbe45b74055808a 0x8840f380551126) (w 0x18ac02887a70dca 0x16c05381a911a2 0x134010885d037e 0x4441a80230202)) (q (w 0x44094801d008a 0xaec19a83c2803b 0x8600e8011061a 0x841878335022d) (w 0x1212010c01d0022 0x4ac093802387c2 0x2419888090526 0x340688105020e))) (q (q (w 0xcd4008801d0042 0xaec1e14009803a 0x41c0c44021861a 0x4419a804d81a2) (w 0xd3c0114055803a 0xcc41a38017024e 0x7400680d1020e 0x5e00e83350022)) (q (w 0x363c2e081190929 0x2c0d6848102de 0x6d40138d95150e 0x4140a9839f05ae) (w 0x1e7424387b713d6 0x34431487af0f36 0x4431f80450b26 0x5c0d4801d001a)))) (q (q (q (w 0x7419a800900aa 0x4444489208013 0x1d9c31440178012 0x23ec222846106fa) (w 0x1f7408381051036 0x11438381bf0b26 0x74004846b002e 0x4600e83350022)) (q (w 0x4145d0828904a9 0x5c24186230fba 0x7419a80110012 0x2242e681668013) (w 0x23f40a6865f049e 0x2e8440e88910196 0x89c14f81050fba 0xe8c2c488bd0fea))) (q (q (w 0x24006808b008a 0xb40a94011827e 0x440688107020a 0x5e0a180448023) (w 0x760068009044e 0x168c157874b10d5 0x2cfc1a183450802 0x116c07a8183049e)) (q (w 0x1f7447e881d096e 0x22f400883a30b12 0x114113829f0fea 0x340048927106a) (w 0x18146f24023803a 0x224417c8ba100c2 0x4419a801d0046 0x3642ac863c8023))))))) (q (q (q (q (q (q (w 0x2200ec01108e2 0x4200bc00d002e 0x4600e80170ac6 0x162414f87dd0215) (w 0x440048227037e 0x5e4938835008a 0x1a41a280af0d61 0x1e2c07a86a503de)) (q (w 0xe7c47e8041066a 0x15945a486dd0dc2 0x42c467881d042a 0x6fc14f87f50fba) (w 0x17bc00b82270286 0x2402285890022 0x6b46f2401d801a 0xbe45d08baf19d6))) (q (q (w 0xcc41a3801d1122 0x75c39b4017802e 0x61c6c1401d9a76 0x179c00e8ce91a76) (w 0x3400880090622 0xc441e380d9002e 0xc442084023802e 0x4418388d0804f)) (q (w 0x1dc0224011802e 0x25cc00884f90012 0x5c4448023002e 0x4401380168023) (w 0x112c0ac85a28023 0x1abc2e68a2f02ca 0x1e8c20e87410f6e 0x11643128c9b0f36)))) (q (q (q (w 0x235c0084017896e 0x8e0228009001a 0x50c0df8589002d 0x1140088009001a) (w 0x1e2c20b8648802f 0x33d2013c9ed0756 0x9443bd402d8b9a 0x440008d3b030e)) (q (w 0x440008851001a 0xc4c3c04055801a 0x33943c04005800a 0x16e1868d3b0772) (w 0x6d44968a870239 0xc34002805b175e 0x4402285891a76 0x2a1c30240058012))) (q (q (w 0x1d243ee880308ce 0x2ebc5d081b50056 0x1624002884505f2 0x1540048011008a) (w 0xc401a8382800b 0x4431380230f4e 0x221a011c009053e 0x43a018c023002e)) (q (w 0xce4324866709a2 0x1e2c3dd869501d6 0x27b43d386311c32 0x119c64f81e51936) (w 0x2e84321802b01a6 0x1f7401882f9175e 0x50c0df82150b12 0x1140088009001a))))) (q (q (q (q (w 0x5e002801711fe 0x20d200ec01d1095 0x14c42e402b802e 0x112015c02b0063) (w 0x5c00480110756 0xb402240178056 0x20d2015c009001a 0x1e8a002c031000a)) (q (w 0xb652e84170152 0x11400b80270009 0x40a002c0090022 0x5e1868005066a) (w 0x5c4018e1f0021 0xce41f140278fba 0x214416b846b0006 0x6145d0803d108a))) (q (q (w 0xcd41988105108e 0x200c01387af090e 0x5c42588490f8e 0x4402285890fba) (w 0x34002864f0012 0xb1416385448007 0x199c54e847f0c3e 0x18fc00480450a2e)) (q (w 0x3da013c00d000a 0x19842fc85f7074a 0x1d042c4844f089a 0x1abc3ce89eb0f36) (w 0x11400486250f46 0x3d4013800d0022 0x1e744f587b712aa 0xc3d786250f36)))) (q (q (q (w 0x1142c48011000a 0x2114428800d0012 0xcd40c282f90752 0xc00b87c702be) (w 0x231a001c0050022 0xb401181430096 0x114004800d0006 0x44496801108b2)) (q (w 0x2400180450756 0x1b545f640178022 0x15b4195868b0026 0x50c14f8023005a) (w 0x2ec46dd87a70dca 0x363c5b08c030b12 0x5140df879d13d6 0x1e8c357802b000a))) (q (q (w 0xc00480170c4a 0xeac0068011008a 0x11400480110006 0x166e288928007) (w 0xefa004c0030d95 0x16b403f40118006 0x73c11c826704d2 0x62400588c30342)) (q (w 0x4e364804d056a 0x2ca00bc835124d 0xc10f885d0242 0xbe408d40098012) (w 0x376c51b80988047 0xc01188351126 0x34313879b12aa 0xae00180b2804f)))))) (q (q (q (q (q (w 0x15aa013c02703a1 0xb617382e9058e 0x227a01ac3bf1011 0x1040a784610022) (w 0x1146dd8bb1001a 0x12c1df887c8097 0x4f409d83330006 0x1e9c34a879b128a)) (q (w 0x34313879d13d6 0xccc01a80450b0a 0xbe4064404b8006 0x12c029c003009b) (w 0x12e01380090056 0x14453380ed0629 0x34001828d179a 0xff444c4055808a))) (q (q (w 0x2f34008889700aa 0x2f045bf8775051a 0x3400184f701a6 0x6a43db8955008a) (w 0x1b9434a879b0096 0x15600486270f4e 0x13ac224840d10e5 0x204455f84af110e)) (q (w 0x73c1b882410672 0xb24533878102f2 0x1e6c3db80d301d2 0x9c31387a70d2a) (w 0xc15a8009001a 0x220427b804b111e 0xd202ac00300aa 0x9c00180618666)))) (q (q (q (w 0x18346e7405580aa 0x19e5d082f9048a 0x156025800300aa 0x8fc2cc82b311d9) (w 0xc7c6e7807100d3 0x1704007878080db 0x277c30a85990956 0xad4009842b000e)) (q (w 0x1b603386c900da 0x82419985751a11 0x24c24c80070c2a 0x39415a80130856) (w 0x34001806700da 0xac02a84f70012 0x2600180270096 0x2400186fb002d))) (q (q (w 0x2400886d08027 0x1a22004c02b0026 0x1f740044011824e 0x12cc1da87e08013) (w 0x240068341193a 0x5e18785aa8027 0x9e0068d2d0089 0x12e2d5830d1089)) (q (w 0x8040048ced0019 0x22ca02ac009001a 0x21fc00680090002 0x22f400186fa80cf) (w 0x2e8c365805480db 0x1e9c1ee85810d2a 0x119c64f89e10f5e 0x18fc02280030306))))) (q (q (q (q (w 0x242498027001a 0x7fc37340558056 0x211203bc803047a 0x311402380858d96) (w 0x1a54361875f1746 0x103c2c089550f6e 0x1ebc3cd87a70f4a 0x119c64f805513c2)) (q (w 0xc38380770306 0x9c006863f008a 0x15601580090926 0x1e5c0dc807d0025) (w 0x2e8c652803901aa 0x119c0378c2713c2 0x9c31f80030306 0x1a543cd87b70926))) (q (q (w 0x1e943af87a70dca 0x24006802b0c4e 0x16440678013808a 0x11402a89450b02) (w 0xac0048493001a 0x45406b81c480ab 0x14840558503034e 0x3461587e10032)) (q (w 0x60c02284f10006 0x100c38980090056 0x329402385690da6 0x60c23389e11312) (w 0xac24980270c7e 0x1e9c34a87b712aa 0x1b0c3ce896713d6 0x255c67f87a50ebe)))) (q (q (q (w 0x13c400486270f36 0x200a00cc045001a 0xc04280190d96 0x6400980348033) (w 0xccc4a285810b22 0x34022800300aa 0x4e01580090926 0x66c33f8ddb0059)) (q (w 0x1a5461380bb01aa 0x1e9c42e895502b6 0x119c64f80750f36 0x1fe440f88930306) (w 0x3401580030026 0x27a40c340138012 0x2144001830d047a 0x9e02d88448033))) (q (q (w 0x2401380010031 0x7a43514019801a 0x36a016c69305ee 0x24c4016857b0466) (w 0x40ad88fb0082 0x1e744f586e50f36 0x2e8c61387a30d5e 0x60c65287a70d2a)) (q (w 0x189c3d2875f0056 0x24233800d008a 0xcac0dc8504805b 0x17143a187970be2) (w 0x12dc02180ef09b6 0xb44478931110e 0x309c3ce89eb0f36 0x32943d386951746)))))))) (q (q (q (q (q (q (q (w 0x1e943af802b0306 0x119c00680450c4e 0xc6e280f90012 0x189c01587a70d2a) (w 0x40ae402d8012 0x24233800d008a 0x36e410d8ba6806b 0x223c0f880350083)) (q (w 0x2e8c01680f31446 0x4c015818308ce 0x1e6c4ab89550006 0x1abc3d386e50d2a) (w 0x11400c86270f46 0x4c071800d0012 0x4e3ee8003009a 0x1834391401980ce))) (q (q (w 0x6417c8ba101d2 0x23f2009c0030026 0xac3fa80198432 0x43437d82270012) (w 0xae00680030026 0xc9413982431151 0x1bcc12783470672 0x24015892711fa)) (q (w 0x1bec448810d001a 0xe02980130006 0xe001801300d9 0x6c1cf400989f6) (w 0xe140fb83fb057e 0x4e3408002801b 0xa0a00dc3350191 0xe1c006402b86a2)))) (q (q (q (w 0x1c94001400d8006 0xb7201ac105005b 0x5040014043895e 0xd419a804589ee) (w 0x13610b86fc808f 0xc140d9839b0499 0x18a434081a880a7 0x41468840558006)) (q (w 0x328416b405b8006 0x19e00181051a5e 0x29942e088db0445 0xa7c46882cb00a2) (w 0x144421f82d480db 0xc28581d9061a 0xc1c38d2680df 0x6f4035868480eb))) (q (q (w 0xecc393871f007e 0xdf4221854f081a 0xe1c2d08511000e 0x1e00180d300a2) (w 0x18bc0de803f0f4d 0x34c0038923075a 0x2174033889305ae 0x7ec34088d10352)) (q (w 0xc65c800300de 0x1abc340806c800f 0x1e943d186e50d86 0xc233862f0f4e) (w 0x23fc2578ae8807f 0xbb40f380790672 0x14a02fc05f073a 0x23fc07a86f103ce))))) (q (q (q (q (w 0x34c074878f00be 0x234402881a905ae 0xb0c037885d0d02 0xc449802b1156) (w 0x34491803f1972 0x19c037885d000e 0x11c4938003008a 0x1f7403080b2800f)) (q (w 0xcd417f8002801b 0x27c003800d0fba 0x2840014007800e 0x892015cbaf001b) (w 0xc17c8be3066a 0x116299824c807f 0xa029c54d0005 0x152c001405f8712))) (q (q (w 0x19e28a800280c3 0xa035c5130005 0x1694001406d8722 0x1de1c6800280df) (w 0xa03cc5490005 0x78c001407d83a6 0x2262888002810b 0xa045c5970005)) (q (w 0x32b400140998b7e 0x2861c98002813f 0xa052cadf0005 0x354c00140a79362) (w 0x2ae2a880028153 0xa056cda10005 0x349c00140af9722 0x2f64e980028177)))) (q (q (q (w 0xa063ccc90005 0x386c00140cb8a1e 0x34639e8002819b 0xa048c0910005) (w 0xe1c00140d78a52 0x38e514800281b7 0xa072c5370005 0x1f9400140ed85fa)) (q (w 0x3c6564800281df 0xa079ccef0005 0x67400140f7897e 0x40e17580028203) (w 0xa04dc09b0005 0x17cc00141059162 0x42e34b8002820f 0xa087c2770005))) (q (q (w 0xcc00141118d06 0x2c605880028067 0xa08ac11f0005 0x1c0c00141179a5e) (w 0x46e62380028233 0x1f4208ec3230005 0x76c00140098012 0xfe01f80068007)) (q (w 0x3da00dc2f90035 0xbec2ad40a18142 0x1af407580d305e6 0x1e9c34a86e50226) (w 0x14417c818314c6 0x1b4042808881ef 0x6cc03a804480db 0x1e3c03e82070a7e)))))) (q (q (q (q (q (w 0x207c0d480f70266 0x234406d82f90192 0x156c03e878e808b 0x1b402280e100eb) (w 0xac11280db0142 0x1441e48a62808b 0x3b403a406d8352 0x2344036881f01c2)) (q (w 0x114491829f0026 0x249c01582f90192 0xb42003c007007e 0xc44048403f801a) (w 0x20c4064007800e 0x18424140458352 0x1b6327800680c3 0x1b0c0fc8be51091))) (q (q (w 0x22bc0d486290f4a 0x1d61bb837901ca 0x1e9442486c317c9 0x1542ae88af0352) (w 0x1d41bb83790026 0x4e036880b117a 0x15631780511acd 0x22fa003c105000d)) (q (w 0x1e0098007020a 0xde445781a900a9 0x1904053401386ee 0x35c31986f70bce) (w 0x35c4ae4055800e 0x1e3ee800700aa 0x27c3a4800d0ed5 0x156042878e801b)))) (q (q (q (w 0xeb43c6406d859e 0x372403640758e6e 0x127a036c30f013e 0x77403340919616) (w 0x2bc5d7406780ee 0x45c02a82d680ef 0x28612b87ae80ab 0x2a053c087000d)) (q (w 0x2f4055810100ba 0x18ca005cd8708e2 0xf4c0f0405d88ee 0x19c136807f012a) (w 0x2ec15a811d0382 0x23ec012800700f2 0x19e00383350a46 0x170403383510795))) (q (q (w 0x221c44f8851001e 0xcd40014067800e 0x30d413e81708157 0x3c07a81ab080e) (w 0x2e8c44787071176 0x992057c0070306 0x1c00781f106f6 0x1b2434687808177)) (q (w 0x4dc05d887d06a2 0x12e405580af066a 0x12bc0338997125e 0x1a543af8ba3188a) (w 0x1e9c3d2895512ae 0x18a419989e10f36 0xd40c1892d0926 0x102200dc0350036))))) (q (q (q (q (w 0x201c067800f06a2 0x19e00388091006 0xbe45d0809f0dcd 0xd400d833300ce) (w 0xc9433d83d68037 0x1e408d806786a2 0x1a344ed40038006 0x1b441a883350d92)) (q (w 0x2ae3fa88bd0432 0x274140813106e5 0x1e408d820d012a 0xcd40b64095800e) (w 0x207442d80ab1122 0x31c01a801b11fa 0x44c2e587328037 0x1a5449182e70972))) (q (q (w 0x1e9c001895505ba 0x128c31788ab0f36 0x7c401a8183117e 0x115c0fd800701ea) (w 0x1c42e88ff1126 0x1e407780a88007 0x136c20684131246 0x18bc3cd87a50ebe)) (q (w 0x60c45f87f9096e 0x24c40db4079800e 0x1d7c11a821d125e 0x1e944cd80d50dca) (w 0xa7c3178a690f4e 0x3ac19289231156 0xbc40f385e9012a 0x32403c835705de)))) (q (q (q (w 0x31c42e800305f2 0x207c47f892d0306 0x6c3fc8927117e 0x1f7400380351b0e) (w 0xc00580068007 0x2c2001c00312e6 0x3c454400b866a 0x940838baf1022)) (q (w 0x2c3a4401b800e 0x31c01a802d01d2 0xd4005838a80f3 0x41a005c00308d6) (w 0x6a04acbbb066a 0x126404a85c9066a 0x3c402f80350016 0x2e00380790006))) (q (q (w 0x5cc1eb83590421 0x1c2b985710366 0xef420284ee8037 0x3a4035801b0332) (w 0x17c071838b01a2 0xb200dc0c708d6 0x2c00dc01b087a 0x2e00380031b0e)) (q (w 0x2fa016c28f07a5 0x2a03cc8c306d2 0xa94317400b8fba 0x15e42fc878b1336) (w 0x3a43c7807d00d6 0x115c0118ba1053e 0x31c491885d0b92 0x249c001805f01e2))))))) (q (q (q (q (q (q (w 0x2e003800b103e 0xc0058d870035 0x172005c7dd000e 0xe001800b00a6) (w 0x2344f08ba30975 0x1a543cd89570306 0x2e003862f0f4e 0x17ea001c1050005)) (q (w 0x1abc6d68ba30826 0x1e9c3d189570d2a 0x60c233862f0f36 0x6e14f80070b92) (w 0x15fc150802f0e21 0x32042fd81f30b1e 0x1c2e482db082e 0x1c2e4800f1096))) (q (q (w 0xbe47088fe8047 0x1a029cdc51199 0x10641b0405d9ba6 0x11fc2a984c080bf) (w 0x1ebc14c82a102c6 0x18fc1438db10a82 0x8aa03ec0070b1a 0xc463408d81ea)) (q (w 0x4e009880a812b 0x106c6ef87451b69 0x36b41cb87cd00ba 0x1c02885c912ae) (w 0x10c453d8754813b 0xad434480110672 0x2a670488508023 0xb8c19c851b0795)))) (q (q (q (w 0x2f544aa895705be 0x37ec1cb845d0f36 0x315447f40ab800e 0x5ea057c00711a2) (w 0x302a058c0070296 0xc186884f13d2 0x28424480de8177 0x1b940ad89670166)) (q (w 0x1e742e789550d2a 0x3c0d4879b0f4e 0x7c43ec88af0c4e 0x1c00180bb1096) (w 0xaf404386fa817b 0x1f6445780bd119e 0x1c00180bb1096 0xb3c0428736817b))) (q (q (w 0x203418780dd013e 0x7205ec003017a 0x1a439b401d8006 0xcd444c81c10d92) (w 0x2f446682bd0946 0x1c0018881003a 0x21c37d88ce80d3 0x20340348523010f)) (q (w 0x220400e87d9115e 0x1a63ee80070006 0xf6327803d007d 0x124718403f8fba) (w 0x1a2c03987bf0e5a 0x122424787b70dca 0x17442e7879b0f4e 0x118c31780130142))))) (q (q (q (q (w 0x1a431f8003001e 0xfc01d80b303e2 0x1ab447e4049800e 0x1ab418888fc80e7) (w 0x16a050c00703e2 0xa8c35680a10102 0xfc01d81f10092 0x204a01dc00700d2)) (q (w 0x36b45798037014e 0x1e1c2b789570146 0x2cc2c680fb053e 0xfc01d85c919d2) (w 0x1a4a01bc00700d2 0x2e8c02f859d194a 0x173c2e884930306 0x1664373403b800e))) (q (q (w 0x206c40482b509ee 0xc009800f0076 0x1a543d785790666 0x1e6c3db80390f4e) (w 0x20c31787a50ebe 0x1c31f84930df6 0xe407c88068073 0xfc31787a70d2a)) (q (w 0x1a437d8083006e 0xaac00c80628073 0x1bec01c810d04fe 0xdc19a8037007e) (w 0x4c00588068033 0x2e00384930a46 0x2c08681830099 0x1a400186fb0106)))) (q (q (q (w 0x6401b8493007e 0x2e3ee8037066a 0x4e00180bb1095 0x4c010815f0151) (w 0x200c531879b000e 0x39c38382270042 0x66009800b0096 0x1f2010c1f91b7d)) (q (w 0x1f1c401815f011a 0x840fc8037800e 0x26406c40138026 0x4c00c4021844e) (w 0x4e00580210096 0xc3c06e884f0019 0x1e4008400d8026 0x23c008c1c1004a))) (q (q (w 0x212c531879b0f6e 0xc064830d0752 0x32009c00d0016 0x363838013066a) (w 0x452009c02d000d 0x3340098065003e 0x18408c80a50576 0x3406c855d061a)) (q (w 0x3600580030e0e 0x94065810b1729 0x7e44258261006e 0x1c31185ef0006) (w 0x84006800b004e 0x2b46e7400d8fba 0x13dc008826100e2 0x1c31180030192)))))) (q (q (q (q (q (w 0x1fc014806a8027 0xad430a826d084e 0x4c45380930382 0x128c10a800b004a) (w 0x1c006800f0b82 0x189c3cd87b7066a 0x4403d4013806a 0x940e082b5040a)) (q (w 0xd4313879b0f6e 0xcd40058013111e 0x541444011806a 0x33e447e80070006) (w 0x4415e80630546 0x1f74003800d0006 0x1b0c04e88868023 0x1f3c403879b0f4a))) (q (q (w 0x148c3138a2d1102 0x1c00680110006 0x1f64043880c8027 0x560038003115e) (w 0x1b946a68db91039 0x163414f85f90f22 0x1c00a81f10b92 0x1bec039810c8033)) (q (w 0x4c00a81f10032 0x66003800d0022 0x1b9457983d519a5 0x17e43c3879112ae) (w 0x6d4012858d053e 0x442e480150032 0x560038013001a 0x5444882130145)))) (q (q (q (w 0xcd400b40138026 0x4400685230192 0x43c0038013061e 0x2e00580130396) (w 0x2940f386ad11fd 0x3714468885d103e 0x1c006c0030e0e 0x207c0c180408023)) (q (w 0xc02988d08027 0x4c0628ba6802b 0x1140f88dc5103e 0x5e00380030c46) (w 0x2b40da8dcf05ad 0x206c1308ba700e2 0x1e9c34a86e5002e 0xc02284a30c5e))) (q (q (w 0x7c410a80150c46 0x111a00bc0070022 0x4400b81d119f2 0x46003800b002a) (w 0xa22002c005111d 0xc008817b1b8a 0x16003800b000a 0x140368dc50135)) (q (w 0x2c05a40058016 0x7e413081108023 0x148c2f780030022 0x460038623000a) (w 0x5e00385230061 0x1e8c3db86af0045 0x21244018a630f36 0x25400881f90f8e))))) (q (q (q (q (w 0x1429180030002 0x7e45ca4001800e 0x400b809101e6 0x1c002800b0a46) (w 0x1abc01986548003 0x224c0138a630f46 0xc0008881100e 0x1c00285c90016)) (q (w 0x2342008c0210003 0x29e200bc003020a 0x14414f8223165e 0x249c40f86fb0033) (w 0xc2a00fc00703e2 0x7c42e4881d0032 0x27c3944019800e 0x5c00f80190622))) (q (q (w 0x2da00bc0070b92 0x5c41a80070006 0x140058011042a 0x3cc56d40018002) (w 0x4644980058cae 0x63ee800b0002 0x2e4288e09000d 0x86a00bc043118d)) (q (w 0x227c14a835115c6 0x1c0f883d51b72 0x2e442840199026 0x7e41a883df095e) (w 0x7e4423401f800e 0x743cd8741003e 0xc4a786790c5a 0x15c0058802803f)))) (q (q (q (w 0x1e6c00e801f0662 0x2e001894f0c5a 0xf7a00fc37d0111 0x203444c8351002e) (w 0x2ac00c40178006 0x1a54372894f002e 0x128c2e0879b0f4e 0x2c007862703e2)) (q (w 0x2e00380010006 0x45c033400f804e 0x1af443e80d309ee 0x55c00188810666) (w 0x230c06140178002 0x22041cc80ff00ba 0x40018887111e 0x1bc0458b6c8033))) (q (q (w 0x41ad81f50c2a 0x21cc206801907ae 0x223c00b8887072e 0x1a543cd88070002) (w 0x2204516862f0f4e 0x1c00780030016 0x221c00f83ae802f 0x9843618051004a)) (q (w 0x5c10a86230bde 0x201c007862f0f4a 0xc0058a2d1102 0x17040b44019800e) (w 0xa7c19885af10fa 0x1e8c35780170032 0x2c516800f0c5e 0x34005c0010006))))))))) (q (q (q (q (w 0x13c00e400d800e 0x11431787a50016 0x3e00380030c46 0x195c24384b50211) (w 0x13e4006801d001e 0x33e404b400d8016 0x248a007c007002a 0x3c40f40098012)) (q (w 0x3672004c0091b8a 0x36e402a829f0246 0x1a54468881f0026 0x11431787a70dca) (w 0x2408280030c46 0x1c005800d03e2 0x3618680588013 0x237a007c0031096))) (q (q (w 0xc47f80f5015e 0x3c0e88003129e 0x3e000800b0012 0x3cc58b800d1729) (w 0x60008009001e 0xc000800b0db1 0x440048835000e 0x98a000c7dd0016)) (q (w 0x43400380010006 0xcd401e80010df6 0x27c6eb4009806a 0x41405b80068017) (w 0x26001800903f2 0x233c0fc82a901b1 0x1c0008003103a 0x522004c0091112)))) (q (q (q (w 0x224405186fb000a 0x43a002c0010012 0x144b980050002 0x371403a87988003) (w 0x2c04f81b5010a 0x324001802b175e 0x52002c00105f2 0x1c2f78dc5005e)) (q (w 0x203400d80148013 0xbe406480031096 0x204a002c0050002 0x373c0a88ce9075a) (w 0x2ebc04f81b5000a 0x11c00481f91742 0xc00082f90192 0x160008077000e))) (q (q (w 0x11c4ae81030161 0x400180050c46 0x30400040058fba 0x72407e4005800a) (w 0x417c835705e2 0x9140004009800a 0x16e447f400b800a 0x23440d4800b1246)) (w 0xc4378835124e 0x140e8800105f2 0x1f740048007008e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h52 h58 h59 h64 h73 h90 h96 h105 h107 h109 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2446910 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3939,(R u1 Z6 1),(R u1 Z6 1)⟩,Z948,(R u37 (R u7 Z1973 7) 37),Z2889⟩,⟨⟨(R Z296 u69 69),Z4038,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1161 71),(R u37 Z2290 37),Z3323⟩,⟨⟨Z546,(R Z4146 u107 107),Z546,Z546⟩,(R u96 Z1425 96),(R (R Z2563 u52 52) u58 58),Z3602⟩,⟨Z769,Z1728,Z2758,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3959,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z994 u28 28) u52 52),Z2034,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z332 71),Z4058,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1198,Z2370,Z3384⟩,⟨⟨Z596,Z4162,Z596,Z596⟩,(R u30 Z1450 30),(R (R Z2618 u52 52) u59 59),Z3654⟩,⟨(R u96 Z804 96),(R (R Z1817 u97 97) u107 107),Z2788,Z3861⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,Z1056,(R u106 Z2156 106),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z368 71),Z4101,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1231,Z2404,Z3458⟩,⟨Z679,Z1569,Z2681,Z3716⟩,⟨Z880,Z1869,Z2806,Z3896⟩⟩,⟨⟨⟨Z185,Z4000,Z185,Z185⟩,Z1108,Z2233,Z3231⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4122,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,Z1358,Z2468,Z3510⟩,⟨(R u7 Z723 7),Z1595,Z2697,Z3763⟩,⟨Z909,(R u37 Z1910 37),Z2839,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R u101 (R u71 Z1999 71) 101),Z2898⟩,⟨⟨(R u7 Z314 7),Z4043,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1169 71),Z2332,Z3328⟩,⟨⟨Z555,Z4150,Z555,Z555⟩,Z1429,Z2580,Z3612⟩,⟨(R Z779 u32 32),(R u106 Z1752 106),Z2766,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3964,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1009,Z2053,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4062,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1212,(R u106 Z2374 106),Z3390⟩,⟨⟨(R Z625 u5 5),Z4166,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2642 u113 113) u123 123),Z3661⟩,⟨(R u1 Z821 1),Z1825,Z2793,Z3866⟩⟩,⟨⟨⟨Z157,Z3985,Z157,Z157⟩,Z1067,Z2188,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z389 1),Z4108,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1253 57),(R (R Z2434 u107 107) u109 109),Z3472⟩,⟨Z693,(R Z1577 u32 32),Z2685,Z3722⟩,⟨Z891,(R u37 Z1879 37),Z2811,Z3900⟩⟩,⟨⟨⟨Z247,Z4006,Z247,Z247⟩,(R Z1124 u94 94),Z2243,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z4126,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,(R (R Z1366 u28 28) u59 59),(R Z2484 u128 128),Z3534⟩,⟨(R u71 Z736 71),(R u96 Z1649 96),(R u37 Z2703 37),Z3778⟩,⟨Z919,(R u101 Z1933 101),Z2855,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3950,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,Z2023,(R Z2907 u128 128)⟩,⟨⟨(R u71 Z319 71),Z4047,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1175 71),Z2344,Z3335⟩,⟨⟨(R Z570 u28 28),Z4154,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u96 (R u90 Z1433 90) 96),(R (R Z2591 u113 113) u122 122),Z3633⟩,⟨Z791,(R u106 Z1758 106),Z2770,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,Z2057,Z3098⟩,⟨⟨(R u7 Z344 7),Z4082,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u96 Z1219 96),Z2383,Z3417⟩,⟨Z652,(R u30 Z1509 30),(R (R Z2646 u113 113) u123 123),Z3668⟩,⟨(R u65 Z849 65),(R Z1843 u52 52),Z2797,Z3875⟩⟩,⟨⟨⟨Z161,(R Z3991 u107 107),Z161,Z161⟩,Z1076,(R Z2195 u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z410 u41 41),Z4112,(R Z410 u41 41),(R Z410 u41 41)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2444,Z3495⟩,⟨(R Z703 u94 94),(R u96 Z1583 96),Z2689,Z3746⟩,⟨Z897,(R u101 Z1892 101),Z2824,Z3906⟩⟩,⟨⟨⟨Z284,Z4011,Z284,Z284⟩,(R u7 Z1135 7),(R u106 Z2263 106),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z499,Z4130,Z499,Z499⟩,(R (R Z1390 u89 89) u123 123),(R u57 Z2490 57),Z3572⟩,⟨(R u71 Z746 71),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u101 Z2729 101),Z3786⟩,⟨Z926,(R u101 Z1938 101),Z2862,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3955,(R u1 Z44 1),(R u1 Z44 1)⟩,Z976,Z2029,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z327 71),Z4053,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1186,(R u106 Z2366 106),Z3351⟩,⟨⟨Z577,Z4158,Z577,Z577⟩,(R u96 Z1437 96),Z2606,Z3645⟩,⟨(R u96 Z800 96),Z1787,Z2781,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3975,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1050,(R u106 (R u105 Z2145 105) 106),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z364 71),Z4093,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 Z1225 96),Z2389,Z3436⟩,⟨Z665,Z1553,Z2677,Z3689⟩,⟨Z868,Z1861,Z2801,Z3881⟩⟩,⟨⟨⟨Z178,Z3995,Z178,Z178⟩,Z1099,Z2229,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R (R Z465 u26 26) u42 42),Z4118,(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,Z1341,(R Z2458 u64 64),Z3505⟩,⟨(R u7 Z714 7),(R u96 Z1588 96),Z2693,Z3759⟩,⟨(R u90 Z905 90),(R u37 Z1906 37),Z2833,Z3915⟩⟩,⟨⟨⟨Z290,Z4015,Z290,Z290⟩,(R u7 Z1146 7),Z2267,Z3318⟩,⟨⟨Z512,(R Z4142 u107 107),Z512,Z512⟩,(R u96 (R u90 Z1421 90) 96),(R u57 Z2503 57),Z3579⟩,⟨Z758,(R u37 (R u1 Z1672 1) 37),Z2753,Z3792⟩,⟨Z940,Z1957,(R (R Z2881 u52 52) u64 64),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,(R u37 (R u7 Z1974 7) 37),Z2892⟩,⟨⟨(R Z298 u69 69),Z4039,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1163 71),(R u37 Z2291 37),Z3324⟩,⟨⟨Z547,Z4147,Z547,Z547⟩,(R u96 Z1426 96),(R (R Z2565 u52 52) u58 58),Z3603⟩,⟨Z771,(R Z1734 u42 42),Z2760,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3960,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z995 u28 28) u52 52),Z2048,Z3052⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4059,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1201,Z2371,Z3385⟩,⟨⟨Z597,Z4163,Z597,Z597⟩,Z1487,(R (R Z2619 u52 52) u59 59),Z3656⟩,⟨Z806,Z1818,Z2790,Z3862⟩⟩,⟨⟨⟨Z153,Z3980,Z153,Z153⟩,Z1058,(R u106 Z2158 106),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z369 71),Z4103,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1248 57),Z2406,Z3463⟩,⟨Z680,Z1571,Z2682,Z3718⟩,⟨Z883,Z1870,Z2807,Z3897⟩⟩,⟨⟨⟨Z188,Z4001,Z188,Z188⟩,Z1109,Z2240,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u90 Z483 90),Z4123,(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R Z1363 u28 28) u59 59),Z2470,Z3512⟩,⟨(R u7 Z725 7),Z1605,Z2698,Z3764⟩,⟨(R u90 Z910 90),(R u37 Z1913 37),Z2841,(R Z3923 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3946,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z964,(R u101 (R u71 Z2000 71) 101),Z2901⟩,⟨⟨(R u7 Z315 7),Z4044,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1171 71),Z2333,Z3330⟩,⟨⟨Z557,Z4151,Z557,Z557⟩,Z1430,Z2583,Z3613⟩,⟨(R Z782 u32 32),(R u106 Z1753 106),Z2767,Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3966,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1017,Z2054,(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z341 7),Z4063,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1213 96),Z2375,Z3394⟩,⟨⟨Z628,Z4167,Z628,Z628⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2643 u113 113),Z3663⟩,⟨Z833,Z1831,Z2794,Z3868⟩⟩,⟨⟨⟨Z158,Z3987,Z158,Z158⟩,(R Z1072 u69 69),(R (R Z2191 u41 41) u59 59),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z395 1),Z4109,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1254 57),Z2435,Z3473⟩,⟨(R Z699 u94 94),(R u96 Z1580 96),Z2686,Z3724⟩,⟨(R u90 Z892 90),(R u37 Z1880 37),Z2813,Z3901⟩⟩,⟨⟨⟨Z264,Z4007,Z264,Z264⟩,(R Z1126 u94 94),(R u106 Z2260 106),Z3257⟩,⟨⟨Z493,Z4127,Z493,Z493⟩,Z1384,(R Z2485 u128 128),Z3545⟩,⟨(R u71 Z739 71),(R u96 (R Z1653 u94 94) 96),(R u37 Z2712 37),Z3782⟩,⟨Z921,(R u101 Z1934 101),Z2856,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3952 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,Z2025,Z2908⟩,⟨⟨(R u71 Z320 71),Z4048,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1177,Z2345,Z3338⟩,⟨⟨(R Z571 u28 28),Z4155,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u90 Z1434 90),(R (R Z2592 u113 113) u122 122),Z3635⟩,⟨(R u96 Z794 96),(R Z1761 u97 97),Z2771,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3972 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1028,Z2059,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z360,(R Z4087 u107 107),Z360,Z360⟩,(R u96 Z1222 96),Z2385,Z3432⟩,⟨(R u30 Z655 30),(R u30 Z1510 30),Z2674,Z3670⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1844 u52 52),Z2798,Z3876⟩⟩,⟨⟨⟨Z162,Z3992,Z162,Z162⟩,(R u30 Z1087 30),(R (R Z2196 u41 41) u59 59),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z440,Z4113,Z440,Z440⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2446,Z3496⟩,⟨(R Z704 u94 94),(R u96 Z1584 96),Z2690,Z3756⟩,⟨(R u90 Z899 90),(R u101 Z1896 101),Z2829,Z3907⟩⟩,⟨⟨⟨Z285,Z4012,Z285,Z285⟩,(R u7 Z1137 7),(R u106 Z2264 106),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z500,Z4131,Z500,Z500⟩,(R (R Z1391 u89 89) u123 123),(R u57 Z2493 57),Z3575⟩,⟨(R u71 Z748 71),(R (R u96 Z1657 96) u128 128),(R u101 Z2736 101),Z3787⟩,⟨Z932,(R u101 Z1939 101),Z2863,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3956,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,Z2030,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z328 71),Z4054,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1189,(R u106 Z2367 106),Z3352⟩,⟨⟨Z583,Z4159,Z583,Z583⟩,(R u96 Z1438 96),Z2613,Z3651⟩,⟨(R u96 Z801 96),Z1788,Z2783,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3976,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,(R u106 (R u105 Z2148 105) 106),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u71 Z365 71),Z4095,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 Z1226 96),Z2392,Z3437⟩,⟨(R u30 Z668 30),Z1564,Z2678,Z3690⟩,⟨Z871,Z1865,Z2802,Z3883⟩⟩,⟨⟨⟨Z181,Z3996,Z181,Z181⟩,Z1103,Z2230,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u90 Z478 90),Z4119,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1352,(R Z2460 u64 64),Z3506⟩,⟨(R u7 Z716 7),(R u96 Z1589 96),Z2694,Z3760⟩,⟨Z906,(R u37 Z1907 37),Z2834,Z3916⟩⟩,⟨⟨⟨Z291,Z4016,Z291,Z291⟩,(R u7 Z1148 7),Z2268,Z3319⟩,⟨⟨Z525,(R Z4143 u107 107),Z525,Z525⟩,(R u90 Z1422 90),Z2541,Z3598⟩,⟨Z759,(R u37 (R u1 Z1678 1) 37),Z2754,Z3805⟩,⟨Z943,Z1958,(R (R Z2884 u52 52) u64 64),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3941,(R u65 Z19 65),(R u65 Z19 65)⟩,Z952,(R u101 (R u71 Z1988 71) 101),Z2895⟩,⟨⟨(R u7 Z304 7),Z4040,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1165 71),(R Z2299 u41 41),Z3325⟩,⟨⟨Z548,Z4148,Z548,Z548⟩,(R u96 Z1427 96),(R Z2566 u58 58),Z3604⟩,⟨Z773,(R u106 Z1749 106),Z2764,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3961,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z996 u28 28) u52 52),Z2049,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,(R Z1206 u32 32),(R u106 Z2372 106),Z3386⟩,⟨⟨Z598,Z4164,Z598,Z598⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2627,Z3658⟩,⟨Z811,Z1819,Z2791,Z3863⟩⟩,⟨⟨⟨Z155,Z3982,Z155,Z155⟩,Z1060,(R (R u106 Z2169 106) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z370 71),Z4104,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1250 57),Z2418,Z3467⟩,⟨Z682,Z1572,Z2683,Z3719⟩,⟨(R Z885 u26 26),(R u37 Z1873 37),Z2808,Z3898⟩⟩,⟨⟨⟨Z189,Z4003,Z189,Z189⟩,Z1112,Z2241,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u106 Z484 106),Z4124,(R u106 Z484 106),(R u106 Z484 106)⟩,(R (R Z1364 u28 28) u59 59),Z2476,Z3515⟩,⟨Z728,(R u96 Z1637 96),Z2699,Z3775⟩,⟨Z913,Z1931,Z2843,(R Z3924 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,Z966,Z2011,Z2904⟩,⟨⟨(R u7 Z316 7),Z4045,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1172 71),Z2339,Z3331⟩,⟨⟨Z568,Z4152,Z568,Z568⟩,(R u96 (R u90 Z1431 90) 96),(R (R Z2588 u113 113) u122 122),Z3620⟩,⟨(R u96 Z787 96),Z1754,Z2768,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3968,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1018,Z2055,(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4064,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1215,(R Z2379 u109 109),Z3397⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R Z1499 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z3665⟩,⟨(R u65 Z840 65),(R Z1839 u52 52),Z2795,Z3873⟩⟩,⟨⟨⟨Z159,Z3988,Z159,Z159⟩,(R Z1073 u69 69),(R (R Z2193 u41 41) u59 59),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z398 1),Z4110,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u90 Z1328 90),Z2437,Z3477⟩,⟨(R Z701 u94 94),(R u96 Z1581 96),Z2687,Z3735⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),Z2815,Z3902⟩⟩,⟨⟨⟨Z267,(R Z4009 u107 107),Z267,Z267⟩,(R Z1128 u94 94),(R u106 Z2261 106),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,(R Z1388 u89 89),(R Z2486 u128 128),Z3546⟩,⟨(R u71 Z740 71),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R u37 Z2714 37),Z3783⟩,⟨Z922,(R u101 Z1935 101),Z2858,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3953,(R u1 Z40 1),(R u1 Z40 1)⟩,Z970,Z2026,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z321 71),Z4049,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1182,(R Z2351 u42 42),Z3339⟩,⟨⟨(R Z572 u28 28),Z4156,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u90 Z1435 90),(R Z2593 u122 122),Z3639⟩,⟨(R u96 Z796 96),Z1765,Z2772,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3973,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z2061,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4089,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u96 Z1223 96),Z2386,Z3433⟩,⟨Z663,(R u30 Z1520 30),Z2675,Z3672⟩,⟨Z864,Z1856,Z2799,Z3877⟩⟩,⟨⟨⟨Z163,Z3993,Z163,Z163⟩,(R u30 Z1091 30),Z2223,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z441,(R Z4116 u107 107),Z441,Z441⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z2456 u64 64),Z3500⟩,⟨(R u7 Z710 7),(R u96 Z1585 96),Z2691,Z3757⟩,⟨(R u90 Z901 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2830,Z3908⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,(R u7 Z1139 7),(R u106 Z2265 106),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z503,(R Z4140 u107 107),Z503,Z503⟩,(R Z1392 u123 123),(R u57 Z2497 57),Z3577⟩,⟨(R u71 Z749 71),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u101 Z2742 101),Z3789⟩,⟨Z935,(R u101 Z1940 101),Z2875,Z3933⟩⟩⟩,⟨⟨⟨⟨Z61,Z3957,Z61,Z61⟩,(R (R Z992 u28 28) u52 52),Z2031,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z330 71),Z4055,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1194,(R u106 Z2368 106),Z3373⟩,⟨⟨Z593,Z4160,Z593,Z593⟩,(R u96 Z1439 96),(R (R Z2615 u52 52) u59 59),Z3652⟩,⟨Z802,Z1791,Z2784,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3977,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1053,(R u106 (R u105 Z2150 105) 106),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4097,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1227,Z2394,Z3439⟩,⟨(R u30 Z671 30),Z1565,Z2679,Z3691⟩,⟨Z876,Z1866,Z2804,Z3885⟩⟩,⟨⟨⟨Z183,Z3997,Z183,Z183⟩,Z1105,Z2231,Z3211⟩,⟨⟨(R u106 Z479 106),Z4120,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1353,(R Z2461 u64 64),Z3508⟩,⟨(R u7 Z720 7),Z1592,Z2695,Z3761⟩,⟨(R u90 Z907 90),(R u37 Z1908 37),Z2836,Z3918⟩⟩,⟨⟨⟨Z293,Z4034,Z293,Z293⟩,(R u7 Z1149 7),(R Z2274 u107 107),Z3321⟩,⟨⟨(R (R Z541 u73 73) u107 107),(R Z4144 u107 107),(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R u90 Z1423 90),Z2560,Z3599⟩,⟨Z762,Z1712,Z2755,Z3820⟩,⟨Z945,(R u37 (R u7 Z1962 7) 37),(R (R Z2885 u52 52) u64 64),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3943,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,(R u101 (R u71 Z1997 71) 101),Z2897⟩,⟨⟨(R u7 Z306 7),(R Z4042 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1167 71),Z2329,Z3327⟩,⟨⟨Z551,Z4149,Z551,Z551⟩,Z1428,(R (R Z2567 u52 52) u58 58),Z3610⟩,⟨Z776,Z1750,Z2765,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3963,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1000,Z2051,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4061,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u96 Z1210 96),(R u106 Z2373 106),Z3388⟩,⟨⟨Z602,Z4165,Z602,Z602⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2641 u113 113) u123 123),Z3660⟩,⟨(R u1 Z814 1),Z1822,Z2792,Z3864⟩⟩,⟨⟨⟨Z156,Z3983,Z156,Z156⟩,Z1064,Z2179,(R u57 Z3116 57)⟩,⟨⟨Z386,(R Z4106 u107 107),Z386,Z386⟩,(R u57 Z1251 57),(R (R Z2430 u107 107) u109 109),Z3469⟩,⟨Z685,(R Z1574 u32 32),Z2684,Z3721⟩,⟨(R Z889 u26 26),(R u37 Z1876 37),Z2810,Z3899⟩⟩,⟨⟨⟨Z190,Z4005,Z190,Z190⟩,(R Z1123 u94 94),Z2242,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4125,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,(R (R Z1365 u28 28) u59 59),(R Z2482 u128 128),Z3521⟩,⟨(R u71 Z733 71),(R u96 Z1638 96),Z2700,Z3776⟩,⟨Z917,(R u101 Z1932 101),Z2850,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3949,(R u1 Z37 1),(R u1 Z37 1)⟩,Z967,Z2022,(R Z2906 u128 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4046,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1174 71),Z2343,Z3333⟩,⟨⟨(R Z569 u28 28),Z4153,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u96 (R u90 Z1432 90) 96),(R (R Z2589 u113 113) u122 122),Z3632⟩,⟨(R u96 Z790 96),(R u106 Z1755 106),Z2769,Z3830⟩⟩,⟨⟨⟨Z88,Z3969,Z88,Z88⟩,Z1021,Z2056,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4079,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 Z1217 96),Z2382,Z3403⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R u30 Z1508 30),(R Z2645 u123 123),Z3666⟩,⟨(R u65 Z843 65),(R Z1842 u52 52),Z2796,Z3874⟩⟩,⟨⟨⟨Z160,Z3989,Z160,Z160⟩,(R Z1075 u69 69),(R (R Z2194 u41 41) u59 59),Z3158⟩,⟨⟨(R u1 Z401 1),Z4111,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R u90 (R Z1335 u89 89) 90) u94 94),Z2439,Z3488⟩,⟨(R Z702 u94 94),(R u96 Z1582 96),Z2688,Z3742⟩,⟨(R u90 Z895 90),(R u101 Z1889 101),Z2817,Z3905⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4010,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,(R u106 Z2262 106),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R (R Z1389 u89 89) u123 123),(R Z2487 u128 128),Z3550⟩,⟨(R u71 Z745 71),(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2722,Z3784⟩,⟨Z924,(R u101 Z1937 101),Z2859,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3954,(R u1 Z43 1),(R u1 Z43 1)⟩,Z973,Z2028,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z322 71),Z4051,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1183,(R Z2354 u42 42),Z3341⟩,⟨⟨Z576,Z4157,Z576,Z576⟩,(R u90 Z1436 90),Z2594,Z3644⟩,⟨(R u96 Z798 96),Z1773,Z2780,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3974,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1049 u5 5),(R u106 (R u105 Z2144 105) 106),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z363 71),Z4091,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1224,Z2388,Z3434⟩,⟨(R u30 Z664 30),(R (R u30 (R Z1521 u26 26) 30) u32 32),Z2676,Z3675⟩,⟨Z865,Z1857,Z2800,Z3880⟩⟩,⟨⟨⟨Z164,Z3994,Z164,Z164⟩,(R u30 Z1094 30),Z2228,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z451,(R Z4117 u107 107),Z451,Z451⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2457,Z3501⟩,⟨(R u7 Z713 7),(R u96 Z1586 96),Z2692,Z3758⟩,⟨(R u90 Z904 90),Z1905,Z2832,Z3913⟩⟩,⟨⟨⟨Z288,Z4014,Z288,Z288⟩,(R u7 Z1145 7),Z2266,Z3317⟩,⟨⟨Z509,(R Z4141 u107 107),Z509,Z509⟩,(R (R Z1393 u89 89) u123 123),(R u57 Z2499 57),Z3578⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1666 1) 37),(R (R Z2748 u113 113) u125 125),Z3791⟩,⟨Z938,(R u101 Z1941 101),(R (R Z2880 u52 52) u64 64),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3958,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z993 u52 52),Z2033,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z331 71),(R Z4057 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1195,Z2369,Z3382⟩,⟨⟨Z595,Z4161,Z595,Z595⟩,Z1447,(R (R Z2616 u52 52) u59 59),Z3653⟩,⟨(R u96 Z803 96),(R (R Z1813 u97 97) u107 107),Z2786,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3978,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1054,(R u106 (R u105 Z2152 105) 106),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z367 71),Z4099,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u96 Z1228 96),Z2401,Z3443⟩,⟨Z674,Z1566,Z2680,Z3696⟩,⟨Z877,Z1868,Z2805,Z3895⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,Z1106,Z2232,Z3226⟩,⟨⟨(R u90 Z480 90),Z4121,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1355,Z2463,Z3509⟩,⟨(R u7 Z722 7),Z1594,Z2696,Z3762⟩,⟨(R u90 Z908 90),(R u37 Z1909 37),Z2837,Z3919⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4036,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1158 71),(R u37 Z2278 37),Z3322⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R Z4145 u107 107),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R u90 Z1424 90),(R (R Z2562 u52 52) u58 58),Z3601⟩,⟨Z765,Z1724,Z2757,Z3821⟩,⟨Z947,(R u37 (R u7 Z1971 7) 37),Z2886,Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
