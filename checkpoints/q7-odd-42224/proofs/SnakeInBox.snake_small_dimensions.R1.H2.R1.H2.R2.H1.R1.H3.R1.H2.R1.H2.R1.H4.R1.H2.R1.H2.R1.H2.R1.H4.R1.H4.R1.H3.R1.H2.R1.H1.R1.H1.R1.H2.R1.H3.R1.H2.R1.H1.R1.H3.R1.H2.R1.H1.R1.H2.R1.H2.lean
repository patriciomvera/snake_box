import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (lf 2113570) (lf 15772016811) (lf 119311441666201) (lf 140204243271902)) (node (lf 1695903) (lf 106114751733905) (lf 53332622835744) (lf 3260747)) (node (lf 990879889489084556) (lf 1728707) (lf 1925227) (lf 16912711804)) (node (lf 125905692565667) (lf 14027432133) (lf 974931) (lf 139651399532616))) (node (node (lf 13221798021) (lf 130304007577765) (lf 1810525) (lf 3326211)) (node (lf 11879587985) (lf 409636) (lf 13060772241828668530722) (lf 3342703)) (node (lf 10671579287) (lf 1468220762757857351) (lf 59930565189677) (lf 105564659515436)) (node (lf 10847144907794660253730) (lf 1695943) (lf 1859795) (lf 138552827412566))) (node (node (lf 92919001391241) (lf 7449600047) (lf 1008927827197264028) (lf 3277079)) (node (lf 118208171548823) (lf 101717107875993) (lf 130307497681093) (lf 15033491552)) (node (lf 123705863938201) (lf 128107668906181) (lf 139104127590573) (lf 117659958689846)) (node (lf 26940786663461) (lf 712787) (lf 17114783975) (lf 26940786663461))) (node (node (lf 112711552966797) (lf 26941055115281) (lf 123710025195735) (lf 3326257)) (node (lf 972878685320454280) (lf 69823216672815) (lf 131407143526567) (lf 15302066276)) (node (lf 12013854883) (lf 1925325) (lf 140203773485287) (lf 13423370312)) (node (lf 128104984289417) (lf 531472590289027094) (lf 8389607516) (lf 128104984289417)))) (node (node (node (lf 1597573) (lf 26941055082509) (lf 123159866572952) (lf 16980385985)) (node (lf 2214731785) (lf 864788446912512144) (lf 15101321425) (lf 3211601)) (node (lf 120957017759884) (lf 6778593349) (lf 8255299691) (lf 105564391079976)) (node (lf 125905692565637) (lf 15906480325) (lf 1007667) (lf 15034081376))) (node (node (lf 1368199) (lf 1062946280693907620) (lf 6510321741) (lf 3227913)) (node (lf 12013723795) (lf 531458844581576742) (lf 15772475619) (lf 3277179)) (node (lf 1318945) (lf 7896134315035445444742) (lf 7315693613) (lf 13892943916)) (node (lf 127004935774371) (lf 53331750395977) (lf 16980549861) (lf 138553498501216))) (node (node (lf 7379454313395251101828) (lf 11745452199) (lf 1826911) (lf 3211553)) (node (lf 118209782210711) (lf 101717040758936) (lf 8707908163813707907236) (lf 17046757502)) (node (lf 106113677861009) (lf 8560262138234951729288) (lf 1135037413930598572) (lf 138550679928886)) (node (lf 26391030841352) (lf 14430134419) (lf 16577781943) (lf 26391030841352))) (node (node (lf 385041) (lf 3288702993) (lf 140202699612375) (lf 3309887)) (node (lf 120407194837147) (lf 11732696719070564040734) (lf 8781695141208057757862) (lf 11275567144)) (node (lf 24741763391523) (lf 1925315) (lf 1144045712696983758) (lf 15033983072)) (node (lf 8560081976655523119240) (lf 122610110881943) (lf 16980484317) (lf 8560081976655523119240)))) (node (node (node (lf 1597587) (lf 3984712917445207425036) (lf 8255168603) (lf 16913268928)) (node (lf 5436088337) (lf 417827) (lf 8302034753247350751392) (lf 3318163)) (node (lf 6375612447) (lf 112713432342661) (lf 16040943787) (lf 13892911144)) (node (lf 25841275035683) (lf 15906480269) (lf 549504032302579762) (lf 15436734566))) (node (node (lf 145138219352073) (lf 1062946280693858444) (lf 139103322218715) (lf 3162383)) (node (lf 1237015) (lf 828762948696850582) (lf 1876069) (lf 11543830572)) (node (lf 1297089471455674384) (lf 44535120453701) (lf 68726792429645) (lf 126455380754476)) (node (lf 100617059360931) (lf 5436416017) (lf 974935) (lf 139653278580836))) (node (node (lf 86321394720901) (lf 1450033) (lf 69825498701911) (lf 3195173)) (node (lf 119307817394327) (lf 1458330) (lf 1892455) (lf 12215058486)) (node (lf 2617548835) (lf 876621) (lf 7449960551) (lf 12885549120)) (node (lf 97318121824393) (lf 680005) (lf 8389615707) (lf 97318121824393))) (node (node (lf 1216014783430770704) (lf 4362477585) (lf 8265145767599913156766) (lf 3227973)) (node (lf 10671579283) (lf 4362584096) (lf 128108608659657) (lf 1597596)) (node (lf 6778298403) (lf 5436448837) (lf 7449976881) (lf 17047249022)) (node (lf 1400875) (lf 9076798002144061571270) (lf 69827243532351) (lf 1400875)))) (node (node (node (lf 11074084997) (lf 130304007577771) (lf 14832853147) (lf 3227907)) (node (lf 11879456909) (lf 12282388627) (lf 6778806307) (lf 3195245)) (node (lf 6375596055) (lf 918844288368394372) (lf 7315742821) (lf 126455112319016)) (node (lf 56628003282983) (lf 647239) (lf 2007219) (lf 17047347326))) (node (node (lf 110510650499205) (lf 7449485359) (lf 123709890863261) (lf 3293455)) (node (lf 87421443301523) (lf 1107986675685179542) (lf 59380406698052) (lf 13422878792)) (node (lf 106113677910169) (lf 40136872591368) (lf 139104127639781) (lf 13087719478)) (node (lf 8486285992611741450374) (lf 123709085524113) (lf 8523800631) (lf 8486285992611741450374))) (node (node (lf 112711552868493) (lf 35737416622121) (lf 69825364418591) (lf 3309863)) (node (lf 972865490711134344) (lf 35738356211743) (lf 531485236082262054) (lf 1245263)) (node (lf 11208532131) (lf 1486246157188972620) (lf 7449927727) (lf 125357211287616)) (node (lf 128104984289445) (lf 47834326425623) (lf 2072701) (lf 128104984289445))) (node (node (lf 1695889) (lf 106114751783081) (lf 53332689952801) (lf 3342663)) (node (lf 88521223397517) (lf 12953460897) (lf 128108541542600) (lf 14362574934)) (node (lf 6778363941) (lf 7315497029) (lf 7382630448) (lf 123158724870216)) (node (lf 11611234467) (lf 9076798002144061472918) (lf 572024230804963390) (lf 11611234467))))) (node (node (node (node (lf 1106053) (lf 15771984035) (lf 123709622395033) (lf 17114833121)) (node (lf 1695919) (lf 864788446912544936) (lf 53332488618016) (lf 3293515)) (node (lf 120957017759898) (lf 1859779) (lf 7449976939) (lf 17046929534)) (node (lf 95119098552453) (lf 14832771277) (lf 974899) (lf 14362001487))) (node (node (lf 882795696314450053) (lf 130304007577741) (lf 6510321755) (lf 3350935)) (node (lf 14027202705) (lf 1499191) (lf 15504023779) (lf 3252619)) (node (lf 14966579355) (lf 1468229558850879559) (lf 68726792478765) (lf 13087637548)) (node (lf 10847144912193109418018) (lf 1827023) (lf 1859763) (lf 139652339056726))) (node (node (lf 110511187435657) (lf 11879702699) (lf 1135030266232520860) (lf 3326231)) (node (lf 118209782161559) (lf 106115288604825) (lf 130307766132933) (lf 15301927012)) (node (lf 106113677893777) (lf 8560262142083443769540) (lf 130307497500845) (lf 123157516910646)) (node (lf 26391030841380) (lf 745555) (lf 17114783959) (lf 26391030841380))) (node (node (lf 918820095555379332) (lf 3288703017) (lf 140202833862875) (lf 3211583)) (node (lf 1269787) (lf 69823216672799) (lf 131407143297191) (lf 15436284006)) (node (lf 15235113123) (lf 1794255) (lf 131407411994799) (lf 1597519)) (node (lf 128105521160329) (lf 531476438915268630) (lf 8389492828) (lf 128105521160329)))) (node (node (node (lf 1204359) (lf 59926672416805) (lf 1794139) (lf 17047716064)) (node (lf 3288473609) (lf 864788446778294416) (lf 15101305049) (lf 3342673)) (node (lf 1302559) (lf 6778626117) (lf 16040960235) (lf 13087604776)) (node (lf 774711505958748292) (lf 13758931085) (lf 811091) (lf 15301640271))) (node (node (lf 1630343) (lf 8707655931444491223180) (lf 8389402717) (lf 3326217)) (node (lf 12013756563) (lf 531458844581576726) (lf 15504007331) (lf 1245319)) (node (lf 53330676293663) (lf 8486430125394151096454) (lf 8389501005) (lf 117659287601196)) (node (lf 100617059377319) (lf 6510223437) (lf 2023543) (lf 139653010145376))) (node (node (lf 7379454317793297612932) (lf 16040452267) (lf 53332690034775) (lf 3244321)) (node (lf 7895918115861830975622) (lf 105565532782744) (lf 9003056068993060733092) (lf 1278104)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 1067481769849749676) (lf 139650191573046)) (node (lf 26391030824968) (lf 14698569875) (lf 16577650871) (lf 26391030824968))) (node (node (lf 647185) (lf 35737416572945) (lf 122610245099679) (lf 3350935)) (node (lf 10537361555) (lf 1581121) (lf 9076843046387410583718) (lf 11544002604)) (node (lf 2751766563) (lf 1925339) (lf 1076488969238724782) (lf 15302418532)) (node (lf 8560118005452542083208) (lf 122609976631447) (lf 139104597410012) (lf 8560118005452542083208)))) (node (node (node (lf 1597603) (lf 486415151055323148) (lf 4501428942933745877018) (lf 3162371)) (node (lf 5436219409) (lf 3691405347) (lf 1859683) (lf 3342687)) (node (lf 2080595991) (lf 125907571875973) (lf 15772442795) (lf 117659019165736)) (node (lf 30239321546787) (lf 8707854109071898083468) (lf 2023669) (lf 16912449615))) (node (node (lf 145140366835721) (lf 1433647) (lf 123709890977949) (lf 3211535)) (node (lf 47832447049751) (lf 1107986675685277862) (lf 59930162520101) (lf 12214919222)) (node (lf 88521357631641) (lf 44535120453641) (lf 68726792429613) (lf 138550008840236)) (node (lf 127005875298467) (lf 6510223377) (lf 974903) (lf 138553901154406))) (node (node (lf 95117487743109) (lf 26941189365801) (lf 53332690001951) (lf 3227941)) (node (lf 101715094462601) (lf 1392794) (lf 61029808365639) (lf 12886147136)) (node (lf 6644080675) (lf 745551) (lf 8523735147) (lf 13893107776)) (node (lf 128104984289447) (lf 761925) (lf 8523833451) (lf 128104984289447))) (node (node (lf 1187975) (lf 91880723694654925561987088) (lf 9371954918371161129118) (lf 3342661)) (node (lf 14698143899) (lf 35738289045536) (lf 128108608659625) (lf 13423050824)) (node (lf 3020234789) (lf 6241787981) (lf 7382859856) (lf 13422420040)) (node (lf 1342130966160048171) (lf 8191327264458147414166) (lf 69826438225983) (lf 1342130966160048171)))) (node (node (node (lf 13221568645) (lf 95119232770189) (lf 14967070875) (lf 3252619)) (node (lf 10805715081) (lf 1466531) (lf 7181492323) (lf 3211631)) (node (lf 6375858207) (lf 1026932878448541828) (lf 8389501035) (lf 138549740404776)) (node (lf 56628540153895) (lf 778319) (lf 2023651) (lf 123159664394326))) (node (node (lf 92919001325701) (lf 4228243499) (lf 139103322218653) (lf 3326223)) (node (lf 100615582834835) (lf 1107986125593821334) (lf 59380406698020) (lf 1105999)) (node (lf 123705863954585) (lf 43985364631560) (lf 130307900350637) (lf 109963377180726)) (node (lf 8486322021408760414342) (lf 1008921229322191048) (lf 7986798679) (lf 8486322021408760414342))) (node (node (lf 95118293049477) (lf 3288719401) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 972878685320454294) (lf 69823350956087) (lf 531481387455791142) (lf 1695896)) (node (lf 11476967587) (lf 1695949) (lf 8523735087) (lf 126456722931776)) (node (lf 128105521160357) (lf 52232641372183) (lf 68727732019293) (lf 128105521160357))) (node (node (lf 1302663) (lf 106114751766697) (lf 53332555735073) (lf 3162443)) (node (lf 121506840682651) (lf 106115221553312) (lf 128108541542568) (lf 15033663584)) (node (lf 10773348923201055662114) (lf 7315628109) (lf 7248412720) (lf 125357748158536)) (node (lf 129204227498147) (lf 9076798001593970114710) (lf 572024230268092478) (lf 129204227498147))))) (node (node (node (node (lf 1204357) (lf 1053937981860438178) (lf 123159866687688) (lf 17114833089)) (node (lf 927837191354318982) (lf 797232803100295312) (lf 15101321437) (lf 3342667)) (node (lf 990879889489084556) (lf 1613893) (lf 7315742819) (lf 94569274638376)) (node (lf 125905692598437) (lf 15906513101) (lf 1007715) (lf 14362992726))) (node (node (lf 1122439) (lf 130303739076749) (lf 68725987057755) (lf 3178761)) (node (lf 7674638256168252833928) (lf 34638307680279) (lf 15772459235) (lf 3187075)) (node (lf 14966579351) (lf 1468229559387799623) (lf 8389501029) (lf 109962706092076)) (node (lf 96218610196643) (lf 1958095) (lf 1728691) (lf 125359358771296))) (node (node (lf 110512261177481) (lf 11879702695) (lf 1135028616763637916) (lf 3195163)) (node (lf 100615985488019) (lf 105565532897448) (lf 9003074085041039229124) (lf 15436144742)) (node (lf 123705863938193) (lf 7969930299079227113608) (lf 139104127393965) (lf 125356540198966)) (node (lf 216195324652584968) (lf 6107619411) (lf 17114783927) (lf 216195324652584968))) (node (node (lf 918828891648401540) (lf 35737416605713) (lf 140202833862871) (lf 3244351)) (node (lf 18924945435) (lf 11732417495893667069982) (lf 9076870068535266394310) (lf 16912679036)) (node (lf 8338730055520019054755) (lf 1925327) (lf 140203773485231) (lf 1695939)) (node (lf 6789194545579406164104) (lf 122610110882003) (lf 16980549869) (lf 6789194545579406164104)))) (node (node (node (lf 1335431) (lf 216197523944275980) (lf 6376104027) (lf 17047716032)) (node (lf 5435957257) (lf 1466419) (lf 15101305041) (lf 3211615)) (node (lf 2214846487) (lf 1459221259950293061) (lf 15906726115) (lf 109962437656616)) (node (lf 1026913085091496068) (lf 15906611405) (lf 811059) (lf 15302516836))) (node (node (lf 1122313) (lf 1062946280693907596) (lf 68725987057741) (lf 3178765)) (node (lf 14161240211) (lf 531454995955236886) (lf 15772442787) (lf 1278087)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 8389500973) (lf 123156845821996)) (node (lf 127005338443943) (lf 6510223433) (lf 1040503) (lf 126459138850916))) (node (node (lf 1155085) (lf 16040452263) (lf 69825498701915) (lf 3326241)) (node (lf 7896026205551422750854) (lf 12013887643) (lf 9003074083391570215076) (lf 11275534376)) (node (lf 123708011454617) (lf 8560262142083443753096) (lf 1135037413527748780) (lf 13087801408)) (node (lf 97318121824421) (lf 981902380672499858) (lf 8523849851) (lf 97318121824421))) (node (node (lf 647199) (lf 4362477609) (lf 140202699579551) (lf 3178821)) (node (lf 120407060603027) (lf 35738356162593) (lf 9076870068535266164902) (lf 12215091254)) (node (lf 55528088969251) (lf 1053962173398220994) (lf 1144045712696787118) (lf 15436636262)) (node (lf 8560118009301034123400) (lf 118211661586583) (lf 2089087) (lf 8560118009301034123400)))) (node (node (node (lf 873787397950718084) (lf 97318390292645) (lf 14967087323) (lf 3187075)) (node (lf 9731940489) (lf 1499315) (lf 6913040483) (lf 3342691)) (node (lf 6375596059) (lf 125907840311429) (lf 1071986469458690218) (lf 123156577386536)) (node (lf 56627600613411) (lf 1695823) (lf 2007267) (lf 16913129596))) (node (node (lf 84122371432581) (lf 3288719399) (lf 139103053766813) (lf 3244303)) (node (lf 152835740385303) (lf 1107986675685277846) (lf 55531981545509) (lf 12886007872)) (node (lf 106113677910173) (lf 43985364631620) (lf 68726792233005) (lf 139649520484396)) (node (lf 127005875364007) (lf 101553310987325458780586000) (lf 8523800679) (lf 139653412798566))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 69825498701855) (lf 3211559)) (node (lf 119309428072601) (lf 11946770586) (lf 61029808136231) (lf 1597592)) (node (lf 6644097059) (lf 876623) (lf 7449960495) (lf 117660629778496)) (node (lf 101716168335497) (lf 6174687300) (lf 8523833435) (lf 101716168335497))) (node (node (lf 1302673) (lf 97318524526761) (lf 9371950412022486253726) (lf 3211591)) (node (lf 14698111123) (lf 4362469408) (lf 128108608430249) (lf 1278031)) (node (lf 55528357437477) (lf 7315529805) (lf 7382859824) (lf 13893173320)) (node (lf 96218878664867) (lf 9076798002144061571222) (lf 572024230805094494) (lf 96218878664867)))) (node (node (node (lf 11074117765) (lf 130303739125925) (lf 14698569883) (lf 3260675)) (node (lf 11879456905) (lf 1466515) (lf 6913024035) (lf 3285391)) (node (lf 3468267126628559306774) (lf 1630279) (lf 7315742765) (lf 139649252048936)) (node (lf 56628540137507) (lf 909391) (lf 2023635) (lf 125358687682646))) (node (node (lf 110511187370117) (lf 4228243495) (lf 139103053652125) (lf 3211543)) (node (lf 118207768879251) (lf 106115288719529) (lf 55531914428452) (lf 1695879)) (node (lf 88521223381137) (lf 43985364615176) (lf 139104127639725) (lf 12214460470)) (node (lf 8486322024707295297670) (lf 1008921229322190992) (lf 7986798647) (lf 8486322024707295297670))) (node (node (lf 112710479093893) (lf 4362477615) (lf 105785658228184424664121374) (lf 3195179)) (node (lf 972878684850667656) (lf 69823350956079) (lf 531485236082032678) (lf 14362542166)) (node (lf 12013838499) (lf 1679555) (lf 69826438291503) (lf 138551351017536)) (node (lf 128104447385737) (lf 531476438915366982) (lf 68727664902236) (lf 128104447385737))) (node (node (lf 1433735) (lf 97318390276241) (lf 53332622934096) (lf 3195211)) (node (lf 121506572230797) (lf 1614019) (lf 128108541313192) (lf 15302099044)) (node (lf 95119098552483) (lf 7315496973) (lf 1007735) (lf 126457259802696)) (node (lf 15772000427) (lf 123709622509769) (lf 572022031244836926) (lf 15772000427))))) (node (node (node (node (lf 1335429) (lf 1417261) (lf 123159866687640) (lf 17114603713)) (node (lf 1187857) (lf 864788446912544912) (lf 15101321433) (lf 3178833)) (node (lf 120956816408716) (lf 5167980613) (lf 7449960547) (lf 100066832859176)) (node (lf 125905424130181) (lf 14832738501) (lf 1007699) (lf 15033172047))) (node (node (lf 1237127) (lf 792728653582860428) (lf 8389369947) (lf 3211529)) (node (lf 10403111059) (lf 34638307581975) (lf 15369789603) (lf 3219847)) (node (lf 999887088878043286) (lf 127008023060679) (lf 7315693645) (lf 11543371820)) (node (lf 100616656707747) (lf 1712209) (lf 1108019663920054450) (lf 126458870415456))) (node (node (lf 110512261243017) (lf 16040468655) (lf 1135030266232406172) (lf 3178785)) (node (lf 118209782145171) (lf 105565532897432) (lf 9003074085041039229092) (lf 16912539772)) (node (lf 123708011454621) (lf 8560226109437932765320) (lf 1135037413930598604) (lf 126456051843126)) (node (lf 22542538801160) (lf 14698602707) (lf 16577781975) (lf 22542538801160))) (node (node (lf 253969) (lf 4362477613) (lf 140202833862815) (lf 3277119)) (node (lf 10671595675) (lf 11732696719620923834398) (lf 9076870068535266394278) (lf 17046896766)) (node (lf 1351717) (lf 1794243) (lf 140203773452463) (lf 14362894422)) (node (lf 8560118009301034123428) (lf 122610110881991) (lf 16980549853) (lf 8560118009301034123428)))) (node (node (node (lf 1335443) (lf 486415151055323172) (lf 8255152219) (lf 17047486656)) (node (lf 3288604689) (lf 450611) (lf 15101272273) (lf 3244383)) (node (lf 4228128799) (lf 125907840344261) (lf 15906726059) (lf 11274936360)) (node (lf 1368103) (lf 14832738445) (lf 679987) (lf 15435874383))) (node (node (lf 40134926016521) (lf 1062944631225090188) (lf 8389369933) (lf 3244301)) (node (lf 945853788618670227) (lf 100617327796375) (lf 8634112179769926238370) (lf 11275395112)) (node (lf 1297071879269629968) (lf 1646665) (lf 7315497005) (lf 125355869110316)) (node (lf 127005875314855) (lf 53331750363153) (lf 974951) (lf 138553766936676))) (node (node (lf 147339658526733) (lf 1071953480082866342) (lf 53332690034719) (lf 3178789)) (node (lf 88520954929289) (lf 1458346) (lf 9003074085041038983332) (lf 11543969836)) (node (lf 1335331) (lf 647245) (lf 1957999) (lf 109964048269376)) (node (lf 92919941079177) (lf 761939) (lf 8389615723) (lf 92919941079177))) (node (node (lf 647215) (lf 3288670225) (lf 9371954918371161194702) (lf 3195205)) (node (lf 14698127515) (lf 4362584112) (lf 9076870067985174806694) (lf 12886179904)) (node (lf 3020202019) (lf 1679437) (lf 7449976913) (lf 16913031292)) (node (lf 8560118009301034107016) (lf 122609976533143) (lf 69827243663423) (lf 8560118009301034107016)))) (node (node (node (lf 9463472261) (lf 97318390292621) (lf 14832853203) (lf 3195139)) (node (lf 10805715085) (lf 12282388643) (lf 7181475939) (lf 3178861)) (node (lf 4228112407) (lf 1026932878649893058) (lf 1941613) (lf 125355600674856)) (node (lf 30239724216359) (lf 663631) (lf 2007251) (lf 17046683727))) (node (node (lf 92918464454789) (lf 4228259887) (lf 139103322218701) (lf 3260687)) (node (lf 152837887868951) (lf 9076626847213796245654) (lf 59930162274341) (lf 1597575)) (node (lf 123705863954589) (lf 360328107062231048) (lf 110016824868412175078228012) (lf 105565330604086)) (node (lf 6715398561535624495238) (lf 114912724066449) (lf 8523800663) (lf 139654889193596))) (node (node (lf 112710479126669) (lf 3288719405) (lf 69825364451415) (lf 3227943)) (node (lf 828750302635278472) (lf 35738356211759) (lf 531485236082262086) (lf 13423018056)) (node (lf 3615787041520735256611) (lf 876635) (lf 8523735143) (lf 123158187999296)) (node (lf 97318121808009) (lf 1761367) (lf 13946306041455445885018) (lf 97318121808009))) (node (node (lf 1433745) (lf 106114751783085) (lf 1843297) (lf 3227975)) (node (lf 981871590655615122) (lf 12953526449) (lf 128108474212521) (lf 1695900)) (node (lf 6778331173) (lf 6241755205) (lf 60480387940400) (lf 117661166649416)) (node (lf 11745468587) (lf 9076770979996205891734) (lf 572024230805094462) (lf 11745468587)))) (node (node (node (lf 13221601413) (lf 130303739125901) (lf 999920078253867162) (lf 3285391)) (node (lf 14026940553) (lf 417829) (lf 7181459491) (lf 3309935)) (node (lf 10805829787) (lf 56630687899719) (lf 68726792478821) (lf 100067101294636)) (node (lf 56628540203047) (lf 1712335) (lf 2023603) (lf 126458199326806))) (node (node (lf 110512261111941) (lf 7449468967) (lf 1135030266232520908) (lf 3227927)) (node (lf 100615985504407) (lf 106115288719513) (lf 59380406452260) (lf 14362402902)) (node (lf 106113677893785) (lf 128106595147973) (lf 139104127590605) (lf 13893025846)) (node (lf 1384489) (lf 1728595) (lf 7986667575) (lf 1384489))) (node (node (lf 112711552835717) (lf 35737416605737) (lf 105785658223678075989245982) (lf 3178801)) (node (lf 7969822190145161576584) (lf 69823350956063) (lf 131407277777095) (lf 15033630816)) (node (lf 11476983971) (lf 1794253) (lf 110621361574202983892762670) (lf 139650862661696)) (node (lf 128105521225897) (lf 531476438915366934) (lf 8389607532) (lf 128105521225897))) (node (node (lf 1433759) (lf 106114751766673) (lf 53332622934048) (lf 3244363)) (node (lf 87971467575436) (lf 1630403) (lf 128108407095464) (lf 15436316774)) (node (lf 125905424130211) (lf 3984911095072614285324) (lf 974947) (lf 138551887888456)) (node (lf 11745452195) (lf 123709622509721) (lf 17114718431) (lf 11745452195))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16b445e495d82ee1cba4abc90f0886254c4ab895b871a10fa4acc28f0fad255e4a7890f0886254c21f838f01fe2556423822c92a710644a880ff00b620a24a8c41905a1253e1ad8363087d25362d885b30e81252e02a80fe888b02941c7805508890c6e17e831a9293009c01286ad10721aaa4a3c28f0fa920f6169827704fe20f24a2c16711ad24be1e083d4921324bc3848737058a108449c86d30dde246439087530e9a242421c8433080605041b680e1007a1ad43a681fd128720a416749098dde246439086b50ea21d3419784210bb21d5c484867b0bba0dbc2c3843f07aa10641b88483025203fc415c05b105524261978421121224f60b5891500020de4310830d0cd619ca497c421125e13dc3ac89358a4a178a497c737084224bc49889190e421ad43a9874d126a1bbc21c843306da24f40fe882900b625060c1822e927f016c07e882905a924f63a9874d0dde10cc1b6893b83fa0b3a49ac4211262246439085d912721d6449a86d292730a3c2f18915096e0a8249ac421030a133c182838707aa10fc1df8419082a24d249bc58b07a212f249ac6b50e9a0614267830506260f5441483c105aa1d540fc84010b860054499c0bd07e924c628b84210bc513260c284a3099124be481875e925b1084481482d856a0acc05f882c925706ac15949298176035a493c13f029a110a20bc417082a0fc2458c5ad116124960bc81730e2d248e17e82ff068524860b988d6901b0a04406491f8186037a48ec3c1063e0f8248dc041014924662108904922f074c17d49158bc2244e2c383d4899f133c2ca84c892230f041f0490f86ba0d9c21f490d875a15ea485c1ad0ace139a484c84b0541241e42587de888f235c3a14443888e0d7c2214887807e221a482c52d0bc5240e2e685e09203144410248ff8b52061c26348fd82fa07e411348fb83f2059247cc17d0306005447bc0eb02050f161e2844b07b923d62e685f891e7015447948518b3220fc42888f3827a0422478c6a50c260002338c6a30ce123be11a857491db011c0f648eb860a0f52314c6a30c5123a615e881291cf1a141ac48e582ee072a471c5170bd5238614782ac91bf0ebc19d48dd8b4213ba46dc0470691236624d849d0f95233e01688ce91af0a3c15048d5861222ea469c3ad0679234629288b6919f063c0e448cd863e136a465c27f04ee021232fc2730cbe01c2464c26705e918ce3198070918f125426b48c584be0bd23fec1790ff9230e2a288a4918306bc15948bf875a120a45ec5b30e9519fe33f83589177125425c48b981860fda45bc309097d22d60c781c29167030c15a48b18b5e1ed2457c0c305820ad2456c4f3098d22ae18484b89153094417d48a784ce04a417a40cf819e0792340c1a70565187e1ac861f0d0122960308230842314a410848a38626132a450c579066a153c18e84ee913f07f4117487b894613cc43d489d830e07ac26384cb0712006c18c47eb82761faa44dc3ad0675226625185c7064e13c427547d78b7a1f5a44bc4f303cd225625d85850bbd224e0cd81c29123066c0e3488f852a0b42446c38d0a1e0db2445c07105d2199e31b869d0ccd222629285de910f061c0f548858312060400a446188c2220e1e383f0910302fc042487f851e0aaa43ec28f0fb921ee0bf84c690f310842f048778b9a177243ac4a5098921ce00f80d907de0d1233dc5dd0b0e17442e783d506b20c3433d86a50cd9185630a867b06b121c6061832707ed21be2ab84510bf521b624a84ba90d70aa40cf819d0f9d21a6353861690cf09c4432c3b30af5218e19684f506512186168841b0c01217e2e685de90bb0bf418184cc90b7022c04482f290b3048c20d847290af0f041ef48558672023419a45fd843607dc084813d026602122fdc5fd0afa17ea429c5830b1217e2428c599109f015441f484d827e05043ab483b84f620ea41cc4031071212e2c485e0907f20fc424c1f7059d211e0fb883c908b09e417d48438aae15ca33ec67d06b121060738126907f0b4441ec0e7010920ee0be81e49073050406c4837852a1fa241ac3590c47188c342483388a217e2418c1ed02b207ba417c42b090520b60d5808490570b44414c29d05360052413c17f03d520962a084c6904706bc0f54821864e171c1fb481f8b9a14cc2ef44e389c6180240ec1a7052e0ada40dc01510330bf417f8348902f16cc40ac28f05510e4611382290722018a409c1ab10230ac42cf82b8901f0e7c1d0834a901b09e4042480b8a5215ea404c34b06920e0418d48078b860fd2322c6a70c89201629484be9007061427b81e8900306140f2465d8d4e19723ffc2c304f607923fec49509791fee30187568ff3048c07b47f780e20d6431986a70cf91fd616d82ee8fe7128c27984e68fe3114423f47ef833613623f6c43908660db23f5c14b01091fa607382d08fcf16f426c858d05591f9633c87e380e2188c31d47e182ce0a823efc17305411f760bc82a08fb70f3c2c847d9885617823ebc19b05511f062de87c08fab05dc15047d38796169a3e8c17509751f3e00080710c2e1a9c319461b8002186c30c47cd82f212ea3e5c0010f930d643e3c6190d4619fa3e2c0010c46188232fc6310d4a197a3e1c36900291f060cd84d90b1a0aa23dfc19f0ab213623dec0b308a60b643ddc3df0b1e0aaa3dcc26705dd) (q (ReplayFast.packedGroup 6 0x1b242e282ba8fdb1bbc04ec0d3013a23f43f6842112d11fb648486b70fd924264918908921f0a540138029056124260a382fb057e1b6c36a87ec91fb034c04e87530e9a1fb622287ec9157011c0704445852a24ea04ec0d3013a1114455802700520a5415882bf0d5522ae13f85d9129e223614a883e90f31b340bb86e0888b034c2ec84450052009c14a82bb0b8a182a222c09d01a6176414a895112fe0bec15e897f087e0e3c1c6822d114a056c1c1890f12c22424222818c905700ec06b409d8bb2034c35a809c901f07e400a409d852a253c48782cf05a220fc4a881f9111a03ec07e80eb087e00541c38383088a085404e8022888b08c400c844481a72464069872110f223f20f1c0f705a1034e06981e311fa203c36586d70db620ac355892290571aac36a89850c0e260a407c6d301a723f40f188ab01a61cec2ec89270dda1cfc359882b0e7e1ce43f686b303fa24fc4c282270a2e14ec0b388b70e89034e2ec88ab124e23f40f180d30eea1ae4379880f105709dc13f8974901f1dd43b087ed0d7207f449f8421130a089c28b853b02ce17743bd87c98b0a12ea069c8ab11fa078c21080d31206181c36440d381a6203a22cc6070e050fe622c84570fed034e30380d308420fe413f82770bb2249c4ba40d38c0e1764493842101a61d943cc85cd0bba145c292878d121203f441540d38b6610cc2ec89270842260c17d848d09161214161898506060bf41b4801305fe1c2c3b885cd0bba14943b580d301fa0b4c0fb821b0ada06dc267885d09fa164c27740d38a56146c2e6876305fe176407f822d0462039c0fb8167010a111401680d3038e072c1f981930ae21d9c00085f508ae1f224c2c7ed03fa24fc11649838842145c2ee85870b9a0f543b883090fda14ec3d848ab91fa078c210874d0ea61ad43a786ef0fda05040fe893f130608bc28b853b0bba1d642c288aa93071ad43a6816701fe03ac442875912f30c2449b83d491fb078c48c88fd0e3e25e4367489b863a226a4bcc5d908862464390872d08420a3c39286b10e4e253c326898312f2094413c8281010a0eb4073847d0af20b44224854f0b3e18024c1c91908421c842ec8927051e1c9c17d82c312f325e4382464d8bb2182a311c3590c4619324c0c2c305f525fe0a1896092f320d415049658c02153c2b9495792ca01c241ac16b0002178448a86210ba2173c183883491fb078c4bb85d9129e110c47e89570d5609fc13b8085026a25d24abc251084217644938957005200ac36086b90d6624e41d686c308fa15e4224854f12f225ec36285570d9225f62e1860092f7128c2e384ee92f30094013840501b1255e2ec892704fe09dc4bd48fd92ee255c35585d90886243c4b0814300aa0bec4a980ff059210fc07588fd071a22940c1801492af25dc0f18957084225e416186c10bb2249c013802501b2101435786b90d760eb445f847d0222112430585c30c02153c2bc825b04de04ba4abc5d90886249c487895712a6015421f80ff070603ac2228035071a00540fc822c92f3176449382fa92ef1764308412f80e204bc4b2c6310d4a191a4b1c5c70fe5242607f823101d622121a1c9390eb1078e48c890912c60d0c36786cb03c61aac36d892384fe09dc0a3897483c71aac0a389650db6051c24582fb091a25dc17e82ff1246078c1a249778fda07f416982cf01fa20a40c1822686870d0c43c496b92d6178243cc87912d71734303873486870d0c30388bc8687203c210834312d3181c1fc4343868609dc13f85d9124e25244ba43438686203e303892d0e0513ee0cd855709b90d0e4a4834287f3240c3cc43438bb2249c24682fb05861214303834287e70fcc2ce83f886870d0c39c873f09f50d0e201832f08420a3c4b483a10e221e642e685dd0a4a1e34407802d01a625ac182834309e21e440cd893d038d25ae1d0892f07aa1e141df83f2901f100c41c880f016213c4156819b0f2125a621084fb12061dc227dc4030fda07f416982cf01fa039c0758829044e0064442802110720d141a680cd064e13ea328c6a70ca1259e2e3832707f1258e48c890912d61b3c2ec894f0886259c4b4813512c609dc355808492c7259c355896292d3259c2ec8443129e25a413b86ab12e925a64b3842105f60b244b1802500521acc40189390d85259e2ec8443028609fc02a896712d125ae2ec894f08862464484832f0842249c4b586b10e3e25dc4be897904f20b0c023808501ce182c16982d10b3e0a6c06b8901024a18024bec421065e0a044bcc9790e0925de48c85d9124e0bec161870508420cbc4bc496d83361f5c15681c7016625da4b5c5d91212249c4b5896d04f609dc197842112fa1acc4bc86ae92fb17644bdc94f088625d64ba808492f324e4147893d054125d607382d3042e03fa4b6c9090bb2253c4b5896d124e0cbc21082fb0c160b0c2f68975004e009401586b30d5e16cc147893901b21b0c20086bf125e0c1449e834709e21b140cd87d7055a071c0e180b30116096c4bbc2e7006618a4332497592121764493896b12ad25ce12d826f12e30b9c333c66700e118de34e863692df0a9c1f0493d927a178a4b6c383077925ae2ec8443124e09fc021805512d302941c1843f083203fa4b3c143008a259616482fa92c717644b0c443129e255c07d8135010a257e0fb82d2917b) (ReplayFast.packedGroup 6 0x216607a82d08ee30a54167476f806e02923b6c59f05a11dae24c85908ed3149438b4767810a1d9607382d28ec71ba40bb86fc8ec30a7416a44e989d2166c27640f581ea0d9a3a6c1f703f219f40424063803e018a39cc75303fa00243a981f903fa00443564723880221ca00ac6c100291c2e36387228dab1aac36a46f18d661c2a356c6b50de11aa635f86a88d4f1b1435346a58d5a1a92351c6c30d451a76364869c8d331abc34c46918d621a42341c6b90d051ade1d0885886db1af41b6466b8d7619aa17fc02b05fd0cb61d0832c86530e84194432b87420caa33ec6bd0cf90c961cc832486470e64191432187320c821b6c6b706d9004e009836c801300241b6401180220db200ac76900291c8e3b780148dab1b5400a470b8e720052378c74d00291aa63b380148d4f1db400a46a58de20052351c76b00291a763b880148d331c2c00a46918e460052341c761002919f63b280148cd71d8c00a436786ce005217fc2ff00290c06180801486bb0d7400a42fd85fa0052181c3030029198633586608cb719ac32d46438cd6190a315c66b0c550d66348835880e31a4403840018d3a000232bc6a30cad194e35186528c7f1a8c31f46778d4619da337c6a70cf917f635385fc8c731a9c34c46358d4e19ba318c6a50c61175e35485d686b31a0c1ac40718c7201c2318c63100e1187631a807080031874000486b8b7621aa44ec36712a522161368972905b0b044164873802e21ca40cc00911391ef62df87bc9013206440447bf8b7a1efa434c5c11215132627984c890c714f444f485985fe218a427c2951091157e1ce855e88bf0e6c22f445b8736116a22ec39b08b90ed61cb83b486330bf418c4049804a01221dec39f07790eee1cf83ba8197009c06540cd804e03320dcc029037115ae1d2856a836f00a40db41bd805206f2239c3a308e50f3618083cc862f0bf418b4569874a15a22b6c3a50ad912be18184ae88eb0e8c23a4471874611c2237c3a308dd0cb617f832c86530bfc19441bb805206ea195c2ff0655012e012804a906b092c480482f8746216231dc557093f125426c40d387f61e12050c0d301421b2a221c5c7064e1392050c0a10886034c050863b093d1f1e19388da8c771bb44c086e912060a3c37a82a110be05ac28d80010f8e18ea31bc63700e1151e00088690c79127e06980a10dda1bd4381828f0c0e0bec37d82c308561ba42a382a1106a24f2069c0d30db6127a407c5c50c011a162fb857504b61a1231dc4270c751a162fa8575023609bc333c66705c9127e24f809d052a213c084464f812215e230cc59b0b26133230bc1ad049d17f630b8000893f034c050809d093d13fe01b81e4893f0bec16486d511f2193a069c0a1013a034c24f84430e7d127e14785b3072a1d941cf83a30c321244303840307fe1e643ba87850b9a0f042fe859113021c4427f82e10212040c02d80eb002a07e424f822902ce2214468878c893f145c43b8427085e24e41d8849f00e113fe38883c1051e16cc2e6859109260e841d282a90fae17dc0c781930f22154c27484ff0962128231dc42f06b118663b283a3074a176430586010b3e042408182cf00b603ac40740d38142110c06943698aae17da069c0a1013a0bec16183690c0e034a2fec2e30556046447a40d38c32034c39c870b11e617f446b46198a2e20bc42f8770893f18ec31a866b0d461a1430c8359093e000249cc5730af6154c13787f68c9b07ec1144547885624e21b4c0a105f60b0c04e864d0bda0da4069830305fa0c0400982ff0ed21ce4385842b11e616cc14789390bfa1dac08180e7010a08cc0fb82cf0b32167c262893f065e13c40dd876d049e066c2ff82ad038602c413783fb12da1d9a1b4c8f3105e1da439c85b30e1610ac2ec835d06d2151c39c801305fa0c0c28b89270b0a0424081821f044a039c16780850b32167c265893f09e206ec3b6824f0336153c26c493f8ec213f41d6856708fa24b62248600924f10ac2ee485d8b320b3a2fec16702ee08a43b581f710ba02142cc87e886870c2419a40a18dde17f449380a106861ad43a9888c924f1bbc3f6c6b50bfa02743a687ed0211246625381648bfb17f4369483f8b1a12ea414c0c70569193e41788288c2700040bd86130d4a193a271c4e3057517f62fe83430dde0a5435a8753027a20fa2fec5fd0ddd20be48c810886871bbc1a186d2905308a411881f900b60054414867b81d60b421a1c7370e9a1d4c35a83430fda1d444918129109a0284099842b010a090c16980eb105e24e445f83ab0eb219ec4428517045d1fb610b87ec9247027408446958856240a310c18f0559128600084a10c4219ac34a43438d6a1d4c3a685fd109a04f4099842b010a07dc16980f901d6089c4428342908f07e416740d381a623cc423805b0436250a423c955020917f635a87530e9a027449185fd108d248e04e88f2908f034c423891980b6087c4a14847820a211c11340d38462015406945fd821217f43f6c05b1285034e1188229114a016c0fb81f903fa20a4042801506da039c05c83cb015d027648c80d3013a1c84210896b0fda0bdc2ec860b0b8a0a544a882b3059e10fc122815f06c208123f6c6cf0bb2249c221c2bf05f5027604e84430fd924262e580c9056911661c6838f0459110e49685d908b2110a47ec0270052))) (q (ReplayFast.packedGroup 6 0xc1419a42af8b4a0abc1fd432980560ca2575c90901092ba614a892a95cf114452e4ae58b4a0fc2571c52910d92ace2ab8ab295c30c142654adf875e04b42414add81d6041a56dc49511992b66058891095af14a456ac17910d92b4e0138029056d2b460f3801903d92b3e13e8037159b060c0f74681852e1a02500ca0107c12b2e01f8313068d2b260b7861a958f14b442f40cb814e032a562c03f1587061c0f74385870a0ef2560c75504ce1caa55fc75b04ce1cc255ec75904ce1cba55dc29705321ab231dc5b50c75031614c8085018a0ad255cc04503dd032e09080ca956f0a5c17f4ab58946061c0bf82ff09d525ae37b896a95670c7c2db845109ae16142fa44ed8b8e13d419384ec95631c7c0b987068a3f173c28f85de94ef05e453b4aaf90e60a82556c3ad08f927fe24b89fe85730b0c1408279010a02fc15c453382f214cc555c2a10b12177a3e8c5c90fa1208e1608822955308dc241847f0126046c30e46578cae1872553c2b70b4a201a552c2a10b1a12f2551c1710c352a862518a9f8b52131254ec143153902e605c80d6953b04d40424a9b820603fc1c780649533128c44c8a1308852a5e00f838b0631022e045808d0af529e653c85de952b0c7c30d815309b52a4e046808909012a4650083dc8a47173c29185de927f05c4150468d84e214ac49f445d8d1a1172547c19703261f3a4c2c32713092a361df83d495170b6c2dc8814951314ac3fb4425884a17442f04a878bc2177c1bd84250cfd2a1617782f514660b5c09687f6950709ac540c12d05e929fe09280cc94fb00b40704a7b88a6112c3fb4a798b0a12e253bc83f054129d60bb84be94e709b4538c177038529b628d8a6c94df097449f87f714db173c2ef4a6b8ab6154c3fb4a69875a210a533c18f09b92996183833494c715642bc4a61863e0cea463c5b50aae231a52fc2970b9206cc15d4a5d875a120252dc4790af129661b4858509ad295e17985fb106604ac096855b0aa617543fb899513060dec23e4a5582e6072a529c31f09b9290e52184c4949b174c5264a5187820f724d9c5191365293e2ab83690bf6174c4c64a4d8baa1fda525c0b107e529262c584d6948f17542fa49838766260a522c42308521f2a521c0210631290618f84d6947f0eb42bc4a3d8a5215d251dc587142928e61c384ce946f06040c487c2946b128c2754a3385b204ac1784a31855a0aa40008117145f190405b4a2d8b2e0fc2515c675064128a61248a28908f0a6c423467b853a19ea513c5b9144d28a60af8204944f0a3c16d82aa944b0a5415a4a23864219dc33f47e589b2135c0cc87e50641288605480cc82c3167c2d184e509de13d40b081b6910316242fb47d1857e0acc15a81b51101148629087d0943f080c0b24a1d852e0a6417e4a1b852617f250cc45108f9285e0cd81c8942b16dc22885f4934b16dc1ee89a50be9284e12681b6942312e42c583d4941f109c2f04a0d818e0f244104a0b8a0e1642504c59709891f4624b87d0940f043408c847e940b08fc11c81c29407125c25c4a018b16136a4ffc67f0932186a12cc25905ba0bba4fec05b021127ee0b585fc93f30f0c1ea49f784a215d24fac1530b2127ce217852b0bb927c61cb839b08f927be1cb839d0ae505b624c816c86fb128c27884c6841f1e2c3fb416982d2064c0e1420d841e08341be804e93db016c01149eb839605440e449e9834607224f3c167039526de4d689b713cb149c33749e38f2a004c00480110e15278618284cc93bf16c442b49dd84c609b439049db85c60b84319416d82da12ea4ecc26d05e9275e1d98578932b15ec4ca83b30c65275613682ee93a7108c23f49d18c0a18243d547fb8ff61d7a4e7c397073a15e24e6c69f0abd272e18083030b4d27261cb839b0901271e3cb86050ea127161d5842908f9270e2fe86549337171c278899a938315044dfc5a90bd5104e1e18423089a104a4dec10f022217e24ddc39d073617d24cac57b0aea0eac4ca49b98ab617da4dbc9ad097e0c2c33749b58682131a4d8c711136126ce293867e9363002400980110d3126be2ab85b50be926b628c8497097526ae2a985190ae926a618784f10989269e29c85ea842707c410949898ea626224b5c00912d525760b9895c934b0c742a784e493470b7416f861c9343142c2b5499f8e7e004c00480110de1267627284eb049a15b24cdc32709462264272824d0ada06dc2858159098d266618484bc932f108c21488e687530ebc1d4898c932b154c3374993894615ec2bc85170a9e1314272830513230c7419a48338b6e20ca1b4c5b506d1263e30e86770645263622684550fed237646e83fa92ff00244bf498b84de072a4c4c0130022002435649878a5222da4c2c3f307ee17fc2d084e493070eac3fb498188920c741f9497f8022004c34849758b420fc24b9c5170af525b612f82ee92d7004c00886a492d3112423f496187321f94192495584ce15ea4a9c4cb098e0e2418c494f8b82158427249438242029c066493f84ba146c3fb41d5831e0ab405880d903aa036a49ec5610952145249cc66b0f9d242e14a81f902fa069c0b2859b0565240615f88f905f609dc46580bf056123e613d898085630a5415882b50b920b3c0fc81b891eb0a7449d801091b712942d348d1853a0a6c1b3489f81de223a439c2910c35) (q (ReplayFast.packedGroup 6 0x18c0df86bd0106020403c828910be145c292852d0f1a1ca45b48b6285630e941d1880f0f320a540318b4d05462d2c07586db0bb206fc1ca808300f20bac09f82bf05f6182c128828508ee0ac4061878516ce1e442ab8369135e1a142bc811b08ae14ac28d83590c2a19a434382e500d208f452983b496cf1724159818f0366072433e802d00b60384245810896b30e8c1d2880f12fa250a5a5c3a3074a16b42d98b4b0f31238e03183a3074a05cc42f8799101e235c39f48dd87420e8c1d288dc80c71e545ac88e30e52270421080630ea618243c48b670e7e18143cc828f0b662e0c3c8819b0fae155c17182e109b216142c5849b135e11344c188430af22cb41bc83d497071e545ac88e30e52270421085410b52018c3a986090f122d9c1d286050f3206fc1d0808317061dd41d6847d08a21e144bd8847036d2e0e041837d09e206040db84e891c71e545ac85a900c61d4c304878916ce1cfc1d286050f320e8413181730386063c0cd879112f613a43c284f108a21dd41d6847d0af610844714b5996ce2d6439f4b8182d215ec0e588f1075a0ecc312803296bb0e841d18b5c96cf018c3a981bf06c6020c040807906ca0a5416882cf16ce0a14102800f01ee2dfc36d4af185662bc44084b7f857e04fc17d4b6780c61d4c3ca86050f3216b40df80830c121e2436d82bf056202c4061878510b7114442b40638f2a018c4ea885b0e7d2d561d083a502c6057c277474d8d7a020403c843b028219ec4fe874c90b70d941b1835b0fea1e6442d847704da0e841d282f516aa0224048896b039215e42bd843b031e155c28b87910bd617242ca84ee96ab0b7c16e8a57872a255a32bc6570345216e13682ef0fea1e643c4826d072a0bd409689a3162a2d9a3fac3a3074a203a031c79500c61e243fa86030f311fd613687f480c716cc147826d072a018c3cc82db16aa295c3c240638f2a216c3c685a900f206fc04182eb051209b45b8859b0b3e17043c8819b0386059c0b987290a820b442f58231099a03f4031485b84da05dc449879110b62d243cc485b84da2394538839505b60bcc42d812b151d2df62c389ae96f72c5433f4b798932055a5bbc3a101060e942d1829b036e13ba5bac15f036d0f8e05883e296e710ac4834b7187460e943004b6f81760ada5b6c58509b12dae06182ba9167172c4594b698312060433e4b67872a2abc4d14b658b1e0a825b1c2290462016c3a64a8184ca2a025b0c873127e186a5afc12d0fc52d7606183fa9647060c5914b5b8d7a020403c867d0e9a05f41144b59928e1e321ecc3d909b52d5e0b981c296ab0e841d183a50fae0aa41558791031e02c446e4b53846a071a5a8c2bf0b96030c5124b4f82ee22525a6c3a3074a173440787989697203c39f4b4987460e942e0860091bb171c46e4b47887a10d40094afb8ea61e445a28847168e18143cc86091692164c2cd835b000e05fc5a5851715f6133427b831896931ca456b878c968b1d4c14d86050f322d143c684a702fe16a42d383bf168e2d34210843b0f120f5418284cd0a2e2d225a6c5a90c0a1e642f585170c122d2e3c48b4982fe155c14d85750ae609441d6877509ee0b3c0af81e6968f0b0c36d4b45908e2b5c3944b43831e2bca5a0c42b0bc52c260cd8b08967f05dc3d64b3d8b1a15fc1544b3b91e2189259cc9470e6d151e2a380b491f706a447d4b37845a089c28b816709752cd60c08b31045d2cce1368714966314ec2a1801291bf00bc46f4b2f8a8217aa596c26f04b62632595c65503452ca628b885e964f03bc0824b2581ce040a591c05b04612c862fc82410be92c7e0fb8226963b03bc1684b1b828601440844b198b320b42499c3c912652c5e3d882db0e8910b621685e2962b05ac30d4b138c5619e2588c2bf0569255e4ab813091f70a6c255817d11f52a5614785bd03360ab2504c0ef083d26a62d08a0890e30b0c02080d690b316f454a454d8b9621c22a4c00b10b112b625689a889d30e841d284e8851715241b0854c85070a0c03b828a94af114452b468593761a12537c27114dd2aa64e48aa887530e6c1d44a6b873a29aa4c1c397130529ee1cd8a7a8f7716fc3dd43f987360fe24c6c39b13190f862dd83e095f3061c57c4a238736288a062c00b018926162e0898492171bd43fb48878582242a40cc887103121c62008870956b13cc55a4acb84b6298a54cc4f11531283e2e88a0e8c9b14ec32644ff84fa13fa157c59f055d2b1627b8aca943f13dc56249d18b8a24aa45cc5cb117126a614d8a1e8827175420949a7894626a24bfc5a9134d1fee4e887fa929f12a44a7438b8e5225fa031c38b00c51ade01586b6865b00ac196432b80560caa326c1810c992c3e084810300b603ac34e44a18bb616440a988d90a0a1282586c5e3122a145c182861896031e640048b009617057c0dc4b0984da070a583c49513312c160fe82d496070eb419a4b018f32004c008869c800b014c00280210032085410e82d1014a0e4c07d80f695ff0fbc1f4834490b30a74007800510b12bf618f83e094930244047857687c329241f04afb8b36164c2634af989ee0c4c5658385099d2bde0d785c914692ae61408ab895eb15041184af3852a0aca27fc18309fd2bc62e580ca944711442268a22910f13dc4434aef89ea139a43ac4f710e928d62798a3495db) (ReplayFast.packedGroup 6 0x195a428c0130d0520f614a85a6905b1f543ce480d8f5610ec38147f589460614265478d82ce1e323f5c18f10211f46182833c8f3324944ae87048f2b112452e4791853a00523c6c517098d1e2655482f0801f003c5a34785801e20323bac00f16611d9e0078b348573003c15c40c5801e03123a9c00f15d51d360078a9c8e7f003c3e84009801e0022008c00f00211ca600788f48def003c46546db801e20f235ec00f0ecd004e00780128d0f003c480467d801e20b2334c00f10a113a600787ea8943003c4464085801e0212203c06108b204221d2c543074900e601c8311076e0d321d2c189062a133a1d1c00f12a20044004836d13950e8655a8896813f027c05181ec873f0f1c5044395816228921b9c31305f90d962be888886c71e742a0872a814f11fc1b98480801f2d2c00740798076008a031c31f1605003e007875300c601e43c280a706c61e6416d873f06b61b6a1b1c3a3074a25f21adc5cb052a22ba053c0790f0a003c3a983a3074a1ee439482ef05e209c412e80a70e7e203c2e5835b0f1a0d8c36d86f716ba0d94546435b8ea61ee4394835b0ded029e007875305de0974138868711ad01e60078753078201e437b80a707aa1ee43948365880e1e5421089c10f1a018c17782f104a204a4334810900b619f45ad88fb0a2e22ec3c840a78dee1b6c007875307460e941e982ef05e2099c138825d0e520d8c3c6835b101e1cfc14780a686c70c1436d806307420e541cf83090eea011c1a284030f1204ac319861d0bfa21cc49f435b880e1e544e0843b0c1d029e182800f0ea6101c3ca8063072a0aac05980a70f1a06144e085410876133c264878909ee1e443ba8adf10d5029e15580b301620c1403183a1072a0e7c1848775008e0d1c41c84f50f121e44435812d04e20bca040c08d0af101e620386f70cf6003c3a98795072a0e8c1d280790f321fd4300873f0c06170416b82d90f121e4404188d70c6602042fe4083825a09c417a408180c60e841cf814f02a212740b8867d09b61e3418f8ac50ee901e636d840706b6003c3a98795010601e41b282db0e7e0a54167808105ea04a405387890e9a10ec1028109000e0192053c2df05b60e54228812d13be268c31f80b48103101c16d873f052a0b3c16f86db0f2a0e5413382710e52268c3a6863f0f1202d442d400f8db602043cc80a7080e1e5403182c3001e172c2e487850f2218242ab878908a228542c2858709b20f7c157c18f03c302c44084081880e18143ca400f814e018c161859f05d6101c3ca8363010602041b282cf05a21af45148205001e03dc304813f15f60bec27484f50b8e0784066840501bd029e0418365055e12845b887990db6029c46e82d105a60a6c35e820491bb018c161836301022374167829b053a03dc33e813f10552376203879500c6020c1b288dd0f0a248c27484f516aa1dd410288f90c1204a457387889247101c3ca82eb00c60d8c041808106ca1af4102800f15f603da35ec6bd00c52376203879505d6018c1d08363010602041b283a307f623741e4879101ee2d1409f88f90409029e03182c3080e1e541758363010602041b289231286029c07b8609027e1e2447c82fb04a22884167820516aa2bea510c3a107460e942d185a509de0fc43c884010aae28fc3ba492380c60e84041808106ca0e8c16882d30b4a0a6c51083f1040a034447c49178f8a19e247bc13f11f1128615786db00c60d942508a290d7b23e409f86f68943018c16183a106c6020c04083a505a60b3c2d1829b053a06f407b84e5027e245a157c7f50f32018c15e84a10f22155c35e818f09b216144d786db080e1e543fa8799055e1e1422886090f110abe1d083a301860abc58846bd80c60af457944a180c60e841d281af0566168c27744078d7a1e645b884070d7a1e64250875300c602042e285c30db60b0c37b813f0cf6033406d44078d7a1e64250875311ee2dc42e18607080d23de35e879911ee2d243c848f791ee1e3429288d50eea100c5a0878891ef23dc3c4842b0d7a1e6403183a3074a2dc4407859b0b26170c39f8785080a251449784f715c123de35e87990942181c3a946bd89421d4c2ec85ed0c161b6c0a686bc91c7074417d46bd8b9a12843a980630d7a177c29687290e2309ec050406380c61c42401c31f07b9128625082eb0bb21832334c12906c60d941ad842111ee25aa250c3a50746203c39f84a104ce1ca412e827104a20a3c1ca866911ae1a1c16c8b710c6618742e085c30f0a200c15681510bf9200e3c8873f00c61c4404182a710b217f436d8775029e05c402381bd10061e32343c39505e221fc40a810d0d0b05443e74669874a0e8c40785b30e7d10b6295842c89430a3c17585d9072a0bbc17a82d705b22dc42d585c30c221e1423b88d702ce295c048857b0a5614943c683c1161a109c25042b18a56178a069c05b020d018e334873f051e018c334873f0b660ac40df83a107460b443b685a516ee2dc43c887990336155c2e682ad0bea137405883db01a519a644782b185620d8c1ad836512d50ac634387290562018c07586db0bb206fc34287530cd20b1413682f50f3204a45ac884701b6184433e848b13f91a1634386850e511a1e031852d11c51a1607586db0d0a211c33e4685827e0bac031805b12450ac607583a3074a203c3cc82b10cd3)))) (q (q (ReplayFast.packedGroup 6 0x59c18283d3099a11f428b844912c900e620080388f9b03242bfc5b103661c4c0d782c1117a15fc2d58ae1121e0acc34080bb017e168c2cc86a9169a2b4427f879d0e5614a43e640c9917a032430286d2905b14a43eac179116d03260d986cd035e1b7c2d886dd117a16b42c185ab0faa1b8404182a102ce05e40b886cf11e2189401880c90dae0c2446940c9835e0c9c27684f50ace13ac2d184ab11fa0aec06380c90daa021401f827d03d11f5625184f30b52226441286d70d9e0eb4133899286c70cd419e8325162600c20d9c1b3117a181c1b185b3111a1f540d982bf121e20b406188111722063c06b802d11520722416c5b106c61e845aa879a8fab0d8c3bac6e516aa1b7a02bc43d00ae04222c0c00900262da21b1c8bd0c0a06ce45e857d03660d8c2c083ff0db2180c5b886e48b0316043ab877516aa1d723bac58106c606cc36984010e9e1dd44c287588eeb16041b181b30da610043a787570b6216bc2c184a30b520a843ef89fb02ce1c8433a83ad0a820c9457684cc8b030d8c0d981bf0b021dd441687d508022d5455b47758b0215f43ba878716e21ea23bac1b30b021dd41b184010b6616b413689d9025604b44ea8b55139e1dfc403caeb0482222a3bac1bf05962e1a2c0c363036616cc2c087d5100e10043ba482d8dbe1e9420089850ef1201e2c081bf0b5a160c3ea82a102ee257444b8295088a211c168867b11fa2e7435147d5837e2e4a2c0c4a306c606cc3ea84010b060a840b581670fbe16a42d885af13b2275408785810e5a1de44fd85410cea1924266832502620c1442a458184da273c2d48083105a0eb45758581100d20b647885fd0c4a18cc019823d0391201e2668241060a258419a47d58b5206cc2c182a10fbe059c367854106fa10223bac745130a1cea1b1c1b30b6216bc3aa86dd06c611dc2018b890eed0d8e2d8858306c620b20d9c8bd0b6616c42d58b8f03661dd43aa88070e6d1dd65c785b30b062e6c3ba87d516562e823bac5ab0b6622f45c78b9b03662e840df85b10b5e15f45d182c50e9221ac558816b0eea1cec376814101c21f142f0802d0cf20f4c19283388eeb0c9c54c89a908c21dd24d4c465064e13c423083f1129e26a4187899e974716ac45e8ba1100f119406184e3900e0fcc2d284e2974316c43d085b10afa1e0c5b8c86b02d6186c5b84b9b836623ae30188bc911b23ac3a141b3911a06cc5c785b30b062e6c3ea4b9f859e0b440fb80e701092e6e06181bf0b5a160c15087df02ee1d8c3978295108e23f433d8b9b0d451f563ea8744911b06cc4464b9d955203bc44dc43d001106ce2be81b30eae226c3ec875c91370d8c0d98757117a2e3c2d9873700721d3c2d98737018616a41d685810bd6108445f847d0252112406c83f3005a226a2c0c5170a8227742bd41b38b6606cc3a1858111d72d543a44581894606fc2d985810b0616a41508167156215044e084cd084223aa0d9c36316562e3a01cc0c3064e153450684f11132259c4a783c7005206d40d9846d0602021401c80089657030c2d985af04da276409480d9005a27544fd89eb039208f45954b9b89422e6601a8b97827a03621b1c5b10eaa1e6c1b18b550f410d8e2d485b10f0612c42d985ad0b062764095812d13aa0a843ef888b02ce0d8c120837d15d61dda5cac3a706692e3e0df8b8f172721e44354b8f837e0b2c5c386d2971327644ea89fb021e19d4324832502620244017833a970f16cc36885b10dba16b42d5826d0d960a5451288fd05662424063818f036a06cc0e181c9010a1b540b38173005a0144367844505a203bc0048315004522f62d885ad117a1b9c3d180c3171222f42d686e70d9216c43d180c3170e2e3c5c8c2bf133206d44084b8f970e04a42d689d90ebd2e1e2d686e70b621e8c45e80c30b562e1c15f8a2492030a644804b8d813a1eda5c5c0c315c12e26570871c970f16b437385b10f4622f40618ae10e3a2e1c1ff860e970f16b43af826d170e1ec42d686e70b621e8c45e80c301b200b44724b878b5a160c307860d08ee1f7c39a880d13810ae60d782b8970b06bc15c81ec97070c64030838702112dde1c3843e9333052409c8084930b05dc4cc48258b520614412437389e610041938047113226141a481a9017a0dca5b8c5e1084e2d125b4c0110da92d9e06d80e1018201040424b6385ae09741774b5d827a02125adc0090022004c351493d83fa24f25acc72d0a7a22ea5aac57d0fb12d360d782c115a602142d18b4b8ace1ada19fc4cd067e131a5a4c04310712d1e2a084cc968b15f453689f30cfd188e311813095a72b4c33e4827834e209a59ac18700a2008a4fdc58313f60a82598c03501c12c360218084956f2adc38d4afb88e21802575c26d147d2b9e3a283650e912b8616081af10212b462798818933315fc4cc4ab78afe1ebc3bf817713312aa647984a08d6f13bc35b84e692eb0ff427a832712ea13aa54ec561095213ba4c0c0b11301295e29c84cc94a716bc2d8879e8f1b15f42c182a10f1a177a510c5a3035e13ac56888f492fb03bc45d493f852a0aea491c1af11ea28d2480c3c90b4d23d614c8ab691bb0c9419a48cb8012004400986a8917700440048013002922be07386f70141225e3b182a0911b16c42c1882c911300240c5486b8b060a8242dc011002600243534657847a) (q (ReplayFast.packedGroup 6 0x155c4e181a284b30a5417586d90d961b3416582d1121e2bc407382cf049202140438258876b15d42bc8375076913a6160884f09d1289e51382f117be235a4d1cbd308ee155c2fd82ef05e20444138825d12ad116e2fd8a590b12175415583db08b517c64d185570b0a17c426c82af1655268e2ab83c105be0b745e9847717d609c44d188730c3612742c84beb97d60bd25cfc599173d2ee63718bb90dc12c962e482b290d72c944354bed8bda0bac3064beb96ba15e25f4c53f07152146008800910a12f9e2a2899e97cb00d40524be38222255a4f4c9eb13d12f860758103086610e45ca4bdf821a205212cc26d04b2275417a82df12ad2f7601e80e097b701040704bd9812204c2274c40309d2036c07080bf11052f5e1e0880283c728a41b581e297ab05d457148c18b9223020e2c03303892f4e2f682eb0c1d2f4610f82d286230c441c94bcb887a2f2a1cfc435073d2f3e07788d105a12f3611e84d8979714fc2f5468b8c561a2a5e4c43d086a26225e3c02d03d11b0642386c111762e54431805b0f852f1629e81fd04512c9e21a8b26978710a41d58482978310f421a8580977f10f45dec5450bd51d8642385eb0a8a14f42c080ef020a016c10f87610da92eee42389c1172610f421a8b950da92ee62e481af0fe521ae435810900b61b525dbc02f151d2ed6023831100452a060b78a80902b0bbc1788815011e08d43424a598aae296252bc4a514ad2a9e2798aa6976700c419e40d381de10d40694bb18126120a5d7c39d073617ea5d6c18303d12e9e0c38ba6975702145d4c275163d2a062fe8a810c652e9e0bf86f0974b21cc5d1c16f05412a4618f8a90974311445564b9d871625fc3974b9b8626133a5a2c55716892e5e1e080b68fa70a743e94b95853a03ac58280109727270421a843d00b6062443180089497066c26e87e7063a292a5c8c19b093d2e3e1478177126e0f542c8830b13fd2e2e1e98b8993fe12f25c3c2350472220644082a896fb08fc154499b8b52266a4f6c03d13d92b962cf8ae496bf04ac5af4b77863a2c0a3bac29d0ee92dc658a8aae8eeb02f43ba4b69922e0c8a509c30b125e0dec25f485581de21520acc4eb09ca05645094b5d8122255a558c08f15610ea61d483348367016c0d94b5580b6042407f802308322dda5a6c72f06121c925a4c5910bde13623bac3c90ee927b6189818913d92d1626c8585135d2cae5be83de904706bc2e484f3156a208a1cac451072a277a589c047058213dc41383490626206c50e80bb05692c3605d80dc87c70c7c1f147eb894a14521f1c3e30fd5259625489649617045c1ef4ae7952607224aec41d079923f607388fc84c309844ae4ab788a20f7a558c09309011f3614a87cc93a711344e948b98b4a23d445c4aa78b52132a52fc15109b5291656b87b0941b05f40f289fb84ea09f404249a9830627b24c9c1ab03c91fae1ee858b0fd6136a4c7c03b130a035c0998084930b010409e80d692eb04cc5ae4813921e204c042496d852a0b3c159896784922c2a4b2c1fd0a29257654981ca929729342c84923942a134c2c848fd826603fa44dc435113523ae12f896d02e6231412c82df039622f60448956916310f458047cd82be1f32454c6ff112f0c7c379488d80061a62441c025161921ae00580eb129602120afc2bb02be0b3a42ac43502051f3615d82cf049206e23c6c45113bd16ae05889de8aff0a443e5457d88fe029c211866e89c7114452843658732263a19fc43d00ba042219cc17706570c2425e8979092e126452243178fd202120d9c109004610f418b40c9819216bc0d987a7116216ac3718a5307fe16cc3a380c308ca0fcc015832b0c061ecc1fa85970b4a168437f8b490cfa180415d824d06ca15ac0dc87ad0a16056419f41b38b5e03240d988b10afa181419c41b38192294c2d785b30e8e1b8c06185ab03660b0451241b3819216bc0d9875a86731f643d941b3819216bc38c826d14a616cc3a386e3018616b42d586ff052a24fc47e818f038605cc3988847094201dc0dc40c98b660ce445e80c90366180c57341b38b660ce42d588bd129a1b440d987070f9a1cec06483ff08ca1acc2be84a309e621a427486030e921e342cb85e107e210841e9831d172a124219cc0c9117a16ac27181af0afe119419c80c305820ffc553433986721b8442a83650dc9215647580c8867316ac27181af019215fc45e846512ea1b5c36c81b30afa28d418e86030dca17841e98427067221545a286290061138e06481b3117a16c42d586cd0e26030c23283ff09c51dd607580ae819316cc3ba80c911191dd6435857f171603243ba486b819206cc2be871b0fb21c522c1c33910aa00c22bfc5b10afe1b72064c5b3019222f42c186050e6d160e06485b30e8616cc2d588bd129a1b440d987070f9a1cec2d885af0b0621ac3a247cd88020c9c02384f50f8e253c1a58381133e11a44414583894613cc2d488250e3e099c2c1873b075a264a2c1c6b306e5032645e8605019106d62cc85a3035e2b4449140c981921f3406181b30b6216bc57087090e2a160c38b81b50e1a21ae1d6808306120d8a0dac0c314be2b840d988bd0b5a16ac200854d141a259c2d2869908da23f415d803d036a02145cb86e88b0706cc45e80c315c216c42d785830b56128c2d480390e1a0eb404182a106c6) (ReplayFast.packedGroup 6 0x28325f8c7590e4205d43844b4b835a2d2a5f7c5c102b12fae08c887e97c7052c4cc860e919b16c44664bdf803a03fa414c29910512f5e0c2893e8457060c1154bcb82fe079a15bc5c5052a270c4bf8b1d0cf60ada5c5c42908462e2a5dcc43908660db25d7c3bf0b4d2e9611a82ee972f1d242d487448fab1cb43bc87d50f492e461d98482971f15e4240892d8a9e24b25c2cbbf16f1092e288824b0ad52de61b68011056d2dd60ba81c296bb1c0421c87a88457014c115439f88d20e7a560c123083611c255ec39b13f52a2e50787ca94871e0c3fb49fb873229443c149e58b6229424d5c54f101d1fe62e2880f10c21fe229ac42f0a69268e2888a288a6b14d42f145318a62178a4b2c1f316f10ac621782b0834b26ec2e6879282cb06940b2495d916e1dfa4a5c05b045d220600189fb164520e652184c68fd30c544b54761908e1c7a349c6ed06b61be232dc203059d19665d2861a8c93002c00186d48c471cc44238b950d4d17e638f8847172a1bc22f8c019031513b624d84d6895f155c26b402180420bf222dc03102e22cea218c295088a2c742c043378cb61a820b1c51302c612ba16fc0ad12b90ade00480131395096633d86a6836716b45f682df17a610ec32c8141056e0964311847705d62ebc3dc85f104e20974147887f151602c40c78337086219ec42389c103661a8c22d8119016617e42fd86a90b0a153c2ab857109721a9c18484ed0d0510c60c7887f0862046405985f90bf61cac2c2854f0aae15c439885c709da1fcc5a684b9157910c643f828f175e116c42a8b9c866f1c1433d884713fa1a620d9c1410076060c41c81b285bf0adc5e98bed04b2188c37487b9151621fc14786eb08ee0b7c128827104ba0cdc44686fd086e10c40c28bc512d50cde0c786e90dea116c08c80b30bf217ec37c85850a9e155c2b886ff097213b418486f285bf0adc5e98bed04b2188c37487b91516063c37586f508ee0bcc27482df0dfe0b7437e89ab0c9211dc16f86ff05ba1bf427486f50fd22cd445e85170af2153c19b85eb086e10c44b2896a866f16542c984ef0d6e0c7419386f306120cda32cc6cb0c461b3415b8bd317da096423b88810d9e2eec370828f10fe2a2c0c7876104e2097432c8119016617e42fd86dd0b0a153c2ab85710dc612e427683090dad196636c845b80e21f8c31b86590d26190422d8b97034205440aa80b71426252a3b0c2b717a62fb412c86230d9622043678bbb0dc21b34545818f08761b6423b82f3135604a427482df0ec21b8c2ca859313461926034855b026217dc2ba86490baa27924d1c6d9166a22f42bc854f09ce13bc27a831d06761b5a440c2590f711fa62748b350af50ade5e98bed04b20adc37686d1028210ec3dc87e90e3d188e13685f184b20bba274c10d137a162415541158ab6065c4404113822a044c42982aa8427145c109445b8aae116c1b442dd89e60b7216fcbaf0aae0da42bc85750bf6174c2ea83750122044431142b797da09643dc8bd305be17c414a82c108ee2ebc4d184e9087620dc15b884f158217240d78af295831b144798084856f0bbc12e827105e20b0417587310b9206bc33e8957056e043406189df1581268e12c8baf134519f617882ef011e2f8a16fcbed04b219f416f4a4b81922e3a002c35f000916f62de8a4a968b17245a24ad38b7a2e42512c5c515a51f1e27a87c6939316a4512400580ea00122bec9c90af92a462dd8a90968b0af45c24b35872e2d72597c5b5168929662da8a5882bf0a5c0af4afd8b762bf2587c847161d263e001898e89c716dc2714a0d801a2832569c2c115a50ae62e482b89443167c5104adb806e2cd23e3c4010f8d2b462518ad091c303244704aa789462a9a54ec5bb17ad295e2dd8ada836b167c0da483d8b8a20f23fac4f30fe9289621a8b2e90e30524438487f819221fa49fc5a914ad23ae2e2893e91531714512486b8b822a7239ec24916e919f63dc867c8be32fb412c8bd3175e11dc17782f104da099c138825d0dd21c144ab843b138226f408887170b1216142e985d50bf60a842b881710c3612e4185867e85bf2f4c23b86d90d961b3421d826d05e604a447586cf109e211c43542dd8946209212ccbed17a611dc2f682db05ba0b7c12c86d10e7a1bb421d81410fd217c438f47e98cf6211c4fe86f08be3099c17a8b5d0af6145c29485eb0b522c5a12cc2590be22fb2274c29505822304487835b17961bac37f86f9111a231c27488a88cfb0a5436586cf0cf62c7442384450daa160400181830a8a2f7c25045f1852a0b7c16e8bd308ee1fa4160835b121e230433e826717962ee4554872705d62b042f88abe97731bd437f85f10df119f614a84770fd20b04460890f139e0bd44ab8b5d010e15e42bd867d0aae145c2c986ff087617aa3f4c2950d9619ec58e87e917721b3c4278847088a1b542c08003030615140428bdf84fa22925dcc6d904ce0bd45ae85790af6153c2ab852917712f2e21d843708621bac222896a973b2e7439789c38b522f2a446c6fd13821baa12ccbd317da0b7c16e82db08ee096414a847713861ba421d82d101d603bc44682670e0a211c22286991362000c3348bbe911b1ba414a82d101d61c3c17a895716ba021c2bd85170bd616a438b85290e0a1284423888c938709b44e782f516ba22f42bc89eb0392))) (q (q (ReplayFast.packedGroup 6 0x9645c989ed0f661df44bb88068093065c1758049013a1eca024c5130f5a0d8c38c883f0e8e0a3c3ef82a10e62059c2a0866905ee0122334c2310f9e1bfa024c5130f5a0d8c38c883f0e8e0a3c3ef87310c0a1ed42a082a102d6059c37186c50cd20bec37b827f119e036c06b885b0f3e100427e80490036133a42dc1970842032442d48cf832e108406480c10f3e216e5d0845116d120fe06483630e321b8c15f883f0e62098c3ef817303860a342c7818f16a220445fc879f01622adc3da483f8d8a188a40ec2bf05f6094437b80bf01ae233c4084669827e1bfa311c687109e2662289c3630e321b8c36289470d0a1d1c398884f0a262664343451386c61c644a387470cd21ecc37184770eb6144c3074363832e24c43d983630f5a1bfc3428435087a1cc442d853d0c4607f454889408d0b1f740bc8529107d0d8e49887b30b52065c21086ff086a10f442d8539094a0d8c3be84f710ea131c182816716ca0f521b1c19712621ecc21086ff086a10f442d84a50a7216a40df832f075a22fc41c8363060a24fc0ed868486c70cf4497808906c51a1649887b3032e1bfc21a843d10b614e42d484a510721b8c23b8167030a077446b8685103a1d1a498c197084224c4482873084b3211c12c49778efa065c210878f117e1784096812b0ba2173c5b18a890bc524c6498847712ed24c6371893113ae059c0c28bf70f59275e13d86c5045207dc4cc88f8926324c40cb49558312133249ac3b304de15ea494c6690f591f3e4238bce8cd314942588719167e22521c2c13f0586011c20080e0832f0e143d688c50f661bfc0cb84770bda183c3c786c50dc604fc081810901c6104c3e7893717160f5418589ff0976145c29485eb0cd21cc23e7c7ad02f21cc402d80610f9d23162158934832f1ed430283850eb6065c37187ad125223120cbc6e30f6a1eb423b878f0e32144c1368b3f067223945388747135a064c0cb85fd0c4e1a6c019855f13ad24a66028a76918b1bfc36287311522211c0848add12ea1a9c0c18ba8915f187460887f6900306145a346858eb61df41d684770f1e1cc455f87b912aa23242bc82410a3a2d7c30786a10bda157a068c99901a223a232bc26d0f1e23143dc81730fbe020c09588d703860a4432b438588ee1bfc1c287190d0a1d6c5e986e30f6a20043d9851313821d1c490873090031b8c136878f0d8a2dcc546873115521d1a342c3850e321bfc34287b312fe270c42d8855027e1b8a342c2eb0d8a2dcc39886e3027e22bc08143858dc61bfc3c786c512521d6c1c2874711ae28cc5b18a8102ce1cc44798a9111fa2eaa1c2c9290dfe11dc30788bd070a1714160803b0d021a9a1c2c2c108ee183c3ad86c5070a04a44ba82f5035609444008abe870b11dc3c780d701c202c43428747117a030c20284f7070a209c35346858106032414788d714662d8c34282ac92531bfc362813f058624a406b812182060bec090878492531bfc09f803b0082042449487b313862704032492985d61e3c36287110a6a1cc240ec81d027e1b1406b80e1017e10143c284f71251207636285cb018621c440e88e91332031406b803b0d4d304e02382c303dd304655189ac88f711ec2bc4bf394d62fcc2ba4c058a2e14a42f585a90f592f2e1208578923f100448f473985361ce44474929979607bc0c389290d4d2b0e01d8ac29797069c5e54bcf80b6096257dc74d12be07dc07c822c95f32a041504a918e621b1402d8061179e188a315c62b0d412a3653682b1141e2a1208ac2e10229261600c80a49297098c0e145138b8a1c6413686ff0a26070c0c78295106e0aec3b88b1d0186092c57d45138e321b140b38b3f02e616a43988bbf0a2627244e0885b084224fc2528305143a2a342d3451382ce1c6402d8b3f0b5227242a089ed138608bc27e88390a26216a45ec2c101760a644c28a248fdb28cc40a47cf81de188a39cc2bd034e2bc2082c95f02090e160238313030e2b6c5cd838515f20d34200832c8aff0bbc0e181cb021e08f445e43938b62066c18f8a91119a1374229849d167a09043e7431598221d742bf87570fda1d6404e842b1826211c4a5812909060e9c33d86ad00b6041c0778c050e720c541c94c13908e062433d86ac982315fc3ab875d16e61c82607c16b05220a82555c173155515fe3ae809d08ee1b4c426857f02e6252c3904aab8a5a2aaa2bfc477109a1d7404e894b0afd1fb6369875d0a661c843f681410c21252e42381090206016c07586ac915b011c27a81ea8e73211c5ca873912961ab232cc4a3115915fe39087510afd14d632c85230a6a283c33f457f8542148c29a8a0f0afd11861e383f108c211a43074b9b89ee2e6a606c3c9017a0fda3e7c8df0f9d2cae15682a9022e02da2dbc5b71655302e2ac819909b9301e147819b01920ab43eb81170c6e190460380b7093a2902604c02f04de0722603c19b0fae0ab408b87ce980b150c29d898898071c844ee8b568ae317342d685f705de15c442f4a2785b6289a592c2951649300608788bc909316644244bff963a1ca25fec5750af6156459a44ed8aa213b25fdc1fd0db608b24afc95f0e992bbe2e08aee97f317141594bf78a4a22522a5c35f06d6152a22bcb6908ae1f2a5b4c3c116d20f725fac3df07ba02cc1b24b7584c62dd25f9c5f50bf608dc5264a0d834e) (ReplayFast.packedGroup 6 0x160018383071a016c07380fb0dee101c11881f7059a001404244d188aa26f423f41e18aae078457e416389a2058a125c4d10495012659280488eb72fbc02447479696012232cc65900911cfe57780488e6322b4024471989a2268237fc96300911b8e46080488d932bdc02442dd85ba0122363caa700911b16268896c8d87208c02446bf89a21f320acc15900911aee4cd804885730ae4024437386e6012201cc03900911ae62688a528d6f1fcc02441b5836a012235ac93d00911ace51080488d6321ac02446af8fea0122355c7c700911a9e5a280488cd32b84024465b95a20122324c6b70091187e268896687430e84024461791f601222a6c54d0091172651a80488b8f2ad40244443888601222e0c99d009115ae55080488ad32a640244567934a01220b0c1610091158e39f80488ac3269c024437d86fa0122289c94f009113f630b804889f325ec02444f590d20122264c4c9009113ce43d804889e3228402444ef91320122275c821009106b60d68048835306a40244327864e0122273c567009113962b0804889c3158c02444ab895601220d7c1af0091137e26f80488953170402444a38b8e01221f9c4f300910db627a804886771724024432d89e201220dcc4d103710986268856a837b13440de425389de01220ddc4e70091063627580488317139402440d589a215a2039c4e1009100ae25480488053128c024402789a20cb2012c4d10375003626884f88017134427e40038a2616cc35d800d0006002c039802501aa009c5dc8a270d3a00a437186030d621aec29a86c68053003403980d502821922013c0250a2616cc35d8027144e1b22013c0730056009c01486bf08ca0fcc1ff86aa805300ac014886b0092062c289828f0b660a84012807308ee1aec4a486b9153a0c7c088881505ae300459a833a8317144c14785b30542009403986bb05e20bd416b82d912921ae418f8911054e2164138861c81ab0034001800b0d4901f61d88578804b1ad4289828f00e600940068003004e002c15081670d4a051c355894901ae0b0c35789470fbe2c54361869100061aec30f86c7141e29b4158867e80f704341784073801a002c00186b300f6005403986c70856144c14786bb0fb2245450785e3054214d42e7837902ce1a4433f8261162a1aba03dc00d0006002c00a80730d8e10ac28986bb0d5a01ec16b82d900fa1f6450785e30b9e0de454287f705da2ec203ec00d0006002c00a842b122901ee00680030016005428985b3001a002c00186ad0d760a3c3f682a080e7144c03d800d0006002c00a86ad0d4a1aec0c5812900e61ac417882d705b20a3c57c40738cd21acc0c580d50252144c006800300161ab4014802500e6063440b82f3046a09440f28167030a01f4361418d831604a4289800d0006002c00a86ad05ae094c2d486c30cb601f6006800b000600545e186b30cd21aec4d6832b17161ae4241847f08020ecc53d86be80e7062c03e807305120634129cbbf04a60db421a80ef0bd62f4408342538a7a07f42f580fb05a5063600680030b3216a41678b1d031a07f4461836c8317144c2d9800d0006002c00a86ad0d760a3c0c586b1054228cc40a82d71501062e0c582530212018442a836d0a7a07f442e85ea84a710d421e836d10c607f407e82d283172514289407b8006002c00686a50d6619a400a85130b6601ec35d813f03161afc20086b904a60b0c35783390d861b140b386050d4e181436485130d76045437f80490aae22440178c068dff181403e802b0052009c2e3897b07f615b428885a5059d1b16359866908021ae4006800b00061aec289801504a60b0c35783390d8604fc01580290c3e1ac40b98263038628fc0cd854f12f61b1230fc5a91706150426784cd094613f2129c6b3027e009401380d68317144c14787e10316144c33483d7080a000c005800d0d4a1acc12986c304c2251c3574261805200943ff425393921bfa0c5c6b10a2619a41eb84050006002c00686a50d6604fc17585d9002a009435d802701ae0b0c357818b02e6215437f86c30a42284c5c5861f13be11fc13080b3025e2a3c12981c28c3f144c35d84510896187c2eb8a4a8dff16a44e1836d127e129429c89b48dc70424081806101de0db2359c00d0c911a9e4178473082a040a334c00d0c92009401380d9001a002c00180150056009401381290cd211fc2418449074e0fcc35f892f060a0d1445f86b88cd304a4006800b0006005421084290856108c35286c7027e1ab41e986691382232435846698d761b0c5c4865b8a260034001800b02e20bc451982d7010624e2289c6b3121e009c01488eb0d920034001800b0d560afc0cbc1b30d5900de01b8bac809301243d381970eb618243d98197013a196c39885130dfd196e29680490f4e065c3ad885f0c0e1ed2289c0490f4e1b8c0cb875b029a1f3c0844337866e157a12cc57f05e9065e02481970f660bac12c8731157e144a32bc29b0cb5144e29687b905ea15d42bd810f04822cd21b1c57b05b22cd212cc1970f6601243d386e30dfe0504362884717c21a9c02d810911fa10cc21c81b300121ed40fe8485059e167c300850b0aca08b4117808504fa28dc494419780921e9c0d986030f6901261b1871900921d6c37f826d05ea275408786570e621b8c23b860f0bda020c28987ad0f1e)) (q (ReplayFast.packedGroup 6 0xe7426b46df8a7a1ad2323c365078908962fb85f505c20fe210ec525169d06d646b8a0f056229b45bd4015802a1d5c3d28715166606d43c382b114da283c5bd8258802b1bec39682eb036a087400a8647013a1de200ac72d108e19ec00a805b043a1b7c0da85d9044a12844ad46db8db6089a36fc1350e9a1bdc58f421d8e5a211c33d801505d6217410e884d0dbd2176396886900b61fcc0848bdf000a2172434c2150db508964fe872c843b1cb40da85d9043a089416980ef12b60422323c72d0462229402d86470e5a211c02d8bff0029217639680ff0fc225f242dc27d04ea0212067c7c30356033c47447a58dbe06d4396878714da283c158867f10b21e940c2872d036a176437d88470cf6005401d805b16aa2ea43e748598a4a2a8c44a483f858220f203dc28f0192235c03d82aa907b02ec454483b85322dba163c2c703dd20be0fe853b045d208e27b88a2904305245ed41e383c61dc240dc1490ac5201616088a88e5b1cb40da87870a691ffe14a8bf88f530b0c476479b8052169a3bcc6db0dee085c07381048e870c9c606468984ba0b5c1794447831e080a15cc179100909e60bf893e84331f0c06f41ff85c2156c477881680e712a42d3886105a20b3c03984e701e6086401b8084836b1ea40ff87fb036a09e436f8757088e1bec06482bf0ee2188c5a88b7f106e1cb43cd8251048602141018087031e01242ab81e1032a17f434483b484f3059c0bb81730f4a1cb42d487fe8407098c5ab41b58e2a1b7c3d481ff0eae1fec0da82b90e86080c40d8756840709ec14082790e5a2b5c3d28203062e1bea15cc1ff0eae1ea43fd81b5058603245a8879b03c21de402382b9103207b427b87a515ae188c396481985861e143eac0bf10210ae606482c316a21e6c0f08779008e06ac3e182c301ae1bec05f878516fd07862ab831f14ce0782101c5a50b3e0a342ab80c905360a7400a8203031e2cbc15684dd08920f6c058831d07f61e6a101c187007616642d182c31032079427b82f90f0a035c07080c1080906d63ab82c30192080c2d18599036a1d0c15c83f30faa206432347d587e616642d182c3031e06b43e187d5008e073c01d89528fab1d0c14682ad0f2302c406b42b9851a1d5c16180c90572063c0d682ad0f8602c417d81d183a2035a15cc7a50b3e168c3ab82c30f22011c1b682b903da06ec39682510a9e28f23c8c7d5057200ec323c29b0f210ae63ab827b0586079441d8183002a02a437d884d01ad06d616181b5052e0a640d782b9002a1acc01d836d03ca060c3ea42038eae080c3d28647035a1f0c47c86850e59191e10187570586191c3a189450e621f5413d881a8fab1e9439685290fa9206e16182fb027e1bea40ac2fb0d4f0b4407387848c8f0b0c02442038eae0b0c2d4802907e6080c323865b12a6059c0bf801511ae1d0c05d86688c8f0b742d482c3035a1f0c17d82cf039a28a429c865884070fcc3ab80470d4e1d0c14782dd05860a8437d8167109a0e1406b86c71572250c1898a9a83ff1ea40ff881504061e9440d86470e591eae2d382df05a1191e13387b905ea043c3d5828d0fbe0a8438a816702de196447885170c8e2f642bd47ab97a61eac37d87b904ce0bd408780290dbe1e1c40e871507e613d4371874316c60b444ab80e7010e0212371c2c10dc5207617a81730afd206e5e987ab0952150440e86fb1392206a40ec6fb040e2f4c3d58bbf1039080e0ff88150f522f4c3d586850df61cb45df8203103b1cb4423829d002a034c0048b590d69080e3d48bd30d0a1cb437d88150f5612a436f82030bd210d440dc6b5170920563d486df0b3216a42f387a50df61a14101872c83ff1ea436f81ff0b3216a42f387a515ae1cb437d820391e60b4407382cf03ee02120ffc7a903fe1e9456b82030e59201e4c783cd817e0212101c7a917a61eac10187430b8a0a543b882d1088a092c0b188610c02169c5c28ac107921fe2101c7a90df62efc42382030cf60052101c05b01a60024431816703062c2438a41ff83fe167c37d8203163a270c167872d03fa22ea0ffc1ff0e5a080e13382f50f72043c3c38bd317fa14bc28e85170df61eac36f867b0bd6270c210843511761294101874311ae059c0b7893f0f960c144fc4203906e1dc441e8203049608041e68301101e021406183e587ca2e62360c559179907fe0ff87150df60614360407b80f620520ffc1ff0e862c240b387ff8df61b065df89c90d8107fe0df86df03fe030c35f41ff97a61eac4278295088a09841688ac1101d059614d81ff02c90a2e103828a8007000c40e46238006188a068c00301a1048600181208feb000c5cf431780060c5a3f9c00315f5041600181048fdb000c5f147e180062fea3ecc00312bd1f3e00189748043000c010471180061c4215bc003056d1f360018b128573000c15c437380060dca3e3c00315511f0e00189988f6b000c5b346a780061a9a3c2c0030f091d4e00187528e9b000c3a647b3800628723d6c003146d158e00185628f4f000c4e540f5800603d23cfc00311a11bde00186f685fb000c17e430380060c0a1b3c00306cd1e3e001881a8efb000c3e1430180060c0236dc0030db50d76001835c8d7b000c35e468780061a1a050c00301411286001889c880f000c250408580060212122c245036d03ee06182bf01b5) (ReplayFast.packedGroup 6 0x16642d486a70dd614a437e48af83520d9a411c1871045214e458847e906700a426347bb8b660ddc03382e105c60b6c22887bb014f1144419836510060f1451d8a6b025e029a419c451025e29723ddc8af054e277a152c58f054a0f7a1ecc3d905591e4e228858b0f260f721ecc3d916911e4e2c284d314290dde03384510b6e0a9c597406788a216cc3dd88330bf6214c05985870baa174c15483dd047e13544c1847d00ce0ff440187730c4a0ddc19e87930061019e22885b3106617542fd85d30f7602cc42982a9047e161c1ee84d5130611f40338a9307a60cf2458c09108f9019e0338451106622b42c385d50ba60f744c1832308fa19d4319837b0af522be2288ae7115b114455848a585b601ea109c5eb04260b3a135c26b142d1fce30a86248fb30af42eec1af0091128614e82d101e20212082c847020a0d841b581fd172a1a7402d87e10db614ec29e81670f621edc25084210bb9041608284a1961e04fc3734105915a1f64082838d09422c02082c8ad0fb20bac3f988a505a6085c08247f3915a0b4c10d87f2915b03bc4568b008fe721a43f982eb020922b642380eb000a1a72452c8470462016c33d869c914710d445841058ebe04144518b01087a2e32451cb27171922864478b7f15e122762e785df0a0a140c52048998b9624ac3a9456f863e125418484d711aa15bc19a4891961e1cd21c0c34b07020d22361c66901761b0a3e4c14501090f8e22883e28bbb14943e485dc9117122c0704889808a07a2442c52f0c6521ee0a680fa90d7106c239485d8ce20e72426c30506360f542d48bae904314f45f3481d8a5a21da0dac54f031501ae03581b480f701ac03d453580d614d23fbc06b103915fe035857e8feb01ac457425980d609621c9c06b0725115e03584568fcb01ac54547e380d626ca3e5c06b18011e960358b8a8f2f01ac3e5479380d62eda33ec06b0cf91e0e0358a808ee701ac526475b80d627fa3a8c06b16bd199e0358666825f01ac097465f80d6197a396c06b132d1c9e0358a6e8e2b01ac527470f80d62a1a37dc06b151d1bd60358a848db301ac4b8468d80d61f9233fc06b132919be03589da8cd701ac4db463780d61fda1acc06b06b1185603586148c6701ac337463180d6239a30ec06b0fc5144e0358636883b01ac319407180d601c21fec06b0c610e76035867e873701ac30e439980d61a321cbc06b11090dce03588d886ab01ac4454353875a0cd419e802f12c10d3e1018263031e13c21a1c3ad09e1095e0d98988841f004c44441a5883a169a037c55904ae15e2036c3fd07e101ae33580c9073a01ac30381a480d70d54035806f069e0d4c036839d072e083c1a187730cd6183436c840307321bd452184650b861bec1938a2d0b860c9c1b9832d0052144c1f8875b0ad2131c26583c70712004a1ccc6d907360e64396835500d601bc1a7835300da0e5c10786fb00710e7633587a4872f19ac3c9839d072e14942b941a5834a1e5a335c66b0ea21e0c38a870e8deb0e6c1cc89e48cd70bac1a9834f00da01ac1cd839d072e03243c1870f138e18244f884210dea15e441082630a2e1c9c2f5867b108e1fd458d866a904327bc5f942258b720892404c5bf16d10f8e2da83e283c316d40f048038b7e2fd2195c34306551c46175871089d3043c274433986860ce208ac5b90229044e2dc8112819f0b0c06747ed8b76200a257c5b5095d1d0e16188208c2310043a1460b80ee1fb223bc4770c15101623b8404881311dc204444188ee110221fc477087d183e23b860e892311dc30843bd88ee0ef21ddc477077511ce23b847288e311dc238446f88ee11ba00ac4910029052e0a58014826f04dc00a413b82760052219c433002905360a6801487ff0ffc00a43fd87fa0052201c403002912362468014891f123c00a43b987720052244c4890029119e233801488c7118c00a446588ca0052242c485002910e621c8014886f10dc00a4141828200520a2c145002910ee21d8014890f121c00a448b89160052301c6030029181e3038014828f051c00a478b871a28e23c1c8090df60d0c3b9878b109a25fc014836d0f05182630480148f070e6c1cc89e50f06128c19386050b81213640484210c1227c400a45618b5214fc2b0480986861dcc3a888090db2183c37d878b07360e644f283730f05202630181b30f2d1e2e06483430ee61e2c36c840115791e2e1a1877301921b6402386fb0f160e741cb884d0d0a15cc393851706da0e6c37a8b2310120c9c4fd484d873a0e5c12885788eaf128c193818c8e5b27943c143438e5a1d441a180150eae18243c947578e5a1d441a180150db205343ab870f13de1c4429687268e5b1d5c38786fb13de273c28b82670e4e0e641cb8335060a0c24264878a86870e641cb8aed07320e5c39683430f151cb63ab870f0df60fcc396879300520e741cb8a9f0a2e15ca3d2c72d0f251d5e1cb8399066a1d5c00a839b07a611f23abc7570f4a06cc30487508f4b180c3cb4757819206943cb86070e2a1d42396c39b072e10ac23e46fb8eae005439686fb092a1e2c1ce839713e215e4210842b0f2627043938267138d1d5e37d8495093a16341ce83970eae1d4438a857904ce184c150478782f60a823abc72d0c0e1e5a396c0c90df616144dd46fb81921bea38ac39d072e09b42bc46fb8732))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc2d484a503ae0c1449783d50e560efc2e580c30b4e035c00d87b283af0bac04e87330dd610d421e838b039a16a425280c9084210ec36786050e6a074c00382bf027e140449f8a9f02ce075c49783d50e560efc2e580c30b4e035c14b85f083af074418383ab06f21c94421832c83a711342ea89d31642214c268812e83a32abc1ce41cf8b521e6a0e6c53917d105761d68a3f125a11f206ac02b0a29034602083e5019d028e319845c80830d6c0e882c1039a074416087ff008206bc051830503a61ff43ce40a383a20b0441e872b0082074416081cf00420bf405181e50faa216a051c72b03a2073c02082c103ae074c0d786f90f9e08ac0708acf06820032020c1d30f3a0104395852915aa027e16085dc808307442e282c1008206bc41d809f0b460a5c3a386a909fe021405f8668813f03540e840418082074c006804703a21be445e888713521aa2020c1d10582027c0688a2500ea01040518a0d159e0572051c0a30e561ddc0e9879d0a522352051c1d1144a01040e9879d0582028a068c2c105320a5c35480d1159e0c6c39540d185320a5c35482c106361cac068827504561be218dc1d30f3a0a343ee409f83a61e740e88047013e28942cc8299052e1aa418d802706920d1c20188c5077a1a1437c87a1177e1caa18dca250b46001c16081af09ea1cc43598183050d027e02381d30f3a001c3aa82c1013e028e0d781ed04fa1a14395409f810e011c1978027092a0d241a386b908060e9c051809f03de063c0b384d909b6156419086750cf219ac30e8751089e12020aec15d0d5108ae160880683a7074c37c4219943e028c56241d383a220fc2e282c10d021aa414a8a2515b6073c57487cf01c20c4c5fc840503a62b3c39582190a6a1e8210cc5a908760ada0e9c05103a6123c3b741d1800e1d540d987a2839f00ec02081cf0d5105f64668a57093a184a0aec29902fa02ec160815d015e167415a417d808202ec160883f0c16035a0aec0f11025033e06782c102ba1e040be8683039b0a5c0d38bf882fb05743c081d1000e1d3c160817d04321c920bec17d02ba1e040e882c103ae073210cc78104ce14d417a877f0252035c07080c3080a180a0ebc275132507360ae8781100a0d6c05880bf0eee277c042885b089207341158719101d0736125880e82fb059c0be8683030e060c0e6417d82ce05f20e8c03b00821a0c0e7c297144905f60bf817d039b1dec571872482bb001c0d9874e82b70a3415040d585822fe2068c03b1599033e16080070e9e06cc41e8780800f0b043ec8007008e141405880c3019e075c02080d102ba05f40bf81cf0faa02144e8815b049e153c0b380d509562c1c3ce40d587c20c7c0e840d1819e001c28280c3017602c400c80470fb216bc354891d0d05001e16081cd000e030c4084007800e034410c80bb0582033c070813f01aa061c35240d581a21d0c16080e1027e033c10c80bb000e00842b887d9004e07343ea878503da00341a283bd06be03dc44740078ae203443ec8027039a0b043ea8785019e001c0ad815d02fe18641e6874313a2093c06a836106360ef41a24619819e05fc0e682c10faa1e140f6800d0fb115c616080d10acf053407044d38b5e134a0e6c2c1019e06ac3e181cd05f50746392877b0f02207c0e84219858223a410c4523860e18da282c0cf0582073c40844d38aae2db41b443e5863e16bc50040cf819e06ac1f280cf03561f0c16080d111c6037a255c2c1008e010444c877687cb1f0c16080bf07c71e1417d43cd8f860b043a183cd01b5033e1608819019e0bea0e8c1d10efe182416dc4510b6d074616d83e30c11034606882c105f603441608785103202fc0e843d986f618ec3ce437b88a22cba16dc7b70efe052e0f087a08277052c09d808484cb009c361425587d60f92112c26504aa0e6a0d4c4ab03521d5a00ac0150d95085620188aa802b17bc00a86e9042a1c0411288a50ddd08960a6890310be0dec11287110dd5089614782a102de148c3f242158bde22b200ac5ef002a22b438040158782085414785ef0b6617342fb85350b2217d416d86eb08921bbc04e814d014209444f985790aea0e9c2828015044a100c1d886f2842b0a3c2d9821503361f5c2f983d90b16134c1ee4215842a251c37e42158bde22b438082150dde0b6c2b842158bde153c4568701051e14d437588b10b9a0f0401485b305d6053405082510dee045408582150c320cb40dd8567031e17cc15448b196521c023f4c0f305a518661eb83290de6094c0c78c0903862c541cd421584fe1bdc13b859f0eda211c16784a101e608540fe86a50fd21862456c1b30c121bba3c9c853025e11fa2f7c0a70a0f17b423b42a5854a0c8c50a86750ba618ca152c5ef0b221e4c2834067915a029c22882a50662019a456c0a70dc90c5618a86ee8a0f141c19187bb8cee0e72198c9e5125e0cc423e42a588561b92033c5cd00ce0b8417184510b660f0421582a509c6248c1bbc9e510a60d92053c5b306ee019c17082e305b611441eb85ed014e021c4568853076610842bc84810af6153c09485170c1e1eec45886cb0bd616542cc8593059e0c5c12486488f77019c16d84510b660b8c1708377014e214c21083b3115a15ec28b837b0af217bc15287bb0bd616a41e084230e2e1d6c2c848b18a2e0b0c2f582fb11f2) (q (ReplayFast.packedGroup 6 0x13dc35d819f0e0905f639a802b0e4205f4302873287a300ac39086eb070a1b3a1e7c4030acd0e2620d8123824611c20cfc55703ad055e2928a78805700ac0aac17d0e6500ae1c4802b02aa0734205815701a21c7c28b81b30e6a16cc14786eb073e1cac1e087bd0aea15ec0cf83cf13050e2612e827101a21c7c0ab802b02aa07340d987350d9e09b438286eb073e1cac3de841d0ca203bc14785a909620b443b685a310aa1e7c46b87870f9e208c0a881530e8e2334392429394520b4a0cfc509141505560ab802b0a2e06cc397886702aa23544868309075a09b412e8a03067a15cc2af862b006105560cf836f02ae00ac28b872f10ce034438f815506ae0a4c2ba83cd0aaa1fd2149c72f02aa26b40b885fd04da1c1412e81550e4a00ac0cf838902ae145c43386cf01a21c7c2d98675083a1ef4395832109da1aaa0aac7250056067c1c4836f02ae145c397886701a21c7c36785b3052609b412e8705051e0f440aa841d0f7a0b64260872b05521cb4355819d0f89055614786330afa0f0c20885fd0b2205542474293833e0dbc0ab802b0a2e1cbc43381b301a21c7c2d98575051e0f341e7841d0c3a0a4c350847b0abd0f3e16b8b7c879b04ac16c82f2852708fc1478633084613042fe861d089d067e397802b0a96055c068871f0a2e06cc39a838b0a02142c286819f05261cac1e6818f079e1c94221836d14e61c121e7c867121a0974247429390ce1ef4149890d06120974497861d0e590a4e149892f079e12e2149c3c110ce16cc18584ad0d120b5c12e85750af608fc23c82a905262022256ca7b1005067e0ab802b0a2e219c068871f11aa067c436849502ce12e418284ad0e561ef4551839a895b1c94068871f033e055c015851710ce16cc1eb84ad09b60c8433a86791436187416c82a8895b06cc39a85c30056142c287815701a21c7c367818f033612b438280470dd61dd4348802300a20ef4169860101f21c8a1e6c6b1063a0c9c3928b4d1605055e0d986030e6900ae0d987350c06034438f828f079a1b3c2d9802b0bd6164c2cb81570f7a04ac16c84c10e562f0c40b887f0846100405884eb07ee067418e84ed0f2d055e0d9873501a21c7c2d9802b0bd6164c2d4872f03e6055c0cf841d08f606742fe447b893e1544247415783661cd4068871f005617ac2c985a90e5e07cc0ab881705ae0e6c608848e82af06cc39a802b0bd6164c0f9815686ef153c4fb41f384e204b41d98b8e82af055c211842901a21c7c01585eb0b521cbc2ca83cd03661cd41bb87f50a9e1a2412e847a82af00ac2f585970b32165437583cd03661cd4367845d06ee139427385ff0f9e2824168838b01ce015c042402b81a21c7c2d986eb051e0f3419781b30e6a108421a843d08ba0e2c2608157005613941bb85b3051e130440b82d70a2619040f9437781a21c7c0c786fb0e7e1c120f9c4a90b660a3c595837708920d020abc0d10e3e16cc147842109821bac21a843d0716140422e83cd033e107432e81f30cf617f40a7819d093a055c348848f02ce05ac3978b9b0e09067e3df819f05ae2cf2260ca0709570b64155448f851e238440b8117083a0e6c32e85fd1546259222ec12d17210f8601981c8879b06cc39a80d10e3e1c941e6872f0b5217ac30184210dd6270c21a838b117e04ac56f83ad07c1113e350819d0abd0f8646b8b6302ce0ff41cd893f0c4a2c541828bb287a30bb403d43cd83661cd418483cd0972162c1ea8603079f10a4211875a879b149c28c830903661cd4301832b02e21f141adc7970e5a27e21a0c4e50c010a66091886a836b145c26184c1036a15ca0bec0d10e3e16cc147817d0e6a0a842e689f3141e29b44818797079e27d20bec17d0e0a0344035871e82fb034438f828f02fa0a8437586cf01a21c7c50782b114da1e5c0a7817102a21cbc40b88e107e600a408b80b109ea1f3c33d8691131e0b0c3908b630e4e18dc37a8087053202120bec1bf01a21c7c14783410542178c292817d068b245450782b114da217418643418dd61b3c068871f051e16cc21083cf085e10ac213814106e6040c2c885cf06361e5c150863f01d6053c0a88b2b0d222384466803b01621c9420180d882fb034438f85b3051e184c15885e102a20c6c0be863f16550c6e2e785d107390ba61e885908533119c42041c18c7a09bc0e0841d165602cc15641d78b661fba068c0d103ae0afc36742759106247a124c4030087010c07041d78dd6034414a877104320bec3538243050a075c04c810884331dc414a82f90e9a092445041a786f20dd419e40d181a21c844ee81a713aa072411e89eb054627544ec810f036617f433182e8834f1c840d9872101a227744ea89d90112043c1518355047a070c0b581a7167600ca0d3c0d10e4227744ea89d90112043c1518355047a070c1208aeb162a192c09840d18d9e1c8414c87050636069c0c7804107ae09d4397809f004e0b0414a883d144a22a434880b10432034218dc70505820a545fc873503661c8213ac705052a1b8c3908275053306cc39a42758e0a010424a82c1052a03245fc88a9031e02c44ef8449135613620d4c36d0351075e175809d0e66108406486eb086a10f421d838b0a021b3c00386050e6a074c0eb872f0f3224dc1ea822b861607420ebc42105d6027439986eb086a10f41c586cf057e) (ReplayFast.packedGroup 6 0x1f1c0154651904a00aa1d2c3a500551936326802a8c8b2cdc0154639908e00aa315c76700550a0e10382828c33081c51446138f5a00aa305c20713b917c6394802a8bcb23e401545d58dee00aa22cc459005516f6343802a81430284015458d840e20d2222c4450055156e479802a8a8b218c0154543909e00aa203c40700550e461c8802a80ab0154015405380a600aa10fc21f0055086e10d802a83eb07d40154223844600aa10bc217005509de13b802a83fb07f401541fb83f600aa110c221005514f629e802a8a7714ec015405b80b600aa0fcc1f9005509ee13d802a80cb081c0324285840e0a12143c207050d08161038204845f08bc015422d845a00aa030c0610055017e02f802a80b3016401545418a8600aa27cc545005508a6114802a846308c401544d18a8200aa0c1c183005506260c4802a84fb09f4015427f84fe00aa24dc0c107c5113647b802a882719f408d80a287db14d41edc711005507de0fb802a847f08fc1208816876b046c5f54227844e00aa1bac5cb01c5069639b80410e11039622685d50b5a104c26881a50c8a03920ebc55701a1071e147837502d60a82068c0d107ae075a068c19b01a2071c0e440d18382066c2d980d109ba02042bc833307c21a2c1da40d195a60fb40e0826d04c600ac068875d0eb2113c37740d183820fb4136849b0336182430387b701a22a541ed8b2e89371e843048754810309bc04041c784b61f043f3811704de0e6c58a81c683af066c2d981d7092b12741bac28f146107060eb849b093a16142c6819b0f822b4c1508b150bfa1c3c15087df0b660dd411b81c0856f145c2a082b70ae90ec656983b107da1eba1d8c1d7093616340cd8ad30bb20ec43ac87df04da0dd21d8c60507610dd651f81c90aea15e4046837507c214dc31c862687632b4c3e081d7093616140cd87e7022e16cc1d882a30f622c5c05385f505c21e7422485bd08021dec51f8c09165a04bc5e143b187621b941f6c1d714da161424e85e1085e1f921d8cad30dc2066c10183b100550ade131802a82472184091860084e712542ab85b9118e1efc2408321012619e433b86610fc615cc2ba83b304e504761d688df04de04742bd40e3856e1b4c04b858b056e1b4c06486cd01c6059c43c85a902e605ac01585410c0a27043738421162a17f433a83ed00520df426686d7060a2e841d688dc87db155c2aa8acb0af211f4241826f02220e6a071c6cd056e162c07183b10056098c36980c90406063c14a888f0576032c1f68a3f0af21b5c27786050aaa1b9a1f6c2b70da6153c30286e70aae073c1f684f88863120c097808913150ec65dd86ca859709bc09740e3856e1b4c07186050dcd07161318a3c81c7162c44780e30dc21b3415184130cd6189c32a82cb00562f541d88263130e14a41d9857502da156c0d181c485971b842c586cd0672223c07184130cd626b416583eb010e101c36543eb8c4e00cc20e8b5311c90b2e22a89c503a10ade15b86e10d0a00ac42386cb106e19ec21886d50a8a22040d986e705d61b34165887904da22d43ff42b7852a06cc37382eb0b521b2c41b867b05a20adc3b884211782080432b88db0a22021436a83bf05be203c1ea83eb060a22a456d82ca8b3b08f41aa458b8c061824373857d83661b4a22bc0c9135a284c43684bb0932115a0e6c269039915c62fe84c28acf270401542398af608e42b9418589ee061460945558aae0eb41d983ab0902155459785fb0bea06642c285870ba61dcc26b8633054a28aa2aac557075a0ecc1d5845108aa1a3424d898d1446302a08ec32512c219d401781a70c65044e22a82e3140e044c274811c886f10cc21b454b939200aa0c0c181005514160c2802a89ff20c40de44fb86ba0d9c21f443789f610dc5ae44fb93c610ec4b543dd8a5a15d21ecc9830ae50a962298b0a84330c7c2d985850b0e25bc46641e388a2285424085fb0b12161c15283dc834b2c84429841c82c72554015411f917e1dda04bc609057a001c14a8771111e08645788097023e28a41b0836b088225fa04bc007057a0a544478af1031e18143ec86090ee2058c04b83d909f5025e00382bd052a223c57881ab04321ce43a985cb12120a0441482fb01ee078c04b80f5034a060c2f2823089f7001c373411f938209ec0c28af5071e0af414a888f04322f144a882fb023e004407b44f58c3602cc1cd4481889a291a1d7cadf075e103424044c3825604b420e44b982360bc2256c42307a911ee1ea83c30f2d113e21d89c0826f04dc3e4408b811600c220dc0070e190f46134886480cf019c36e40938aae0c8433c867707a2210c2ba809307561874171871487a314742978a23148e0e721d8c2631015086615e8219052a20520f2c1ad03c90e2e0bc84be839b0ec42bd419f889620220bec5570b660da42c48a59055626042fd415589460fc457285a104a61cf416740d18b6613ea015c15501a21c7c0cf89470e0a12c40be828f00561c842d982a102ce05c43e285fd0d9e19e4313863d058618242f7872b16560f440c78725169a0eb419e8583005a0c9400681ea833f05f4068871f051e00ac39085b30e5e16a415086eb02ce1b3c4e1813f0c1217bc3958855173a07341c58421094a24fc263830507aa161c2c584d1033e1c9445f83ad067a022409782e11371067e2f680d10e3e))) (q (ReplayFast.packedGroup 6 0x180c21086ef08ba0a3c260805f00e21bcc2b0832d088215ac3cf884c80e309b4575890d047e140c03889cc80bf016430186050dde16a4011826d09a20034254818906fa057437940599242008e00686e901260a3c01186fd0b520b740d982a10e06059c0b784a90cb2186c2fe85170a7e14e43dc826712d62d8c16c82f50736130c5248463006f153c3004023812621f400681b30e061b7c254828f0b6602cc37c84ab0292180c0f98023031e205c0ce82d70c8d008e37480930d9621f400681b30e061b7c05981490de6008c4b580370c0612a4168812301261ba4365887d001a06cc38186df004625ac1b784a90c0607cc2d981490de6011c1b680b30df20f0430b84e700be1a9407886cf010a07a402c83b702ce02944d681290f4a1a241b2405f8306017c5da4037801a185c2cc829d0dee1a941c781831769008e04981b30e060034254860303e61b2c37485b310fa0a3c0a486f3008e0db436f80b30df212ac30b840b033a063c039831d13ca112430084e7006e0b4c16885a50f3e107c0c1842103d224bc10b8305004500de07980f50d9e00dc0424073895201cc0c6419d902e0b5c3fa8351091d01ce1af86df0952185c2ca85a10b460e8c16885eb00e603d20bdc25d14b61a220a4c00d03661c0c2548148816700340d9870309521ba436582eb01661bcc0a4c603061207cc1d6832b08b60cf2059c36d008e10041938461070225aa049c6e9001a1bbc36586050c121c0c05386f9012602cc37e832b030a1bcc18286aa8167128c059818702fe1a9414e83c9039d02ce1f985a90052128c3638659060a14e42e0831d064e2c0c3794093801a128c374860502ce024c0b781790dfa00a42d483f30d8e196418285390b8223c418e83270c4a160c3794093858609ec2f281490f8607dc0f2803b0721003600680930dd1003600686ef02f602cc5198b6301060e6c314861d03661c0c068819b04da15441f0872d072605742e186f881270034377817b016628cc5b18083073618fc04987010b5e0a3c46b81670f062a8c30d86fd093a06742b38b2b09b618ec44b417b801a1bbc0d987030dda024c38086cb016605ec19782490dd209cc2fe808304c109ce0a782910542059c0b78171107e1bf435284d11735098600686ef0d961bb4059817b065e09243748041078216bc31e82610256130c05a89df08f20974531426185ea0bc411b82a5083909265418c0f11e217f4312803304da27640e48199098505ee00686ef01661bb43798083075a05ec60789d9159615c20bdc6f3075a1b2c2d786e90082225c0318a61078a13b418387f3006102ce00686ef03661c0c04986030e01028e12480848127003437786cb012606cc5a087030bc6177c217858906360a8458a86e901661bb414a85c505822ba40208a250276092405140b3801a1bbc04985df0b120a8429a85e3085e0c6c5518653162a05ec0a886e90dfa18fc50785af16821b2c4708b2b01660f5c05180270806011c27b834b074e1c9c2bd40a3801a1bbc0d980930b5e1bcc44b8a9d1222178c2ef8a0f023210bc2e780a283ff09b458a825881271b2c2d780930bc21494295851b0b1216142e882a1068a0c6c3cb8b150c7e054437488cd16561a4a04bc1190145024e04986ed001a1bbc2ed8427085e1b2c1b9809705821ba421385af085e0dcc21589d50a36276413686c10fca1f2c4f54097801a1bbc2d7829503661c0c2e286cb0ffe22a445980b10df2277c1e084490b221804148824d0fca140413040938bb6109c21785af051e0dcc3ed400d801a1c0429a8093001a1c041ed86cb0252024c13d800d0e0205343e182c3085607dc1678639053a231445f86a50dfa287c3794093801a1c0404980970d962d442de814d0df204a421587f0812f024c37481d70dd9024e38186e905d61b2c04b86ed051e024c1508b150cc9025e3b882bf0c3e1ffa049c5af01a2066c54a8959047e071c05982e6801b003437485af0c0a1824381855703ae1554376857904c609ca006c00d012e1bb425885af0c0a1824381855709020ec400a86f30df21c6431d888d137e145c0ff884301260ecc1d58a5909da0b8c485463b8bd218ea38cc17f030e1a9436580bd0586011c20080dc8c7713dc3c58b9b08821e7c4a843b1801a155c2d483ad14d215e428b82510bd6108445f812905f60b0c365400d8dfa182430287030aae00345ea83b10dda09ce31186ca801b1bf430287030c1218ec0c782eb0dd2025c37680a704e60cbc1848b0711aa0eb400681670a520cf413d8bc686cb29ec52883df140e0d92388c5bd052a206a27fc1050e0512ae05984aa897f01043a040cb852a0b4406586be897b13fc0f6429389a213320c2c9ad097e12f429387a5093211ea015c1850055081e10382928e1f2bd4015444f889e00aa082c10500551c16410802a8def2ef401546f5905e00aa36fc6df00551bae3bc802a80e701cc01546db8db600aa367c85b00551ae6434802a841f081c10746af8d5e00aa264c4c9005500de01b802a8d6b24ec01546178c2e00aa311c62300551ace35a802a8007000c01546b1900200aa002c00500551a9e3f0802a8d4321240154691840e300a346c20717e11a2e5d4802a8d0f2f5c0154681970a00aa33ecb05005519a610389a285bb0b740154661977e00aa069c0d3005519765c9802a8caf) (q (ReplayFast.packedGroup 6 0x7661b082cd0832167c2d1856503b214542f4843e84c3016c0ef810901fe1064166859f045e1b6c28b838d00121514130843f0842076404b81b310ee1d720ecc48503b1098602d81df021203fc20c82cd045e0e3400485450db623f41138295010a00d416280d701c2250c21f83fe844f1b3c0c1822683bf1f3c1308283027e077c0a0812911921d74139c52d1681077e13081df0f9e050409f81290b4a16642d1828b113617ac28b82730c1e0a944e1882300121d3c3ca8a08854b1d640ff8179116e139c0d6873f0e9d09ce0ef88a7051509860ef82610516229c139428b8b32034c330800884e7098409f829503be1f3c0a081290b4a167c2cc87370e122f242f5860f0a2e09cc3ac89c30ace00241318691073e28240b4857b03361d5422483ad101109ce0bb886d14ea139c1e989690c010996123822c83f706cc04b41df83be09943e782010b4607ec28a859f04e606b435b828b0507016c1244273827e077c3e782010b4607ec28a812904e614ec464828484e7145c145805b052a0a0c1394285862a1c22141c2830eb2276438b4283928e1c6c3848157112a0bd425a82510c8909ce3a48745043a1c1a0efc7cf0402168c0fd8515027e04a429c853d03be0a0c127818f11921c24346894a83bf1f3c10085a303f6145429e853904ca04fc2cf803b035a192412981bb03be025c0d986850eb1077e30084fd07ce0fbc0ef80dc84cb1f3c10085a303f6145409f812904c214e429e88c903fd09860a0813f092109260c1868a848714e429e81b303ff2b5c3ac41fb8f9e050409f85650c1d07662b2860083630434155416d8bde1c4a08cc0c9076a13a452e410592860b4a04bc6e7020a183c04b84fe820b025c08c816d0f6d025e082871d02e6235c04b4119820a02b438e41058232183408283ed0f6d065618986aa820b04140a3411982321ec4082809710fa05b6006880d0282224208cc1050232134429c853f16021fec13382f5025221540064119823226fa00ac4010946005208cc80d020b04643db81950f6200340d8810502d906c608c87b7032a1ec404b81b1060a00340da875f058604fc0ec89c312fe108449787a3070a126c4158318836b0a3c0fa41b1812e06543d881190f6e0a3c00681b503621d7c0fac2a1146607965b18782836304643db81950f6204fc0ec85390361076608c87b7032a1ec44e18b01027e21520dac5670d0e228a0d8c4a5058616a449f84c503b20bea0d0c2a102ce05bc4f0847a832b0654307419f82e20a3c0648aa30f8a17f41cd86790caa0b6426087bd102e1cb419084ed034106760c2817115461f140ce8867016628cc1cd419d8a32149c1ad403186120cac4698171154617f43138031025a0ebc3f18866832b00340ca8781105a11320cac00d012e12c4197844d02f22914294838b135a12ec182830b09321aac02c87a28233176423b40f788562d04295851b084a18cc1a28b63098622fa04bc6e7012e03dc38e874b000e183a04bc6e70e9603dc38e819d012e16a408c82c1067600a40d783f30cb6048c41d85c712a504663a580f70e3a01041eb8027033a0b0408c87810806011c27b882706920c4c0ca41198e9603dc38e8041033a0f0404b80c9063e1fb448881190a8e00341488ba3089d06763d88685012e1d2c2a186e7027600344068890812f025c3734195961a1a7204bc0c90e9603dc38e87b7008206543c0809f063e227454e89110562283c04b41958e9603dc38e8175858208540a3c1410019048e02083d70806011c13287cc81ef03dc09181470f620034175816d015a1eda0b6c60f089d05260d881f51231051e07b817704da0bd42bf82a106722a0c09582910bfa0faa091c0f704be05cc17a857f13aa2a0c0e1812b0b3903de00681bf0e9603243af80ad0f6e1b9c15f80f70406063c5bf8b510ee2204402487a3048602c40ca81990ff60f041ef828508a6021c08ec5fd083903de082875e81eb051c00640f18a5205d45ba8a050a4205b419b81a281b729ac0f140b3847e15d411a8237102d01ce1828991036900e60fd862a805709ec015401586da011c0d486110f1d003600a8701001a1c0c5f686ef007202cc03986ca8167005438080ad0dd1024e17b80da80730054380800d0d2a1c0a006c6cb0bda024c37780b30dd20054380800d07da14d43e1827b09ce00e2059c0150e0202b650782b114da2dc41ce4093802a1c0450782b114da0e74318809313aa09b44ec8b1503fe070c11e8750812700543808a0f14da0ac41ce885906b21a7c3298535001a1ba404f86ed051e235c5b187870abe054440b82d90e4e18dc32782f480e705341f6403983ee13f2011c14d0b79005600a86ed001a008c37787d90dd20cec3658623057e2d0c1014023802a1bb414a800d0d9606cc38180230dc61bf43b186e904da1a145388543031e0b4447580b1018602fc05d86f9010a03dc3fc89df010e102c2a786030cd62bac22983ea8047003436580150dda027c37481b30e0609b419d8295039e180c16882df015a1fe401c854f147e1bca00ac023128e005202cc19f0f2d005637e8059004606fc151800d0e06005437c86bb0de606cc377860900e316a41d6805f0842159c2f5826312e5017e08a81b30b66039408988bf025e09bc08e8553147d016637e800d0052008c2d985ed09520164268888d0c0a) (ReplayFast.packedGroup 6 0x168c0ef8005002e215419f8009003e00943028097019a0b0c01d801d005a0bec06b882304a21e14058810511fa07c4026878d0f3a05e410840cd8a02056c0b3816f124a24fc4bf8305084211ec29783ab06fe08242bd402d870a0072012c01f000a042c00b81df10aa0cfc004802d004a108414a87370536167c2cc85a30c1e0d0430081ff0a9e16342b2815505a6208c073874f010a09841d688bf010e0ed4037812e804b167c2cc85eb0c1e142c300401f852a0014085801703be215419f80090b3210ec301897f0bd6042404b86090eb2145c121801f02f2261c012874f08ae0b14355875480bb0b0c42240218802033200ec2c300760bec06b80e10f0a03042024017853600142cf802d004218042c6854f03be005c00e842102160a5413286070eca0b4c07780fd00120e0c02e82f705862f9404284e7120a1d240e0871a80bb042c0ef802d002e00742cf802104ca0a6c00286010b1a181c14a854f05f6094412386bd006a2cc406b8105080201462bc83dd03c900860ef802d002e0074085809d08ee10da00ec5a51412042402e8008803308143b240178032145c002802d021606dc04b885f002d006600b801903be042c2d18515059a0274081401783ea077c002802d021606dc04b85990b461d7401082cd0402143c08180ff0916005c00e801f00a2036407084cd010a030416187af124a1e844c3852908ad00860fa810b0eba077c14a87490032001414d87650042021412782fb04a21e14122871b02e6048453e81d8849f0b0c17b871b088e093a0fac005005a042c0db847683cb0eb43bf41218b3e168c1ff84030652224c129402186d60d8401a8051163610fc246888b05ee029200cc29503be0014085816100321d24555809d0e0e0b0c01d812101ad00660ef8005005a042c0db8477053616340b0850b012e07d400c8b1b03ca1af456b84e080330a6c2c6848b00321ebc0bc898715ae14a43bf84570f420c9c57240198a9e0a7414d82950b32168c14181870042006438d84c501b2034408284df15c90a0e21085990b46131c26683050626006c497888b0f420b0c572800b09bd07d61468005005a042c0db8161012e1f740f2842110390796285829b000a16342a781df0b32168c58d81090d7a007400f84e1048e133406882fb05861c5a0dbc29b0b3e18042c6856502c20dac1b086070d7a10fc58d410b82160a5400281b7005a167c0d980970c02153c13382f50f720f742bc810f0e922d8c59a41b78216068630181fa82170bac30781df007a215419f80090a0200b400282950b3e166414685a30c02153c28585eb0842099c2ba852f04ce1ee417a810f034206da01ec2eb092100b61468295000a00f4016810b03ca077c14e81f50a6a119423380cd0fbe1c6c01d848701b1079629a8748821707ec016403d805a07ec0ef8855067e00242d185ff007a042c08480ff0bd20b3428a410b8c06077c0168005052a215419f8009051a007400f8051127e021408581b78fba0a840f28744807b077c42a833f001217fc301802d000a099c2d1807700fe08041de84710a2a145c2f4853902121c8c48686850ef500b600281df053a0a542cf828d0b4600f4141802d036e0a2c58d81030212039c077805d002e11d4042800907fe036405883ef0c12025c56380c90e921c6c54a84e10c42094a145c02d0909076652a871a836f00b4303803c805b0a5414e81df007a0a0c00285a5036e0a2c07380ef059a0e2414c802d16360424042805d002e00240ec856505ee093c0c78203054b14d438d402d8892108404e843f08fa1d2438d8387070605cc13183ad0406072c3bf819b005a100457f84ea8517040c07f841500ba10fa0dbc0c9052a0a740ef803d0506112414d859f0b46215419f80090c0a025c14c847308de040c07f807f02161d940928421002e06dc28880d907ce094c3c98b210aba161436085fa85070b0c01d81d8807b001401e81618a6a1d7201ec03d00760a5400281df0b32215419f800902c210ec4bf85eb0212121c24487590a2e143c00f80d902f222dc0828aff0e9d05860ef8855067e0024224800502c21d3c130c3ad105a11f43ac842112fd05860ef8855007a00ec00285990b46208c3ac81610802036409284730bfe2b5c1b6844282c30cfc004829508920e243aa847100fe0b4c2888ad713ca0c740b041d984c2038201ec295089200140ef829d0e120b140b9828510aa0cfc004802503b21d3c01e8bdd04c3035c1f48a7e83b30cac3ac897f08422ab2012c43b004a25fc3a789870eb100962018bdc800b016c47e81df01fe0b341138295000a0a2c29e86a70b4614542a78109087600940428261003206240b384210c1e0b143598b3101ae250c2008155006203443a289790e7500c638b80310e19055614a873701a21c22002c05b11fa077c07f82cd044e0a54012808504c2006408481550032016c00281d904cb02743ae41d98d7212340524005883210fc002828482ab021402d80ff044e0bac1628b3101ae250c24883fe804b016c0ef810901fe1064012828b001210e40028490804b077c02d80ff059a055429e802482ab168c1328514804b0a5402d88fd03be042407f829b04c2076404b8361003206240b38419059a089c21085170442142c1278025087e121424580d912860554193828310ee1eba141c87712b9)))) (q (q (ReplayFast.packedGroup 6 0x41c0064103820600320a2c1450019077e21d800c838f10e400641c188660032099c133001904d609a800c80ab0154006405b80b600320a1c143001904f609e800c827f04fc006406180c200320dbc43d001903a6074800c81cf039c00640f981f20032076c0ed001903ae075800c836b17b4307419f8bda11ca0cec5ed0ad9025e3008096832f181c04b419189ca025a0bdc469012d058e236809682bf139c04b415d8c0a025a0adc4a9012d05562e1809682a7171404b40a38276028a089c5b9022505262da8554826f16ec2b7412b85c22e1a08ec42f0a61042e2df84aa81a70f0c256403986d600e2061c1810291020e201887a80af0afc3ea404f8946184201bc5390fd500d615085e302ce042a018c0c9038d009609b800c804300142c540118c06025a007cac9054100160ad8031007a003c008802102f205bc0b3800d036a23c43688745172e18b400289c3138a099c041804f163a084c4cf84210a0224fc182847a80430044007803d00620bac0128021019211fc095847d10a60a3c01a881705ae130c1cd86350c7e2a8c5958331125e0dc4186403582a217f426182d71749009601e800f05d600940104011801e00f4175801111ae0082012c00d08420f4c0ce80d28023047401b400f807a07ec018800d0b8a038c0618057001e0094210843d086a214c23e8035025a0eb413681c3039600cc0088626825b11144d84025801a030c09681fa802318941fe81910bf9003e01e800d0062030c0fd85c501c6195c018803d02a600340618445086a10f444d8011001e26c4181802502ee16a45ad415383f6171401a80e280af04ac06181fb001a015c23f412d8b8a195c07140c38186047609588c8818707ec2e280e30546003401b816f02e605542fe82f50c7a130c05a823313be010438989250eea030c2d48005062e23ac3b8815f0d7e19a43d3802902b900de150829110e617f4317822505ea0bbc09684c30476083201ac2c1008216ac454403185d612440fd8035054617b401887b91192099c041811b06aa090452d4031801a07ec01a85c50062034c21e8639052a11142f383a2806300d408e81fb006e11e401888730f120bd2018c1fb006a1714006811d006e0eac23c83a70962032422e84490972054c12e82f3048208f43008575093e29c428b84e503f617140718639080e0a5458e867b00aa1a0437189b10bce00c4188869882a703243fa835702c500de22e85c50892120c0958153006e15e20b1c41d0c6e17f41e184110ed5054e12e8b610735047600681fb00af171407184210cad00d60fd85ed02b60bac02b819f00420ed4006803501a6108422e85fd16c61072069c5670dc200140848152806b0ed40ce8035023a0f4c22e4035847e05ea010c00d0da21d840cb80050cf61bc4084805b01a60c5c3e788fd0e0a058c01a8707058a0ce406b8b3100421cea0cfc7b91192099c041811b08f206d45e5835482a7159c37080050dc2156c18b405785220034150816f02e2065c14882a102a223841da815302d605c40b7800d01062d8c2898a2f0bda112406483c1089616442eb85010a121364254860109ce067c3708005062e1f3c58e805716b5067e2a582dd138626c20cbc7450a96270c32e85f882c701d43678053030608c20aec5c30c0209542d3415b885617842128b41122a212c2e7837902b618cc15084b7068a10ac45f83ad05da2f2c261415b884a2d0417882ef02560e620aacac90449050612f87f682430a3c06481d48217145c419410983ee0b3a06ac1fd01a903f610582a081ef1c6c4a3874881df119404b40e58dc2038407286e1075a120c09485bd0e8a11f4088871705d604bc1d6811504b62b2c04b84a902b90396370842b001a1ebc31c813f000a1ad433d8b1d0d460cfc5ad40e1889a0032066c42301c9029e58e800c80e30424006405f913e0032026c435001900ee21b800c805b03bc006401f893a297a00ec31302c5006609d83ff0f69005e29a86e4800b0a6c14e8005003a025c0cb829d0536001400e8097002e007c0a08018803f0d743be83670e16182412b401d802e001414e829b003a0a6c002829d003e1a6400b85990bda0a54378814101920bf414685a30a6a0fb43568b6311ae283c1588a6d02ce18c420987e50c8605c40a886a316561abc2658a9d09ee1a0a00fc29d0536001414a86f1002e01ac00ec6030e15005e14e829b000a0a54378801f0d5a005c4528096802f0a6c002829d002e1a64146801f0d5a0a5437887df04da167c2cc85a3003a07cc385802503860f3437d402585fa059c0bb82930d45007e14d8005053a0a54378813f00321c2c17580170d32032417f859f0b32168c00f84210c0a025c2f7811303ae0454354805f0f261a0c224840115c9007e3be82ff0bd6181428b80970bde075c2e0801f0d4601c41968682803f05dc53a83d309760c2c072875a80330bac04e85350dd6028200bc29d0536001414a86f1002e006404b844d114a1ab200cc017053a0a6c00282950de2167c2cc828d0b460064385801d089a1ab200ec8c501ed00660df82fd0d62181435186ad03e6067418482a116c6067a00bc29b000a0a7414a86f10a6a1c2c00b80970c0a06d43564017853a0a6c00282950de20d743be82ff06ce16942cf85ed04ae029c09f82c30d52126c1fd847300fe0062002c2950b32) (q (ReplayFast.packedGroup 6 0x1d5402c8737058206bc0f683770375060e31c818303e71df40cfc29d03e5060e02d81830a89022e0ba808a82f7056c1e3817b064e0fea099c13301d2040a0bbc19f03f5022e022800102ee022c07841f1940e114c42b4171854205c455187970fc610a40f84107827a04cc042408b8da606fc045874f0c7209c4356805b03062ed42a2898903ca041a138c29d03e609c20f8c30b1421022e184832b01a6234c0b88aa311e21f8c312808a837318e4385829d0372014c084417783e201140bb800083630a3c059812f021e06c20bbc8c50eb903c607881750e1103c60ba80f081ab064406a40f1808a00040bb868d05062f5415180f085071cdc294825482ef05dc00086d316720a54222827183ca07160dc81c4820f00b408341f1807a01120dcc13d021105de1428175800a011205fc03d050901160cb804480af02fc02b81b9052e2c42022c011026e01120abc54f012d04de3428000808b011408ec001044e0872022c00102ee055c02280ef02aa0f5c02082270e92235c03d8b6315460b641cd8271012e0bd4085c54f166a15e2022c10b043a14940f886d7023a0a5411d81090d9e0112085c10b0082089c160813702ea1dfa09bc1370bb9042e4a682270f421d241e0828f11ae2d8c0858aa3073609c405b84b70fc612cc145892e823b0874368811d0506235a145c40f0b21042611d81090109090e0a3823b02121b3c04280550772246a113c525044d055e0ab8001002214cc3ae41578486055c0bb41f1861229e20abc1570e9e176413281f104c21b4a141c1710a3e1f92130c1470205097e4a38000843b162c3724177843a05dc008871a82ef000410e824302ee09661368258848700443ae421d800208743b4822797ee05c42f185df085e173c3f2421d843a00020e2c23b021207140384049831e0122035c153052a090c15980b1031e0f92000c0010f5e14d4113800500d5097600682d1071e016c3cf843e83f300b4073843f010a07dc22c405380aa01c4006802d01d610fc22c805303f1085e09f82fb0baa039c1698217001907e60fc84fa844f1d6400087af013a1b8431c813f044d096e13d82bd05f5093e04e81ff814203960ff85d480d71b840a380010f5e18e411381c1038e03945ad8717088a01ac3a24227820601c4075824e81cb07040e38b5b0be207f435182d300b6039c113400180021d64002800103421d6205bc07b05ea0b5c1b140018c1205740008745016e1b8400382bf0e2e080c0c78b51009220443ce80b105b502de0008745052a1dc42a1805f03fa091c5ad8055028606dc03840318a1a142c221400182ba182401885ef0dc20324072828f05d60a840b780010bfa09043208421009a06dc08981d316b602dc280887f0f2e19bc1d5852f138a09a42f9857684830b0c09f810301ce0f8a072c717124a080c0c980cd04aa013e3e2851d0a5e18c2018c6e1027e013c31c8030809f179438b403182ba18242f78031009e064c48b404f84b618240ae85ef0dc204fc3ce81d7064a03943bd8401009e1a8c02d8bdd00e2003417b81b70481039646f80e484b71b8409f85e90a7a13e45ad821f805a040410f82d284ab098c5c0425383261e5a127c05b0d45092e0a182fa848f0b440738084848b050c042424382a60ad2120c02d01d62d6c35181fd00b608b211dc0e705a1071602a80848297066c0a58321092a136a0a5c6750cf2286c3218b2a80a7014c1c68383130a08c2078c0f1038904ee14a85628243016c03840df800e1c6c15f826302e6070c0c78af300922d440a5815281731c6c3bf87af09ee00a406f87570f4216c437280470172100c10a875d0366056c0a385c9063a2b6406c40b989ee02e206fc71b0efe1b9411d81af0e9206b40c7804711c202c406f813b0241037e002875d027e0b0c06f423b835e1d240d6818f0dca011c20180050eba0b0c3e1879111c106562cb83c910460c0200ac1950029085602382c3079d02e601487570f42011c3618749000a08542f7875d02b60b0c3e187a90e621e1405c85c6842b00a40d687570f4217bc0ad815f0d6d084e0d982130eba08543bf423380b618e43858225853a03ac16842158dca04fc16185070429084e3d781b30eba0c243728aa5058605e409f827b05f5084614787d90e91083649087488347068c38442098e3603443a442058f66158a03fc36b00fe08143f4418d8b2a164c0c642018b32029a0abc7590612055a013c401004d068e0d186d283ff039c080821705a5068e1008147015a1d740ef81ff05420a4414785fd0caa040c03881a301d61d64342863900b61ab2100c315181e1f1433c820102ce05dc0b987590ace134401485a906fa1084266874f060a0eb449788dc8403303c2fe86550f8a19e418a82a111ae163c39b82090eb2068c210804d036e0f544c483050a7215ac196874f040211120d1c5a90bd6159c15b81a30405082606488d70e6e0cac0c28685135a1d3c191830b03a2102c1e28755088a15344c48597036e1bda100c60b040628fc0d1ca05034507fe0bb81730ace1d620fdc09704960b3a0cfc38905a104961fb8125033d07d607586ac83cb06dc0f241f381d619f20a2c02d020501160a280450772015405241f181ce03ac36786390d5a00fc02d8249010a05141dc80a483cb01344c440ff81ce049a006c0ff00190406080800c820f) (ReplayFast.packedGroup 6 0x3040b180fe806f00dc027806581c21b92027c42b07b604a409f88bf0dad00de18981bf00520cbc221815f017200c60ba83da805f08c42f1401b836a141c175801b0a2e08b41418339005e00c44cf840b027e013c3a0830f0e760eb42bd82630e0e0b0c01b404f8b5a1144271878d138a013c1d68a5d07a208e4086812e809f078c19185530f7500de0268185094600541e3873b039e0eb40398187012a0b42018c3390a2e00a401b804f05d200c40b6817304a9013e19c85170b5a0bac1e881b113a62f0c02783ad023229ac2b9404f86721c3415b82030aa6094a01bc5ef06720a0c116851705d606140148313006e232c205804d009e1ddc1d6811907a202cc2b9812f024d013e09f82c3063621140278ab902fe1524354404f80ca02140748100806f17bc1758037075a04641e880b3025e258424183d3066900de251801505860614428813501e61e14155402f8da2019c283801b061e17bc19c85170dae0eb408c80cd01660f442b9896114ca29aa00dc5ad0a0e061414880a9009e1c1c066801b0e8211444e285eb08422e840f8885301b5006e06681850052128c1a3873b075a006c0b3813f0bd6108402681b7155a267c169844908aa00dc1018263031e072c2bd857909e200bc1bc8a6a806f128c19e83c9017a00da00dc3ad09460614014821f060a0d3c00d404f85220bac0c280290bde013c0b68115019a17ac210811301561ddc08f8353025e0c14017826f13ce087a055c421030a0c541798167009a232c28089830861013e14885ad05d606142518347015604fc2f584210226074c06b81150406098c0c9804f0cfd035e2d681850bd6108408981b7009a17bc014870d1362035c4a2821e8157251400d4037839e0fec05584df001a086c01b40d78a0206142f5842100520c1454b83d5001a0efc2c380e7039e0b3428a854f09c217dc2fa808505c20ea40438960803706142f58029043e2a5c1c38319065a006c17b82f901ae1752054c6d100ce141c14885ad05d6061401484a302b2102405485eb084201340db8125060a087c10785010dae1b340e9830704a6080a092c42107aa0efc0928b770dad02a60c2815909460cc4210822f0302062436b86d5155a0f2422481cf01520fd2117c1850052087c1828a97065a08bc128873d06861b5a148c18500520c4c148830306120bf41828349061617ac2108387125e0b4c00a8740861706144a2830a8693019c25183c9053a073a06bc0c101ad0d1e00a8158862f0c1410942318842090209cc33f04f608c419b4127978629aa079c139018211ac079812685570c4c18b88af0555000e0168002861f00a4174803084632a5c1184159894600a4174832702b20bca04ac0ab0152040406b809500c9095e116828304ad05b60b68706835b06b41874345848a0a2c4f14341875a235c0b38073862600a4039406780ce1b420cac9210e3501ce185807304e104d601487d2800306540004015802a000205cc1350171007600e8000806f00dc0004035806a0002039c0730001048e0918000807300e400040c3818600020c4c18900010cfe2828000805700ac000433d8c26000215bc2b700010ce62688000866f1324000418183020002198c56700010cb63878000839f073c000432b8dea000218dc823000109e613c8000862f2b0c00043158ac20002189c3f300010c4637f8000861f1adc000430d8d920002185c659000100a60148000861315ac000430389e60002179c37d00010bb62e4800085d30cb400042e38ad2000216fc4ef00010b76363800085b72a7c00042d390720002168cba700010b3e4a98000857324fc00042b5904e0002159c65100010aae1d08000853f0e9400042998c9a000214bc87500010a4e4bf8000852323fc000428b8a760002141c539000109c6265800082ff05fc0004187830e000212fc1350a6d093609a830c848b1504000422d8a7e0002115c4c50001089e2638000843f13340004213899e0002106c4a7000107ee2528000830b16a40004171861e00020a1c4f7000104d62588000823b145c11840f9826a050c2ea808503ee03e41164003843e04d40fd4001830a0a7c00185ad000204740668aa302e21f8c24b85d305d2280a0c2c11d0006000406689ad0456061209bc5990d42091a08ec003042604740a3820d000606cc3ae81df026e0912106c20d0006084e00082130a4a21dc1e98a74841b03d41098137043a16f412f820c8427084c1138000842704dc109800303661d740ef821d028e091631c81f48427000c10980f5026e06cc000852510ee10840ff4213848a000c3048212849718243bf42458c121c6a106c6090e9108063b086f083fb040c03880eb00b61b520fac0710206016c0fa4125882e04941f841fb828602140fb82d2833b0a5c34c4099813201c2018c44300621d5c126819c83db083438d41798c6619ba07cc0f905a503de14a810904fe050c050404585a20b3c01680448117166410082cf008b07f42c040038002000c462804480b30ed452e400381161b9402c8137011604fc070871b0006016400081370116038407b4175826a0912078c153057a2ba4447829501ce091c3c2824a8117057402c4027869a009c1a3405980b205d436940598002022c0ba817901e2011429489870e9e011c56b82b9135a12ec0ad836d060a0c2c24984990d56))) (q (q (ReplayFast.packedGroup 6 0x186416a400d822e1b62001c00300be01cc1a280f90019000e372801305920bac04e824f000603e4122828b0b01000e00180f90029004e19f8049002618e402140138286004c2cd85a3014e006a021c001067e09ec0a186a1008604da024c33f0286091404a4043837a2222012c0cb0001006e2d181fb16f1003614a85430476091c2ea805280030094006801b013e00040d18029800a0682012c00d003600040c2833b00520a545a887aa80370004006833b01c500060068001013e006c15180bf0346009438d826d04b20bd40b589d5021e2c542fe864b0caa04c4034808913d1009604f8535015a0a5422280a7004a071200dc01b00020034021877f01be1c42021c5350e21006e000800d057e001c03a801b0e361c4413181730092070a00dc197027e0ba4175809d0856006c48381210085006e13982eb013a04fc090801a80eb000409f800d057e01e409d807700ea09d43d080a306760e5203cc2e9000204fc00682bf0d2a100c5ee853500870bac01480a104fe158c102859904560884138401b857e001c175833b014209dc13f8563018a0672000c6e5001a000404286e50dae06fc186831d002e0ac45368a0f073a18a42c183d3060a006c2f140018dca010c00680790002021605686cc80fb0a7c004400181920cec01481af061a000418e86dd122202c415d8599063623d203cc079000a1b4a03cc6e5001a14d4039c2eb01ed010e2be8043008b087407a81b30a6a093a021c6950dc9005607282fa801b003400a8043002100060d480008087003400a8043008901960a28256808b06142ec81df0bd6095c01682610439010e0068609002900960e389b08037145c19b4015801a0054012801b058a01cc02180450e921d743bf871b04da235c03d82f5016e05ac16b82d90f962cd44788579034e1a5c281825e808b02b438487070e1a2d8c1588a0f00c9010e02287490eba1b9438d826d11ae051c2018043016e059c28b81090b320bca022c0ad065e032438480450e0d009600a80250037005400d80738a6a07b200dc00d00da03d4119801b00760cac038c19f067901b607a806185d6093a01ac19302d6070a019c3ff0182024a018c3c90c720c02012c1b30345006e1198070802b0034189801b002a00cc01a80250a6a1d243ae877f04ce232446b807b016e059c16b82d90f96145c59a87d104250096039802506260cfc018807d038200ec1a280d4806301cc01280c900620cfc039802502b60c4c01480610562283c536839d0cee18a403680790652062c0c8807d0382071c4cf407d805204840e28599059d01e619f815b037e0f5c1ff80ef064a24cc2c18201060a016c03c406d96c60196536807b0c660b6434d87270c6e157c03e40618e761d3c022c28f16c6235c1588a0f14da104c1ce87e50cee18fc0a8832313ca2caa01bc33f051a162411d81090bbe1b3c02a811c806b005400680170da21b9403980250626185c14781fd0842071c0228599006900ce0068197002b006c00680150066051c01b81b302c100de5f6875d006309940184033802a15f2018c0a10d9e039c0808a9704460cda00ac00d01ea006c18980c90052005401882c3158e1d24108805d04820064210803b038e0ca43d0892f060a00cc13882d302fe061c287870b020a21c4250403381ea0c4c0c6848b03a900c6006801b002a14d410e401581ea0bac13d8139002a02841a2401b801a006c1978313037e00a401880330a6a02e2019c047080618e41218599053a0c6c3c74031802e18e400086e500e6009419786dd141e07f41588a6d08421854497866d049900060ad802901de0c9c000806c8037003400d81b30eba09942be81470a6a185c0fa401b801a0cbc00d81bf158e02e200dc0f505d606fc13d80a1017100560e08002801b003400d8031000a068c0c280050e6e056c00a83410e9d00560398005030a00a418d831506261b4c08380150eaa00cc497830505b60b74141817f03ca262435680ed020500ce0838421052605144c44031801a0014014875d050a14d4189833f00261664084827d014204f404d82c6802709c411383050a2e10ac4898926801b006c0ae82eb006200343a487070856027448380850da10036018801b051e022c38d80130efe1f7c03088bf02521b941198217001a01c417b805303f1004e38d815b00520cbc174801304c6080c0ec8169031e23c40dd86250a9e0204019401380261b94174813f006e18e412e841901d610fc14f870a80c31b9409f8421024202a201bc13f020601c41c4806100aa00dc0c8815f00ca278a054c13f01ca06e2009c2e900520b8c22182df030206440c788e1016205ec1a28013012b05c4109408b80620324175842b013a14d4045809505d6027404286d6812b22fc09481fe811710ac29a82eb013a0ba404a808500521b7431c892f060a089436a8189053e022c1384095851e0f5c17182df029e063c5184085827e07fa032c133010900de0ad80968063006c03980370e9214d40184037803600dc064815b00ca0a3c29a8095065e0ca420282ed0dca04fc0ea4095837e02e2032c07300620192039c15b02be06b201bc037062606fc064827301720eb404a851700e5025614780b307a215cc2a78311031e0aa41568117001e0e6a039c28f0a5e147400782a1073a059c18b80d280cf04fc16182fb0f0a) (ReplayFast.packedGroup 6 0x264143402580020f441e085af051e235c059800f02de13d41cd83b507bd008e0058003000206fc2d781a5051e235c007816702de17f433a863d1656063c011874f000600041d681850bd60a4c28b822d131207342b9840b036215445e1839c8047002c00085af065e050c023832103d213b41288003030a17ac1498517045a26242bd840b07560e72010c0030369007e0018017067206142f5818303c9005e001875d0a6a000c0058265002e006614e81c4802f000c00586390d5a07d402d8249020d004e00180be801b0004133852d11920bbc0878bfc801700040068021007a087400b85af0016283c53682b103a20054009831f0dba0dcc3f2815501de05440ab84d8802b000450781d1003e1f92009c001043a00341588a0f14da0e7433b867103a216bc00583730fca09340a7801f02a2245419084d90842156420989df03fa04a417a82f1022e1c9a006c0030da5002e001857c800f002c1694003800600340cb4003800200341758007002a004c2ab81d70032098c0b98203039615e40cc808d00060ccc52c84af0cce161408d89ae8007000c12540198002155c0df86090046082200ac00d0089004e563800d00d9001e00085af001a000c00a80130aae0094003870d063e2bf400c8a58800f000400385af0006182400085570efe1d2418f8afd14b20a9c26e4025801a00540098ac7029a182401280010aae16bc00185cd0bca1c3418f836915fa006626e82a70e0e0afc0f04015801a004c0a680150e26179456386090f41005600a8ac7029a182438d82c300ba006200ac609029a0054012c5e50e3500560a682eb014200cc2ea4013801a004c3048ac70dc9004e006860905d603d4009824f0e35004e30486e504f603d417580a0801b004c0ae800d0026005401282bf006900960008003002a002c0068013004a1b9455586cc804b00040a98003052a017c35f8543088a18e4012823b021201f406381750baa0154025835d0776029200ac015001b004c0ae80010026000c1758027005a002c017800d04e6010a006c0010e92082438d8559001a0002017c00100060bac3bf873b0e1a2aac068819b152a25642ac81170db20e5c04389350386042409b851702ce168c113402d81c200b41398001027e0b0c001806705f61e841288785153a014407384490a9e1db404b402d80061dfc070852d005d009e00982eb004e00fc1d680010da21b34565800d83362a544ac8c090019009e00080030b5e0bac01386d7075a01bc37286d10a5a10b4536842507a206c402c8636804f1b94001804e8027141c001802d00ae009c00980490835009e00085b50aae12040294013800216d42ab848100061cec0138241084206dc026811310a2140400983ab13060dcc3df40138002155c42180130af1015e175833906621084030862300ad01860008557075a2ab42bc848308aa023c0978001046a08dc26940578002000c39d81d70e1a09ec19f85e5045207dc3e1402d800600b400085b50aae120436b8053875a29a42bc852f0a3a082c0e8402d8002141c016803f15660dd436e402d8002141c19884210aae0bac01f83ad117e15e404786d1005a000201fc0030dad00b60eb80010b6a0464095865e805703b405740278002155c068870d000216d42ab8481075a29a42bc806f0a5e147413481790e29004e14780fc8007000c304800302ba004c0138001057e001c09f80530c460124389845106f60abc2db40278026000c0ae802b00060bac09f8027009200b421081b7009a00fa016c1850bd60a4c081822d005a26c2024c0010aae012201fc0010b5e155c240832f02da1c1c4d88401022614040be82e107b21e4c2978a23007d009e00082c3008e050c09f8003108a12f4128802b0aae16bc0c2832f090215d42bc85170a3a14bc1d385eb0c66009c2108675060a24bc190803f86e6135a015c00305d600ac19880010aae108419c8185036e013401f81491596120c23e857902220b2a01fc9b103f6007431c81f28027000c304800302ba015c0098001054616d41758557090200fc36e845106f621bc50a85b7047a045c17285d307b22214331403f8002000c198803f084201340db86dd14320524096405780260dd400140498292098c2bc401b8b96061448040138002004c36681d70da1004e00181850286006c3688013009206dc2c081fb050625141134049830a17ac149822d0b01006e0a18003030a0acc19880490b36013400d403580ae0002001c003032e00040018061006a01a4039871b04c6075c2ab8749057e020c3d0820303b215d40c78199010214bc28e881107f202c42db40738006085403040698006065c000806100561c6c00180f503ae16f43a440618dca00d6001853500d9000e0008003006a001c15f850700af054c3624035806a14d43a481950002000c01a8535027e050c161804700ba12f43c2828101ce12841238b190b460a6c18d870a80a7100407d40358002000c175802b00a6010c38d87490412256454a823f022e075c17383970cc600d42fe40538002000c015813f057e141c0a982fb04ee015c2ea4043827e018201fc14304f60cfc15e81e7035605d412d40158a0e03c2001c0170005004e2a4801302fe061c1b34013805a15241b58143002601fc1b38785007e081c0f44013805a0dac0a1820d02ca0a6c12382811112)) (q (ReplayFast.packedGroup 5 0x1400387b904ce0bd4004800d021e009428e852f02520a3c46b8b63001e05bc3e58b35073a1f1401086730efe0934013801d125e006420685aa8013043c13381b30062009429687a10e9203bc0aa8b630216025a003c0070012004438d800b002a1084497401180060324002826d13aa09644ec8c0f021e2c542fe864b0c7a04c40488089005a15e40e480b500362442005c003000a002c003871b056229b43f2814f0242089434c40098006001c0d980050022071c0e0800904da275412c89d9021e02b43d08b1501de055432580970262153c32740098e361c4c4d882b1141e29b401580ef02aa074401181670c7200243be40118006001400581b3002602b400887a08027000c002800b000e06cc3898011805603bc0084007867e000c00280070c72004c21081c7038224bc00480150076067c385401581920ac45078a6d073a005433880170499000603580008017051c00540338246002a018c041001500be00080cf001500b6135800080570ffc00540278806002a012cbfd0001008e499800a80432984000401f8582002a00ec0470015006e26a8000803303640054017863e0002009c00b000e000c00281470c72048400980190e15004e0058001000600140a381210c7216bc1e0833f0562283c01b83730b2207142d18599052a0a7437882fd00f609c410c81430d05001e000800b0b5e001c25f87a1051e235c1588a0f14da0e7431f861b02a22caa003c00b000600140a3833f03660ffc0778155126618e400881c70382001c004c05b06560022008c00b02aa24cc31c8121000f00c417f83f08007000c0098007002e1c240ef8011000206142ab82b70bd5004e00180170509001e00b801300060004384800707ae008400d820303361cdc14a815302ed006e001833108420794497830500e20ae2003c0010006002c3848755000e080c010818f0336055439b829516d5001e0018001030a0ce419881e5036e07ec003800b00060cc40f281fb06721d540c28709065e100400e801f0e6e006c45c877d01860a6401c80550511007e00085af0295005e00f80170016051c0ef80110006061403285ea803f007c00b8003001606140df8023084207940fd8283004a0f5c497830505720a5c13c82db02ce061c20281dd03b6235c3be80dd01761cda012c0030016140401081a5051e235c007816702de1a3c15c830501a611ec4e283b508bd008e001800100460f040c285af0bd60a4c28b822d13120f4420580250e6e009c3a7831f0fda0eb403184ed08a601bc29140278006002c1608143008e0ad4013818706ce2aec05d83cb0055009e0058003058207ac0f781ab020e) (ReplayFast.packedGroup 1 0x8029000500060038003000a05041528003000e1ee413382f503660014004800d00161d2400f815300660004017400b8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h10 h26 h28 h30 h33 h42 h44 h52 h56 h58 h60 h64 h90 h93 h94 h95 h106 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u42 (R u26 (R u10 Z450 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z459 10) 26) 42)
  have u2 := (R u42 (R u26 (R u10 Z460 10) 26) 42)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R u93 Z1064 93),Z2258,(R (R Z3263 u95 95) u125 125)⟩,⟨(R u71 Z331 71),Z1225,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨(R Z700 u74 74),(R u101 (R u65 Z1703 65) 101),Z2700,(R Z3978 u14 14)⟩,⟨Z897,(R u101 Z1932 101),(R u57 Z2921 57),Z4113⟩⟩,⟨⟨(R u65 Z71 65),Z1115,Z2329,Z3327⟩,⟨(R u71 Z368 71),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2511 u33 33),Z3825⟩,⟨(R u71 Z742 71),(R (R Z1787 u3 3) u33 33),Z2760,Z4002⟩,⟨(R Z940 u3 3),(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121),Z4145⟩⟩,⟨⟨Z184,(R u7 Z1149 7),(R Z2377 u106 106),Z3427⟩,⟨Z526,Z1428,Z2573,Z3926⟩,⟨Z797,Z1858,Z2797,Z4042⟩,⟨Z971,(R u57 (R u42 Z2067 42) 57),(R u121 Z3036 121),Z971⟩⟩,⟨⟨Z293,Z1194,Z2409,Z3551⟩,⟨(R Z598 u74 74),Z1571,Z2633,(R Z3954 u12 12)⟩,⟨(R u65 Z851 65),(R u101 Z1892 101),Z2843,Z4080⟩,⟨Z1015,(R (R Z2194 u44 44) u171 171),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z1015⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1088,(R (R Z2275 u106 106) u124 124),(R u128 Z3306 128)⟩,⟨(R u7 Z339 7),(R Z1233 u120 120),(R u128 Z2469 128),Z3690⟩,⟨(R (R Z704 u74 74) u94 94),(R u42 Z1726 42),(R u37 Z2714 37),Z3984⟩,⟨Z909,(R u101 Z1937 101),(R u57 Z2925 57),Z4119⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1124 u94 94),(R u42 Z2340 42),Z3353⟩,⟨(R u65 Z427 65),(R (R Z1363 u28 28) u155 155),(R u121 Z2525 121),Z3870⟩,⟨Z758,Z1813,(R u56 Z2766 56),Z4007⟩,⟨Z947,Z2022,(R u121 Z2977 121),Z4151⟩⟩,⟨⟨Z190,(R u71 Z1167 71),Z2382,Z3470⟩,⟨Z538,(R (R Z1444 u90 90) u124 124),Z2590,Z3938⟩,⟨Z801,Z1868,(R Z2801 u120 120),Z4048⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u121 Z2106 121),(R u121 Z3040 121),(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z305 7),(R u56 Z1198 56),Z2420,Z3611⟩,⟨Z629,(R Z1579 u29 29),Z2643,(R Z3960 u14 14)⟩,⟨Z865,(R u101 Z1899 101),(R Z2853 u120 120),Z4090⟩,⟨Z1019,Z2203,(R u128 Z3198 128),Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1099 u150 150),(R u37 Z2290 37),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨(R u7 Z343 7),(R u57 (R u26 Z1244 26) 57),Z2483,Z3756⟩,⟨(R u7 Z714 7),Z1751,(R u101 Z2742 101),Z3989⟩,⟨Z918,(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4123⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),(R Z1128 u94 94),Z2358,Z3382⟩,⟨Z493,(R Z1388 u95 95),Z2541,Z3902⟩,⟨(R (R Z780 u12 12) u14 14),Z1819,Z2770,Z4012⟩,⟨Z954,(R u56 Z2030 56),(R u60 (R u57 Z3002 57) 60),Z4157⟩⟩,⟨⟨Z284,Z1182,Z2388,Z3489⟩,⟨Z579,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2594,(R Z3943 u12 12)⟩,⟨(R u1 Z814 1),(R u37 Z1876 37),(R u56 Z2807 56),Z4068⟩,⟨Z1002,(R u42 (R u10 Z2126 10) 42),(R u57 Z3111 57),Z1002⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u56 Z1202 56),Z2430,Z3635⟩,⟨(R u93 Z637 93),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2676,(R Z3967 u14 14)⟩,⟨(R u26 Z873 26),(R u37 Z1906 37),(R u56 Z2863 56),Z4102⟩,⟨Z1023,Z2217,Z3227,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1106,(R u101 Z2311 101),Z3321⟩,⟨(R u71 Z363 71),(R u121 Z1277 121),(R u57 Z2497 57),Z3811⟩,⟨(R u7 Z723 7),(R Z1760 u106 106),(R u56 Z2754 56),Z3994⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),(R u121 Z2934 121),Z4131⟩⟩,⟨⟨Z180,(R u7 Z1139 7),Z2370,Z3388⟩,⟨Z520,(R Z1392 u95 95),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3916⟩,⟨Z790,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2784,Z4037⟩,⟨Z966,Z2055,(R u57 Z3012 57),Z966⟩⟩,⟨⟨Z289,Z1187,Z2401,Z3505⟩,⟨(R Z594 u74 74),Z1559,(R (R Z2616 u52 52) u179 179),(R Z3949 u12 12)⟩,⟨(R u65 Z840 65),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2813 56),Z4073⟩,⟨Z1009,Z2185,Z3158,Z1009⟩⟩,⟨⟨(R u71 Z322 71),Z1213,Z2444,Z3651⟩,⟨Z680,(R u128 Z1652 128),(R (R Z2694 u120 120) u124 124),(R Z3972 u14 14)⟩,⟨(R u26 Z882 26),(R u37 Z1911 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4107⟩,⟨(R u93 Z1054 93),Z2221,(R (R Z3234 u64 64) u191 191),(R u93 Z1054 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u93 Z1067 93),Z2267,(R u128 Z3293 128)⟩,⟨(R u71 Z332 71),(R Z1230 u120 120),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨(R (R Z701 u74 74) u94 94),(R u101 (R u65 Z1704 65) 101),(R u37 Z2703 37),(R Z3979 u14 14)⟩,⟨Z902,(R u101 Z1933 101),(R u57 Z2922 57),Z4116⟩⟩,⟨⟨(R Z87 u74 74),Z1118,(R u42 Z2330 42),Z3328⟩,⟨(R u71 Z370 71),Z1341,(R u121 Z2516 121),Z3854⟩,⟨(R u71 Z746 71),(R (R Z1788 u3 3) u33 33),Z2762,Z4004⟩,⟨(R Z943 u3 3),(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121),Z4146⟩⟩,⟨⟨Z185,(R u71 Z1158 71),(R Z2378 u106 106),Z3430⟩,⟨Z529,Z1437,Z2579,Z3928⟩,⟨Z798,Z1865,Z2798,Z4043⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u57 (R u42 Z2070 42) 57),(R u121 Z3037 121),(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z295 u69 69),(R u56 Z1195 56),Z2411,Z3608⟩,⟨Z599,Z1572,Z2639,(R Z3955 u12 12)⟩,⟨(R u65 Z856 65),(R u101 Z1895 101),Z2845,Z4083⟩,⟨Z1016,(R (R Z2195 u44 44) u171 171),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1089,Z2276,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨(R u7 Z340 7),(R Z1234 u120 120),(R u128 Z2473 128),Z3696⟩,⟨Z705,(R u42 Z1729 42),(R u101 Z2729 101),Z3986⟩,⟨(R Z911 u90 90),(R u101 Z1938 101),(R u57 Z2926 57),Z4120⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1125,(R u42 Z2341 42),Z3359⟩,⟨(R u65 Z430 65),(R (R Z1364 u28 28) u155 155),(R u121 Z2529 121),(R Z3896 u12 12)⟩,⟨Z768,Z1814,(R u56 Z2767 56),Z4009⟩,⟨Z948,(R u56 Z2025 56),Z2999,Z4152⟩⟩,⟨⟨Z191,(R u71 Z1171 71),Z2383,Z3471⟩,⟨Z541,(R (R Z1446 u90 90) u124 124),Z2591,(R (R Z3939 u12 12) u14 14)⟩,⟨Z802,Z1869,(R Z2802 u120 120),Z4049⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u121 Z2109 121),(R u121 Z3041 121),(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z306 7),Z1199,Z2421,Z3613⟩,⟨(R u93 Z631 93),Z1606,Z2644,(R Z3961 u14 14)⟩,⟨(R u26 Z866 26),(R u101 Z1901 101),(R Z2855 u120 120),Z4092⟩,⟨Z1020,Z2209,(R (R Z3209 u94 94) u125 125),Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1100 u30 30) u150 150),(R Z2299 u173 173),Z3317⟩,⟨(R u7 Z344 7),(R u57 Z1250 57),Z2488,Z3757⟩,⟨(R u7 Z716 7),Z1754,(R u101 Z2745 101),Z3991⟩,⟨Z919,Z1957,(R u121 Z2930 121),Z4128⟩⟩,⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),Z1129,Z2359,Z3384⟩,⟨Z512,(R Z1389 u95 95),Z2548,Z3906⟩,⟨Z785,Z1825,Z2771,Z4015⟩,⟨Z958,(R u56 Z2031 56),(R u60 (R u57 Z3003 57) 60),Z4160⟩⟩,⟨⟨Z285,Z1183,Z2389,Z3491⟩,⟨Z580,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2606,(R Z3945 u12 12)⟩,⟨(R u1 Z821 1),(R u37 Z1879 37),(R u56 Z2808 56),Z4069⟩,⟨Z1003,(R u42 (R u10 Z2135 10) 42),(R u57 Z3116 57),Z1003⟩⟩,⟨⟨(R u71 Z319 71),Z1203,Z2432,Z3641⟩,⟨(R u93 Z641 93),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2677,(R Z3968 u14 14)⟩,⟨(R u26 Z875 26),(R u37 Z1907 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4103⟩,⟨(R (R Z1047 u5 5) u29 29),Z2218,Z3231,(R (R Z1047 u5 5) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1108,(R u101 Z2317 101),Z3322⟩,⟨(R u71 Z365 71),(R u121 (R u93 Z1279 93) 121),(R u57 Z2499 57),Z3820⟩,⟨(R u7 Z725 7),(R Z1763 u106 106),(R u56 Z2755 56),Z3997⟩,⟨Z926,(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121),Z4140⟩⟩,⟨⟨Z181,(R u7 Z1143 7),Z2371,Z3390⟩,⟨Z522,(R Z1393 u95 95),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3919⟩,⟨Z791,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2786,Z4038⟩,⟨Z967,(R Z2058 u120 120),(R u57 Z3013 57),Z967⟩⟩,⟨⟨Z290,(R u56 Z1189 56),Z2404,Z3506⟩,⟨(R Z595 u74 74),Z1560,(R (R Z2618 u52 52) u179 179),(R Z3950 u12 12)⟩,⟨(R u65 Z843 65),(R u101 Z1889 101),(R u56 Z2815 56),Z4074⟩,⟨Z1011,Z2188,Z3166,Z1011⟩⟩,⟨⟨(R u71 Z327 71),Z1219,Z2450,Z3661⟩,⟨Z682,(R (R Z1653 u94 94) u95 95),(R (R Z2695 u120 120) u124 124),(R Z3973 u14 14)⟩,⟨(R Z887 u2 2),(R u37 Z1913 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4108⟩,⟨Z1056,Z2222,(R (R Z3235 u64 64) u191 191),Z1056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1072 u69 69),(R (R Z2270 u106 106) u124 124),(R u128 Z3294 128)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1231 u120 120),(R u128 Z2464 128),Z3670⟩,⟨(R Z702 u94 94),Z1712,(R u37 Z2706 37),Z3980⟩,⟨Z903,(R u101 Z1934 101),(R u57 Z2923 57),Z4117⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1121,Z2332,Z3351⟩,⟨Z386,Z1353,(R u121 Z2519 121),Z3866⟩,⟨(R u71 Z749 71),(R (R Z1791 u3 3) u33 33),(R u56 Z2764 56),Z4005⟩,⟨Z944,(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121),Z4147⟩⟩,⟨⟨Z186,(R u71 Z1161 71),(R Z2380 u106 106),Z3443⟩,⟨Z531,(R (R Z1442 u90 90) u124 124),Z2588,Z3930⟩,⟨Z799,Z1866,Z2799,Z4044⟩,⟨(R (R Z993 u52 52) u148 148),(R u57 Z2076 57),(R u121 Z3038 121),(R (R Z993 u52 52) u148 148)⟩⟩,⟨⟨(R Z296 u69 69),Z1196,Z2414,Z3609⟩,⟨(R (R (R (R Z620 u5 5) u9 9) u14 14) u29 29),(R Z1574 u29 29),Z2641,(R Z3958 u12 12)⟩,⟨Z859,(R u101 Z1896 101),Z2847,Z4084⟩,⟨Z1017,Z2197,(R u128 Z3195 128),Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1097 u30 30) u150 150),(R u37 Z2278 37),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨(R u7 Z341 7),Z1235,(R u128 Z2475 128),Z3752⟩,⟨(R u7 Z710 7),(R (R Z1735 u2 2) u33 33),(R u101 Z2732 101),Z3987⟩,⟨(R Z914 u90 90),(R u101 Z1939 101),(R u57 Z2927 57),Z4121⟩⟩,⟨⟨Z141,(R Z1126 u94 94),Z2343,Z3372⟩,⟨(R u65 Z431 65),(R (R Z1365 u28 28) u155 155),(R u121 Z2532 121),(R Z3898 u14 14)⟩,⟨Z778,Z1817,(R u56 Z2768 56),Z4010⟩,⟨Z950,(R u56 Z2028 56),(R u60 (R u57 Z3000 57) 60),Z4153⟩⟩,⟨⟨Z247,(R u71 Z1174 71),Z2385,Z3475⟩,⟨Z545,(R u93 Z1490 93),Z2592,(R Z3940 u12 12)⟩,⟨Z803,Z1870,(R Z2805 u120 120),Z4066⟩,⟨Z997,(R Z2112 u106 106),(R u57 Z3106 57),Z997⟩⟩,⟨⟨(R u7 Z315 7),(R u56 Z1200 56),Z2427,Z3632⟩,⟨Z632,Z1614,Z2645,(R Z3963 u14 14)⟩,⟨Z868,(R u101 (R Z1904 u69 69) 101),(R Z2856 u120 120),Z4094⟩,⟨Z1021,Z2211,Z3211,Z1021⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1103,(R u101 Z2304 101),Z3318⟩,⟨(R u71 Z361 71),(R u121 (R u93 Z1274 93) 121),(R u57 Z2490 57),Z3774⟩,⟨(R u7 Z720 7),Z1757,(R Z2748 u125 125),Z3992⟩,⟨Z921,Z1958,(R u121 Z2932 121),Z4129⟩⟩,⟨⟨Z178,(R u7 Z1135 7),Z2365,Z3385⟩,⟨(R (R (R Z514 u3 3) u9 9) u12 12),(R Z1390 u95 95),Z2551,Z3910⟩,⟨Z787,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2773,Z4016⟩,⟨Z961,Z2033,(R u57 Z3010 57),Z4161⟩⟩,⟨⟨Z287,Z1184,Z2392,Z3500⟩,⟨Z591,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2613,(R Z3947 u12 12)⟩,⟨(R u1 Z827 1),(R u37 Z1880 37),(R u56 Z2810 56),Z4071⟩,⟨Z1004,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u57 Z3117 57),Z1004⟩⟩,⟨⟨(R u71 Z320 71),Z1209,Z2434,Z3644⟩,⟨(R u93 Z644 93),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2683,(R Z3969 u14 14)⟩,⟨Z877,(R u37 Z1908 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4104⟩,⟨Z1050,Z2219,(R (R Z3232 u64 64) u191 191),Z1050⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1109,(R u101 Z2320 101),Z3323⟩,⟨(R u71 Z366 71),(R u121 (R u93 Z1280 93) 121),(R u57 Z2503 57),Z3823⟩,⟨(R Z728 u143 143),Z1765,(R u56 Z2757 56),Z3998⟩,⟨Z932,(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121),Z4141⟩⟩,⟨⟨Z182,(R u7 Z1146 7),Z2375,Z3424⟩,⟨Z523,Z1425,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3920⟩,⟨Z795,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2788,Z4039⟩,⟨Z969,(R Z2061 u120 120),(R u57 Z3014 57),Z969⟩⟩,⟨⟨Z291,(R u56 Z1191 56),Z2406,Z3519⟩,⟨(R Z596 u74 74),Z1562,(R (R Z2619 u52 52) u179 179),(R Z3952 u12 12)⟩,⟨(R u65 Z845 65),(R u101 Z1890 101),Z2824,Z4077⟩,⟨Z1012,(R (R Z2191 u44 44) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1012⟩⟩,⟨⟨(R u71 Z328 71),Z1220,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z687,(R u101 (R u65 Z1692 65) 101),(R (R Z2698 u120 120) u124 124),(R Z3974 u14 14)⟩,⟨Z891,(R u37 Z1915 37),(R u57 Z2919 57),Z4109⟩,⟨(R u93 Z1058 93),Z2254,(R (R Z3236 u64 64) u191 191),(R u93 Z1058 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1076,(R (R Z2272 u106 106) u124 124),(R u128 Z3300 128)⟩,⟨Z334,(R Z1232 u120 120),(R u128 Z2467 128),Z3689⟩,⟨(R (R Z703 u74 74) u94 94),(R u42 Z1723 42),(R u37 Z2712 37),Z3982⟩,⟨Z906,(R u101 Z1936 101),(R u57 Z2924 57),Z4118⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1123 u94 94),(R u42 Z2335 42),Z3352⟩,⟨(R u65 Z424 65),Z1358,(R u121 Z2523 121),Z3868⟩,⟨(R Z754 u95 95),Z1799,(R u56 Z2765 56),Z4006⟩,⟨Z945,Z2011,(R (R u121 Z2945 121) u125 125),Z4148⟩⟩,⟨⟨Z187,(R u71 Z1165 71),(R Z2381 u106 106),Z3469⟩,⟨Z535,(R (R Z1443 u90 90) u124 124),Z2589,Z3936⟩,⟨Z800,Z1867,(R Z2800 u120 120),Z4045⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u121 Z2102 121),(R u121 Z3039 121),(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z304 7),(R u56 Z1197 56),Z2418,Z3610⟩,⟨(R u93 Z628 93),(R Z1577 u29 29),Z2642,(R Z3959 u12 12)⟩,⟨Z864,(R u101 Z1898 101),Z2850,Z4088⟩,⟨Z1018,Z2201,(R u128 Z3196 128),Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1098 u30 30) u150 150),(R u37 Z2284 37),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨(R u7 Z342 7),(R u57 (R u26 Z1239 26) 57),(R u128 Z2478 128),Z3753⟩,⟨(R u7 Z713 7),Z1750,(R u101 Z2736 101),Z3988⟩,⟨Z917,(R u101 Z1940 101),(R u57 Z2928 57),Z4122⟩⟩,⟨⟨Z160,(R Z1127 u94 94),(R u42 Z2346 42),Z3375⟩,⟨(R Z436 u74 74),Z1381,Z2537,Z3900⟩,⟨(R (R Z779 u12 12) u14 14),Z1818,(R u56 Z2769 56),Z4011⟩,⟨Z952,Z2029,(R u60 (R u57 Z3001 57) 60),Z4156⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),(R Z1177 u95 95),Z2386,Z3488⟩,⟨Z577,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2593,(R Z3941 u12 12)⟩,⟨Z811,(R u37 Z1873 37),Z2806,Z4067⟩,⟨Z999,(R u42 (R u10 Z2124 10) 42),(R u57 Z3110 57),Z999⟩⟩,⟨⟨(R u7 Z316 7),(R u56 Z1201 56),Z2429,Z3633⟩,⟨(R u93 Z635 93),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2646,(R Z3965 u14 14)⟩,⟨(R u26 Z869 26),Z1905,(R u56 Z2862 56),Z4100⟩,⟨Z1022,Z2214,Z3226,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1105,(R u101 Z2307 101),Z3319⟩,⟨(R u71 Z362 71),(R u121 Z1276 121),(R u57 Z2493 57),Z3810⟩,⟨(R u7 Z722 7),(R Z1759 u106 106),Z2753,Z3993⟩,⟨Z922,(R u37 (R u7 Z1962 7) 37),(R u121 Z2933 121),Z4130⟩⟩,⟨⟨Z179,(R u7 Z1137 7),Z2369,Z3386⟩,⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z1391,Z2560,Z3914⟩,⟨Z788,(R (R Z1841 u52 52) u164 164),Z2778,Z4035⟩,⟨Z964,Z2050,(R u57 Z3011 57),Z4167⟩⟩,⟨⟨Z288,(R u56 Z1186 56),Z2394,Z3501⟩,⟨(R Z593 u74 74),Z1558,(R (R Z2615 u52 52) u179 179),(R Z3948 u12 12)⟩,⟨(R Z833 u145 145),(R u37 Z1885 37),(R u56 Z2811 56),Z4072⟩,⟨Z1008,Z2170,(R Z3129 u29 29),Z1008⟩⟩,⟨⟨(R u71 Z321 71),Z1210,Z2435,Z3645⟩,⟨(R Z647 u69 69),(R u128 Z1650 128),Z2689,(R Z3970 u14 14)⟩,⟨(R u26 Z879 26),(R u37 Z1910 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4106⟩,⟨(R u93 Z1051 93),Z2220,(R (R Z3233 u64 64) u191 191),(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1112,(R Z2325 u125 125),Z3324⟩,⟨(R u71 Z367 71),(R u26 (R u10 Z1296 10) 26),(R u57 Z2506 57),Z3824⟩,⟨(R u71 Z733 71),Z1773,Z2758,Z4000⟩,⟨Z935,(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121),Z4142⟩⟩,⟨⟨Z183,(R u7 Z1148 7),(R Z2376 u106 106),Z3425⟩,⟨Z525,Z1426,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3924⟩,⟨Z796,Z1847,Z2796,Z4040⟩,⟨Z970,Z2064,(R u57 Z3015 57),Z970⟩⟩,⟨⟨Z292,Z1193,Z2408,Z3545⟩,⟨Z597,Z1563,Z2626,(R Z3953 u12 12)⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),Z2832,Z4078⟩,⟨Z1014,(R (R Z2193 u44 44) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1014⟩⟩,⟨⟨(R u71 Z330 71),Z1222,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨(R (R Z699 u74 74) u94 94),(R u101 (R u65 Z1698 65) 101),(R (R Z2699 u120 120) u124 124),(R Z3975 u14 14)⟩,⟨Z894,(R Z1931 u166 166),(R u57 Z2920 57),Z4112⟩,⟨(R u93 Z1060 93),Z2256,(R u128 Z3245 128),(R u93 Z1060 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
