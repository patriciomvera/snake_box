import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2289522 : Store4 := (node (node (node (node (node (lf 155653) (lf 97318121824393) (lf 139103053766813) (lf 3260747)) (node (lf 2951695242168969035784) (lf 450611) (lf 1071984270166769830) (lf 139654083887216)) (node (lf 84122774184073) (lf 35738289045536) (lf 69826438291503) (lf 84122774184073)) (node (lf 123705863954589) (lf 62128917192781) (lf 141304359002337) (lf 123705863954589))) (node (node (lf 10000343173) (lf 129754184630412) (lf 69825364451415) (lf 3252619)) (node (lf 84672462880915) (lf 12282282134) (lf 7584161833) (lf 84672462880915)) (node (lf 1286173) (lf 117111747322053) (lf 62129856913457) (lf 1286173)) (node (lf 2617548835) (lf 1080978823225868432) (lf 3260675) (lf 2617548835))) (node (node (lf 9740061028098951421956) (lf 12819226795) (lf 53332622835744) (lf 138549740404776)) (node (lf 117108525670533) (lf 4362592311) (lf 1925227) (lf 117108525670533)) (node (lf 6375858207) (lf 468418346611163204) (lf 132506789224625) (lf 6375858207)) (node (lf 1368103) (lf 51682885550102) (lf 3227925) (lf 1368103))) (node (node (lf 10537246853) (lf 11879702697) (lf 7315677221) (lf 131954281152576)) (node (lf 118208171548823) (lf 106115691372703) (lf 13429788193594314408012) (lf 118208171548823)) (node (lf 53328528793625) (lf 1925325) (lf 1024060) (lf 53328528793625)) (node (lf 127005875314855) (lf 119311307448473) (lf 3162411) (lf 127005875314855)))) (node (node (node (lf 1204357) (lf 8560081976655523119240) (lf 123709890863261) (lf 3211601)) (node (lf 14026940553) (lf 417811) (lf 1908841) (lf 14026940553)) (node (lf 7969714099905612644488) (lf 106115624206496) (lf 140203907735787) (lf 7969714099905612644488)) (node (lf 88521223381137) (lf 62128917192721) (lf 141304358772929) (lf 88521223381137))) (node (node (lf 11074117765) (lf 3288719403) (lf 123710025195735) (lf 1245208)) (node (lf 15944596496389) (lf 4228358187) (lf 7584161865) (lf 15944596496389)) (node (lf 121506572181645) (lf 116561924366468) (lf 508967238281003056) (lf 121506572181645)) (node (lf 3615787041520735256611) (lf 12470404365078758055954) (lf 3350935) (lf 3615787041520735256611))) (node (node (lf 92918464454789) (lf 16040583343) (lf 123709890896033) (lf 1736788)) (node (lf 47830433718291) (lf 35738356211759) (lf 495455339820105770) (lf 47830433718291)) (node (lf 12819112095) (lf 128107668906183) (lf 9445818464107209818288) (lf 12819112095)) (node (lf 30239724216359) (lf 122060287959190) (lf 3277079) (lf 30239724216359))) (node (node (lf 385055) (lf 132503030849705) (lf 59380608024612) (lf 131954818023496)) (node (lf 118209782210711) (lf 140200551833775) (lf 139104396091597) (lf 118209782210711)) (node (lf 53328528777241) (lf 7315529805) (lf 69826438225983) (lf 53328528777241)) (node (lf 1035927981531652258) (lf 977398781112287384) (lf 3178801) (lf 1035927981531652258)))) (node (node (node (lf 1089541) (lf 7181000739) (lf 8265136760400524181660) (lf 3277151)) (node (lf 7674638256168252833928) (lf 34088551858198) (lf 7047274537) (lf 7674638256168252833928)) (node (lf 972865490711117960) (lf 140750441808032) (lf 140203907735727) (lf 972865490711117960)) (node (lf 123705863938193) (lf 132505178579145) (lf 141303419248833) (lf 123705863938193))) (node (node (lf 13221798021) (lf 7449468971) (lf 140202699612375) (lf 139648178307096)) (node (lf 10182728842672787832836) (lf 32988704620570) (lf 132506789404873) (lf 10182728842672787832836)) (node (lf 990879889489035404) (lf 179227241021511) (lf 141303419363565) (lf 990879889489035404)) (node (lf 93469629776035) (lf 5704925204) (lf 3326217) (lf 93469629776035))) (node (node (lf 110511187435657) (lf 62126769446959) (lf 9445746397715736690848) (lf 1966192)) (node (lf 47832446984211) (lf 4228309039) (lf 130857723322538) (lf 47832446984211)) (node (lf 12819095703) (lf 8560226109437932765320) (lf 811059) (lf 12819095703)) (node (lf 56628540203047) (lf 123709622509781) (lf 3326235) (lf 56628540203047))) (node (node (lf 11678236816) (lf 16174686377) (lf 61029808365639) (lf 131955757547606)) (node (lf 18143619768341) (lf 1581121) (lf 62129856929895) (lf 18143619768341)) (node (lf 35736342700049) (lf 15906513101) (lf 69826371108926) (lf 35736342700049)) (node (lf 26940786663433) (lf 51683154083866) (lf 3350935) (lf 26940786663433)))) (node (node (node (lf 2483200005) (lf 15771984035) (lf 53332690034719) (lf 3211631)) (node (lf 5570207763) (lf 105015642742935) (lf 7047274569) (lf 5570207763)) (node (lf 87421711769747) (lf 46734143692805) (lf 1080995317913796782) (lf 87421711769747)) (node (lf 123708011454617) (lf 123709085524113) (lf 3187075) (lf 123708011454617))) (node (node (lf 22541666230281) (lf 11879702695) (lf 1144036915530088606) (lf 138548935098396)) (node (lf 117108525670547) (lf 8389107741) (lf 131957033582792) (lf 117108525670547)) (node (lf 2080595991) (lf 15436677319) (lf 141303419363537) (lf 2080595991)) (node (lf 1315073083908046852) (lf 1761367) (lf 3260687) (lf 1315073083908046852))) (node (node (lf 900812294115631236) (lf 62126769446929) (lf 811043) (lf 138550679928886)) (node (lf 10256777044239291965458) (lf 8523341855) (lf 8389533805) (lf 10256777044239291965458)) (node (lf 18144022470681) (lf 745549) (lf 2064596) (lf 18144022470681)) (node (lf 100616656707747) (lf 123709622509721) (lf 3211559) (lf 100616656707747))) (node (node (lf 5435957257) (lf 106114751733905) (lf 495453140528185382) (lf 139653010145376)) (node (lf 17593863946260) (lf 292768064666468384) (lf 62129856897071) (lf 17593863946260)) (node (lf 87045020344130017658339344) (lf 14832738445) (lf 140754602934462) (lf 87045020344130017658339344)) (node (lf 468400752277372936) (lf 123709890978005) (lf 3342663) (lf 468400752277372936))))) (node (node (node (node (lf 286725) (lf 97318121808009) (lf 123709890928845) (lf 3293515)) (node (lf 10805715085) (lf 3691405347) (lf 127558852591782) (lf 139654889193596)) (node (lf 88520954929289) (lf 35738154827808) (lf 13503521126143666995246) (lf 88520954929289)) (node (lf 106113677910169) (lf 53331750395921) (lf 141304359002305) (lf 106113677910169))) (node (node (lf 11074084997) (lf 129753781928076) (lf 12913153249393756520478) (lf 3187075)) (node (lf 1220629) (lf 104465886920854) (lf 860233) (lf 1220629)) (node (lf 33537319477269) (lf 112713432342661) (lf 62129856716849) (lf 33537319477269)) (node (lf 2885984291) (lf 5839167571) (lf 3285391) (lf 2885984291))) (node (node (lf 9740205143287027277828) (lf 16040452267) (lf 6510329888) (lf 1490998)) (node (lf 1237015) (lf 4362592303) (lf 7449976939) (lf 1237015)) (node (lf 3468267126628559306774) (lf 468414498119122952) (lf 9445818464107210014928) (lf 3468267126628559306774)) (node (lf 25841275035683) (lf 122610110881991) (lf 3277077) (lf 25841275035683))) (node (node (lf 13758603405) (lf 12953460911) (lf 6644342821) (lf 138551351017536)) (node (lf 118209782161559) (lf 140200686117047) (lf 139104396091627) (lf 118209782161559)) (node (lf 53330676293663) (lf 15705260236) (lf 16980484317) (lf 53330676293663)) (node (lf 127005875298467) (lf 123709622395033) (lf 3195179) (lf 127005875298467)))) (node (node (node (lf 1335429) (lf 1044931881915957384) (lf 139103322218653) (lf 3342673)) (node (lf 11879587985) (lf 1499191) (lf 7584161895) (lf 11879587985)) (node (lf 972865490711134356) (lf 140750441922736) (lf 132507192090799) (lf 972865490711134356)) (node (lf 106113677893785) (lf 12396644407632368042000) (lf 141304224686305) (lf 106113677893785))) (node (node (lf 13221601413) (lf 3288719399) (lf 140202833862875) (lf 105563317338136)) (node (lf 46731190542357) (lf 34088887402538) (lf 7584161833) (lf 46731190542357)) (node (lf 720662262378037388) (lf 1630279) (lf 4169459615997977296944) (lf 720662262378037388)) (node (lf 11208532131) (lf 1744981) (lf 3178761) (lf 11208532131))) (node (node (lf 92919001325701) (lf 1450033) (lf 9445746397716005191888) (lf 1753174)) (node (lf 30238650343447) (lf 69823350956087) (lf 16040960235) (lf 30238650343447)) (node (lf 10671579287) (lf 114912455598217) (lf 9445818464106941382832) (lf 10671579287)) (node (lf 56628003282983) (lf 118761685827734) (lf 3326231) (lf 56628003282983))) (node (node (lf 148437157003280) (lf 132504104607919) (lf 57181181870116) (lf 138551887888456)) (node (lf 819742003801809042) (lf 140200551833759) (lf 16980517101) (lf 819742003801809042)) (node (lf 35736342732817) (lf 7315497029) (lf 8523726942) (lf 35736342732817)) (node (lf 1384489) (lf 1008925627771322520) (lf 3309873) (lf 1384489)))) (node (node (node (lf 1409359877) (lf 1342130966160039970) (lf 1826911) (lf 3318163)) (node (lf 1204243) (lf 30239925518358) (lf 7584161895) (lf 1204243)) (node (lf 1269787) (lf 1613893) (lf 140203773485287) (lf 1269787)) (node (lf 123708011454621) (lf 132506252353741) (lf 1157564759124345056) (lf 123708011454621))) (node (node (lf 1122313) (lf 4228243495) (lf 140202699612319) (lf 1277980)) (node (lf 10182981046450943836164) (lf 34088216248346) (lf 132506789404841) (lf 10182981046450943836164)) (node (lf 2214846487) (lf 179227241136199) (lf 132507192107217) (lf 2214846487)) (node (lf 1351717) (lf 46734747664404) (lf 3162383) (lf 1351717))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 9445746396616225063072) (lf 2064508)) (node (lf 47832447049751) (lf 4228309023) (lf 1941613) (lf 47832447049751)) (node (lf 14966579351) (lf 8560262138234951729288) (lf 679987) (lf 14966579351)) (node (lf 10846928735012546469922) (lf 119311441764553) (lf 3178785) (lf 10846928735012546469922))) (node (node (lf 1187857) (lf 12953460881) (lf 495453140528414790) (lf 138552827412566)) (node (lf 13745439023113) (lf 35738356260913) (lf 69826572574827) (lf 13745439023113)) (node (lf 53328528744465) (lf 14832738501) (lf 140203773386943) (lf 53328528744465)) (node (lf 26940786647049) (lf 14967087323) (lf 3178821) (lf 26940786647049)))) (node (node (node (lf 4630683653) (lf 128654538793122) (lf 69825498701911) (lf 3285391)) (node (lf 1812127763) (lf 104465886920854) (lf 7047274537) (lf 1812127763)) (node (lf 120407194837147) (lf 5704884293) (lf 1974385) (lf 120407194837147)) (node (lf 123708011454609) (lf 132505178546321) (lf 3195139) (lf 123708011454609))) (node (node (lf 40133852274697) (lf 12819243183) (lf 1843297) (lf 139648446742556)) (node (lf 86321931657349) (lf 68723839311901) (lf 131957033582760) (lf 86321931657349)) (node (lf 6375596059) (lf 15436792007) (lf 141303419363505) (lf 6375596059)) (node (lf 11342749859) (lf 51682885648454) (lf 3293455) (lf 11342749859))) (node (node (lf 1155085) (lf 11215908654132681310224) (lf 7181492323) (lf 116561118134336)) (node (lf 100615582834835) (lf 69823216672815) (lf 7584194637) (lf 100615582834835)) (node (lf 35736342749213) (lf 876621) (lf 2072701) (lf 35736342749213)) (node (lf 127004935774371) (lf 119311441666201) (lf 3227943) (lf 127004935774371))) (node (node (lf 3288604689) (lf 132504104607913) (lf 131407143297191) (lf 131956831289446)) (node (lf 13745371906056) (lf 35738289143856) (lf 69826572574767) (lf 13745371906056)) (node (lf 87046200935750735069642768) (lf 15906480269) (lf 1153061708313116862) (lf 87046200935750735069642768)) (node (lf 468400752277356552) (lf 139103322218715) (lf 3162443) (lf 468400752277356552))))) (node (node (node (node (lf 286739) (lf 792726454291169416) (lf 123709890928797) (lf 3342667)) (node (lf 11879456909) (lf 3691405331) (lf 1071984270166769830) (lf 11879456909)) (node (lf 119307817394327) (lf 141300197744817) (lf 13503584177088541573166) (lf 119307817394327)) (node (lf 123705863954585) (lf 62128917192777) (lf 141304358904033) (lf 123705863954585))) (node (node (lf 13221568645) (lf 129754184581260) (lf 12913288357932669026334) (lf 3219847)) (node (lf 46730922074131) (lf 104465886920854) (lf 860201) (lf 46730922074131)) (node (lf 121506572230797) (lf 117111478853765) (lf 62129722499121) (lf 121506572230797)) (node (lf 2886000675) (lf 6107603027) (lf 3293443) (lf 2886000675))) (node (node (lf 9740205152083120300036) (lf 12819226791) (lf 53332622835744) (lf 1572928)) (node (lf 17044108140563) (lf 4362592287) (lf 7449960547) (lf 17044108140563)) (node (lf 10805829787) (lf 468418346611163144) (lf 9445818464107210014896) (lf 10805829787)) (node (lf 30239321546787) (lf 122060287959238) (lf 3211543) (lf 30239321546787))) (node (node (lf 918820095555379332) (lf 16174686383) (lf 7315431461) (lf 139650862661696)) (node (lf 100615985488019) (lf 140200686117039) (lf 16175177963) (lf 100615985488019)) (node (lf 18143888220177) (lf 1679437) (lf 140754468831452) (lf 18143888220177)) (node (lf 127005875364007) (lf 1008925627905638600) (lf 3309867) (lf 127005875364007)))) (node (node (node (lf 1335443) (lf 1044931881915941000) (lf 121510330736797) (lf 3227987)) (node (lf 14027071633) (lf 34638307581975) (lf 860263) (lf 14027071633)) (node (lf 972861642219094152) (lf 140750441922720) (lf 140203907735783) (lf 972861642219094152)) (node (lf 123705863938201) (lf 12396716465226405969936) (lf 141304224686273) (lf 123705863938201))) (node (node (lf 11074183301) (lf 4228259887) (lf 140202833862871) (lf 116558433779736)) (node (lf 46730922074117) (lf 34088887402522) (lf 62129453998121) (lf 46730922074117)) (node (lf 990879889489084564) (lf 56630687899719) (lf 508967238012370992) (lf 990879889489084564)) (node (lf 11476967587) (lf 46734814781461) (lf 3211529) (lf 11476967587))) (node (node (lf 110511187370117) (lf 35737416622121) (lf 9445746397716005191840) (lf 1835104)) (node (lf 47830836387863) (lf 69823350956079) (lf 15906726059) (lf 47830836387863)) (node (lf 12819095707) (lf 8560262142083443769540) (lf 9445818463007429755056) (lf 12819095707)) (node (lf 56628540153895) (lf 999917878962077846) (lf 3195163) (lf 56628540153895))) (node (node (lf 1302673) (lf 12953460905) (lf 59380607778852) (lf 131955623329876)) (node (lf 963857191877664914) (lf 864796144030826654) (lf 16980484301) (lf 963857191877664914)) (node (lf 53328528777233) (lf 14027432133) (lf 8523726910) (lf 53328528777233)) (node (lf 26940786663461) (lf 1794139) (lf 3326257) (lf 26940786663461)))) (node (node (node (lf 2483101701) (lf 11745452195) (lf 53332690034775) (lf 3342687)) (node (lf 1543675923) (lf 34088551759894) (lf 62129454243913) (lf 1543675923)) (node (lf 1946378259) (lf 5167980613) (lf 140203773485231) (lf 1946378259)) (node (lf 106113677861009) (lf 132505178579089) (lf 1157564758318907584) (lf 106113677861009))) (node (node (lf 22541666164741) (lf 7449468967) (lf 140202699579551) (lf 117658213859356)) (node (lf 86321931657363) (lf 4362575901) (lf 128108608430249) (lf 86321931657363)) (node (lf 4228128799) (lf 127008023060679) (lf 132507192107185) (lf 4228128799)) (node (lf 2751766563) (lf 5704810516) (lf 3211535) (lf 2751766563))) (node (node (lf 110512261243017) (lf 62126769446953) (lf 843875) (lf 2080894)) (node (lf 10256632915856673923090) (lf 8523341879) (lf 7584194667) (lf 10256632915856673923090)) (node (lf 14966841503) (lf 8560262142083443769480) (lf 6577340466) (lf 14966841503)) (node (lf 10847144907794660253730) (lf 119311441764505) (lf 3309861) (lf 10847144907794660253730))) (node (node (lf 2214731785) (lf 16174817457) (lf 495453140528414758) (lf 139652339056726)) (node (lf 18143619768329) (lf 35738356260897) (lf 62129856929839) (lf 18143619768329)) (node (lf 53330676293657) (lf 13758931085) (lf 140754603065566) (lf 53330676293657)) (node (lf 468400752277372964) (lf 14967070875) (lf 3211591) (lf 468400752277372964)))) (node (node (node (lf 4630814725) (lf 96768433094796) (lf 53332690001951) (lf 3309935)) (node (lf 5570224147) (lf 12752183462) (lf 925801) (lf 5570224147)) (node (lf 120407060603027) (lf 5704818693) (lf 62129856946257) (lf 120407060603027)) (node (lf 8265006124671624741008) (lf 132506252353681) (lf 3227907) (lf 8265006124671624741008))) (node (node (lf 40134926016521) (lf 16040468655) (lf 53332689952801) (lf 1376296)) (node (lf 117108525703317) (lf 1423205656265465884) (lf 128108541313192) (lf 117108525703317)) (node (lf 4228112407) (lf 1646665) (lf 132507191877809) (lf 4228112407)) (node (lf 11342749829) (lf 51682885648406) (lf 3326223) (lf 11342749829))) (node (node (lf 9731940485) (lf 11216124826914795094032) (lf 6913024035) (lf 117660629778496)) (node (lf 118207768879251) (lf 69823216672799) (lf 68727060930637) (lf 118207768879251)) (node (lf 53328528793629) (lf 181426532859980) (lf 1024108) (lf 53328528793629)) (node (lf 100617059377319) (lf 123709622493385) (lf 3309863) (lf 100617059377319))) (node (node (lf 5436088337) (lf 132503030800529) (lf 130857454854342) (lf 138553901154406)) (node (lf 17593863946248) (lf 35738289143840) (lf 69826438324327) (lf 17593863946248)) (node (lf 88521357631641) (lf 1712209) (lf 140203706269886) (lf 88521357631641)) (node (lf 97318121824421) (lf 123709890977949) (lf 3195211) (lf 97318121824421))))) (node (node (node (node (lf 141839281831940) (lf 1044931881915957412) (lf 139103322218701) (lf 3178833)) (node (lf 10805715081) (lf 417827) (lf 130857387475110) (lf 10805715081)) (node (lf 720660063086346376) (lf 141300197744801) (lf 132507192090855) (lf 720660063086346376)) (node (lf 123708011454623) (lf 53331750363153) (lf 141304358904001) (lf 123708011454623))) (node (node (lf 10000375941) (lf 1433647) (lf 12913288357382577635358) (lf 85772107743256)) (node (lf 46731190509587) (lf 4228358195) (lf 7047028777) (lf 46731190509587)) (node (lf 121506840682637) (lf 112163609419908) (lf 508967238281003088) (lf 121506840682637)) (node (lf 6644129827) (lf 5704933395) (lf 3326211) (lf 6644129827))) (node (node (lf 84122371432581) (lf 16040452263) (lf 6510215200) (lf 1638472)) (node (lf 30238247673875) (lf 8523358271) (lf 7449960491) (lf 30238247673875)) (node (lf 10805829783) (lf 468418346611146760) (lf 8892402629997261095088) (lf 10805829783)) (node (lf 56627600613411) (lf 999917878962077846) (lf 3227927) (lf 56627600613411))) (node (node (lf 385041) (lf 106114751783081) (lf 59380608024644) (lf 116561655005256)) (node (lf 118209782145171) (lf 140200686117023) (lf 16980484331) (lf 118209782145171)) (node (lf 35736342732825) (lf 5436448837) (lf 2089087) (lf 35736342732825)) (node (lf 819750800968704162) (lf 1008925627905638552) (lf 3326251) (lf 819750800968704162)))) (node (node (node (lf 10872832132) (lf 1400875) (lf 139103053652125) (lf 3211615)) (node (lf 14027202705) (lf 34088551858214) (lf 7047274569) (lf 14027202705)) (node (lf 972865490711134344) (lf 1153027620231053472) (lf 132507192058031) (lf 972865490711134344)) (node (lf 106113677893777) (lf 12396716473473078755344) (lf 141304224555201) (lf 106113677893777))) (node (node (lf 13221666949) (lf 7449485359) (lf 140202833862815) (lf 138548666662936)) (node (lf 46731190509573) (lf 34088887336986) (lf 7047028777) (lf 46731190509573)) (node (lf 990878240020267148) (lf 179226167279687) (lf 508966138500743216) (lf 990878240020267148)) (node (lf 11476983971) (lf 5704925252) (lf 3227913) (lf 11476983971))) (node (node (lf 92919001391241) (lf 62125695688745) (lf 9445746397716005126304) (lf 1884262)) (node (lf 47832447000599) (lf 69823350956063) (lf 16040943787) (lf 47832447000599)) (node (lf 14966579355) (lf 7969930299079227113608) (lf 811091) (lf 14966579355)) (node (lf 56628540137507) (lf 122060220711062) (lf 3277083) (lf 56628540137507))) (node (node (lf 1433745) (lf 11879653521) (lf 1892455) (lf 139652204838996)) (node (lf 1253401) (lf 1144019871287591070) (lf 1957999) (lf 1253401)) (node (lf 53330676293661) (lf 14832771277) (lf 8523595838) (lf 53330676293661)) (node (lf 22542605918217) (lf 6376087579) (lf 3178813) (lf 22542605918217)))) (node (node (node (lf 4630585349) (lf 15772016811) (lf 69825498701915) (lf 3178861)) (node (lf 1812111379) (lf 279253416822489110) (lf 62129454243881) (lf 1812111379)) (node (lf 10404368998033204142098) (lf 5704851525) (lf 140203773452463) (lf 10404368998033204142098)) (node (lf 123705863905425) (lf 132506252353737) (lf 1157563658807279808) (lf 123705863905425))) (node (node (lf 40133852209157) (lf 7449600047) (lf 1144037465621479582) (lf 131951865233436)) (node (lf 117108257235091) (lf 8389140541) (lf 132506789159081) (lf 117108257235091)) (node (lf 6375612447) (lf 14362935495) (lf 141303419363561) (lf 6375612447)) (node (lf 2751766533) (lf 990910679573102740) (lf 3244303) (lf 2751766533))) (node (node (lf 756688309946753156) (lf 62125695639569) (lf 876643) (lf 116560447045686)) (node (lf 10256777031044749778962) (lf 8523341871) (lf 8389501035) (lf 10256777031044749778962)) (node (lf 1318945) (lf 8560262142083443753096) (lf 2072789) (lf 1318945)) (node (lf 10847144912193109418018) (lf 123709622509769) (lf 3326245) (lf 10847144912193109418018))) (node (node (lf 3288473609) (lf 16174686353) (lf 468430992672604198) (lf 138553498501216)) (node (lf 18143619751945) (lf 35738221944865) (lf 69826572574823) (lf 18143619751945)) (node (lf 53330676293649) (lf 15906611405) (lf 140754603065534) (lf 53330676293649)) (node (lf 468396903785332744) (lf 122060556427418) (lf 3227975) (lf 468396903785332744)))) (node (node (node (lf 9463472261) (lf 129754184630436) (lf 69825498701855) (lf 3342703)) (node (lf 10403111059) (lf 12752183446) (lf 7584161865) (lf 10403111059)) (node (lf 119857371898002) (lf 11953868503918762827780) (lf 62129856946225) (lf 119857371898002)) (node (lf 1335331) (lf 1008921229187940496) (lf 3252619) (lf 1335331))) (node (node (lf 40134926082057) (lf 11745452199) (lf 6510329936) (lf 116559507521576)) (node (lf 117108257235077) (lf 1564735) (lf 131957033337000) (lf 117108257235077)) (node (lf 6375596055) (lf 44535120437257) (lf 141303419314385) (lf 6375596055)) (node (lf 92370051022980) (lf 47834259308566) (lf 3195157) (lf 92370051022980))) (node (node (lf 10537279629) (lf 11216124835161333678096) (lf 7315677253) (lf 123158187999296)) (node (lf 100615985504407) (lf 106115691372719) (lf 8389501005) (lf 100615985504407)) (node (lf 35736342749209) (lf 1794253) (lf 8389492796) (lf 35736342749209)) (node (lf 127005338443943) (lf 123709622493337) (lf 3326247) (lf 127005338443943))) (node (node (lf 5436219409) (lf 132504104607889) (lf 130857454854310) (lf 138554572243056)) (node (lf 17593863929864) (lf 292768064666468384) (lf 69826438324271) (lf 17593863929864)) (node (lf 106113677910173) (lf 53331750395977) (lf 141304359002353) (lf 106113677910173)) (node (lf 92919941079177) (lf 121510733455517) (lf 3244363) (lf 92919941079177))))))
set_option maxRecDepth 524288 in
private def p2289522 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa243f9c3b3063a166a3f7c4630fbe1fbc3894463836a06dc2cd83a70aaa118c1d947f18fbe11b43f7c31b0b7d1fb626d85fe8fd70b1c2b7477989a61de23f4c2c70f251f9e170826a8fcb092c18847e389ee15aa3f0c4450a4615c23efc4d508ae11a23eec3a507611f6e27987d989aa14a216cc2d90add1f5e16385fa8fab0c4418682e10e5d1f4e0e080c305491f461d187cc859f0b3416785a48f9f0b1c36a47cd81560ec23e5c31708d51f2627785288f8f104c3e2c37d089d1f0e1c3837f0f691f0627985be8f7f16942f083308f7b073424887bb88aa11da253c4a7062e1c4a3dcc37d0a5d1ede27585648bcb01ac2dc85e50b9e084c08b82b28f6b105c20f86a88f6700e40b980fe8f6300d40fb46df82d21b7a3d7c3ef022d1eb62b682b30462131c3d5c06b0c3a140a3d4c3810d511ad604d81170d6a035a3d3c2550601189616a82810c4a1b9236fc0ab01fe03e401a80390c4b0a3c310c1c90c41188e20984428c43071439c461b8b7a0cca309c39d0b0a114a306c26d0611180e028839b012117de22b85548be311642aa41e985ca07a22d3c5f10b4d17b62f885ec8bcf17c42f345df8be2177a2ebc5f10bad17462f885d08b9717c42e545b18be216c21aec61306b901ae309806a800f184c00345a18c3616821d4c6210751176e31085da8b8f18842e345c18c4217022f0c6210bed16fe31286de8b3718942cd45bb8c4a16fa2d9c6230b6516de31185e0875318341d4435d8c060d72035c5bb00d516ce2d9806a8b4b16dc03540078b4a001a2d0c5a1000d169e2d380068eab12dc3aa404d87c20132379c48d0de51b9614086e48eaf12cc3ab47a589ee1e8e22a84748f430e8c06783bc8e7f0cd439f479f8b9216e62dc806a8f3b035c377c0070dde17123cdc52d09de15f23ccc3a70aa91e5e312801d0b37166c0034795809208123c9c4f70ad9086610c821e8f2313bc23a478f882615f23c6c31708d91b0604586c084cb09dc13280708d3f014434f45fd86ba140c2fe86250c311e2e20983c48f1303a414f437786ee0de4110478787b20f221e3c0e3078d1e1628485768f070dbc1bb85488f03017c0d6477f87460e9c06b477d875a0eba3bdc413087d1de627785268ba7174c035417980d605e42e9c5b30c46174a1e6c335079916e630d85b88d3f0e6c34f454b896214342a5477782ae0c3a3bac03306a91dce0a880a08ee3117c2aa43ad8a9e0eb4235476f853e0a7406f86ce8edb077414e476b857e13bc2b6476987e60f123b3c37306de0d32352c4ef0d491d9617082df00e11aee13c86ba8ec70ba417580708ec3038c087475f809e02423aec3a3077d1d6e061875988260f223abc1df0a1e11fa3aac27d00a6082a3a9c1e10ea3015410545af8c4216ba3a7c4d90ab91d36286847c8e9709b4185474985761582302c60506b91d1e0e082a48e8b0e1c1a246bf85420a7c12286be8e87134c2ae4741862e0eca39fc05506a51cf622d845d0d211cee19a847c8e73032c063859e8e370c5c38d4737870a0d1a39ac1c708ed1cce06782908e630cb423b472f84e6098c038419184b60644035472d82d2111a2dac5b500d51cae22a84728447018c1114727839a1c9a394c06b0c0e188c2d9472785020b04147472583c20a72391c16f06051c861d183b08e1702ac385471f870a111a2fdc2b50bf517fe2ff835c8bf7059c17e44e186ba13842fd471d87460eba38dc45508cd1c6618b849f08d91c5e0ba80f88e2b04bc37fc09f0dfd1c4e23587118a9e0eca35cc3170d711c3e18b83b48e1b0afc14e470b82d21c2601f80fe8e0f038c14f470584f61532381c10304091c0625b854c8c03076414e45a386ba168c30042d183920b44147423f847e06bc10d46ff8296047a37ec0e305411bee26c855e8df3138c2a146f78a0e11f237ac0df00e109a61348070809b0134192835284d709fc1358070847b022c11e80708b3316642fd835c8d93038c36446f388aa11a2378c291051e03440e881cf0b3d1bbe312859a8ddb0cec25a833683df07bc0d081d28dd7130c26284668dd30e8c1de46e7868601e41a046e585aa0a42371c4f70a4d1b8619a83ce8dbf17f41ae46dd8b021b6e21685788db30b5433246d7837606c236ac41b0add1b4e1cb83e308a51b4617282e700e106ae10581ab04191b3e0ee80708d9b09c4275854c8d9714342bb46c9866a0f2a363c1d905411b1617185768d871154246846a8d7b077435e46c184761afe0a480708d7b0b7c14d46bb84ce01c21b6c35506a60db419446b987460eca35bc33509051ad62e285cd8c4a1732359c26d04e21982358c3e1016e04322f1c6250bc51abe2c0865e8d5b0b542b746ab89f213c4354c06b06ba16d431285fc8d4f05bc22146a5882615aa351c1cd08e907a617181e88d4301ac02285b30c4616aa2dec5f90b5301ac2d485bc8d3f017c048469d84ea0c3a34dc1cd051d07a6173827b00e2013c0f441ad844a08840d6821a8d3305d417e4697873a113a30bc2b70ac113862cc861709c11a560b782fc8b3f001c035859b0c4a16d22cec0070b3e1672349c06d00de0bb2348c00706ba167431085fe83d3082c10681ab03d11a3e035825d032316cc31185e8830306440c080708d1b14442bb468b896607841054689862e0eba343c1d109f211d2342c381088d19ee24e848d0cf5) (q (ReplayFast.packedGroup 6 0xcb41dd487d82e603f243dc1c9038a167a43cc8510b6921de26b81b50d2103ee07d8875814a02b42cd4873814a03ea146c28d01f921c6428829290df094c0bb830290db107420a86a890d713ec27986a8899b133410d486982d2110a433c1c108f1219624584f70e551e9624587a490c70e142224861887a14b242fc5230ad921761d183ba859b0b3412883008fdb13543f6485588d600cc42a485b8a9e11ca3d4c3890f5121661968472895b0e14256852c90af106c21f427d82ea0c02123c245048e15da134c27d04d12156189834e90a70cbc37ac5e10bfd16f623a8473039616f419740a9806a02a407f40cd8eca0a7414f81e50de9032606680c90b3d214614182850b35145628a8576909f0b2c2b747818a121e02426c4670a9e0eba425c0ab02ce1c22424c173088d1aae297852907120e04355484785aa1b52422c28105aa1a6a285c50b0a911866186831104e61b42099c133027e110a2f1c5e30c32140a421c2890f31210611a822f03e920fe15c8560907b115c23342d185020b4241dc28101960dea41cc54f08ed20de2848574906b17fc22c859c8f9310b43e4428d851a07e2419c5bf10321fd43544831849a0b3417d482f83c611fa416c31d036e1c4a415c281104520a606c80fc904f185c322455f89ae157a412c2d50ad9208e16a82b28ee31dc41d7482189ae157240fc3a5075d13fe27f856c903b05c4181481b82c2032c07e48178826133c2be480589e615b2154c2a90ad90d1601f834489bb13742ae4803827a04e415947ff85aa0a3a3f8c459102d1f9e02d863c8fcb0afc17e47c987ae11323e3c3110fce0c32394c275062117a62f4825e8d8b0a3c310829089970a04148443982e216921c5c38b01f90fd60fd81a103f10f0e0eb81f880b7016c329438b8fa607e21bdc2d305210b663ef87f10463136c2df4165874e02941d8414f84620aca040c4db09aa119430285a7074e02941d940678e520e2a02dc6490c52020402d80670ac9026e01c816501fd0216276836280d30e5c227406789d6194202dc4ab00d2019c05180ab00b618cc3268565025a134c04286450fca159c28d852f0a520df427784f708a6113c32783f5029e10e41eb83c3097e11f2042c255058e14bc3e3856e80b702ac05184ab0fee1fec319813100b61ffc40185b480cf0b643fb8067013501a62558069014602ac36286550c6619342b2813109a620141bd8645010a13bc265852706c60df4215844e8d8b12ac32a86330aca04c426987c90c8a021427785290496017c368830e810b15dc3688085062101a6255856509a6195403488050c8a1b1427787e50a511b162ba86c508261934321842d0f42192a402c4d304aa14bc326837d089e10ac3d9c4ed09ce0d8a034c7c90c8a1f9425587c90c8a1f7432a852f0a520e0427786c50f6613d42df806910091f2625582550f92206a3d9c7b302c203e406586428f671ecc04d481b82ea19543d382bf0aed206616e82db0b69205e0da84688e8f0afc3a34081810218a20b6c16d088d1f0629787c1071216d234ac2b50d2900560fa801503f120562cd859d0b6a13d42ff4813845e15b2408c03f03ed19e622e84768b1f160c2c786788d5f1abc332480f86ce0ed2406c03501fd202e1278233046e07d42328528901318142d385f1850e17c2402c60f0b8a093c25587dd07620e8c1d384271012165401a87dd100a1812404c0fb03f2072406c48058b4e070c0da81f48b2b0e0421f44638fba1652033c03901fe01f403d87b300ce0b6425581f90a5a07ec27b81a108c6154c14082890766075c00e87ef8b361762231c1a108c6176430787ef03ad1eb634d87ac8fdf0b54399856f0fba108a04dc5b509561fba040c09b100a028c05580a5015a19542fd86330b0215fc326865102ea0954098812d0602016c03082bf05820b0c16280810c8616d42cd819f001e027c14f48058bf619542c0857f0c9a19440ba825501f2030c18082bf05820a7c32146df858a0bf2312c24d05860bea2fdc6550b06191204dc8050136028c05580ad0c8618cc16a86e50c4a202407886450b1e163432686510262016c040409b813600e43d980ff02e219142f2c58f0c99026e16c86df058e17ec04d856d05021b9434d828f0fba031c0e481c50bca16d427985cd022e1eb216cc13705b203e236fc6430c8a0a0416a86e50c4a163c2c6856d051e031c001864d0ca21f7427981c90dbe1792402c28b100a0b1c2fd856f0ada13bc31988090136028c05280ad026204b402f806300c2202c2cd880d02be107c180864d04aa162c328480d8b6a089c038814d02960a7a405c113033e0a1c00782b3023a083c1b184e709a1026e16388090ade201c04d480984a605c4180480782be04fc07c409b858e15bc3ee809b0c9a162c32887f70b2b16e430887210845026e16382f10ace10ec0ba87cf0e2e1654180851b049a16e42e480d905120e9c04d855508aa1eb2402c28b0c8a163c2c684a50c9a19443fd87f7100617142da803902e60e243d980fd088a029420d80d890071fbc400c0a5015a1fe42cd47ef8fba1fba3ffc17301011ff61d2841707e11bbe37780d885b304fc16c4137826a04dc2b740818072095c1c480808ff30a1c3fc47fb883e0b623fcc1b508b20eb42aa47c18a5e14a41c087c08fef0b5c3fac4fb0ad91fbe3f78553050e) (ReplayFast.packedGroup 6 0xcfc1c680450b62182a40ac3811029220e44180fc91cf0e941d38116909f16a442787c10fb6239a427c49f09421a823f0c31b07691e7e180886b083e1f823adc25d0ad91cae36a856d01b208bc3cf44c9882e15ba00fc6550c9a19144948557003e1912165c4fd09910ade246872a803f007c15b892b0502192c165875b0521079620f81e484bb0c04223822f04b901fe0bb830100fe111a15bc6490c8a007c15b892b0c950ade1ed86470772007c077892f05961ffc3fd856d034208d415b475b8eb6213a49cc16f05760bf21c1c7a90a0617f430f83830b5124d61b484e090d721ac2b6408589c602123d1c1cd0f45217e41a846a84bb01fc035885f04b9246620b856d0f2613f449a48e5865611da1b6c36d00620d4a45ec1b71231005600a8042856f22f447285b5052221442a982b6926f08d414749358de61b0c18d84e09263094c0b58300803f007c321432780560c9a253c4af062e1df4253492f89460c62477c8ef066123e627788f891cb22f409985b50b4a23942e3800101ad05ee03e817a9257106c4274919863a11aa472c59b10a20e9c148809507611d661d28426803f007c32a46df82c61b7a00fc64d003e19120bec499065a23940be401f803e0b1c3e7864b01c61d642b748bb83760814137c26104de01c244ac2b50c6520c602580bb04c206f43a3c1dd040905f61dd854f0ade1d1c23b40bb809602ec0c4810702fa01c212ec5eb04b906260278189020d1c360be89188d9f1b3c14d4665816a24ba238c2a103b2003a177c5c901a9007e00f8644842b11c42aa401f8c9a007c32a41b1842a06c200fc01f01c624aa00fc01f0c990b3e41882ce848b01d40bd401f8caa24ac150801f053e09141ed833911760bba32fc0c30dd1007e00f89310cca197c44a870d0cb924c6498864c92671e540074931803e195444a892a925f02ec007470d83c21c3436a401f8c8a007c32642cf924e0c0c17e8253059d249e0ad816b0b49007e237801f067a0f6c1f086550c7a192c324841b125e110c0b18177124e20c43df492f88362172493c2f50da9007e00f8655124e18ca496c5a5059e0934180401f803e195432483d512571f3c3254929829a24962b08652803f0eac1f280e312520eac1f280e3124a007a494c0b5017622a40074319862e1df438742b786320eba0f2c1630885053615b8652803f0a8414f810703ca0bbc036814d003d249e1638694924b062435f492387fe10341b1404186861b9c0204435886a15e22a5c39b0a9522760f0889c886b10d4038492184fe153248fc4310af924760ca818300e10386085811101c2013c038491b8592094417d4919831201c248bc0e105d90ff61fe83628d1709a4345469f84ee062434f408f8a86023c2a2478980e21d8c3c440478ec61dba016c047022100860258021021a1b040168204922b16042ba447f890e1bb423f44818966143424049138aae198a334c49d094619a2096c12d025e051c041819c92230e3421f490f82d203fa486c50d110d242e2c085850cfd242606180fc8e9b12c43a6490789d20e442a149058ec615e42bb8435120714440384901827a03f247fc2bf053523f6286847e91f7095418148f9882615c2105c089011e082a043c08700ad23de16082fa91eb0c4c1a8481d84b22072479c259060123c60bb8259060505b61c4816c91df169c2fc468987461a222eac0070baa06e2119c23303e9007e095801f00b1226644c81d691db21d423148eb82460ec2474c41b0d4d239e26d860491cb030c1e048e385821a52466c1bd119923861ea83c491bf06cc37948dd850a031c14947ff85021ffa46dc5290296149a46cc4a50c79235e0ab830091ab030c14a478b90ca1f8c195878a91a71944468c2550c791d1632887930c9d00f601e8744919f02b441648cd80c20892465c56f046e15aa30ec06b0c392326188830d04fe1b422e9c5b90b9203620bdc5d302f5231e24e852c912700e443e480b8942202a02dc1eb00b51b261ed86c88f2b09bc3ca471b891e1c6a346c5870d191abe25888928b1f163c35748c58b1a1eda43cc039006a21e23e5c455091e1f2a0a5c5250295216e2738564892b125419683bf90b60efa3cac1bd0f29214e0f086b7896a1ada060c41b082e214a05cc0c10172003a461c063035923063b2878900e122fe055870e8f77123c3dd48bd870e05dc2234731891e115439848bb82aa0f3a103c1dd05d20a72011c2070046082a024c26f009222e60de820c907320e41df40ed813e03b2352c3350e761a941e248b78a0215b2346c2e50d1922d640c85b5083e15ba459c52308e9122e22a848b08e922c602a820c915f014c106414b8f52148c26440ed829603b21a4c47f0692121a456c0bd07c20eda455c42b0af122a60f182a08043042c010810e914f009419448a5801200340df44e584aa0bea242c4b5066a121210cc4e50431228e1d9854f08cd228620b8442913f036c150483588ae20d244ec27904ce1d9403882a381be0a8a358c0db0d61226e0888147021922662ed85a4912f08bc1158474912b078437e46cb8afe1b2a366c58b0d99086e112821d09ca086a446c18f1119224e283873a9123141c23f488f86562172446c17f00e1222e1e983c4911301dc03c852e910f10b42c28574910b14342ba81550aed220e03c80750889220608d83f690ff))) (q (ReplayFast.packedGroup 6 0x13fc0d382c10c860e8c15f85810af2104c31083bc884b1604163c5790826197c14f42bb8b020aea158c86d0885069e27f83a3057e0bc42b885370a36102431086e90826069c21d82c6834f20740f282c30b6a16a423188750c2a0a1c21283ef0aaa069c15845378772185c15f83ab01de19fc317866912161ba433b83e7082605d42be875d01fa14dc29c850d065600cc2e746698af2104c374462f8ae20afc310c0c3053d181e2f880c88b9f0d5433e832d0cd515c630b82c10cb10aee15d857889ff192c0f2892905820b1416182bf0dba19340ba84ff11f623c42d486150e3e110c0b284270ba615c43ee44ff857e1b7432681750ca215fc27f457181fa02b43504569847e0a921d9c7250cfa0a740e0848a829716e430887dd01fe109c22288630d42005c1d9854f029513fe3118578881304f40a086e8878706042048696871f16142bc8577085e240a163c5970af10aee20987a083cb0aec16382fd02be059c17d807b03ca10ec2b6856f045e0e3c1e18253014a02b42ce85cd050e1ebc156438f88c615ba167c81f106a11ac43b846685770ad40f2811902b60532126c2bb0ca505ae407856a803f007c324415b8ca2162c16741238c9e0cd4325401f8c5224a4163801f0ad2162c167824d0c7a048c3238397096e1b32091c3170246056c15a82fc82b704640b5815b09fd09362c5824d059f18cc20587b6849b093415a8570849b162c21d8647062e048c2e782b5049a0c5c49884a502320bf4167815b0bc21a24199834106860e3c0f983690ea5173e0f5846f097a173a091c2fb0602048c1da4571872e0f8c2c582fb05fa092c0ab86d308a20fec209857109de176e04285488b9f092c22a84a50e361f2c26981ed0f2215122b4c1190ca1007e2b382f1003e07943164521851e0a440e881cf0e71147e1408732871f16cc303838e864f0c9c1db44858ad211d21a3c46506850bbe2d082ee805b02fc016424589be119a08cc2c70232079421d87f70ade1a3c2ed824502be094c2d488750c2a17c41d1872a848b0eac28d811901de24a42ad82c703ca1f5c319840b0c4207ac2ed80ad0ada13bc3c9864f0602147c2918521068e191c12286430b9e1ffc32581c1090909160f0824508fd188646988d70fcd176e08c868f03ca10ec31745cf819e1ccc2b682950506214427d862087eb0f5c19c4245866a121a0bdc75d01fa00fc01c87be8233146c16381e50b9e18a408c87ff0dca15bc2b687450382030c20984ef0f0e11fa08cc63d0232079421d82c704aa173c25587f5060204dc0bd82450a5e07ec1fa82810dca118433485550b8a1dfa08cc2b50b9e0b1c17e891b0f1a173c16389270bb61fa414081190ffd1e361638255056a0bea2e7c5cf0c851e0e09d856e8eb7193c24286468b9f18a42e782c70a3615b43a284ef03c21bf423f45cf858e2344180863d095607942e788d1051610ec16387930fee04dc0bd82450a5e07ec1fa82ab0bb219a60db84611086166a1e6c64b0c9e191c07183cc8b9f18a43ad851b056a0b1c17d824b0cd2146c15a856d0e8a147c0f085cf0d6f0c5c42645cf8c8e173c35b864a8eb70ad416388d105f51d4e251878c8e7f12d439f436f86de0dc42b2449189221e8a39fc3db0e7d19ee2c388c8864f0dd41934669891219ec3a986688e77013c1024735895607e2074c0e900e1096612c816b060518be2b788070c5d1cae1d284228e332144148471782ce02ac07c46c5900e1f74354468f82e223ca317c56d0ade13ec231449f862e127c4518467014a02b441a46218bb20752129c15f04a50d1e18b8719068e119c451803708b202942ea4439880e13b42b243c382be10e2155c3f50785046615581a503a9019e01c803f00cd039607281190141182625b8269115e01c22e7c3a30ada15bc42684f308420c6c18e88090512045415644c589a61bca19fc31b075d09761d1887e84a705c42da41e58c9a159c178801f0c52094c16381e484a70bc42b3801f0c5205d412e838d058e0c0419f81f304a603fc07e80a50ff61caa12ec56705e2097219fc253049a0cfa1c6c0ad10190dde07383c883cb05d40f2425d858e09721b3c03f095e07ea13ec4df0ab9097600f827d04ba185c31741e583ca1d6a1adc37706f21e0c12181ac867f22d442886c484bb05d4221841b088e079403f88a1060215b4291825d045e24b42f085c706b600fc25787c3098a0cfa1adc5b5071a0d6c1b38383065e173a27fc8130d1d0e361c686090c0e16fc27f85b28b9f126c1da83af10ea153c39a433f908603fc07e81f701b202b4310427d8c9a24440ba88a104fa194434282c7060209643cf42cd876a03fc00b833e84fb1934488827d02ea24bc163863d0c8e12dc28d864d0ab6173c32786d50c960b3447c873a8b9f22843798919088a15c42618934859b0cd442984830dc2190c0e088d484fb2444326827d02ea02ac425809b11d21a9c07c816503ca191c496864b0826030c2f085c70dc20cbc06c87bd0c9d09f60f589110c9a23644678175114207ac0b281e5088e09f4469865103f60b341c4884e84fb0b1c28d81750886106c223837d03ca228413e807f0496093449685b90b6a171c27585cf022e15b427785470e2e036414087ac8e2f122440087169223007c314460b8b521ed43058910901f13bc2a3433f876a111c07f8079101e) (q (ReplayFast.packedGroup 6 0x8fe02a80e3047e1af448e425385c6160c2bc42438712095c2974105923a041435e423f87b61d82119c6d1086907962c3827503c9088e16d87f48423140c30f8417083e0e0c22381730b510796187888d0a2215142a4857b08260df42a0877708890566065815901f105760ae8442835b0c4418682e10d75069e0ec873b008d06760e285e3042506063be871282eb21042b6822d046505c625885070a8904f62068321115900ae01583750651037606e83ca81af0a4c147813d01ad057e32982b90c65056e27c81cb08f1052e12b81f8827715dc12084d0826b00ec43e412d84ae093c35440d187461ba41dd80d111dd04761de83bb01a61efa076c1d911750316196849908ed01a609a890080cf1874282406383c2120201bc1e50caa01a444a815f00d200dc03181750c9a0bdc2c0840b0872056c42d856509a61274179836280c700dc0af806705e205c43d3863d0302127432683010d1e094406280a301da018c207840106c503b624e864d018a02b405280670602094412586850d1e1e9c31e828b075603bc26084e7119a03b407e811d0e3e110c20c86a0823b19342cc86910b56067c022800f067a218c1f5841310da0ddc32540ed8d0a110c436814a80c71934125868501de018c1af83ed034603b4269849f027503b646681a703ba0ba40ce812d01da047448f800f04861b5a0d3c1ad00be01c20d1c4331101018e0d1836305d208fc03140c580ce0c0412886850d1e1e9c3ee81a70d8a135424f80c4834f1f7422288630a4a03120d1c36309da230a0cec1dd05d20a9209dc68509a6139c1b183ed018a0294056883508d217542218447050e068c29188db02760aca062c0f901fe228c00b80450d4216b4062859b05b20a1c0d1880283031604205843910b61594269849d06c610ac455891505d213bc0c087c50a4d00de0af82f1006e05d40d382110c9900de0f2815f00ce0bc40b887a706021a3c12881a70422190c326803705020a4414780ad0e7206840ce42118b02102c1638564834f019c321851f0c9505c60af815b0ca215fc3db840f080205c20adc12102b5067624e83ad0be105c632683630886104c41b416786660d1a0afc14d00d1052e09985d2806f1a14140828f045620ec03585dd0b4a16d439987dd02961aa410884c70bc20a44063828f0e6621d42ce81d501fe00dc2498017065e1c44239406983ca19540ce864d054e057c18180690ac219440d381670c66055c03384e50c7a194c1d580ef02e2193c2c081e108fe109420585730ec6113c226839907d105c6111830280d30674326830302be0a9c1d580ef0b0a1584034864f0a1a15d42bb841305d205c405586530c660da420581810c260fa4447874c82e3161428685750826217435c832b0e9a191a034c58506060e8c0af82a700ce0eac077848d08aa0bf41748253015602b40b8863306d2102c0c0807300d2104c17c86e882e302b4055815f0b0a0e8c246845505fa0ba4153856100ce0eac077863906d201cc1c6817105f303c41c5889705f10e360c08585106e01a41e183fc87170e8c30342538e420c0a111c48d08aa0e8c03381a705f6225c2f888430446094a181c2a70c95057e153864b02be190a17ec5790aee104c27783bd0fa611d2153c0670ac20a9c3288653093a0bf40ab816702ea18cc326840b085a160422789150aca0df43bc42a7854e15842168585121a221c2bc83030a22054406180710ca61c5c319818108161a5a1b8c39b0e010da63b1838e86070f3c1fa83c8806f00dc07f42c78dba10b41638149122a092417642c78dba10b43e48693122a113c29982c685e7102c21588ab122a0ba427781810f8a14aa163c37107410aee0a482ec83531cf423a84c703510ac60298350854f06743264037807600dc2904277836a166a111c8750fe505c620983bc82bf033c03386e90e660a5417e82fb050608ac0af817102ea23b4129406980d20fa422641a780ce0bf20cec69900cf07940338654828b00cc47a40c98afe1eda033c0c90746019c0d382f505e60afc0ce864d054e0b0c2aa845508ae193c36586510d0a12740a28389056106760648067057e109415d864282f70e2422340c9834e22541608643057e069c033864b0dba193417a82f305e20b0c162817b0ca212743428145071203241f6891f0d5213bc3ec41458a5a1114097c4ef0f1d0326326868501de16d40648223014621d4031836309821aa41d285f080c7103c276806302620884097814501160672111c5b50fba1aa416c84c103660d8c27682228193032413b80a3047e133c3c78442847f0d8c11f80630e2a0a9213bc0f90fba1aa406184c10ad105ee2bf890509d609dc2bb806f0f0103262078443102e0d8a033c067034e185c20483a305ea0bcc15f82c10cb20a9c16185f10aaa115433e87250c820e34252817b071600e406440678c2e069c03382b50c71019e30b8673034e0bd417982bf05e20b1c2b8830309de0b0c16280670b2e14c429d85110a1206b402f878880cf10ec48583b3093a19041c5852d0a520da403343038c2e069c33982f5057e15f4209842d088619da163c6170ce6069c17a82bf0db615e43118676834f13fc1d181a70582118c326817508120c0c11682c70afe194440e86850b6a1274221841510da115c2f884d505b220f44218796858f190c15f82c688c7) (ReplayFast.packedGroup 6 0xf3c29c865484bb07fc12e864b02ae07f40c4c1890fc909760ff864b01c6043c02a804f0dfa07740f0825d00e109860ff864b01c60f6437e81dd03c2080c35f8071047e09760aa82b9078d080e0278197021d07fe383864a831306240fec0270c89062607186c7112a02d4418800e82bf18cc3328188816b1bf40ee80b4820b09843a34103809622e2013c02702be080c0ff81030209057e0af8305113e07f2100c39d058d07f6133800e82bf009c0ee81fd123a08040ee891d04ba118c0d681d90cca0b8c15f84250caa1e4c328858d02be2492231c02703ba24740fe830885470b8415143058376009a14dc8390a960efa13cc6d507bd099e0de802684bb1af448e810683ff009c0ff804f0eca0a6a11fc05507c6043a013c027035a099c24a420d865a126441c420185320c22082c04f047d009e013810503ba2474106810f009e080411fc7650611083608281dd123a037c14c86bb061104162378205009e1d9423c4027820a109401383d9097213141f183df060a0c2415f8765009e081414c81070146083439086670cda118c337420d8ce21e4c33a4027820a08fc01386bb04f211bc06f825d03b2080408383e5017e1602013c027084a08fc08283090eca013c163820c804f041413d85690b1a1d940278205041a076414c853f020e1d7c01385810ab108fe11f827b090d08fe11f830584f20c143b7423f847e0154212810505e20c2410282e3038210ec2c485850bf5162633887a50ce9161620d87e30ca1160605b800e88f31254184442583c210942c08479040916060dd81e10542036c0de800e8a2f065c0c280708a070f6428b85750a0611343b18249057512c60cb839908a1076e0ed84b08ae3155c00f456984f60c22133c267123901f621f807d088514de2d985e888d301541f08110854f17940d68537030e1aec1854295819e032c2d287390bc211a20f9c09501b217142dd80b28283214438c828f018e07142cd412d815e20b207dc1b70f6103de25088cf01ee07d40da88dd0b3a03ec0a585a5025a0e943ee80f3075e202c14a412d810214bc40a852881ef03ec250824f03e61f7c07b87dd0fc20a9c09640f781e603dc14982950886050443c40fb8942052c467881b0ad207e40da824f0e7203ec2da414b8072052a2b4c81b03f607dc1278257038a1ce4439887a84bb1d943b688c0827f13143944067865a115418b825d0eba1cc4239871b0dce0d0409f82350dd61474033456189461ada2a5c23500cd02d606d80b50312039403845158932216211dc23b0a29150642a81fa8a7701cc290453988261a9c21645378eca066c0d64531866e0bda120c2710e01020e112821f010605260a482408a570cd43b4426584ca152228fc187033601c228cc193061d090612080708a2f10b42bc420980a60822289c3fb0a1f101c1b1450d8ffe1b9442381c50f390a760e0829c8a0f17942b242ef82720bba0c1c1830f8d12061cc834e88070e8c24043938726100c2254505866a222a281c44d011a112a27fc42d106d06a600281a882b7125c0ad449f896e127a06ec3db01b910ee21d859287cb10ec1f243eb88760faa1f3c43b07cd104621d8410873f10ec1cf4437887610da228c4510c99113e227864c889b1134326444b88961932229c4530c99065e0cb864c8337066c3264185830a19320c3c1870c9910a6214864c87f70fec32643f987f219320ccc1990c990f461e8864c87b30f6432643d787ae19321f1c3e30c991126224864c873b0e743264399873219321cbc3970c9910be217864c885710ac326442d885a19321c9c3930c99100e201864c880f101c32644d18b0a1932202c4050c9906360c6864c8817102c32644c58b2219321efc3df0c9912f62c5864c8977160432644b98b1219320c9c1930c990f761ee864c896b0da437c44b384aa231a258c33505f10d162578344893f09ec3a8437f86fe111a204c2750b0e102224ac91d03ba1c0c35e440d86e2131420642338d1a08ca243c4b71161120e1408554881319ec18581950da10fa619d83e880c7018c2048055066d11ee0f087550eca10d20c1c47b030609aa240c30111d60bea06ec33501b911fe179857488fb0944164830083ab0da426841478ffe1b940ea80c70fdd023e17983470aee15d42a2808f02aa08ec3b182ec81d703ac0a88147061d11ee3e3830b05be247223cc435009e1d92237c30505461aea231c4f709260cb44338462871f033c37241e383c60e3c3b5829c847308e40f34469865e19e2158c4b707360ac2231c4f7092a030c47f879282e305c4327445791fa193a031c0630c9d10e637b864e886b1c9432744339152193a212c89d0c9d10362a5864e88131a2c32743fd8e7e193a1fac8530c9d0fb6370864e87d31a9432743c38d92193a1a4c3490c9d0ef6357864e8777224432743b3910a193a066c0cd0c9d0e3e417864e871b1d5c32741df83be193a1c5c47b0c9d076e0ed864e83c7078c3274335866a193a1c1c50f0c9d0dde28b864e86eb144c32743698a0e193a0f0c1e10c9d07a623781e8868f12cc327433b896a193a19cc46f09790c86258864e860711bc28c42fd890e193a17cc4830c9d0bde23e864e85e7143432742e988de0cea16dc46f09750b1e23784b8857311bc19c407783ea01dc0fb42b382e6220a153c0cb02c203e2152c037003d)))) (q (q (ReplayFast.packedGroup 6 0x7c2ac85750a22007c2bc883700a2044c0af839307f20d8a028c653057e24e431980510c52014e0a6869880a3248c09e83630346056a00fc47f0af2155c324848d00a2014c32280b5003d014e23f85570c9215e412980530c8e190c246856700ce024432540538af2094c32182810da209fc23f8455057e15d4277806d0c7a12dc206828f03660704104405188fe12342ab85750a2213bc2bc863300a601443228233031e19ea048c2b9079e030c08a405181c6014432340538c66123422a8053030a1912029c64b05d21b440c7827f04a6190c03685150c7a191c1588053073600ac04841858c9218cc15f8037003e0144314864708ea056c1758643050207440b7c07f0521056e34f807081c715fc17885750a22155c32480370c520f6c1e480e3122d02d615f869480a319242bf80510c961edc00f8317067a0ae42bf855b006e18a41d783a50e3602d40ad8539086218cc207836282b7154c2bc83cf057e030c07182910c8502d628d84c1106e24d43bd40518c92159c033401f8ace00dc314801f07f6101c0428363016a192c17483a3075e0c4c0ad85090afe044c1cb834f0a92014411d80710a2e05ba00fc01f02fb155c324401f803e12f4246856705e200dc314817d072e191c033864b085a140a0bec0370c5212f400f856702fa145c28884bd0aea15dc21586c10bb5007e25e847f07660bcc216842b010a007c1238071073a09920bec48d0caa113c229842d0226192c0adc0670c8d050e3f1849709ee0e141c483810836107c2de845b0f6a03040ad4137883e0b740998783026e050a0bdc2750a99020e13a84eb01060c2a0bbc1cd094203ec0a584d90fe21ce412784f90a5105be217845082270f8c1ee811282bf0e5c268844a8283128c323412f919601f42da411d85ba206443d8870822b0afc26541138c92043e01b8628817302e4319410d80fa232c305410b8332179418641078bca04161368310820317843f640ed87a20f12072c4170ad5037e0b181770b69036e1d783a7074a1a42047c3b305e60d1c04786bb0a89035632188470c95032e20a80d0818b077c3a8409382c20b7404940a982d202a405fc4a5039a12443de88dd065e17d40a0859b10a208dc0da829300ee0a5205dc187047a0c2a05bc51b0d6612dc2a240b589a213fa051c4930d5502861648936813b21b408e409582ee05ea00ac0150e69024e0658783083e050a03fc03700fe04cc2d285c10b8e1dfc1d783b100360254058408b9042157426f860480df153c1d38245059d004e009801903ed01b624d86a280c70a143cc405d895e2042027c4bf0a6101362398477046a074a025c33b03b501260f68528808f0e14256812f087d00b604e80cf075100861388486803f115c1798321066e0bf2008c011003e00b40108202805b007c0088197009e00b405a864907460f8c3238021020e028c3a04021809e01b4076826f032e036c050800f03c2012402e804d0121007e077802d003e0082016c02d017e02dc00780470126012a026c3990401012e023802d017e02dc007801107be043c0c280ec808f00b405f80b7001e067c05a828b03d600cc02a804f0202191c02384330caa1154247832d02fa10843dd84730686140427e831503a6177c302402d80220f7c016804f009601c406f81850215012e016804b03ba09840ee81bb036100b600883df021a226c06d806f037a00441ef889b0222065c08280708043011c32a4011816a07fc023802d002200840f080a0804302d4010801101b60ee4174804d0c8e1cc40e080a0809b013c1f0804d06aa003c0ec820a805b02d4010801101be036c1dc86ed00c601541f0833b008e022c016806e81170f8402a808b011a0d3c18983250d86003c0d981a680c702d424485670022037c06183b90c8e02ec328806304d21cc419681c1077e0f0420e804700e6013c14d82050986237a05dc0110a360b1c0f080470143037c06d804f0f2a01be076800e8043004406d802100de0a64050893280df008407780110c9202d400f86550186036c300800f00de194437484130afa13bc3ca81c109160782037c02100de03bc0088649016a007c32a80df0772018c174848d00ce191c15880310c110286010804f0022024e06f80ec8043004406f807101de007c103865480230a7c01081dd03b2004404982b50c66057c05d80b900e203940074093802200840ec81dd016a0ee415a86330e1a1994085810700aa0f92008c02103c2115401081d904ba1d8c0af801102de07840e080b50c920e8c3b1804f07720ba415f80c50c8e0bfc1d7844706260df415883510ca2122445940118042076412e876302be013c0f081c1057e02d4077828b0126003c00880bf021a0f84323820d01420454177845d0189028606285510559024e01081d904ba1d8c0af816f009e01cc05a81e103820afc077828b012602dc05086b10226191c1068443083a03542e485b905fe08a415742678aae194a130c89f001d097605a81ff8f9e1952010c021113e11c2010c1ff00420afc05a81fd04f2195205ac64b04ba0f6c05a82b903c21bf20ffc7950ec507f63248189854a195205ac1890c9602d412e83d50c92099c31941898c96038c363800f0c96038c13081fd03fe02ec0c4816f0c6507fe32581dd0df906260fe864b031207fa133c1fd0c9609741ea82a501c6) (q (ReplayFast.packedGroup 6 0x3c402386510036094403f404791c60b04275857f011e074403f401b806e18a4008864305820a0414888e30b2a01fc24e80370c52004432182c102c60a0414880a10a5213540808770802b192430b8653031a011c3f5865501921944469863d056a110c17a843f070a01f42ca84a5006e006c3f88529014613e427a8235016200542ff80970b59028e21f838500fa110c0b1803701be16cc2dd85ab02aa0054051807f0996226200dc43f070a01f4221859502c600dc26a801b01be1aa404bc5bb02a9006e252801b0fda16bc05881cb0029006e1d287dd02aa0ebc1f8801b0b86119404b85a1038607d2058c647094a18a42f085af0662005442e81c90c960f0c32140478c2e194c31e84a50c92011c46980c90311011e0c682b50c7a192430b8653006e011c32880c9012b15c432a404782c600dc08c8095008e0afc3d3843d0a5a14bc261814f02de16e435486110b861f740c3801b0162117c421416f898621040b7861108ca061e38e8759075d05be2d183a508ca0eba0a7c0950232061c1b5860f0c220ebc2e685b90aa6239c0a740478232195404a816302de011c2dc8611030d058e0b182c5060105be20982c3032e1e9a023c1190caa025401b86290b4a1784023864305020b040b74047882615f402384ef0c8e14a426a886d0c960cbc1ed82b70799063631e86490c2e194c01b81fd0dbe21bc31281930192194446988fb0956139447b8723057e06342098197887a1e6a0c6c4ab0b6616ac2dc85c3008e00540aa86a909aa1fc4051889882ab0e943ee83af07e2006c04b80b0819315fc0aa818d0af2104c3538633081e03220aac4eb0afe05520c9c64910de1b7c31285b90c2207f415286170ca60d940c386510afe13ac0c68155803a104c2b98155087e0df4132418d8afe15e43c2836307e603220c3c35904aa12ac2ca8381084e14bc1b5871c830b1274096887b002900762bf801c827304e435a418189a219520bbc37d0ee9057e216865482b706fc10e84cd044904c60988632829b0e6c490414b880218ca0a1c3ff0c6501ae214806a826702ac3244113897a044c1fd87b6822704cc08986550aae04f632482a50c8904ce0998275097a138c2b283110a3e1124285413b86360c7440441338a1e231208ac3fb06c5044e08984bd09d6144c2b24113897a14242ba84e30a1212f42178265085e138c25e839d027601c2085c2810846183c2e685bf022e131c4114109831a18ca05ec0bd0c6503ee0b9888901fd03d6202863280df06041d781b700dd03ce0c9863281e31ab432a404b8096037400740cb81961a42076c2830aa9039622a88bd0be21fe43f88287038e06d41d2871306d606a427040e38faa247416f8263061501a624684f70f4a050c07281cb118e1b8c12b81f109aa136c3c980690d51036e124851680bb0e1c02e8367045614da05fc4a5017e073407d40cf850204cc1bd4089874e029c1d8407b8fbe11b423584db08b2036a03ac3a108a101ae1ec844c80b309241814051874a105c2b584fb0ffa1fec3ee83af00fa169400d80970be21672012c4f70921004e1408491039a126c39382d10d360afc169801300a203bc079807500b201ac012807b0ca6157422384d30a3a0794328407b8c721574223851d081218da03ac1cd0ffe0a0434d883f01e60afc393849109de194c2fd857680d71c9c3224051839a1ffc32a80510c5101660bc807500f607e2028c2810d360afc24884ef0f1e004c0e682810d360b4c14982d10e4e110c24881cd093605cc07a806b03f217ac12f8523087d009624884ef0b0615da009c2810d360afc0e687ff0e4e1244277801300a219543ff80250af610b414082930c52033c325405180260a0434d82bf039a1ffc02880ed02161a0a028c727039a1ffc14080130d360afc24884ef0aee00962c784b90cc5004e0e6872700260144078883f05020a4c06181eb0c8a12e432481990c660f7c20280bd08a60edc084834b0112009402c405180260a0434d82bf039a0a4c3ff849100a218c407680e3107e18ea071c0e302ee1a02028c1cd05020a4c061869b057e1c9c277883f0226033c08a80508227045431540518cb619741e8842d0791004e140869b05a60afc0e682930ffe0b44393849109de20fc089805109ba004c08a81770c55004e24884f1039a126c318814b0d520e943ee855508ba004a028c83f057e0a0402880ed0c761a04071c19301c50146277811500a2198208ac4b90af610b4217872f0a32189c0678634822703cc089819909721862089c49105021c9c34d82bf05a603cc07781cd0526014433084f109ba040422a855482030e943bf85cb0c09014627784d100a215ec32e84130746085442e40f3839a03c63ff865481db0b0436c40e3898a1a7205ac1790d09004e07980f100260a3411687388123115427b88650d0e039419785f90bc217b43f685270a520e2412d406d82020cca033c7d5030e066c029c72f0eca0c2a028c4d1085a15ea00fc52f045e149a00ec5750af211fc277801f003a191c15c80510c520afc2ac84550a2a192c1e780ed0186019c029864480cf0b8c08a864280a311fc00e86470572007c2ba84ef0ab2115428a88e10c95007623f857509de15e40288645091a1154171864305021b44039827f057e01b431e84b706e207a426986290de6119c00e852080a3) (ReplayFast.packedGroup 6 0x226c35d80c4808b020c0bf804480b30c2c188818f01050116064830c808702f4234403b8b5a183c022842700f2110200fc49d062e0e1440f8097068200ec199861b0bc21fb400f403782d202ac1664015810a05f41d58014805706d42cd859d0b5a00ac232881f0fd900ae0b680890ac2033c2d2824f0309007618d83a30196027414181c510160a3a003c4a5025a022403d831b0fbe129c0b686f30fe2001c2cd86910bba16b402181fb03ee093c0eb887b0832057200ac011002a1912008c011005605bc00e8188805700440b78083033609cc188401b84da006a00ec0bb0619006e079830e802300442ab80848023023c3228649006e18a4008808f010a191432480370c52007400d810900e900763218085003a19143248037010a18a432586890c8e0f8c00d802b012a0ad400d8193031a0afc12482fb0a2e092c2268407022a158c2678028805702143228649011e044c32880370c52192c344864707460cfc209818710ba1ba4137832b01a600ac11382b504b20a0416085f70f7e1bc435480af0fb900ae02a83e30a2e01c41cc848100561d7a00ec113003606a42b284e709da0d8c00e83f70236064c0c68059025e0bb2042c9290c8901d6089801b02be0f6406d8085031a101c12482bb0d2601d2084c15f010a063412482bb05da054411f408f8c7a0424133808e810f021c328408f8c8a192401b808f0c51042632287490211023e3228109011e006c329801b049a060437d8650811f1914084808f02be0f643a48653008e02140c682490a2e049a047c6450c9204243a4810f0ca6192c089804711a6100c15f8189031a13bc20984b310ba0df419582b511f6055c1f1811308a6101c08a808f05b6058a087c6490c961a2432340db8036057c042844d01b60632084c1090c8a043c32485571251042631e8827010e209c32284a50212194412a8653003606a42b284d309ce13b41b1801d0f72113a093c15f08a202141be84ef096504963a78650816b0bc415f876500e602d4435406b87f60664035411d84da06f2059c2750432087c1128217024e04a4092805f00c201c41878773001d01960d48564800b105c07840038006001405940538faa05fc0c780528053088410f802900c9046615f856f0826113422783d107be0e7432586290eca0e3c321410d8e861522078c7fb021903ae1a2843f0666105c37a40e986fa10f40b540c5818a247206ac3270261029e329855700fd023e3b380e8811b134c2ae80878226194a042c15f0325020e0aa814f00e1015e08c818c807b163400580f1032600f41f988c4807b163400580f103120554135814f00e200f41b1800b0b1a03c40c4815504d6053c03884e30a920234188403d89d20e542a440338ffe190a005c4eb007a002c19a80850b1a155c1908113037e03540c1862901060f9c0b48133088e00cc1be835706260472005c03d06420bdc1c1800b123a1634394400b89d600f419082f90aae021417b80a70016163408981bf036e0df4047844680170e0c1af858d0642044c0f3800d00160ca4043814d0aca015c1f9835306a20f9c29e80eb07d9021e29a85330622021c1a840a7814e231208ec3b50c9103a61a688a706a9029e2c681830c5200f419082f7070602142ab81130296158c1f98169029a029c1f3808302ee111a053c0e907d9023e0b48628810b00f4190858d010a029c004808f08720d8c1c884e9120e05342b281b707060dcc1a880570306079c17c408f807a0c842c6808f0716241c1b184e304ea05c2047c03d064216340bd4085807a1634190808502f60c840d7838b011e241c1b14085807a0c8417b803d064216341b48084814f155c01e858d0642003c053811d02f70eec042411d8642163408e839106c60da427182750a89047619081130b1a12d41b184e9064606dc2a6854304720e2c0c183e70699029e01e858d06420ef4042c363072213a40bd40838c5204cc487403d8aae192401e86470b1a18f413d892f0366020c188403d8c8e021425286490376070c05780ab014e1924089858d062e24bc38e83af036a154c3fd86290b4e166c0c185f90b8a190c199877f007a047414841c38e1e19220dfc14b0ac906f60c583108377052c46240858c8e19242c68113010a138c1b08369125e06cc4628275044a04842a4805f073d06de1a38704834f069c2b240858c920d8c32380850b1a15941bc892f036609d411241b1846a1bac2fe41978826030c1f641538796054c0cb4059832601640c6412182421042032c12100c904ae09586328353102c319417f82fe18ca02fc05f0c65049e0938632825304a4319406180c218ca0c7c18f0c65062e0c58632834f103c3194125824a18ca08dc11b0c65068e2b3843a832f159c21b41938aea19520c6c5790ca906262bb8654830f10bc32a416f897219520b1c3750ca905561738654829f0b9432a412f86ee195208cc2e30ca903c6179865481bf161c32a40c98b061952058c3d30791028e3fd812e81430d841ad409789521cda041c58d010502561f184b0811f138c0ea407f854a1922023c1130ca100762158654803712ec32a40158c2e192401b8653002a006c20980470ca2007404a4047806e18a4008864305820a04147829111c6127403f822b08fa0284430401b8c2e194c32480370c520054008864311c60b04140828f0522))) (q (q (ReplayFast.packedGroup 6 0x29400d85d5034217c43d283a3003e192c1fa86468037009405280ad000e006424e8051003500c600380190ff600bc01286430c7a211c41287ff0c9613bc27b8074805f001c00c849d004a01a402888cf0fee1fec017803705b200c40da8081074e029414482430bee1f8435440378bb216d401c8257055500be0038019093a1fec0288025119e1ffc37280c7038a006443d859d0fda090a012c629000e0eac03f8645005e0094013863c805f00bc0038019093a1fec3fb812d02da022402885b5006309dc16c4025804a001c00c849d005e05b41d5807f00a21fdc3fd81910b6a1f6c11887c0804b0064003849d005e0144096816d0112190c4238025026e088c2cf402f800e0eac03f86450c52001c00c802f031601443fb87fb016a0c24139872f054607043d280cc805f001c1d5807f0c8a00c400380190c861fdc3fd88250d5a0b543c984f3082e18a40038019108e00bc3d4849d062e1adc0368340805f001c00c8847093a0eac03f80910c7a192c01786468063190c00c80070fee00141d5807f108e0a043ff88250d5a0b5437281c509e6105c09c882b055a084c15e85b70bdd009624e8025036a0b642e24025838a0a0c06b401b8fbe0eb409d807a802b194c002c007075601fc3228007003200143a784a50aba137c26b8015003601bc23287fb02ea182c03980770eca0a7200dc01b000b0eac00c874f0009006e00c80070aba137c26b874f0c86211401640198032006c3244021800e1ffc412819d1055006e0188021006e0094003801b094a09f43288275098a014c32187ff108a2094277810d072e191c18b881f036100de3a78025810e006c01280070a36008407981eb0ca617940d4850700a6134c01b86430f661ffc356882500d6070420984ef089a0d24027402580360084079801900b606a4329401b80620084079801b027e194200dc74f010e18f400d82a70ca5006e0258629000e127401087f70ca61794032801b09a60afc3c9884d06360c7432187ff028e0694356802507de20aa012c38f10761b943568825018e042a010c02100321922010c83f010e00843148025094a02ac1da831b0fba059446780310ca6179402280670c850116003809b094a01240ac883309aa1fc2012c031004a01143288113098a0e5c320808d0481011601086290156001c01287210c7a192c1eb878b07d10096010862901560ed418b8646804320fc02a84a50062001c09686530bca011c0718643004a015c323802107460cfc0448059000e009425280450091016622c80ec8043179407186430042001a02bc4a5025a0c5c2b08089103e136c42f81b50091015641f80310097066431e81070ca5012600386910b3620143ed82571031011621080d08063001c09e80198032185c018864480830b5c45b4019803200c60188041000e03d4079865104ea131408c830e808320fc1334037894a001c27b86f300921e92018c74f04cd006600380a71225004632480058c7a194402282750052001c0088005067a0c5c49783eb0aba06cc26984d709be089410f87fb0e1e0ebc40f871d041e026400c808b0b7e17442eb86290c9606e405188bf033e104c08b8061079220ac00780e70c850016014804500221944002864704ea12dc314803108f6190a018c0070aba134c26b84df01e2030415b84ef0a02151c3da837d1091001632380070c52157401b809309ae05940028007108e0086018864a800b001c13e8455091a0014078808b018217442f382b708ee045c28081cf042620aa008c0450052001c32880ef004e004432384a3062e24bc2ae846109ae137c32187fb0e3a1c3c1d7881f00c600642a98101011616fc2ea85b10bea028c0d08041052e12141994011804e09d400384b700aa127c0108643020606ac0e08847001e192c06e83db00221154472836c808b04f400340298052192201ec76902a60f12014c00700fe18f432886b3007a00a4322865300870c5c25184eb118a163418c81b3076a18a4055814b0166016201ec6b30ca200a43228653000e13ac2c6800b08aa12343148647016e0904277837d056e11d442b8447065e055c0b981610bc206b42d281d10c8500a6322865309d623142c680a1023a1d2c0828195029200a2017c3fd07b6012c01780708077062c02140318d5a065c372402d85aa0b4441284c90bf900ae246847b0281004624681410096004401883fc803b16340c14017805a17fa00ac31700dd001e0038015107e049406f808480230cec458400784ce194c3248045000e004400a80c9003a004400b84a5002a02240968079007a18a432186510266026c0ac887b01ed005e3248011002a032400b801d8c52015c2098868802f004400a80170c5204cc0b487d1117e21a407c864b032e191a00bc0c908aa123404486290c8604cc0b487d101fe22fc3e68159076a1f7400b85530076023c2cd8189039e1e42003c0150192011400880ef01c6020c25286490c8604b40448013007a1944015803d0ca219240b68089094a04b407784a70fbe001c03d8647003a134c22f864b024615941ed83c50a56104c090843f06de14942a04083802a18f406481050e9606540414045808a194a047c2bf0a76020a022c045002901663d981a706c50116064805904e60114397408584ea016203cc0130c8501d600f81c10eb501c602a833b0222) (ReplayFast.packedGroup 5 0x1c240f980fc801f001c00c841b0c96104c22a84a5000a0304323831f08ee02c436181cb03de2422006c00700321d3c2ae88210ff6137c006856b119601f43d5400d800e006425284130836105c00685ff007e03ac2f0816700b9003632585050c8d000600080351051000e0058007003218f402981a3005600343fd8041001e157426f80030032001c20b84c908860afc0ab860c801f115400384d70abe13f415482ca80071154003800900320a2c00286a90b460d7403981730b8617743b2860d02fe1b3c06180f9026a0acc00180c100990036029826d000e078421a834703c6008c3b283070172003c02f812b013e0a82005c6530c86001c00c8009000a002c22a800d0aba137c16a86e50906132400b400d800e13f4412400b80121d3c4108007003220943ff86ad046a0842004c01b0c52004400c800700a6062c013800b017a068c13a830905be1d94170805f026204ac0a1811f001200340ad400b8022062c029800700160bc40028019034609d418482bf0eca01cc02f86030cce01043fd856d0ade05e427e837f0f69004600d86290016004400380190026190c42380bd03160064003863d0c9600ec1ea82b9007a0352009c07900150046002862d0cae004c008400b800a05f400580150c52006400380530316009c05e81a304ea0c2416f876505c2017c098812b02861bfc08f8433114a086a005c00b0037155c00ac0050c91002e314800b0c8600640038847002202f40c58019000e18f4325811d07aa068c1c680e08023001400c80070c7e004408e851b0345002e32986430e9e0064003855d1042137c0164005800e0eac03f8645003e0a2c00380190756001400d8029094a005400e80ef119e194400580430ff6115407288430b4e166c05185f908361bbc197889308ee072c2da401d8042007431440218036194200fc01f0756006c328800700320014014800b0c860734019401f8756006c00c80050052007c32880070cb2211c33980210e1605a4055872d015219ac07f83b506fa0cd41908144804300641d58005003600a42528007026e04b4044850c803f00641d58005003600a40038643108e005400f80ef0ca2002c02180be803f00641d58005003600a4003884705a2209416a86e5108a132409c8021098e20aa00dc0070032127401887fb00a20a2c012801b0fc200dc017838902e603ec22280f90fda118420d85c7003d00be0038019093a1fec3fb8051005e0eac03f81910fb61aa201bc007003212743f087fb0fee0144018828b004a1f7c16c87130d521ea42e2817301f6111407c845f0836007e42180d8803700bc31e8007003200c43fd8025015a)) (q (ReplayFast.packedGroup 2 0x19242ab80070002185c001400780021912001c007014e198a000c0050c92155c32980050c92002c0018007001200640f582f1001a01a432882750aba208426984df008200040788443087e0cf419c80e880030a2c00c8007082e1ed40b980070032107c20d80050b4616641ae85c90be61774000800f007e) (ReplayFast.packedGroup 0 0x143248557000220fc3294001800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2289522 : (runProg 6 (evenMask 217) (s2289522,get4 s2289522 0) p2289522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h28 h33 h44 h46 h50 h58 h59 h60 h61 h64 h90 h92 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u86 := (R (R (R Z3999 u22 22) u26 26) u90 90)
  have u29 := (R (R (R Z4018 u26 26) u90 90) u93 93)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2289522 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1002,Z2365,Z3666⟩,⟨(R Z360 u136 136),(R u57 (R u29 Z1248 29) 57),(R Z2643 u113 113),Z4164⟩,⟨Z574,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2824,Z574⟩,⟨Z788,Z2025,Z3293,Z788⟩⟩,⟨⟨(R u65 Z63 65),(R (R u86 Z1126 86) u94 94),Z2394,Z3854⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u50 Z2660 50),(R (R Z436 u89 89) u105 105)⟩,⟨Z652,Z1749,Z2866,Z652⟩,⟨(R u1 Z814 1),(R Z2060 u103 103),Z3323,(R u1 Z814 1)⟩⟩,⟨⟨(R Z162 u3 3),(R u71 Z1169 71),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3997⟩,⟨Z484,(R u29 Z1554 29),Z2700,Z484⟩,⟨(R u7 Z725 7),(R (R Z1839 u44 44) u164 164),Z2904,(R u7 Z725 7)⟩,⟨Z917,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3415,Z917⟩⟩,⟨⟨(R u86 Z290 86),(R u86 Z1209 86),(R u50 Z2548 50),Z4075⟩,⟨Z526,Z1585,(R Z2777 u22 22),Z526⟩,⟨Z765,(R u101 Z1892 101),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),Z765⟩,⟨Z952,Z2264,Z3517,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1019,Z2370,Z3690⟩,⟨(R u71 Z367 71),(R u57 (R u29 Z1254 29) 57),Z2647,(R u71 Z367 71)⟩,⟨Z594,(R (R Z1653 u92 92) u94 94),Z2834,Z594⟩,⟨Z795,Z2031,Z3300,Z795⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1132 7),Z2409,(R (R Z3942 u26 26) u90 90)⟩,⟨Z451,(R u29 Z1449 29),(R u60 Z2664 60),Z451⟩,⟨Z696,(R (R Z1763 u97 97) u114 114),(R (R Z2881 u64 64) u184 184),Z696⟩,⟨(R Z833 u145 145),(R Z2086 u33 33),Z3328,(R Z833 u145 145)⟩⟩,⟨⟨Z179,(R u71 Z1175 71),Z2476,(R (R Z4025 u26 26) u90 90)⟩,⟨Z497,Z1558,(R (R Z2722 u61 61) u181 181),Z497⟩,⟨(R u71 Z739 71),Z1852,Z2909,(R u71 Z739 71)⟩,⟨Z922,(R (R Z2219 u105 105) u123 123),Z3427,Z922⟩⟩,⟨⟨(R u7 Z314 7),Z1215,(R (R (R u50 Z2563 50) u58 58) u178 178),Z4110⟩,⟨Z538,Z1597,Z2793,Z538⟩,⟨Z771,(R u37 Z1908 37),Z3231,Z771⟩,⟨(R Z969 u67 67),(R Z2273 u124 124),Z3545,(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨Z35,(R u29 Z1041 29),Z2377,Z3754⟩,⟨Z386,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u50 Z2651 50),Z386⟩,⟨(R Z598 u92 92),(R (R Z1658 u92 92) u94 94),Z2841,(R Z598 u92 92)⟩,⟨Z799,Z2049,Z3310,Z799⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1145 7),Z2420,Z3959⟩,⟨(R Z461 u26 26),(R (R (R u29 Z1472 29) u61 61) u157 157),Z2679,(R Z461 u26 26)⟩,⟨(R Z704 u94 94),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2887,(R Z704 u94 94)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3359,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z185,Z1191,Z2486,(R (R Z4030 u26 26) u90 90)⟩,⟨Z509,(R u29 Z1564 29),(R (R Z2748 u113 113) u125 125),Z509⟩,⟨(R u71 Z748 71),Z1867,(R u57 Z2927 57),(R u71 Z748 71)⟩,⟨Z935,Z2250,Z3449,Z935⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u86 Z1221 86),Z2606,Z4143⟩,⟨Z547,Z1606,Z2807,Z547⟩,⟨Z775,(R u101 Z1934 101),(R (R (R Z3235 u61 61) u64 64) u191 191),Z775⟩,⟨Z976,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3613,Z976⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u86 Z1056 86),Z2386,Z3820⟩,⟨(R u1 Z396 1),Z1384,(R u60 Z2655 60),(R u1 Z396 1)⟩,⟨Z626,Z1727,(R Z2855 u103 103),Z626⟩,⟨Z803,Z2055,Z3318,Z803⟩⟩,⟨⟨Z158,(R u71 Z1161 71),(R Z2434 u103 103),Z3978⟩,⟨Z473,(R u29 Z1510 29),(R (R Z2694 u114 114) u124 124),Z473⟩,⟨(R u7 Z716 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2893,(R u7 Z716 7)⟩,⟨(R (R Z885 u22 22) u26 26),Z2170,Z3386,(R (R Z885 u22 22) u26 26)⟩⟩,⟨⟨(R Z190 u67 67),Z1202,(R u57 (R u50 Z2497 50) 57),Z4048⟩,⟨(R Z519 u3 3),(R u29 Z1569 29),(R u50 Z2764 50),(R Z519 u3 3)⟩,⟨Z759,(R u37 Z1875 37),(R (R u122 (R (R Z2998 u90 90) u114 114) 122) u124 124),Z759⟩,⟨Z945,Z2256,Z3500,Z945⟩⟩,⟨⟨(R u7 Z341 7),Z1225,(R (R Z2619 u59 59) u179 179),Z4152⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1627 u28 28) u160 160),Z2813,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z779,(R u101 Z1940 101),(R (R Z3260 u123 123) u125 125),Z779⟩,⟨(R (R Z995 u28 28) u148 148),Z2356,Z3651,(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1008,Z2366,Z3668⟩,⟨(R u71 Z362 71),(R u57 Z1250 57),(R (R Z2644 u113 113) u123 123),Z4167⟩,⟨Z577,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2829 u39 39),Z577⟩,⟨Z790,Z2026,Z3294,Z790⟩⟩,⟨⟨(R u65 Z64 65),(R (R u86 Z1127 86) u94 94),(R Z2404 u39 39),Z3866⟩,⟨Z440,(R (R Z1392 u92 92) u123 123),(R u60 (R u50 Z2661 50) 60),Z440⟩,⟨Z664,Z1751,Z2869,Z664⟩,⟨(R u1 Z817 1),(R u57 Z2067 57),Z3324,(R u1 Z817 1)⟩⟩,⟨⟨(R Z163 u3 3),(R u71 Z1171 71),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R (R Z4017 u26 26) u90 90)⟩,⟨Z493,(R u29 Z1555 29),(R u37 Z2703 37),Z493⟩,⟨(R Z728 u143 143),(R (R Z1842 u44 44) u164 164),Z2906,(R Z728 u143 143)⟩,⟨Z918,Z2201,Z3417,Z918⟩⟩,⟨⟨(R u86 Z293 86),(R u86 Z1210 86),(R u50 Z2551 50),Z4077⟩,⟨Z529,Z1586,Z2781,Z529⟩,⟨Z768,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u122 Z3201 122),Z768⟩,⟨Z958,Z2267,Z3519,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1021 u92 92),Z2371,Z3696⟩,⟨(R u71 Z368 71),Z1341,(R u50 Z2648 50),(R u71 Z368 71)⟩,⟨(R Z595 u92 92),(R (R Z1654 u92 92) u94 94),Z2836,(R Z595 u92 92)⟩,⟨Z796,(R Z2033 u39 39),Z3304,Z796⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1135 7),Z2411,Z3945⟩,⟨Z453,(R (R (R u29 Z1469 29) u61 61) u157 157),(R u60 Z2665 60),Z453⟩,⟨(R Z699 u94 94),Z1765,(R Z2882 u184 184),(R Z699 u94 94)⟩,⟨(R u65 Z840 65),Z2117,Z3351,(R u65 Z840 65)⟩⟩,⟨⟨Z181,Z1182,Z2482,(R (R Z4026 u26 26) u90 90)⟩,⟨Z499,Z1560,(R u101 Z2729 101),Z499⟩,⟨(R u71 Z742 71),Z1857,Z2910,(R u71 Z742 71)⟩,⟨Z924,(R (R Z2220 u105 105) u123 123),Z3430,Z924⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1217,(R (R (R u50 Z2565 50) u58 58) u178 178),Z4112⟩,⟨(R Z540 u67 67),Z1598,(R u86 Z2794 86),(R Z540 u67 67)⟩,⟨Z772,(R u37 Z1911 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z772⟩,⟨Z970,(R Z2275 u124 124),Z3550,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1046 u5 5) u22 22),Z2382,Z3756⟩,⟨Z387,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u60 Z2652 60),Z387⟩,⟨Z599,Z1712,Z2843,Z599⟩,⟨Z800,Z2051,(R Z3311 u124 124),Z800⟩⟩,⟨⟨Z141,(R u7 Z1146 7),Z2424,(R (R Z3962 u26 26) u90 90)⟩,⟨(R Z465 u26 26),(R (R (R u29 Z1473 29) u61 61) u157 157),Z2680,(R Z465 u26 26)⟩,⟨(R u7 Z710 7),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2888,(R u7 Z710 7)⟩,⟨Z864,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3382,Z864⟩⟩,⟨⟨Z186,Z1199,Z2487,(R (R Z4032 u26 26) u90 90)⟩,⟨Z512,(R u29 Z1565 29),Z2753,Z512⟩,⟨(R u71 Z749 71),Z1868,(R u57 Z2928 57),(R u71 Z749 71)⟩,⟨(R Z938 u3 3),Z2251,Z3469,(R Z938 u3 3)⟩⟩,⟨⟨Z334,(R u86 Z1222 86),(R (R Z2615 u59 59) u179 179),Z4145⟩,⟨Z548,Z1608,Z2808,Z548⟩,⟨Z776,(R u101 Z1936 101),Z3257,Z776⟩,⟨Z982,(R u101 Z2304 101),Z3632,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1075 u69 69) u93 93),Z2388,Z3823⟩,⟨(R u1 Z398 1),(R (R Z1388 u89 89) u92 92),(R u60 Z2656 60),(R u1 Z398 1)⟩,⟨Z629,(R u50 Z1729 50),Z2859,Z629⟩,⟨Z804,Z2056,Z3319,Z804⟩⟩,⟨⟨Z159,(R u71 Z1163 71),Z2435,Z3979⟩,⟨Z477,Z1516,(R (R Z2695 u114 114) u124 124),Z477⟩,⟨(R u7 Z720 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2894,(R u7 Z720 7)⟩,⟨(R u86 Z891 86),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3388,(R u86 Z891 86)⟩⟩,⟨⟨Z247,(R Z1203 u22 22),(R u57 Z2499 57),Z4070⟩,⟨Z522,Z1571,(R u50 Z2765 50),Z522⟩,⟨Z761,(R u37 Z1876 37),Z3158,Z761⟩,⟨Z947,Z2258,Z3501,Z947⟩⟩,⟨⟨(R u7 Z342 7),Z1226,Z2639,Z4158⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2815,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z780,(R u101 Z1941 101),(R Z3262 u123 123),Z780⟩,⟨(R (R Z996 u28 28) u148 148),Z2358,Z3661,(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1017 u92 92),Z2368,Z3670⟩,⟨(R u71 Z363 71),(R u57 Z1251 57),(R Z2645 u123 123),(R u71 Z363 71)⟩,⟨Z579,Z1641,(R Z2830 u39 39),Z579⟩,⟨Z791,Z2028,Z3298,Z791⟩⟩,⟨⟨(R u65 Z65 65),(R (R u86 Z1128 86) u94 94),(R Z2406 u39 39),Z3868⟩,⟨Z444,(R (R Z1393 u89 89) u123 123),(R u60 (R u50 Z2662 50) 60),Z444⟩,⟨Z687,Z1753,Z2875,Z687⟩,⟨(R u1 Z823 1),(R u57 Z2070 57),Z3325,(R u1 Z823 1)⟩⟩,⟨⟨(R Z164 u3 3),(R u71 Z1172 71),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4019 u26 26) u90 90)⟩,⟨Z494,(R u29 Z1556 29),(R u37 Z2712 37),Z494⟩,⟨(R u71 Z733 71),(R (R Z1843 u44 44) u164 164),Z2907,(R u71 Z733 71)⟩,⟨Z919,(R (R Z2217 u105 105) u123 123),Z3424,Z919⟩⟩,⟨⟨(R Z295 u69 69),(R u86 Z1212 86),(R u50 Z2560 50),Z4078⟩,⟨Z531,Z1588,(R u86 Z2783 86),Z531⟩,⟨Z769,Z1905,(R (R Z3208 u94 94) u125 125),Z769⟩,⟨Z961,(R Z2270 u124 124),Z3524,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1022 u92 92),Z2373,Z3701⟩,⟨(R u71 Z369 71),Z1358,(R u60 (R u50 Z2649 50) 60),(R u71 Z369 71)⟩,⟨(R Z596 u92 92),(R (R Z1655 u92 92) u94 94),Z2837,(R Z596 u92 92)⟩,⟨Z797,(R Z2034 u39 39),Z3305,Z797⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1137 7),Z2414,Z3951⟩,⟨Z455,(R (R (R u29 Z1470 29) u61 61) u157 157),Z2666,Z455⟩,⟨(R Z701 u94 94),Z1773,(R (R Z2884 u64 64) u184 184),(R Z701 u94 94)⟩,⟨(R u65 Z843 65),Z2126,Z3352,(R u65 Z843 65)⟩⟩,⟨⟨Z182,Z1187,Z2484,(R (R Z4027 u26 26) u90 90)⟩,⟨Z500,Z1562,(R u101 Z2736 101),Z500⟩,⟨(R u71 Z745 71),Z1865,Z2911,(R u71 Z745 71)⟩,⟨Z926,(R Z2221 u123 123),Z3443,Z926⟩⟩,⟨⟨(R u71 Z320 71),(R u86 Z1219 86),(R (R (R u50 Z2567 50) u58 58) u178 178),Z4136⟩,⟨(R Z541 u67 67),(R Z1600 u93 93),(R u86 Z2799 86),(R Z541 u67 67)⟩,⟨Z773,(R u101 Z1932 101),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z773⟩,⟨Z971,Z2276,Z3551,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u86 Z1050 86),Z2383,Z3757⟩,⟨(R u1 Z389 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2653,(R u1 Z389 1)⟩,⟨(R u29 Z605 29),(R u50 Z1724 50),Z2847,(R u29 Z605 29)⟩,⟨Z801,Z2053,(R Z3315 u124 124),Z801⟩⟩,⟨⟨Z155,(R u7 Z1148 7),Z2427,Z3972⟩,⟨Z467,(R u29 Z1503 29),Z2683,Z467⟩,⟨(R u7 Z713 7),Z1799,Z2889,(R u7 Z713 7)⟩,⟨(R u50 Z868 50),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3384,(R u50 Z868 50)⟩⟩,⟨⟨Z187,Z1200,(R u57 (R u50 Z2490 50) 57),(R (R Z4033 u26 26) u90 90)⟩,⟨(R Z514 u3 3),(R u29 Z1566 29),(R u50 Z2754 50),(R Z514 u3 3)⟩,⟨(R u71 Z751 71),Z1869,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z751 71)⟩,⟨(R Z940 u3 3),Z2253,Z3495,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z339 7),(R u86 Z1223 86),(R (R Z2616 u59 59) u179 179),Z4146⟩,⟨Z551,Z1609,Z2810,Z551⟩,⟨Z777,(R u101 Z1938 101),(R (R Z3258 u123 123) u125 125),Z777⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z2317 101),Z3644,(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u86 Z1123 86) u94 94),Z2389,Z3824⟩,⟨(R u1 Z402 1),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u60 (R u50 Z2658 50) 60),(R u1 Z402 1)⟩,⟨Z632,(R u50 Z1732 50),Z2862,Z632⟩,⟨Z809,Z2057,Z3321,Z809⟩⟩,⟨⟨Z160,(R u71 Z1165 71),Z2444,(R (R Z3981 u26 26) u90 90)⟩,⟨Z479,(R (R Z1526 u22 22) u26 26),(R (R Z2697 u114 114) u124 124),Z479⟩,⟨(R u7 Z722 7),Z1818,Z2895,(R u7 Z722 7)⟩,⟨(R u86 Z902 86),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3390,(R u86 Z902 86)⟩⟩,⟨⟨(R u86 Z285 86),(R Z1205 u22 22),(R u57 Z2503 57),Z4071⟩,⟨Z523,Z1572,Z2767,Z523⟩,⟨Z762,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),Z762⟩,⟨Z948,Z2260,Z3505,Z948⟩⟩,⟨⟨(R u7 Z343 7),Z1227,(R (R Z2641 u113 113) u123 123),Z4160⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2817,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z785,Z2011,(R (R Z3263 u123 123) u125 125),Z785⟩,⟨Z997,Z2359,Z3663,Z997⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1018 u92 92),Z2369,Z3689⟩,⟨(R u71 Z365 71),(R u57 (R u29 Z1253 29) 57),(R (R Z2646 u113 113) u123 123),(R u71 Z365 71)⟩,⟨(R Z593 u92 92),Z1642,Z2833,(R Z593 u92 92)⟩,⟨Z794,Z2029,Z3299,Z794⟩⟩,⟨⟨(R u65 Z66 65),Z1129,(R Z2408 u39 39),Z3939⟩,⟨Z447,(R u29 Z1448 29),(R u50 Z2663 50),Z447⟩,⟨Z693,(R (R Z1761 u97 97) u114 114),(R (R Z2880 u64 64) u184 184),Z693⟩,⟨(R u1 Z830 1),(R u57 Z2074 57),Z3327,(R u1 Z830 1)⟩⟩,⟨⟨Z178,(R u71 Z1174 71),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),(R (R Z4022 u26 26) u90 90)⟩,⟨Z496,(R u29 Z1557 29),(R u37 Z2716 37),Z496⟩,⟨(R u71 Z736 71),(R (R Z1844 u44 44) u164 164),Z2908,(R u71 Z736 71)⟩,⟨Z921,(R Z2218 u105 105),Z3425,Z921⟩⟩,⟨⟨(R u7 Z305 7),Z1213,(R (R (R u50 Z2562 50) u58 58) u178 178),Z4105⟩,⟨Z535,Z1589,(R u86 Z2788 86),Z535⟩,⟨Z770,(R u37 Z1906 37),Z3211,Z770⟩,⟨(R Z964 u67 67),(R Z2272 u124 124),Z3525,(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1023,Z2375,Z3752⟩,⟨(R u71 Z370 71),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u50 Z2650 50),(R u71 Z370 71)⟩,⟨(R Z597 u92 92),(R Z1656 u94 94),Z2839,(R Z597 u92 92)⟩,⟨Z798,(R Z2035 u39 39),Z3306,Z798⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1139 7),Z2418,Z3958⟩,⟨Z458,(R (R (R u29 Z1471 29) u61 61) u157 157),(R u60 Z2667 60),Z458⟩,⟨(R Z703 u94 94),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2885 u64 64) u184 184),(R Z703 u94 94)⟩,⟨(R u65 Z849 65),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3353,(R u65 Z849 65)⟩⟩,⟨⟨Z184,Z1189,Z2485,(R (R Z4029 u26 26) u90 90)⟩,⟨Z503,Z1563,(R u101 Z2742 101),Z503⟩,⟨(R u71 Z746 71),Z1866,(R u57 Z2926 57),(R u71 Z746 71)⟩,⟨Z932,(R (R Z2222 u105 105) u123 123),Z3446,Z932⟩⟩,⟨⟨(R u71 Z321 71),(R u86 Z1220 86),Z2594,Z4139⟩,⟨Z546,(R Z1603 u93 93),Z2806,Z546⟩,⟨Z774,(R u101 Z1933 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z774⟩,⟨Z973,(R u37 Z2291 37),Z3598,Z973⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u86 Z1053 86),Z2385,Z3810⟩,⟨(R u1 Z392 1),(R (R Z1367 u59 59) u155 155),Z2654,(R u1 Z392 1)⟩,⟨(R Z621 u5 5),(R u50 Z1726 50),Z2850,(R Z621 u5 5)⟩,⟨Z802,Z2054,(R Z3316 u124 124),Z802⟩⟩,⟨⟨Z156,(R u7 Z1149 7),(R Z2432 u103 103),Z3976⟩,⟨Z470,(R u29 Z1504 29),Z2692,Z470⟩,⟨(R u7 Z714 7),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2890,(R u7 Z714 7)⟩,⟨(R u50 Z880 50),(R Z2165 u105 105),Z3385,(R u50 Z880 50)⟩⟩,⟨⟨(R Z188 u67 67),Z1201,(R u57 (R u50 Z2493 50) 57),Z4041⟩,⟨(R Z515 u3 3),(R u29 Z1568 29),(R u50 Z2758 50),(R Z515 u3 3)⟩,⟨Z758,Z1870,(R u122 (R u121 Z2978 121) 122),Z758⟩,⟨(R Z943 u3 3),Z2254,Z3496,(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z340 7),(R u86 Z1224 86),(R (R Z2618 u59 59) u179 179),Z4151⟩,⟨Z557,Z1620,Z2811,Z557⟩,⟨Z778,(R u101 Z1939 101),(R (R Z3259 u123 123) u125 125),Z778⟩,⟨(R (R Z994 u28 28) u148 148),(R (R Z2325 u105 105) u125 125),Z3645,(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u86 Z1124 86) u94 94),Z2392,Z3825⟩,⟨(R u65 Z424 65),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u50 Z2659 50),(R u65 Z424 65)⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1734 u33 33),Z2863,(R (R Z651 u69 69) u93 93)⟩,⟨Z811,(R Z2059 u103 103),Z3322,Z811⟩⟩,⟨⟨Z161,(R u71 Z1167 71),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3990⟩,⟨Z481,Z1553,(R (R Z2699 u114 114) u124 124),Z481⟩,⟨(R u7 Z723 7),Z1831,Z2902,(R u7 Z723 7)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3413,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨(R u86 Z287 86),(R Z1206 u22 22),(R u50 Z2547 50),Z4072⟩,⟨Z525,Z1584,(R u50 Z2770 50),Z525⟩,⟨Z764,(R u101 Z1891 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z764⟩,⟨Z950,Z2262,Z3506,Z950⟩⟩,⟨⟨(R u7 Z344 7),Z1228,(R (R Z2642 u113 113) u123 123),Z4163⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1630 u64 64) u160 160),Z2821,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z787,Z2022,Z3292,Z787⟩,⟨Z999,Z2362,Z3665,Z999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2289522 ok2289522)
