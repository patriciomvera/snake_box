import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139651399532616) (lf 155653) (lf 155653)) (lf 1368103) (lf 6510223433) (lf 16510632146)) (node (lf 112711552835717) (lf 7449468967) (lf 1810525) (lf 3211535)) (node (lf 963857191877664902) (lf 173731159187508) (lf 9445746397716005191888) (lf 3178861)) (node (lf 10625756967207516225560) (lf 44535120437257) (lf 8255299691) (lf 109962437656616))) (node (node (node (lf 2483101701) (lf 15033172052) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 6107619411) (lf 68727664771132)) (node (lf 1433735) (lf 4362477609) (lf 139103053652125) (lf 3277089)) (node (lf 972878685320454294) (lf 106115691389105) (lf 15369789603) (lf 12080701492)) (node (lf 123708011454617) (lf 647245) (lf 8389501005) (lf 1409108))) (node (node (node (lf 1630343) (lf 139653278580836) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 47834259308566) (lf 141304358756543)) (node (lf 14026940553) (lf 417811) (lf 105784551419033653416149022) (lf 3326269)) (node (lf 87971467575436) (lf 46734412161093) (lf 1062977070778040484) (lf 98966247473176)) (node (lf 1017906985415508131) (lf 1679437) (lf 7449960551) (lf 126455917625396))) (node (node (lf 110511187370117) (lf 95119232770189) (lf 123159866687688) (lf 3195139)) (node (lf 5704687641) (lf 106115288703129) (lf 53332689952801) (lf 3178833)) (node (lf 12819095707) (lf 1026932878649893058) (lf 8781695141208057757862) (lf 12886179904)) (node (lf 125905692565667) (lf 15906480269) (lf 7449747505) (lf 1695939)))) (node (node (node (node (lf 1106053) (lf 14362992726) (lf 1106053) (lf 1106053)) (lf 56628003282983) (lf 101553310987325458780586000) (lf 8523849851)) (node (lf 253969) (lf 11745452199) (lf 53332555767885) (lf 3326223)) (node (lf 1677910025) (lf 17114341567) (lf 9445746397715736690848) (lf 3244399)) (node (lf 123705863954589) (lf 43985364615176) (lf 15906726115) (lf 117659019165736))) (node (node (node (lf 565253) (lf 17046683732) (lf 565253) (lf 565253)) (lf 22542538801160) (lf 14430134419) (lf 140754468831452)) (node (lf 1187857) (lf 97318524526761) (lf 1135028616763637916) (lf 3309861)) (node (lf 1269787) (lf 141300197695649) (lf 1876069) (lf 1105999)) (node (lf 2617548835) (lf 876635) (lf 130307900350637) (lf 15436447846))) (node (node (lf 40134925950981) (lf 163830319898658) (lf 119311441649815) (lf 1153061708313116862)) (node (lf 7674638256168252833928) (lf 4094074917) (lf 140202833862875) (lf 3227973)) (node (lf 120957017759884) (lf 46734143692805) (lf 1062977070777794724) (lf 10201194520)) (node (lf 55528894275619) (lf 6241755205) (lf 7449927727) (lf 109964048269376))) (node (node (lf 110512261177481) (lf 130304007577765) (lf 1794139) (lf 3260675)) (node (lf 1237015) (lf 105565532881048) (lf 53332622835744) (lf 3342673)) (node (lf 14966841503) (lf 1630279) (lf 128108608659657) (lf 1695900)) (node (lf 125905692598437) (lf 647239) (lf 7382630448) (lf 15302418532)))) (node (node (node (node (lf 1204359) (lf 15302516836) (lf 1204359) (lf 1204359)) (lf 6912598055) (lf 123709085524113) (lf 8523833435)) (node (lf 647199) (lf 16040452263) (lf 12839366271999406669900) (lf 3277077)) (node (lf 101715631349911) (lf 17114325151) (lf 7181475939) (lf 3252619)) (node (lf 88521223381137) (lf 128107668906181) (lf 15772442795) (lf 138549740404776))) (node (node (node (lf 13221568645) (lf 138552827412566) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 5704933445) (lf 140754468831452)) (node (lf 3288604689) (lf 97318390276241) (lf 69825498701915) (lf 3326247)) (node (lf 14698127515) (lf 1153027620231119008) (lf 59930162274341) (lf 15033491552)) (node (lf 6644097059) (lf 1794253) (lf 130307497500845) (lf 13087703092))) (node (node (lf 40134926082057) (lf 11611234467) (lf 9076798002144061571222) (lf 141304358772929)) (node (lf 10403111059) (lf 12349513892) (lf 140202699612375) (lf 3260743)) (node (lf 2080595991) (lf 55531042021381) (lf 60480052543526) (lf 123155503644696)) (node (lf 55528894275589) (lf 14832771277) (lf 110621361574202983892762670) (lf 117660629778496))) (node (node (lf 147339658502148) (lf 1062946280693907620) (lf 4501428942933745877018) (lf 3350935)) (node (lf 2080563219) (lf 1556650) (lf 123710025212065) (lf 3211615)) (node (lf 53328528793625) (lf 1468229559387799623) (lf 128108541542600) (lf 15302099044)) (node (lf 99517413499013) (lf 1695943) (lf 1007667) (lf 13422420040)))) (node (node (node (node (lf 1597603) (lf 16913129596) (lf 1597603) (lf 1597603)) (lf 783718705347707014) (lf 1728595) (lf 68727732019261)) (node (lf 1302673) (lf 35737416622121) (lf 139103053766813) (lf 3277079)) (node (lf 119309428072601) (lf 4362567728) (lf 7181459491) (lf 10201653272)) (node (lf 123705863938193) (lf 8560226109437932765320) (lf 8389501035) (lf 1597612))) (node (node (node (lf 882795696314450053) (lf 138553498501216) (lf 882795696314450053) (lf 882795696314450053)) (lf 128105521160329) (lf 52232641470487) (lf 8523825246)) (node (lf 9731940489) (lf 434227) (lf 69825498701855) (lf 3195197)) (node (lf 981871590655615122) (lf 1630403) (lf 59380406452260) (lf 17046757502)) (node (lf 11476967587) (lf 1794243) (lf 1067481769849749676) (lf 12080283700))) (node (node (lf 84122371432581) (lf 1053937981860438178) (lf 123709622509769) (lf 141304291655872)) (node (lf 5704458259) (lf 409622) (lf 9371950412022486253726) (lf 3244363)) (node (lf 10805829787) (lf 125907840344261) (lf 131407143526567) (lf 139648178307096)) (node (lf 95119098552483) (lf 15906480325) (lf 1076488969238724782) (lf 138551351017536))) (node (node (lf 112710479126669) (lf 1433647) (lf 14967070931) (lf 3293449)) (node (lf 87421443301523) (lf 68723839311925) (lf 141302345474257) (lf 3342687)) (node (lf 53330676293657) (lf 8486466157489704943750) (lf 7449976939) (lf 11544100904)) (node (lf 6641602578041397330052) (lf 53331750395977) (lf 67076786634802) (lf 123158724870216))))) (node (node (node (node (node (lf 286725) (lf 688207) (lf 286725) (lf 286725)) (lf 25841275035683) (lf 53331750363153) (lf 17114783975)) (node (lf 112711552966797) (lf 11879702699) (lf 53332555817045) (lf 3244303)) (node (lf 963857191810515078) (lf 1423205656265465908) (lf 8302034753247350751392) (lf 3244397)) (node (lf 10625756967207516225552) (lf 43985364631620) (lf 7449960491) (lf 11274936360))) (node (node (node (lf 4630585349) (lf 15301640276) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 5839151123) (lf 563017030879117372)) (node (lf 1695903) (lf 3288670225) (lf 1135030266232520908) (lf 3326241)) (node (lf 972878684850667656) (lf 141300197744825) (lf 15772475619) (lf 12886007872)) (node (lf 123708011454609) (lf 876621) (lf 68726792429645) (lf 14362706006))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 51682885550102) (lf 1153061708850118878)) (node (lf 11879587985) (lf 1482805) (lf 105785658228184424664121374) (lf 3350935)) (node (lf 120957017759898) (lf 55530505183301) (lf 8707908163813707907236) (lf 105563317338136)) (node (lf 1351717) (lf 5436448837) (lf 8523735147) (lf 138550545711156))) (node (node (lf 110512261111941) (lf 130303739125925) (lf 123159866687640) (lf 3219847)) (node (lf 5704687621) (lf 101716973658265) (lf 53332555735073) (lf 3211601)) (node (lf 14966579355) (lf 918844288368394372) (lf 9076843046387410583718) (lf 1597596)) (node (lf 125906229436579) (lf 8707854109071898083468) (lf 7315529777) (lf 1597524)))) (node (node (node (node (lf 1204357) (lf 15033172047) (lf 1204357) (lf 1204357)) (lf 6912548903) (lf 123709085556937) (lf 8389615723)) (node (lf 385041) (lf 12819226795) (lf 68725987057749) (lf 3178773)) (node (lf 18143619768329) (lf 140200686117039) (lf 9445746396616225063072) (lf 3285391)) (node (lf 106113677910169) (lf 114912455614661) (lf 15906726059) (lf 123156577386536))) (node (node (node (lf 4630814725) (lf 123159664394326) (lf 4630814725) (lf 4630814725)) (lf 26391030841352) (lf 14698569875) (lf 17181941996)) (node (lf 2214731785) (lf 106114751783085) (lf 1135030266232406172) (lf 3211559)) (node (lf 10671595675) (lf 141300197630113) (lf 59930162520133) (lf 1695879)) (node (lf 2885984291) (lf 1486246157188972620) (lf 139104127639725) (lf 16912842876))) (node (node (lf 22541666230281) (lf 163834346455083) (lf 122609976533143) (lf 1148553160883421374)) (node (lf 1204243) (lf 32988906012708) (lf 140202833862871) (lf 3342661)) (node (lf 1302559) (lf 55530236715013) (lf 1892455) (lf 13892780056)) (node (lf 29139809902597) (lf 7315497029) (lf 8523735087) (lf 12885549120))) (node (node (lf 110512261243017) (lf 130304007577741) (lf 6376104027) (lf 3285391)) (node (lf 1677910035) (lf 101716906541208) (lf 53332488618016) (lf 3277149)) (node (lf 8191210140627843104918) (lf 56630687899719) (lf 128108608659625) (lf 1278036)) (node (lf 99517145063557) (lf 778319) (lf 7248412720) (lf 15436636262)))) (node (node (node (node (lf 1335431) (lf 15435874383) (lf 1335431) (lf 1335431)) (lf 10847144907794660253730) (lf 1008921229322191048) (lf 13946306041455445885018)) (node (lf 647215) (lf 16040583343) (lf 12839492372788973043788) (lf 3326229)) (node (lf 119307817394327) (lf 1144019871287591070) (lf 6778806307) (lf 3187075)) (node (lf 106113677893785) (lf 128107668971721) (lf 1071986469458690218) (lf 139649252048936))) (node (node (node (lf 11074117765) (lf 139652339056726) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 6241820741) (lf 2089087)) (node (lf 5436088337) (lf 106114751766673) (lf 53332690034719) (lf 3260715)) (node (lf 10671579283) (lf 1153027620231053472) (lf 59380406698052) (lf 15301927012)) (node (lf 3422904355) (lf 1925325) (lf 139104127393965) (lf 109963242962996))) (node (node (lf 9740061028098951421956) (lf 15772000427) (lf 9076770979996205891734) (lf 141304224555201)) (node (lf 14161240211) (lf 1482916) (lf 140202699579551) (lf 3342663)) (node (lf 6375596059) (lf 11953868503918762827780) (lf 56631426072614) (lf 125354526933016)) (node (lf 10773132748219717271556) (lf 15906513101) (lf 140203773485287) (lf 123158187999296))) (node (node (lf 86321394720901) (lf 1062946280693907596) (lf 14967087323) (lf 3178761)) (node (lf 5838659603) (lf 1556634) (lf 141302345490593) (lf 3244383)) (node (lf 53330676293663) (lf 127008023060679) (lf 128108541313192) (lf 15436316774)) (node (lf 125906229502117) (lf 1827023) (lf 811091) (lf 13893173320)))) (node (node (node (node (lf 873787397950718084) (lf 17046683727) (lf 873787397950718084) (lf 873787397950718084)) (lf 1035923583082487942) (lf 5839167571) (lf 68726792364093)) (node (lf 1433745) (lf 3288719401) (lf 139103322218701) (lf 3178785)) (node (lf 119309428007049) (lf 4362567712) (lf 13060772241828668530722) (lf 1278087)) (node (lf 123708011454621) (lf 8560262138234951729288) (lf 68726792478821) (lf 13423181896))) (node (node (node (lf 1122439) (lf 139653010145376) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 52232641372183) (lf 8523726942)) (node (lf 10805715085) (lf 3557187619) (lf 69825364451415) (lf 3244349)) (node (lf 88521223397517) (lf 1728707) (lf 130307497681093) (lf 10470227992)) (node (lf 15235063971) (lf 1925315) (lf 1135037413930401964) (lf 117659824472116))) (node (node (lf 92918464454789) (lf 97318390292645) (lf 123709622509721) (lf 141304157438144)) (node (lf 5704687635) (lf 3355754518) (lf 1843297) (lf 3260747)) (node (lf 10805829783) (lf 112713432342661) (lf 131407143297191) (lf 11275567144)) (node (lf 99517145063587) (lf 13758931085) (lf 1144045712696787118) (lf 139650862661696))) (node (node (lf 112711552868493) (lf 3288719403) (lf 14967070875) (lf 3326217)) (node (lf 118207768879251) (lf 173727132655668) (lf 141302345474209) (lf 3228003)) (node (lf 53330676293649) (lf 1646665) (lf 7315742819) (lf 98967321215016)) (node (lf 8412526040113757855906) (lf 5436448841) (lf 2023651) (lf 125357748158536))))) (node (node (node (node (node (lf 286739) (lf 1695828) (lf 286739) (lf 286739)) (lf 2751782947) (lf 5436416017) (lf 17114783959)) (node (lf 918820095555379332) (lf 11879702695) (lf 68725987057755) (lf 3260687)) (node (lf 1253401) (lf 12953575599) (lf 9445746397716005191840) (lf 3162479)) (node (lf 88521357631641) (lf 40136872591368) (lf 4501501009324950700074) (lf 13892911144))) (node (node (node (lf 106501) (lf 15435874388) (lf 106501) (lf 106501)) (lf 26940786663433) (lf 6107586579) (lf 68726725247036)) (node (lf 1695919) (lf 4362477585) (lf 1008927827197264028) (lf 3178789)) (node (lf 7969822190145161576584) (lf 141300197744817) (lf 15504007331) (lf 1597575)) (node (lf 8265006124671624741008) (lf 745551) (lf 13429788191944845590604) (lf 15033794656))) (node (node (node (lf 22541666164741) (lf 139653412798566) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 122610110882003) (lf 1153061708850118846)) (node (lf 14027071633) (lf 4094074931) (lf 105785658223678075989245982) (lf 3178821)) (node (lf 990879889489084556) (lf 42336097181701) (lf 1044961022799544484) (lf 13087473688)) (node (lf 29139809902627) (lf 6241787981) (lf 7449960495) (lf 139650057355316))) (node (node (lf 92919001391241) (lf 130303739125901) (lf 119311374549144) (lf 3227907)) (node (lf 1243022086067339268) (lf 106115288604825) (lf 53332622934096) (lf 3244369)) (node (lf 12819095703) (lf 1026930679425286276) (lf 9076870068535266164902) (lf 13423050824)) (node (lf 99517413531813) (lf 1695823) (lf 7382859856) (lf 14362894422)))) (node (node (node (node (lf 1335429) (lf 15034081376) (lf 1335429) (lf 1335429)) (lf 3154436131) (lf 114912724066449) (lf 8389615707)) (node (lf 647185) (lf 16040452267) (lf 68725987057741) (lf 3195157)) (node (lf 2214797321) (lf 140200686117023) (lf 1859683) (lf 3309935)) (node (lf 123705863954585) (lf 119311039013061) (lf 16040943843) (lf 125355600674856))) (node (node (node (lf 9463472261) (lf 125358687682646) (lf 9463472261) (lf 9463472261)) (lf 26391030824968) (lf 981902380672499858) (lf 17181941980)) (node (lf 3288473609) (lf 106114751783081) (lf 1826911) (lf 3227943)) (node (lf 120407194837147) (lf 869299194036617376) (lf 59930162520101) (lf 1106004)) (node (lf 3422855203) (lf 1695949) (lf 139104127590605) (lf 17047060606))) (node (node (lf 40133852274697) (lf 11745468587) (lf 9076798002144061571270) (lf 141304359002337)) (node (lf 188435) (lf 12349513892) (lf 123710025162911) (lf 3211591)) (node (lf 2214846487) (lf 55531042086981) (lf 61029808136231) (lf 10201235480)) (node (lf 55528894308389) (lf 7315628109) (lf 69826438324271) (lf 13893107776))) (node (node (lf 7379382255801213173892) (lf 130303739076749) (lf 6241869907) (lf 3293443)) (node (lf 2080579607) (lf 105565532782744) (lf 123710025212121) (lf 3293533)) (node (lf 1318945) (lf 1468220762757857351) (lf 128108608430249) (lf 14362574934)) (node (lf 125906229469349) (lf 909391) (lf 1007715) (lf 16913031292)))) (node (node (node (node (lf 1335443) (lf 15436734566) (lf 1335443) (lf 1335443)) (lf 127004935774371) (lf 941365585509941392) (lf 2072701)) (node (lf 1216014783430770704) (lf 8781505959783715651750) (lf 139103322218715) (lf 3211543)) (node (lf 101715094462601) (lf 1581121) (lf 7181492323) (lf 3219847)) (node (lf 123705863938201) (lf 8560262142083443769540) (lf 1941613) (lf 12081004596))) (node (node (node (lf 13221601413) (lf 125359358771296) (lf 13221601413) (lf 13221601413)) (lf 128105521160357) (lf 50583239802948) (lf 69827176546398)) (node (lf 5436219409) (lf 106114751733905) (lf 69825498701911) (lf 3178801)) (node (lf 14698143899) (lf 1153027619828400288) (lf 59380406698020) (lf 15436144742)) (node (lf 3615787041520735256611) (lf 1794255) (lf 1135037413930598604) (lf 12080242740))) (node (node (lf 9740205143287027277828) (lf 15772016811) (lf 9076798002144061472918) (lf 141304291885280)) (node (lf 115459056910483) (lf 12349513892) (lf 8265145767599913156766) (lf 3162443)) (node (lf 6375596055) (lf 11953940561512800755716) (lf 60480052314150) (lf 126454038577176)) (node (lf 10773348921001831055364) (lf 14027432077) (lf 140203773452463) (lf 125357211287616))) (node (node (lf 95117487743109) (lf 1062944631225090188) (lf 14832853203) (lf 3211529)) (node (lf 5838725143) (lf 12752076954) (lf 123709890961617) (lf 3277151)) (node (lf 35736342700049) (lf 7896134315035445444742) (lf 128108407095464) (lf 16912711804)) (node (lf 125905692565637) (lf 1958095) (lf 811059) (lf 13422461000)))) (node (node (node (node (lf 1089541) (lf 17047347326) (lf 1089541) (lf 1089541)) (lf 1035923583015338118) (lf 6107603027) (lf 68727664902236)) (node (lf 1695889) (lf 4362477615) (lf 123709890863261) (lf 3211553)) (node (lf 828750302635278472) (lf 4362469408) (lf 15504023779) (lf 11275395112)) (node (lf 106113677861009) (lf 8560262142083443769480) (lf 8389501029) (lf 1409103))) (node (node (node (lf 1237127) (lf 126459138850916) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 51682885648454) (lf 141304358887647)) (node (lf 14026940557) (lf 3557187603) (lf 69825364451359) (lf 3277117)) (node (lf 121506840682651) (lf 1859779) (lf 130307766132933) (lf 92369177608216)) (node (lf 11476983971) (lf 1925339) (lf 1135037413527748780) (lf 123157382692916))) (node (node (lf 110510650499205) (lf 97318390292621) (lf 119311441666201) (lf 3162371)) (node (lf 3556974597) (lf 311318) (lf 53332690051153) (lf 3293515)) (node (lf 12819112095) (lf 125907571875973) (lf 9076870068535266394310) (lf 1409180)) (node (lf 125905424130211) (lf 15906611405) (lf 7449976913) (lf 13423370312))) (node (node (lf 95118293049477) (lf 3288719399) (lf 14698569883) (lf 3244301)) (node (lf 118208171548823) (lf 1423205656265465908) (lf 141302345441489) (lf 3309923)) (node (lf 10625612834976808763408) (lf 44535120453701) (lf 8255283307) (lf 105564391079976)) (node (lf 8412490009117514285188) (lf 6510223437) (lf 2023635) (lf 126457259802696))))) (node (node (node (node (node (lf 141839281831940) (lf 14362001487) (lf 141839281831940) (lf 141839281831940)) (lf 3154452519) (lf 6510223377) (lf 16577781975)) (node (lf 918828891648401540) (lf 12819243183) (lf 68725718605909) (lf 3293455)) (node (lf 2214797335) (lf 12953575583) (lf 9445746397716005126304) (lf 3211631)) (node (lf 106113677910173) (lf 43985364631560) (lf 16040960235) (lf 11274977320))) (node (node (node (lf 303109) (lf 16912449620) (lf 303109) (lf 303109)) (lf 26391030841380) (lf 14698602707) (lf 141304224653533)) (node (lf 927837191354318982) (lf 11215908654132681310224) (lf 1135030266232520860) (lf 3227941)) (node (lf 972878685320454280) (lf 141300197695665) (lf 15772442787) (lf 13422878792)) (node (lf 1335331) (lf 876623) (lf 139104127639781) (lf 15302230116))) (node (node (node (lf 40133852209157) (lf 139654889193596) (lf 40133852209157) (lf 40133852209157)) (lf 1400875) (lf 119311441748167) (lf 1153061708849987774)) (node (lf 14027202705) (lf 3557187621) (lf 123710025195735) (lf 3195205)) (node (lf 120956816408716) (lf 55531042054213) (lf 1062975421309026468) (lf 109961363914776)) (node (lf 55528088969251) (lf 7315529805) (lf 8523735143) (lf 13087801408))) (node (node (lf 110511187435657) (lf 97318390243469) (lf 123159866572952) (lf 3252619)) (node (lf 1243039678253383684) (lf 105565532881064) (lf 53332622934048) (lf 3260753)) (node (lf 14966579351) (lf 1026932878448541828) (lf 9076870067985174806694) (lf 1278031)) (node (lf 95119098552453) (lf 663631) (lf 7382859824) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 15301640271) (lf 1597573) (lf 1597573)) (lf 6912532515) (lf 123709085556881) (lf 8523833451)) (node (lf 385055) (lf 12819226791) (lf 68725718556749) (lf 3227925)) (node (lf 17593863946248) (lf 17114325167) (lf 6913040483) (lf 3342703)) (node (lf 123708011454623) (lf 128107132035269) (lf 16040943787) (lf 126455112319016))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 101716168335497) (lf 6241820755) (lf 16980476124)) (node (lf 5435957257) (lf 106114751766697) (lf 53332690034775) (lf 3309863)) (node (lf 10537361555) (lf 1153027620231119024) (lf 55531981545509) (lf 14362402902)) (node (lf 6644080675) (lf 1679555) (lf 139104127590573) (lf 105565196386356))) (node (node (lf 40134926016521) (lf 129204361732267) (lf 8191327264458147414166) (lf 141304359002305)) (node (lf 679955) (lf 1507509) (lf 140202833862815) (lf 3227975)) (node (lf 6375612447) (lf 46734412128261) (lf 60480052543558) (lf 117657945423896)) (node (lf 55528088969221) (lf 14027432133) (lf 69826438291503) (lf 12885590080))) (node (node (lf 7379454313395251101828) (lf 792728653582860428) (lf 8255168603) (lf 3326211)) (node (lf 5838675991) (lf 12819194011) (lf 141302345490653) (lf 3342685)) (node (lf 35736342749209) (lf 1468229558850879559) (lf 128108474212521) (lf 15033663584)) (node (lf 125905424130181) (lf 1712335) (lf 1007699) (lf 17047249022)))) (node (node (node (node (lf 1597587) (lf 16912449615) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 1008921229322190992) (lf 68727732019293)) (node (lf 1187975) (lf 1450033) (lf 123709890977949) (lf 3227927)) (node (lf 119309428007063) (lf 35738221944865) (lf 6913024035) (lf 3277179)) (node (lf 106113677893777) (lf 7969930299079227113608) (lf 7315742821) (lf 12886310976))) (node (node (node (lf 13221798021) (lf 126458870415456) (lf 13221798021) (lf 13221798021)) (lf 128104984289417) (lf 1761367) (lf 8523825262)) (node (lf 2951695242168969035784) (lf 864788446912512144) (lf 53332690001951) (lf 3326257)) (node (lf 14698111123) (lf 1614019) (lf 55531914428452) (lf 16912539772)) (node (lf 11208532131) (lf 1925327) (lf 1135037413930598572) (lf 13893009460))) (node (node (lf 9740205152083120300036) (lf 15771984035) (lf 9076798001593970114710) (lf 141304291885248)) (node (lf 3556974611) (lf 409638) (lf 9371954918371161129118) (lf 3195211)) (node (lf 423355959239458838) (lf 11953940565911115702276) (lf 131407277777095) (lf 138548666662936)) (node (lf 10773348927598900822020) (lf 14832738501) (lf 1144045712696983758) (lf 126456722931776))) (node (node (lf 95118293082253) (lf 1062946280693858444) (lf 14832853147) (lf 3227913)) (node (lf 10256777031044749778962) (lf 1392794) (lf 141302345474265) (lf 3318163)) (node (lf 53328528744465) (lf 8486430125394151096454) (lf 1925227) (lf 17046929534)) (node (lf 125906229436549) (lf 1712209) (lf 679987) (lf 117661166649416)))) (node (node (node (node (lf 73733) (lf 14362001492) (lf 73733) (lf 73733)) (lf 1384489) (lf 5704933395) (lf 68727664902204)) (node (lf 1302663) (lf 35737416572945) (lf 139103322218653) (lf 3244321)) (node (lf 972865490711134344) (lf 35738154827808) (lf 15772459235) (lf 1409159)) (node (lf 123705863905425) (lf 8560262142083443753096) (lf 7315693645) (lf 1695916))) (node (node (node (lf 1368199) (lf 138553766936676) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 51682885648406) (lf 141304358887615)) (node (lf 11879456905) (lf 417827) (lf 69825364418591) (lf 3309885)) (node (lf 121506572230797) (lf 1613893) (lf 1062977070778040516) (lf 11543969816)) (node (lf 15235113123) (lf 1053962173398220994) (lf 1957999) (lf 125356405981236))) (node (node (lf 92919001325701) (lf 130304007577771) (lf 123709622395033) (lf 3187075)) (node (lf 5704458245) (lf 106115288703145) (lf 53332690051105) (lf 3342667)) (node (lf 10671579287) (lf 125907840311429) (lf 9076870068535266394278) (lf 12080873524)) (node (lf 99517413499043) (lf 14832738445) (lf 7449976881) (lf 1597519))) (node (node (lf 112710479093893) (lf 7449485359) (lf 999920078253867162) (lf 3162383)) (node (lf 711652314142883974) (lf 173731159212093) (lf 141302345441441) (lf 3342691)) (node (lf 10625756950164884619280) (lf 40136939708425) (lf 7449960547) (lf 13087604776)) (node (lf 8412526040113757855876) (lf 5436448785) (lf 1859795) (lf 138551887888456))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120450189ab0f2e1c8c3e3861514161f4c4d687d503d2152419f83d706ba10d4251841908ee0bdc179824d04a20c4c00d816501a9280e5018a0b81c21d0c0358a0a941f079c13a4a0d827e0bda505c2b90ec221ac48a4a03890226ac3cb86150fa626b43ea8a03140f03843a149ad857226b45034a098bde1872503c62513c214c41654a03890207a42a4833f07ae10d4251841908ee11cc50149ad859228144d684350c3214ac2fc4a058be610c429b4a038e461f1c0f48549067e0d7421a841b05ee1f44128845d0c0a006c07d845093570ae43cb87cd0f961f1c240859507ba26ac3ea856f03d216a41df861d0bde1d8424b87d3086a03844d88743052e01ac11f8a0184020b5a4d5c595090226aa4ffc1e913fb14742a249fb83d214742a149f98326068425349f78b7e18da4fac47508e61132465c331066a059446549f38f0a27c6440881493df1dfc44f875a93db0cdc19c839493d70fd41f9864893d30ad446549e7882214224f2c0650191218e1d9886293c700ec08e49e18c42277e2f7843493bb106c22049db875e0ee425149d987ba16ec4ebc3bd094512ae20085ea894f12ac1d884a693ab182431049d381d212b422849d18b1e09624e7c1d904a209ba4e6c2510381272e0ec81e7003627260978142938f1084257843c938b182431c49c380ee06440a449c18c1a182c1d549bf8e26197400346c98e221b224dec27d05ad26ee13e85e6937303840be49b780d6090a4dac4010bd126ce19f84349363122c2f5840107861b524d7c39706f20e7a33bc7110ced26b624589ab8c4a1874164895a9353180c2928600929b0cec316862b08ea25324d3c143028211d41ef84a2934b114c22a842709ad268e157832e93430be43ed499f8dbe0eaa4cec1cd0459266e24089998b2a18ba4cbc2b905b526562018386932717fc2b3499180d60e6a4c7c5150a2e21a24c6c0ed01d621ba4c5c34712cd26262008388930f0cfc2ca8546930b03bc16c4983832e23424c0c36b0aa525fe15982ab014d25f621d83868d6b0a9c35a809492f71a0404a49798a1e153a370c0950dc21c4c33f49778b66257a4bac1ed12e70b7c166497183e60b4a4b7c3db0a8d25b620084ea92d71b641d54969883610d24b3c50f0a6525961a3853892c7020c0a44961832618c41f081488db71bac335c3ab0cd61b6a4afc08304ed25761ae854492b717b429a49598bd20e0c2df83690acd255e1298274913b063444e495588020e1a4a9c51d0c0e0dcc2b4856292a3182447c494f8416089a0ffc20b045107ee0fd800d03fd25361ee858b077d252e17082cc9293180c17882f304a6058c2ec8648928f0ae40d681d6928b167430f49438186029a073c00701ce1974389868a928307d40f0801a927f131c213844c927b00d4225c11f08960e5a36ac61d0bde183430584350756038c1aa86d50e261b1232fc65f0daa0eaa49dc5c7096a18ea49cc50f0a6924de16c82d701e60844107886e926b0a9420385ea86f30de42b6837492670bcc23d864a9263182430f492f8b0e176c149828d05e124b61b988dd0bfe158a495c5c710a924a619b833d0a8d249e05680ab063924962bc857f0a65248e0b1847b09ad248620d843e923f0e140578382923b0984126814903220614053491b8be218e248cc193032a1f4a48bc2a90475245622f88fc922717c43104911849a240246cc2df11b1243e2e385e4921b193c315490b8dae0eaa484c4cf0c8d241e2b687d690c30c3c43049058c9a240e26586050c8d240609580a691ff094417b48fd832a047a47dc3ab0ce319c436f48d1860a234247cc4b50c71239e17982f702ba239a47bc2a9014d23d612688f3861e0bc2478c64f066223be185830d014d23b624584ea91d70be43ab48e985f21eaa473c28b014d239628e853e91c7077c16948e18b5e150246fc1df059918a62ca84810c511b4638586d091bb0dcc303845291b7079416648d9855e079412248d78a1e14da46ac01b11a70cdc19c839a810b09bc13883e10109234618380a6919f0a1c0ae80a6919b0fbc1f8839c91970ab405348c986120bca463c3090c8d23161ce839b079e0d9a461c1a1023d230618882f2917f181422848bd8b5e18aa45dc1e90ade08fa45cc2e5055e08ea45bc2e305ca1eba3f1c7e3003522d63968805014d22ce32687d28d671c2c35948b188be068409248af85c20b8c3be48ad8ade0b8c0f68240915702541d5868111531c5436b48a78a3a15ac2af48a582be034407f48a38b2a18aa450c20b0aa1227e24e8497077d22760cf80a69137010c087489982560bca44bc5510bea0b6a44ac59509021892449c4810c3922460f28876911f0b8c16a488d8da6222e04a86710d1122261888077014d221e07c80d4910b06f410e4883831e068c053488184160b5a43fc1c3059521f60e682ca90f7010c064487982f20c6a43bc07704ed21d616f832e90e710ac3004871801600540fe486f800e025433087150d01199e00386670cc921b6213845690d703a416c4869800e219e1d588658cca1c4436c4863877a12a2430c311014d1ad633f87130d69217e177827290bb06640c480a690b7066c1994859868e10d21ddc3bb0035215e34086638cc61984102800690ab082c429c55110a317d416b484f81de1102426c2110b921542425c0f5096e212621f85f705b1) (ReplayFast.packedGroup 6 0x221e2538a2d13b6257c13b8271094601dc09f807d049a094423a801b110e029a45dc14104ee04bc4a0439580ee217c0a04239918222ec1ca8a41144608e451c845510c70acc155819b09eb029c4688a56847328e40cd82c304720bac19a832d0ca211540cd88d100ee13d2363ca3d04e513d6240814110be165430e860901c21d6211cc61504721156070874a8473125c0cd845509ea234442d832d09f2298419b833913da08e41cb44558822115227ac19b092e13d427b833311a211560348a24872b0e543ae82b90f3e1e6422f861513f20414240889f10c60a5c22a877914d6082c3d486c70c121eb432883091163180c2e986448d8f0dec30e86210b3a1e9c52e86c688ab1e7c38f879908be120415682b505ca01ac05388b1119603f427c87a308aa26ba431c61513f2218c30487ad12931944510486389020ae44318779020a0dec30e86210b3a1e9c52f86c78d8e1e8a431c2e500d621ac458439592921204082861513f2117c1ca82af13b20acc155837b0e361d6c43180a712121ddc30489d50c3a1674363876d01fa1334532844e92931204082861513f2117c1ca82af129227661bd878513b20ae4328881d0c12188430e859d102227bc363880893df0fc41f9844f01d20b6c100820b12a620524a4c39505560acc431861513f2041450f8a5a921319444a4890890c7117c30a89f9064a0c8443188d113b30fcc1f7850890c700f401d88b0872b27641ca861513f20cb419982e50ca213e42778615148e218c22f810506f612044f78777057218244ea861d0b3a1dc4363876d14ca113c074811505b60e7410585690ee529961b483730ee6233610585c70aa9115619f8968872b18544fc89d910b613e419682e509de19441ca444f889e17f422a439588be0dec24082b914ca0fc43c2881d0c1218742ce8811119a010c08a8a6d067e0e542b4881504161b2c1144a6d87e225a421a88090832113a466c45f122a2334074856905b6082c40a4a6588be04141bd848114c20cdc19d83390fde1dfc1cb860913aa045430e844f0b3a1f94363c96901c6036c16486c694c3282c44f49d9820a287c4ec4a598c0e0dcc22a49d98c2a276422f89f9148a2342523c3ad076a12a2522c3f307de142415c82d9064603a409049d988be27e42088067144a11cc2848323024d22ee46089d911762906070873e9177185451684a71486291445d818714820aac51c80a69483290c5228a391486290245dca43148a18542538a2d11760aac51c8a629177290c522848105860cb41758a41007600fc39888bb135a1cca522c615094e0b0c0cb82b300ee29145234a438c2a28b451a88d11473038438c4a358c2a129c0cb82b31485276630a8a2d094e23041bd8481020a27e451a879d0e3e1e9415c8a3913b20a5c5308a650ef229644d687a30f4e117452e8a6b85b608ac534c0e914cf010c08f4a65855a298e44c80a694c30a5c24087a5057218543ce89f9020a0dec03382b50ef229644d687a30f4e117452e82db14a303a408f49d989021e9415c8a390c2a27644fc832d05ca1de44d687a714a2297e52e82d694a312043d289ad0f4e0ae43d18969067e294252ec2010416254c3d44a5191021ea428e8a498ad214fa51cca3906120b5c3d187ad0402182431b861d0b8e16743d489530f4d28d630a88c113f228d45248a51055e0aac30a8a2d094e297401d8a5a94bb0a5c082837b0902297401e87290e621c7452c872f08ba047a52ec615145a129c52dca57014d29664d68a590d9608b252cc9ad12d226c401180db0d961b1a52bc12b14ab0bd412e814094a3230430a8a2d1492293c51a89f909020cb41728a51007a00ec02087310e3a0ae44d6811f0e6611743978969067e0e642b48a5391021cd2528c8c10c2a27e451a8a4914611a1638586848d970b243658624949f0f4420b4a4d880e0a8c2f44a4b807a278a51aca49146a00ec524861513f228b451a803d0e62047c22e872f06121ce425a8a269493185425389f90566019c03b8a4781920f442518477028129160cb806905d60cb2521c077028211dc51b885e9483185451fc4a7145a28c409e8187014e093417a4a3d8b2a187251dc1cd0f4d28e618489510f5928c65178a31146f0f742514a358c2a28b44684a3385722202518ca2d094e28bc25183df028224441394a2f88ee0bca516c3ad076a128a515c2b905ad28a603b8140944f271439c88d0944b03241ef80770951288e070873a86cf0cdc1b34a2186120cca50fc03d00761c6c48a8718943b073449c4a1b857221f2480c30904a6216c17a82ab056624024d5c8ef014e0aac19948c193561df416182e71181286615c886b01a9285e28e8540942b03a416d48c1890203843b08743118226b43e9891908be2852460c0e10e861d84460845f032a28560908a1381d2284615c82d89417094c17848c18ec21e5c39187cd0f960dec24086150fa6282c36a861d078217bc30484a3086a1f6c23b83c309d605b40a0807711ea23040534a0b8faa03843a180db01c60ae41bd84810d961b1c21a841b0fa2117450582010416254c3eb4a0b85b608a4074804302451b1e1e583550d8e1b1438a87130cea19740038a03840a089c11482a300a91b2e06d80e3059207144f08007079619bc1aa86c30d9526ae24089ab0ada15bc3eb87d50b3a189416489389357)) (q (ReplayFast.packedGroup 6 0x1de443387a308b60e5227ac0e109e9256e15c879d06120ccc198829712061e8c070873f05ca1de444488670595232e2c582f090c70c243244115822a08e434088cb1446218c47dc0e10e8d218e22a88fb1472218a47dca3911f62406070874491f7227c4d788fb0ca22402465ca07022b232c3408239022a1fcc393876512b60aac15988d114c5256e3f987dd113e094c5068481135e09bc2ca85a9038618744ad87fa822b232c08a868090b7047c227804306d208b42f18386872b0b6431b80e90bbe05aa08ac4810c2a27e408a87250e561c6c44f8253072a0a5c157871d10b61ce445dc30905e1216e01d8729007a2754433872f08b6047a1cac72b09021c6c392889f0aee00ec394803d0c2a27e408e811f05ca13dc22d871d10b61cbc18489690e720d0430489d51252187208ac61513f20e5452381150eee1944184833305560acc45d411589021d9c30a8a4713f218244ea861d0b32168408a8297055e0aac159875b014e24a43b682c908b603f40b5ca670459045624081050c2a291c3b386090c3a16642d084f50b3a1dc42ca89d50ec627e4199832d09f213dc27782e50eb624a43b682c9022a26ac1398277049a2504053813301f605aa08ac11513570f7c51784a8822b1d8c13b80c91282010c08a842903fe114430387729253219c14d82a30bbe18d4484c4bf097622aa27ac6090572234416c8637138a02a42e58155012a1a2434186c30e221b7c34b83ab0976036c07b43958c2a27e41ca82ab056613d4328830913d622ee1848651121226aa27ac395055e0a5c15c848109ea0fd41f983e507e220743c2860913aa18742ce881110ce202422d844f01d20b6c100820b13b62052433c41b12d20d2406d82c9045a089c027837f040e110407a885790ae025227ac2b3055618544fc84f4872b18544fc89490c2a27e424083950fc22074304861d0b2a1674408886705ca1e1449488bb027e0bca494c6090c3a0f9415c8a4505b20b5c31b89c508b6081c2ee8155101225a4079843b06920e1c42b804f0129219e196833509ee29121cac4970c2a27e424088fb072a216c19684f909ee13bc17289af0efe1fbc304861d0b3a1fa4433813f05ea098449448678b42166430487df067218540a0827304ee04ac12681c3014e289407180db00860454114822d089e08142ef87e5000e18d425d8866935f227c1298a0d04e50e561ca88d091f712042ca861d0bde182421a87ef068e227c2d4884091971a0411c84810f8e1f343e48761113e06541298a0d119609d42ca85a90c3a1f542f683470a65232e39187c70386050409789410faa221e1a386d7940a10d2340c239110e290430a84a70f2e1e9424082b90f361c7c3ce8a2d020a1a0418488cb052e23ec3bc840112da13942f484ad0b7e222432582cb0c0a1b5c3d148fb86120ab415a8a62919712043cb83090c2a27e408282b90f3a0cb41728779080225b4272814f095a222416586d70f46181432585bf0bd20a6c15188c08daf038c0a7840112d212bc1a086d90c3227042f586d705461c5434e817c8d031e94240879b135a1e9c15c879d0f5a182430e88cb0f4623ec14b840112da16842cc84e50bd2053c25885bf0b8e172c1d587a905ae1b5c28e860704021c542b3855f0d020da42b58095070e013c3bc48fb8f4a12043d686090c3a18543cb89f9020a1e6c38f879d145a1954199840112da16842cc88d109ca053c05484b102fa19c61d586710d45232e20d8969096a0df234dc69b0129222606d80e3038a0b24003862113c219bc306860b068223ea36cc0db0c3a18842cc82c907561b6436b87110e2a199434e800713720814027822886fb13941be843c910f08e44438615145a129c44488cb148628e415982ab14c5232e1578297090218544fc88cb007e010439887270e3a26b415c84010e6617a42df89af14a6276e28e86070acd26be01d803d08c2047a465c61513f20acc15584a7145a232c52d4889910e222451c8615094e276c16188cb147e065c03b832d145e050417584a3025e273c1ee895f03ce006a444c88704720ae430a84a70902222417289af0e521c9c38e89ed0bda17bc30484350e72038c06d83410612270451786d909461c441ee83df12be199413981c3000e091c4f7c205036927b64d7848111120b9439889ad0e6618544fc803d0076047c230871d0e4e1ca415c840112da13940a784ad13da0ccc32a86050c9616fc2f4829b0546025434d89b893db010401f830911021ce439a86370a3a181c4f1c5bf0acd27664af83630a9126be30a84a713f2276c4658a31145e01dc251814107a204bc512805907ba006c1288272919718545168a3511a1222630a82b913f228b41968307060a28d416c80a701d2278a443c2390f92281c3e9848105721f2c30a84a7145a041432d840112da26b4272816d029e1f542568887052e17ac2f485990b4216fc444877d119619243ed84b1096a171c1d587d10fae0b5c36c86070a3a0804102871112b2199437d8349000e146c20f86090bf1232e3be87cb050e0b5c15b82070152230604a817d0d3719fc389869a911316fc39182a90562029c52b83110fb60b5c25a85c704021f443eb8607114d221e30a84a70e46276c4448887128204bc4d38a18911318542538723145a12042ca83dd0c3a128c3048477145e1f6c0a0830f1111) (ReplayFast.packedGroup 6 0xeaa04ac6f70129001e37b80068ddb1bdc37646798dee19e2334c70b0cd11b9e38586e68d0f1c4434346ad8e221ab2353c7110d4d1a5e38886968d1f1c4434746cf8e221b3a37dc7151215198638a86608d731c5435c468d8e2a1a3233fc7130cfd1b7638987048c271c5c309451b8dfa146a343c6fb0a351a0e37f851a87571b741d540958d0e025233fc67f012919b63418094800f19b400346698cd2001a337c66f000d00b6016893c91a70fd449748c591a62312496c607125925862508960936315ac4fd49578b56255a1bcc33906f122b603588ac8ba30fb42e844c587d61312260c3eb0981130e1f584c288130f9c204499187de293a1b1c33706c501be01d806e80db00ec036441587de105220bc3ef082d104e1f78412820700f408140ff807a03fa080c03d020122161448884843700fc10d45d987ea176210cc03f0431087601f821c89af0fcc26b442d867610b21b0c33706c10d9619b83648baf0fd42eb45db87ea176a26cc3f309b113561f984d486eb0ce41ba437786720dda4adc28d13a1248e1f98922914b00f4452485b87e60fbc42d48658b8e0a0e2878550846f08dc3b482370506288a365c60706e6157228cc41b01de10fa141c23705061464365468986e6264228cc6090ece0ae434489b10eb6038c06d8519047216842cc859d12b5146606d80e305721d9c28c82cb126207142cc800710ca28c228cc0db01c60ae416485190536081c11349b185720b9419688d105b20194444c0e902391b7e34c86858d0a0252365c23705061d9c3bb82b914420c24328832d0ede0b94245875b135a038c06d8a350dbe186416588890d951b7e24585ef086a0ae44d8829b0c160b5c4408205000e19bc36186df0e1e27042e883fd0bc928d63b380db01c626b424582b90c3a16842cc895b92b60b5a518c48714611b5620f85f8846f08dc22a86d493fb03bc16d49cb8ad627f2494c5fb0a8d240610b8294915313041d588a90de1198633080068dab08dc1418115058624a419682eb1202272c36a4a2d8c1227e2494c94111a108de1418115046e24a242dc503101908de1f783f3046e141c281865108be116c40e8809145a1e1420d82b90c1217e428683f107ea0b5c16c88810c6e080410288150b8615842ba85290a361bfc361866f10b528c624783aa945b0fcc1f782370a06141c22f87f30ca22074304845b10120ae43f082e513960b5c16c89c50c6e080421d85c7047a08ec40a856b00862044512c347070908de15c87e10c2a203451282e50f0a26b44088a2d0292050c178807d025e08da516c3f107ea0c2416b8881103a080440a89c513b612d44044a25866a0cb418486549433171c31b468985b205544e24665849627ba28cc609090e123c30d842f13b217e428c8095054602bc11645198d121a0c36187110dbe19941d58519000d27662f285eb0b860a8c45549ad891626b2494c9d9022a270c0a1812b12512836256864a93f3122c30e49ed868e0e0a4ecc11513b20a0a4f5c239086614e24ecc9c311a1233e06188ce9373122c310497d84be0bc2488c5f50a691b5648886d4928301dc0a4465d800e075432e87130d4924464be814885071d841418a068dab09c413b825100fa006c340c12f05e50a0e34087c70f9a1c8c48889d90f9626e40b689190186061424580a705060bd409788ed135a25b41fe87d50daa25042ca827493b3097417849b9822a05224d7c0e904020b6a4d5c0070a3619bc36186fe92231c8c3e6891103220614494c0a7049a0bc248ec25105e1244639187cd0f8e0454494891d122124a608a89c2922324a4488897d84ca0bc2488c145122209ba494c27700ee24a248ec91d05e124a613b827112be01f4126825104a6029c00d83bf025603e444fc42b01a91a063408115050e1c8c3e6889f02ba05840a2825d05ed219e256863890b703cc07180068db3104428146818d021c8c3e681150c2a270c43086568d0324a439187cd0d0205b44d589188d0324a442d877d05721c8c3e687cb022a1b6416b82d9138621843ed89d5138a12b4282845f08b61f243e88681044a219a36cc92910b61df415c87230f9a1f2c08a87d311020b5c4e187d7040221843ed8609138a18dc25884b5097218743e885a10bba167427587d501c61b644a987c890b704544be84db10b525f649487230f9a1f4c4be816d1357064427588610fb6182431b85dd0c3925f615c87d305ae080449487230f9a1f1c08a89cb12fa01dc03e88610fb618244e28637096a18742e387d10b2a16743eb87d50ad6254c4ec497d828a0bbc1374929822a122c42dc9190fa61c8c3e6885b095a05a44e287db061e227e4e180a690b71414283845f1386052404184148d0312b4282850708b60fdc4be87d08a87182c2cc861c89eb11cc32344ef87ba0f7c1394395838609ba11cc6090c3908de128801a822b04543ae8239022a1e6c3cf871f0f321e743cb8681090212740cd889f0aee0e5432884f709de1eb430489d50c3a16542ce85a10f4e13d428f885b065a0a5c07082c90e7e049c021822d0ef208dc118805f06c6150a42dc2b90f3a038c06d80e105921cfc172877912521e8c42d80e905b6256e102820b000e19bc36186df0dfe0eac28d841d0bf10e562bb82b90f3e1c7c3ce895b0f5a18244ea861d0b4213d41998331052e0384164873f05ca))) (q (q (ReplayFast.packedGroup 6 0x167450e4b9d971614ca5cdc1cd0a712e660e68226972f16645cb4a35853a28d44558b978c16187a5cac5cb0b8622aa5c9c401121d2e460e18b60971f17242f44b8d86d60e1a4bcc5c712f12e2e2f6861c97130cfc2994b8787ae18ba5c2c40109d12e0e27085e8970328642f6854e96ff1784533860f0c6d2df618e863b11f205cc0bd85cb0b8618444558a7f14ce0f342724b6996d214fa5bac60f16e92dee369888b0b9618ea5bcc41b08792dde14e831c9553165c5544b758c2222aa5b9cadb12f52dc6074844e96df148c3004b6d8c2218d2533c40714cd2dae07789850bee10fa544c48309122a225b4c03706c52d9e0cb82b506692d9656282fe96c70f5c2a44b61854229c25afc1e103ea0eea5aec51d0ac52d6e0b9831a96af0a245ab4b598d0224743bf4b57837a09625aac36d16a71b3c4b5488d8aa2153c104888d06d92d462f88636969f095c0e04b4d857e0b043304b4b8c3a182c306899e9693082c1154a97887a2a5c31a4b47852208625a2c347168714cc2f984349683121c3104b3f83ee1bfa59ec40702ee23b259dc57f0bf12ce628383930a092cde0438148966b0acc43b4b33829a05542734b31850209fc1134b2f83e6151a596c5110a652cae1f683e90a1a14742a788129653037c3334b2792d6144c3334b2589162752591cab311552c8633386bb05f52c7e2888a9b0b860a6c1248584963b0a6418c4b1b80fa052258cc41d08692c5e0ba831e962b05c4076810e962706bc2fc4b118b8618da36dc6db09212c3e0288386961b123c585c5a10c392c261f383eb09c92c1e16d8b05821208a2581c3e707da179256ec51315b92c0628e85690a812bfe3ce88aa95fb203c4554afb884e180257cc205044d2bde16b8a4705b1075e4df822d0d4a075a57ac5210a8d2bce02281cf04592bc603e803895df08b40d4822a95db070c1164ab1953e2ac4575c59f0df52ba638385d08dc3179c2f582810dc21022573c5bf0b252b9640c8019001e005c3bf4ae3864e09da3eec8050fb92b8614b833295bf1e542d985ab14d92b760e3853495b71ae41804ad9880e17a253fc5eb14fe101c4bd4021844e00841154ad78cc2199c4bd85c512d52b56028822895a7120c2734ad18966139a567c64f0ca620ea459c8b30fb52b361f383ed0bd11c3638685d095971b241aa4ac982f22b0a563c33b067a1802562c0070d7d2b0e1f383eb09d12b0640d864f0f952afe1fe848909c92a2e303856915152af62d7862e95770a7c0ba831c956b05dc55a4ab9829e18e20c1c69b03052ade1f683eb0c692ad602582a3080e02da53fc5eb0bce0ff453f4ab38b9618da558ca9f0a720d3437d4aaf87221502553c785154d2ab610089e2955707cc2a44aa98b3e25aa553c00f0032005c3824aa58b8e18d2551c3730acd2a8627485e10c752a7e2cb85110a692a762f484e10c752a6e2e185970bcd29261ac8a489533169c31747dd801e1f72535c7cd14d5294e0078a52952f0da42df855c952b19bc3744a938b5a169c536c7b714d92a460bc876e951f07cc1664a8d8aba158c14885da95170dcc28e89530aba0a442ed82190b0e06dc2a04a8981b6038c4344a87868e14da542c4830912267a541c3f70a0d2a0620183f914e529fe2e186fa94fb14742f585e90b2a16fc29f855d067e29ee1b4838294f319b453bc6cf06dd29d6105850f0aa529ce25884b9115529c6028822c9327264c22b4a61801e2982537c2a3045929b600c8017001e1cb2535c019002e003c3b1463d889e114c31e85ff0ab9299e1fe88aa94cb113c2288041084e10a400c833a94c712b41b4844e94c3005c00c86fe94bf070c1664a5d8bfe113252dc2a10639295e0e182d294a7006400b8712949f01444aa47dd80321f72523c207040a2632522c3e9111a0dc2521c5450a820f641b14a3f8c06174c2ae415f82be03440814a3980ee09ba51ac29d0b3222aa117c20105b603a408f822f024128c644586f893f7174c291859293a31b0c43749c18a161904281493d855e0b94196492f9416005a485c2ef064a09ca442c26504c600e215ec2bb057a199a3f7c7e105e51fb602d80c88fcf0aac15987e68fd714442fc47e98b3a1e323f3c8d1014e04ac17a47e588ee0bda3f1c75b039a1dc22b0c5610bf615923f0c13707711f7e402825104a6003c3eec0170e351f1e184895110391ec612682510dee029a3ccc9bf0cce1a944b585a303a900b622e802c80371cc400d477f8e6e1e623a2c7190e891d8e391877e8e5b1c843b1471b8e5a1f8a38bc72f0e2d1c5639a87148e271c6c38947118e661c42385c7390e151c1638e87048dff1c7c37f46fd8e4e1bf21bcc3f106f10efe39583be8d871ca4361433980820ce2392c03f11090dd61f8837486ef0fc41bb46f78e561bda1b8c3e906e10dbe1f4836e86db0fa41b643bf8e4a0efa00cc019077d003e00783be802f005c1df401b8fce006a3ccc7ed00351d163a2801a8eff1f1c00d47638f62006a38bc7e500351c563f5801a8e271d8c00d47118fd2006a385c7ef00351c163bf801a8dff1e6400d46fd8fba006a37bc7e100351b0e3ef801a87730ee400d43398672006a19dc33b00350ebe1d7801a866f0cdc00d433d867a006a337c6c30cdd1b0636186c08d6f1b0c35b46b18d861ac2351c6c30d451a4e36186928cf71b0c33d43ab8dee) (ReplayFast.packedGroup 6 0x220416b8843040214940e0487d844e14d4100850d038121ee139826f0b2a070c2f5822d07ee21ea370c8ff04a231f463c887d15ce273c139826f0b2a31ec0e181df0f8620fc4238791192a2e6c2f686e0994319643154c9f8f86284464ec0e301b6053442b4ae784a2004c17882f702c20a1a43ec87d002623fc1288c7d18f21f643ed87d505e20bdc0b088f70efa31ec1398297119e09d40ef87cb0fb21ebc0e68a9f1936006464e852715cd32762f386370b3e17c430882cb0cd61af417f4c9b8942052243ec01311fe094463e8c79034e0c543f389cf04e609bc0ef8c7b04e6165441387c3107e1e4464a8b9b10fa0d4417f80db15891b8631c82a1063a2e6411685eb01662ae41c083c309c21b8264cc6331932195c3d7823905420c7424085eb02da27141fb84e1095a141c3de4c998c121ed418a823912620bec4e286370d7a11ac2e18c77079219aa64bc0cd10ad31f663e891c939b08544e648f78026273c15888f6992b09cc13785951923070c29a4c8998e21dec3c88c810ef931c664487bf0f5e1f04287831d11022154426820b05820b740a68c709913073441f8be50fa9287650e878d12721e3a50eca1d191a3224642c4810291287664287909307260c0b68a1d0ef61e443be8c8f85f22f0250ecc8f1922296c50e4c9385f224c2648ca5b0fb1323e52d87d6991b1f5c50ec7af143a1f52642c7d90542321263cc1e118f209d2644cc89191632341508790991b0be43124c8b85421dea644cc8519021dec643c94f0f8132163c8894f1085320e150878a98ff31fc18e4c798b5231e2640c2f9063131fe0bc831911d61d0263ec251002623fc041807700322344430852705ee0584189828f052609b42c94c7b8b6616ac00c4c798b620062143c2870fce0c4a63bc59d0a7131d631583dd0c5931ce5798227045a0814025866705822bda638c3ed12f61984150802098df013c4ca4c6d8286051c05d808698d7002400986fc93af0ecc4eb48ff826223fa634c2a3053629ca633c611096218d42ee84e498cb1af417d4c639716297c29a4c61860a0bd262fc49f0c59317603e827698b7267c62cc6c105f5315e182825584aa0bc262ac0330281314e0e18b3098a309341374c4f82620bca626c19700e60522625c19513912e8617c8ba0989317c41654c478b46311624686249887072c0e28666988319ec3694c3f8996116c2824c3d829a081c34dc69b02fd30ee0ef81f10efd30e648d8880939b14940ec89cc986f0ae410582da88ff04c423f4c358bfe14fa619c2e500ca04725bfc3e716fd2ef60258bbc809b01344ca47ef80221fba5a7c527169d2f6601f80410ac116f61f883f50ac116de2db83b30b792df625a8b7c946b0a9451a4b23956e2c8a4eccb0313b11b8656686e095af0fb456b442188422f62540c3eb15012e561f68b9494cf0f9c5334ba587d62e92484c3eb121129ce1f58a7296ab0fac5aa463d8c0618f2618c81b11552f9e3b388aa979715ac5f34b8f85362e3a5a0c56917952b3e3068b409493147452448b3959e22ca51fc523147d29863cf8a6086f301041bc437780820dda617c149028601f4097870a984720740078c22976f0a841134045809601145db4c2d890210d2543c50f150d30ae12982f6985316ac3154c2788020e0a612c1fd05a5308e40e8019002e1c2a610c5ab0c61307e03a800b006e00bc12d826305e603241f1813d027111e60b4847909ad2fd618282f7037209623f7c137002a002c1de87ef17ea0bda5f5c2b517d530762d78276971316545c44b55896a12c45aa4c1b8ada157a60cc56f0a7d2d762b58b5c982f169c315437580820dd260ac2b500b60912609c33f0a89100e201817b09d530460978146981f143c4c04c0d84f62eaa1a5c343069621a2605c4b511f217bc21e4c098eae1d0417c8742980f248c22b4c0583b607ac19d4c038562016c600c1e704892ffe3048a1897fb16744984bfb890218b25fcc5bf0ac12fde1b9839a97eb0a2c12c4bf38b3a24e25f8c97b097218e25f7c59d13f12fb61fa83f30c852fae034824497d308f405f824097cf14740f781dd0672158a529c76914a52f9617c894385420c620acc15912851596303856d06e61592147c28b051e07025f1c5af12192bee3028afa92df0f844b74be185c20b3a436c3b90e2e0ce401e860510d92f7e1df801700320cec19c87170996181422b844d08b603fa13dc60b0b36187a125c2b914360bfc06d80e30d761af433386b3153e081428981b5044e09ec1254bdd840208ea5edc40109c92c9e2888b2697ab180c5ea4bd9895e0df25ebc9bf0d8a0d4a5eac5d5061619125e9c12702b6048a43ec5f510f92f460e48666979f065c5e740f981f204725e7c187014d2f360a1814107be021a5e5c51d12a62d1c36540af815a02bc2f54bc980460d5a5d1cba30c3d2f1e05780ab09d12f16105855497870dac21e4bc185720b2a5dfc2b913092ef60bb810e90af081c42b4bbb82ce03fa5dac0ef06d62ed20b2c4cb089a113c21480ff02ca191a31ec3730c792ee620c8434976f2d344bd4bb585b62ece2fb84409763166c0e38868975f036406f866097530ae45d48318975b121430686209757188430f83cd090a25aa5d4c2d704420b2a5d3c29f02f60c7a5d2c4b7095e22aa5d1c5ed0a652e8616580dd05792e7e48882ca943b)) (q (ReplayFast.packedGroup 6 0x32b422f87f313320a841f285eb0bce02cc1fd85cb0b86242431c89210c22327a656c3151957087c654c2ed059d2e4618a821f18f211643a582ed0fe62e441664c9d876a0edc1d68c9c994f295c1134ca590321b1c652880d194e0a841f282d905ae23dc103880901ea296c0bd86850d7a0c0418c4ca785420fc41f283f50bea0b0465381c3044e08b4100820b102a0c74493860302e6159c42b851d004614dc4084ca78d8e0b4c3db4ca5876a0edc1d6864d0c5a327624f8a528d8f206410f82b9193a2034652881d0c9a1b1a652c2a1062a0ed405280a3076e0eb43198313063a05b43cf8a53123a1a0424f8b1b0ded327615c82a107ca327440e88f716fa202264ecc9d10220ae41f883f514660b5c40a82010a3a180c2b34c9d8542267400f8b9907ca284418e8927019a05cc42b4c99988625aa0dac513036906f60de8218991b23dc4c2880899131ec417b4c878bda1542642c8cf05a531f60fa81e10ded31ee138827700fa1ec24f9c2bd05951b1e36389f298f30fc41f983f508b6113c07482dd0402082c40a860718e329742b34c5d82f6222a5ebc26105ed2ede10582dc9547070c4b94a1d83ce31724f5c72b0146027437b87b103b209c24c9c1e512e5260e013822891ff08dc40248f787e20fcc1fa888105ae0b6440a820101d2175a467c1df03e21bda0b2c60502c921f60e6822890f7033416d486387e60fd443146c78c062fb22ebc6071325149e329819b093e141a14ac3090c9e1922134c5af0f3d070620085e48187030c64781ba81871b8400988ff04a231f40e081bb139a1b1c43f80c305e2218429386030a4a00542ce82950f721ebc6458269135209d421681c3036e179c4b285bf15461eca14ac01304a231f40e0829505e1149e009877b052b077c1378275119e21ea061c1bb0d8e273429281c118fa094414a81df04de09d465283dd0186052214ac1bb10fe273464c877a851f208c0708752843705b418e41bb83820ecc009825118fa06ec3f388bb09de175c10d88d1032e052210dc25118fa004c3f3826f036e07042778295179e05220ddc1c10dc2004c47f825118fa31e4147891d0a4e233c0dd81d911ee09d40958c7a8377004c48e8c7d11fe094463c86e103820a3c29388cf04a2086c0dd827510f70f740a4452784a2273c13781bb04350a3e47186e1002623fc1288c7d18f20a3c4c183950a4e073443d8bff0f8921ee00988ff04a231f463c828f0dc2260c10f82a10c2a069c178886101523222293cbe50f7d0a3e47f825118fa31e43708c8d0542149a143c20b176d0706370801311fe094463e8c79038209d413981c303be0a5c3f3828f050e3234293cbe5190d0a1e0e0825105ee04ac143428f84a223fc00c82f7025631f40e0827503be23dc293891d0dc231e410d887f0ef5070663e825105ee04ac47b828f03821b1c3be41c184a2004c47f80190a4e21f40ef81c10402247463e826f119e165443d86e09307070c13787e70faa07343d7487d851e23fc370825118fa31e436387af10fe3232147c01311fe00642ca8c7d04a20bdc09588f7123a149c63c86e1051e086c43f877b03be09bc0e088cf040221ee43d85f105ad21ee642861c84371e343c7821b03862fca10dc25104350e5641e81cd0f810a3e43d82a1062a004c47f80190b2a31f412882f7025623dc293891d0dc2185463c828f10fa260c4678394851f094429381df04370704147821a90fb09440d38a1d038632940548c7090f7004c47f8019123a149c370825118fa323c64c826910c113b627684f70c85042e16e810b04550e060e7835118ed09a6054859d0542069c18e816d10f617ac2f38269038221f410081cf05ae214416e822b0be20b04299814d0c3a0f0c1c089eb17ad32663708c8f0b3a21fc36389cd0a4a185463e8251193a3264652c26f03820a1415b4c998386077c64c87c4993b1b1c04d809906262472647c87f11fe094463e8c7911c61efa4f5c48715ad21fe36386e111fe094463e8c7910fe27ac0e181cd0faa0be464e49eb8dc2323c363801311fe094463e8c790dc21f543e78ca5052e27ac11b87db01c21d0c178819110c1329647f825118fa31e436387d510fe1b843e7854b034e16744f580e301b62ba62f38661153e2cc457449eb8b3a27aa651c1150f9d21fe36389cd18fa1b843be82b905f2094443f8c9c993f05344554c9d84de0a5c18c4c9585f22c92363c25118fa004c47f8c790dc21f9c64a8c9d029212043634c95917617b43048c95108132760098bcf060a247264dc0e10ea10a1e1288c7d04e6004c47f8019123a27ec1434c7b87ba05124e9c9d30c712b9e06d8660959b26fc3394a9d953a0c72370c01311fe094463e8c790dc222ec178831110c223dc0548acd107e1e3440787d5104631ec150827503be1efc5088a2b193a0c72566c0130dc209441788861015231f418888f7117623fc5738c7b04ea09cc0e181df052e233c05f80c705ce2b343bd878701c21cf4639ca1302392b3656687cf04961eba566cacd044e0c6418e8c9b0f720c0435d86bd040e31cc3428741029e05340b989210f7a1eec24f845b1381326e5668c9b003227ec113894f142232744124ae78152094441388170fb21e44150831d02da0c6443d8ae704ea070c0ef8c9f044d2b9e12881a70b2a09a443e81cd039e0c0435d86670582) (ReplayFast.packedGroup 6 0x206405283e505b203d43c2881103d22af42d7849f0a9226c4406856f102a1fcc20189368f0b0b6407a80e9067e02941f883e507de0d1c3f9806b073224542b6880d102a24dc0bd85bd854a0c721dbca9f0a6e2a14289866e863f05ec152831e852b027440c83f307ea0edc14a881c876f0edc40485bd0f6e284451580e9040227c440a85c7041e18ec0aa88a9019a041407b88050d2a038c330472b9146179a2dec0a50a4f0b7c16743b7813a20641f983ef076e027440c80a5101a23e425a893b0bda17bc30786110c76205421f85cb01ea03cc53380ef09ca1d2c2408be10f6e28ac10085bd0ad615b440887f313320f9429a853303920d2a27fc6c105fd0ede293876884d319bc3694103832624f204ec09d1009028e06b80dd0cdd027604e881d076e1f3413484ff013a20741db87cd014a028c30283090e561d2c172876903261a0408181208e57027440e83b70f9a0c24070876912121eda27fc09d103a0edc3e684ff04d2218c302865108c513fe04e881d076e1f3427f88150c0609a227fc4ff102216741db87cd014a0b945f9898b03861fcc22f880d0916189416482d50f6d13fe27f880d0916027440e83b70f9a029413485fb0c0a2024230878512d215bc60944ff813a20741db87cd0ca21f1c43781150f6d027640286330c2a1ec432a885b09fe02741db87cd014a1cac3cf82af046e23da42dc6330c2a1ec432a83b70f9a2294402809d0c6618543d8865509b60edc3e680a510b6045447bc9750f6d027631986150f6219541db87cd014a1cac04e87b70f3e1da4157819b11fd0eb61578236813b20441db87cd014a0b7c2ce86330c2a1ec432a86090c3a12043b4819b05aa029404e83ad03ca07ac59b47c7876e1f3405281ed12951ec61db87cd014a1f1c3db88050f62203446789751021233e3048bee8f631f1c3db83b70f9a1da405282df03361ec419a48a583361da2437c3ef07e6068428347c78c1220143b483b70f9a0294395879f055e08dc0b6819b101a18dc4fc85dd11d91ec6157879e8f0b02940f4879e8b77001c35481d2876f1e141db88110b3a187c2f8860b0c1a16ea3c2c2f90d071edc3cf80a50c37079416943b7876e0be45c887b6814b02943c245bb8b3a0f9416c831906362e8c312814d054a0a741e488aa876f2e441db406d80da08ea22ac0ab07110ede1ff87b6876b05b41da83b7075a12044e48a5287ff0c6414e82a51782009c1f2831b142228ac066814d069f06a4437424b8b4231120afc5a10c49029612583ff0f9a02945f287b6814b1e7c04e821f014a0ffc15b834f02be092c30a83b5076e0eb44678a530f620bda1ffc79f069e0ffc64287b6887301f40a343ff8572092c1a7815f0e56028c04e879f0b760c2444082d711ee284440e880901ea182431c863701e612ec21c85c30bf20ffc00e8c8887ff081412583e50cce19bc42b896b05461a0c2d183ff0bd50d3e1db83b5075a092c1a7861b02be0be43e68a53100a04540a1819308a9186e30d87b701962e44408880504960f942ce8add0702187433785ed16960d34299461b8f6e0d3c12580cb0016057c1f283b5076e0eb4240861b14a631b44b8881115ba2014243848f0702199c4b5843316590d3e125834f0b3a20443cf87c712e21eda3e3c24b12861f340af88c9103a2754304834f0b422e5c06583e50c7218dc23585df12d6310c165822d003e0af22ddc15f05e50d3e125815f1262207446489430f99057e0af8c8c84d30fcc1fa83090c95057e1a7824b0e560fbc1f982690f6e0ae43cf815f17ca23dc3e6880903261f1c4068805022a08dc192850682bf09a43db879f049604bc1a78615043e0fcc1fa88a50f9a16ec17382a105f20c7c40e816d02be192448e81210cb61bdc27b8b1a914b1e7c13487b7025e0d3c452891d0ded22960c98315049601f40a48115100916ee125821f0e560294051809d0f9a0adc64985950b3a20443cf8c7d18f5057e125834f0c2a0fcc1fa815f0c0a2fb4325830918f2196a134c8a504960d3c1db83ad025e185417782d317c2233c2dd821f014a027415b8268914b04bc16988a505e10d3e1a787b7115322a43a54c8d875a0ed41db8a5292130bc434082d3114b02941db81b9119e09623d8c72b014602741db83ad0f6201f413b89710b690d3e1da83b7075a1e7c529812f190909a63cf88cf04e1092e10f80a507e60fd440c834f0f9a092c3db8909101a0a5440e826917c21d2c64685f1143223e440a8809193a22944f88219037a06dc17882cd86460b3264ec2f306460b3a5facbf505e52e464b8879e93e30fc41f983f50bad09a61a787cd04961edc40c890917c21d2c315859507ea0fcc14a881d101a0f9464685f1123618dc25c84b10b9629fc151879f17e222f45a68811039e2442125c2b913e22064125879f157a12042d7834f0f9a09a4329880d07ea0fcc14a881d0572087c5c887f30802139425a88f710112e460528b010ad2078410c85bc84d32064134824b900a0d3c40881cd049509a6134862a92130d3c3e68819076a0edc1f783f3075a149c52948a981c22012363c60f0c220f1c454434f862a206436387b7194a20744848659101a0a841f2880514b605ec0b98a9d16fa172c2e188090c5a25ec47b84810bee246c5a68435069e29ca484c80505420c740b683ef07e632742818b911012)))) (q (q (q (ReplayFast.packedGroup 6 0xd1c29b88870bda144424484df0c6e1bec18e8b31053e25ea696cd2d1a6a204c3c78b7d0fad34d649d8d2c9a6712d43c386390be20b5c6058d318a9a18ea696c2e71a5a20bc412845d0ffa34c441e82d30386259444385950902122c31788429a6325c43d44d2d9a5a34bc3e4845d0fa134be0828d2f08ba173c3c44d2f8b9e1e02696c2e7022e0dec2308d2d0f9e31046728d2f0fa9339667282d29a5b041416981c31a5a173c3c38a870f1934b669685cf841622045db88550582246c1f685cf097203dc34a8699169a1a1414f80209a5f0d1c52b88d6980f10a460380d49a5b25c43bc4c4188523102695c67500a934a61ae8af183ea2bc22a8c5510bda2a92690c6591a41349e64a877e9a4b1ffc64a87f49a4700ec0914d21917a25fe3168c7512fe18aa68fc52319fd347623e842c9a0334044124ce999d21d7268dccd91247106c1be896888f3248c23c82f299d3331c6744d099a12207a67ac12b19e9346605a84e89a2f1f0c6688b2495a712c45694d159246135c23981429a27108c06684409a230ac40534d0d86aa10d2685cd0b1a19343e25a87a29a1b06140534d0b80ca064408e4d098f7632544184d078ebe32543ba4c9d830a327266dc6f719b5341626f831a9a0712644d94d0190861f345924cff84a6164a67ec0b3118133ee18c831b053e1a6a67ccccf0f222c943c34cf796ea17e267ac185028132fe24c8cbe99e702ac34d4cf18942308a677c17b0d0931ee01d8c7a96fb0a845be4ced802204bc51480a699d724ec4124af58b5e2bd2674c75f0ece1dac3b28cc90ee1339e24c814299cb078c0fb876299c7077c670c1f10035337e06680e699bb320c18e40a589ce029424186fa981712d45bc4a7987d229e25a9c4b511f2302c4b484e50c1e18441b783c316a5336e3b58b250ee933662408cd78cb218b266accc70eb9334e03e871a99a323a43ca4ccf8ef60be43c84ccd894201fc0a44ccb888e32be4ed8659195d33260e68a89868e14dc44385110a262a22663c659117932862d38ca0998b0d2421a4cc382e6139a345c9bf0d1530b6616862e9983052401c84a106c132be469862a88930da4224838700860472620c12f01a930fe1c2891f00a527ae1c1838906e2310402948bf894227aa431c00f003232ba40cc4cb17e6174c265864d117e113c2138041103230fc24d800f10c532fe250800e997b01640c8811e9977193445e4cb9948a0e1a65bc4d10c9532d61b1808307ae0522659c3d7094532c60fa854691c306740c580a68c7b07a447043e58ad611741b9806b12a618f41cd821501f60f92657c0170e893296090812701fa01940534c9f853a0c6264ec191014d323e007801700321c42646c25313f53226517847e914b003c45248ff8eb623fc3bc4c858f4a16ac4d949a58ee21e9c24c88d10b56269263ec5bf188919c6338817e98f3019c63c4c7b80ce029a63cc191024d311615089b497f308041b48bf8982718b463a862b0eee1ec63d887ac91d723ac3a14bf78b660f1625083c482cb11640b24bf38c9a190a5f6c105051d0de62b383790abd2f7e22c856d06e629742b14bcf8ba6148c2b34bbb8022002438a4b918f9e0be44134a6381d2298a5a5c5a70a8d2cde09889b2834b050c0a3815b01760692532c4990c5928ee2148600944f194448149f186e20e0a4f5c079029105961b9816493d3003c00b80190e2d26ce00b800f0032006a4d2c017001e1c424d0c8bd0f4925fe2d3849914c125be00b8019001e1c524b3c03d0082114a4a6c821093e1daa497c83b093e1dda484c62d0b5612643ee48ff893216ac55348f7904e22f43d048f194761de2477cbbb0899239e275846b0989030e0978ac6813b027406141bb813a06ea468c09d191d21fe04e887e915302744f446e1813a1b820acc09d02b1229604e8bde913b02745e7400f813a003a00bc09d002d220e04e892e90df02744bf4863813a29923f3c09d0fcd006604e801890c30274430485d813a23ba42dc09d144d216604e89a4903b02744a64819813a227240ac09d1105204604e88e6901b02744784809813a2342053c09d014d201604e885c8fe709a41b847cd90860be43eb47c7891621623dbc06306b62fda3d8c4990b56308a3cfc59d0a691e1604184ef02911da647487968e9716c40fa835f0a911bde3ba82f90ec11a0e4d08846848702745178017001e0efc56340c78a3a2a6454640c18182031c12143ff851a176a1fac49707e7109c23f43f1806a25bc1b143e586ba0cda1e2c6590c610ed641685af0f450a56112810e814b139c1e284e8813b1a0c04e829507fe1f3204ec2950f3e0ed4404809d100a206405283f107e61da41f28811157a16bc3d881e90902181415c82d901d2115c2ff84191366151a1f2c3b507ca20121f7c20114550f9640480a507e20fbc07082c9058a1d2c1f2833f068e1fcc22e806b072d0f9640483f107ea235c29b88150a1a181c5008566876b027440282950f9a20641f2841b01c6036c3b48785086a12043cf8abd10220ed41648a9f0a6e14e42f685130b2a0f3433786670c6225ac542846b101a18e4326881c876b027440c8481157a2044052831906360a5c0b683b5029201f437b89eb139a16544b388148f0b1da4070874b01c610cc3cf82b90f091ec604e8819157a22f424f86588f0b0cfc14a87cd013a) (ReplayFast.packedGroup 6 0x32546b0883e91a3041421b85cf05ce35bc6928aad0a52345c3e088d1168135be3dc8be5104d34966928aad942226960748d77024121fe173811710fe1e1c3bd8a111ad203a46b78d710f021de404e89a50e0921fe21b82e7022e04142e7887f1a7e181c1b98c7101d2296446e84ad0bfe246c31d8aad05ad31c630382dd05b208042f8891b0c6e12b42df8c7088f3296423c88dc9a7f1f043d48a111ad206ec0748715134b0184091487f934a039e08284370b9e1ee44128a11145635a410287a1019a039c43f801d0e3526966908105086e34fc4d28d638fe21ecc6b187fa9a5301846944d7998ba296a6bbc16d14b5339e0e1894e981f082c607411799ce045c3b74d7599ae120421a84191a59339e08b8761022e339c3ad4c5d82e63172673c11719ce1dac3ba8609091625444e286370eda12c425c845d13c71d9420189e299cf045c6ba811719ce1db26afc9df0c6d339e22e8ce7020a1d743b2876b0586331c6af877099cf339c6bac43708c20dec49d876a99cf1db422e8ce888931e244a88790822f11243e9878b022e339c41c8be5059e1ef2673c4490fa61e2c410880b022e0b3c3de82b9142235d422e882b01ea339c41a81cd01c6354414f8927045935d62308d739042202c3fc87a5013a35a400d801d198e20d40e6834712ca14dc06d85ed0c721b5c1e6846b164d112608b84490efa1e1c6ba84611ae61e4464a877b0ef20b546b4809d03e21c1246bc8d70d5935ce2248d731aeb1e1c1bd845d0f1234cc5a94d738f0e11843c08d6f1ae31e343bc809d1ad21c1403e8cd70902128424c8887154e070c4ab4d6f99ae128424c8ca1154d35b616787ae99fb139c67e84e482b31f643048115164a27e43b48595013a1c8c6b4876303ea01f413a82770292051c12681588893045c16784489ad303ec6204d3989163572224c10508921f2c3d787cf146635a41bd845d1a721f426b4ca2b040e080451987d714221f3c3e584610f9233243ea8bd70fb2182424589f9138a18dc59985790b7e2a044ed84eb06d231bc4604bd78f961f3c3e48cc90faa331c3cb444997ae112422e8d691ad7200c5be881e9ad311746a14d6784d20dba6a1c37b0a9604145a987bb100e34243d18cc71ac620b2224c10508c211243dc87a1013a284451580e9040a0334073801d1a8535962018b33148a0e141c1822507f20c745ba84e10c71358e0e682a11a8d35860e68347110e14dc06d80e30912120c2f68ab7164d11265eb8461022e35842248d258f661f0c304848b138a18dc20184b10972278e3048b0d1729112664a8d251456205c1008cc9107e1474224415d82ba0c4a224c60714b61004622816d0892278a6b0c1051ac21ecc3f88a11145634843fd81cd19ae351c06d80e309020a7c59988569ac32f5c69089a49abf33646aec347110e10d40e381cf083e34be334869101c9269632c862b18ea18b42ca89a519d712045a24bd797ae0dec22e8d2f127633aa6adc3c3086924ee49d8b529a5f34bc4174bd7820a118421b8bd71a03173c4124bd788c210dc0828d3f17ae173c68087c09a7f173c40987c10ffa332441e4bd7820a173c40987c10ffa1ea45088a2b157a081c10284810003100c599897b0cda34fc34b800101ed045e08b82e702321e941698d53013a2f5c00d4d59869a25a46abc3cd0a71339e66b84a10932355a5a3c13119cd06de2b1855d036e2d1a6abcca113653556059869a9a5b1804603c2d30a1a070c29b411785ce34b42a58c070f961f3c08b84610fa20dec69ccc0b06de34e43664d198162346269cc4b511f2183c3088abf0df5045e08b8c411a721d8c04e87969a73354c3cb4c079a5a152c69c8787180e10dc5a9837b08c135365408382980f34e43c4845d0f020b9c6968c070a961e0c3c3878d14ae1ab2347c43512d6009c20f868f01c91ab61a38539110e14dc1e684830bda1444289885112d618dc14086ad0425301e6968c0705cd34e669c843708c235346964bd7825e2f5c0a04d5383e20b4a1f0c1490c5e0f840434d5185ae0b6407988569a9f16fc10085609a9b152c1bd8b5310062df26a5c9710f412d4e60588f907d20dbc307861116a61b3424486fa998301f46604d399a5a0b9c6038943020a34e4230881f105a0dec677ccef05a5086613c821899df201c16181c31a8e0a7c14c87a319de07c40ef84b90e2e19b44bd80cb0d2e03dc16c85f5169a35261a885369a8f0c74113822d02e605ec103866d0cee007c02a4d39822e046422e8d38996701f40a48141007211dc6594d41938a1eaa69cc2d31a7235043d081df1a87310438d4d4185a607c43d04d3985a6070c1618d391a82077c6778d4318821bf26a1c3eb038634d46a14d45829209b43174d4398821c42677c63b138a0fb459883010d7a296c0b98cee9a83070c69d4d3f8cc22d3469ec0cd05b134ee3d3879d0f36332c69a85370bda18e269cc2d3038600cc0f8814909021e9c443879a9a6f106421a8ccb8f4e0d1c3cd4c979612246c27382d705b205cc0bd8c96980f25c416981f703c61e8c08b86070a3a34dc2568ccb1a7218dc2df8c0718820ce269cc6090c0210a43bf4ccb8c0e147466586370b7e301c2238600980f181c603845713b600fc19d4ccb8c0e14742f882d70c0208046654d378c0e147448d863b05ae16fc3008201088e276a69ac4b90962)) (q (ReplayFast.packedGroup 6 0xfb41f5863a922f18543b286e102ba31ac37e805f03ce330408c89171a152656082899493d7079c11f4995932a12e40b98b84932b03dc34a86990d2e1984368820d041e0dc4336892713291fae2d78a2b1422038c06d862f09022c2459987eb01ee12c434a869915ce0834342817b063a2dfc275400180021e82483c4b5145618ec462854d120d231625a8a2b0c7623142a687d68003039c0828a2b13d611743cd8a2b13d61e74508821f19421e9c66588d7039207440004ca18eba335c24c84a1194229824f5c4610f460dec25a8c0b1a622d4a000c4370f3a1e5c10f80010cb218b42008481080627aa000c2111316266c0004cb9934e029a657c1130232342c4d3c2a918a1045e67082d481cf039c3e9878b022e269c41c8be50f7a1dbc3d282cf013a0b4c0f8801b025e035408887e58282050c04182610fca128a4d3c83917ca1ef43b787a50e620b4c0f881df0036034c4d381911021045e07381170f7a039c64bc7a5134b1dbc47182d302ba338208bc0e70f161f4c4108a33106e0b0c173880b022e038c3b78a11134a03a441584791ae531c625a8bda93a7274c508413985e204e417b4a9994c22a643d34c398f8625443dd4313896a18e42f8860f0c220b5c425863b09d20a04533409b81360c4a5fcc60913aa341431c45518b8e15425ebcb9516ea18da5bec63b0c7218445ca4b718c7618e42e58abf16e92cfe20d841f01ed2ab603080388273058409c49e3840a337a467c5c70c7523165158c0b17f218ea0aec12f0d020bdc129824d02ba05040a180830932005a3fec12f1856005a2e7cabd0932128403e81f512ae003a228c20b0aaa225c1b48b7081cf039c3be811708a10a0e105828288a31f3c08285cf0faa1ff425684b50fa211443eb88d10c0e1f246b08d5d068e1ebc2458d750fb11ff63e787cb0c72246c2f6860f05ae0b6419c8207040a1ff407980f50cde2a1467e47fd8f9e27143ec891b05b203a461c87d70fa2181c23c8bd70f9223143d745cf8ec21f3c08285cf096a1f446b487fd02b2233a3fec4b50fa235a43fe88cf99ca1eba3fec4b50fa212b451987d711a22f5a2e7c7cb138a246c3ec82d705b2081c66b8481166633f2224c27d04fe08965a882d681cf045c08280e70eb61dac11287750c12122c4a889c50c6e1db42e784ad096212e43b988d113c50896073876b044a1db425a87ea844b045c073875b044a1dac08284370b9e1dcc30384490ee21ff425688d10eca23161a38d748ffb18e42f6833919b2325a224c0e719a908963b5875f146628443b980e919d20dec23c893b0ed9039e11280e70f0e1e2425a8d330892346c5a940e7844a039c08287fd118a207c4a88826918b233c16188c5096a20b4418848b164a357467748cf92e2343c462c9c5118a20c23fec2251ad6089407381050ffa233c25a882d05a612d425c83eb038634d46a3829f05322ab434287a30d32238c0f880f701961c5a467c639123618ec2f6860f05ae0fb410388c5105a0ce464b8d791509231631d83ed16f91ff63f584b505a607cc3d147eb8c760fb43f5422581ce08943bc8d69013a354c38247eb8c72246c31d85ef0c1e184416b8cd70502120427284e7086a0f0c62e899e88a3143c1058bb701d2113c1b485528697231401b839a8673073c6a44225886e039c08b81050672200c680854b0c0e0d2c4138d4b1046271425688d10fea295c112434b820a10dc68081170ffa208c303854b10060b4c0e188cf095a23443fa8225897212c4256843706960b5c16c8207044a03a4201845108321faa1a5c5f10bea0afc16089110c6e14dc2bc834a8fd712e416b8207044a35941a18a7316ea1faa556c2d905ba17c42fa8911040e18dc29b8579079629ca467c91b0c720b642f680e90a6a11e42ca87f50c5e12045ed47fd998e1e8219cc0e7022e0ce45568105086e173c1618d69167e12b43fe88d11086233c41e47fd886e173c3fe87ff119e1fea629c02100a91ff625c83eb095a10dc3fe82d705ba17c416080e90c6e03dc227869906d231bc1698c530d092cfe21b85cf138a18e448d88171086183c16c80e908f235043ff809d17b61dfc542801d0d2603340724aad9ad225c443fc2d309bf078c59f433981ce045c19c887f09bd23461b988d114b121fe08284370b9e35a4169887f06e611e4468c0e918e121fe3d488e303e21c5226fc4df1ad20b4c3cd88e303e21bf23fec3eb040e0814112887e89bf10dc0828d6905a6070c26f83eb038634d469d88e303e21c4226fc91b0c760b5c16c83ed1662081466c80008673041421b85cf022e0ce45458d6911a10ce619c87fc844b137c26e831d053e089465c487f880600044bd82d9169a17dc66243398a3a181c6b4860105a6078c0fb8339067600fc65747fd820a10dc2e783770ffa21fc256844f01f6234616981e303ee1c52073c0e711a21e0c3c387890ef612d46998b530c72183c51589230c760a045428c5d1709269615c8a1101d203d40908d5102da0a7c18e48d181ce0b9c08b8d6b11a2342425a89a512412346073810511a234846b18aad0f761ed45be4cf985020b5a556cd61105a203c5be48d1820a0dec6a1893b0b9e20ba43fccd917b5039e43f8cf910fe0b9c08b88d101ce041421b85cf022e2ab469f860706e631c40748859030a0482556cd63155a1f0c69c87be955b) (ReplayFast.packedGroup 6 0x1b044cf4caf86261ef454e817915a61ed45b88aa1863a0a9455043f389320fca650c21f02f2322c18e4a9d86262a7264ac04f04592a7600087510cb22fec6628cc3192a1d4c5028a9f086a0d345be84b114e62e5454e4c958e8231e616981f30e7d30e62d08b9497f316cc535431386262fe43e74c0b8b5a18ba5fcc001140d1ba633d86e897ef1aec17f4bd3808608fa54ec29d15392e9e04e873113661ff45c081e707752e0604e873113661ff44ab807d07752dfe2d5825304e12dc624483fd09d52a865bb831d17ae12e45504b4b8a3e150249dc5110b0924de25089078b6618ba475c62f0b6616ac4318131028a099417b48c58c2a1b8455e85cf094212643fe874486270c4c462882117222fe441348c5862600044628c9b10f232543ab48c586260004419c0e111d51b7e5bf863686270c4c410800119351ac6070876a862733640008cc3069e28ac5088cc50dbe05e43a680db06261ac236fccc319a91ac658480e30dbd1ab607087a08d370f246ab434f8c2212c431c40e7804e2844066834e800300043ed883b01ce211c414869b0f8a122c3f587930f5a1ab44dc89e1174e2d6c312860b0c1a0f2c18c829918611ab63e287eb0f2604143bb809d05a625c40f888410e16032c6b48cdf1066106c4b4802901ca1a443348add0a2618642fc469b8fb6206c34180db17822d6c071834e81cf00043bb800101ce1f143d68cd711c6126425082d303e211e63fe870a876f0edc4ee411b809e215a073c0e70002046c3bb435b80d60d6c01c434f86320c6c51580b104fa0d3a08dc6150f5a1b840ae870b03ce01f44ab811317ee308a073c0010f2620ec30a881b10521ddc3d68a33108a039c23c88330dc2057408d870b1992173c420447990761ddc3d6861510361b846b4870b0b9e21046648801142611e2073c0011076039c419846106f6046e3ed87770f5a185440d81050dc20574385801d0b9e046c42043b78d9a0dba08dc1cd10960ae46a8829f1a8d039e000883b10521eb440d845d100233246638840800300041db87d301ce20e4405810502361ef417188db0f49046e17c8a11023628aa21cc5c717010f160e18bc0876f00041db876f0002039c3d2806b02ba027400d81e700fa255c01c835b136604c424c8146876f0004073876f0f4a057404e801b00be079c2e7807d00720d841ec83c48723147c5a5411b86320c6c13e80b1029a1a6a000c0e70002046c3e7882717f20be45a9415998f22f4c053411b8002039c0ac811b07220c4c68482e305aa07943d143918d620edc1c882e308710ede66d8c9514221cdc35680e900be01f40f38cbd076e32ca358c6b1120d046e08d8159922e1f64304876113f218e425a87d102b216743ea411b918a046c230837b1942235c61c411b920e046c21cc8db072304143e1875f09160e442fb82c11ad2027421a872d19be0cfc02f8af10f7d046e171811902361d7c21c8d69013a1cb2483c75d1a2e241c16a8d1703d6076c6b486fe920f0b8c68b48c58586341c35889070d5a002402f807d03ce32bc4624907858611841bd893b1a1123161618d070d6210e435646b1992a1eaa356cd69013a349a21cc1e71965044e09884990871000607387eb01ce000408987cf0c2a1ee450880e90ed61e840ae86e10e36002402f81e700fa32f408f83b782da061418e80a7052e3142089c0e716e2245c5b880010f96039c10f81051456284408984b5181623e407a863b120e23142a6860f05021f243eb8cfd0ad62a143ea86b10d5a06a41094113942203a451580e7020a1f443cb83b70f96044a1dbc2010352083c1db87d7126e1f225b8cb710fd6039a1c8c31307212dc60828b7106261e5466c8cc70f7e0e441608cde87233314661839099ab0c7466a84ea87230b5c1c882d899bf17dc15f843506a234ba661c4b919852dfe18e84eb04fe2dfa66ac27d16fd24de2b6892c8dbf24dc07b820d0dbd2dc6000861501ce041450880e919be0c4c3d1876d0dc20574071871719aa017c0f3807d0902047c4ab814702da04c418e800f052e25da189cc6b096a0c4c425817b16e1337e21b810501c6336466acc6b1456284406d8b3301ee24dc34c820d0d0a33160bd831d016a13aa089c0db01c624da000c0e70002044c5a9c7eb0f71245e45b8d6c82272d4c00080e7022611841bd893b11ae1eea089cb5301ce044c46bc2e311b5044e000875f08ba00043d98c6b16a6039c10f8cc70f7e0d1c46b81c3198a017c6608113122d331630a86e102ba1cb2650c93b0f452d4e00080e7132b1e543f5c2e3059d0e4663580cd01ee1a5434c868d0d0a039414080291abd000630a80e700021fac5088a2b01d208043b586e102ba1c6c02f81e700fa173c01c8957122e11741c8835b06261f740b68b46922f079c02f807d0072002448b8cc08fd7000407387eb132a11843e88907181526563e58105086e11743e483b7198e1f540e481d101b6284449bc66f0cd2198434c80f7011e02245998bf10c1e2a121dbc7cb01c6036c66387d5068e0edc44347eb81ce1fac230800114560804635837b0572038c1c8831316a6212c0bd8936872301ac30a876d0dc2057438b81e700fa00e44ab839106b609044f48119168d245e08c8d0b06c20aa44bb47eb886e000407381050fd631ac5158201142203a422e843701c6036c4ca891698d7))) (q (q (ReplayFast.packedGroup 6 0x23fe1ee88fe8d13117434447b78ada1eda4f3c19f13cd27fe2b589fe96f7126455e4b73833a30ca54cc605196d0a263018bce837b0a240de48eb893e0c740b688ea84070a8418e8c6b034a136c0e68b99133a249c07180db04062ae42f686110a6e2ac41a38d2a9527147431e4a5180ca08ea512c49f0c5d234654c8c0b0f4d214e3b886e1957a1d72363ca930c5d015e37080e111a21b8440b80570b7a037c36380ef130a21242f88b4d097e18dc2e5897a8d8f205c06f8a250b7a1b1c076810716ee2dca363c8170b7a214c42188310c0e037c10f82dd05b2080415f8b4d0d8e1aac14e8212944b0c6c64f859b020e23a65a682d890a7171c50c88530be2084410782d901be2632363c31d02de210c2de8817034a20c4363863b16fa2dec2df83710aca04343ff83fb070d1b1e4188843102e136c2568bdf0ffe23a431b85e70d8e17a2474c8430b7e172c4538a45107e043451246e191a2015c0d283150eae335c3e18ce911d21bdc0ca86e114a220c4650877f00be079c03e803902922a0e19f8a8294a3065422d8d690efe017c5288a1099d3205c5e1ca1106362f0c5e04cd780ae234466b87568983286431d84390be2184416c843b0981335e46b87aa91a3234466ac2f915b532f615480a6942f15ac50b45bb8a2616ea468c8d100ae087c3048ab7138a2c3431b85cb0b7a037c50c8ce9090e12f430e897b0bbe2d3418e8c3d820e0b622dec1750b792c7607489dc91a3015c58e88d095b7182456d8636963b06943048a190c6e16fc3f5875f0f2a1f040ca8caf0902125c24e861d14da165468f4adb99aa187a468c0570e82186c39f405780ae23440708791102e06944a182a1063a136c164822d124e30f2101ccf302fe080c333869e91a3015c5f2878305f218244ea8b0d090e0c6418d8ab91469015e02b8791102e0a84468831915b6172c2f386370bd20f1c65e4adb8f22205c150831d06322b6c2cd4aef85420c7418c8b1d0c6e172c66b859b038e2eba468c0570f220a843e18d271086205c31983150cae069426d831d11a220fc57785f105a6070c16b82d9045a081c0a68cf295df1474150831d102e069426d86371572172c6aa8cf30bd608b42ca81c30a8e2c0419f8aee91a30a8418c881711a22c7658e859f19792c762f685eb0a660f0c65e48d185420c740b68757102e069426d86370c722ae42e584ad19e6355411685eb0a622344577c3890ffd234622f88d10a0a20c4541c48112d1219e58e863880af219c541877b0ef225c43048b0d0f061e343f48239090e345c31b86390b86172c4cf86fb0cf6166c18e82a51116055406f8057021d2a0e4338609156e296c31b85cb0542166c0868aef175d219e30481a510ce1dec31c84ad19dd219e3048d270c660c5432b81a509b60a844338ab70c6e18e418e85bf0b9612b40b68ab919e62a0c116859503860b4c3e087950ebe14746578497093a33fc5364bbb9a6232ba433c2a10c1218cc18a8657034a2eec3df87410ebe16740ca886715052eee30482a10c660c5432b81a50c720c74256816d150616745dd4a83847217ac2408a829a671c042d24d2797fe349a698c49d14d933662478cd89a4f24ac3c84d2590e61cb2690c5b10b5229b268dc541148616c42d4800e9a2f0d1c29980d901be2c9a687c533165a144c4288d0b8df61aac1094ce98b862e5437d80ed0d5633a416c459b82de166a684c10d07111ba602a86e9081130962dc858b0272002c00a8c249a0f16b45304d05893616cc3184a958a262a52680c5ab092a294a67ec62b0c5a31d42d3849514c133ee02c80c899df1d6c1698ce1035a125c215847e99d30b7415f821299c31d6c3bc82d3035a30e466fcc1101061ff20ddc77303761ea266ec2ef028130f65158c3d142133562ef831897771dc43d3809d05a607c45dd8710998f20140a24caf813a05240a1807d025e1cb2650c12f1872050a5ddc011194106ee0dd8bbb05a607c438a8ca1825e30e46088c97828601dc4084c39892e12743fe4bc3829a039a58ecb1d0636053c67d4aa18c1218da4f3c45f13cd11f6300813908fa0bda54ec34d0869269646d87a68dbf106c5e141b98e0a06e417841ad835a1a3e0f281db03d61bfa0d6c77903e2077c38241a5835a18cc18a83130f7a06943c5861b0f49166e0ba897a834b0c5431981ad06261ef43d281a5134a20e20d2c3150c6600040d683130f7a1dbc10f81a50902166c11c41a5813a0c540d2801b00fa05240b68cdc8b3725c42ce8834834b04bc0d28c1101aa020c21587fc852b0a5416e41ad8c660c541898001153a166c34787410f6a2a840bc831b01b2037c36f85bb091210bc0d681af197a17e2550c3150c660004189868f19421d0236fc6df198e13aa347ca571539166e18a863300020c4c2cd8caf0e8100d601a83628b37122c304859b02f21b7a2cdc48b153a18cc18a831300021d2439f8239069e25c43a985310b36168c3474a9d8c660c540008313153a30e40bc8c9702f2205c66a848909062a8266dc59b0c3933662d1861c98731d5c304848b13f20d3c31b8cc5198630e2657c179192f182424586df869e330c36f4c0b8942302a54eca9d192e32ba66bc10d04592fee5a68af6953b2a74189865917f6185466ac17909d6330c662831d18d60c6c663863704fe2dca663c5ef1ab632f630786110602) (ReplayFast.packedGroup 6 0x21e4398886106360c640b682970fc92296679864106220c6c18c8acf02de05d414b8c9f02be2e5c1508b17100e2bfc0f283f512be09c412988a48e2f0c6c18c816f0e2e1dd43b38ce88e2f0c6414b831b02f21c5c39b883110722184265889187ea0a843d5889119c11c5e18c8297063605e40b687170e6221843f2c7a500ee21dc42f87e48e2f0c6414b831b02da0c446a7872f10c21e8c04e8d5300ee1c5c42f8c390289353e5678319052e0c6c0ba816f0c0a132c32183f502be327c5cb82a1162e2bfc0f2895f04e2163c4524a35946a1dd4679c76716b30c6c18c829d19e528d63408c4f05e2353c5ac891d1aa6094c36187170c0a05fc1e0831b06322b3c0b78a349a9f0c6c18c816f0f561e7467447b198ea1ec4315465989b619626a4c3e907d62de26a3c40709d531e62f484e9141b16fc50641bf837e09640508c790679350e42b82269a8311cc3164d3f98ea18ac2c3817e9a7724dc0bf4d398b1e0a342ec417f877e05fa5accd5316b134d63268c5e82ff005c0bf4d318eea127441c4d2b89a20fca16ac8eb05a9349e07087c49a4b0fac68e4d1f959e21a267bcb4d19ee17e2403c80711552c5e3c18b169a3b0fa468bcb79100d2c5e0af8acf172e28d458b88aa95932b244054d0b862a04145efc2cf17be0b4a679cacf02ea05bc6794cff83ee0b4a67ecc4f0d021914178842d12b606fc3004b578b1e2d5a67bc1b105b511c6306848708e133ce5cb815f115533be0d682d299d32b3c51a815f891e057a66ec75f19af32bc3ca4cc7956e182440b4cc1964e14da65bc609156d325e21985f90a56187263cc1eb05a52ec66488b270a6e2ec42994c0982620f6e64b8146851704c404e87210bfe17f46928c4f05ee01f41458cc6806b0f6c01a4b6996d215021afc35f14a52d4e18a8c791811219e61982030e9a1dac0ca8cb70406219c3c3874d062a33045c88b529983080c56d882690cf30cc101874d0ed606544338cb7893e1e8404e81491942334a433c20318661d343b581951006136c18a88270c12219c3d08b910f7202746508cad9aa61c6a648c4871631322e1648964989700440048744987701541164c338c660c5400081a50e992f7e0f282ec9767153416e4b6b896a2daa5a8c7a9013a1ff438a4aef8b160bda575c5ab18492b360418cc6958f14346484a2580ee337451c49158a2a153a462c0ef118923ae61d87aa918b2ecc4c246fd81de0f846a782dc806f00dc19b46c780a60724566411b8092046a338c0ab045913ce2d185328407080c02b86150136069463585bd01c21c843af849f09e6087c3ca8caf157a20140b687bf04f219c418d44f380ae0694101809b01c21d7c24f8c6b0c2a322c3bd831d15de05b436344c182560512101c4c100ae0b4c0f681e50136037c2de8c6b04060b0c30a84f316ee0c6c3d3867186021af43428151186603b40ab44f398d6041c16c8b4d0be22acc2cd44c180ae0694101875b18be33bc67084f3168d0f865a889848407026c0828cac8373034c68e417f801e0064563415d8d021c5204dc0570ce2069424f88c5032a18cc10184db062a31ac0bf82a5053a026c15c8a11145603a410083e111d6057404e8abd03721c44260815501ea18e431d87170bda16fc2e385df0a661c541a385650df923ae1008a1111d6055407a86390c761e8c2f685bf0b8e177c3d486070aca229c66585330f4d23ae50882b918d613045a388d087c31de40ae809d16361c1204dc19507c21fac04d417f834a136c3388c6b063a0894475808b0b9605fc31b85e70bd21a8c3078611078e267a475c1a509b6015c24f8999144906e60ca805f03ce2454660409b893e06543bd809b189605241698033037119c60d2805704061d6c46287eb0ebe28ac50882b90eba136c3388297054a0a7447588530ee2126c24a81e916fe294a475c2010eb61d9c260815501ea18e431d876d0bda16fc2e385df0ee614cc2b283470ec919c60d2805704061d6c3ae876709b60c7411286710ee62a4c3b88a9b15d6136c3388773044a28945ef85950bd216fc317849b092a347c52948c58e76080c39e81a500ae136c39f88c50ea6186c3a082b9142228ac10088eb054a0a7465b815501ea18e431d874f0bda16fc2e385df0eaa14cc2b283470e8d32de3a484c1812a222c34286af0df21a642608b3f042600140d481b101ee356467b48eb834a015c39d88eb0e7d2bae04585cb02fe18dc2f3869d0c222baa512c22517be17aa101c2a1043e069426d80570c660c54495815318d60c740b6822517be33cc2f485eb045a16fc2ca81c305a60f841018a25196e127c0ae809d157a2c6c3884cb7944a1dcc42987e30936125428e8cff14a52896512875c87c31d7c3ca849f195d08960a68ab90be20b6204dc62f02920b4c0a1803304da04ac04d83e082a7172c103822482a3054c0a8891b05b130ce0aa8c3305b2167c1a685f50a6530ce63584bd02aa0b6416e85f1057e18dc50c85c31a1511c620e84708983171c2604a938ad62a4a338cc6b0b8e28642f485e70c76183c30883c70166053c33846c78f7e2d1c36340e78592039a561c3b1158530be0718ae69033181c40c46898ada1a2257ac1e115e9307e1e883d30c612f5e6358bd69587026460f40a59586029240cc45b10312f7e1f38d54979f22f467e4b7d813a30ba4d2c2e31349)) (q (ReplayFast.packedGroup 6 0x18742f7860b0c1a10d4312834d18b52ca647a8cab0f5d275e5948796821700046728cff021604bc1d989d718d92ca647a87af0fb216744b887d4962f05dc02584eb016a08b257fc20b130321444c04acd8c062dba564c0db1a3d2aee21785f894ef29dc3b448f591ea2a463a180e10f9d23d63ec87970e462a440ca8c9d11ea0002548cca314ef02740a4814300fa04bc3b14a3580d615b4120446d88da17e249fc427089a24fc268800094630a6c1518684944b082c2a949fb885203ec22949c1866a0cbc0ce8808804b00940668666937b193c31649a98e461c8417c8736922324443cb495f8b9208242aa495b809e2456151822a922316ac5fc490981de106c22082db040a082c1b78baf0d99240e151829b115522963058cda912f1b24372489184061d3243bc5c11229201612987e704e51f9644e824d18c11c5e3018c1a8db316742dc468f8b6216a400b45df8bbe253a2dccc490c3d16de1d883bd0b7116d620d8551097625ac43486cf01e60dbc22045518836248421e80f31acd13e621f843d01ea29e2276c5c7041611e42a88a630aa911e62e3820b112d042e340812f0215103e301840e888f00f4691440f8aea158a1fac603036d0f8e0fb81e306750f4e0aa8a10868b011c1a2838886cf0fec2028bd6819f033c2fc4365926e242431542998b522d2a05dc1e701750a562ce8822847b2fa465e823c851725ac3068baa82170c3c12c82f6801b0034101810b1a4d08ce0e88bd0837f02745bd85cf08f105be24c87fc8217080c0068105062a2f7c3d6400d801a05bc0858a910c9a2f3c3b881bf03d703843af41bf8c561654083817585a60b640e18910821700340ba831d053a16f4085417582de0034326875d1a0a18b4680862a82df003418a816f02f205d40df80e10f7906fe69a800c82eb041469a8bdf0f4905be18e85bd053a003469a810b81c22b2430a817506021aec35e868501da0b6416082bf165100360ba8315001a1bdc3ae875f0c361d9c0ba875b1576037c0df82c1057e07ac0b7831710ae042a0f5cabb063a0a644c6829483b712242418433198106fe55d8af6801b03840064101893a125c1df40bb814e20141588a24801b05d400680bb0f7a05e40808a5b199d040600680bb0f7a05d466887e50f86122c0bc817519a202743908315020a218417482b100ee31fc275810101d203bc3dd8c410e5a079c36c8c03143a28e429e83d90b1616d2080c2d90be2178c4fc40bb801a1f0c0ba8cd1051602ec66781010c0a180c3dd80bd0f810406145809d0e421c5c396810100fa00743da82f1061e218440280a9195e2bdc240849d0be218740bf859513f609d43e081c3050d0406390824d04a620145dd40bb813a1c8438b872d00fa079c4d38805017621843f240bb83ce01f415888770fda28e42c5840f14d900360068d0b062a0414654882b05a6076c347812f0d020bdc187886100f2275c12c4079828e02ec0a1400d801a01e205ec0ef176d01e6082831519510036082800d0bfa181416981010d1d003605e861b10560034240849d092e13dc27c817f05a60b3c0f681eb03b608d4119836707760e7c09782f70b2234dc300400d9056003403c868105e2313c21686010b2206fa006c4cb001a030c40283d310c20a3644c80a681870c3c178828d0c9500360068079861e2014169814303d6076c061400d89960fd417882f30c960a345ab812b0b1e256c40280a702fe1764006840f00f226a4281844716ba16dc1b283e2817b186c44888a5092e12740bf848119fa20ac3d1830f100a21844b4833f05a60b3c0f681eb03b608d411983bb025e050417b80bd0b1e13b41cf8cca914b125c24e817f0996190c2c6860108520b4c0f2882b18092246452861b020a33f4415830f100a218444884650822141c25685190f452246430830f100a22444e048a58c36240c18784cb105620144308507112302f40a4482b8022002400986fe8fcb0274390868105e2313c179872d049a094c536812b00fa029c1588a1d07b21b62080c12f0d02035418881008e632e2c29a4717825e30e434087fd061e2b32145c4c9092e0a2c23f46d980b6079c01c4175840605d4693817504061b644a187928db305d410186418c361eb2261ca7712d50f4e22c86d882eb03841e9817510f21ef20bac3d30ebe34d40ba43d387a6257c1e9887902ea250c405878b098620ac69587a5126e07945c043d382ea193462f8767098618b43b684950c0a132c69f8bf282eb05d41e9859b81c21f0a1e9c17501c21ed45ac417587a605d440b84c381de261416e831b06320afc13e8baf0b3505d61e9820306360c64567816f02ea05e407788c50a320b741f484c304fa28c21e9ca350e2e16541e986410e621dd4418831b063205e441c83f505421eac30d8ce08e630c6c18c8acf0c4a187c0b78175091e17c430582d704fa2c0c45543d3861e1cc439b877510620f4c43c883887a7181440284cb0c860fd42c3817f07a60f7428347318b2a1f9456488790e62218418d8319159e189430f80a902de123c2f8860b137a22aa3f2c59506360c6456786250c3e05b40b781750902123c2f8860b05ae09f45f388071156181426587290c86141c1fa88610b0e103c0bf4717946a1c5c32087e50e6e1dd4418886106360c640bc8297112220e23f2c8a50fca257e548831a8fcb) (q (ReplayFast.packedGroup 6 0x43649c802b0a6502ee00983c5189610ec39780bb0e42004c004801101c21c6a05dc0090022004c00d83c5189602ec020803d089e12b4273871302f21c8c0b8817702da027c3948d150c0a114c38d841901b20b3c169843505be070c014810d0e3a215c114443b8142027c04b88b500260f1462580ef01760024008801b012e010401d800d0a3225a43898723096a0cfc385843b094e1cdc48684a109320efc2d389910e660e5c1a38726894f038400680d901be0b64223c2bf1642244a21dc00d0e46004c00480110a3212d438589bd0e6e12bc06c80df0e5226142f882bf0c3a2c3460240bb80260024008801b078a312c05d872f09021c6c006848b0a321c8c39b84b50c5a193c38540bb808200f422784ad0902004c004801100361c6c006848b0e461cdc21d80bb12cd10ee04f8041007a17f44de8858878b00ec01e811f00260044004871b0036010401d803d02da0f1427384eb095a0fdc227872f12d20cfc1cb896d0e4d0f160b683c50e42004c00880090e36006c24084890916120c389873703261d8c219843b157a1c7a21dc0130022002438d80e301b61ca43998cc105920c6a1e2c0130022002401d803d078a0b8409281930e250f1601d803d023e05b4009844705c60e5638e80110012296c3b1436782aa010401f872913b62f642b585690e5e1c7439384bb01e610ec08d8367070d0e3e0098009002206ea189c65318bd06ee101871a8177181c302806f119e1ce202dc05b13d501be05d87d70626209442180bb03761f0408a87a900de1dca0aec2e513820cc415a880880df01bc41b838f01761f5c0d0815c81771ea43b9806f106e0e3c0ca809d19421c5403e8149093a0c540dd87c1072a1f3424b800f04a602ec46583c504e902ee3b9806f106e0e3c0ca809d19421c5403e831503761f041ca87cd104a080c4228cf50e6a0c3c5d480bb0f1d0e563b987a9071e01bc41b8195093e0524608814282bb05740a4438f95b21d52189c7a9175601be1c7878f00de1f5c1ca894280df06ec3e08313062a31fc253883d03761f041ca82b905961ea40e185af117a204c193832500dd204e13b815d0ee501be253883d072a06ec3e0838f0f1e0ae43d48be3108a16bc16581c50386009c56c87550e6a204c196886f05662254090811d110a20bc22e857300de00c42a448858626120444248958626120407e882f110b31c425a85511049204e0c98772894f06ec3e0838f0f1e0e5450d438f95b21d5418984db071e210c3b9849909421ea44b785ab195600045a8825317d2283a1c7c7a90c2a2b643aa831309b6204c000889514a2129c18983dd09b61cd404e8be9134e33d410e8c9d014e0504158806513ca28e45b7823f08260e3c4424a519026225456c875509b6000439a877317d2269c67a8d1104ed22560dd87c1072a2942409c1bb0f820e5456c875510262254528c1c303d21b6441e4895855e0b9439a8271049a238449e872514a22022409c395112a0c4a1cacad90eaa0c4c0dd87c10e6a204c3e687730f52064c04e815d028233d423b812f10de1c545e783dd12de094c13781e715b21d540dd87c110261f3442183130ee6064c3d4815d028211dc67a809d025e1c545e783dd12de16a441e859509021e3c1ca8730979f1cd4437815d0626136c13982770946093401783d10192029a409c313179e0c4c3b9849912de1dcc4098cab8f521cd42d5815d1009204e56c87550626136c3eb80010c661ea43b9849909422fa45a8882512de255c2e781e7102532a6306896a98ff210c08a882498c3101c15185ea980b16644344ad9837630143e0415d813a1cd40ae4313862620924ebc19305ca01ac22e8126862706ec3e089d7107a26b4421877315b2136c319831301c21d540c9814302921ea4608c07d01062dba56ccc610eaa21143b9873515b2064c32781490c621ea44e1826b10ba0cca56cc9d718c21f5c409875518222112409c1bb0f82038c41e88130f1e0a841ca8cc9133a2e6454f8205040e30bc33a870700aa174456c4c118ee61cd43d48be9013a05246088c9d0e2a31b60f389a698c306ec07087c0988319b462088aa93af2094630878f13ae1f5c636894293af1dcc63f89d7108531fe18a81bb0f821cd43d480e10eaa064c0a18237025621ba630c1bb0f823184070875498c306ec3e0877309b61cd4630800118da2f040e187a913862fa467a8cb898db06ec3e089d70f9931860dd87c10ee6064c1728c730ee6064c02f8065029231844218c0b157a021a630c31503761f0439a83ad0f51312603582e5048931061198a9e9873084c5154abf957e306e5ca863a98130cd419882b310110a36404828c980b03844124c0385ca27020aec07700fa20240ae4bf9913a1f94126813b04e52fa63d4873500fa01dc0418b5110c2313a0ddcbe90f521dcc0dd88430c5e16cc2d5896f0e6a30225f4cbe90f5119ee33d870e97d306ec4218773094212646a98b5083772fa40dd883697d320943d4848b12e220f42ce8bd194ae1cc25e7c4a10ee52eee30684850c392ee601780c8944f0c245134bab906e194c682862d0c5612542d5896e97430cfc5dc860097172d6c0734b6f82622d425acc6530c612ca63f2814493af2af43d448f584662e82085c8f50f5e136c59489d70faa25c416981e30215275e3ec87cf0916275c47a8b4b8f96) (ReplayFast.packedGroup 6 0x1c4c05d81190e5e06e46258259059e0b7c38e83130e6e182416981c3008200f422784590e4e07fc39a89f7008200fc01e85d684b31cbc00980090022289c38541b9807600f422d81a105c2049209fc03b007a116c46141198026004400481190ec6003438c843701761c4c0ca8203027e10b40dc8497028504fe009800900221c2c08c8763001a1c64389803b007a02ec0ca811d05c61c7409f8727008200fc12c8733068e303c39a8c07081d0966009801100121d8c00687190e2600ec01e80bb032a0474171871d027e1c9c12c854b050e0dac2b981c3144a1434521425980260044004870b0e6a180c28e8600846b0f5420a413f801a287a08cc41b086e0b0c05d801300120044389819b0876312c0778519088212b409f83130e6e08d438586510a0a141c232839306f6096408c42358176002400880130e260b0c21d8c4b027e1464256819b086e025c11a837b08ca140c20a83d5029108d605d80090022004c38982c30876312c07783130e6e182458685190976106c11a844084b3146423584ad0e4e03bc00980090022123c11a870b0ca2141428383f7071a09642f285bf17b22ecc03742598026002400885950b3a1bfc5558732846b0f8439485c30b8e130a08cc0bb027e004c161800900221c4c21d8c4b0a3212b40cd8727062a10dc3948143029206e408c8b390ca6194439b87390c12275411c84bb161a166462d411980260b0c00480110e2610ec6258969067e037c06c87270a3212b405d8315012e010401d83990736102c27e808711b21c7423f83bf1842046439b413f81760b0c18a801300120044389843b1896120406c849f0e6e037c22389848233111c48440bb80260044004871b04b2041405d801b012e1ca438981190e6e122c09f843b01b608d41848a1114561ce442d8b3312a2182411c84b10e5e03dc31b845d0d2a1a6414085790e4e1bec3428a810682115427542358022004c00482590e2604fc21d81190e6e1bfc38d8315022a064c0a181490262020c50583be83fb122c2a1413f80260024008801b0ec6046439b871b091609640828cc5027e08d416c82d703fa2ccc014839483fb07f400980090022006c08c8737027e1c8438d848b04b202ec4b4872f105611744b88727110e1cca1cac7210e52033442b871d11ae20aa11ac5f7057e0b0421a80291a5d07f600480110026046439b801b027e295c390413f8026004400487630e520ae417c8b8b059504661f9801300120044389871f0176096409f811902da004c00480110ec600fc01d81fd11ae1c84515831d04fa0a5c11d81c303d21ccc009801100121c6c00d80e316e2096405d8729153e2a2406d81db0e4e13ac273845d080e2e9439741fd827e05b40098394827f1c7c0fe813f0292020c5a383bf0b5618ba09fc49909420efc4ab813f185507f612c803b007a047400980090022006c000871b0e52070c0fe82e3046a1c8407180db0dfe07a43998a890e4e096405d845d0e5e004c004801100361c6c04b804100761ca40ed8969067e0e6420b899112c507f60e18013002200243b18097008200fc38e844503fa302c043814909320efc144828700dd11160e18041007e24dc143873505120efc24c8d4487e7002400880130e261c6c12c80bb00361ca421d82c307e61cbc22e8727088a0b9438e8cc90e66129c0fc85fd146601ba2fecbe30142010401f89db0bb6163c614859186460bc2253c2590176117439380130022002438d87290876006c22282e50e3a332439981930e3e118e65a85af0a92151c28e8572888b09640c98a4a8877064c01d803d0e420b8408e43f3817610dc230837b04b2002400880130e26064c18a86150e36041401d803d05720fcc0e182cb01c6036c08e82e5088a1c721f9c71f017610dc230837b001200440098713062a185438d8259020a0fcc39980e308761c7450d81cd01b611165fb86771406199a21dc03f007622e21f9cb7b18160efc1c8851f0b4e2aba1e2c149028604c41df80830e3d096621d8013001200441f9870b078a1cbc30282b905820afc2f88c4b0176006c38d800d01be1c8c389866711760c2462786bb04b2111423184a684b30b0415f80df0cce1aec00682b90be2002400880130e2602843008591077e096449b84a785f626e439b43f3887617c431c809f012e028445a83c5095a004c0048011003612e421d82b90e420b0415f85f10e5e312c00687230e26037c16982cf0cde070c16f871d07e62c5c4e88b310c6d0fce394848b150a076c39b85770e660fcc60583be8877004c625800900221c6c21d80e10e4110ee00980090022006c625871b001a1c8c394843b0e6e122c06f82d3059e070c16f871d162e2bda231c72f00260024008870b0c0a193c4368d3f0c8510ee00980090022006c625871b001a1c8c05d846708760f143978463094e120424484830c5e26f439c88d30bfa13a42038abf01da0b622fec03f09ba17942f5890f0b8631a439a85650e39129e00980090022006c625871b001a1c8c21d83c50e5e139c27584ad0bfa1ce420384a68bfb181432788c6894f036400687230e5212e406f82d3059e070c16f871d10ae2c1a231c00d0e461654317890d09021ce427384eb01b212e420385e3001a1c8c39480df05a60b3c0e182df1a861c720ffc05103fd10ee0098c3d18950f1605d843708c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cce11b882082df00f430041178dbe1c5412e812b0e65044e3b781130f4a1f1c41c84a102dd044e3d281130f7a338c3d2811702261ef43e088e300351f063d287c710721f043e9876f0942126403e89b3190a2b8c614411782261ef446f81168f8f20e408987bd0f821f4c3e387d70ede1f3416747d79072321431747cd8c5a0c8c62747c790721f1c2d987a48f8f18bc41c47c182261ef441c87a511c620840068751186620ec16981f100361dbc49b816f0ee51ea61b989fa8eab003441042318b9606964dd8a2a80830c4c300893305e60bc4020838f026a097c02d80a6822706943c5883902261dbc11887a50c6212642508ba684631dbc08987a5107216ac2d98754834b20e408982311042038c06d876f034a305c3e041a590421f4c0d28835039a18ac2ca821f190624e456e8ae88f3f181c17942318f52044c3a882310f161e7c39b4231822620e411881cd134220d23e0cc0b0eab340c316455f8666157c14b894e84630c543e08820822720e4089823110421d543e0c0db01c60ae45e082ff0d76199c3dbc20505ad1d560e181cd106a1d543d242318f1608c43a887a981c22082063c4630c4e031a118c11304611e7e15787a484630fbc3e982310f4a0abc172823b00ca181c19681930edd08c63e982e50ede246450880e9023a2dcc118860706591e3e095871e822720840898839034a1e943b7883b062600343a887730c4e12642b18d3a8ee7270c1ed86cb02560bc412680a682271e9441c876f126e0274089801b025e1ff424c83da822701f4089800f12ae070c0f382870f151d563b7893716f62e02392c0db01c62c9a0c5c7390e4a062c38a42b5856a27920aec01504a2027409c40098012057239cc00918110a36004828c8e6f0024601473580122fe2399c00916511cbe004880487c700241f1472980121f92393c009193900de00480368e4b00244e043ad80120eb211ec00904790f6e00483da82b300240ac43e580120f92391c00911c11c860048ca48e3f0024454471d8012227238cc00916bd1c5e00487e08e2b0024437433780120cda19ec00906790ee600483b88dfb002446a43bb80120eea19dc00906751b7e00487e6875f00241d74237801208da365c00910c11a66004885c8d13002440a46398012204231ac0091019181e0048808814f0024053460387ea0c4a2fec19b129117de2458624827b00241e883dd00fa04ac09e886f0f0a09dc42f824d1586029a2ecc4b91572139a2ebc745001a1c6a1a2c3fb0689175647784528a97122c2ce8a090f8d0fd62a58d3880df0fd403745d3942e01ba2b9cacd00dd15c638b806e8adb28d4037456b8dfa01ba2b4ca9300dd159e4e5806e836f06dc03743e587ca01ba2b2c8a700dd05960b2806e8ac732340374561903201ba2afc8b100dd0a26144806e8abb27fc037455b8d1201ba1bcc37900dd15663db806e8aaf296403740c7818e01ba292c9cd00dd148e2b2806e8a3b2d740374519979601ba283cbd500dd13f6365806e89872a3403744a791ca01ba23fcb4100dd11ae54b806e88cb29240374463960201ba22aca3f00dd111653e806e88772a2c0374415920201ba207c9b100dd0fce4ac806e87ab24b403743c592a601ba1dfc8dd00dd085e10b806e872b156c0374215842a01ba1b9c37300dd0e3e2ea806e871b174c03743778a4a01ba1b3c55700dd0c4e301806e84cf181c03742598ad601ba11ac56d00dd08762b4806e8373152c39241198a961762080c54b0439039e2b3806e8177158403740a18abe01ba04fc56300dd025e2ae806e80831564037403f8a4601ba01ec51d00dd00ee2a585708027152c1bb40118a9615ca004c0bb0372002408083c5023200ec05d81b9002205b418d4011862a26a469a8258801300ec12c81190e4202ec0208013001200f4008803f0e5e132c38d844f01c2116c38c403f808200fc144806f037200ec18a81190176025c69a89a8812f028404f8097046a22d408c872105720b2c01d80bb0e52038450f87270dbe053c0734235863600ea0dcc01300120044389403b802600240088713012e028404f803b116904fe1998331055e0baa01dc1190e42038438f80bb143e1c8c0cd803b007a1c6408e82e50e3a04fc39787270372046439082b906261ccc11a86530ca213dc39b87390286052444086090262020c39a83bf0a3a094c2d489f70b2508d605d8a1f0e4e1c8c38c813f0e5e066c01d803d023a0b9438e836706261ccc0048cb502321c8404f8097008200fc19988bd0e6e04540a181490262020c11a826b04ce0efc283854909b20a242b9431386261c8c08c87210176322c0e6834718ee16544b4873709022d621b3c1190e421ca41848323142228ac519873901e603d4103811b0e6a0d9c39980e3068e267442b80b507110d9e45e8737138a18244fb836686271c8c08c8721057202ec01d8013001200f400882cb03861c4c0cd871b01c2036c38c8a1f023a0b9438e8a1b18861ccc37f80130022002438d872908c61cdc5678b9702be25aa0dcc03b007a23f208cc0970142027c45a80bb008200f408c872f0372003438c845b089e132c12cc38f0e7106e605d81190e5e1c8c009800900221c4c12c831305a61cdc30481b9095a18d42df838d154a01ba1c6c1c3008200fc30389db0ace1ccc286879e83731c8c00480110026) (ReplayFast.packedGroup 6 0x2bf4228843516061e0c19f8595183104460ad811101fd0b461f38809101d044608882d088ab116422643e7807a11543f885610f6a0fa41f3838316060cfc3ce8595165d07de0fb86c288ab05943f283a7011a024c04883a1074a1e2c403837304ce200c10e8165102e0fb41f384550d52179422c84cb0b2a113461a842706b21d9a2aac1ed05a10f960b286ec80df05942fa806f0ca21f92037c3a7011a024c1d083a5012217d44048afd0ee61fc440181650f96195c006874908be352440384cb07ca1ed4248806e87cb1f2c0b287730fe217d432b83a7011a024c04883a1074a200c6a48807099600343a4845f10122bf41f683e900de11442aa8783040222b2037c60506e60f9410e803d08aa1134037847f0a82151421383d900311dce2b087b510060e9c1d283a101260244046877315fa204440545f582ca17d440b480982ca205c1f683e71011153e287854e9027205c2658cb7103520460f9879c90170fb41f483e716560e0c4c385e48d87078c36148098b3a17923fcc6050fcb331c40d40c58a0a0314280478b9a92200a3b9c3e907ce27b20b2c7e50f961dcc3da81650f161e0a3b9c8030fca1f2c006874907da0f9c3b9878311ae1e723f2c315074a0e84048808d07d61f9460d8ac08fcb0e9c1d283a10126024404683ed07ce17942ca863109022c2424f8be68f53158454443ad862a0eb232dc5611991195622e87a8856b067415a44db89b61952230c4db08c1119e26d8466894b136c25244a389b6128a284c4db0cb5105e26d84168827136c20944d789b6135a26ac4db09a9000628480008a07140c00045058a0a0002280c5010001142e2858000833f067c00041a3834600020c4c189000106360c68000831f063c00044c7898e000224bc4970001125624a800089f713ec00041a18342000222dc45b0001116622c800088bf117c000441188220002278c4f1000113362668000899f133c00044c989920002265c4cb0001127624e80008937126c000440b881600020cac195000106660cc8000893f127c00044f789ee0002326c64d0001194632880008337066c00046538ca600023e9c3dd16c51e962d684648ecf006400b800f0d8505960b2800107d60fb41f384e5133617920b2cc6b02c91a2630382f08a0f099c1b9809e82cb200c1f583e902ca345c2b087f110061f2c006874910361934265890513ce1b2a0b2c5610fe2200c40d864d09220fac283868902ca3472344c68905ca117c03581268e0707a42e9456187d20f9c2b0833f0705158640183e907ce15844f6880e8ac315843c1849104b200f41f683e70a7e16542f246ed902e1aa62458b088ac30f9c1f48b0f0e920e0c4018d250ac200041f5843309c915861f683e70d52158410187cb0bca194c45145618922099c40d84cb120a2fcc1498a130ac11aa6663881b144e1e2c3e545fd81de110a2fac3eb07ce139424588028923200c24880010a9e143c4078b090902122c40b8abd0f39124626d87a51036153c287880f0a2e17b42fa83ed07ce17f43e5878b0bca1e7424882f91976205a248c3a7074a0e84165802703aa1a9435486a7137e1bb438180db092218842d245fd87d20fb42aa87a51036082c3ce8783055e17f43b347bd8596009c0ea47a58a9e17b455b478b87da0f9c3b9c2a10bd1153e1f483ed0a9d1dbe2d5856287f30fe424684ea8ea3003441345b98d96192a136c59d0e6109262ce81cd0b71044e17c80db17822b3c0af8b971931006e62180e313e50006410826d0fa600343a8824910761e9400084810ee61dba000c76f0f7a20d4089859d104209b43e9800d0ea21e9404e80010f16202c30e85ed0a6a14cc0e1833f068e0d343fc87e50196006c03e8aac8f7b09b43e987a50002320c089897119021ef2136c26d0edd1f962ce8add0702229430e8667195109b6124883b0f4a0c2448e8681003601f413686df049a1f9459a80a7025623223f2c7a5049220ec184891d0d02006c03e826d0eaa044c30a87e5145e28da36fc6df04dd1d560c3871d0e2a3142136c24910761e94184891d0d02006c18a882103e21ef43aa826d1232326a3aac7a5100a01f439a814918aa04f43aa480584b61b7a3f2cb1b0f4909b63d281130c2a098c13682f5026228dc0a442499042080c3e981130f4a1f943b782490f7a045408b8805032608da402c00105d509263d281130c122084000878b161a080c40582c312e220d40a9859d128a08e456e82fb090e1af4359866b0492170c49d47e58226208431986150caa1e9410187d30ede1ce40c3871d0e2a0c1419747558f4a05043978b3685530ac415480a68e670abc43a40018ede00043e987550fca1ccc3de47e593261e923aac7a5013a1c74394812f027631b400d473382261e943e982af0e6518e603c86390285000641087e50f7a0c543aa87510002044c17c821f0f4a202c06d8b97159e057c4b586a70fce20d40f488051012044c3f287bd05f2036c4058b97159e057c48980e3059621a4406c1a905ad202608982f90c2e0ae45e080e3085e2c4c0ea48058f4a044c30a862509021dbc04e89c30d961a0400d805f00fa32cc4d387268fcf167411985b88fcb1d543f587508fc3094c2d4827486a70f0c1a9889708111f5e2b7895c8f9b067434c439f87ae0f441cf478f865a1e3c0a147c78a420cf23e0c2e5136d)) (q (ReplayFast.packedGroup 6 0x1b843ba818b0ec21bdc56d418b82361dac08285bf0dc21dd415c875d0316097c01e8315034208dc14b83250e2a054c0a5825b06be087450080a084bf1dd431985950b5216c4649865714a6068411b83250e2a097c09a82f48317046c08286e10eea1dac3ae86090836015c3b081150342062c11b8321052e1c540a5846b12fa096a235c153007a0d7c22f821d0a0a12b4235435f886e0dd43b280e70402265c4ad822701e6310c0fb425b85661c5415582f3123a0bc4397813504b6094c389835f12511b863b5809b0ec21abe32986e10936125460b8a528d0b108c079843e8c231e643d0410b82161d822d2c6cf04890ab6156872286fb0f3420d843506fa13e221ec1ef0fad0f363c284e68167139c27280b30cbd084e01e854082372dac25a884911f218ec48d80f501e617bc308860f05ae10f4140854d14ce13941e682d1012a13e434286730d5e0f241c4811b00a6000c10943cd896a23e4308863b0c1e212407a891b05ae0a042f7843d0a9a299c2728951079a1d545e3838907920f9c1f485eb0dd61c0424983470b491e1605984e4879b022425a88f90eaa17bc308860f087a299c1b784e50d9a0f941e685ea8eab12d468c429f853e2d22048c7ad01221dda331cb4d11d20b5c07586628e5f1e7c09980a68367229436f85a3048a1b0c39481b30f6d1ca6333867f038e0afc4f746df914a2b7430e85ed0a660ce423ac34d0d8504f650880e916e5024604e809107660ef412987fd0e1601f439786df0b5216ac0e18841108e04f4240826c8123024409ec09d16fa064c394813b0eb204bc3aa870b03e21f140708828812304f4394878507ba308c23a8473191202440a04785827a1ca43c28b350c0e29544174785862a1e1409e82f504c2201209ec131027a308a402c8050e6a050209ec09d025e04f4385482f813a09dc03e86810e1512ce259882b82120b72259c22301be2c54412822b038e0a6c5d7838a8447012c48a4221840a037c25983a907462a7c2cb82210446179c58a80d915ad12ce10280d90a0219bc0b8854f09ce2dc425986c2904b2c541168229054603642804821857221f453482da9037065422f850a9033126467848158eb2003441447858fb6181c03b83050e3a0c1c38a814105de04c43c28c22902716745ce455585c615521e7cb7d0f590e6e1ce83cf073520465c88248901714e41a985ea87e3066405343db8a0a0f44000432f87b61e820d1c03d08c60fc42a3418f831e068c38a8699065d1e761b9857487b7202c1ed882912e20a543ce82389017209c1b2876a900f125431643db87b6180c188830f0d960c243e7876b00ee201c18d831902da0a5c1508a2919da0bbc0d6826e8c07191c17886030c910f6e40883db104a12b4409880a87b70f6c278881887b720543e7881110360bdc179824d07b61d34393876a9037204440d8821104b0bcc3658a290ed50f6e43c83db0ed5208626b84731031206e0b482f28f3b1dac240879c90331e743b54817831e068c0534815902a202e4138d411015205640888c9095a204e4e2882890230b4c0ef81f1101f1c6c097876a9017209c3158c750b561f72404c1310ff2313a403c7f9025e1e8404e8cac90071e743d047f98f420f6e18a87f90f722e4461583db093212843ee47f98ff2041443388290d9601dc0c881408ff30c545ef47f183360cca3f2c6050996191a3e5c069047d1ed639c832f0346181a067c3ab0d86146c067479d813a1e2c66f8cac8f3302740a18149025e334a3c5c1310c711e0e24a849b01251bd623d84d68da31b4437a42cd95de2fd416682f2817302e411d44438d920912220c7b9093a125c3d0809d0ffa32b2023c36b08022e342208443008e108c25b866703ed0a2e2df809680df01bc145411380de044a3b9c06f17851c9603787248ecf01bc62045b580de16d23a4c06f15911cce0378a308df701bc55446ed80de240a0edc06f03b51b6e0378bb08d8701bc43446b580de343a08dc06f02351aa60378bfa8d0b01bc5ba467f80de2c9a336c06f1aa119ae0378c5c8cbf01bc460404580de01122fac06f0d6915860378c0c8a9f01bc542452180de2fc2280c06f10ad12a6037888c892301bc53f418380de060a228c06f15ed113e03786da87db01bc55843eb80de22aa1d5c06f07550fa6037865e87cf01bc33543e580de1bea1d3c06f133d0e96037888a874301bc342438b80de25ea04ac06f01290b46037867e850b01bc523424580de25aa0fbc06f0cd907b6037879882cb01bc4c7401580de2632005c00b002a07e20adc40107060e240278a4482b3194c318411188020fca049ca6b002e006400781ba812301dc303408d8e7e00343cb406f90060f9440183eb07d2345c0b2881300de1dcc3f8406f85a20e9c1d283a10126024404683ed07d2202457e8bc502b61f2c635881b05a212443da8803001a1d243c182e300d6044422c806f02ca07b42b788ad048a0a1408081590a422bec2a28359071612a4280415b88b201bc0b2815b07ce1e0c0fb86990fc90f9e16883ed07d22f120fbc06f05a212443da87330f39056e20881a30001044622c811105a212443da8165198e206c302844d085207dc2a7880e822311640b281110ff21132088c459089e0b4424887b500de17fc20c84290222141424082d110060e9c1d283a10126024404683ed1012) (ReplayFast.packedGroup 6 0xdf43d3862b0c5e1934240875d1816126453084030f2a1fac41e8778880715dc4b681730806100410184610bd228ac140838b0a5f0e94617870f041e1742230c3170ee50df63d0834706fa14cc2f98c2c86fb1e841a382030f5a167c1be87790c5e18ac240864d086a221c201896d188a107c20e81cf038e05cc56b437d8b3e165c3d0834704061eb418a808d0fd61e5407180db06fa18c432687a9039219bc361854f16310df61a380db090210d4443841d04661bea0fdc1a70eb907e607681510972055a066c4e309c20df406680f6834f127c375402f8f42034c3d586530c9e196c3d687a702361e8c468862f084e16545c9803d04ce1802005cadd16c9001e0c986f5066a28440748121145608040038c730f42034c3d586070ca62d1c45f857b00b211845308d69169e1bfa003c1930dea31cc01782c3062a1e8407180db0c0e01940fd800b01a614bc17f86bf03f2069c00346f597c21e5232ec0650c0d18d65f0879503261e6c08d87a308ba047c3cd806100ce064c5e6811b0f4611743198a330aae15fe0b186f48af703a40c9857b0f5a046c3d1845d024115ee0c9864f06120cc229ec19305ca01ac092845d0f46046c3d6864f0a772d9c31a45318bca09fc2fa452f8386137c5e087948517165429e853b05161792218c313012d09563d080d381a61e5406d80e3057210c43d68609161a0954333852f085e121c2fc82450afe18da297c0d30f2a036c0718255000e10c43d68609161a0ae430e859d0b321b0c20e85f917fe146a12ac0d30f2a1d74070873f08621eb41018797032604540a1812b025e04c40a481a70dfe313403f8607014e0954530443181a61e5407184310ef214bc16481c502be2e5c3a4452f81a61e5421887791456082c069879501b6038c21887790c6628ac10286670e12081c070873f0eba044c3cb8193022a050c09485310a5e216436d45318746123c58685a10ba217bc6ad85e48a5f044c3cb83090572284433388690cc21a54003852f02aa03d423887a30d8616644fc87988a5f07dc59f82a30bf208b428d857b015d10c606987950eba038439f82b90a5e10c4165452f81b6038c1648acf02be2e5c3618447835228aa218c6150ed233440c9830905ca04543c743e388860d520f1c6c3101a0b2a0d9c2b9101a1972069c2d30366111c29787a701a610c441c87790586070c0f184df01962f8439f80df07c625a43d1847f0f362b5402882050fe60e121f1c75d0902122c0cd882e81a700f430487ad0626232430082d301a60f8a218c433067e14bc3d384470a62137c06584470a5e1e9c19f84330a6210c441c8779040a10cc19f852f088e06cc51e87a70386129c10e879b15aa188e5f0873e886310c401484330a5e111c0d983150586001c30e85990c42146c41a85f88a6300f451e85468a5f06cc18a88390ef20b0c42d81c3004e071c430843308620d34297853110be199c43485f9106a188a434c60b0c1a0912430c85b004e070c41c87790366217421a848f0db6217e06c894b0e7d21762f9841f09e5216e63b8859886609b2279c4f30db5111e41c8779041621142238857803e260a422c2c110f5111e42288390ef2082c0d9831505860b3c170873f10ae111c16d48578416042452b8228908b20e43bc81b305861204219848b0eba066c422882f0f4d21162478856836720e43bc82c3011a1d740d984810916065441788450f4d215e28785330672185c36a86da908b123c219884307021b6a421c2c11a7906ce3cb88390ef2003404681b30f4e20f63ae82c305a6137c0658d690f4625a401480e50d2219a43dbc2bf0f6d06ce41c87790f2e20f464884350be6107c19c81b2907b20ec00682c317a21a2e21880290a56186436a85f901ca0afc345483b8b3a189241cc5270fd6023241bc4310bf120d615f8b208faf179c3eb85e4905f1e543ae89c910fd201625685028dab0b0436a445388a6109c26b47e58ca618b23f1c3cb078e0e223ebc0b50be91e6632887e48f0b08d410a416782ce135a3aac5a71a0d1cae20089b5141a139205cc1e901723072380c03f0b251bae326862c8dc3080c3bb46b189062b422dec05f180116d62e38c8714311536035845f024911ae0328bdc833f0f2c1e38382831b067c0c680a6818b116c3f280c50d9500060cf841100010f8634086cb061e0c440c88cec842b0ddc10a8506868b29742838557040203a44cb418b81361cec0c586b10ebd062e04d873b031600343b5418b83161d72087c183021d062e04d873b03161dd430482c304be187c11c82fb0d7a25c43b880ef14ae14d434d85f30a220f9c25d843e84bf167412dc77112e21d720c5c11b03161d843298c750c5618b424a8a530b56169c16782df1849062e04d873b01de23141f082dd1092153414084bf097616f41c58b9514f20d14474409b84b6026c5f0875e827b31641d3409b8236062c3ad809b027a1d8437b8772827b06843ae893d027a181a04dc76b03161d6c082811b01361d840d086530011062e15c81050236062c3b5825f0eea284407a809b0ec2038c33682a30ca61caa12fcaa103170ae4440821f0572046c0c587710fc6096c3b5841b01c6036c12f87750ca611ac3db85b50d362a722dac35f0b6911ae3078b3a86bf0d1c4b2862912d1097e3048cd9192e1b6a12dc10510ce1d820c5c1050236))) (q (q (ReplayFast.packedGroup 6 0x7e41338373042a059c37f824103de031a0b3c37304ce10a43f783bf02ce1132120c099048208541b98267005a1e5c37f85d50ab2018c2ff839d0696141c27e841716ae16445f54241842a0dcc133802d0f2e156c32a806b05ca1bfc01b839b073a305420b40f181e208d40fcc5c7143217c421c82d914c618ea078c6330132136c30a843706f601cc016877903f218cc1b98267013200b43cb80f106460c1c1208a1101d2114c2ab4241859e1e520fcca3305fa1aec367836d119903c604c837305e20bcc2bf80f10b1e0ffa078c267089a17fc07381bd05e1026601687970ca601e2039c07900e61e540788a1b0ef214a40fc82b90f4200b43cb82cb038607440e480db01c219bc330875d0e7e1b4c33a819305ca0024329811b0f460b5c04c82010f36332c2008389187e010c1b8803b048103c60fc80730f2a0ae43d0802d0f2e1e9c16580e10eba070c39f897f1816064c329811b0f462d1c468875514c2120428f83910a820cfc21a85ef0be61764078879b12da10041c480ab1566197a078c6330ade10ec078877883f31eb4016879704aa1eac327825703f21de212bc0730f2a286c3d3897f0eb907e63d0802d0f2e193c039879501c21d7439f819305ca14ea04cc0730f2a1e84016879701c21d744eb873e80e71e84039808981a61eaa039c7a1005a1e5c23084d50ae2193c3d68479013212242418073011203fc5ca8c1b09ba179207fc17103f101ce03989988113101c044808b0906122448789d908661ad204cc07308f21e8423084d50ae200b43cb875d0c5e0b34097809902ee351a04cc0df01fd01ce23c87a108c213542b8875d0932189c2408529005a1e5c32787ad02361e8c08284a114c2315c14680a90132135c03982570506149c3bc425784ce00fc3008a3b083210d41a880ff85a6070c0d68825044220aa039c02d0f2e315c14680990e3a193c3d685bf0b8e099c01f86010b2628ec20c825701fe10d416786ff19960c9c02e807309fa155c1c980c888f311842b8802d0f2e193c3d687a70eba302c2c1862f09021264530851f005a1e5c26a811b0f461e8462b8975051a1de4054815308f2099c51d8ba109be0e4223cc4790b8e03b4450838b0a2e2eba2c1c02d0f2e15c43ae87a70eaa04c4166457188c205d63ae80bd89aa1e844bf862d090212642508a61017a1e6c665896d0802342205ec97f0f4e18ac2c485870b2a0dec05e857102e902f6016879712fe1e9c05e893915461de22b8c0ef0f46099c1b984fd01ce08d410084b30ef1135601687970ca6100c3164301805a1e5c32985710c5502f606f80bd0601118639f837d805a2f843cb430194ea0db433186cc851311ec0b1c16309a903c62e388a0814b16745d1402d805a01e612a87aa80030004365402d86fa00b43aa87a104061eb43ae84990262313c03c86ca811b160459d402d8f42196c1be8595040600343d38935005a25944c584ab068e100401382a1053a2cb41c485e50ba219ec029402d805a0f0432d837d0b2a1e9c49a87a1062a023405283a90a222cb41a880f10bce14bc2c085c50b0607dc36a87290ece26543bc40f18f4e1e841be8595014a2cb41a88a9f062a023415087790fd61e540e48ae705421de414e80a50f360df401683d90cb6165449a87a1062a0234366838b10961e8c1b688770ab502963cd837d005a0f641e0865b0b2a24d43d08315011a0a24150829d0ef21fac3ca82b901c61184052838b109610b43d182d705b2153c2ad80f1041e19ba052c2b907ca029420e846f185e17e40d88a2a851300b41e0865b06fa165449a87a10406179c1448795057214bc67c838b060228aa297c17306390c0614082b907ca120c216852e85130df42ca85e7005a0f0432d89350f42080c18a808d0fd61de4653820b05021744383870f07ca0e9433586b0805b1e9c1be85b70f42196c2ca82030f5a185453085770b0e162401683010f460a2410085bb0f3613f411a877905422e641138a570f2916ee4b284ab068e009c42282a10a6628ac2dd4301926a212c18084ab068e0a744b483a50a9d0c0620d89350d1a25a429984890906153c27c87250d820c0464f468d883624d41a6835109f22ddc14e85e70bd60a0427082d7057e154227ccba509f100b62bb865b06fa165449a87a1001a262c2b989390a1e070c0868533067e0d3401687a310962e941c581f70d0a1a3411980e4805b1e6c21b802d0aa60db437ac6cd0b172d3416b402d8f42080c3d6860506fa161c2c5865b062a0234100820b169e1de4035875d1ad21bfc01c80730d96105c17a864b027600b2144c28906d20dcc3cd8ccb184d196e3d0820303f707ec3d64571900e1d521bec7a104061eb41be864d0c62100e24f875c86fb0df431742a581520a940bd84070d9631e21bec7a108061d7415c837d04061eb424084990942036c6628a61085a196c01f838d1456038c10085010ae21de232dc40305721e84240842d198a15cc1c58a2b041e30ba2b9c84d04222142216cb3305b1100e1be87a1062a02343ca87eb0c5e1de4201842d14ae0a1a216c7a1062a02343f587790542329c18a87a1011a1fac10187ad04021d7425082d310e2126453082890ae60dcc21644038f420c5404687950fd61de43178481080515ee629822a88070c54046800d10790df63d082030f5a0c54046800d0f36) (ReplayFast.packedGroup 6 0x1c5400345ef9216001a277c4ef000d08de11b80068bab273c00345cb9386001a2e2c957000d16ee4718006810b0214003407580ea001a127c24f000d0996132800684c30984003426b84d6001a12ec25d000d0aae15580068b5316a4003426384c6001a03ec07d000d0946128800684eb09d4003427384e6001a041c083000d0206040800680f701ec00345b18b62001a138c271000d09de13b800683b3076400341df83be001a0fac1f5000d0ac6158800685670acc00345b789161b5a2d9c873158e0b4a2d7c4990f1516ae1a386da881f103c0034119852604620f2c1e5000d01de03b80068b23186c003458d8cba31ca1d6c3ad000d040e0818006849b09340034583850228aa137c26f000d079e0f380068aff0fa469945718c1e2c422b4c61501221a0a2afc64d0b8e20a2055c65f015602c41154559800e194432484cb099e1c543f885578e7603bc3b6454d800e1c54199453d81221f6a29dc8bd000d0ed641887d1076a194c3154517865e1ee2274c8e709d11456617838a882f105c003450b951e001a276c971000d137e52b893884a7094c00341639266058c32542a78a1e171c4bc884d02f60db436986cf0d6e1bec2f285e7080e0a9a1ffc40118de0a8c1ff85ea89b313ac32f80ab14dd135e151865e89ab120421c44b5874229cc350817d170911e623c864d0ca61d64254c8910e8511e6316848508f112362d58006890b30a40034479892a126c431446191b6001a0f8c1f1000d1166340831119d9114e1a689df19b11116245883a888716cc0034439957a001a1f1c569000d09fe2f5827f0bc90f2e56786210c4a278430583cb00520f8a062c4cb018907a62b781e9189110662e3863b0b8e100420383fd096a12e4254851514e62d544af4417822a27e408b85950e6a08da201c38717920e0a1ffc371148a1b3402787e307c90fc625c8b3302a208940ab43d5807e099c2c380e70f3a02821dbc495191d07ce0f98006873f03bc5d783b6873b2f8c0034397892e0d121becb7b000d07860f0800686ef00343a9436b86ee0cf21b3c1e9000d0d5e1d783b909450d2e1eb839f06ce0e5a1a2c345093634c21a2cae5093e294a183ca670bc90c0e0a7814d109103964b4802901c90bf62428c67177502b62468b0a804710041f283eb0d9a0dc448f8387015a008c05582fd11da07ea180ca0b000d01366588006808f0dac0268bb501de083c108804685fb167425542db801a1d0216bc6a9071506ae0d581d2859b1c9c4a042af82da23b2000c0010c8d0ab630e860d0dbd0a3624580d917761b7a141c96d0fed095e32782e5000e0abc4d187cd06690956329833504830abc00341fb88860d5a0bdc4b116d905d60b9817b071505a6241843482cf10d420f841d0d85041e24f8abc81e306241f840c78e32001a05ec5af000d014e0578052810f046c3a740798236207a039c11b0f7500be10b823a805b10142f540078f4201e43ae802f005a1e5c329800701c202f43ca402f810e1e6c003810500f218543ae8073005a1e5c017879506061aec3678467017a03c432787a30f5a100416782df0ef22c3c2768370805f1e840708007800e01e43ae80870f3600b43cb873f0326041c327865306fa1eb43ca80c7052e0cb4172877902a600bc151848112da089432f40c780f200b43cb873f020e194c32787ad02361e8c043879b08020df43ca80730bd617a42ca85cb0b8e099c06384450c5e0964240877912da089432f82c91929031e016879700f2041c043879b0f42194c1be879500e61e9c16487a8800f1d740168797018e1cfc0838323064a001a083c08700f21d743d0837d0f2a1e6c039897f0f4e322c2ca863109020b2444340c780f2135403c875d005a1e5c3d080c70f4e25fc19182cf01c21e52063c7a100f21d743568795020e031a043c0870f41022616480d70e6214d4246867e810f022404387a302ea046c20181670f2a021c3d187a102ea046c180802d0f2e194c31986310b2a16dc520845f0342141428584d907ee05a457085ea82eb07ec01687970f5a193c3d080870f46059c3ca837b00e624343168c750b2a12040ba897f0f4e038c4b482c901b60d3429a89390cfe144c10ac4af0aa105d60168797094a11dc4644167810e1e8c0168797059e0b8439f80f1805a1e5c26a811b0f5a193c0ba40d38a020b6a043c02d0f2e021c22c845d0f421cfc06987ab01e21e543ae80bd020e1e9c4ba808708b21e8422e873f01e21d7406987ab0f2a02f41bd8437005a01cc18186bb0d9e0db408387a70f2e193c3d68779119a10ea083c02d0f2e034c3d5864f0f5a01cc18186bd0d76036406f8667106a0b6416b810703522b4c5b88a9f07cd03c604387a108ba2902043c7a10112021c3ae4099884e10a440e813880131cdc1568008810f026453280870e7e026406386ad0f29021e04c80c70f2a00b43cb819301e2021c172853d0a99021e0168797032625fc1bd877911e2258408f8a6100ce01840438149093e18d43d686990abd03c604c80c714261e52063c02d0f2e02f43114099805a1e5c04c87ad0c9e01e204cc633013203c4063877902ce1e541be873f0f4213b421d87a70966080411083d501d22ef20b3c0c70ef203c404c84ed04ce0dcc1a283730c6600b43cb857f1456080405d85070b1a176c18282f2818f03c4319809909b6)) (q (ReplayFast.packedGroup 6 0x193415280e301721d940358235010a1db420d8525071e016c38980cb02660aa4053823f00f610340e180c9153e05b40ed8b77087d016e0f3808106b5010601782030eee008418980c5001a1cec3ad87eb0ebe038c05c8765046a1c0c042876d0a4a28ac100804106d22de44ee84ad01d202ec325838f05e604d438b82a900b6029a05dc02106261494365863f05620de402d85ff0e261c5c06a40418626027c05d863f07621c0c18985250bfe090c179862f00821c5a062c02f001a1cec3ad87eb0ebe038c05c876500d6008411a82030eee1c0c042876d0626031415281d514a607740f784f50c5907be18986cb14560ac4100823f013e070c28688a30a69077601083130a4a0da45bc89dd095a03a43218647072a1b2c158805b0e261c5c44f41d585721d441e08c1f088618c41eb80db07320da45bc89c70ece33e407dc29d17062dda062c0210626117c00084ad09922de45298369073502e601082030eee1c0c042876d062600343ad873b0fd61d7c1a380db12d202e424086ea810b00841018777062600343ad873b0fd61d7c18a8615010a1d9406d80b90c9a1d5406240b9868e003415284010f521b1c1c44085846a01ac22e8373127e0e6c529402f8eb600843b080b90ebe03ec0ea800904ae194c3bb811b0eda00bc07180db010a1dc43d487350eca0cfc2ad408584ce02140f781dd0e2610a40b7408584b200f413385670ba60cfc2d384c306d20dcc6138764805f00843ad81c305ca090430d819d0e460934017805f010907563b080b914461d7a07dc607142203a40708b730e7502e6293875a8043008405c876101f61dd4006873b0fd61d7c101877708e202a42b98a2b041e155c2ca80bd03aa1dc22abc2b90c5618bc3268481085a1452279c2b103ce01d4341876f04ed11c623880b90ec2003439d80fb0eea008410187770d9618ec05382f305e204d409982530e26294c02f81e701021c741eb803888e302e43b082030eee1b2c0f141d583aa24e20f1c24d05e1075616481d4804302e43b0875b0542082c010822b11022d3434a867505822edc006831d124e053402a8aff01ed07560f181d50eb5078e05c89430ec1075605c8761001a1cec3f587730ebd063e326853a82cb1dd4316862b18ea12541a28c1715d504360e282bb059503ee08680b90ec20be407d861f0be20b2c06d8625091e21a411986a71886038c40681d4821b02e43b0800d0e761d7c0b282e30eb6096c105885501f6143c299810d15ba0d340c7860d0c161de20c7c0fb0c3a1b5424385c10d85059607d875f0a161dc452f8938825312b426589c50eed03ee05c8761001a1cec07d82f90ebe1fac3ad84ed0ee2186428783390daa1a2c27940fb81f6097c3af80db0c4216842cc80e30be218340f140fb8c2e121c24780b90ec2003439d89430eb603ec3f5875e81f7038c15c80db02ca2aea05cc0b90eea2ffc0948777031e02e43ba848b01f61d7c0f5c1eb18c6096a0f5c59d0a161dc2094c777031e02e43ba848b01f61d7c16f82e10eb61cec42a85bf0612232445d812904a62cf42e085c903d6181454c864b14a612b41e084e708e205c41f541eb8aae2eda0c7c0fb0ebe063c16f82e10eb621542df83090ab22eda0c7c651031e1b6a07dc0fb01721dd41d68a2301f6090405c81a10e461cdc126812311761dda091c63309b503ee519875a817307ac29d80b90eb6193c4958776817307ac4ba875f0f1e03ec32783250646181c3bb85b5040202e207dc1eb0a521e3c32786530eee1e540c587650eda03ec3cb885281f707740f780e10e261cec07d82e500d6117409147978ade1f4c51784a48f2b171c2008b930bd2165414b862f090225b40b6832d05ca288a3c7c53b03d707ac32787770b8e21543b881eb0c9e1ddc329886504020c543ad811b054e0dec1a38a87080200ec0e1838904822f4a0f5c7710f1e07ac451893883d71d6c004873b038625cc0f5478f8ee2143c10588550b820ce42ef81c70c561654221848d0a66294c1a684690ef3211436145df90aa177c49c476f8886294a3b4c223002900ce139803304e110fe5d28b79087e2ccc53c475d9052003429e456181ae23d42b04755892a0d122b0c561188e21a23a8c0f505b11d2e3a887568e7f1d1c00687f4849f093c053433d81c21cf20d6c3b907760ebc0d682d3059e070c1d783bb07720cec19e82e10ec6024c3858601050e0c4a0d6caa7035a223a1bbc37710451ce60f981e50f191cd654f85390a6e167c0ed851302cd0dde1bb87d488b307c4388400788b2001a0f4c1e9000d0b3616680068b7b16f400340b98172001a398cd21000d1ca660e8006820f041c003418f831e001a1f0c3e1000d1c7648380068e331ed400347158fc2001a381c76f000d045e08b80068dff354c00340418082001a0aec15d000d0aa615480068dbf1c0c003455d8aba001a02dc05b000d149629280068ac7158c003413f827e001a36dc739000d1b5e4bb80068d1f1a3c00346b797be001a35ac9a7000d08f611e800685330a6400341bf837e001a1b2c365000d1ac661580068d5b287400346a99a36001a346c937000d1a0e5bf80068cff34a400345cf8b9e001a33dc7fd000d198e57a80068cbb2bc4003463d8c7a001a04ec09d000d196e3a580068c77247400346358fbe001a311c883000d186e49e80068be7) (q (ReplayFast.packedGroup 6 0x2eb41f283cb193e05d44b641338f6218b2067c0cf000104a63ae8758824306540004107803620a2067c53b0cb2041a05cc4ed0171031608380008177302c0df40b98c821e4c42080bb1002031405c87db10520d1c5f0875900a2304c4c48652817320543208793018a02ec400884110520a8406781210252165431784f7017104a61a38a570a7104864518ceb0c59033e18a84ab0cb2228a062c8290c821e4c420884701221f6c05d8801001a0d1c3ac80c5019e120400080d5832a0f3a067c841108e02ec40083471025031624585b7086a073c42e40bb817614f2061c19b000102ee320879310820c54414800d0eb20a8400080bb108e195c2ce85eb013a030c240826d173a0ab40e1833f01961c2c03e8aac81870fdc2ce800d0eb2206c1e781fd0a5e2eec0b68b7714cd02ee34680bb0c5e18b42ca848d0cb217ac611845f032a0fdc0a1847b0a0502ee24f88190cb2121205cc0b50dfe19043c9849502ba308c38586b1090a0b4c06884fb038605aa05ac49b0e39026e18a82e5115e1dea04ac5830349023611885f50bd5021619f8a7b051501ee1d286f880cf0c7c1f5402f85e20bcc12681370266029c31182a900f609da000c0010ed5008612081e8800300bc000802100ae1d7c3ba825b0c122c342ce8bfd17de187417d84870d7a1b9c1f38b2d0b862a6c1a385e5016a1022010c02f0ebe00043ba8777010a1d84006873b00ce1dc42ce8021177624d424589f903fa318c22985f105c60e9c216875b0dda0e9467c85e680cf00bc276875e80431ddc0428761001a1cec017875f00ce0b8c3ad82a100420c4c00087750b3a179c2df80950582107c67c808d0ba21c3c04d84ad02521a143b6409b8b7202a418e82d9029a0e9204ac0010eea0a842ce85e70b7e17ac1c08add00420c4c1568667091e1b942d58409013602a42dc4067805e02143b0875f0a161dc403384610eb5019e006873b005e1d7c00087750b3a02543b2845f00420c4c1508add0702179c2df809b018616e40c68067024d026e0008775004212b409485510ed90216017802106261d7c000877511760934042848b03d600bc3af82df05c21d6c39d802f0ebe00043ba84ed04be0a343b840858612194440b8647010a288204aca5f12c9020611a806b0f0a195437e402f944600043ba8081005e1ddc02b81150ec2068411b818b0be61db426680fd08b614141938120810300043ba802f0eee1824586802109160bf44dc8bef13f2036c2ec8599048a02043ad86ed1886038c1628af9019d0206000802f0eee015c3b084db04821cdc511402f944602043b080950eb600043ba8021075a067439182410d320e3c017409581021d84010831300021dd4184801b057202540fe80db135a0b2407180b9013610743068bbb0bf226ac0d88227052e178c1578236817316845b883fd02da17ac14b8236813702043b080010eea00841898309012a036c0fe8245188600043ba8021062602043b08309012a07f406d80810ec2038c000877500420c4c1848095020a0f9c1d386a10cde026c256864b071e1c8c11b829715f1026e24584e7079a05b40be8237029617ca04ac1a10ca208dc3238085899e17ca00dc0db159e057c5cb801b04890206000877517ca00043ba82f901b62b3c5cb815f048a1f9c35382b91782111c3de402f849a1052000c021005e0002020cb330a0100be18982670eee062c3b64001810a1d7c017804101c21cec0e68a9f01b6038c01080950eda026c3bb8081017235641af87650aa2026422f84ad000102e61028a2a813308543614081810a1d7c017804101c21cec04d877701b6073415c80e30102193c0ed876105423314216850117310256042875f005e0104070873b039a087c010809901021ea404a87650bfe109c214837308ba04e40de80e70b1e294c0ae871d07a20ebc030834a813302143af802f0082038439d81cd140a14a410f80210132025405c8765068e259431484348173116c04c861506e60efc22680e9098e265c100862b0c5a0f541a2409581c21cec0e682b900421ea43b2845d10d60efa042c02f043e1854042862d0c5631d40b284a508ee0bdc13182d2810b00bc0208021010202141bd80950ec2196400682a106261cec15280b90eda106c16981c3153e089c6ac820709f102e632a86ff035a0dac128847c812b020401780410c9e1ddc5f0873b096608141108177156a0a8c2038bbd15a6009437d85ea810b020401780410a52087c01087650aea0d1c2008389070601441b4873b010a2f843b04085862a311432c85bf062610c42ff8d2c8103194c32686e10ec101063b88041005e087c010877703161db421d876504061d8435784d502a6080c1a783f112da016c15183ff0b8626d202dca45149e197a020c771004200f40178633062602f429d8853073a19342408761198a13b43af82b9085a01043b2821d1742129a020c2a1188a12ac2c18579012a1c32017c0210eb600bc1f18770805f00bc006875b0e761fac3af83ef0eb600bc006873b0fd61d7c071802104061ddc38180850082294c22180c50626149402d86cb0c7e284415884f300f60de407482730e2617fc17780d480b71d6c017800d0e761fac3af80e30042080c3bb8703010a0314326831305e6058c017800d0eb61cec3f5875f0042080c3bb87030082294c1e08313018a) (ReplayFast.packedGroup 6 0x342458203098a210c072406780be0c5c0008007001a0be43a0809d0e4e335c2458cc50c2a0fdc27089c501220f84396801d00fa33d40a080a70262016467d84a305620f5c66780390802070c61d405f826a001e02f8d4b000d017e00387b90002017c04e85cf06fa302c33d871a80bf024c02f8573062a209c5c8824b172e2eb45ad80668127053400380930122063c00381610ee505360a6800680bf001c0a68179000e024c048805f031607d40f0871b0d1e11942b187dc8317087423182990315017e04980910626001c01e887300be1e1c1508179043a07642df85e70b2a118c25381e1006d076618983ef0141017e02f81ed03b21f720f6c00702f208741b3829880bf001c02f817883b3024c0488313000e05e401e843d0c0210ac0ec41958b2a084a0bcc0930122001c0bc8195031f063c4134195832a1e1c0038161128506563fa80070126024418981950fea001c12c8179007a0fec1b383e30ba61aa4413859508d205845cb844f0c4905e63fa809301220c4c00381790f0e10040cac3670aba02142e94179862a1fd463e81950a1205e40498091000e00041be87030fb906560f6800682f30f0400382a1032a05e40f6c51717ca23da0cac007007a024c04883130a5208040738369080231142558403050215e436286dd0ba105e6003803d062a089c0e185090b5a2e1c2a3405f8b621192003c823062a001c3a6805f0f0e00040bc88271022145c2848195088218420bcc78705421d34049809107c2027438d85af00fa06ec3938ccd02f106ee12688f282f31f743818ce70b89017e41180070e9a05e40dd850f0002027438d805f03ce01f467a80391712066a0bcc0070e9a06ec003874d02f21494000871b00fa017c0f38cf50072066c1ec836083b3149438d41bb8126090c048417981260244000852507c21c6c03e81e702c633d41ad8727033a05040988634800f001c41381790126069e04881a7000105e641381790636296c18e80010f0e0a5c04e81bb0e3601f40f3826f0dae202431a41bb8d0204bc3fc400790460a5430a81ed0a2e0c5428487b9000e0bc40008c4f0c6a1274401400783da1ee404980910d960c3c18880a90002200c04e819900ee120424b849d000e187431a871b0be2067400e84510f0d058617c814d9a961ee2049c0930c2a18cc18a8657029a145a067c6110001024e000882703e2033c3c3849f0376024c04186d70d6a0aa407884c08127209c0f8831503b2098c04e80cf0f0e18d4049848d02c1098e404831883e3209c3198315000219641b241d9904e033c3c381f103760a5c13186d70f161f720ddc1d903ce06ec000812f05ee093413080f10289098e246862e83e32534413416185e20bdc0b082a900021ab409781ba819f209c18a8263065e0a8414580cf0bd617a42ca85bf0abe18bc3c181df84a61c02067c0cf1046219c13182a1051609ec579828d038607c40ef8a71045a06ec02580cb06a6102454a8536851b0b4c131427b8b3e17ac52b827a8517098c1978633062a196213dc3c3078e14e2131c7b9019e18cc0008823039a219c413831505422d844ce8af306ca012c32c894d1332202a067c633104e0c5406741ed83da0be42b041ed83da0be42f8894483db0be413d80d7001a0b2c06e82630c1a07b4312844f079202920f6c1c9039a07b2131c27b0c42187c2d1852d08da113a12bc4cb0121066e15486ac80df122c4f08b97049601bc0148aca811b1d4c2008315011a1e340cd84e509d6053c12b83090122046c2b88153125612d452283411a99095e20084eb09ca053c3c683150cbe10040a9829b171e0244189872a83371d4c240848b000220fc04e819303360c043408c4f0e223334647419b8c0e0c14166408d88020c5410f819b0906122424589a5107e1efc12b80910ae202ec2bf808c8337090417284eb02da0cb430380650fd631cc3df41038152181c0818000822f00040cd8116842b0c54304821484bf0bbc12dc1410001090e1f0800084630524000414382860002112c1bd0b25088608d8830842b105c00041ef893200020f5c083000107a61cb800083bb04c4000404d86ba01320eac74b0fb10716077881e822f0c5408a8117046d04d62228134837f116c281407f82860504239807f094506963d78ca30fb1067615481e704dd062e2d887dc82d71e443c687870a961e020b2c10b0ef9058e0f386b4829b080c66a8826826f1df400687868253046c3c441078c5a1254488862a81770f4c1128b84816b121405a83b70c5902e60e28205160a265a048c129017202ec048865881ab1c240fb85d1149902ee08380d5108d02e60838847090a000408388470a76206442086310b2a110c611846901761e4c05c87c5039a20a407180db153e2b7423a8b9a820f02e43e280bb0f2615a408340bb826e211c05d882901721f142b483ad0ee61f6a09cc35d0ab502ee05d8120826f02ec06ac001125e0352099c09d0001020622e8267010102ee09b88470266210405d8000826704dc423800102721964099414b81c6036c39a81c9046619bc0a58935012a0b245ad81f68297165c2cf854f02cd04e60008829029620041a38989008604e20a5c00100d604e60c982e5017231cc3e241378c2a136c09b80090fb504de05c87c50ad22eb418f8c9f16b62e5c1258c30826b122c2fb85a10b32))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae45a6822905f606bc55d862083af088c151820503ad0c3603e871084c304bc12d425f8f3e04ac05341e3832e029a0cac1950619066e0cd81e284371bfc099871105a61ce4150812f05e60bdc130821b04bd0c460ce81de861f18ac3168c75091a07bc647403383ba04bc647871104a600ca186c12b05e50c2603b80a6845f082c42b86f506da21442a9422584ae07b2101c00d01990636028898881cf052c0ce822501cd01d603a83dd07a22ee413b40f980fa08c2035c7910ffe20fc2b7803d031a141c418822f00d6209c07c845f00421f64101814b024214741b48b1d023d03e62b780f8845f00f43c887ff0ade141c4188757104e03bc4ee8369013e15ac0a5418d907e1e443ff8201061a20c4184830f042e080403585550f86265c0748311031a08ba188c0030fb2064c1728124861f085c100830f00d6117c2aa80030f861f6417287231112265a187c20106131d5c077830903a90c3641f8081061e0752184c997061904e6214843d0675020609c8080845f0ae411740f9807a141c418806b115a000c184811b0fb2052c17287230f8215b438f80f90a310c3e1f7830d92ea1f0a185c12f05e50c2601e82170a0e20c408d814b02d21592180c1930c360b942c642f980ee01f4303863b0efe04bc3cf42ef80ee181a085c10b0ef90b8e03f8890859b1ffc41f8b45104d07c612b814903e10b1642a87908317063c0c580a6814b1f541a3859d028232445968533074e1c9436082fb01490aee03b8000820f1f644598106856f01dc118410b82162a42157c0e101990ab6000825d05e9042e066810b0242006c152c7d9049204360a18231025e04cc03e87628217033406d80e30216043433786d31782070c0e687d5087202f401e84630902151c3e4833f080225a44f8401f8052007c4c4429d825e1d8a146c07d0071051610881448517053c055427b825e1ac213cc2cb01c60aec361412780c2049a131ca330f5d04660c1811880d301a420880770191058e095812f03ba0aa40ae876300c601f40b180a703321044064424b83d609da08cc1f1023207b20a2c1ef14d500060a28000828f051c0004189831200020ccc1990001092624f8000848712740004213892e00020c2c1850001061e0c3800080ef01dc000407d80fa00020cbc197000106460c880008327064c000421189420002096c12d000104ae0958000827704ec000412f825e0002107c6330cb1083631985da8123192c04841f18c8602420f6c6470121076632280908377192404841b1899e02420d4c651012106761c6809083370c3c0484195862202420c7c30d0121062e185809083071344048417989a602420b4c38f012105861848090829b193c048414b862602420a4c6050121016e02d81828283123c229413594ee1bda098c41d02d103ee02c894281ef016412440f184ce1952003c203000d033600387ce817f01645e0409d886e0dd2049c2cb0c4a070c0ca408f81e2000203fc00d000d0166161805900fe020e003800d000611e203fc05900020b0c08288670122024c001849e80f71934048405980020be4161807b00b2020c047809d00fe18e204ec09d025e04ac3bf80a700fa09340ce408f80ee01942e5819105620504064813107a22b92041c2c3199e0be415080590002023c3c58ae50106086c0a4408f85860be402c800100ff000c1cb40598002027417c83b3077a19ec3bf807d04a601ec358812b033a01fc0c8805905860c541738c7280ff01ec1808105011d01ee17c874a80cf02fc15b400380ce017c001800701b6038c15c800d00f6139c1e684e5085a28ac508807f185e1a540ba80f70422248c2a8407f841a083c0fb8697019901ee003813500020c5424084330296053202fc05f000e00343ab800300ce000418a80570a12024404e83e100f606ec3bf872700fa01fc67a814902620a2405384810946016427283d107ae10043ff845d0895000e00380670002017c0068315095a000c3ab80570a12024403dc09d07c2180c0dd877f0d960c44393807d00b2050463982ef033a0b9a001c00700ce04d402f800300f5024e0dd809280f7001c1e9813500020c5407d814d09023314617807b071505360dd814c81f70f4c0a5807b0a2a10cc662407b8b0603ea001c2bb000e18cc51581a903620f4c106807b0bf205e41d185810afa000c0b089350bca07dc26e84010d92343203dc41d083610bc2628cc500f505e6237861307420f9c2448cc482c30aec002800302962a7c0ed8a05069a33142fc846f07d5053621c83770127172c049406780ce000209ac2030121019e0338007001a1d044338091013a0f843964093814e1b2c44c408f90ce1b2c048406780be1f0c003800d0e8201f467a8867012206ec3938cd7197e123438185c50336070c143877a80bf1854003800d00be0be40008741013a024c396807d011e33d40fe806719222eec19f80570b3a02443df865d0376016405340938e8200046b483e10f762544048408f80be0be4003848b08a61efc000800d0e8219fc3d983f9062e1684255406780be0004003800d05f21d0404e848b074e1a4c09a872d00fa33d4033807d198a19ac1d284eb063a330c1fb8297012206ec3938cfb014d019e02f82f9000e122c1d3869307ca1bc433a808f04f22ddc033809309c904d63a08001019635a407287ba8127) (ReplayFast.packedGroup 6 0xb440b98ad08133165452b8534801f009401c80670b76052c04c862f03de0844188800e82cf0d1c4438b45188a26244928049038e059a04cc5bb0b2a110c246800f0b661bfc1dc400f801e005c0d640678016000c052400b8e8600e40528025001603342dd86ff05a61d8c0e185df153e019c2ca862f04f60512033c0cb12ca2b7429c87c9069a0d4407880990fa1002e06687af01c607343d4861504c60ae406d8a0503b610d41a6800b0b2a14ac2fc857d0c5e019c0a24163828a03460ab81d680cf1f24068803f033a164c3e88247013208140da400b8f5e038c06d800b143500e601c820300cd051e0ee8146807300e40b181570e79058e01c816302ae07520b1c067004a03340b180a482af0644125406782ca029201cc025014a055c066806702d61e443f4873d091609740e18b430336092c099833f032a31ec03b803904b604bc382406782ca03340b1819b049604cc03b807504b608c4033812f03ba128c1ab83d711d600e20b1c2a10916152c2ce8141114a27e45dd8cc50bce21a41f286770af60a040ba8a5a82af029409fc05f02c904f60d481b109e21532092c1a90249041e0a4822481f7090405ac0c30665029605a80a481db030c0d4814b02c20ccc2f981b103d902d60d481610336205c19980b501d9012e0b0804a815f06a40b0813e814b069c01280af014a033407d810700f61fac3e141078fd6041a07dc00d023e087c2ce80fb0e7e092c0cc82b100d104de2ce81d2820f167410f810701f61ecc093c121032a066c15480a700ee10444f241078b3a01640e940a5814a041a07dc34716863244247818e814b033405780a50f92164406686150f5e06940b18a070242050a07bc48d154d02be07b80af026e1cf207bc0af004a03dc07d80cc823f11e43ab40fb849601dc0cc8231001a11e40ea859d090203ec1bd825081f72d143a340f7834e1f640578743004a0abc066859d01ee12040eb81890332049a07bc13d0c4902be07b80af034e1e42057c0cd01f603dc08381a70f8600940ab837b08be295c05740d1807e0dcc07340af8542048408280af0b2a08a411681e90086050c08f80d111d60b4a114c287062102be1508539069a0d4411685eb015e1ba20abc2a1004a04842ba87ff02ae073c0e381d7037f1ffc0128347090207a4166857702cf167c0b34157868e2a1c113853702962814100850d086a027c1f9848106ea0fdc12b81be81f703dc07d810681ef03340ab802501ee1fa4090822914ae0976125853500ee17b4449823084531854667877b03a71b640e481d10c4a187c247860b0e91063e1a385390a662cb401385130e4a0fa435281d281ef00940ab8121031e117c07b8a5704510946150859d0bd6179c5ce88a50c3a0d342f8860d19f20f94371870708121744057829e84531674150826d090208c42f5807707ee140c0d881278336029a07bc12102ae063c012815701ee048466e845f004a055c07b81210426090c53682e7024e04cc13d872c831f00940c78a57045209b2125c19b032a029a0c7c0250b3a03dc3d9834704522d0a0abc77d02ae048406680250b3a063c31282298902075e118819b032a0c220c7c59d0f5e048409e8481046201f452b848f090e167456e8381153e1b0c06585bb0ec504f65ce861d114a0d34306813c82af1df40908025039a185436c826d090204d2092c2410e31043e06181a9031d009609280248067077409584a3014e093427740258faa043c4118157006620fc01282150f7d01d603b823104b6077409784a309de01d40eb421b83260cb42f9812b05ea097412d41d784a20d5a0abc8230faa00cc41f80250f7e045401287bf02c20a3c31d819302ad063e19a8331031e17ca087c12510461f54061810f006620fc01287bf0367045411b85f3064a06be09582ac821f04940874157828608c4097830c824b009403d87be821f1f5406188230faa1b6c019883f004a1efc087833305660aac12f410f864208da05ac1b10be501ee02c8772806700cc3ea8025000600cc3ea800700f602d2046c5890b0e13f2019c0250f7e2fb404680250f7e0ae441180e301b60b2c08781330065043e01281b30f7d00ce01287bf1046036c0718a2b00660814134408d904600943df80e10119040e221824a811b043c04681ef0c5d02361878653004a1efc30a814d02361d4c4118193105a0c540ae82ff0d761b3c019878d05ca186c0818607011a284403287fb01d211740924033821e0c3c329814d02361d4c4118193105a24ac1b881570ff61174078871100fa049c118825b064e0844019415798de0232087c30f0ea6064c313848d0886323c069c1dd05760004303826505e9017602e8038804b16ec16786ff0e22086c3ea8025107e04bc187832305e501160c6840112da0d042728177174a016a012c0250ea6086c5f087d4804b0094022821b0faa0584069402581a6086c3ea816104361f5416782df0f1a182407f8aa1069e15c40568b95048a2ef41118ab5040a0092075c3eb0d8603ac5de40ed83760bc40f683f50295034e179812f0b761164169404b833606542f980a7032e0cca022c82304361f5416782df0f1a0b0c3048b0d01da054c06c80df02a201140eb810e808b012c02280d282a32ae40a8815705ba15c425e8109840a1b0a076c0ed01d6054c30480df0212075c1c58015050a)) (q (ReplayFast.packedGroup 6 0x1824012859d128a0bf4091851701ba022201fc0170a2e1ee40678329059d00ee0c381970be6181c053824d014a09ca00fc0170e9a007c012800f00160c5400b819300ce046c3dc8a330f0e2194172861b054e08041bd8607007601dc06082b4803f003c00580170e9a064c08d881f00ce1ee400f878705ca186c2b8834f1456080401f87f50136010c639409b801e1004012838713120dc41a185a480cf005c5f0874c803f005c007800b00ce046c40f874d01361fd400f819a8137064c00b80f10266026438d818500fa1234129825b0c5617bc1784067802e1d340338017001e002c3c381230011019e00b8827001e002c00b80670246145a033c025039a002c304800f004a16740a98a9f015a318453989c480ab0bfc35d80398f6e199a00bc00b001e08340038055002e026c01c8527059e019c6778323061500e6098801701361dec12080d900fa079c01c810314da07bc0a340d98266036439640178136005c106879101c2149c3e1405580aa1f6206cc12f0f3e01dc123409b80160094007801701be0d3c07f84b301b2081400780250a02199c37d8c60802f002c0038131026e005c3be89170951005e09b8131002e1cf42938740802f04dc09881930016003c08d8109013604bc0a1821103de09ec00b409b8136064c00782cf0ef61eec120861b038e0c14303807d03ce1fb42de872102060e4c2094055841e01520e3c13317c21cb209bc109026204dc01281c7039e210c6974137804a281409b8435133614e209bc00b004a003c0a9834f153e0d3421983a707e20e9453386ed0ce213aa098c137058e0b2406d800b004a003c1a7823302621bec288860f106e2cb209bc0e301b6003c0058025069e2a7c10680070e6a0d341d384ff04f10426106800b000e1f643ab8193026e0834007800b0246001c3ec80090f22064c01281cd153e0422124c0a917ad091e0cb825a841b002c304800f17de00920d7c1af0be5017630389c508222012007c00f019a030c005805d104e0a5411c81bf8902033a04cc231028601f4407405d844a0332007c00b037e003c090805d0016001c152400f8132002c02e84a9043e001c007405d80ba002c0dfc609004a026466c80070b3a251411c8add090e08340df422980fa1cb20dfc1bf18c908362198b9a837f002c01286b3163e0f9a02ec0250132002c003805d039a2a7c01281cd0016286c0a982b901b6038c17f86bb0d7a199c35985130cc90176061805d044a04de3e182f905c2096c09782d480bb030c04c821f00ba1f0c17586530db5017608f8225004a026406f82f9041a2b7409b848103d2084c0df8b4304a6057413d833f0d120eec475805c841b0be42ca813703d2094c13d88eb04e904de061810d85f208c204cc025041a002c00380990f5e043409b81150c2a08a409a410d8016001c04c87d9049208a4086423581c21eba114c00b041a001c04c87af02b3048407084a88133002c04c80c3041a001c012859d047212040ac877b040708dc0d5c2b30be604ac30382ac82b3009404c859d001608e424784870c1225140618007075a06aa04cc0c304061e44124815901a60262101c00b041a001c1148301040508a6106811f0b36092407080c30f8605640698ade841b002c10680070b221df2106c00b000e0b0c1068609004a25142ce8239090e123c0d5c2fb004a002c35d86bd0d4e0f9c2888a9f165a170c2c2802b03550836106822584921f92106c5270f21082617282410c36181c2358a2a840706843bd87c3116e09520f1c00b004a143c2e3884d0fad076e2028388805b0a8c01641d7828608c4097807d0bad074e118814300fa0a720dac121026906161088184835b029c12682f4807f08d42838523007e0a4c106408d89fa023428382910419069e15c80dd08a10426005811b106200943d480e301b628140ed87ff069e10d422e834d021220820a6c1610c7503de0b8817709c603da052c13b05e9002e00580a5029a092c159819700e90536005804b829a012a0cdca2b13c628420ccc0e10ead06460c987c305ca186c0c5806518e5063e3ab80e1104d01060c58a2b142202a4020418583de1f720bac18703c505ce0b0832c82d704cc0b3c03902c709ec1dd403980fa079c2e2400b8072002c0528591000504b60a5842703060dcc22b4053830a04b40a14039819a002c01c80e10b221eba01cc0a5004a00e400587430fd6014c3d74141966612dc490413181c6036c16581c904661b0c37d84890261014e3a1821f01c6014c3e4813302821d8c03e81e706b617145358145028d050613d816282630d345a14053868e1ea406d81311312072411989bf0df619cc02940398072080c05281410eae002c01c87eb00bd055e0ab80750495050601c80a5001600942ce80cd091605044fc8bbb114a33142f883e5049610b4158807502ce0e2a01cc0390fb101b613b827100ee01f40dc806c81ef14c42f54039814a03342458025135a16745a5400b80161df405280250072000c07b862f03de0844553827b19dd059e0b68b7681ef165404c84df029616cc6774099888603da033c62b11fe18b2005c00b0406002c00780cc80ab18b431581ef1221003e08282ed01c235b2005c0cd00ce1adc033803900160094052800f0a1e0264317848102ce295c662850f06720a84113822d0412015433a867307da) (ReplayFast.packedGroup 6 0x6fc4b684e5029e150c0354025880201445278b15004a00fa02ac023002e00c410e87870296011402a874d010e058409982f308ee04bc25181c90e35021e0c9814304620a240f58077031601bc0ce81690fba014e02980a680df052c0484055903e0ae401e80dd038a27f45de8201013e0da42fe884f07a6108c2804045826608ca018c7c30f721dec2458315006207f43dd8969028200a402287b308420d041f282450dda1c1c35389b50ba2022c59881670cd901163dc848b12d20dec03787b90ef6122c1bd8045005205040fe80550b7e021c05980d5095e1b2418385a10211021e045820705360bec2bd86790d7d01563dc877b06f6011410e8141029600f404b80a106d201544e38d1316e20f9c34880e4808b0e7c15f890880631ee43bd848b062a10dc01887b312da10040fe84e5029e0114082806b80b60dc436986cf0d460354045817c80b72554637804900b605f4103858b0d3901563bd8201015604cc10c40458f661dec3dc818d05421d041bf8025008900c60a682328047005c0118031011201ac02a80868113052c0b4825480d71f0c3dd848b12d20cfc1404031806201ac039808783220662039c48b075a05b40c980e112da1d1a035c259043e00f41bd84fd02d2007c02ac175075900c614c814b0f8600c414e87b2806308ac100828f0b2a09cc4fc812d0be22852011c7b90572005c0118259029600f401887f506ea099404b85950b7e0702018c81f004226143a640238572052c14785950206051c3ee818300461fd420085e50b7e05840484023845626bc0964017802e083c01140178046005c05e862b03e6068c1368327059d005e01180bd0046005c0828293062a00f408d80310252054c1a7862f09020fc402a87f70506056c02d833f009e0a8c57680d680ab120412e8247038607bc4f4857714ce1362018c293011201ac03983150c2a00c40e180db1782038c02a81f503c2099c07e8704806318ac317803d01ae00d41eb836304da00c4193832b013617ca039c7b30ef6054c133811b007a0a1424083f102b60cfc06b81cf03ea03f439640178046022400b807301c2021a00bc0230526022413381b708ce005c0db8267015a07840fa80e10e8a03f6214816e815b00f406b833f006a09b413a80e1052e06f40888746802f1d043d982a10ef606341a780ff06d2054c1a483410c5e27d400b82110aee29b2044c7b9017a046c03c8315011201ac3fa840101760a4c3c381530c5e12044b684e5096218540c2805b0aee013c63087e3050d022608d8079062a1d3407f862f09020a4c3c381b702a61fd44b6817700b5008e01180cd0112015c3ec4089815a033430489f90b2a022402b8164815b033402f87d902ca18244fc8595051d026e07e811c81130794129406b80d606da011c043035a0a940cf8139086e06b411080230f861ffc132879103260be4091834f0176054c04483c101362b844da84910af20a1a04dc2490c0d02262518ae501f200040ae812f0775008e1328609011208543fa878705fa02b405d840102a6026c011408984ca0c541a78088827306b409c82a58b2a040c0a3829f0472122c3ee4139844204e4132c299048209941484221851e06da0d6c2a5033f01cc03c8215044102263dc87c30f661dec5928609035a0bec35d86b90d821b3c1b88c6f033e148404483a6854b109c133816e835b1ee451687c281a707740698187832e061c30381ac811b00f412c8299011a078a150c7410f66293c3bd4265806a09da09cc2eb024604e20dbc267007a08741b981b7048d083e107826484ab085c12a429f8206051c572429d8802021612c803d010906363bd8741031a1eca042c253010a04da09cc03b0db5002e3e3800a810304e4005406b8102002a00fc01f00d50316062800a809b0134005406f803e01ba049c09300150216042800a83eb07d4005429986ce002a010c02100150a5600f83b4818f031c00540bd817a002a0f9c1f300150a4e1f1800a8523103c005428f8dbe002a143c01f0afd07860f0800a850b10e400542818aba002a139c731001509b6394800a82df05bc00541fb803e07ea134cd4b0015068e0d1800a84cb14ec00542638e2a002a12fc43d001509763d2800a84b3096400542558aca002a129c5d3001500f601e800a84a3129c005424788c6002a10ec21d001508ce23f800a84570f1400542238532002a106cb690015079e5a9800a83c7290c00541d18722002a0e7c6630015073631e800a8393196c00541c7803e1a1a0d3c01f0a35059e00f8946828f16a400541378a8a002a098c35d0015042600f8354820716c400540f18a7e002a075c5410015035e2a3800a819f152400540c18a3e002a052c3590015028e2b7800a8137170c2cc85e4808713b4005403f86e2291436781770de613a2012c207053608aa00fc5290015005e1f580eb040a088a007c0490709002e00b80cd0086185400f8017001e002c012809b007e073405c81a701462c5c377869b069e124a01fc043002e1ee4099803f030a09ec37f871a8137005c3c385270f72026c2ca8043002e04cc05281670309029631780428137002c00f800f0086185418a809b01fe078c01281d10392025406b86610d5630e204dc025173e14d406e82ff01ae144c56240898b9a2a82021c043003d019e15b86068087005c413800f0016))) (q (q (ReplayFast.packedGroup 6 0x6c1758005062a045401b801f0076040c0a380e110c50016000801500360bac3bd820b003200140e1822712560a5c0b94019832e00ec3038273145e034a002c6db003209cc00284a307be09dc09182b30495007e069803b0009006e1208299003a000405180310bf600340ee801a802b09a400087b9002e1e1c05182410532007400a84a308ee006e17b879f03721f2a00ac01d002a17ec00d800c803b0a64051810300a9006e0ee80d305e600ec03340179466000200ac2990146088c09b80eb014a034c3ee400d818205fa003c1f50519001636d81ab065a181c03b85ef0575000600b80c50086005c000800d000a001c03d87d8800f001c06680150242044c08581a50269005606688330035001e066877d199e0162002c005000d003600280170f72001c01a812119ba084c1218273062229b2003c01701d900160008017000a033401f8007021606940ac8134800b005c002800d022e00f2007c27b018d0036002801701860c540068001104e1e1c3fa8609001e00742b8801f020a054c15c8a2b1422081407a80150049007e02481cb045a00a41c485e115410076304881f08b6007400f40158c12071c33385f90196109400a81fb07d6013c0ed40258cfa1a7c0fb8181009e1014151802d016e1684038401f820a066a00ec267003a274c2148133067500562d082390266120407c871a801f1e1c06182eb0e9a037405c8015003d001600680010f861ecc3bd87b9062a001400782fb0d7a1edc01380250cd203cc16c40278c122c341a48c910ae20f9a007c609161a187c5cb8acf07560e9c00787b70cde069c36a400f869201241c480270bc608b2002c60900660bec35d86cf06e2003c01c80050daa2c440e340338c122c340a9861f172e2b3c12283a70d9e0dc431b800f0bba0e1c02789c5074a055416c82c102a1009615f82c10cd1003e1a4800e801b000400b837b001a033401f80070fb2042c0d28609008a1f4401981b50951008e109824314d900360008017001a0094011803d81860be408681e904c60984063402381860c540118037822a080a011c023006e084c12187dd03be16fc55040378046030c01b82468047040c0a380230fb900de0f08098804b1f0c304877b0f720c541bd80450f762c3401282fb0d761af436086cf06de2de425d84bf074e1ccc2cc85c30bcd00963dc8609161a117c061821d06f600f449889d5159e2e5c2ca8481048a0174367836f16f2277425680e90a06102c12380f103c200dc097889f0c45003600b800105d600340128827023e1e4415c831506f601144848294804b030c18a86db008a06cc3a68bbf103d007e19685f3035e04ac10982430c6a0bd2006c37b0f721f0c3a08609006601143dd4001802e0034012801f0082022404782590532000402d821303d20a7c188400180ae0224047807b0001016e01e80f903c5000600080cc80b30ae405f815f172e009c406874880af0224047814b0f660a640ca824b055201dc4f283f70109010600f8025001a005c066803503aa022404782590a4a010402c800080830ae406680e10e86075c2408092806b0b6c3d74025801a005c00f80250242033402b87d90f5e00060d28000804b007c066800d04b2005c17181d505d21ebc0d282990002062404782170479000611b82a90256000401a826b0521007e00b800d003d00563038a110c6e02a42c18014803f030c18a824104ca040c0a3802304e6009414f400d802e010400f8127019a04cc02d800d03aa0224047837b055e1d0c0f3874f159e038c0eb815f172e12041f489690d8a042202dc14b007a095c1b9808108a9003606687af001a049c3a040538352090407d80690315010600b801f000e069402081210a4a074a020c0cd06f600f417184a903aa182401987d104be0234147403f819a015c3d7401f802e0dec00f4033883603bc4ee836f0d9a037c67b839e803f030c18a821f051e09040818147003e008c1398025846e1f72011c21301a500660ee82f305de096a00bc0430032005c01980030f5e0a4c01187c908021df401e80bd050a12040a2896d09ca039c1e9809d0049008e066821d00461f4405e828515060942019c0190006033401e87d902ca096414c80308033010c00c4031826e03ac19f85950916277c4fc4019802e012c00c4023817a06da00cc023002e00c401f879100321ffc2008827029601bc06d896d09ca05b425680e10eae038c02082f9043607b412d8231064e01d40194025804a01ac02d83a906e21b44262401980621e444138019106203843ab821d00de036c4b480290082014c09982f308ee04bc25181c90efd01be41380e10eae120404340538326050c118828903d601dc0c5806f033a05a40298ae4810f064c0b081af02ad006610e803d046613f411581e1033a08044cb80e9025a0a7c00c8055814a033a01fc017004600c418a803f0916045406d808b012e038c070804100aa0c5408a80870e8d025e18a811509161e040b0805592da05b402a408b8916036c18a8115043a022c07180e10082025c043803d0e9e04cc4b4833f06161d140fa8136812f0ae4500822a81170c5408a8161067a021e0c98055835e08da01fc017004600c418a814b0f0e01543fa8401007e2efc3a68193037e25b42728303095a058404885bf136a0a6c26b403f88020c54012874d0326) (ReplayFast.packedGroup 5 0x30dc06e80b90ed1002e0028017012e1e1a003c00700161d5c00280730e99002e20082410532087c00283150016062c054819700ee09dc2ca81030bd609fc00f84130bea03240b881551135002e10f8315001616542558095003e0f4c00a85f4803f10045c280f709c9002e31d8241053209dc017807d00160cdc06b4007800a1ffc0028315000e00dc3fa400d8002002400287b30802003400d877b171e082c08283150326337424084eb0516139200dc00104820a6417281930c36062c0328077047606e4137400d800200143d984010e82011c3dd800d0ef606345c780510416256c0ff8b1500560b5a006c0010012052414c8241001a006c13981470231006e000827704e201dc1fa818b03b10036000800902920014009800d04e6109c0c1846708990036000824105320524002806d04ee09c4191807703d60fd4048818302f2093c53640098012006c0068105062a02f41428481003e00042e3840117b617a427584b90162112432f401f80020014495878104820a641048271049a1c8a006c00100120a14240800d0036171c18a801f080225b42f480b10042000200fc00511f5006e00085c7000a1ecc20085e9050a12045ed84eb097202c40008315125617d413e85b4801300042e381230036007c00482c4803f003400e801b062a064c01b401d8002171c55087c28037000400683150b8e007400d84010bd2007c010c92b017611242fa401f816223b40cc401d8002171c0bd87c30e8218245868b3d03fa03fc591401b800a08543ff400d801a1ee4180801a801b0004002846703f201e2003c29902ea061c09d86b4800b00141128007000a012c0828005062a008414280010b8e120405e821103de003420c8b8f09d613942f4814f09ad003655380c1009a04cc0b14007808600140258001000e003400d80e112561cf200dc00112561e1a003c007001b028c00281cd050a00742fd81ef0019001e000892b0ef500160038be1000a1f0c00380210033005c3c8400580020014003801f01860c5442a85bf0032006c01b81a9018633740b080268037006c0004027827a06ea00fc0c3062a0084012877a800f010c003401992560002003c007000a0064000801f0f21006617c8018800f00140038001043e007e175892b021d001e0028007003d009601b8786800f030c18a80370f0e001c000401f800a00043bd800781862ffc0294005800a2f8400080050042001c3e18a330f21001e0c9801f062a00dc06c813100c2001a00fc00100421e1c00dca330f710056054824a800b010c00a80050b361d5a00cc0010146090414c85d50d6a040411f87cb00c61cbc3bf4005802a)) (q (ReplayFast.packedGroup 3 0x340d0800903520014009800b002e004400c82570292116c22683db0bfe109c0bf820d0b0e07c200cc005009600043ff879115fe20c200bc00700120064006400b800e0034004801702c2006c00081a9016a17cc0d881bb0b7e21540054017800206a400287b300321dec1058161020e005c3dd401985ca049200bc98100010056008820c801b001c06180af001300044958007001a089400e800906021e42006c007001a0894004818e801b001c112801c8013182450c8000800f00240258009001a001c00d8019002e002e0c983150049001e0068009000e002c0008a330e79002e000800700160b143c885c90416) (q (ReplayFast.packedGroup 2 0x2f414281450422030400a80050efa0dec11780008023001400680bd0c5e05ac0a2400d800a001c0d280d1000200145ff87d88017001409f4009800a0332003c043000a001c041805f00fe047c066803503ce036c5678b9702be091413c80e30e920af44064007800a03343a18043046a00160218001000e) (ReplayFast.packedGroup 1 0x10c000807b000e0004001812119ba008c13d80c7026608a41314001801a0314008800b000200240028285090205144b4833f001e0742000c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h3 h10 h14 h22 h27 h28 h31 h33 h44 h52 h56 h58 h60 h64 h89 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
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
  have u74 := (R u10 Z440 10)
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4113,(R u1 Z5 1),(R u1 Z5 1)⟩,Z917,(R u56 Z2028 56),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨Z292,(R u7 Z1148 7),Z2329,Z3384⟩,⟨(R Z544 u91 91),(R (R (R Z1525 u14 14) u22 22) u29 29),Z2482,Z3810⟩,⟨(R Z781 u14 14),Z1831,(R u37 Z2714 37),Z3987⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4133 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,(R u57 Z2076 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z328 71),(R u56 Z1200 56),Z2375,Z3472⟩,⟨(R Z595 u74 74),Z1637,(R u121 Z2523 121),Z3904⟩,⟨Z803,(R u37 Z1873 37),(R u56 Z2767 56),(R (R Z4008 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4157,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1020,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3247⟩,⟨(R u71 Z367 71),(R u57 (R u27 Z1251 27) 57),Z2404,Z3604⟩,⟨(R (R Z699 u74 74) u94 94),Z1723,(R Z2589 u122 122),Z3942⟩,⟨(R Z859 u89 89),Z1905,(R u56 Z2807 56),Z4029⟩⟩,⟨⟨Z182,Z1108,(R (R Z2270 u106 106) u124 124),Z3319⟩,⟨(R u10 Z456 10),Z1432,Z2444,Z3689⟩,⟨(R u71 Z745 71),(R Z1759 u106 106),Z2643,(R Z3965 u14 14)⟩,⟨Z897,(R u101 Z1941 101),(R u56 Z2869 56),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4117,(R u65 Z19 65),(R u65 Z19 65)⟩,Z924,Z2033,(R u57 Z3106 57)⟩,⟨(R u7 Z304 7),(R u71 Z1167 71),Z2340,Z3390⟩,⟨(R u10 Z548 10),(R u93 Z1583 93),Z2486,Z3821⟩,⟨Z788,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2732 101),Z3991⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4139 u106 106),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u121 Z2106 121),(R (R Z3205 u122 122) u125 125)⟩,⟨Z334,Z1209,(R Z2380 u106 106),Z3495⟩,⟨Z599,Z1651,Z2541,Z3919⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),Z2786,(R Z4012 u22 22)⟩⟩,⟨⟨Z157,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2205,(R Z3261 u125 125)⟩,⟨Z386,(R u10 Z1305 10),Z2411,Z3635⟩,⟨(R (R Z704 u74 74) u94 94),Z1727,(R Z2593 u122 122),Z3949⟩,⟨Z873,(R u37 Z1910 37),(R u56 Z2813 56),Z4067⟩⟩,⟨⟨Z186,Z1115,Z2276,Z3323⟩,⟨Z493,(R (R Z1443 u91 91) u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩,⟨(R u71 Z751 71),Z1765,Z2676,(R Z3970 u14 14)⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z935 27),Z2055,(R u57 Z3117 57)⟩,⟨(R u7 Z315 7),(R u71 Z1174 71),(R Z2351 u14 14),Z3417⟩,⟨Z578,(R u93 Z1595 93),(R u57 Z2493 57),Z3854⟩,⟨Z795,Z1858,(R u101 Z2745 101),Z3997⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4145,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1008,(R u10 Z2126 10),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u7 Z342 7),Z1220,Z2385,Z3506⟩,⟨(R u93 Z635 93),(R Z1655 u94 94),Z2560,Z3926⟩,⟨(R u1 Z827 1),(R u101 Z1891 101),Z2798,Z4021⟩⟩,⟨⟨Z161,(R u93 Z1054 93),Z2219,Z3300⟩,⟨(R u65 Z424 65),(R (R (R Z1338 u74 74) u89 89) u122 122),Z2420,Z3647⟩,⟨(R u7 Z716 7),Z1732,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3953⟩,⟨Z884,(R u101 Z1933 101),Z2832,Z4071⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R Z1124 u94 94),(R Z2299 u173 173),Z3328⟩,⟨(R u27 Z505 27),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2465,Z3752⟩,⟨Z765,(R (R Z1791 u3 3) u33 33),(R (R Z2694 u120 120) u124 124),(R Z3974 u14 14)⟩,⟨Z907,(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4129,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z964 u91 91),Z2064,Z3167⟩,⟨(R u71 Z320 71),Z1187,Z2365,Z3427⟩,⟨Z591,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u57 Z2506 57),Z3896⟩,⟨Z799,Z1867,(R u56 Z2755 56),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4151,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1016,Z2183,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z361 71),(R u57 (R u27 Z1239 27) 57),Z2392,Z3599⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3938⟩,⟨(R u65 Z843 65),(R u101 Z1898 101),(R Z2802 u120 120),(R Z4025 u106 106)⟩⟩,⟨⟨Z178,(R Z1072 u69 69),Z2254,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u10 Z444 10),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2434,Z3665⟩,⟨(R u71 Z733 71),Z1750,Z2633,Z3959⟩,⟨Z891,(R u101 Z1937 101),(R Z2855 u120 120),Z4077⟩⟩,⟨⟨Z288,Z1129,(R u101 Z2313 101),Z3357⟩,⟨Z520,Z1513,Z2475,Z3757⟩,⟨Z777,Z1817,(R u37 Z2703 37),(R Z3980 u22 22)⟩,⟨Z911,Z2022,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4114 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,Z918,Z2029,(R u121 Z3036 121)⟩,⟨Z293,(R u71 Z1158 71),Z2330,Z3385⟩,⟨(R Z545 u91 91),(R (R Z1526 u14 14) u22 22),Z2483,Z3813⟩,⟨(R Z782 u14 14),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 Z2716 37),Z3988⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4134 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,Z973,(R u57 Z2080 57),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u71 Z331 71),(R u56 Z1201 56),(R Z2376 u106 106),Z3475⟩,⟨(R Z596 u74 74),Z1639,(R u121 Z2525 121),Z3910⟩,⟨Z804,(R u37 Z1876 37),Z2770,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,Z1021,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3258 u125 125)⟩,⟨(R u71 Z368 71),Z1288,Z2406,Z3613⟩,⟨(R (R Z701 u74 74) u94 94),Z1724,Z2590,Z3945⟩,⟨Z864,(R u37 Z1906 37),(R u56 Z2808 56),Z4032⟩⟩,⟨⟨Z183,Z1109,(R (R Z2272 u106 106) u124 124),Z3320⟩,⟨(R u10 Z460 10),Z1434,Z2450,Z3690⟩,⟨(R u71 Z746 71),(R Z1760 u106 106),Z2644,(R Z3967 u14 14)⟩,⟨Z899,Z1957,(R u56 Z2875 56),(R Z4086 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4118,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z926 27),Z2048,(R u57 Z3110 57)⟩,⟨(R u7 Z305 7),(R u71 Z1169 71),Z2341,Z3412⟩,⟨Z551,Z1588,Z2487,Z3823⟩,⟨Z790,Z1845,(R u101 Z2736 101),Z3992⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4140,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u121 Z2109 121),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z339 7),Z1210,(R Z2381 u106 106),Z3500⟩,⟨(R u93 Z628 93),Z1652,Z2547,Z3920⟩,⟨(R u1 Z817 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2788,(R Z4015 u22 22)⟩⟩,⟨⟨Z158,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2214,(R Z3263 u125 125)⟩,⟨Z387,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2414,Z3641⟩,⟨Z705,Z1728,Z2594,Z3950⟩,⟨Z878,(R u37 Z1911 37),(R u56 Z2815 56),Z4068⟩⟩,⟨⟨Z187,Z1118,(R u37 Z2278 37),Z3324⟩,⟨(R u27 Z496 27),(R (R Z1444 u91 91) u124 124),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨Z754,Z1773,Z2677,(R (R Z3971 u14 14) u106 106)⟩,⟨Z904,(R u37 (R u7 Z1973 7) 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z940 u3 3),(R Z2058 u120 120),(R Z3129 u29 29)⟩,⟨(R u7 Z316 7),(R u71 Z1175 71),(R Z2354 u14 14),Z3420⟩,⟨Z579,(R Z1604 u91 91),(R u57 Z2497 57),Z3866⟩,⟨Z796,Z1861,(R Z2748 u125 125),Z3998⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1010,(R u10 Z2135 10),Z3211⟩,⟨(R u7 Z343 7),Z1222,Z2386,Z3522⟩,⟨(R u93 Z637 93),(R Z1656 u94 94),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3928⟩,⟨(R u1 Z828 1),(R u101 Z1892 101),Z2799,Z4022⟩⟩,⟨⟨(R Z162 u3 3),(R u93 Z1058 93),Z2220,Z3306⟩,⟨(R u65 Z431 65),(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),Z2427,Z3651⟩,⟨(R u7 Z720 7),(R Z1734 u33 33),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3954⟩,⟨(R Z885 u22 22),(R u101 Z1934 101),Z2843,Z4072⟩⟩,⟨⟨Z284,(R Z1126 u94 94),(R u101 Z2304 101),Z3351⟩,⟨(R u27 Z509 27),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2471,Z3753⟩,⟨Z768,Z1799,(R (R Z2698 u120 120) u124 124),(R Z3975 u14 14)⟩,⟨Z908,(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4130,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z968 u91 91),(R u57 Z2067 57),Z3178⟩,⟨(R u71 Z321 71),(R u56 Z1189 56),Z2369,Z3469⟩,⟨Z592,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R Z2511 u33 33),(R Z3898 u14 14)⟩,⟨Z800,Z1868,Z2758,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4152,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1017,Z2188,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z362 71),(R u57 Z1244 57),Z2394,Z3601⟩,⟨Z680,(R u101 (R u65 Z1703 65) 101),Z2573,(R Z3939 u14 14)⟩,⟨(R u65 Z847 65),(R u101 Z1899 101),(R Z2803 u120 120),Z4026⟩⟩,⟨⟨Z179,Z1103,Z2256,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u10 Z450 10),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2435,Z3666⟩,⟨(R u71 Z736 71),Z1751,Z2639,(R Z3960 u14 14)⟩,⟨Z892,(R u101 Z1938 101),(R Z2856 u120 120),Z4078⟩⟩,⟨⟨Z289,(R u7 Z1132 7),(R u101 Z2317 101),Z3359⟩,⟨Z523,(R (R (R Z1521 u14 14) u22 22) u29 29),Z2477,Z3769⟩,⟨Z778,Z1818,(R u37 Z2706 37),Z3981⟩,⟨Z912,(R u56 Z2023 56),(R u121 Z2936 121),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4115 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z919 27),(R u56 Z2030 56),(R u121 Z3037 121)⟩,⟨(R Z295 u69 69),(R u71 Z1161 71),Z2332,Z3386⟩,⟨Z546,(R u93 Z1581 93),Z2484,Z3818⟩,⟨Z785,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2722 u181 181),Z3989⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4135 u106 106),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z976,(R u57 Z2083 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z332 71),(R u56 Z1202 56),(R Z2377 u106 106),Z3488⟩,⟨Z597,Z1641,(R u121 Z2529 121),Z3914⟩,⟨Z809,(R u37 Z1879 37),(R Z2778 u22 22),(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z155,Z4161,Z155,Z155⟩,Z1022,Z2197,(R Z3259 u125 125)⟩,⟨(R u71 Z369 71),(R u10 Z1294 10),Z2408,Z3632⟩,⟨(R Z702 u94 94),Z1725,(R Z2591 u122 122),Z3947⟩,⟨Z866,(R u37 Z1907 37),(R u56 Z2810 56),Z4033⟩⟩,⟨⟨Z184,Z1112,(R (R Z2273 u106 106) u124 124),Z3321⟩,⟨(R (R u10 Z461 10) u14 14),Z1437,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3691⟩,⟨(R u71 Z748 71),(R Z1762 u106 106),Z2645,(R Z3968 u14 14)⟩,⟨Z901,Z1958,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4119,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z928 27),Z2050,(R u57 Z3111 57)⟩,⟨(R u7 Z306 7),(R u71 Z1171 71),Z2343,Z3413⟩,⟨(R u10 Z557 10),Z1589,Z2488,Z3824⟩,⟨Z791,Z1855,(R u101 Z2738 101),Z3993⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4141,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R Z2112 u106 106),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z340 7),Z1213,Z2382,Z3501⟩,⟨Z629,(R Z1653 u94 94),Z2548,(R Z3922 u106 106)⟩,⟨(R u1 Z819 1),(R u101 Z1889 101),Z2796,(R Z4016 u22 22)⟩⟩,⟨⟨Z159,(R u93 Z1051 93),Z2217,Z3293⟩,⟨(R u10 (R u1 Z389 1) 10),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2415,Z3644⟩,⟨(R u7 Z710 7),Z1729,Z2613,(R Z3951 u106 106)⟩,⟨Z879,(R u37 Z1913 37),Z2821,Z4069⟩⟩,⟨⟨Z189,Z1121,(R u37 Z2281 37),Z3325⟩,⟨(R u27 Z499 27),(R (R Z1445 u91 91) u124 124),Z2462,Z3747⟩,⟨Z758,(R (R Z1787 u3 3) u33 33),Z2683,(R Z3972 u14 14)⟩,⟨Z905,(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,Z947,(R Z2060 u120 120),Z3158⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1177,Z2358,Z3424⟩,⟨Z580,Z1606,(R u57 Z2499 57),Z3868⟩,⟨Z797,Z1865,Z2753,(R Z3999 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4147,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1011,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z344 7),Z1225,Z2388,Z3545⟩,⟨(R u93 Z641 93),(R Z1658 u94 94),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3930⟩,⟨(R Z833 u145 145),(R u101 Z1895 101),(R Z2800 u120 120),Z4023⟩⟩,⟨⟨(R Z163 u3 3),(R u93 Z1064 93),Z2221,(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z436 u74 74) u89 89),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2430,Z3661⟩,⟨(R u7 Z723 7),(R Z1735 u33 33),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3955⟩,⟨(R Z887 u22 22),(R u101 Z1935 101),Z2850,Z4073⟩⟩,⟨⟨Z285,(R Z1127 u94 94),(R u101 Z2307 101),Z3352⟩,⟨(R u27 Z512 27),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2472,Z3754⟩,⟨Z775,Z1813,(R (R Z2699 u120 120) u124 124),(R Z3978 u14 14)⟩,⟨Z909,(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57),(R Z4105 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4131,Z35,Z35⟩,(R Z969 u91 91),(R u57 Z2070 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z322 71),(R u56 Z1191 56),Z2370,Z3470⟩,⟨(R Z593 u74 74),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u121 Z2516 121),Z3900⟩,⟨Z801,Z1869,(R u56 Z2764 56),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4153,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1018,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3245⟩,⟨(R u71 Z364 71),(R u57 Z1245 57),Z2398,Z3602⟩,⟨Z682,(R u101 (R u65 Z1704 65) 101),Z2579,Z3940⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R Z2805 u120 120),Z4027⟩⟩,⟨⟨Z180,Z1105,Z2258,Z3317⟩,⟨(R u10 Z454 10),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2437,Z3668⟩,⟨(R u71 Z739 71),Z1754,Z2641,(R (R Z3961 u14 14) u22 22)⟩,⟨Z894,(R u101 Z1939 101),(R u56 Z2862 56),Z4080⟩⟩,⟨⟨Z290,(R u7 Z1135 7),(R u101 Z2320 101),Z3375⟩,⟨Z526,(R (R Z1522 u22 22) u29 29),Z2478,Z3773⟩,⟨(R Z779 u14 14),Z1819,(R u37 Z2708 37),Z3984⟩,⟨Z913,(R u56 Z2025 56),(R u121 Z2937 121),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4116,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u27 Z922 27),(R u56 Z2031 56),(R u121 Z3039 121)⟩,⟨(R Z296 u69 69),(R u71 Z1163 71),Z2335,Z3388⟩,⟨(R u10 Z547 10),(R u93 Z1582 93),Z2485,Z3820⟩,⟨Z787,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 Z2729 101),(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4138 u106 106),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u121 Z2102 121),Z3198⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1203 u22 22),(R Z2378 u106 106),Z3491⟩,⟨(R Z598 u74 74),Z1650,(R u121 Z2532 121),Z3916⟩,⟨Z811,(R u37 Z1880 37),Z2784,(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z156,Z4167,Z156,Z156⟩,Z1023,Z2198,(R Z3260 u125 125)⟩,⟨(R u71 Z370 71),(R u10 Z1296 10),Z2409,Z3633⟩,⟨(R (R Z703 u74 74) u94 94),Z1726,(R Z2592 u122 122),Z3948⟩,⟨Z868,(R u37 Z1908 37),(R u56 Z2811 56),Z4066⟩⟩,⟨⟨Z185,Z1114,(R (R Z2275 u106 106) u124 124),Z3322⟩,⟨(R (R u10 Z462 10) u14 14),(R (R Z1442 u91 91) u124 124),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3692⟩,⟨(R u71 Z749 71),(R Z1763 u106 106),Z2646,(R Z3969 u14 14)⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4120,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z932 27),Z2052,(R u57 Z3116 57)⟩,⟨(R u7 Z314 7),(R u71 Z1172 71),Z2346,Z3415⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u93 Z1594 93),(R u57 Z2490 57),Z3825⟩,⟨Z794,Z1856,(R u101 Z2742 101),Z3994⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4142,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1004,(R u10 Z2124 10),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z341 7),Z1219,Z2383,Z3505⟩,⟨(R u93 Z631 93),(R Z1654 u94 94),Z2551,Z3924⟩,⟨(R u1 Z821 1),(R u101 Z1890 101),Z2797,Z4019⟩⟩,⟨⟨Z160,Z1053,Z2218,Z3294⟩,⟨(R u10 (R u1 Z396 1) 10),(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),Z2418,Z3645⟩,⟨(R u7 Z714 7),Z1730,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3952⟩,⟨Z880,(R u101 Z1932 101),Z2824,(R Z4070 u106 106)⟩⟩,⟨⟨Z190,(R Z1123 u94 94),(R u37 Z2290 37),Z3327⟩,⟨(R u27 Z503 27),(R u93 Z1487 93),Z2464,Z3749⟩,⟨Z764,(R (R Z1788 u3 3) u33 33),Z2689,(R Z3973 u14 14)⟩,⟨Z906,(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4128,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R Z2061 u120 120),Z3166⟩,⟨(R u71 Z319 71),Z1182,Z2359,Z3425⟩,⟨Z582,Z1620,(R u57 Z2503 57),Z3870⟩,⟨Z798,Z1866,(R u56 Z2754 56),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4148,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1015,Z2170,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z360 u136 136),(R Z1233 u120 120),Z2389,Z3551⟩,⟨(R u93 Z644 93),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3936⟩,⟨(R u65 Z840 65),(R u101 Z1896 101),(R Z2801 u120 120),Z4024⟩⟩,⟨⟨(R Z164 u3 3),(R u93 Z1067 93),Z2222,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u10 Z443 10),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2432,Z3663⟩,⟨(R (R Z728 u31 31) u143 143),(R Z1737 u33 33),Z2626,Z3958⟩,⟨(R Z889 u22 22),(R u101 Z1936 101),(R Z2853 u120 120),Z4074⟩⟩,⟨⟨Z287,(R Z1128 u94 94),(R u101 Z2311 101),Z3353⟩,⟨(R Z515 u3 3),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2473,Z3756⟩,⟨Z776,Z1814,Z2700,(R Z3979 u14 14)⟩,⟨Z910,Z2011,(R u57 Z2928 57),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4132 u106 106),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z970,(R u57 Z2074 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z327 71),Z1199,Z2371,Z3471⟩,⟨(R Z594 u74 74),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2519 121),(R Z3902 u22 22)⟩,⟨Z802,Z1870,(R u56 Z2765 56),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4156,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1019,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3246⟩,⟨(R u71 Z366 71),(R u57 (R u27 Z1250 27) 57),Z2401,Z3603⟩,⟨Z687,Z1712,(R Z2588 u122 122),(R Z3941 u22 22)⟩,⟨(R u65 Z856 65),(R u101 (R Z1904 u69 69) 101),Z2806,Z4028⟩⟩,⟨⟨Z181,Z1106,Z2267,Z3318⟩,⟨(R u10 Z455 10),Z1431,Z2439,Z3670⟩,⟨(R u71 Z742 71),Z1757,Z2642,(R Z3962 u14 14)⟩,⟨Z895,(R u101 Z1940 101),(R u56 Z2863 56),Z4083⟩⟩,⟨⟨Z291,(R u7 Z1139 7),(R Z2325 u125 125),Z3382⟩,⟨(R Z540 u91 91),(R (R (R Z1524 u14 14) u22 22) u29 29),Z2480,Z3774⟩,⟨(R Z780 u14 14),Z1822,(R u37 Z2712 37),Z3986⟩,⟨Z916,(R u56 Z2027 56),(R u121 Z2942 121),Z4112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
