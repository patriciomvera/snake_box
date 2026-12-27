import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2369361 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (lf 55528088969251) (lf 8412670172895966150788) (lf 7449976939)) (node (node (lf 9887797121270329483268) (lf 13893058618) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 837765199746654370) (lf 53331750395977) (lf 508967238280806448)) (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497320592) (lf 119311307448473) (lf 141303419248833)) (node (lf 2214846487) (lf 16980123821) (lf 53332622934048) (lf 3178861))) (node (node (node (lf 2483134469) (lf 98967321215016) (lf 2483134469) (lf 2483134469)) (lf 99517413499043) (lf 7969930299079227113608) (lf 59930565189677)) (node (node (lf 1433735) (lf 15436611648) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 132505178546321) (lf 1859795)) (node (node (lf 7822230218758660702340) (lf 17047715964) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12416622757) (lf 53332555817045) (lf 3178765)) (node (lf 1318945) (lf 17114341567) (lf 15369789603) (lf 11543830572))) (node (node (node (lf 319495) (lf 102266124582956) (lf 319495) (lf 319495)) (lf 1368103) (lf 1794255) (lf 130307900350637)) (node (node (lf 11879587985) (lf 16107044931) (lf 11879587985) (lf 11879587985)) (lf 1450033) (lf 50583239688212) (lf 1024092)) (node (lf 17593863946248) (lf 12953526453) (lf 139103322218715) (lf 3211553)) (node (lf 88521357631641) (lf 12953575601) (lf 1062977070778040516) (lf 15033171975))) (node (node (node (lf 92918464454789) (lf 12080144436) (lf 92918464454789) (lf 92918464454789)) (lf 26391030824968) (lf 14027432133) (lf 62129856929839)) (node (node (lf 29138736029715) (lf 15033172047) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 14967005383) (lf 140204578693311)) (node (lf 120407060603027) (lf 12819325107) (lf 9298167940976811278492) (lf 3211591)) (node (lf 7084274890716363292816) (lf 55531042021381) (lf 1044962122311188646) (lf 102264782405656)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 24741763391493) (lf 8486430125394151096454) (lf 15906726115)) (node (node (lf 139271) (lf 15436562490) (lf 139271) (lf 139271)) (lf 1417261) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 86321931657349) (lf 131956428636256) (lf 86321931657349) (lf 86321931657349)) (lf 12148170899) (lf 6376104027) (lf 3187075)) (node (lf 4228112407) (lf 16980025501) (lf 123710025212065) (lf 3309935))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 8560262142083443753096) (lf 68727060930637)) (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 1745107) (lf 17114833147)) (node (lf 10268893331) (lf 12819308723) (lf 68725718605853) (lf 3211535)) (node (lf 53328528793625) (lf 17114325167) (lf 8634112179769926238370) (lf 12483354682))) (node (node (node (lf 1368199) (lf 109962706092076) (lf 1368199) (lf 1368199)) (lf 127004935774371) (lf 1925339) (lf 132507057823917)) (node (node (lf 1543675923) (lf 2080835) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 119311307415701) (lf 16980599005)) (node (lf 101715631349909) (lf 12953526425) (lf 123709890928845) (lf 3211559)) (node (lf 123705863954585) (lf 9445602264933327044768) (lf 1062977070777794724) (lf 1884167))) (node (node (node (lf 110512261111941) (lf 13893009460) (lf 110512261111941) (lf 110512261111941)) (lf 128104447385737) (lf 15906480325) (lf 140203907735783)) (node (node (lf 15944596496389) (lf 1884239) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607919) (lf 122060287918230) (lf 1153061709118423230)) (node (lf 981886983952621714) (lf 12953542837) (lf 1576312102422429726) (lf 3195211)) (node (lf 2617548835) (lf 117111747322053) (lf 128108608659657) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 40136872591368) (lf 16040943787)) (node (node (lf 647199) (lf 12885450816) (lf 647199) (lf 647199)) (lf 59926403915789) (lf 123709085556937) (lf 9445818464107210014896)) (node (node (lf 117108257235077) (lf 131956697071716) (lf 117108257235077) (lf 117108257235077)) (lf 1482805) (lf 14832853203) (lf 3285391)) (node (lf 12819112095) (lf 1135009372759752860) (lf 9445746397716005191888) (lf 3219847))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 745551) (lf 68726792429613)) (node (node (lf 3288604689) (lf 14227767363) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 1728659) (lf 17114816747)) (node (lf 10671546515) (lf 12819259559) (lf 68725987057741) (lf 3326223)) (node (lf 35736342732817) (lf 35738356162593) (lf 7248584740) (lf 1105987))) (node (node (node (lf 40133852209157) (lf 123156845821996) (lf 40133852209157) (lf 40133852209157)) (lf 15503581351) (lf 6241787981) (lf 139104127590605)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 990909030104334484) (lf 1153060609606910172)) (node (lf 7969822186296669536392) (lf 101716973658265) (lf 123709890863261) (lf 3309867)) (node (lf 123705863938201) (lf 1614019) (lf 131407277777063) (lf 16912449543))) (node (node (node (lf 110512261243017) (lf 15436513332) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 647239) (lf 140203773452463)) (node (node (lf 46730922074117) (lf 16912449615) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607917) (lf 15101272277) (lf 141304359002337)) (node (lf 414348759850500108) (lf 16980074677) (lf 15101321375) (lf 3342667)) (node (lf 15235063971) (lf 117111478853765) (lf 128108608430249) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 88255274414894044026257412) (lf 119310502125765) (lf 62129722712165)) (node (node (lf 1302673) (lf 13893107776) (lf 1302673) (lf 1302673)) (lf 486415151055273996) (lf 123709085556881) (lf 9445818463007429755056)) (node (node (lf 117110136348821) (lf 16913318012) (lf 117110136348821) (lf 117110136348821)) (lf 3557064724) (lf 14698569883) (lf 3178761)) (node (lf 14966579355) (lf 1432179870104141854) (lf 9445746397715736690848) (lf 10470088732))) (node (node (node (lf 7231862348606289805445) (lf 131952670539816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 1695949) (lf 132507057873125)) (node (node (lf 14026940557) (lf 15301640259) (lf 14026940557) (lf 14026940557)) (lf 12819226791) (lf 6174711876) (lf 9372081034554964132026)) (node (lf 18143619768329) (lf 104465954128022) (lf 68725718556701) (lf 3277079)) (node (lf 53330676293657) (lf 35738289045536) (lf 125909316706469) (lf 1105999))) (node (node (node (lf 40134926082057) (lf 138550008840236) (lf 40134926082057) (lf 40134926082057)) (lf 216195324652584968) (lf 7315497029) (lf 8855504637150434525356)) (node (node (lf 14161240211) (lf 138551887888456) (lf 14161240211) (lf 14161240211)) (lf 62126769446953) (lf 14564352151) (lf 141304358887615)) (node (lf 50031738724379) (lf 4161232938) (lf 139103053717661) (lf 3350935)) (node (lf 106113677861009) (lf 1613893) (lf 127008828350631) (lf 85772107743256))) (node (node (node (lf 7379454317793297612932) (lf 105565599039546) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 32438613270563) (lf 1695943) (lf 62129856716849)) (node (node (lf 83418980732527781374738436) (lf 123159530176596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030800529) (lf 15101272217) (lf 141304358772929)) (node (lf 14832378013) (lf 12953493677) (lf 9371954918371161129118) (lf 3178845)) (node (lf 8338730055520019054755) (lf 125908377182341) (lf 132506789159081) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357404707) (lf 1630279) (lf 7315742763)) (node (node (lf 112709673787525) (lf 116560715481146) (lf 112709673787525) (lf 112709673787525)) (lf 1053937981860438178) (lf 62128917192781) (lf 508967238280806448)) (node (node (lf 99516339626131) (lf 17047388244) (lf 99516339626131) (lf 99516339626131)) (lf 1482931) (lf 123709622395033) (lf 1157564759124213952)) (node (lf 4228128799) (lf 16980123805) (lf 53332622835744) (lf 3309933))) (node (node (node (lf 2483200005) (lf 102265856147496) (lf 2483200005) (lf 2483200005)) (lf 125905692565667) (lf 8560226109437932765320) (lf 68726792478765)) (node (node (lf 1695903) (lf 131954281152576) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 132506252353681) (lf 1859763)) (node (lf 1237015) (lf 12416622741) (lf 68725987057755) (lf 3195149)) (node (lf 18144022470681) (lf 140200686117039) (lf 15772475619) (lf 12080021511))) (node (node (node (lf 581639) (lf 105564659515436) (lf 581639) (lf 581639)) (lf 25841275035683) (lf 1925327) (lf 139104127639725)) (node (node (lf 14027071633) (lf 16107724912) (lf 14027071633) (lf 14027071633)) (lf 26941189365801) (lf 121510599237843) (lf 8389492828)) (node (lf 17593863929864) (lf 12416622761) (lf 123709890977949) (lf 3326241)) (node (lf 106113677910173) (lf 12953575585) (lf 1062977070778040484) (lf 15033491552))) (node (node (node (lf 110510650499205) (lf 13087703092) (lf 110510650499205) (lf 110510650499205)) (lf 97318121824421) (lf 14832771277) (lf 1648378493627121710)) (node (node (lf 46730922074131) (lf 15034081376) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849709) (lf 14161600663) (lf 140203773386943)) (node (lf 837756402579759250) (lf 12819325099) (lf 9298154428528259072156) (lf 3227975)) (node (lf 8264866511433774596240) (lf 97926090784102505085681668) (lf 1071984270166769830) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 1646665) (lf 15906726059)) (node (node (lf 385041) (lf 131953878499386) (lf 385041) (lf 385041)) (lf 59926403964965) (lf 101553310987325458780586000) (lf 141303419347177)) (node (node (lf 99516339658901) (lf 138553498501216) (lf 99516339658901) (lf 99516339658901)) (lf 1532083) (lf 6241869851) (lf 3195139)) (node (lf 6375596055) (lf 16979959965) (lf 141302345474265) (lf 3342703))) (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 647245) (lf 68727060930605)) (node (node (lf 1140957193) (lf 13423370312) (lf 1140957193) (lf 1140957193)) (lf 7449468967) (lf 14698586323) (lf 16980599019)) (node (lf 10671562903) (lf 12416606375) (lf 53332555767885) (lf 3244303)) (node (lf 53330676293663) (lf 17114325151) (lf 1876069) (lf 12885426183))) (node (node (node (lf 1630343) (lf 11543371820) (lf 1630343) (lf 1630343)) (lf 11745435815) (lf 1053962173398220994) (lf 139104396091597)) (node (node (lf 1812111379) (lf 2080963) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 990910679573217476) (lf 17249050861)) (node (lf 6789122479188201341064) (lf 12416524441) (lf 139103322218709) (lf 3227943)) (node (lf 123708011454623) (lf 1597507) (lf 131407277777123) (lf 1884295))) (node (node (node (lf 92919001391241) (lf 116560312827956) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 13758931085) (lf 132507192058031)) (node (node (lf 29139004497941) (lf 1884367) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 118761350283414) (lf 1153061708313116862)) (node (lf 1286173) (lf 12953542813) (lf 15101321435) (lf 3244363)) (node (lf 2885984291) (lf 125907840344261) (lf 128108608659625) (lf 10201194520)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 55528357404677) (lf 43985364631560) (lf 16846250155)) (node (node (lf 647215) (lf 13087801408) (lf 647215) (lf 647215)) (lf 216197523944275980) (lf 132505178579145) (lf 8892402629997261095088)) (node (node (lf 117110136316053) (lf 138553766936676) (lf 117110136316053) (lf 117110136316053)) (lf 3557064724) (lf 16846135515) (lf 3293443)) (node (lf 14966595743) (lf 1564735) (lf 8302034753247350751392) (lf 10200743943))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 876623) (lf 68726792233005)) (node (node (lf 5436088337) (lf 14228676692) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 14698569875) (lf 17114816731)) (node (lf 1237139) (lf 12013854871) (lf 53332555702301) (lf 3178773)) (node (lf 53330676293661) (lf 35738289045536) (lf 6778552356) (lf 1597575))) (node (node (node (lf 22541666230281) (lf 125355869110316) (lf 22541666230281) (lf 22541666230281)) (lf 8486285992611741450374) (lf 7315529805) (lf 139104127590573)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (lf 35737416605713) (lf 990910679573102740) (lf 141304358985967)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 139103322218653) (lf 3178801)) (node (lf 106113677893777) (lf 1630403) (lf 128108608413863) (lf 16912539772))) (node (node (node (lf 6198790635083801870468) (lf 131953475846196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123400) (lf 778319) (lf 8855513644349823500462)) (node (node (lf 46732801155093) (lf 16913129596) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833297) (lf 14564368585) (lf 141304359002305)) (node (lf 414348759850450956) (lf 12550774941) (lf 140202833862815) (lf 3178833)) (node (lf 11476983971) (lf 125907571875973) (lf 132506789388489) (lf 125354526933016)))) (node (node (node (node (lf 872488965) (lf 138548935098396) (lf 872488965) (lf 872488965)) (lf 95119098552483) (lf 128106595147973) (lf 68727060930667)) (node (node (lf 1433745) (lf 116561118134336) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 132505178579089) (lf 2056419)) (node (node (lf 117110136283269) (lf 2080998) (lf 117110136283269) (lf 117110136283269)) (lf 3557064724) (lf 16846119067) (lf 3211529)) (node (lf 12819095703) (lf 1432179320012783646) (lf 9445746396616225063072) (lf 11274616839))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 1679555) (lf 139104396091627)) (node (node (lf 10805715081) (lf 15302418532) (lf 10805715081) (lf 10805715081)) (lf 16040452263) (lf 50583239688212) (lf 2072701)) (node (lf 18143619751945) (lf 101167016493206) (lf 68725718491165) (lf 3195163)) (node (lf 53330676293649) (lf 35738289045536) (lf 130307766132933) (lf 1695879))) (node (node (node (lf 79790579942186610048679940) (lf 17047060524) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26391030841380) (lf 5167947789) (lf 9298240007368015970476)) (node (node (lf 7748434236364146507923) (lf 17047289928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695639569) (lf 14967054535) (lf 141304358756543)) (node (lf 50031738707987) (lf 4161232922) (lf 139103053652125) (lf 3178821)) (node (lf 123705863905425) (lf 55531042054213) (lf 131407143297191) (lf 92369177608216))) (node (node (node (lf 24740957921293) (lf 12482797626) (lf 24740957921293) (lf 24740957921293)) (lf 58827831877675) (lf 1827023) (lf 62129722499121)) (node (node (lf 83418980840616371454885892) (lf 125358553464916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607889) (lf 14564270233) (lf 141304224686305)) (node (lf 8117288054694580748428) (lf 12953493661) (lf 1843297) (lf 3277151)) (node (lf 1351717) (lf 8412670172896167502018) (lf 1049465172316979368) (lf 17046896664))))) (node (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 55528894275619) (lf 1468216364241534982) (lf 7449960491)) (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064430763) (lf 62128917192777) (lf 62129789599792)) (node (node (lf 117108525670547) (lf 125359358771296) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 1008925627771322520) (lf 1157563658807279808)) (node (lf 2080595991) (lf 12148121757) (lf 53332488618016) (lf 3162479))) (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (lf 125906229436579) (lf 8560262138234951729288) (lf 68727060930661)) (node (node (lf 1695919) (lf 138551351017536) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 8265082710607389065360) (lf 1728691)) (node (lf 1252017190627065862) (lf 12148056213) (lf 53332555816989) (lf 3326221)) (node (lf 35736342749213) (lf 140200686117023) (lf 15504007331) (lf 12080701492))) (node (node (node (lf 1122439) (lf 11543273516) (lf 1122439) (lf 1122439)) (lf 1324083581831888902) (lf 1794243) (lf 139104396091621)) (node (node (lf 14027202705) (lf 16912449603) (lf 14027202705) (lf 14027202705)) (lf 35737416622125) (lf 121510330785941) (lf 8389492828)) (node (lf 88520954929301) (lf 12416622745) (lf 139103053766869) (lf 3178789)) (node (lf 123705863954589) (lf 141300197744817) (lf 1044961022799544484) (lf 15301640199))) (node (node (node (lf 92919001325701) (lf 109963242962996) (lf 92919001325701) (lf 92919001325701)) (lf 92919941079177) (lf 15906513101) (lf 132507192090855)) (node (node (lf 29139004465171) (lf 15301640271) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 14966907031) (lf 1153061709118554334)) (node (lf 981871590655615122) (lf 16845856923) (lf 9298167940976408625308) (lf 3342663)) (node (lf 8265006124671624773784) (lf 97926681079912863791333380) (lf 1071983720075411622) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 43985364631620) (lf 16040943843)) (node (node (lf 647185) (lf 138550948364346) (lf 647185) (lf 647185)) (lf 59926672416805) (lf 101553901283135817486237712) (lf 132507057856721)) (node (node (lf 117108525703317) (lf 17047486560) (lf 117108525703317) (lf 117108525703317)) (lf 1466531) (lf 6376087579) (lf 3227907)) (node (lf 6375858207) (lf 864793395117523100) (lf 123709622460577) (lf 3252619))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 745549) (lf 62129722466349)) (node (node (lf 2214731785) (lf 1597519) (lf 2214731785) (lf 2214731785)) (lf 7449600047) (lf 14295916691) (lf 16980599003)) (node (lf 10671562903) (lf 12819308695) (lf 68725987057749) (lf 3260687)) (node (lf 35736342732825) (lf 9371810785588751483038) (lf 59930162274341) (lf 12886007872))) (node (node (node (lf 1122313) (lf 13892943916) (lf 1122313) (lf 1122313)) (lf 15503532199) (lf 1679437) (lf 139104396091565)) (node (node (lf 1812127763) (lf 13422420040) (lf 1812127763) (lf 1812127763)) (lf 35737416605737) (lf 990910679573217428) (lf 17249050845)) (node (lf 7969714099905612644488) (lf 106115288703145) (lf 123709890928797) (lf 3309863)) (node (lf 88521223381137) (lf 565315) (lf 128108608643271) (lf 16107044871))) (node (node (node (lf 110511187435657) (lf 123157382692916) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123428) (lf 15906611405) (lf 140203907735727)) (node (node (lf 46731190542357) (lf 16107044943) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 122060287819926) (lf 1148555359906676926)) (node (lf 51129237069845) (lf 12550840493) (lf 140202833862875) (lf 3260747)) (node (lf 11208532131) (lf 112713432342661) (lf 132506789404873) (lf 13892780056)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (lf 55528894275589) (lf 43985364615176) (lf 9224444023324234498218)) (node (node (lf 9961593105864873607174) (lf 109964048269376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 486415151055323172) (lf 114912724066449) (lf 9445818464107209818288)) (node (node (lf 99516339626117) (lf 17047519332) (lf 99516339626117) (lf 99516339626117)) (lf 434212) (lf 14967070931) (lf 3326211)) (node (lf 10671579287) (lf 35738356244527) (lf 9445746397716005191840) (lf 10201653272))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 876635) (lf 110016382146554406048989228)) (node (node (lf 5436219409) (lf 15033172035) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 1744981) (lf 17114816699)) (node (lf 1302679) (lf 12819161239) (lf 68725987057693) (lf 3227925)) (node (lf 35736342700049) (lf 4362584112) (lf 59380406452260) (lf 13422362631))) (node (node (node (lf 40133852274697) (lf 15436447788) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 5436448781) (lf 130307497500845)) (node (node (lf 10403111059) (lf 15436677192) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 14967054547) (lf 141304358985951)) (node (lf 7969822190145161560200) (lf 864792845361676440) (lf 139103053717709) (lf 3277119)) (node (lf 123705863938193) (lf 1728707) (lf 131407143526599) (lf 2080775))) (node (node (node (lf 7379382255801213173892) (lf 138550545711156) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034107016) (lf 909391) (lf 9372022478413690945710)) (node (node (lf 46732801187861) (lf 2080847) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 14564368537) (lf 141304358904033)) (node (lf 10805813403) (lf 16980074669) (lf 17114587355) (lf 3211601)) (node (lf 15235080355) (lf 125908377247941) (lf 132506789388457) (lf 15436283928)))) (node (node (node (node (lf 4630585349) (lf 17046929436) (lf 4630585349) (lf 4630585349)) (lf 99517145063587) (lf 110514274869385) (lf 62129722712109)) (node (node (lf 1695889) (lf 123158187999296) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 132506252353737) (lf 2056403)) (node (node (lf 6641530511650192507012) (lf 138554572243056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557064724) (lf 9224371956933029675162) (lf 3227913)) (node (lf 14966579351) (lf 12953575599) (lf 15504023779) (lf 11275395112))) (node (node (node (lf 73735) (lf 17047027752) (lf 73735) (lf 73735)) (lf 8412490009117514285188) (lf 1794253) (lf 132507057873069)) (node (node (lf 11879456905) (lf 1884227) (lf 11879456905) (lf 11879456905)) (lf 16040583343) (lf 6174711828) (lf 8389492828)) (node (lf 17593863946260) (lf 104465954029718) (lf 105181121531399715726917660) (lf 3277083)) (node (lf 87046200935750735069642768) (lf 4362469408) (lf 130307766132901) (lf 14227767303))) (node (node (node (lf 79791760533807327459983364) (lf 102266661453876) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542538801160) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 1220629) (lf 14227767375) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 14967054487) (lf 140204578824415)) (node (lf 10404368998033204142098) (lf 3959767066) (lf 8265136760400524181660) (lf 3195205)) (node (lf 123708011454617) (lf 46734143692805) (lf 1071984270166999238) (lf 94568200896536))) (node (node (node (lf 42334217805837) (lf 13087752250) (lf 42334217805837) (lf 42334217805837)) (lf 10994736874783114616866) (lf 1958095) (lf 62129789829200)) (node (node (lf 86321931657363) (lf 15436775508) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 123709622493385) (lf 141304224686273)) (node (lf 1302559) (lf 16980123829) (lf 53332555735073) (lf 3318163)) (node (lf 24741763391523) (lf 7822338331541218279556) (lf 1080992018976014504) (lf 92369446043676))))) (node (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 15503794375) (lf 16040960235)) (node (node (lf 918828892453707908) (lf 125356808634426) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064422562) (lf 53331750363153) (lf 62129655382064)) (node (node (lf 117110136283283) (lf 15436873824) (lf 117110136283283) (lf 117110136283283)) (lf 12148170915) (lf 1794139) (lf 3162371)) (node (lf 4228112411) (lf 16980025517) (lf 123710025212121) (lf 3285391))) (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 8560262142083443769480) (lf 62129722662957)) (node (node (lf 927837191354318982) (lf 17047224384) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 8855378520966094717072) (lf 137454121795762)) (node (lf 10268893331) (lf 828761849185206420) (lf 68725718605909) (lf 3162383)) (node (lf 35736342749209) (lf 17114325179) (lf 15772442787) (lf 12482723847))) (node (node (node (lf 1237127) (lf 13087637548) (lf 1237127) (lf 1237127)) (lf 11342766243) (lf 1925315) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 16913031292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 117112149942421) (lf 17249050875)) (node (lf 101715094462613) (lf 12953526441) (lf 121510733455517) (lf 3227941)) (node (lf 106113677910169) (lf 17248559265) (lf 1062975421309026468) (lf 15301927012))) (node (node (node (lf 110511187370117) (lf 12080242740) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289447) (lf 14832738501) (lf 140203907735787)) (node (node (lf 46732801122323) (lf 15302516836) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 122060287918278) (lf 1153061709118554302)) (node (lf 981886983952629915) (lf 9224227823600260169882) (lf 1826911) (lf 3162443)) (node (lf 8265006124671490523280) (lf 97926681115943859833552900) (lf 132506789404901) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 55528894308389) (lf 360328107062231048) (lf 16846282987)) (node (node (lf 253959) (lf 17047175226) (lf 253959) (lf 253959)) (lf 59926672416781) (lf 101553901350691461298487312) (lf 9445818464107210014928)) (node (node (lf 99516071190661) (lf 15436906596) (lf 99516071190661) (lf 99516071190661)) (lf 1466515) (lf 14967087323) (lf 3252619)) (node (lf 10805829783) (lf 1135012671697289372) (lf 141302345441441) (lf 3187075))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 876621) (lf 68726792429645)) (node (node (lf 5435957257) (lf 1695939) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 1794259) (lf 16980598971)) (node (lf 1253527) (lf 12416508055) (lf 53332555767837) (lf 3293455)) (node (lf 53328528777241) (lf 1581121) (lf 7248584772) (lf 1597447))) (node (node (node (lf 22541666164741) (lf 116559775957036) (lf 22541666164741) (lf 22541666164741)) (lf 15503515811) (lf 5436448837) (lf 132507057627309)) (node (node (lf 14295127719955) (lf 116561655005256) (lf 14295127719955) (lf 14295127719955)) (lf 26941055115281) (lf 972894631594852500) (lf 16980484317)) (node (lf 7969822190145161576596) (lf 106115288703129) (lf 139103322218701) (lf 3326247)) (node (lf 106113677893785) (lf 581699) (lf 128108608643239) (lf 16107233392))) (node (node (node (lf 110512261177481) (lf 125356405981236) (lf 110512261177481) (lf 110512261177481)) (lf 8560081976655523119240) (lf 663631) (lf 140203773485287)) (node (node (lf 29138736029701) (lf 16107823216) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833321) (lf 122059885166742) (lf 141304359002353)) (node (lf 414348759850500116) (lf 12550840477) (lf 17114603743) (lf 3293515)) (node (lf 12013838499) (lf 125908377215173) (lf 132506789404841) (lf 116558433779736)))) (node (node (node (node (lf 873787397950718084) (lf 15436316700) (lf 873787397950718084) (lf 873787397950718084)) (lf 88255274378863047984037892) (lf 114912455614661) (lf 1941613)) (node (node (lf 1187975) (lf 12885549120) (lf 1187975) (lf 1187975)) (lf 486415151055323148) (lf 132506252353741) (lf 9445818464106941382832)) (node (node (lf 117108525670533) (lf 16108011632) (lf 117108525670533) (lf 117108525670533)) (lf 434196) (lf 14967070875) (lf 3350935)) (node (lf 12819095707) (lf 35738356244511) (lf 9445746397716005126304) (lf 10469212167))) (node (node (node (lf 13221798021) (lf 15436415016) (lf 13221798021) (lf 13221798021)) (lf 125905692565637) (lf 12175328519692063703106) (lf 110016824868412175078228012)) (node (node (lf 9731940489) (lf 15033983072) (lf 9731940489) (lf 9731940489)) (lf 16040452267) (lf 51132995510293) (lf 16846119099)) (node (lf 1253401) (lf 104465954128038) (lf 68725718556749) (lf 3211543)) (node (lf 53328528744465) (lf 4362584096) (lf 130307497681093) (lf 13422878792))) (node (node (node (lf 40134926016521) (lf 131952938975276) (lf 40134926016521) (lf 40134926016521)) (lf 26940786647049) (lf 6241755205) (lf 139104127393965)) (node (node (lf 12013756563) (lf 131954818023496) (lf 12013756563) (lf 12013756563)) (lf 35737416572945) (lf 14564352199) (lf 141304358985919)) (node (lf 1269787) (lf 1531963) (lf 121510330736797) (lf 3309887)) (node (lf 123708011454621) (lf 1859779) (lf 131407143526567) (lf 2080903))) (node (node (node (lf 7379454313395251101828) (lf 17047126068) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1400875) (lf 1712335) (lf 1974385)) (node (node (lf 46732801122309) (lf 2080975) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607913) (lf 15101272265) (lf 141304358904001)) (node (lf 10805813397) (lf 16980074653) (lf 17114587295) (lf 3244369)) (node (lf 12013887651) (lf 117111747289221) (lf 128108474212521) (lf 131951596797976)))) (node (node (node (node (lf 1409392645) (lf 94569274638376) (lf 1409392645) (lf 1409392645)) (lf 125905424130211) (lf 8560262142083443769540) (lf 68726792478821)) (node (node (lf 1302663) (lf 125357211287616) (lf 1302663) (lf 1302663)) (lf 8707655931444491223180) (lf 123709085524113) (lf 2056371)) (node (node (lf 7822122132367603810436) (lf 17047617648) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170917) (lf 1810525) (lf 3326217)) (node (lf 14966841503) (lf 12953575583) (lf 15772459235) (lf 11543085063))) (node (node (node (lf 188423) (lf 98967589650476) (lf 188423) (lf 188423)) (lf 8412526040113556504708) (lf 1925325) (lf 139104127639781)) (node (node (lf 14026940553) (lf 1884355) (lf 14026940553) (lf 14026940553)) (lf 8781505959783715651750) (lf 5704810516) (lf 1024108)) (node (lf 13745371906056) (lf 104465551376534) (lf 123709890978005) (lf 3178785)) (node (lf 87046201075363972919820304) (lf 12953575609) (lf 130307497435301) (lf 14228185172))) (node (node (node (lf 79791760605864921497911300) (lf 105565196386356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26391030841352) (lf 7315496973) (lf 1957999)) (node (node (lf 15944596496403) (lf 14228774996) (lf 15944596496403) (lf 15944596496403)) (lf 91882494582086001678942224) (lf 14564253847) (lf 140204578824383)) (node (lf 87421711769747) (lf 34088820228122) (lf 9298167940976811344028) (lf 3227973)) (node (lf 123708011454609) (lf 55530236715013) (lf 1071984270166999206) (lf 98966247473176))) (node (node (node (lf 9887797112474236461060) (lf 12482895930) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129204227498147) (lf 1712209) (lf 62129789829168)) (node (node (lf 99516071190675) (lf 131955623329876) (lf 99516071190675) (lf 99516071190675)) (lf 8855234388183685070992) (lf 123709622493337) (lf 141304224555201)) (node (lf 2214846491) (lf 12953428125) (lf 53332622934096) (lf 3342687)) (node (lf 29139809902627) (lf 8412634141899923931268) (lf 1925227) (lf 94568469331996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132a491c2d50769 0x14cc2c2492587de 0x111c00b49278906 0x24a61ed84b8888f) (w 0x24ae2f7824d04e5 0x24b60ea81c5014d 0x1d4e393878f0ea5 0x1b42497c4490ac5)) (q (w 0x1e343b549318a96 0x24ce00184370e1a 0x24d62a285550895 0x1c3249bc4af09dd) (w 0x1ca2386c0030e1e 0xc04a870b0f22 0x1c008823c8e1f 0x9d405f86989273))) (q (q (w 0x165a49dc5f505f2 0x8bc49d493d8946 0x24fe0dc83b69277 0x170a4a0c20f0629) (w 0x29a4a1c649046a 0xc524a2c1cb03be 0x81c18a49478422 0x252e29a85809293)) (q (w 0x1c5e04a87170e61 0x1e3c38c47318eca 0x253604a805f0e4e 0x1b024a7c1db014d) (w 0x12b426649518a72 0x12a427349538202 0x89411c801692ab 0x25660d683bc92af)))) (q (q (q (w 0x17ac2ef495b859a 0x6cc2c0495d8b3a 0x12a4275495f8a5e 0x258e2a584cc92c3) (w 0x133a4b2c54d0999 0x1e443b4496787b2 0x25a604a84370e52 0x1a9a0b2c19902c9)) (q (w 0x7740a941998b4e 0x1bc444e496b8a06 0x21f43d4801692db 0x25be25680da90fb) (w 0x25c63df88df014d 0x214a459c8b3002d 0x4040a84973844e 0xbdc42b49758a02))) (q (q (w 0xbbc45149779086 0x1cea175c97705d6 0x14bc260473b8f22 0x25de20385e08983) (w 0x9ca4bcc2e5014d 0x29a4bdc2e50496 0x25fe157897d8322 0x92c4c0c39d0679)) (q (w 0x26161d086e69307 0x261e123830d0675 0x1bb24c4c3ef0b89 0x101c275498b8bb6) (w 0xd9e35a8366931b 0x1b424c7c6690dcd 0x19b405349918d52 0x11a423386d09327))))) (q (q (q (q (w 0x265e1d58338932b 0x16442cd819303c1 0x266e20388369333 0x8d44cec6530b85) (w 0x26862ce85c0933f 0xcea4d1c24b014d 0xe9405349a5848e 0x1ab422549a78746)) (q (w 0x12442cd49a98d56 0x26b61d383389357 0x13324d7c1d10299 0x4344d8c5590952) (w 0x26d634e84e89367 0x1bc44dbc56f0dd1 0x26ee11783269373 0x170a3b4c769086d))) (q (q (w 0x101c27749bd8b42 0x27061f785c0937f 0x26ba4e1c51f09a1 0x2dc03a49af8a06) (w 0x9b4137834b0052 0x2de07983168053 0x2be20880af0819 0x7960f2809903cd)) (q (w 0x26320f3c19702c5 0x271e25489c5825e 0x1d9e3848767086d 0xba617d82e9014d) (w 0x26124e4c6a9131d 0x1a6c37349cb8cd2 0x19a412685de939b 0x274608884ce939f)))) (q (q (q (w 0x274e203824d0bc1 0x275631c859f0b81 0xeda173c2e7014d 0x4ac05349d78342) (w 0x8c41fc85c493b3 0x1ab41fa844a93b7 0x17124eec4cb0d56 0x16741f789df8bd2)) (q (w 0x278e25584d093c3 0x5a4eec69d13b9 0x1cca4f2c2370446 0xc07c87070f1e) (w 0x64c06080a681f3 0x279e11882708e67 0xe6c39687870ea9 0x164245439b812a))) (q (q (w 0x1c2439f8773037a 0x98415480950e4e 0xf22384c0b304b6 0x1d560ec82f506a6) (w 0x278a18ec0f30639 0x17ac13649e38a8a 0x101c2f485e093d3 0x4bc19d49eb8b3a)) (q (w 0x104a4f7c30313db 0x7244a749f1890a 0x11a401783fc929f 0x8c413885c30b8a) (w 0x48c09e49f393b6 0x17124fbc33b13eb 0xd143fd49f987e6 0x4fa4fdc3bd035a)))))) (q (q (q (q (q (w 0x6540b449fd80b2 0x10dc388876c93ff 0x1db610482608e23 0xcda500c3f50b8d) (w 0x271448d4a03848e 0x281e28189aa940b 0xc5a504c127002d 0x13ec5024a0b81ea)) (q (w 0x282c40e4a058ff6 0x283e3548877141b 0x2454508c3db0b5d 0x23dc4d486170ca2) (w 0xc52509c6a91196 0x1a6c2e18a1583f6 0x28661c5885a942f 0x24541ed85b30422))) (q (q (w 0x1aa45098a171437 0x285e07984be9427 0x20f450cc9491431 0x236c5098a1b0bd6) (w 0x17ac2e14a138d52 0x283c50988769437 0x283e354891b0d52 0x2812509c5f70b85)) (q (w 0x1aa434e831701e6 0x284e34d8a12940b 0x274e34d89d31235 0x283c3548a0510ed) (w 0x283e1c188a6940b 0x6bc50ec0590285 0x28860978338943f 0x288e29783db0975)))) (q (q (q (w 0x207206ac0d513fd 0x96a4ffc85b0716 0xf6c2da4a258482 0x289e09784ea8b6b) (w 0xeda514c0dd097d 0xd0c41e4a2b835a 0x1dae3b58436945b 0x7ec1058a2d064d)) (q (w 0xe1c42d869f0b66 0xf6c51486a9140a 0x28be126891a9453 0xcea518c37d114d) (w 0x3b440e4a338266 0xc9c1a283890ff6 0x2814354869f01ba 0x28de2428584946b))) (q (q (w 0x27ea51cc0ed143d 0x1fea4fdca2d059a 0x6840d6859b09f2 0x170c2f5891a945b) (w 0x170a51dc69b045e 0xb341de4a3d8bce 0x194451d883d147f 0x23dc4d48a29122a)) (q (w 0x216c1be88a71196 0x29063548a05070e 0x1a6c2e384611459 0x52a516c1b3121a) (w 0xc94130804d024e 0x68451681fb12ae 0x20f416687d71482 0xe2440e89fb1476))))) (q (q (q (q (w 0x28a448a86510d92 0x229c46588f71352 0x28141c3885b06fa 0x6b450e49578d52) (w 0x20f44ab87fb01da 0xe24453881d1476 0x24543288a0506fa 0x232c47b89a91452)) (q (w 0x12f24abc6c70d52 0xdf450249fb8a5e 0x189c1c3885a9453 0x28b63548a050b62) (w 0x1fea51dc1b30779 0x281e0d081ad140e 0x274a520c24d066d 0x236c516891f0bf2))) (q (q (w 0xeb2516c6a912ae 0xcec19b812b055e 0x1abc354869f048e 0x2916124891a9487) (w 0x43c00b8a4304d6 0x1c41a8832701fe 0x28143eb88cb0d3e 0x1aa4514895711b6)) (q (w 0x28ba521ca2d03f6 0x1a408f4a2f8d52 0xe24193826b01a2 0x12d434f83430676) (w 0x1aa44ab88db140a 0x290c51681fb145e 0x27dc13389d2945f 0x28d41c4881d035a)))) (q (q (q (w 0x290c3fd8a2f0686 0x281434f8a2d03f6 0x28a4453895711b6 0x8bc50942678d52) (w 0x99c48a49d38ca2 0x28144ab88db13a6 0x1aa446588f71352 0x274e27b859a84cf)) (q (w 0x229c4fbca3f10b5 0x1aa4133883d1452 0x281c502838704cf 0x236c46588f71352) (w 0x1aa451488a712ae 0x99a364c6c90d8e 0xe1c364890d0366 0x28a44538a05103a))) (q (q (w 0xe4c19b42678d52 0xe2413346c98d3e 0x11842654267940a 0x1a7427f89578b36) (w 0x255e34e8956940b 0xe0c40e4a0789e2 0x28a6278890c9427 0xc54075821113fd)) (q (w 0x283c40e4a2d862e 0x281a507c1af0372 0x24d4507890d0342 0x23dc4d482671206) (w 0x281e35486ab1196 0x434507c4f50999 0x24d450387fb0d3a 0x23dc13389030d56))))))) (q (q (q (q (q (q (w 0x16ca517c6a91196 0x290e1088a3587b2 0x216c52189dd1229 0x1a7427a84cb0702) (w 0x28bc40e81b3114e 0x281c3fd8a05121a 0x240c35589350342 0x232c47b89a904ce)) (q (w 0xdf443b49dd8d52 0x6cc45389dd1487 0x28144868a2f103a 0x26a40d08a070ff6) (w 0x232c1338903126a 0x277635488f70d56 0x232c49a8113141d 0x240c34e88f70d56))) (q (q (w 0x2822502c6a904ce 0xd2c19b8339148a 0x13441fb83b70726 0x1f5c465869f0d3a) (w 0x282606e8316940f 0x99c4818935140e 0x26a4502887713ba 0x1aa435588cb11ee)) (q (w 0x28be51a84ca940f 0x21dc50389411079 0xe32503c6a9140a 0x171c086810113ca) (w 0x1a6c32883f509a2 0x26a43eb86af0d3a 0x232c1338903126a 0x281435488f70d56)))) (q (q (q (w 0x2794503891493cb 0x132a4f2c6a9075e 0x21da503c69d09ea 0xe0442d8a05128e) (w 0x279635489e5114e 0x279448a83f5140d 0x99c48189351352 0x1aa447b86ab1196)) (q (w 0x281618b887693cb 0x13442e380dd064a 0x1a7434d865107ea 0x99c48189351352) (w 0x1aa447b86ab1196 0x291e50484d0940f 0x24544f28a2d0ff5 0x1b22524c6a9140e))) (q (q (w 0xd0c1db86750576 0x247c34c86950bde 0x28fc16082d5107a 0x229c40e885b1476) (w 0x11841be8389070e 0x23dc4d486ab08d2 0x292443b89dd1196 0x1b241db4a4b8d52)) (q (w 0x28ec166883d148a 0xe1c19188a710b6 0x46440e89dd06fa 0x134408d8107002e) (w 0x23dc35589351496 0x240c52488770d3a 0x1aa43eb88cb04ce 0x291616a8a3a8d93))))) (q (q (q (q (w 0xef2394c7290129 0x229c42d8a4985aa 0x1aa44ee837d070e 0x240c3648a2893bb) (w 0x19d2514c6a904ce 0x1a6434a81f90ba2 0x26c0608017050a 0x26641fb8107064a)) (q (w 0x28a426584cd12ae 0x125c1be8389070e 0x1a6c4ee891f0c96 0x1f5c357869f0d3a) (w 0x99c48189351352 0x279447b86ab1196 0x281435486c9121a 0x133233ac6a901ba))) (q (q (w 0x24d434e867509e2 0x1aac46582671206 0x1aa4364890d11ee 0x1afa357c6c70ceb) (w 0x6bc2c246c78c4a 0x1d4e3a980948d93 0x97a49ac20f1229 0x185c2e349998482)) (q (w 0x27761ed88da9353 0x17924f2c0f30285 0x1a446d4a298d42 0xce415c897c9497) (w 0x121c209497d8676 0x293e3528338949b 0x1332528c5450a39 0x29562548a5389e6)))) (q (q (q (w 0x10da52bc20f04c1 0x3ac0a147718ee2 0x296e29a86c094b3 0x156452ec4a909a1) (w 0x13b4257857894bf 0xd1c4c14a6189d6 0x298e2d286a69307 0x1c72532c6690bb9)) (q (w 0x1e343af471d8f1a 0x1e3c38380028ebf 0x299e03782728e0f 0x18441414a6985f2) (w 0x48c2b384e88507 0x1ea63d480a68c23 0x279a535c59d14c9 0x93419e49e780d2))) (q (q (w 0x159421e855e94db 0x159624286868abf 0x2442537c62b0d89 0x1b02538c6310c56) (w 0x4cc19c4a738a3e 0x11f423b869694eb 0x24be21f892e94ef 0x166253cc12f02a5)) (q (w 0xeac0534a7b893e 0x1a9419d4a7d8752 0xbd44bc4a7f89d2 0xf441e9841e92f3) (w 0x2a0e34e86e49503 0x2a16024804b0bc5 0x2a1e10882071069 0xe761cf839d014d)))))) (q (q (q (q (q (w 0x2a261c981230679 0x2a2e288850f09cd 0x1a6423686070895 0x92c19b4a8d8d2e) (w 0xcdc09589a2951f 0x4a427449a38672 0x13dc4da86e88253 0x19a434b49b58ade)) (q (w 0xf442004a918bda 0x2a065408a8c8803 0x214a546c64f0d29 0x27345324a93841e) (w 0x1e1c39649cd8cd2 0x1e1e20384ec8e5b 0x25ae023804512d5 0x2a5623f865f0d09))) (q (q (w 0x1cfa54bc66f0dcd 0x2a6604a87270f1e 0x2a6e376865f0cf9 0x2a7637b86690d21) (w 0x1a5254fc20f1221 0x1fca231c46308da 0x1b9a550c7db041e 0x22043d44aa38cce)) (q (w 0x1f5c47b839c8f53 0x4bc2764aa58742 0x2aa637a89b6954f 0xcfa555c69f066d) (w 0x1ba2556c0470092 0x1ba2289c5130a1e 0x4d419c4aaf8d3e 0x2ace1d0885a9563)))) (q (q (q (w 0x29a13fc27f03f1 0x1642171c2f305c6 0x1b0255ac49d09ee 0x262c19f4ab78a5a) (w 0x2ae62b686e89317 0x177a55dc56f0b2d 0x3044bf4abd8d36 0x25fe2b386ec8183)) (q (w 0x9aa55fc5a10d4d 0x1c2c0014ac180c2 0x2b0e35a86ec8e17 0x1772396c72d0129) (w 0x15bc2ca4ac5880e 0xf22564c6f9158f 0x165a565c3a10dee 0xa0a54ac6eb152a))) (q (q (w 0x11403c4283856e 0x10261e9840880f3 0xffa2d4c3d70b51 0xf441fd43ff87a2) (w 0x15e623d857887f7 0x94a339c47d0ce5 0x11dc25242538092 0x129e23b84a6894b)) (q (w 0x1ca03ac04500e9 0x11403b4073808a 0xff61e883fc80ef 0x2b0a399c47b0e65) (w 0xfc0924ac3874e 0x123e237848e824b 0x1012245c46f0915 0xf402d44058086))))) (q (q (q (q (w 0x17601e805c80b7 0xf8a02fc03d00bd 0xf341f343e3879a 0x15a6239856887cf) (w 0xf92331c4750cc5 0x11bc24643e5879a 0x9160208244891b 0x29424bdc34712f5)) (q (w 0x17e45344a518956 0x255e2a4895694d3 0x27ca4a6c03d1299 0x29dc54049f38016) (w 0x268e1a589a294ef 0xa384c46f0e11 0x1c4c00147158e2a 0x1c4e39580948007))) (q (q (w 0x252393c7270129 0x1dbc21b40958e5e 0x1cae3c78784886f 0x1c8a393c78f0e4d) (w 0x1e443ae47238f22 0x1c2e3c8870a8e5f 0x1d8a3aec7910ed1 0x1e3439a47638f1a)) (q (w 0x1d1e3c687468e6b 0xa3a5c78d0e95 0x1df404a40038efa 0x10de3be8436812b) (w 0x1c9238fc7590e3d 0x1d643a147258eb2 0x1d3e3ac874e8e87 0x5a38ac7590e29)))) (q (q (q (w 0xf4400b43d787ae 0x10ee21d801687a3 0x5a1eac3d5002d 0xf4c00b43cb8796) (w 0x1116222801687a7 0x5a3acc7af002d 0x22bc00b4769915a 0x1df645580168edf)) (q (w 0x5a3c2c847002d 0x232c00b478d9052 0x1e4645d80168f1f 0x5a3d7c809002d) (w 0x218c00b4809917e 0x211e44980169053 0x5a3f3c7e7002d 0x22dc00b4863918e))) (q (q (w 0x5e46180169127 0x112a009c0130895 0x54225400b8016 0x112e3d9844a802b) (w 0x101623883cf0809 0x10223b7c7bb0edd 0x1ec41e5440988f2 0xf4e02583d28797)) (q (w 0x1da201dc03b0eb1 0x1eec22547598f72 0x1da63568a508897 0x1e123bec7b70ef9) (w 0x1e743c647858f42 0x1e3e3eb878e8f1b 0x1eba3c8c7c70f21 0x1f2c40447998f32)))))))) (q (q (q (q (q (q (q (w 0x1ebe3df88b28f43 0x211a3d8c7a51051 0x1e543f347b38f5a 0x1ee63e988628f6f) (w 0x5a3ddc7c31125 0x60c38440178f9e 0x1dac31782168e13 0x85e383870d0e8a)) (q (w 0x1eba3a2c3d109a1 0x83c40a47c38026 0x1a9426847c78ffa 0x1f9e34e84ce8f9f) (w 0x1e3a030c061018d 0x1342404c91b049e 0xd9a414c46d08d2 0x1a9a1b3c30b074e))) (q (q (w 0x1d6438748478b3e 0x168c30a48638796 0x186c4b448938cde 0x1f0438748ab8596) (w 0x1332456c8b511c2 0x209c38748af8d3a 0x6cc0b748b3905a 0x19bc2ee48b78a6a)) (q (w 0x170c23483fc9177 0x1cc420248bf8b8a 0xb44343473188e2 0x1f0e00a87c29187) (w 0x1e62463c05913e1 0x21f2465c0150026 0xed2528c0150026 0x1a842734a81859a)))) (q (q (q (w 0x2b3e20385dd159b 0x2b4600980150f09 0x12bc258801507a9 0x2b4e27684e90096) (w 0x1eca56ac48312d1 0x2b5e00a80130016 0x54009800b0f61 0x2b6e009879095b3)) (q (w 0x192c568c00b15a1 0xa6256ec84d10ae 0x13ba03dc2cf00f6 0x1641304a299452) (w 0x14c0db814295bf 0x29460058a5095c3 0x1a9a571c0ed1035 0xf6c2d941f183e2))) (q (q (w 0x2b9e201840c95cb 0x197c2e085dd07b2 0x167434386850c2e 0x1484295877095d3) (w 0xb44313856495d7 0x2bbe15c825295db 0x139a4fdc0ed13f5 0x204a578c1350af2)) (q (w 0x4fa579c1b9035a 0xc9c19d80dd0246 0x98412f81fb0482 0x82c2d84af58606) (w 0x2b664348ad895ef 0x1dca57cc6510c7e 0x13aa57dc48d0ece 0xf409f4af195e2))))) (q (q (q (q (w 0x81c5494afd807e 0x232e00588ca9527 0xcfa56bc89915ad 0x1c8257fc2410246) (w 0xa5403f827b0ece 0x2c3e14b018532 0xfac2f485c08f87 0x2c1629084bc9607)) (q (w 0x912583c6190b61 0x4c3c64b098e96 0x2c2e417800b002a 0x12f425f845707c9) (w 0x217a586c7270eb6 0x247a587c8770de6 0x228a588c6f30dfa 0x2c4658888a70dde))) (q (q (w 0xed2589c317161d 0x4fa58ac2c7072a 0xf94000804f024a 0x1c9c396875b0e72) (w 0xe5c1db400195fa 0xb641de4b17834e 0x21cc58dc1b91633 0x2c7637886ef10da)) (q (w 0x2c4e589831710ee 0x3cc43b8b1d161d 0xf3425f4b0f9626 0x130422785849627) (w 0x1cec3ae815d0a56 0x2c4c06681250e6e 0x115c25f44c1960a 0x1bcc44b4457897a)))) (q (q (q (w 0x9c130473791ea 0xe1c4214b1d809e 0x198433f861d06fa 0x97c15586848cc3) (w 0x2c7e1648059090a 0x2c8623784730b05 0x2c8e16383950775 0x1a1c15585ad04b5)) (q (w 0x19fa592c2c90d0a 0xaa4156825b0b5a 0x4f4260835b0592 0x2c7c1f28b250afa) (w 0x1d743b387290eb6 0x130657e8b051626 0x33433f8257027d 0x1c2c1ac835b0c0a))) (q (q (w 0x2bf458386190402 0x15f446383e48afb 0x1cc43ad87570732 0x2bf439380950e52) (w 0xe6416486608733 0x21cccb130982 0x2c741f083dd0592 0x12fc25e8b110732)) (q (w 0xf5c353439988ae 0x15a42c143dd87aa 0x1cb43b9877b091a 0x123659183e18e4e) (w 0x1f32260c1b9143a 0x50a2bec7d50dde 0x15f42604605809e 0x2c141cc81b91632)))))) (q (q (q (q (q (w 0x6e4590439988ae 0xeea330c7370afb 0x194c488473785b2 0x6240c2835a8eaf) (w 0x19841cc81a9027a 0x16b414586368733 0xd7433f86850e12 0x14f421a850b0cc6)) (q (w 0x2543bc87810f12 0x14f616c83950e4e 0x18de04a87890cc5 0x2c640d6853d0769) (w 0xb6425e84bf08ae 0xe243ff453d95fa 0x113c25d4661870e 0x1cda227c68708a2))) (q (q (w 0x1a1225dc397034e 0x14f4384c46f08ea 0x242229ec2d90976 0x24323bcc6f10dde) (w 0x1e063bc891f0df6 0x24324b6c96d114d 0x25b237fc6f30dfe 0xe643c086ff0a7a)) (q (w 0x2c8e0da81428733 0x14c57086ff12da 0x19821cccb0f0732 0x3b40dc83bd059a) (w 0xdf41c48804964b 0x2c960768b25164f 0x2ca601f803d0281 0x207212ec05904b9)))) (q (q (q (w 0x2cae1c488130de2 0x2cb6130813b0775 0xe640768b251655 0x6ac39b4399961e) (w 0xe243ec4b0f872e 0x12f4595c52f164b 0x1eda597c3170fbe 0x1c4a598c103022a)) (q (w 0x6ec3944b099612 0x2c541de81ff0e16 0x1f7c18a80e701ee 0x28ec3ec8b2f0712) (w 0x1fc43fb82d9161e 0x1bcc37886ef0fc6 0x1fac3c987e50ff6 0x2cbe0d983b6961f))) (q (q (w 0x222a1ccc399161d 0x1bc437788851636 0x2c8a587c7e1111e 0x62409e4b2380a6) (w 0x8042d84b338352 0x21e4379888e966b 0xef21ccc399161e 0xb644214b0f95e6)) (q (w 0x159c3724b3785a2 0x2c9c0d7852f0b02 0x99c2bd8b0f114e 0x14f259cc38906fa) (w 0x2aec44e453d9646 0x197c59c853d114e 0x2cdc343867f08fe 0x1b441be83870c2e))))) (q (q (q (q (w 0xe4c373453d84ce 0x195c3218ad89577 0x15b41c98a81107e 0x11fc32f85970dce) (w 0x2dc343867f10da 0xef259cc61705b2 0x2dc42f4b3b8372 0x2dc4fd8800967b)) (q (w 0x2c6c59ecb3d0706 0x19fc32f8984967f 0x217c1c0883f05a2 0x1b4405b86171672) (w 0x2dc59f8b3990ee 0x2c9a29ec2670a7a 0x2c6c42f4b3f9636 0x2cfe59f88010706))) (q (q (w 0x1ca413081fd0e15 0x2d061de81b50276 0x201c40684bb162a 0x2c9c3308b370f2e) (w 0x2ce41be83870712 0x3b407180f1167e 0x14f6133853d01e6 0x2c3c16689fb0cc1)) (q (w 0x2c9a587c57b0712 0x205a587cb0f13f6 0x20645408393131e 0xe24133881d0cc2) (w 0x1ba42b68adc931f 0x216c42b88510c76 0x28ac1de8393059a 0xe1c133898f035a)))) (q (q (q (w 0x191457b889e95bb 0x2c3c56e88a31086 0x1b4430b838706fa 0x19144294add84ce) (w 0x116c5804b0f90ae 0xa642d981ad009e 0xb3410583bd04c2 0x193456c883f0a0e)) (q (w 0x219c437863b0c96 0x185c05b8b2310e6 0x12742cb445b9626 0x21b4572856d10ca) (w 0x21bc41f8b3d0416 0x19143268ad908b6 0x2dc439863b0c96 0x99c05b88770da2))) (q (q (w 0x1d5a22dc53d15ba 0x263c59347578c9a 0xb341cb8b40931f 0x217c41f8b151502) (w 0x219c40083830716 0x3cc4c787a310c2 0x116c07880e301da 0x2c56d445b8a7a)) (q (w 0x2444473864b002a 0x2c00980168a7b 0x19444c7c8ef002a 0x125c2cb4adb8c8a) (w 0x2b5c32588a295bb 0x2ce616782609603 0x200a29ecadb0a79 0xe2443c8b3712b2))))))) (q (q (q (q (q (q (w 0x217259ec37d070e 0x2cf659e8b3f816e 0x21e4420895b1005 0x2d061be83870712) (w 0xc725a1c6450da1 0x2d0442e831d841e 0x2cf44458b43110e 0x116e1cc845b0cea)) (q (w 0x1fc45408393136d 0x1f743ec82cd1476 0xdf41c383890fc6 0x2a865508314967b) (w 0x2cf62d58b3d0fbe 0xdf43f18abb1501 0x252433f87df0cbe 0x185c32987dd05a2))) (q (q (w 0x1fcc5a186d10fee 0x116c3fd8267167a 0x237c3e143998732 0x1f0e0d68a4888b7) (w 0x204255dc0eb062d 0xe2444d884f12b6 0x204259ec37d070e 0xc5c42780eb0716)) (q (w 0x2cf443589491683 0x1ee21ccc3990fde 0x23cc00a800b0026 0x18de1558636967b) (w 0x1c3409c815b019d 0xe5412183bb165a 0x122c3bb87730e4e 0x13c02986370d0a)))) (q (q (q (w 0xb6456f825b04c2 0xce20adc435085a 0x10b61a082438742 0xcda31bc1230606) (w 0x1dde18183410742 0x4fc596c0cd06b9 0x1cc44634b4581c6 0x115c25f8001168f)) (q (w 0x16744ef4b4995c2 0x277e25f891907b2 0x82c33f8b070cc5 0x1fa5a5c2d10c4e) (w 0x9ec14a82970412 0x2d36168842f0c3a 0x97a227c62d089d 0xf9402c89fd15fe))) (q (q (w 0x1dc40ad84bf0412 0x2a041c98b1b089e 0x1e245a5875b0e2e 0x1c9c3908b4d012a) (w 0xef40da8b150976 0x2bda0adc2d112b2 0x28944f5444f8c4e 0x23644ef891903f6)) (q (w 0x242c5a489df963e 0x113c48988a50df2 0x248416887d111e2 0x277c5a38b0c9693) (w 0x244c10688f10fa2 0x3cc5708319041e 0x130437b88a493bf 0x23c43e884571242))))) (q (q (q (q (w 0x2482260cb05123a 0x97a586c90b0dea 0x1bdc4904b47848a 0x69c1dd4b4b914a) (w 0x94415f4b4d872e 0x246413b8a7d0cda 0x1f4c479835f1242 0x7a412f4277814e)) (q (w 0x2d3e38682bf84c2 0x56c07180f10276 0xe1438988590606 0x25641de881b036a) (w 0x1f440adc2d9162a 0x2dc43a88f1118a 0x21640768b4896a3 0x22941bd83791036))) (q (q (w 0x2d2605b887516a2 0x2d461de81b91619 0x247459184c11619 0xb3442c838515c6) (w 0x247405b887516a2 0x2d2448e8b4b1692 0x4f431b89208983 0xdec40d80ed0346)) (q (w 0x229231bc0b710ea 0x22342608637162e 0x13061cc87f91202 0x1f4448e84bb02b5) (w 0x2dc43a88f1118a 0x12320adc7f9111a 0x15bc48581b9160a 0x101c2ee869b0dca)))) (q (q (q (w 0x23c43e888d90bda 0x24843348b230cee 0x24f453e86ea891b 0x6e44858ae38ade) (w 0x2464334848d143a 0x1f4c47984571242 0xa4c22f807e88af 0xa4e0fe8279052a)) (q (w 0x223222fc5a10b8d 0x13040ad87f908ae 0x9da22bc3991202 0x23cc48c8a910942) (w 0x248446c81850fa6 0x2d3450e813d0582 0x115c0be8397034e 0x13040ad87f9111a))) (q (q (w 0x21620bec3991202 0x6e41de82cd070a 0x24643348ae31216 0x2dc43a87d311e6) (w 0x9de3fc80ed1036 0x248222bc1b50e25 0x13040ad817d04ee 0x206a0adc3991202)) (q (w 0x277c4fd887506f6 0x242c2b78a9482fb 0x21d20bec3a102fa 0xf241a08277816e) (w 0xb0431b817c891b 0x240449083a1091a 0x5f648e88a50ff2 0xc0c2468ab105d1)))))) (q (q (q (q (q (w 0x1f4c47983a10682 0x18de027876c891b 0x248424682770ff1 0x56c0be88a50ff2) (w 0x56e26083991202 0x20844fd83890ff9 0x20f43788833016e 0x5f641887db1076)) (q (w 0xe2440f87c30ff9 0x9de05b8821070e 0xe661be80b71041 0x9dc41288310fb6) (w 0x9de41887db1076 0x27ec1c98ab91065 0x18ec3fe8b0b1456 0x99c36883890c96))) (q (q (w 0x123605b8821107a 0x20e424683991049 0x20c43ed883b04ee 0x12bc353417d82fa) (w 0xe6616a881e84ef 0x26da246c5750dc9 0x56c0be44c18742 0x22e43e2896882b7)) (q (w 0x21144b4417d91ca 0x25a23b6c84b0f3e 0x8624efcafd1626 0x1040f487130e8e) (w 0x3c409d825f04c2 0x186c293870913be 0x1afc360862b0c52 0x12ec1de81b5162a)))) (q (q (q (w 0x213a0f4c2d90d8e 0x204435f862b070a 0xc440f482d912b2 0x16742f485c28433) (w 0x1d1e1f284be8977 0x2a5623784750cf9 0x1d1a55ccb1d07c9 0x6141af47478eb6)) (q (w 0x1d9c3a3435f8312 0x11bc239857e8e8f 0x14dc31486bc88e7 0x2c761c28804961b) (w 0x4543dd4b499086 0x1d1a5a5c8130206 0x1ffa3a3c04f1626 0x2d245a6c37b06f2))) (q (q (w 0x1afc360862b0a72 0x2d4e160867e96a3 0x1afc3158379109d 0x8645a8889b16ab) (w 0x123c2094b5182b6 0x4398877300b2 0xd6425f83970e4e 0x2142000cb2315fa)) (q (w 0x215a5abc813070a 0x20725acc819070a 0x1bd442d8b5b870a 0x2d763118b5716b2) (w 0x238447686f511e9 0x2d860da83bc96bf 0x22d44b44b6385ae 0x23044b44b658f82))))) (q (q (q (q (w 0x23244b44b678f9a 0x2d9c37a8b698faa 0x2c5c5af8b6316ca 0x14b422e852716ba) (w 0x2c5435f86c10a72 0x227437a88a696bb 0x2d7445186c10a5a 0x2d7e37b890c96bb)) (q (w 0x1be448f4b679212 0x2d9e2968b670e02 0x2dae31a84370f05 0x1b025afc70116bd) (w 0x240a5aecb5d16ce 0x2db647c8b678dea 0x23e429a83851021 0x188c42789030dea))) (q (q (w 0x2db25b7c6bf0d82 0x11745b787710a46 0x2d8c35f86c10e2e 0x1ef444d8b15162e) (w 0x240a5b6c8dd1162 0x23fc5b68b6f8dee 0x2d460ad8b5116ba 0x2d7605b81e910bd)) (q (w 0x14b443686f910ed 0x2db65ae80b70d82 0x14b443686f510ed 0x2db405b86c110e6) (w 0x2dc60ff870a96db 0xb1c58b83150e52 0xef407080ef05ae 0x1afa5b9c1b9062e)))) (q (q (q (w 0x2d9c47f4b758c36 0x1ef45b988f916ea 0x23fa5b3c8dd1162 0x2d9c44d8b7516de) (w 0x3840778b7096cf 0x2d8c18b83150e52 0x2dbe44d8b15162e 0xd741ad82a704f9)) (q (w 0x1c343a8876b0a16 0x3bc0ff845d0006 0xc5436086bf01c2 0x21ac5b38949062e) (w 0x2db43de88b111ba 0x1f72001c15b16a2 0x1d46315827d870a 0x1b0429c87d90d7e))) (q (q (w 0x1fdc37a87fa96a3 0x1b0429687f116a2 0x186c37a87f696a3 0x1c543f887710ff6) (w 0x7fc296845d0a4e 0x1b0435f80e701ee 0x2d443ef8317062a 0x1fbc3f587930fca)) (q (w 0x12fa001c15b0006 0xab44b44b5187b6 0x169412785de96cf 0x221437a888e96db) (w 0x1afc0ad4b738a5a 0x6b41c2880296ef 0xb6431583bd1082 0x2de45b9888a96f3))))))))) (q (q (q (q (q (q (q (q (w 0x56c43c8b770d82 0x2dce00187e11106 0x14b444286f9111d 0x1bdc4474b798d7a) (w 0xde44204b7b9116 0x2dcc5bd8b790c56 0x2dce001888302b6 0x2dcc42e80b70fc1)) (q (w 0x2c72001c0031106 0x7a431588430a72 0x2b8a0f4c6c10622 0x201c4b44b1d8cd2) (w 0x5741ae4b738f2e 0x1cf4000c00101c6 0x57639686030c3e 0x14e4425879f0eda))) (q (q (w 0x1cf629b85270a5a 0x20343cb815d16e5 0x2c5458b873d070a 0x14b429c81e916c6) (w 0x2ddc5a485370a4e 0x23320aec15b0a72 0x170c1ec85f3081a 0x104584473d8b8e)) (q (w 0x4ec15f825f1693 0x167447449df93be 0x11c4237873c96f3 0x96c12083368e7b) (w 0x2de439e81fb0642 0xe4c4ef88ed0606 0xb34540817d077a 0x5f65b18b15162e)))) (q (q (q (w 0x1cf60a18a1d0e8d 0x38c07882930e19 0x1c5c0df82c30e7a 0x1dc43a187250ed6) (w 0x5fe0bf835a8e87 0xd623a3c73d0306 0x1c3413c835d030e 0x1dac3a380e301e2)) (q (w 0x8245a287148e8f 0xb3c15f82610516 0x1dc43a3874300a6 0x5f444b88910f56) (w 0x14dc0ae86310c46 0x185c29c852d0a4e 0x5760ad8b7703d2 0x5f633386b10dc9))) (q (q (w 0x5760ad815d0d81 0xf944fe81811439 0x1cf43a0875b037e 0x7a6589875d0ece) (w 0x13c0df8181027d 0x1d743a0873d03d2 0x171a0c0c4bf1626 0x6fc59441e9846a)) (q (w 0xa9412d408f811e 0x18c45a641bf8556 0x1c32152c9510d7e 0x4fc1458209165a) (w 0x2c402982bf04c2 0x2bf43b5873d0302 0xdec40640b19626 0x2d3431180b1027f))))) (q (q (q (q (w 0xebc29685270a6e 0x12f415289510d7e 0x23c3a387428303 0x2d3a047c75d0e82) (w 0x23c0448053059e 0xdec40340898ed6 0x23c09f8088811f 0x149c29b8b4d0c46)) (q (w 0x38c4a883af0a5a 0xa940c086c101e2 0x23e0ad815d0d7e 0x237c4818b1d11f9) (w 0x148c09fc8f90f7e 0x1174458861f12d2 0xf820aec7bd11ba 0x1ef40dc814300b2))) (q (q (w 0x2c5c58a813f11ba 0xd720c0c8ff16c6 0x6041c2881102da 0x213c31a84350c06) (w 0x2c5404a878308ba 0x2c5c3de88dd16c6 0x40c3d7416d9136 0xa2c1304181822a)) (q (w 0x33c1ae81390517 0x4e6149870a819f 0x33c1ae813b0515 0x256428586370272) (w 0x188c1668969077a 0x1ca4458815d02da 0x1c8435f86c108ba 0x23745b18b150e4e)))) (q (q (q (w 0x226c47f8b170f7a 0xc0ad889b0432 0x14d440840cf811e 0x23fc09f837b0d82) (w 0x56c04780cf16aa 0x1d443ec408f8006 0xe5c0bf83b6819f 0x2b8c09a89928273)) (q (w 0x1fb43ca8303067e 0xe4c12f87fb0482 0xb5c1de83b5015a 0x2c543c989690152) (w 0x4e43f587e50fe2 0x4fc311827c827f 0x1f6435f80cf0fee 0x14dc293852d12a2))) (q (q (w 0x33e3f787e30d82 0x1fbc4a8837b0fb1 0x56c001808f019e 0x180c30f8000811f) (w 0x2c5c39489690e76 0x149c29b8b63162a 0x2184433885f0a5a 0x254436086bf0f46)) (q (w 0x21aa000cb5d016e 0x1ef445888dd16de 0xdfc41f40018002 0x38c0788088819f) (w 0x254431886230162 0x14dc293852d0d7e 0x219c40080cf0d82 0xebc4a880b710c2)))))) (q (q (q (q (q (w 0x2260ad808f0002 0x213c075837f1021 0x21ac058c949062e 0x23c0ad80010112) (w 0x186c58e87f68003 0x1fc43b587fb0fea 0x14b429385370e1a 0x1afc07380f703fe)) (q (w 0x1f7c18b83150d82 0x1f943c987eb0fda 0x23c00087950fde 0x104a000c00302b6) (w 0x2ae425f4003880a 0xaa412f80590276 0x1d9c0d3875b12d2 0x188c31883bd076a))) (q (q (w 0x200c1c28841059a 0x1afc29c85270a6e 0x21ec3d3815b0d82 0x220c43c8b6310fe) (w 0x200a044c0010fc2 0x56c044837b12a2 0x1f8459f80011106 0x250a000c0011106)) (q (w 0x40c3d040898b3a 0x101c468408f902e 0x236c24e89d2827f 0x23845b2415d921a) (w 0x5fe1c986ea82db 0x86625983090d4d 0x263213ec2d912b1 0x23a145c1330962)))) (q (q (q (w 0x1e12047c817022a 0x33c40042938472 0x21441bf8812819f 0xb3e31586be854b) (w 0x2bda1f0c5270d81 0x1a84267450b8c62 0x1c862b789548c6b 0x18d61f786350b89)) (q (w 0xbce179849b1519 0x1c6e1f1872f0e35 0x1cee186830f07a1 0xd7a39ec47f0d25) (w 0xd1419d427984f2 0x188457b435f8606 0xce412889d88c43 0x1d0e1a4839d066e))) (q (q (w 0x1d1e02780e90285 0x1d4629f856d0b29 0x1e0e2a484970b35 0x13343cac03507fd) (w 0x18442c047bf8996 0x83c18c4611827a 0xb9e17c82e69107 0x2d0a4a1c1ab076d)) (q (w 0x16742f049938cea 0x88c11b844693a7 0x277e1688ade93b3 0x1a12546c6270cfd) (w 0xdc1fe4ab9890a 0x2b562448ad495c7 0x444267802f02a1 0x2c4e2d186a695fb))))) (q (q (q (q (w 0x132a58ec04d0825 0x2b8c2e04b2d8952 0x1a940cf8ab095c7 0x298627684eb14c2) (w 0xcfa59fc4850b05 0xce25a2c30d049e 0x1a845134aaf955e 0x1a9436d8338969f)) (q (w 0x2d560978a2709da 0x2d76015803304e1 0x2a261db8a890281 0x2aba455c8ab0d7d) (w 0xc5a0c9c18f0326 0x2abe394870b01c2 0x2d9606e851f0999 0xef2189c0eb0625))) (q (q (w 0x1daa5b7c2d70376 0x1b0435f845d0a46 0x2de629186c096ef 0x16ba5bdc1fb04d9) (w 0x3740a14b7d8c4a 0x2e0608c896496ff 0x2e0e0dc852d0b01 0x1b025c2c1fb0b89)) (q (w 0x1afa5b2c31716ca 0xbbc34846238c46 0x2e263348888970f 0x2e2e2b786f50dc9) (w 0xf9a535c5e714d5 0x68409e4b8d803a 0x70e0e180a6971f 0x2e4633285a30bbd)))) (q (q (q (w 0xd3617b834d04d9 0x2e4e33285a31589 0x2e2a0e1c1d30385 0x179c04441d38cd2) (w 0x2e562f389a08113 0xc5a5cbc2050e19 0x1bbc4e44b9981ca 0x103e202840e9393)) (q (w 0xd2c097856f14fd 0x2e6e44784f9049a 0x208c1de81ad0fc2 0x2e7651d8885041e) (w 0x21f25cdcb9b1109 0x9ac093830d00ca 0x9341a5833d066e 0xe4c3f082c103f6))) (q (q (w 0x2e6a5cfc8891046 0x1f845cf83b70366 0x22245ce831701d6 0x2e6e18a820f1046) (w 0x1c824e3c501138d 0xe8c3734b9d880e 0x1d6c1f143a38ce2 0x251c4204b9f8e0e)) (q (w 0x21e65cd88790702 0x1dac294c5290d81 0x1c3435f862f0c3e 0x81410a831701ca) (w 0x21fc43c888d062a 0x1af2072c7a710f6 0x13d44b048798c4a 0x4ac19e487b825e))))))) (q (q (q (q (q (q (w 0xbd4172839d014e 0x187c35f4b9b86a6 0x4c005811c9743 0x12cc069851c9747) (w 0xf4c023893681a7 0x2a0c2774937888a 0x2a0e23c847b08fa 0x178a13bc6b304ed)) (q (w 0xed25d2c5f1080e 0x203c4654ba785b2 0x87c1e985e0901f 0x28ca465c59d0462) (w 0x3ac3f74a33861e 0x2f41384ba981ea 0xc341e94bab84da 0x10060178400975b))) (q (q (w 0xae0a7802b02a5 0x2ebe186824f0675 0x2ec62b686b30dd1 0x50a4b1c4f112c5) (w 0x2872028c0ef00a2 0xa843874bb38372 0x6ec1d8835903d6 0x2ed603782748e1f)) (q (w 0x2ede23e847b0dc9 0x2ee6022804904e5 0x1334265810707a1 0x2ef620384249777) (w 0x2efe45082d510a9 0x2f0644d82d5109d 0x2f0e3c881031029 0x2f1610e822d0f1d)))) (q (q (q (w 0xcdc139806f0739 0x93419d406f9772 0x12b406884d0978f 0x45c35084d09793) (w 0xc345014bcb93b6 0x2f3630686a69407 0x2f3e136802d04e5 0xcda5e8c1fb064d)) (q (w 0xc025e9c24b0752 0x1612180c26d1756 0xc9a5eac1af0a6a 0x280a5ebc3090206) (w 0x12419d4bd98726 0x119c1ff4bdb808e 0x2a5eec4cf099a 0x2f2c2cf85570a8e))) (q (q (w 0x13ba5e5c9db07f2 0xf525efc6ed066a 0xc9a5f0c21d045a 0x2f8e2568be10d4a) (w 0x210a5eac48517a9 0xe9c3734be58716 0x4545e14be78d6a 0x66c19b4bc3902a)) (q (w 0x121c20a4be98676 0x2fae5d08b76890f 0x2fb6258813309dd 0x2fbe2d282490bbd) (w 0xf5a511c0ed1445 0x132c266803501a2 0x2eac03a827097e3 0xe7455880a697e7))))) (q (q (q (q (w 0x26c03a897a97eb 0x2fdc016826c97ef 0x25ee4bd824b05ca 0x13ba5fbc6a317e9) (w 0x274a5fcc6a50666 0x45c52f49d38bd6 0x45c08287b097f7 0x9342f8806e97fb)) (q (w 0xc3c3d8406f8d46 0x17dc4f34bff861a 0x17c4037897693cf 0xb945fb406f849a) (w 0x101c03785e105ea 0x2b02037c5f1049a 0xc2c19b42e58452 0x2b0612689d292ef))) (q (q (w 0x16642c881d5125d 0x24be3398409093e 0x1e3a253c461094d 0x2fde47b80150026) (w 0x8561ef82150b65 0x300629f85490029 0x1ca601c3ef099d 0x2ec03b4073817e)) (q (w 0x301e1168326980b 0x2c5fb4c09821e 0x6ec3894bf791ee 0x302e1da83bd072a) (w 0x2942204c04b0811 0x213456848819102 0x22ee2d188ba94a3 0x2c3a449c6b11125)))) (q (q (q (w 0x1bfc4b647578eae 0x2b4631f8ada92db 0x60256dc10b1661 0x2d3406741818232) (w 0x2c3e3228b94819f 0x1cc2598c5ed1725 0x167458140438086 0x28f62ce8a3c8e63)) (q (w 0x64a172c2ed05c9 0xd1c4bd41938756 0x232e2f588ca92f7 0x27ca4e2c4fb1389) (w 0x2f6c4be49e793ce 0x22ce3cd88b292fb 0x2da24f9c80d16e5 0xf345cf4b0391ea))) (q (q (w 0x2da63508bf0969b 0x218a037c34700dd 0x11bc56a48638076 0x24be025892e95ab) (w 0x178a455c2dd1155 0x258a5b9c47908fa 0x26c49749638952 0xd4c035814a8137)) (q (w 0x19d42a286d086a7 0x2e4e35085c0925f 0x18f6327863d1679 0x165254cca990379) (w 0xce25cac56f09f2 0x1c7c3b24b9f8692 0x177434d89848e3f 0x8340ff870c97e3)))))) (q (q (q (q (q (w 0x111c22286b88e1b 0xad41d64c0d87ba 0x303e5f4833703f2 0x18bc608c5310d89) (w 0x1cb439c81249827 0x4a62588128982b 0x18e42e14c178ade 0x1994333891a9833)) (q (w 0x2a8a60dc6150ccb 0x18c45084aa38d62 0x307e34d86e8983b 0x1a42610c40909dd) (w 0x1f3a611c69708ca 0x1d241224c2587f2 0x38e07184bc8e93 0x133a613c0571499))) (q (q (w 0x52614c3f1022e 0x2422615c6410caa 0x2802616c83305b2 0x2082500c2230caa) (w 0x21ca617c87305b2 0x243a54fc839153e 0x1a9a618c871041e 0x51c19b4c338952)) (q (w 0x1fda0a3c24f168a 0x30d647f8873016e 0x30de47d80f30fe5 0x13ba61cc6f3176d) (w 0x2b0c47b4c3b8d42 0x23aa61ec47b08fa 0x1bbc5db4c3f96e6 0x23aa620c8f70d52)))) (q (q (q (w 0x310e23c88f714d6 0x23aa622c5ef11d5 0x1bdc47b4c47849a 0x312e37a88f69893) (w 0x1baa169c2d312d1 0x1a845ef4c4d8742 0x23ac5328b730d36 0x11e423d847d11ee)) (q (w 0x11f46264b7391de 0xcd42f24c4d88f6 0x1bac5db8a830d36 0x11ec23e88f711d6) (w 0x2dcc3458a8388f2 0x3124541468b91de 0x31044794b7391de 0x2dce5b98898976f))) (q (q (w 0x11e423d84f512a9 0x11f434d85e49883 0x31144774c4f88f2 0x31461668b3a988b) (w 0x141408d8233064d 0x4bc197884d0ede 0x13bc273850b049e 0x239c2f68c4f17da)) (q (w 0x11ec34e8c4311d6 0xcbe181857b08f2 0x31041db81b90fd9 0x1bb41c98ab711be) (w 0x23dc622882f065e 0x2dcc477847b08fa 0x21366258a82865f 0xcbe477832f11c6))))) (q (q (q (q (w 0x20ba426c84d11dd 0x23ac47385ef1282 0xcbc43488ef1886 0x11ec2788954865f) (w 0xcbc5db486988f2 0x311c61f432f91de 0x17740978c3a91bf 0x11e423d847d11d6)) (q (w 0xd141934b73865e 0x237c17e4bb78606 0x276052809d075e 0x27604e8c491131) (w 0xb041788b3b1131 0x213404e88e30fda 0x23bc197868f0d26 0x2dcc23e84770d16))) (q (q (w 0x2960d78a58813b 0x2dd45bb80e10e19 0x12b41ea42fd862a 0x11de1128239065f) (w 0x11ec23e86a90dd9 0x21361c988f70d17 0x23cc4268ba70139 0x23cc61c88f6909b)) (q (w 0x23da426c84d1132 0x2136479884d0d52 0x11e423d847d1451 0x11e423d84ee91df) (w 0x5a406a80d91453 0x28e22080a306ae 0x28c06ccc3d1101 0x28e22084390886)))) (q (q (q (w 0x220623c847b17d9 0x14ee314853b0d89 0x11f447b83a10dd9 0xe4c5d34b7388f6) (w 0x11f447b86ed16ef 0x2dcc44c809d08f6 0x110c21c80d888fb 0x163c00040d98882)) (q (w 0x4bc27388690b16 0xd5c5418a290e0a 0x11e423d83af01b2 0x213435d82550cee) (w 0x36623e869d013a 0x45c0bd803109a1 0x28c1e382550002 0x1be44718a5b101e))) (q (q (w 0x226435d86b9189a 0x1104221884d01b2 0x1a74514812f0872 0x11f4627824f0ede) (w 0x2132051c88111d6 0x28e61e80a314e6 0x28c41785eb11bd 0x1b1c47340d991d6)) (q (w 0x20ba04ec09d01b2 0x4bc47740a38146 0x28e0518c4711d6 0x3660dd82dd0779) (w 0x29221e3c3d90845 0x24fc47144398372 0x1a2c37888990726 0x28c47b87ed0de6)))))))) (q (q (q (q (q (q (q (w 0x27604e88f31506 0x285c18c83d91709 0x143c5b440a381e6 0x26344aa8af1008e) (w 0x1694350840709e6 0x15142aa880e8883 0x151c59e44438ab2 0x11e6480881b0aae)) (q (w 0x11462c084510b05 0x247223dc3ef09a5 0x11f63ab88590c92 0x162e26680350e75) (w 0x29622c7c31d11fd 0x163c488468b835a 0x1ae627989248b1f 0x9ce05f80c504e5))) (q (q (w 0x167446589e717e5 0x13344ca87948eaf 0x4d419e476f8996 0xf1604e8979078a) (w 0x1e5626580350999 0x1d5a3f6c3d914bd 0x81410b47578bd6 0x232c4f4482f9742)) (q (w 0x21a61ec84d2909b 0x18c1f684950851 0x220631285b08853 0xfb45de4899841e) (w 0x14b443c48df80d2 0x167432489c091c7 0x23ae04e892c91cf 0x2512053c09d014d)))) (q (q (q (w 0x2744a748ef813a 0xba604e82e891e7 0xb8a47bc09d12f9 0x2744d142e3813a) (w 0x251604e89a6925b 0x3024a7c09d14f9 0x2741ce40c1813a 0x5604e8014873b)) (q (w 0x4a4bec09d15a5 0x2740054013813a 0xb9e04e82e68017 0x70a3a1c09d0e85) (w 0x27453041c3813a 0x269e04e8bca9347 0x2e8a50bc09d17e9 0x2745cd4a29813a))) (q (q (w 0x298604e8c0094b3 0x25e253ec09d1855 0x2740374979813a 0x153425486b880df) (w 0x2a0e13e891e813b 0x170c569c6170d7d 0x24725b9c69b0456 0x185c2e14b859632)) (q (w 0x2e8e05b89009737 0x4dc1888b1b1869 0x2fce05b88309797 0x14242b44bcb9796) (w 0x2a4c40f4bf58b0a 0x3ac50e4a87950e 0x2c2a600c8d5102e 0xe2c4894c2b8d66))))) (q (q (q (q (w 0x2a1e1078a870f8e 0x2cf261ac55515ad 0x19dc5e54c398d62 0x1b9404d894e9877) (w 0x26e025856f136e 0x98261ec6690bbd 0x2e6a61fc207059a 0x8ac2e24b9b83f6)) (q (w 0xe4c1db4c418b3a 0x31160c68b3e9887 0x6240a04c47955e 0x312e4a088fa9893) (w 0xc744814c4d9062 0x10a627c83d122a 0x12419e41a98352 0x2dc4814c53808e))) (q (q (w 0x315e05b889a98ab 0x20ec489831d1201 0x313605b8c4c863b 0x15dc62cc66d014d) (w 0x316e4a786e90dce 0x3176023804b09d5 0x249448a820f145d 0x12a44aa8af10a1e)) (q (w 0x4f262fc91b080e 0x48c62f890301e6 0x6e448d84071346 0x1a5a62fc8a7121a) (w 0x11fc16085d30bb6 0x104c1de8a89123e 0x26c42018703118e 0x48c481881d1346)))) (q (q (q (w 0x5044f280dd01d6 0x317c46d80591766 0x229c48681b91236 0x17a42ce80a28e07) (w 0x240c0798883122a 0x2aba4f2c91b09e6 0xedc16381ff0312 0x1441de831516c6)) (q (w 0x279446d80590282 0x1f5448681b90e06 0x1c0e45388f51192 0x1a9c18c859d1269) (w 0x1e5406e86af0e76 0x1f5c2a58963165a 0x24d627884a91236 0x13c449a8b651241))) (q (q (w 0x20f462a87030952 0x1c0e09b831106aa 0x15542ac88bb1451 0xfbc35c85e9099e) (w 0x24d620384f30952 0x133c40a87c71469 0x4f406e80eb1362 0x2a260dc89e58952)) (q (w 0x168c2f283330d4d 0x28bc2aa8ad70cde 0xcce354889f041e 0x28bc2ac83131025) (w 0xccc5448905041e 0x25540918575126a 0x4dc1888407131a 0xcce38184f30952)))))) (q (q (q (q (q (w 0x133c28f80dd0c21 0x13cc25483ef0d72 0x3ac40b4a898372 0x30c451788830ab2) (w 0x22844838a89121e 0xc4425484f30666 0x192c249868e8667 0x15d449a89e49513)) (q (w 0x13cc27584e70246 0x266c0dc88370952 0xc4419988251066 0x297a199c703026e) (w 0x3ac00b881907f2 0x2ecc186830f01ba 0xe3252fcb1b11ae 0xd8434885590536))) (q (q (w 0x27243348b430b86 0x297c37785e70c8a 0x1aa418884a90d4e 0x2fec402429b8b3a) (w 0xc3c3d983f91576 0xa6c25486a7061a 0x204a14dc59d0d52 0x1eec1fc868b17f6)) (q (w 0x12a4353830d061e 0xa6c44e88d100b2 0x1fb214dc6a90b3a 0x220c2d9880b01ba) (w 0x235c469827d041e 0x20643f685b28d17 0x3ac58c8911153e 0xc443458bb301ba)))) (q (q (q (w 0x2504469468b8372 0x235e62189c88fdb 0x2012345c1b90d16 0x220c59b80eb0716) (w 0x2c0252fc20f15be 0x2012580c8a30c76 0x2c044c88559014a 0x228c33486e50aea)) (q (w 0x225402c8a5f1622 0xa6c354868b113e 0x2142345c7030666 0xc4c409838b187e) (w 0x2274468820f00b2 0x1c0c14d868b120a 0x1564600429b8666 0x6e448b86ef1686))) (q (q (w 0x1aa445089071636 0x1a2e14d83330e06 0x1a2c52fcc310629 0x291a14dc3110536) (w 0x2c3c41c8a370a3e 0xc34187878d07f2 0x12a441b859d0d4e 0x63410288b28d17)) (q (w 0xc5406c82cb01c2 0x6e41de8317076e 0x1460dc8051167e 0x20d402888d71071) (w 0x20ac0dc88370d16 0xccc14d88251066 0x2702028c7030d52 0xa6e2f4859d15a6))))) (q (q (q (q (w 0x13cc199ca09099d 0x1a9a345c3ef0952 0x11f42e348d78616 0xb6442c83f9046e) (w 0xc3c1de8a3f0f72 0x1342523c5ab061a 0xc3c3be83f9022e 0x10425d9c80b061a)) (q (w 0x5041ec81890086 0xb1c06e84d1076e 0x1641de831705ae 0x1df600a877c97f7) (w 0x13441fc83f50026 0x9dc358831701ba 0x2fec55d8bb30d4e 0x11e2618c4a90372))) (q (q (w 0x16435380a50d62 0x147c36088d9148e 0x12d42ce84a91862 0x2fea523c1b90d16) (w 0x235436084a90a3e 0x6e43458a471232 0x107c6148072948f 0x17a42798407084a)) (q (w 0x235a5fdc4a907de 0x2dd445148d78d6a 0x1c3430b876b147a 0x14c429180e103f6) (w 0x1b0418b83150d7e 0x22443d588a51142 0x291e3818a47112e 0x2c5418a81ff1159)))) (q (q (q (w 0x3bc070813916c6 0x12a446b8885062e 0x291c44e89070b3a 0x28ba456c0510e06) (w 0x13cc0758a4788f2 0x83c4418b310952 0x6e425a8913170a 0x30c62798b64970b)) (q (w 0x2e165c28c5f8952 0x297a630c5ed14c9 0x2e165c28c638622 0x2aba632c9411225) (w 0x83c0ff81891172 0xc5459481411642 0xef416b82c7076e 0xc5c07787ed00b2))) (q (q (w 0x24120c4c1b9170a 0x1440c487ed9282 0x250444f4189915a 0x6264568189155f) (w 0x185c4558a3d1071 0x1afc0fd85310a46 0xef409c83150d82 0x1c0c2ce88d71046)) (q (w 0x6e43cd8827105a 0x22b62548837104a 0x2e1618a8b9717d5 0x2e5e18b80ef01c2) (w 0x20ec41988ad106a 0x62441688270f36 0x101c535405180a2 0x1cf4209418991fe))))))) (q (q (q (q (q (q (w 0xef442782c10c92 0x100c4678059147e 0x29ac33485e70312 0x2f2c61d80b711fa) (w 0x31340dc80510e06 0x315c0288bf300a2 0x2dc47c418980a2 0x14602881890e7b)) (q (w 0x62633485ed0d1d 0x97c02082a91611 0x60c09d81ff115b 0xef418b8b63062a) (w 0x2c2616c8709174e 0x2f2e37886f51239 0x165406881770239 0x152c4b184e90f2a))) (q (q (w 0x3462b784a909e2 0x34447e866911fd 0x5de2b786a90dca 0x30ee37583350bbd) (w 0x16742f3866909d2 0x246448e84a909e2 0x2f2c2b781771202 0x2e7627e8b9c989b)) (q (w 0x5de09b831102ed 0x2e2c18986b1148d 0x12a42788669041e 0x240448c891d1226) (w 0xc445e58c4d02ee 0x2c240288703026e 0x23fc5ce891682ef 0x13dc5398590948f)))) (q (q (q (w 0x291c37a849d0ade 0x12a42788b64948f 0x30ea626c8ff173b 0x1024334859d0bce) (w 0x12a4278895509d2 0x116a61dc56f0dea 0x1acc4a7884f05e6 0x2e2c3758c3f0d62)) (q (w 0x29ac33480590096 0x1bd461d88fd119e 0x2e746254c3b8ade 0x5dc5238c4d1876) (w 0x2dc02887031612 0x34637880d082ef 0x20142a688690821 0x1644fe80dd01d6))) (q (q (w 0x100c2038123112a 0x12a4278895509d2 0x21a662b856f1142 0x21a24d6c30b1359) (w 0x5de028870302ee 0x34441d84a916c9 0x1c0c2788311026e 0x5dc5f9817700a2)) (q (w 0x19a42f68bf080a3 0x17220bbc6f7080e 0x272a381c3f50caa 0x1e543c748698dee) (w 0xa2c578830d0a8a 0x110427984070d4e 0x29450944418952 0x246c22088db00b2))))) (q (q (q (q (w 0x147c52e4441921a 0x272e36083f9022e 0x1a9c187830d0f1e 0x250448a4a138b3a) (w 0x2aec40e8a13148f 0x246c02884411242 0x6a450e44418952 0x116435e41a995c2)) (q (w 0x3bc26883e70a3e 0x1d8439781a901ba 0x231c20a840507b2 0x284e02c8485163e) (w 0x1afc0fd86171479 0x236c509891f062a 0x246c09b85ab17f6 0x2aec40e89030952))) (q (q (w 0xdfc42d4af19242 0x20745788915128e 0x240c22086af1576 0x15fa220c051121a) (w 0x11e433786ed0ace 0xfe408b84d10a3e 0xc3448e87b9090a 0x1a9c46c8869061e)) (q (w 0xe842ce8bfb0952 0x5ac1c1890b1232 0x278c4074af1826e 0x18fc32880dd01d6) (w 0x17a40fd89c10632 0x2c261f7859d13c2 0x3ac0d7851f0c21 0x205c25484f30d72)))) (q (q (q (w 0x151449a46119612 0x184448384a90d72 0x1ffa308c1370622 0x194c18b894901d6) (w 0x19bc4c249359322 0x2aec5f8c80f1613 0x205c0d78c009877 0x24d42aa85451876)) (q (w 0x19444c849358de6 0x14261dc5551803 0x2c3dd4935926a 0x19bc187830d0aea) (w 0xe844c286a70dd2 0x30ec483859d0952 0x184449a4c3b8de6 0x206a308c0511876))) (q (q (w 0x14457886111576 0x155451746118882 0x6bc5f88a87102a 0xe0c25486f313ca) (w 0x2554091857500a2 0x12a42798407131a 0x279600587a0926b 0x220a543c013002a)) (q (w 0x243c40b8af181d6 0x24d60288383126a 0x234a5f8c9411029 0x2fc40758883143e) (w 0x24d60288383126a 0x24d44098af11209 0x184463280510706 0x6a446346118882)))))) (q (q (q (q (q (w 0x29cc5d941a9963e 0x16ac2548a130d4e 0x5ac2ce829b8536 0x30c446a49358c22) (w 0x16ac49a84a91426 0x272c00b49358c22 0x21a4353830f061a 0x287e028859d0952)) (q (w 0xc64103837f10a9 0x4c00a83d095e3 0xfe41fa844b163f 0x29742ab8a869767) (w 0x15d457880dd1766 0x1bdc4c286e90cce 0x24d450f89170742 0x24d6308844100a2))) (q (q (w 0xc3c18689cb0f75 0x241c2ce84a90d4e 0x206249ac611126a 0x205c2ce88690536) (w 0x2aec409429b9576 0x110402889350536 0xc34531429b8c22 0x13cc1458c290f22)) (q (w 0x234a49ac8990952 0x226425489351426 0xc5249ac6110536 0x1441888869153e) (w 0xa6c22089351397 0x24d614d831114be 0x241443486c71211 0x11040288935120e)))) (q (q (q (w 0x205249ac29b0c22 0x110250fcabb1132 0xa6c49a8a1f1396 0x2aec40b429b8c22) (w 0xa6e49a829b0c23 0x11942e2802d0845 0xf5422d83f30e62 0x17a42ce84af0962)) (q (w 0xfce4f58049080e 0xdac49aca730001 0x27ac02482510386 0xf9c22c8c109397) (w 0x3bc20287610e5e 0x12140d488c7082a 0x24044e588cf00b2 0x23fc09b85ab0706))) (q (q (w 0x312c02888fd10d2 0x6a455d88108353 0x6a6220829b11f2 0x1ee4500894910b1) (w 0x11e42688117020a 0xa6e5d9816b167a 0x22a446682fd062d 0x270a17eca130f6a)) (q (w 0x1a7418b86c101ba 0x1ac43598bb307cf 0x1a7434d829b08b3 0x6a435886b30d52) (w 0x1aa4632429b8882 0x270e14d84410352 0x1a5217ec89905f9 0x185c20a82f108fe))))) (q (w 0x16435f83d910a6 0xf9c4a486f70cd2 0x250417e891111a6 0x1fb434e80511862) (w 0xa6c22081a91386 0x14dc29b18c6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033769),(1,179225764634632),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(20,574464631013412292565188845702),(21,7969822190145161576581),(29,89070240825351),(33,39035750039568),(40,105564390989849),(45,9740061028098951421956),(46,9740205143287027277828),(47,9740205152083120300036),(48,62870636635070970534658181),(55,1040442027794571398),(57,941344691298836612),(58,900803498022609028),(59,900812294115631236),(60,900812294652502148),(61,3984699404446899347473),(68,1085494519158710445),(71,1035927430970384412),(74,14942214005766452543494),(77,42540468503563585627910612355062071495),(78,1031448024021803165),(81,8560320698766418419737),(82,436878302859436040),(83,95668115996806),(87,40136872591377),(88,7822288728163977863193),(91,5704687641),(96,105015240040582),(103,106106362101788),(104,9408979012006949847192),(105,9224371956933029175443),(106,119859250946199),(108,62128917061649),(113,50583239335955),(114,837725059920863261),(124,1703885825068828578298268649308164),(146,152834129715218),(148,122060287451283),(156,4362559519),(159,1040454672580345928),(163,8523251543850488111253),(173,66498742336053757865033852),(174,77380624486814178846965832),(178,1004422574141300882),(182,554629177676250378731163729936),(187,1148550411634417857),(190,1153061708514549982),(191,1153061708313116735),(192,815240603533221972),(196,77380661380311127124738249),(201,1153061704688738463),(204,1126029113553207459),(212,75566128623910265741975577),(223,61026049794084),(225,869290396399935622),(233,1148555360108077281),(242,1008911880453062808),(243,860289793879400594),(244,8707894651363544965293),(248,1126015367510270115),(266,55530236583941),(267,11419197076555677939049360733958707010131013451780),(268,1126024166354886803),(289,1148524020201046166),(290,161631296610338),(297,1035923583082487970),(302,328785315336847385),(307,16980598869),(313,8560230603689764896913),(315,140202900938930),(316,265737119375548439),(318,508942494772469785),(319,71032730632416633300484259),(321,131403183644834),(325,127008090169491),(329,69217681669002059599462444),(333,554661519098557962249312739353),(338,1008912425845882908),(351,26391030816776),(359,8389533741),(361,144294678971646624732516993322805295824902),(369,1085464828586475654),(370,6789181034780523896965),(371,1085464828318040198),(372,1085473624947933318),(373,797230050293841964),(377,9445818464105129156753),(384,4868352767089857845237123508388004),(393,29139474292761),(398,76170739305874737863237657),(407,959382729979379844),(409,972894631594852405),(422,72846340790325854235574436),(425,58336906516562834594365585),(431,99516943638678),(435,140200283291802),(460,6346436628220253446184),(461,23576378033472625478598662),(462,106115691053190),(465,9445881521098727104687),(482,77680605182212025919783046),(483,8560226109437932273733),(485,89070240825411),(488,887298196832829572),(489,109412279795844),(490,950348591616016516),(491,1022406185653944452),(494,9224173766658688598148),(496,8389353557),(497,11953868503918762827780),(498,11953940561512800755716),(499,1130520617612714037),(505,579425762301204378379573542996),(509,1026937276964864197),(510,954875284611965060),(511,1026932878649892996),(512,1026937276964839561),(514,2670663),(516,15436677319),(519,1468217463887396872),(532,8560262140434175893637),(534,1148524019999719574),(539,14942340130748496445506),(540,508960088569258009),(541,923326993851793540),(544,76775054443524894916681753),(545,1139539363417989148),(546,986377388634980484),(547,1058434982672908420),(549,128657491853447),(551,62129185333289),(552,53332622811168),(555,980472087565787576298069237766),(556,9408970007006717911093),(557,1053962173800874068),(559,1062975419295498403),(561,9445818464106203160752),(569,6510313551),(571,8449568168490229342342),(572,9298212976966775767068),(573,8449599696438547783828),(574,8744788083430233243692),(579,436889300592893960),(581,12396644407632368042000),(582,1153061709118554331),(583,12396716473473078755344),(594,1008921229187940496),(595,1080978822957408400),(605,1062976521022021796),(608,1153061709118447809),(645,68726255099945),(649,1153061707172241598),(660,8389353501),(669,68727060668445),(670,9335119983066211024996),(687,1135030266232471708),(690,508966138030923824),(692,192420910940190),(700,1144037465621479582),(702,53331616079897),(709,66498890031626629707882630),(711,72543961847000059248713753),(724,1053968771944571042),(730,486444290798067748),(770,184665178586120197),(776,126454306611225),(784,58830650449961),(785,8389484589),(794,70126147119328882098208916),(795,216197523877076997),(798,9298244510966569345148),(816,139100367978524),(817,201218077835310),(818,16175194347),(825,1080995317913796782),(826,17181942011),(837,125908377215029),(855,2072827),(860,1031445275242807497),(867,8389533797),(868,436899746758762521),(895,141304224292960),(897,8560320691627646886052),(899,14351864145614343290884),(900,7583948848),(901,14499438098204019703812),(902,119988322805682997972582406),(903,1081692321194664023106611561307777444947738628),(904,14794766178158820032578),(905,14610172612439680614406),(906,15089733908562725355524),(907,15089787958356128956422),(909,9777152703221035737092),(910,3252489),(911,2679049),(912,1148541614534860998),(913,3219725),(914,3350797),(915,14351918195407746891782),(916,14462598659850004201478),(917,3187055),(918,14794640053176776130566),(919,3219781),(920,1062976521022054601),(921,1004400035360940166),(922,3252501),(923,508942496181854240),(925,108313908920452),(926,1008922871206420505),(929,8523265054648699060358),(930,544758000333823975430472908932),(931,184665178854596613),(932,215507366371362),(933,3252519),(935,3350823),(936,77380661308244186231382176),(937,11252865191024542220294),(938,9445602264932320223377),(939,571997516532545009258778001554),(940,89070240825423),(942,14499618272979467206722),(943,3252549),(945,3252551),(947,14352044320389790793794),(948,1139532766214004890),(949,14610298737421724516418),(950,425883413369146834369548369936),(951,5192923331760982463072209833967816),(952,15053020595190753755202),(955,140200686035110),(956,1157565308946219104),(958,70730204146716229030150216),(960,141304223629408),(961,77380144799408472895103136),(962,774708206148550700),(963,1040453574210429078),(966,756693807639068712),(967,139648849559684),(968,1026909785281298532),(970,990910679573217413),(972,729668911339962396),(976,126454710026372),(980,837765198806908986),(983,954852191243370580),(984,810737003167514676),(985,864780198695960640),(987,729666712316706840),(988,1134996176338190460),(989,1008895386771816544),(991,68916889258320926755881160),(993,508942495040905241),(995,8412471988114417819676),(999,990909029164671124),(1011,1130522268021588116),(1014,1026943866785669161),(1028,139649185104004),(1031,1053962173263609884),(1044,1067470223769706644),(1047,11419197069750030600630594184921896459449118277636),(1059,1126029114828538034),(1062,69823915520289693616095378),(1073,3286111874179291240596150509764612),(1076,1148555360108077249),(1084,68727060865116),(1085,14295810201),(1086,837758600931737658),(1088,68727060865060),(1089,55528894308372),(1097,1148547663124029610),(1109,20771479569277307081933198623699615750),(1110,193137688481250350648315215880),(1111,1130524467246309524),(1113,415961757322706005379592093700),(1115,4612122903327317114900),(1117,1148547113166889158),(1119,70126147164364328548991108),(1121,508966136889843753),(1123,4169401049959085973529),(1125,8523427179288354660498),(1131,140202900865211),(1135,70126220906300778889945221),(1137,563012082607071317),(1139,72846340961489031307796653),(1141,1013405584475791494),(1143,1013416030708703366),(1145,1013405584475758726),(1147,828760198776799376),(1169,62126769553453),(1170,8449599696438547857609),(1171,508960089374457885),(1172,55531511914569),(1173,8892371076208808763528),(1174,7010564481662302945414),(1175,1153060608667246805),(1176,9445872513899808170197),(1177,2150158270771006118228631549427716),(1178,64079931385063474742665257),(1179,999919524672323716),(1180,1026915284316102803),(1181,633898146602641110428921700497),(1182,77380144799411771899379857),(1183,53330676531225),(1184,6778429481),(1185,53330676531231),(1186,1148524020670529670),(1187,6778429485),(1188,3557138473),(1189,563003286043754525),(1190,193140408490553001469529890820),(1191,140200551514246),(1192,8389304349),(1193,990910679572750483),(1194,122060287942854),(1195,77380513734289947086135456),(1196,35737349365785),(1197,292758717542408217),(1198,1071983720276500646),(1199,436900846606229533),(1200,118761551610006),(1201,139103322153108),(1202,8302007727800892760212),(1203,972894631594459205),(1204,2150158270771006118235229424582662),(1205,8301940162809621061767),(1206,141304223498304),(1207,7859114700806403817619),(1208,954858789118541908),(1209,8412530542063915925548),(1210,64382716314343088936083592),(1211,104466155503782),(1212,869292046204256390),(1213,8560190076241323565208),(1214,8634076144374293643396),(1215,1148555359906414687),(1216,869295894897672342),(1217,106114617516182),(1218,1153061709118554305),(1219,101166412488854),(1220,8560320698775009566884),(1221,631424986422665525107220693142),(1222,1040450275272892566),(1223,1080992568060772464),(1224,1153061709319864540),(1225,1153060609002873052),(1226,1153060609606656197),(1227,1148519071995912342),(1228,91812442480648),(1229,110514274631720),(1230,9335097462319832473764),(1231,9335097462319832539309),(1232,1062977070912282820),(1233,9371954914521528074390),(1234,828760199313776790),(1235,8560320691625230835845),(1236,1031448572636463213),(1237,77379554481080115515695264),(1238,140200283406486),(1239,68009493651589786521206920),(1240,1139529467276009620),(1241,1139529467276009625),(1242,9445881507352818466966),(1243,1153061709118447806),(1244,1148557009979449534),(1245,8449437547608159887508),(1246,1062977070777532579),(1247,1040453573807775894),(1248,8707908163813708046537),(1250,127007687516313),(1251,127007888842905),(1252,1148557009375518910),(1254,77380661380308928101400766),(1255,9408924972660920434857),(1256,7969952822025031721093),(1257,1040457421292904614),(1258,1085496718383685828),(1259,10805059646),(1260,8671001134076987064454),(1261,8560320698775009304709),(1262,1144024263293575237),(1263,4169292948172920094745),(1264,1040457422299799716),(1265,1139531116543770772),(1266,8634112174270824333458),(1267,70126147164348933305843845),(1268,69823915520289693616095396),(1269,127008962584742),(1270,101167016493209),(1271,101167217819801),(1272,508960089106333704),(1273,386269332112014665571836854288),(1274,83015275585556),(1275,1144008867714506784),(1276,8560320698774203957381),(1277,53332018438169),(1278,328785314464317460),(1279,139654955630620),(1280,8449626716386507464867),(1281,104465954054307),(1282,17047126036),(1283,16980599013),(1284,1220661),(1285,5704687645),(1286,139648446406709),(1287,990909030103982228),(1288,59380406591561),(1290,1351733),(1291,7121271972651536089222),(1292,1144053404109545513),(1293,8707903660214080315556),(1294,328785314934104084),(1296,104465954128025),(1297,3726679198787327729689),(1298,91812442480676),(1299,118761350283417),(1300,70730204146705234585125013),(1301,35738288889881),(1302,1144053400351449113),(1303,8117540287063796785188),(1304,139654956752960),(1305,12349390995),(1306,13221273636),(1307,508960090381426720),(1308,3579051196402905620505),(1309,53330676416541),(1310,1085497268072390820),(1311,35737148137504),(1312,1040435979876712617),(1313,139654956851252),(1314,508960088569258013),(1315,139653277982761),(1316,62126769414176),(1317,1144007223279657032),(1318,436889300727111688),(1319,116011228922006),(1320,1053962173263740972),(1321,990909030104375444),(1322,120960574890132),(1323,454892702644117512),(1324,7121240442505805373574),(1325,8389402653),(1326,120960574849172),(1327,1035953270700810281),(1328,1053966022695624867),(1329,1126026914529951907),(1330,9408924972660920434886),(1331,70125113957525223174881425),(1332,8892235968219517862033),(1333,1148550411634647238),(1334,1040435979876638870),(1335,68727060791341),(1336,1080989263283986477),(1337,1810557),(1338,104465954128019),(1339,5192893615759615162255549444726960),(1340,972878685320454280),(1341,77379554490087314501664913),(1342,1067479020399337635),(1343,999917876881440918),(1344,35738289020969),(1345,9372026889091900743705),(1346,130857454854279),(1347,128658297274572),(1348,77380587593335931865243849),(1349,121510733480134),(1350,508967237810782253),(1351,855785096216961193),(1352,77380661380308376802107568),(1353,1026915276597567525),(1354,7584186447),(1355,9445881521098995851454),(1356,1947304454500553425822304321011718),(1357,77078245372373043128402000),(1358,77077913394053208803385520),(1359,8855464075062946955301),(1360,1026913084218187800),(1361,1153061708514549950),(1362,12953575568),(1363,122060287819929),(1364,1148555360108028094),(1365,138001461477542),(1366,12752142471),(1367,1026926272452141097),(1368,104465954128031),(1369,106115691282476),(1370,9445818456959444811977),(1371,8389402709),(1372,508967237542551600),(1373,3557007385),(1374,1130534363924848806),(1375,1126025815018324131),(1376,127008962560169),(1377,140203706269883),(1378,1071984270166999241),(1379,9445881507354093748384),(1380,9408852908468805836960),(1381,9408924951217289167008),(1382,124809469690054),(1383,8781695141207789469897),(1384,1139541013222342768),(1385,1941629),(1386,2292174757820739162940200003551238),(1387,1053962173263904832),(1388,1053962173263806516),(1389,815240603533221912),(1390,77380144799411771899748512),(1391,328789163828871193),(1392,436871705521192977),(1393,584377824689863854081204355237),(1394,55531042054180),(1395,109406776270916),(1396,70126220964796988389924912),(1397,123314344747336099095494722),(1398,4169419077551936348201),(1399,1035932928931324066),(1401,1008892082800304153),(1402,6789216997048699789320),(1403,59380406263849),(1404,9335119980317432512564),(1405,2271892346101135253292025345753104),(1406,65289853518022462789566597),(1407,104465550336023),(1408,9335119974268373172288),(1409,76770700660638330011238416),(1410,53332421550100),(1411,62129588445220),(1412,9445881521098995851457),(1413,1053962173263708200),(1414,68727060734029),(1415,1139543212379906244),(1416,141304223629376),(1417,1126029114962755762),(1418,35738087710761),(1419,35738087579673),(1420,62126769381408),(1421,508960088569225241),(1422,75321915809862),(1423,8634058123378244501636),(1424,6510207008),(1425,292756517445337105),(1426,1139510221727825944),(1427,139100368142364),(1428,2147688455),(1429,76471236496580454073933848),(1430,120960776315076),(1431,53330676531229),(1432,132506923622601),(1433,436883800551792660),(1434,59380406231075),(1435,864785694038827049),(1436,202684525636100104),(1437,53330676416537),(1438,1135035763589218428),(1439,508960090515644448),(1440,9335007310601081159705),(1441,9445872513900143747292),(1442,127006345027734),(1443,10846901713414849314824),(1444,2877899262524307783696),(1445,8264956585624875040796),(1446,207996898847158477818741964804),(1447,124809066889369),(1448,55531042054164),(1449,97314363261036),(1450,9482774990552233869465),(1451,1008905828776116252),(1452,1080963423887786012),(1453,139650124849180),(1454,8560118005452541960325),(1455,141303418986592),(1456,35737349333009),(1457,35736879570961),(1458,972894631594270773),(1459,18445188599786478742658567536663199750),(1460,68614657803417266240544902),(1461,2271899778577775274351287710793772),(1462,130857454854307),(1463,53330676359185),(1464,973040820109872077192202076164),(1465,9261310486021437464701),(1466,8389533803),(1467,105010944286761),(1468,8389402715),(1469,8560118009301034123301),(1470,68727060865092),(1471,81915763957768),(1472,8302007727800892956829),(1473,4612122919273994133529),(1474,2535551293663723564805905883119620),(1475,77380144857966264442003625),(1476,1148550412171165754),(1477,1148555360108134625),(1478,11953940565911115702281),(1479,88512363937812),(1480,1085496718383702182),(1481,1062977070777917636),(1482,9445881507354093289625),(1483,309515538777310005469470990342),(1484,3557007379),(1485,1044961022798831653),(1486,123709353336885),(1487,869299193633775766),(1488,8389484645),(1489,1135023662651842585),(1490,1071983718397452454),(1491,62126769553449),(1492,954846687443263509),(1493,8560118005452542083217),(1494,109413420646532),(1495,127005942374550),(1496,1153061707440677054),(1497,1053968221517553861),(1498,70125113957525223174865041),(1499,99516809420948),(1500,1044936280432255111),(1501,544758907139085341769740632196),(1502,8560329700475900821640),(1503,1035933478955130929),(1504,7822284272946888998961),(1505,8412530538214551486492),(1506,1144013822497169554),(1507,1040432680939102358),(1508,990909029164441747),(1509,1157565307067269232),(1510,1126031314254446770),(1511,8560118009301034123397),(1512,828761849185075237),(1513,1148519071996043433),(1514,4612194978516493901849),(1515,828761848245624979),(1516,101166412488767),(1517,12349489287),(1518,68916741670855888258367620),(1519,77078245444448235862671527),(1520,7785341243557791547526),(1521,64383085249239957564981382),(1522,1139516269377617964),(1523,140754603065531),(1524,101167016493215),(1525,14610384311863233593410),(1526,14899789971),(1527,1071984270166532259),(1529,954855483536375833),(1530,12913157752992712359966),(1531,139653681987788),(1532,122059079704743),(1533,69823915650907826638004376),(1534,7859123712404174839860),(1535,98968060067892),(1536,9445881522747860549837),(1537,8449581680390569533588),(1538,900812295256481924),(1539,6789217068525546537093),(1540,6789217068525546578053),(1541,980477830443131674390876635142),(1542,628949709146599426510627586180),(1543,5152291646260583638624675682353315),(1545,68726255525965),(1546,23575750718060684598444038),(1547,1148541614534369427),(1548,8892389116999154548900),(1549,9224457534123116609706),(1550,563005484463366189),(1551,1153061707574919358),(1552,1035949974180397206),(1553,9445818464106941358256),(1554,8449599694786998206597),(1555,436889300727308305),(1557,9408970009754893353000),(1558,8855446054062535483441),(1559,8855247895676850700337),(1561,137454121820338),(1562,76473192162267170082390080),(1563,8412670144302153113621),(1564,9408974522701309378684),(1566,9408924972660920434854),(1568,8560329707622390669481),(1569,12818325536),(1570,4169401049958616137759),(1571,84565499952921473995778104338290003261396716603097092),(1572,283744370790965256),(1573,1026937268910596137),(1575,9371972926718999961625),(1576,436884901003075609),(1577,12752191623),(1578,139652204240921),(1579,954868678414213145),(1580,9408924976504311513222),(1581,9445881521099397791878),(1582,14497235079),(1583,117111478263861),(1584,9408924972110828871878),(1586,1135032458744864809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369361,get4 s2369361 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369361 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23642f484f31779 0x206c052804d00b2 0xa6c35484591216 0x6a435886b31766) (w 0x1f1c18a40a58882 0x18440528abb0353 0x2dc02880b10536 0x2c00a87ba814b)) (q (w 0x162c59640b18026 0x152c25484f10d4e 0x16745038c550537 0xbc63eb891b1242) (w 0x132a17ec6f90981 0x2cf45d984f10a92 0x1aa435886b31202 0x3002220c2fd0d3a))) (q (q (w 0x174419f458b8a9e 0x118405389a1026a 0x110244cc49908ca 0x28ba178c2f1016e) (w 0x313c2a584a909e2 0xbc44908915041e 0x1302220c051014a 0x255a260c6f90d52)) (q (w 0x23bc18e895789e2 0x1bac3588671167a 0xe842b789b71762 0x1be426089190fa6) (w 0x29402882f10882 0xc761fc833285e3 0x1a9c187830d0f1e 0x246c2ce84a909e2)))) (q (q (q (w 0x127c12880a68883 0x110462a44c193d6 0x28244b24441814a 0x2aec40e84f10d3a) (w 0x1106052844118aa 0x26ae2a484fd1355 0x139c2c884910811 0x272e47780009387)) (q (w 0x14405282fd0881 0x13c45d98b2c85fb 0x226447785969427 0x23f422d8671155a) (w 0x284c37c856f0dd6 0x287e00980169133 0x1ac434f80b71131 0x29422082fd0d66))) (q (q (w 0xe841788a7300a2 0x134a17ec0510882 0x83c18c80dd146a 0xbf4627431989e2) (w 0x1534189881c8883 0x245410784410632 0x2c22189c2fd014a 0x19c447743198d62)) (q (w 0x1be427889571386 0x75c514869d0ade 0x1ac45648c5d115e 0x26dc25484f10dd6) (w 0x2ec409b83110ade 0x2ab44e544418df2 0x163a269c90f0ce2 0x11042b786eb0cd2))))) (q (q (q (q (w 0x14418986f905fa 0x3cc47e86c7014a 0x1a7c35a84d3062e 0x11042b789b70dd6) (w 0x1be417e82f1026e 0xe8402880a50626 0x2552052c0510626 0x2984005801307a6)) (q (w 0x23fa17ec54909e2 0x292189c6690d8e 0x1ff2052c2f114e6 0x14441d83831576) (w 0x101420642f1814a 0x29743b183d90883 0x147c29885230ed6 0xc5c06e86c116ea))) (q (q (w 0x209c41684d3890a 0xbc4052882b1066 0x2c2c1748c228b1f 0x1bac02586b30aee) (w 0x29ac2f388690632 0x22661d086f70cd2 0x1ff409b8bfb0b1d 0x20dc44c88391576)) (q (w 0x163e0528051107a 0x11a444cc4610d29 0x2ab458582e907ce 0x1bac34f86b30aee) (w 0x1bdc33488690632 0x163c41a86c71072 0x20dc17880b71062 0x29441e80510742)))) (q (q (q (w 0x23bc4ab8bf285e3 0x2c2c34f8671155a 0x2ec44db83190dd6 0xe8417886f90ade) (w 0x144052883d106e 0x2961878bac80a3 0xadc5d986b70509 0xf4c46581f90b8a)) (q (w 0x177c307813316e6 0x2943538a071242 0x9344e985eb13b6 0x12a448d859d00a2) (w 0xbc6621833e856f 0x6e44ed80a5056e 0x9342f589d3114e 0xade48d859d00a2))) (q (q (w 0x240a2c7c4b10d4d 0x17ac2ce82b70146 0x2452051c0511236 0x243405182b7945a) (w 0x1f545cb460f9242 0x28c48a88f51192 0xada051c90d0c1e 0x9341a38a330eae)) (q (w 0x144051806f026e 0xc5215bc7d71236 0x247c17585ef16f6 0x1d5c48a86c7128e) (w 0xebc09b82b71242 0xd1c3eb806f1466 0x28c028891b049a 0xade5d985c48147)))))) (q (q (q (q (q (w 0x11e2175c60306b9 0x274a1aec4b50886 0xcfa221c24d014a 0x28da23cc3a70616) (w 0xd7452e46038a3e 0x9dc06e80eb1766 0x177c221866f062e 0x28c2f5859d13b6)) (q (w 0xd72307c051049a 0x16945b4831701d6 0x31744c685e11176 0x12a427984070be2) (w 0x16ba35bc051049a 0x2cfc2c188d30cf6 0x50451b894c931b 0x1ce42b481250a12))) (q (q (w 0x26340c6872d0ef6 0x6e45908b2905ba 0xe2c42b41258546 0x244440c8211031b) (w 0x95452e83d9024a 0x1214405450980a2 0x147c2ac85851032 0x311a284c1b90a12)) (q (w 0x244c46c82dd040a 0x6e459088c5123a 0xc5459485090546 0x3bc07580e1076e) (w 0x1adc18b83bd01ba 0x14260dc80a30c1e 0x1a9a307c5550161 0x274c4d386b7814a)))) (q (q (q (w 0x1cb612685eb0b3a 0x2414108838b10a1 0x3ac40983150e5a 0x142448586a9062e) (w 0x142625480a300a2 0x3ac5df838b102d 0x245c0dc8317077a 0x14262848919120e)) (q (w 0x9ba396c4e51585 0x2fc326800b047e 0x15d434b86911846 0x1bbc62d86e505f2) (w 0xe4c26d86ec8e73 0x3ac1ae83b7099a 0x242c0dc831701ba 0x178c34d859d0e72))) (q (q (w 0x9345b68b910bbe 0x17bc3348a850622 0x263602880a30952 0x18424e1c94710a9) (w 0x19344e149cb8ab2 0x272c4c98991121e 0x14244c689190dde 0x110c35345098146)) (q (w 0x26362f5859d13b6 0x1c5424287650881 0x13cc10283d9112a 0x15644d8831509a2) (w 0x3bc07580e1100a 0x1eac448831701ba 0x1aa44c6889f113a 0x228425480a3114a))))) (q (q (q (q (w 0x1ce2220c50900a2 0x19a45c88a8516da 0x263422088a30bde 0x2294254824d0d52) (w 0x14418885091142 0x106426844418146 0x237c0054419899a 0x1b7435185a507ba)) (q (w 0x139c2f088bb0aea 0x101c2f88ba518ba 0x93425484f30516 0x37426f87e68a13) (w 0x1b7c18b8bb3067e 0x177c34f86b10d66 0x17ac2ce89d3131a 0x1ce6028824d0952))) (q (q (w 0x49448888c1105d 0x147c29184d107b2 0x1afc3608b21051a 0x3841db83151652) (w 0xc5c1de80dd01de 0x12a412a81b90e72 0xcfa092c0510a12 0x1a7c36f8b6509be)) (q (w 0x16744e9898d0bbe 0x242436389050bd6 0x9342548441024a 0xeda092c0510146) (w 0x14c429188ab188a 0xbc2146ca37077a 0x12a40dc8b6509be 0x9bc026841085e3)))) (q (q (q (w 0xc5435f81fb0b5a 0x24144a3885105de 0x167420182f111a2 0x14242ef85e30d46) (w 0x1442f78441049a 0x49605181250cd2 0x2352178c3ef0665 0x1b1c487868b051a)) (q (w 0xa3647488bd0f92 0x2ecc199c6b1108d 0x15d4360851f09a2 0x1b7e254830f17da) (w 0x1a9c13b86131765 0x168410f81f90b8a 0x1b7c3d08247061a 0x2e1448785f5134e))) (q (q (w 0xc5c06e80ef01c2 0xa3448b8c5f0812 0x23a430881b90952 0x4943e48907117a) (w 0x49622080a300a2 0x85a146c4591319 0x2e8407082050a46 0xc5c18a86bf0d82)) (q (w 0xa3444f8947042a 0x22842548509112a 0x225c44887ab113a 0x14412a8441024a) (w 0x110c19b41258146 0x276c12683a1068e 0x29210bc5eb0b3a 0x1a8c12685e1179e))))))) (q (q (q (q (q (q (w 0x1554005823e851b 0x137405d876f04d6 0x1ba41e481e30aea 0x1bcc1c183810632) (w 0x1a7c50185090952 0x11c09a8979066e 0xd1c12683a1067a 0x1343b28002847f)) (q (w 0x7ec102826b0e2a 0x121418b80e1062a 0x2364489891d0032 0x8fc46287d10f72) (w 0x4d434f897910d2 0x280c5198337008e 0xe842848347067a 0x85c09b8311049a))) (q (q (w 0xe02880a3024a 0x9ac3e7802f0e75 0x1b0406e81fb0a3e 0x4d44bc8317062a) (w 0xd1c19e8337008e 0x85e028824d0742 0x110618a8b9b0d7d 0x49405182170005)) (q (w 0x8fc10b890a8007 0x14241a38a330eae 0x4dc1888003049a 0xe09280a300a2) (w 0x134a10bc3830c21 0x1a2c46a88e9117a 0x49448382171232 0x25ec0e142178006)))) (q (q (q (w 0xbdc56585f51772 0x18443458217122e 0x4941a380a3026e 0x270a0e1c00300a2) (w 0x70c487861106fe 0x23fa001c1250006 0x4960dc80031492 0x2724001889b1682)) (q (w 0x226a0e1c0b70146 0x70c1c98003127e 0xc4c47d41c3816e 0x9ba10bc9eb174a) (w 0xef411582c1163a 0x23fc0928485109e 0x274c2ef84030cd2 0x2e1447d85eb0b3a))) (q (q (w 0x233c18b80ef01c2 0x237445887bd042e 0x315c0dc80b71202 0x28c028824d0386) (w 0x2dc47e40e18006 0x1cf400180e101df 0x285413540e18006 0x25e405383c90176)) (q (w 0x1bcc1d186e9033a 0xcdc34f833d008e 0x28c07083a1068e 0x23ea092c051049a) (w 0x23fc10b86c70eae 0x21a409280b71202 0xd1c19b869f061e 0x14409b824d0742))))) (q (q (q (q (w 0x28e07080030146 0x38600680050f41 0xe00180a301dd 0x31540018a0912c5) (w 0x19bc2d185e48147 0x1bc435489b6824b 0xc4406841c38006 0x178210bc003026e)) (q (w 0x13dc2f88407159a 0x248c1c5884e8627 0x23fc18b80eb1022 0x110c2c744d39136) (w 0x16742e282311196 0x134a118c24d0bd6 0x15bc3728669016e 0x1bc40e18393042e))) (q (q (w 0x70e00180a30d52 0x248462a8b9d0005 0x298450942178386 0x2af45c544d38d66) (w 0xbf629f82fc8c23 0x37407589651035 0xc18b84a909e2 0x263426983d28c27)) (q (w 0x13a4099895513b6 0x134e25484f10ade 0x13c42548b650c25 0xc5a309c1c30006) (w 0x1842345c137186e 0x3cc47f46118bde 0x3ce34583170d8e 0xc4ae86111746)))) (q (q (q (w 0x2dc467468b80a2 0x4ec33d83bc8dbf 0x17241ec8411081a 0xc5435f81fb0c2e) (w 0x1442f586df062e 0x4ec05b88fe8277 0x14412689d30806 0x1a2c3348ba301e6)) (q (w 0x934001856f0626 0x85c3098c5700a2 0x19a430840f38386 0x1aa437886e48277) (w 0x28a42cf89da8387 0x133c2a4853f023a 0xfbc04e85f70d72 0x255427484090266))) (q (q (w 0xc4407784f10952 0x246c2b78051026e 0x245a04ec0f30006 0x246404e890f0d8e) (w 0x246c188813701a2 0x29da04ec0f30006 0x127417385910a7e 0x4d404e86f50bf2)) (q (w 0x255462e84e90812 0x15bc02884f10952 0x3bc07980031236 0x2aac374409d81e6) (w 0x3be12683a1068e 0x19cc47782f51595 0x2452079cbd3142e 0x247c490884d0d8e)))))) (q (q (q (q (q (w 0x15ec380896d078a 0x93451987d7075e 0x1d5a10bc3471236 0xd1c1268a3300de) (w 0x1d405f859885eb 0x4d44bc892b179e 0x23bc1a3824d09d2 0x1d603785ef12f6)) (q (w 0x1d43c1856b17ed 0x17bc5c8897b11de 0x28c49086c7123e 0x2dc48184f10952) (w 0x1bc10b82f5122a 0x4dc3eb891b049a 0x1d604e800300a2 0x1be4028856f01dd))) (q (q (w 0x28e04e800300ea 0x1a7c35880e101e5 0xd1c37486eb1406 0x1be4051856f0742) (w 0x144001809d00ea 0x1462ba86e88007 0x236403ac20f15c9 0x2eca04ec9011226)) (q (w 0xa6c59686ab0d5a 0xcc13540a38a96 0xac0a880c1016f 0x17ac4f340e180ca) (w 0x2d74060814a81df 0x93419e833b051a 0x2ae2079c0650696 0x1b1c46c421785b2)))) (q (q (q (w 0x27441d429b91a6 0x5560e68154878b 0x1c3a2e4c06d014d 0x1b40aa46118356) (w 0x94409580a682ab 0x2f6c4a783370672 0x8c0738b708c27 0x24b2345c317062a)) (q (w 0x2ac235ccbdb129e 0x178236fc0a7129e 0x1acc5d94701849e 0x2dd4586876a8e1f) (w 0x1cf606286908e73 0x23cc53d47838d1e 0x12740ed85988f57 0x12a434e809b18b6))) (q (q (w 0x15bc276840909d2 0x26ba04dc12f09f2 0x170a036c06d1412 0x24aa3f3c5c70836) (w 0x1b84274482f85ce 0x211e34f869d0672 0x2c00980150f21 0x234e0e680a69123)) (q (w 0x1ce246fc0130f6d 0x2672495c6c10a4e 0x31425249658456 0x2b143478691132a) (w 0x3162ce85e7161e 0x2e1a246c6b30919 0x11fc20a496d8bde 0x7640e380a6933b))))) (q (q (q (q (w 0x13406e814a838f 0xf4a4d3c415097e 0x8dc2e349af8202 0x15d437649c387f2) (w 0x15dc05349cb8d66 0xf2437480bd13b7 0x284e3588a9693cf 0x133c26685131765)) (q (w 0x14635980508a27 0x265a50ac24d14b1 0x128454849978256 0x252407a89fe9453) (w 0x28e0518903062e 0xb6451d894913fd 0x16742f4844093ff 0xab40218412945b))) (q (q (w 0x5345d38ab9009a 0x2c6406e81ab0376 0x28b446d8485062e 0x1fec09789ff1242) (w 0x27fe45382d90006 0x28e48687d70145 0x1c0c2e1864117ed 0x27461fc89d08e07)) (q (w 0x1c0c2e9833f014a 0x12a443d84e90ad6 0x24aa381c59d025e 0x240c18b80e70e1a) (w 0x7ec103885b0e06 0x24340518921062a 0x23243ea859d13fe 0x28e00187fb11ea)))) (q (q (q (w 0x3740a6804d14ad 0xc3fd812f1106 0xb6405189150e07 0xd2c53640a3914e) (w 0x24ae55b89209107 0x24aa4ffc0751229 0x2434505881d1432 0x28c27a84f91206)) (q (w 0x1fec0978883107a 0x2e9c45340a38006 0x28b6052833a9433 0x28b44e949a39346) (w 0xd2c126802b145b 0x1fec0978a19107a 0x286605183930006 0x1c0e48a82d90e05))) (q (q (w 0x28cc19d830d0f1d 0xd2c126802b146b 0x4bc50c8703107a 0x1c0e45380030ff6) (w 0x24ac42d838b1419 0x13e4481890d1246 0x28c1c9870309ea 0x28e45380030ff6)) (q (w 0xdc3c7873b0b1d 0x19145878a07147a 0x2482381c59d0fae 0x252442d4a0d8882) (w 0x19143818a3d0446 0x28362f3859d141a 0xd2c12680f31459 0x2864506883c9433)))))))) (q (q (q (q (q (q (q (w 0x1fec09787d70bce 0x2866051891f0006 0x9342f780f31345 0x1f5c523883d0696) (w 0x268e00187fb025e 0x28d250cca19148d 0xd2c12685ef01e6 0x1782516c12f0fae)) (q (w 0xc3412786a709ae 0x135e2ce85e70e06 0x247c5168a191079 0x28e00187fb0146) (w 0x40405288090675 0x53a381c12f10f6 0x28c09783491412 0x163a50cc0030ff6))) (q (q (w 0x88c11b878f061e 0x24ac13386530b8e 0x269c4a483d910b6 0xc3fd812f090a) (w 0x99c26b49a7921a 0x135c4d3891e89af 0x243455b89210b3a 0x240c27d88db09f2)) (q (w 0x28c1a48a1909ea 0x240c4ff80030ff6 0x286427d88db09ea 0x1e3a4d3c0030ff6) (w 0xc340358353016e 0x220c519833b073a 0x269c41e824d142a 0x4bc3eb80a30692)))) (q (q (q (w 0x229a051c0030ff6 0x283405bc91f1632 0x247a1a9c0a30342 0x6841a989a31632) (w 0x1c0a1a9c8a70146 0x162426687950292 0x162609784a909d2 0x20742c48a0b1205)) (q (w 0x1fec051835303a2 0x9444c043538006 0x2da2c4c349038e 0x243449581a109ae) (w 0xd4c27a890309f2 0x1f5c09780a30b12 0x236c4ff80030ff6 0xd4c27a84fb1206))) (q (q (w 0x1f5c09780a30b12 0x216a05bc0030ff6 0x194524826b0452 0x30448f830d0f1e) (w 0x220c5168a330676 0x2dc41e834b049a 0x28c0d08589114e 0xc3fd87d7025e)) (q (w 0x1a9c18e80a48147 0x1674051884712c2 0x28ec3ec40b78952 0x2d944d887f88453) (w 0x28ec18b87d901ba 0xc25487f105b2 0x27241f387f8863b 0x1edc19a86ed07f2))))) (q (q (q (q (w 0x29ac5b685df09ca 0xc743fb86690bce 0x167405180b70266 0x1a2c39440b78006) (w 0x4e458a80d9063b 0x81c1b987dc86a7 0xc2c19b824104b6 0x1f641a987e1074e)) (q (w 0x1fac05182d91416 0xf9e00187930fca 0xc7609c8b150639 0xc743f0872d1359) (w 0x2b1420187e9184e 0x1fdc33485e714d6 0x1fc405b87ef07ce 0x1e4c3f287eb0146))) (q (q (w 0x1fe205bc59d0006 0x28c05b80d116ca 0x1fbc00184a90622 0x1f8c12a831106aa) (w 0x11043fc44d78006 0xcec2e985db0386 0x167427484ed0d4a 0xc05180b70ade)) (q (w 0x29c03187b68ba7 0x1304128824f084e 0x11c20385e913d6 0x104a260c1350266) (w 0x10140de80b300ae 0x2ea40c187610e82 0xc5c58c8ba70d16 0x1f942e984c10fd2)))) (q (q (q (w 0x2dc2bd80030f26 0xcd442344c1896a 0x1bd45c585df0dd6 0x13043fb86690bce) (w 0x167405b856f09ae 0xc441aa87e30146 0x2a8205bc00304aa 0x2de00180b704aa)) (q (w 0x1b842898b45135d 0x29435386b10daa 0x1674097887b09d2 0x312260c4a913a2) (w 0x19a437780c58c8a 0x2dc26080a289af 0x22ec12783f28a27 0x101c4e285e913d6))) (q (q (w 0x13402189f087e7 0x2e9c55c814d055a 0x3740d081ab0376 0x174e16c8317077a) (w 0x233c2e984d711fd 0x4bc47c86a907e6 0x11042f388fe89af 0x28c1f988cf0ba6)) (q (w 0x135c480812f0b3a 0x2dc051851311f2 0xfcc260889a87e7 0x5321f9c0b70146) (w 0xafc45644d7839a 0x5340268ba70e12 0x6840d581bb01ba 0x144e16c8b19062e)))))) (q (q (q (q (q (w 0x11f451e818d1031 0x3d418a894903f6 0x4bc2d58513062e 0xaa43a4418d8d76) (w 0x2e9c34582bf04be 0x68406e814d009a 0x53616c8b19062e 0x24243bc86690189)) (q (w 0x63445a87c1029a 0x31609780a30d52 0xf5405384290015 0x124128824f0aee) (w 0x27ac3c388bb095e 0x101c4e2828b0bd2 0x28f448e418d825e 0x252455b81fb08fa))) (q (q (w 0x144c370c5ab062a 0x1102381c0c5025e 0x242c0a689090bce 0x31438188b50f82) (w 0xfcc2ce80b7025e 0x194c59b8686818b 0x25245f247038c2e 0x1cb618b80f5100a)) (q (w 0x22923a4c3f3018a 0x22743a488ad956e 0x312a062c3f3018a 0x147c2c043f39366) (w 0x12a42748567099a 0x1d2410788fa8e93 0x6cc18b80dd062a 0x4bc12a83f30352)))) (q (q (q (w 0x4442d186b687e7 0x15d42aa84cf0162 0x16cc2748a2f07b2 0x23e410784a910f6) (w 0x1aa409783f3120a 0xfce06280b70146 0x24043638c6111fd 0x101c43d8b4f11f6)) (q (w 0x174c14d46b78146 0x32c17588868537 0x22e407c837316d6 0x148c29888e50f8a) (w 0x83c549820d03fe 0xc544a486bf0d82 0xa6c001831718ca 0x319214dc16b025e))) (q (q (w 0x1adc14d81a914b6 0x2dc1f987ed04aa 0x42426b429b818a 0xc546308a9e85d7) (w 0x28c1888407169e 0xe2c3e343f384aa 0xc5c18a8a9301ea 0x135e14d80c504aa)) (q (w 0x144c1f98ab70139 0x299204ec12f096a 0x234409f85ed169e 0x83c48485b307b6) (w 0x27448589050d8e 0xa6c06280b70146 0x294531409d89ae 0x133c088810107a6))))) (q (q (q (q (w 0x4fe35484a910f6 0x276062809d155d 0x2e542a7800b12f9 0x13b4257804b11e6) (w 0x3162b786f109d2 0xa6e33883a90dd9 0x222a1f9cba711fd 0x23b446087cd063a)) (q (w 0x253c05483f3174e 0x74c4c58393074e 0x13b4352869d0096 0x15bc09784c109d2) (w 0x1acc00a431d8146 0x101420843f38d62 0x2dc18e809c89af 0x22e40a688fa863b))) (q (q (w 0xc541078a9f0f8a 0x13a434e84a903a6 0x15bc12a8311025e 0x27405b831d0146) (w 0x70c33780c4829b 0x2e40bd40c58ade 0xc5c2c9880501ba 0x3144528a731416)) (q (w 0xeac1d3894f02d2 0xa6c4c5889b11e6 0x1a7425484af0096 0x4bc27484ed0d4a) (w 0x2740a6856f182e 0x8a204ec0a3016e 0x28f43fb82d90716 0x25240fd87dd0ca6)))) (q (q (q (w 0x2de00187f1062a 0xab41ec80430819 0x121410b80438b8e 0x213c46780d90ca6) (w 0xaa412f40b991f2 0x1c2c38c872900ba 0x1763da88a90e0e 0x121410b87030085)) (q (w 0xb6438480d900ba 0x6f41ec80ae8087 0x1d843a085c7080a 0x2144468868b0ca6) (w 0x39c02188b50f82 0x2e9c0c180b901ea 0x252418b80031632 0xc540ff820d03f6))) (q (q (w 0x3d41c588188087 0x11f451e88ff10ae 0xc544a481fb0086 0x2dc27a84fb062e) (w 0x16742d586bb013a 0x9540018aa08087 0x3d41c581a880bb 0xc541078a9311f6)) (q (w 0x95402e84f5062e 0x2342021c043013a 0x13d427d88f900ea 0x1d600187f1120a) (w 0x18a429180d912d1 0x1afc36087f70c36 0x11042f38139162a 0x28c25488d70fc2))))))) (q (q (q (q (q (q (w 0x1e4c3f287eb0b3a 0x31843fb40b78006 0x1fbc28283e7080e 0xd543f887f9016e) (w 0x95405180030622 0x2de2ce8043013a 0x85c5ba81ab16cd 0x2e658c8ba701b2)) (q (w 0x14c405c8a3d11fd 0x1b040fd86170a46 0x1ef446783150d7e 0x23e448088dd1162) (w 0x85c156839a8173 0x23143e888d906a6 0x6ec5d38ab70e12 0x1b8416c8b190356))) (q (q (w 0x2dc27a84fb0172 0x123a062c09d0086 0x1ce4202840d015e 0x1dd422e8527096e) (w 0x1afc360870d0ec2 0xc5c07383150d16 0x1f0448588d1029b 0x2e406288e1116a)) (q (w 0x27405b84f509f6 0x2adc62540b78086 0x17427a84fb078a 0x95402180b700ea) (w 0x1cb444d4043813a 0x27400187e309ea 0x13d444d88ad0086 0xc02187e3113a)))) (q (q (q (w 0x2ddc3fb4043813a 0x1aa437881d3136e 0x1740a687f880bb 0x1e4c3f187ef0fd2) (w 0x13c427b87eb0fca 0x274021857b09f2 0x237a021c0a30006 0x1f7202ec00b002a)) (q (w 0x10c00183811292 0x279c504814a80eb 0x4bc1a48c53038e 0x1bcc35483a30742) (w 0x1d603a80a30086 0x3741fc8a7309a1 0xc3c18683170f6e 0x167400184a90d4e))) (q (q (w 0x2de55b87ee813b 0x1b1c3f9809d813a 0x1fe43f888690fee 0xc051804300ea) (w 0x2dc22c80a28173 0x2a8405bc0030fe2 0x95400187f90172 0x13d426040b980ea)) (q (w 0x21ec01580a4818b 0x26a20a6c12f09ea 0x52c11b86bf005e 0xc5c16780dd109e) (w 0x6a648087af11fe 0x2adc42c837f1035 0xc5c07a8949054a 0x6a436388fa83ff))))) (q (q (q (q (w 0x21a40ff890111fe 0x1a8c34f830f029a 0x4bc5cf8b450b12 0x28c1d0834918a6) (w 0x2e605c80750086 0x2ab447789571269 0x1bac34f86b50ce2 0x1fe402e856f136e)) (q (w 0x1be418c83a104aa 0x26dc27c8846829b 0x2ec40a68349025e 0x2e437c80030742) (w 0x10e03a80430146 0x100c26d89670819 0x12a433781250dda 0x101438f805a80eb))) (q (q (w 0x17205cc40d082a 0xf6426889e30aaa 0x36410a80750172 0x1fcc18b848501ba) (w 0x12a4284898d0fd2 0x1fdc12687f10d52 0x28c02187db1392 0xb5457440758006)) (q (w 0x25943f487dd090a 0x5362ce85eb13d6 0x29c03482ed04dd 0xcfc09981350f6e) (w 0x178435185a5155a 0x101c5d285f10ce2 0x12142074069849a 0x16c03487e907b6)))) (q (q (q (w 0x1c5438387650e32 0x7ec10882050fba 0x3dc07380d9062a 0x1fbc0a687f3062e) (w 0x28c4e487f700ea 0x9343f887930fca 0x1a600180430fb6 0xc5410a80cb0c21)) (q (w 0xc5c1ad83b5076e 0x14244c687e90fe6 0x1f943f586a90952 0x10c3ed87f10f26) (w 0x1a41d387e10726 0xc5203ac0030146 0x39c1da83b70c22 0x1fbc0a6c31701ee))) (q (q (w 0xe4c1d387e100ea 0x1f943f580a300d2 0x1a600187f10f26 0x189c10885b50fdd) (w 0x1f743f9823f0fd2 0x314c1c082f500de 0xe8443483470fee 0xc443ed80690fc6)) (q (w 0x28c35480430006 0x1d627d818c80d3 0x15fc30b85671535 0x7ec1ec84b70b8e) (w 0x3dc06c83150172 0x1d44158485062e 0xc2ce80c51062 0x4bc44188390d52)))))) (q (q (q (q (q (w 0x63602180a31392 0x29c175895f0ff9 0x2ab419f806704a2 0x20c43c685670aee) (w 0x21ec14587870d4a 0x28c4cd84fb138a 0x4bc5a288830086 0x20c427a813e80cf)) (q (w 0x36405c83d907b6 0x19c4158485042a 0x20e4419818d106a 0xc44189c9104a) (w 0x1a409780430146 0x6a60a68830831b 0x209c41680a3018a 0x1dba0ffc0430f36))) (q (q (w 0x20ac36d81b30c06 0x26cc4e284e90ffa 0x53441884f50952 0x209c416812f0d52) (w 0xe9c41181ff0f36 0x81602183930146 0x2bf42d183290d4d 0x27144ca83ff1616)) (q (w 0x1aa427a84a9027e 0x1bbc24681a9025e 0x7fc10288390cd2 0x209c3cd88331046) (w 0x1a40218825105a 0x28c0c683a70726 0x9340778442827f 0x2bf41e941a98d46)))) (q (q (q (w 0x7fe09784f510f6 0x21043d482e510f9 0x218c032826a840b 0x8c15081eb0582) (w 0xed406c80cb03f6 0xd6c18a831706b2 0x8e49182050272 0x16cc172821110a1)) (q (w 0x241400283db129e 0x28c47c88d10f76 0x1944174205849a 0xd2c3d788ff000a) (w 0x1d640a6887c841b 0x222a01dc3cb0076 0x23b446087cd029a 0xec0028065105e))) (q (q (w 0xe4c1028023041a 0x28c1d483a70756 0x2e2011c24d0696 0x20bc05488a3090a) (w 0x6403283db129e 0x1ecc44a889f000a 0x7fc011889b113a 0x1a9418689c50352)) (q (w 0xd2c1268a330676 0x4bc0c683ab027e 0x1a402180a30006 0x13ec55c882a8077) (w 0x20cc41c812f02a6 0xb0450a82ff017a 0x314c1c081c70792 0x26141a483a30cbe))))) (q (q (q (q (w 0xec37983a110d2 0x28c354804300d2 0x1d544ed86e88077 0x4fe55b883080d3) (w 0x28c00187db018a 0x2bc02d41538086 0x2fac2d6871d0822 0x100c18a82150d7e)) (q (w 0x20d455b883110f6 0x1f6c033882b02a6 0x10c413882d0006 0x32c0f580f880cf) (w 0xd645978315042a 0x20d4415831706b6 0x20c425480c5138a 0xe4c1d38823156e))) (q (q (w 0xc3ed80a300ce 0x19e021879b104e 0x1a9418781ff027d 0xe841a48b9f168a) (w 0x20cc0978067104a 0x28c00187db1076 0x272033c03b0086 0xc3fc87f1016e)) (q (w 0x139419f409d8076 0xa414f40b78dda 0x1afc14381fb0c2e 0xe9c1d482f9062a) (w 0x251c05b894f0fba 0x2db42ef869b0d46 0x2e445d285e3150a 0x1b1c3fb86690bde)))) (q (q (q (w 0xc3fc809d0fe6 0x19c126803b0146 0x238c41788a28053 0x227c44d800500ca) (w 0x8c44e88a50f66 0xc340d489c503fe 0x28cc19d83ab0d4a 0xa4097834b1106)) (q (w 0x19c126803b0146 0x21a436387f68047 0xbd434f87f90fe6 0xcf46298337025e) (w 0x93401183a1068e 0xec051800300ce 0xc540f588b28047 0xed4165813906b2))) (q (q (w 0x2a418b80f701ce 0xe9c4a788251046 0x20c441c83930742 0x1a7425481d31316) (w 0x13b4274804b0d4a 0x1f6c097856f09f2 0x8c02180a30006 0x3bc19482768053)) (q (w 0x1ba42c583fd00ba 0x1aa437880d10462 0x19bc2ce856f0626 0x134a01dc24d12ba) (w 0x257433785eb0b3a 0x1c7402d4067849a 0x149c20880af0e72 0xc5c07b86c1096e))))))))) (q (q (q (q (q (q (q (q (w 0xec3fc80670fde 0x10c18889d30806 0xc4c3f487e50fd6 0x93401180a30ade) (w 0x1f6201dc0030052 0x2ea4021c7dd0716 0xf6c2d983170422 0x1fa418880d10fde)) (q (w 0x8c051856f0626 0x16e0018029049a 0x16c033c6c70ff1 0x1fdc001803b0fe6) (w 0xa4126813b0006 0x29fa01dc0a30046 0xec097834b09f2 0x28c014824d0ade))) (q (q (w 0xbc420440238046 0x1fd427a84a910f6 0x2462014c0230006 0xe2c42a403b956e) (w 0x3d440b894900b7 0x23f401d8023062e 0x297c01188370052 0xa60118311106e)) (q (w 0x44405289a50f41 0x1024038897502a2 0xd2c09784f510f6 0x1c45048150813b) (w 0x289c1c98a4e8147 0x1f240518409029a 0x222445088e9117a 0x246c097834b135a)))) (q (q (q (w 0x1fd4014809d11fa 0x15fa051c0230006 0x3642b380b9096e 0x3dc19e833917f2) (w 0x53418b84850726 0x28c27d840911aa 0x95447488bd0f92 0x4bc1a589ad1112)) (q (w 0x27447e88a11236 0x8c00187f50052 0x1140358c5a815f 0x1bbc4c981790296) (w 0xec1a5812f0d52 0xc5c06e80f5102e 0x23f448d80af122e 0xc3fa8029013a))) (q (q (w 0x16c40b40af8046 0x16cc48c80f50422 0x23541ed8ab7062e 0x2bc48780a309f6) (w 0x1fd4014809d11fa 0xea02dc0230006 0xa44c180690de6 0xc3c18681ff11fa)) (q (w 0x2e7c629869f0d4a 0x246c02d83a10692 0x8c00187f5025e 0xaf43d5894e8053) (w 0x12c37881c3136e 0x13e4274869d09da 0x1f9a02dc56f025e 0x94c487860703da))))) (q (q (q (q (w 0xcfc15d86c70ce6 0x1b44a7892d0dda 0x1a943508a0b102e 0x13a425488fd0d3a) (w 0x26c37a89171232 0x13b4025840900b6 0x1fd427c812f0ade 0xa4483891b0006)) (q (w 0x8e43b80038046 0xa6083811b07b9 0x1a601680370845 0x2c4a036c5a50e01) (w 0x874607409d8d56 0xd0c12683030b4a 0xc9c1168bdc8147 0x2de07f87ae815f))) (q (q (w 0x6440a5802d00ed 0xdc51e40b98132 0x316587864507fa 0xf5a065c57909dd) (w 0x112c00580150026 0x1554261809d0d4e 0x119c062409d8a8a 0x3be386831481cf)) (q (w 0x1eca05cc0b9064d 0x172207bc0ff021e 0xb3451d40f9808a 0x2b60568a988273) (w 0x234a09dcaef06bd 0x7340a5413f8382 0xf543a2414d80d6 0x52c0e080a682a7)))) (q (q (q (w 0x4260328109029a 0x1eca0c6c10f064d 0x1eea0c8c21d045a 0x29a0e0c21d045a) (w 0x86c13582e105da 0x1a940528a2683d7 0x83623f8584840b 0x5440a780bb11ed)) (q (w 0x3ba10ac12f041f 0xdb442c40ef9732 0x8c62a28c348437 0x185211bc375107d) (w 0x49c0a8423f8b3e 0xd8c0fc425381fe 0x91c50185a1181e 0x2f841e884ce850f))) (q (q (w 0xc9c6048047043a 0x2f7214fc11302a2 0xc9c10e822f065e 0x1c403280450226) (w 0x114129829e808b 0xffa022c3030696 0x2a0433040318062 0x17a42ce899e80e3)) (q (w 0xa962a2860e853f 0xb9611282390f41 0xbae1c4838b107d 0x2ba178c5451765) (w 0xc9a057c327045e 0x1e3a17ac30901fe 0x133a17fc0ff021e 0xc4e1f789e108ee)))))) (q (q (q (q (q (w 0x2c3a16fc75305bd 0xb4a073cb4301ce 0x8b43db42d38c46 0x45400b4315843a) (w 0xb9c13541038206 0x87400b431797d2 0x83434a431d845a 0xca62298584841b)) (q (w 0xcbe258813309d1 0x3052078c0f10c09 0xd0c41d403f807e 0xe8e11289bc86a7) (w 0x1e321e2c1b50e51 0xf2e40f82330442 0x89c10e822d0f09 0xdc410d43cb8796))) (q (q (w 0x22341c388408437 0x8b43cc43e78436 0x8e400b440f8ffa 0x49c1e54441844a) (w 0xb545464443829e 0x11de2a786d088b3 0x29a23ec1151819 0x12de2fc82e7176a)) (q (w 0x4c6098815f01b5 0xb9c25b824b04d9 0xe1440b415f8bf2 0x130615f8b46896f) (w 0x1a4222bc1a708ad 0x2c3be44c38582 0x69c1e244d38026 0x136e30b868e878b)))) (q (q (q (w 0x2b62284c6090b51 0x2062289c6550c82 0xf4056452792a2 0x162657f8140815b) (w 0x162e08780ff0f71 0x164e0d680ed0279 0xb740d8c1b10779 0x11c09a80a68b93)) (q (w 0x1a14229848a8ba7 0xb6412f448b8cfe 0xf601e80410f36 0xc2020c371046d) (w 0x193431e403188d6 0xa962a582a4846f 0x239a235c5a11401 0xc340a346038bce))) (q (q (w 0x18162f58c40828f 0x94a307c3511811 0xc3c0984253868a 0x18461a586b88263) (w 0x4220f5c00f03d5 0x9540004109800a 0x3ce00280f28003 0x3820ffc4a903fd)) (q (w 0x2f6c18b40e1800a 0x2e60cd80b8862f 0x87e10f830d050d 0x1e1a143c2c505a5) (w 0xb164388865025e 0xb4e29781b3146d 0x1856005801507b9 0x2f1a31ec3430671))))) (q (q (q (q (w 0xd0c52046738686 0x1a4649186608d17 0x6b413e83990779 0x614066803e8733) (w 0x616126833e819b 0xc9a35bc74f0f15 0x1eda35cc10f0472 0xf4236dc11b020e)) (q (w 0xb5c0d846e1806e 0x1c062cf8c188363 0x5e08d8107002d 0x1eea381c7951775) (w 0x1702383c11b020e 0x1dcc247470d8c8e 0x48c31e47158e4e 0xdbc1b687fe8e33))) (q (q (w 0x1c7e1b9883e8e3b 0x207a396c71d1002 0x5b239cc7fd070a 0xb5441c416d8c5e) (w 0x1d16001886a8e83 0x1d2635085a50e05 0x18d434d85a10051 0xfbc2fb822f0b8a)) (q (w 0xc0c1a28a208c6b 0x222434588228e9f 0x3400287b68ea7 0x1d861c388568eab) (w 0x1eba3b2c40710e1 0x2b8c2e1476f824e 0x57e1a1815e8eeb 0x204c40c81d3102d)))) (q (q (q (w 0x1a2c42a477d903a 0x1eae15183bc8f27 0x204a3dac9510e39 0xdbc40e88191552) (w 0x20723e2c52d0f7b 0x1f123e4c6b506de 0xb5436087c90726 0x1b123dac3bd0f6a)) (q (w 0x25443da47c58c66 0xa54010807e8f6b 0x14dc3e24021852e 0x1dc4392802080ff) (w 0xa9c1f0862300fe 0x201c3cb862b0736 0xd5c1c9836f0f7a 0x6e40da81a7035a))) (q (q (w 0x6b43e487b50762 0x1ed40d6871d0f6a 0x59628b8164852f 0xa9e16a862b0d05) (w 0x23b4153836d0ed9 0x11d423789b70dea 0x10ac0498091011a 0x23d435a84330862)) (q (w 0xa9c2be88e0854f 0x2d8214bc2970726 0x2dd458689691156 0x2d844b442a787c2) (w 0x31622bec623050e 0x1bd437486e70ae6 0xc0c58c87528d07 0x6d4341871d9116))))))) (q (q (q (q (q (q (w 0xe4c556839b0152 0xa5c43f87a70606 0x26dc37a871c8d07 0x1c7614b83930306) (w 0x1d4e31583851081 0xef40d688030cfe 0xab41518aa91116 0xe4c14b871d0d06)) (q (w 0x1bb45c487048d07 0x22145c185670dd2 0x1aec1c983af0d06 0xb345ac4683852e) (w 0xc0c48b868b1072 0x1a2c25b87928e3b 0xb5439c84b78606 0x1c764a8871d1632))) (q (q (w 0x1ce6460828716b1 0x1c723c9c3850ed9 0x23b439c471d9552 0x23ac000473987c2) (w 0x245c345829b1072 0x1c741de47a78606 0x150c2a8898e8e3b 0x1bb448b87a70cde)) (q (w 0x12da3d3c4b51032 0x1e4c4f944b7859e 0x1afc5ba8b0d0c56 0x4dc2b787a707c2) (w 0x6b45548303155a 0x2d5a38ec71d036a 0x238445a87c10afa 0xf84360852d0a6e)))) (q (q (q (w 0xe5c38e879392a2 0xa5c1c98683072a 0x216c4a88b5a8d07 0xf8436085370afa) (w 0xe5c46488f50faa 0x1a0c2bec88f072a 0x26d46104683852e 0x24f238ec56f0d3a)) (q (w 0x23aa3d3c8eb0aa2 0x154437585970cda 0x11c38e47b5892e 0x15bc37587b50cd2) (w 0x3745c747bd8dea 0x103c041832700c2 0x48c34f87bd0876 0x15bc37586690e3a))) (q (q (w 0x279412a84a30dea 0x1acc1a18a0305ce 0x174c09981350d62 0x1bac33686690e3a) (w 0x205a030c6f50ade 0x1bac33489510f7a 0x1e82207c6f50ade 0x4cc207800b07e6)) (q (w 0x15bc37586690e3a 0x103e37a86b10d66 0xc9a3e2c6830726 0x10ec18e8819022a) (w 0x280c31e813312a2 0xef23e4caad0686 0x154400081a10e72 0x1f3425a813702d6))))) (q (q (q (q (w 0x149c3e48839089a 0x2c1f98a1e8e73 0x23e4c6b10d66 0x1ce43e447cd8342) (w 0xe4c3e2888b072e 0x1a0e341869f052e 0x1a0c14b8ab71109 0xe541cb87928e73)) (q (w 0x1afa341c6830e72 0x1a0c4a888030ea6 0x254425b4739852e 0x20b441382a6896f) (w 0x68458c403d807a 0x147c01e80010ea7 0x12dc25a81370d82 0xe4c39c8395072e))) (q (q (w 0xa5c2be8683052e 0xa5e1c98aa8807b 0x21843d18867054d 0x1cb442e44b7807a) (w 0xb544a884b7072e 0xa8e01e88730546 0x217435f862b0e3d 0xef40d68801072a)) (q (w 0x2c343ae83c5007a 0xa8c1de83e116ea 0x21cc43087a310ce 0x200214bc03d052e) (w 0x1ef456c42a392a2 0x21ca25bc6b30d62 0xe5c15184b7054e 0xa5c35a885d072a)))) (q (q (q (w 0x21843d188670726 0x21b214bc003007a 0xc01e8297156e 0x223201ec03d0046) (w 0x26da14bc6a90d6a 0x242a151c2971796 0x1eac1cd42a786e2 0x1f440dc8b231666)) (q (w 0x27d431e439b91e2 0xc2c01e839b1076 0xa9c1b881b90726 0x272443842a7807a) (w 0xf415388750737 0xdbc40d42a78726 0xddc40044b786e2 0xa9c07684b710ea))) (q (q (w 0x272444442a7807a 0xf41c982a7111a 0x12de297816e854f 0x247443983711115) (w 0xe4c01e82a3054e 0xa9e34589188547 0x6b42becb191076 0x26dc378836f1036)) (q (w 0xc1401e82970726 0x242c21c821a8d07 0x2c64419421b807a 0x1a0c1b8821a8e3f) (w 0x2924420421b8546 0x26e444281b9070e 0xa5c1c9821b111a 0x10210dc2a3007a)))))) (q (q (q (q (q (w 0x21744dc886d0872 0xa5c1c9821b10ea 0x15f2020c2a3007a 0xc0c153421b8606) (w 0x1c2c02c82be852f 0x147c31b80e30916 0x216414b883b02b6 0x206c39383850ee6)) (q (w 0x6b40da83b1078a 0x1bb432f821b0342 0x242c4db856f1796 0x1f441c984b5026e) (w 0x86e01e88c511e2 0xe140f2855f02b5 0xef416688590547 0xebc09b82971076))) (q (q (w 0x15ec01e8393096a 0xe541cb821b0372 0xf443a804106ae 0x3b44fa871c8437) (w 0x2f2c375881b0cd2 0x1ac459e856f0f7a 0x2164151891d0d66 0xebc09b83bd059a)) (q (w 0xf441d8393096a 0x206c2a8890a8547 0x6840d681b902b6 0x4dc14b82a3054f) (w 0x1ac459e8393096a 0xa8e01e83570d66 0xa5c41d82a71631 0x1acc3588b3d0546)))) (q (q (q (w 0x12d409b88750436 0x1041ab803d0726 0xa5e105825a8437 0xc9c151c0dd0279) (w 0x48c09983dd045a 0x99c31e83431406 0x1852153c303155a 0x28fc42843b18026)) (q (w 0x1ba42b385811066 0x56c28f83870d9a 0xebc09b838903ca 0x26e41ab803d096a) (w 0xa9e1c982a704ce 0x26e4153838915e5 0x12da153c39304ce 0x28ec09e82dd019a))) (q (q (w 0x21ca16ec0ed0372 0x20021cdc3930736 0xe6c21c82dd05d6 0x26e4153886710da) (w 0x99c02083950726 0x112c1d840418436 0xa9e28a86a68437 0xb76325855b1321)) (q (w 0xce21cdc65f12fd 0xc020435586aa 0x265432889a08083 0x153c32b89908763) (w 0x5cc05580cc896f 0x3b40d6859302de 0x23d4368851f0286 0xdc444781ad072a))))) (q (q (q (q (w 0xe2440e80ed04ce 0x336020803d1242 0x14563258a49123d 0x15ac25f8ab513b9) (w 0x191431d891517ee 0x1a2c41e8b19123e 0xe1c42d85151236 0x6b418180cd0d9e)) (q (w 0xe2440e80ed0726 0x12fe020803d1242 0x2c6448f864d13ed 0x156e345891a8a2b) (w 0xc0c0668515107a 0xe4c01e89210372 0x8c02084bf121a 0xe2440e40cd8082))) (q (q (w 0x164c38c883c897f 0xe4c3c084bf04fa 0xc0c020803d1242 0xe2449044bf819a) (w 0x56a28ac041007a 0xe4c25a83710ab6 0x794181803d1242 0xebc25f857b026e)) (q (w 0x248436680410a2a 0x8c0668041007a 0x1341e3403d8082 0x1fc1f082868083) (w 0x2c341f088aa80ff 0x56e2a88adc819b 0x79637286670436 0x26dc5d887bd1871)))) (q (q (q (w 0xed458b80cc850f 0x69c06643c7807a 0x79225fc3b7076a 0x29cc49e45158d62) (w 0x156e1d4894f11d6 0x157e5ed83430f39 0x7922bec3030ab6 0x24dc277869d13ae)) (q (w 0x11c002800f0096 0x157a2adc55b001a 0xf449f455f8606 0x150c28a8b3c8b27) (w 0x253c47580010f4e 0x2f2c14383a9074e 0x15bc3e98ba7123a 0x145649f890a850f))) (q (q (w 0xf425a8137050e 0x7942a1893c850f 0x2104491888a83cb 0x1ac40308b0a8c6f) (w 0x157c2b789b70f6a 0x15f2030c6f51762 0x18637a80610ade 0x17d419383a31695)) (q (w 0x185c3188905045e 0xd0c5ab85930d7e 0x164c18180611066 0xff421f828480c3) (w 0x16842fb85c703f2 0x45408182470746 0x185c538822f064e 0x20e41a18bd30d7e)))))))) (q (q (q (q (q (w 0xf418184b51246 0x212c3cf83c68207 0x18dc0818b59108a 0xe141b7803d00c2) (w 0x40e01e8a8080c3 0x15bc2ad840f0dd1 0x40c5ab8b590dea 0xf45d385930606)) (q (w 0xa841ac406180c2 0x1b0428f800105be 0x33403f872d1006 0xed40d081a7036a) (w 0x201c3cb880d076e 0xf425a813700c2 0x150c61c40618622 0x1bd449e815b03ca))) (q (q (w 0x14543e988eb0ade 0x1fe3e98bd30dbe 0x20ec03f89231239 0x2164181803d06a6) (w 0xa1c030881b070a 0x18618180611036 0x2b6203fc00310e1 0x74c246815b0d62)) (q (w 0x68433486f50ade 0xc400803d076e 0xf425f40cd80fe 0x219c3d1886110e6) (w 0x33603080cd0006 0x164c081c00310d9 0x21d2066c061019a 0x18406681158006)))) (q (q (q (w 0x15ec133877c80c3 0x33603083890cee 0xf406686911031 0x2442066c0610712) (w 0x56e568853d0c76 0x2c6058863b1211 0xeda0d3c38900c1 0xf406681a715e6)) (q (w 0x1a244758596819b 0x2b642b681c30cda 0x26443d282dd0c76 0x248c43941a78aa6) (w 0x18401e82eb034e 0xeda0d3c0cd1002 0x164c43641c3807a 0x21b20d3c0cd034e))) (q (q (w 0x3340d386f1127e 0x1860018061007a 0x70a066c64b08ed 0x18603081a7835a) (w 0x280c3748509054d 0x1014247840c8387 0x1dac3b387630ee6 0x14dc1db8ba1036a)) (q (w 0xf41ed83e10d82 0x11f419341b58b26 0xc0c117821f17ae 0x24520e9c36f0686) (w 0x23d41d781d3036a 0x207435d88c90fae 0x9aa0dac061034e 0x6d460682af1496))))) (q (q (q (q (w 0x4cc1d68bc51246 0x19cc345824d026a 0xdbc42d891b0146 0xebc1818343070a) (w 0x207435d87d7007a 0x1840118061034e 0x2a041c2885a8147 0x28c41e81a7103a)) (q (w 0x1840118061007a 0xe24515881c8147 0x1840518921007a 0x171a01ec0610046) (w 0xc41f406194fa 0x69e27887208147 0x6d6480863111f5 0x1c320e9c0c303c1))) (q (q (w 0x1a8c4c441e59766 0x2b1a10fc6350bee 0x15d43b4428789e2 0xa9e31288fa8543) (w 0x6d2157c30f14e9 0xed216ec6171276 0xb7447f43598726 0x2f4c36f86bf0c56)) (q (w 0x213c18183430abe 0xf43a2803d1202 0x213c16788fe85bb 0x101637a803d078f) (w 0x17d419383a30301 0x204430b81b5045e 0xc0c1a18a5b0d7e 0xc435803d1202)))) (q (q (q (w 0xb7420288f90e0a 0xf41d7884f1202 0x16440c781d2836b 0x15bc25484e9050e) (w 0x13c45c041d389e2 0x87c20442878952 0x87e11784f1034e 0x312216ec24d1465)) (q (w 0xd0419b44058306 0x7bc19b440f8606 0x17d413a41ef83da 0x9940634275845e) (w 0x253c0f6823d04c6 0xc8419c833b17b6 0xc0c0bd80d5070a 0xc86099896e84cb))) (q (q (w 0x5e4116821d02a6 0xd0c2af832702ea 0x5e608c830304aa 0x11de42b8b191085) (w 0xf4223ec6b11625 0xf4a098c09f0262 0x123e4f082250472 0x1fe20f8c3f303e1)) (w 0x1b0448c43f398a2 0xd7225fc5590a3e 0x5ac25f847d0d82 0x25fc3030a3e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257818525302825),(1,53),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,8855396521617889861744),(16,663568504858214719061443706896),(17,2080948),(20,75565722854139123649912966),(21,7969822190145161576581),(24,125357748953229),(29,138553900933205),(30,5704785945),(31,2877899257575767162896),(32,8560226109437931724809),(33,1139494271561465880),(34,972894629648474265),(40,140754602909886),(45,1148557008301531289),(46,1053962173263577112),(47,9740205152083120300036),(48,69219342083151319486726307),(51,1134990676565205016),(52,8560226109437932511365),(54,127558852591779),(55,1040442027794571398),(56,9334867688567876165660),(57,941344691298836612),(58,1148544913942061209),(59,900812294115631236),(60,900812294652502148),(61,3984699404446899347473),(63,1884340),(68,1085494519158710445),(71,1035927430970384412),(74,14942214005766452543494),(77,77380661429847424087826566),(78,76473782503115174597796018),(81,12081004588),(82,13356130436),(83,95668115996806),(86,237708063293524588113074257929),(87,4381527900321481439729077982666900),(88,76473302856242410617176160),(91,64079746890597291390959700),(92,4056954869442607325415189937070228),(96,105015240040582),(98,76473450461726245536760008),(101,76775054668774155249500310),(102,9445872513900143714509),(103,106106362101788),(104,9408979012006949847192),(105,9224371956933029175443),(106,119859250946199),(108,62128917061649),(112,534847829968333896031388483717),(113,50583239335955),(114,837725059920863261),(115,633901773896662857417586540744),(119,14647012061240600272902),(120,382828510462550021),(121,8560329674634155966597),(123,7084364964907732607040),(124,905319193217540233),(129,15033860192),(132,55617007930405251917725829),(138,16912908412),(146,1148547113099509926),(148,122060287451283),(152,63475874276603634581143684),(156,436884901003075613),(157,69520282099321236998004886),(159,783714856385847430),(163,1040435978467221653),(166,55616823408919120069165201),(169,66498779121444518171295876),(170,65289410679056260041703569),(173,1139541012483276900),(174,77380624486814178846965832),(175,72845197038143491309551750),(178,122606016749714),(182,37220919453081069725216976630066692112),(187,1148550411634417857),(188,959366237774946461),(190,1153061708514549982),(191,1153061708313116735),(192,815240603533221972),(194,1040435979473985686),(196,77380661380311127124738249),(198,6789217068525211033733),(200,7084364968756828586048),(201,1153061704688738463),(204,1126029113553207459),(211,140202833780934),(212,1040457420353462441),(216,35736879603729),(218,631425590184373861138412404761),(223,61026049794084),(224,8264956589474239889504),(225,348491517940595884793130612628865540309161),(227,869290396399902854),(233,633902377437140875556433395864),(242,596757829656321447083443396813),(243,860289793879400594),(244,8707894651363544965293),(245,55616971036922052972101768),(247,104465954021539),(248,9408785345675751891107),(255,959367886572560530),(258,118759269539972),(262,633898146676459607517467213856),(263,7969822200040766226580),(266,972878686528413844),(267,4169459609948582846505),(268,1126024166354886803),(269,1126028564334477490),(271,631418941719793994161368408198),(276,5756068751471416836120),(280,9335106465120168443968),(283,1085497816955330684),(287,9224444023324234522794),(289,1148524020201046166),(290,161631296610338),(297,972877035583201416),(302,328785315336847385),(306,23295224929398606322422114862748219233173796651140),(307,16980598869),(313,8560230603689764896913),(314,72846230069329015801716872),(315,140202900938930),(316,265737119375548439),(318,508942494772469785),(319,71032730632416633300484259),(321,131403183644834),(323,123709353795741),(325,127008090169491),(326,8560329682882238218409),(329,69217681669002059599462444),(331,454889953663721510),(333,1148555359436914863),(335,9335092958718527447213),(336,1148557007898976410),(337,81915763957782),(338,1139539363417989216),(339,8412670129459619012692),(343,12752191635),(347,70730720768154582065520804),(351,26391030816776),(354,8191327245212867690548),(359,8389533741),(361,4169401056556357263389),(366,127005942423699),(367,2271823009066154195719340926566406),(369,1085464828586475654),(370,1035953820524650642),(371,1085464828318040198),(372,1085473624947933318),(373,139098757431340),(376,9335106469518751998149),(377,9445818464105129156753),(378,828761848245592211),(382,1053966022762799317),(383,1144013822027309205),(384,4868352767089857845237123508388004),(393,571997517122971441599870042246),(394,6678482553739794333720),(395,72844569835334186436952200),(396,1153061708111864001),(398,8855252399832945541232),(400,959364587500765331),(404,490945691871977504),(407,14899937427),(409,1148547112965390514),(422,72846340790325854235574436),(425,1135008823070654504),(426,58035449914996010752606358),(428,12818325552),(430,1053963823134769180),(431,99516943638678),(435,140200283291802),(460,6346436628220253282329),(461,1148555356684542047),(462,106115691053190),(465,1062977070777671843),(472,77380587633865029909782733),(482,118477608307068424572575750),(483,1080980470345211988),(485,815242252061605928),(488,887298196832829572),(489,109412279795844),(490,950348591616016516),(491,1022406185653944452),(494,9224173766658688598148),(496,8389353557),(497,11953868503918762827780),(498,11953940561512800755716),(499,99514124288044),(505,76167935004419730180513833),(509,1026937276964864197),(510,954875284611965060),(511,1026932878649892996),(512,1026937276964839561),(514,34636696854536),(516,15436677319),(519,106115624247462),(524,8117526774615044055188),(532,8560262140434175893637),(534,1148524019999719574),(539,14942340130748496445506),(540,508960088569258009),(541,923326993851793540),(544,8855468579212129091696),(545,4381456091033199315280126414258216),(546,986377388634980484),(547,1058434982672908420),(549,128657491853447),(551,62129185333289),(552,53332622811168),(555,119686534126683053747281926),(556,508967237810921517),(557,1053962173800874068),(559,1062975419295498403),(561,9445818464106203160752),(565,1031441426414936227),(569,6510313551),(571,8855301941069993025568),(572,140200283259030),(573,8449599696438547783828),(574,1148547113099608242),(579,436889300592893960),(581,101553938307238249435103248),(582,140754603065563),(583,69823915650907828718575762),(594,1008921229187940496),(595,1080978822957408400),(603,9445881522747591991469),(605,1062976521022021796),(607,9408834890221602906269),(608,1324084681813336072),(609,9445818464107210014769),(617,1053962173263970376),(619,179225294831624),(621,9445818464106941382765),(645,68726255099945),(649,8744788135111843749940),(659,1080949680865411157),(660,8389353501),(669,68727060668445),(687,12147810344),(690,508966138030923824),(692,192420910940190),(700,1144037465621479582),(708,7010564410185925992456),(709,9297974253752878801020),(711,137454121533587),(724,1053968771944571042),(730,486444290798067748),(740,62126769283089),(745,11678179472),(769,8892371100950303678637),(770,1040457421158719657),(775,815249400431583365),(776,1148515772857000080),(777,9408879910272810295440),(778,75566497784037700388667526),(784,58830650449961),(785,8389484589),(816,139100367978524),(817,201218077835310),(818,16175194347),(825,1040431031671660694),(826,17181942011),(837,1040435979675386025),(855,2072827),(859,3006759),(860,8449437547608159756421),(867,8389533797),(868,436899746758762521),(877,7859128216003466666008),(880,887299847174111366),(895,141304224292960),(896,1085496718383685796),(897,66498890031626628634001542),(899,8265100711259184210016),(900,7583948848),(901,14499438098204019703812),(903,9408970009756571443397),(904,14794766178158820032578),(905,14610172612439680614406),(906,2271867584580155762065474714730502),(907,15089787958356128956422),(909,9777152703221035737092),(911,8264898011888127320096),(913,3219725),(914,3350797),(915,14351918195407746891782),(916,14462598659850004201478),(917,3187055),(918,102807827218460),(919,3219781),(920,1062976521022054601),(921,1004400035360940166),(922,3252501),(923,508942496181854240),(925,108313908920452),(926,77380144857966264442298513),(928,8855193795855399624744),(929,8523265054648699060358),(930,14228553812),(931,184665178854596613),(932,69823841895464978548695174),(933,3252519),(935,12752167065),(936,77380661308244186231382176),(937,88518269870121),(938,89070643503128),(939,571997516532545009258778001554),(940,89070240825423),(942,14499618272979467206722),(943,3252549),(944,1139542659267690540),(945,3252551),(946,110514274730036),(947,14352044320389790793794),(948,1139532766214004890),(949,14610298737421724516418),(950,425883413369146834369548369936),(951,7822149154515257950292),(952,15053020595190753755202),(954,71335183677961896250147016),(955,140200686035110),(956,1157565308946219104),(960,141304223629408),(961,9445818464107210014865),(962,774708206148550700),(963,1040453574210429078),(966,756693807639068712),(967,139648849559684),(968,1026909785281298532),(970,990910679573217413),(972,729668911339962396),(976,126454710026372),(980,837765198806908986),(983,954852191243370580),(984,810737003167514676),(985,864780198695960640),(987,729666712316706840),(988,1134996176338190460),(989,1008895386771816544),(991,68916889258320926755881160),(993,508942495040905241),(995,8412471988114417819676),(998,8117522257817987522593),(999,990909029164671124),(1028,139649185104004),(1031,1053962173263609884),(1044,1067470223769706644),(1047,72846303856298712361926790),(1062,69823915520289693616095378),(1084,68727060865116),(1085,14295810201),(1088,68727060865060),(1089,1040435978869874838),(1096,1053967671761666148),(1097,1148547663124029610),(1100,77380144857966262630260912),(1111,1130524467246309524),(1115,4612122903327317114900),(1117,1148547113166889158),(1119,70126147164364328548991108),(1121,508966136889843753),(1123,4169401049959085973529),(1125,8523427179288354660498),(1131,140202900865211),(1137,563012082607071317),(1141,1013405584475791494),(1147,828760198776799376),(1169,62126769553453),(1170,8449599696438547857609),(1171,508960089374457885),(1172,55531511914569),(1175,1153060608667246805),(1176,9445872513899808170197),(1177,2150158270771006118228631549427716),(1180,1026915284316102803),(1183,53330676531225),(1184,6778429481),(1185,53330676531231),(1186,1148524020670529670),(1187,6778429485),(1188,3557138473),(1189,563003286043754525),(1190,193140408490553001469529890820),(1191,140200551514246),(1192,8389304349),(1193,990910679572750483),(1194,122060287942854),(1196,35737349365785),(1197,292758717542408217),(1198,1071983720276500646),(1199,436900846606229533),(1200,118761551610006),(1201,139103322153108),(1204,2150158270771006118235229424582662),(1205,8301940162809621061767),(1206,77380144857966264374894761),(1207,7859114700806403817619),(1208,954858789118541908),(1209,8412530542063915925548),(1211,104466155503782),(1212,869292046204256390),(1213,8560190076241323565208),(1215,1148555359906414687),(1218,1153061709118554305),(1219,101166412488854),(1220,8560320698775009566884),(1221,631424986422665525107220693142),(1222,9224412494277075681449),(1223,1080992568060772464),(1224,1153061709319864540),(1225,1153060609002873052),(1226,1153060609606656197),(1227,1148519071995912345),(1228,91812442480648),(1229,110514274631720),(1230,114903864606728),(1232,1062977070912282820),(1237,9445746392767196111008),(1238,140200283406486),(1245,8449437547608159887508),(1247,1040453573807775894),(1248,8707908163813708046537),(1249,8707894651364685750405),(1251,127007888842905),(1252,1148557009375518910),(1253,140203706245310),(1254,77380661380308928101400766),(1255,9408924972660920434857),(1256,8449581680390569140357),(1257,1040457421292904614),(1258,1085496718383685828),(1259,10805059646),(1260,8671001134076987064454),(1263,4169292948172920094745),(1264,1040457422299799716),(1268,69823915520289693616095396),(1269,127008962584742),(1270,101167016493209),(1271,101167217819801),(1273,386269332112014665571836854288),(1274,83015275585556),(1276,8560320698774203957381),(1277,53332018438169),(1278,328785314464317460),(1281,104465954054307),(1282,17047126036),(1283,16980599013),(1287,990909030103982228),(1288,59380406591561),(1289,1153061708111863998),(1290,8523265054100017062022),(1291,7121271972651536089222),(1293,8707903660214080315556),(1294,328785314934104084),(1296,104465954128025),(1297,3726679198787327729689),(1298,91812442480676),(1299,118761350283417),(1300,77380661380308376332140689),(1301,35738288889881),(1304,139654956752960),(1305,12349390995),(1308,3579051196402905620505),(1309,53330676416541),(1310,1085497268072390820),(1311,35737148137504),(1312,1040435979876712617),(1313,139654956851252),(1314,508960088569258013),(1316,62126769414176),(1318,436889300727111688),(1320,1053962173263740972),(1321,990909030104375444),(1322,120960574890132),(1325,8389402653),(1326,120960574849172),(1329,1126026914529951907),(1331,70125113957525223174881425),(1332,8892235968219517862033),(1333,1148550411634647238),(1335,68727060791341),(1336,1080989263283986477),(1337,1810557),(1340,972878685320454280),(1342,1067479020399337635),(1344,35738289020969),(1345,9372026889091900743705),(1347,128658297274572),(1348,77380587593335931865243849),(1349,121510733480134),(1351,855785096216961193),(1354,7584186447),(1358,77077913394053208803385520),(1361,1153061708514549950),(1362,12953575568),(1363,122060287819929),(1365,138001461477542),(1366,12752142471),(1368,104465954128031),(1369,106115691282476),(1371,8389402709),(1372,508967237542551600),(1375,1126025815018324131),(1376,127008962560169),(1377,140203706269883),(1378,1071984270166999241),(1381,9408924951217289167008),(1383,8781695141207789469897),(1385,1941629),(1386,2292174757820739162940200003551238),(1387,1053962173263904832),(1388,1053962173263806516),(1389,815240603533221912),(1391,328789163828871193),(1392,436871705521192977),(1394,55531042054180),(1395,109406776270916),(1396,70126220964796988389924912),(1397,123314344747336099095494722),(1398,4169419077551936348201),(1401,1008892082800304153),(1402,6789216997048699789320),(1403,59380406263849),(1404,9335119980317432512564),(1405,2271892346101135253292025345753104),(1408,9335119974268373172288),(1409,76770700660638330011238416),(1410,53332421550100),(1411,62129588445220),(1413,1053962173263708200),(1414,68727060734029),(1415,1139543212379906244),(1416,141304223629376),(1418,35738087710761),(1419,35738087579673),(1420,62126769381408),(1421,508960088569225241),(1423,8634058123378244501636),(1424,6510207008),(1426,1139510221727825944),(1427,139100368142364),(1428,2147688455),(1429,76471236496580454073933848),(1430,120960776315076),(1431,53330676531229),(1432,132506923622601),(1434,59380406231075),(1435,864785694038827049),(1436,202684525636100104),(1437,53330676416537),(1438,1135035763589218428),(1439,508960090515644448),(1442,127006345027734),(1444,2877899262524307783696),(1446,207996898847158477818741964804),(1448,55531042054164),(1449,97314363261036),(1450,9482774990552233869465),(1451,1008905828776116252),(1455,141303418986592),(1457,35736879570961),(1461,2271899778577775274351287710793772),(1462,130857454854307),(1463,53330676359185),(1466,8389533803),(1467,105010944286761),(1468,8389402715),(1470,68727060865092),(1471,81915763957768),(1478,11953940565911115702281),(1480,1085496718383702182),(1481,1062977070777917636),(1488,8389484645),(1491,62126769553449),(1493,8560118005452542083217),(1495,127005942374550),(1496,1153061707440677054),(1497,1053968221517553861),(1499,99516809420948),(1501,544758907139085341769740632196),(1504,7822284272946888998961),(1505,8412530538214551486492),(1506,1144013822497169554),(1508,990909029164441747),(1510,1126031314254446770),(1512,828761849185075237),(1514,4612194978516493901849),(1516,101166412488767),(1517,12349489287),(1519,77078245444448235862671527),(1521,64383085249239957564981382),(1523,140754603065531),(1524,101167016493215),(1526,14899789971),(1527,1071984270166532259),(1530,12913157752992712359966),(1531,139653681987788),(1534,7859123712404174839860),(1535,98968060067892),(1537,8449581680390569533588),(1538,900812295256481924),(1539,6789217068525546537093),(1541,980477830443131674390876635142),(1545,68726255525965),(1549,9224457534123116609706),(1550,563005484463366189),(1551,1153061707574919358),(1553,9445818464106941358256),(1554,8449599694786998206597),(1557,9408970009754893353000),(1558,8855446054062535483441),(1559,8855247895676850700337),(1561,137454121820338),(1566,9408924972660920434854),(1569,12818325536),(1576,436884901003075609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369361 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14261818343180d 0x242c42c83f31075 0x12a425f43f38d82 0x148c58a876c897f) (w 0x210458b8b630a62 0x14563ee885110b2 0x148e3f98c511209 0x14de5d0862310a5)) (q (w 0x1acc358801302d1 0x1f7459d885082d3 0x14f410585228a7b 0x18c435f452384b6) (w 0x207c2a1c83b0a7b 0x2b7a291c523106a 0x20943f188950416 0x148c2a9c843113e))) (q (q (w 0x156e16687408a47 0x1f7440f81b908ed 0x22843498c2d0ab6 0x29c15d82510bf6) (w 0x90429182c1018e 0x4cc4b7833f02ea 0xdec1818aad02a6 0xd141a180790062)) (q (w 0xffc23088290262 0x12a426884cd09e6 0x24fc42841318232 0x24fc41944778fba) (w 0x11de23b8a810fb6 0x25bc0ba82c1018d 0x1eb43d98553129e 0x4c41c9832d08ee)))) (q (q (q (w 0xffc03c8461070a 0xd141a1837b0606 0x134426684f30062 0x1e625484bf0232) (w 0x210c44f850b1049 0x19a42d44131914a 0x11244e582770e0a 0x137406a81690dd2)) (q (w 0x68419f817b026a 0xb3429183bd0482 0x4d609884770726 0x4d40b4c5431069) (w 0xfcc29b8514826b 0x4d40bac859103e 0x1e41fb83850262 0xd141a1837b0606))) (q (q (w 0x134426684f30062 0x12a41b784bf0232 0xcfc06a817a80f3 0x148c1de82410342) (w 0x5d423b8393059a 0x4c40ba81690262 0xe141ff843d01ab 0xc41b780790012)) (q (w 0x12a426884cd09e6 0x12fc1bd83030232 0x1e614383450686 0xc82098c22507a9) (w 0xfe41e88bb302c2 0x46425484d10666 0x2a0209ac4bf0606 0x2ab43d687850726))))) (q (q (q (q (w 0x4d400680050abe 0xdec03c83850606 0xccc38786a6826b 0x1684254816189a2) (w 0xc0c08c8079026a 0x35203cc389097e 0x7bc1d488eb027e 0x11841328179047a)) (q (w 0xdec01883ff087a 0xe241b78bdb097e 0x1e41938037070a 0x7c206ac1190606) (w 0x1e408c83270952 0x294a09ac3e90606 0x35409a823d17c6 0xdc1c28bdb097e))) (q (q (w 0x4641818079064e 0x1b84256816081ab 0x12fc06a82250b72 0x1e45ed8119064e) (w 0x8e409840798606 0x12fc03c8a5c81ab 0x14f442140798232 0x50a098c89f114a)) (q (w 0x17bc4e7413581be 0x58612381ea827f 0x1b0a0b4c2d1052d 0x5e629a81758c62) (w 0x7ae3ad872b0cc5 0x99621e84490cb1 0xa0214bc00310bd 0x26ea190c363056a)))) (q (q (q (w 0x1f7a1b1c3030686 0xc1c38143f38006 0x1a5a1fcc4a90d4e 0x187c35e43ff8942) (w 0xb6c164896888ef 0xb6e05e84228593 0x12862b786f502f9 0x152c24e856b0b21)) (q (w 0x132a25fc4fd0df6 0x2c00983d107aa 0x12fc225c44b002a 0x1bec49880cd0c76) (w 0x3362a584fd0d5e 0x34c08e81c902c5 0x8c2b687510ed2 0x19641c383750716))) (q (q (w 0x10f406686af1262 0x12ac49287950892 0x1a9a066c54b09fa 0x1c0c183891b0e92) (w 0x1bc43eb800310ee 0x13f435784ab019a 0x66422540cd8a96 0xc1c35784cb07d2)) (q (w 0x46c3c780cd0952 0x34e27e854b020e 0x4762d3860b03f1 0x34c378837d03a5) (w 0x34e2a581130232 0x1a1a0ccc0030f49 0x190c22544bf85aa 0x12de378854b096e)))))) (q (q (q (q (q (w 0x127c4b589450dcd 0x7742a586f10b36 0xefc373451589fa 0x26ac22586070a2a) (w 0x13f4378893103ba 0x5941b343bf8a96 0x26b20b2c60b0b2a 0x1bc40b28149028a)) (q (w 0x112c4ca8b2c828b 0x254c1df838d028a 0x24c425b80d1021a 0x8c2a584fd0de2) (w 0x258c35780cd01a6 0xfc41f48b1e819b 0x1ac45e686e681a3 0x5162628be281a7))) (q (q (w 0x5261848107015d 0x29ba0b2c2d50771 0xe843a743678a6a 0x17bc1468a40871b) (w 0x7f410489328773 0x8262ce8a1a83fb 0xc42f8079114d 0x161405a8260877f)) (q (w 0x226a05ac1b700a6 0x6de45283bf156e 0x1af21dfc02507c9 0x1bd404d43e58a5a) (w 0x205a25bc7cb1236 0x1bd40e94287850e 0xa1c0b5891b096e 0x1fc35d83af122e)))) (q (q (q (w 0x15bc25082fc83a7 0x74e48b81d31236 0x74c143ca5b120d 0x23f20e9c90f0d8e) (w 0x2b20e9c1d312a2 0x96c13081830552 0x1841ea40ad876a 0x117a030c6a1095a)) (q (w 0x1ac4543426194fa 0x8843d042fd8d66 0x534308445f8466 0x12861a58127061e) (w 0x205c25bc2d91475 0x245c382807f0712 0x131648388371142 0x1456307821d0f41))) (q (q (w 0x128410e822d0f41 0x4ec19c44a18216 0xd141818011024e 0x142c172890e8277) (w 0xea22fc45f10aa 0xee2bd84c50dde 0x13161c28951102d 0x243c262817510a9)) (q (w 0x14b438282f904ea 0x1ac1a2857b0d76 0xf43fa83030c22 0x235213ac03b1142) (w 0x145412982d309f6 0x131601e87f50606 0x1e84501839302c9 0x245c0d984c505ea))))) (q (q (q (q (w 0x1bbc3078855102e 0x9d448c83870712 0xd1401d861100d6 0x2284181803d0fea) (w 0x9d652289168077 0x205c1c386ef10aa 0x228401d88fd00f2 0x148e52d8918898b)) (q (w 0x23f403c8817098a 0x4bc0a6403b8076 0x42c1a283030c22 0x117c1818326829b) (w 0x42c0a688370276 0x24641a28523102e 0x296c03c8816829b 0x5343fa803d11fa))) (q (q (w 0x21520a6c8a11232 0x205c41b83870272 0x131601e88fd00f2 0x5145438c4301a5) (w 0x1f2c368892f0aaa 0x58a0a2c6751236 0xeac3b485a90022 0x12ac0e185750d4e)) (q (w 0x192c31d8645150e 0xd0c0dc8303028a 0xdc401e88fd00f2 0x246c33a87f5098a) (w 0x205c1c3885504ea 0x1fd401e88fd00f2 0x28fc42a41459236 0x245a0e1c837070e)))) (q (q (q (w 0x91c1c9831702ca 0x6cc28a87a11406 0x183c1c48817068a 0x2154181861100d6) (w 0x145c2774165870e 0x13ec06d840902ce 0x49c12983710962 0x264035816501fe)) (q (w 0x205c0d981c30c22 0xec0a681450712 0xee45083031236 0x18625584c700c1) (w 0x1334267853f1765 0x2ec454341458666 0x1bd4235806101a6 0xedc48b88550726))) (q (q (w 0xb940d6827d147e 0x44c08387a10fea 0x241c18187cb0236 0x246c03c88170076) (w 0x512030c8a1106e 0x199c5d940d389e2 0x1bd432486e70b8e 0xedc48b88550726)) (q (w 0x1fd40d6827d147e 0x12b406a8327068a 0x34c350869d0956 0xc0c3e5883700c2) (w 0x1e440b803b120e 0x1f2c10f88a11236 0x18648d803b120e 0x241c0668409034d))))))) (q (q (q (q (q (q (w 0x2462066c91b0076 0x205c03080cd03a6 0x18648d88a100f2 0x1ac17a81610f41) (w 0x184430782270132 0x1fd41a2891b0606 0x228403088fd007a 0x102420d83a2819b)) (q (w 0x13e45aa826114fa 0x1e842d082770136 0x4ec0e982e5031a 0x241c18187cb019a) (w 0x1fd41a2891b0076 0x23f448c88a1007a 0x26e40b838f00c2 0x246c04d83a70e9d))) (q (q (w 0x18447e803d0fea 0x4ec22f409b9142 0x42c19384a1106e 0x246c18189190136) (w 0x23f401e87f5068a 0x102204dc8a100c2 0x13e42b784ed00b6 0xec483809b025e)) (q (w 0x23f401e87f51236 0x246a01dc8a100c2 0x85202dc03b071a 0x31a030c4f50226) (w 0xf0c2048417083a 0xce44b0839d0782 0x1b840f8891a8137 0x119c043809b0266)))) (q (q (q (w 0x133c2668379006e 0xd0418187cb064e 0xde254803b06f6 0xbf420781f50d4d) (w 0xec181891b0742 0x46c08387a10952 0x69c1434087806e 0x21c1f484091236)) (q (w 0xdf448c837b102e 0x5e448740878076 0x11b42a485c7120e 0x103c0fa86a705fa) (w 0x205c25483030742 0x41c3d0803b06f6 0x21c596891b0236 0xde4192891910aa))) (q (q (w 0xde01b803b06fa 0x1422043c3a11235 0x296c40b409b8236 0x13c4483803b06f6) (w 0xdf448c4037806e 0x47a01bc03b006e 0xec008800906f6 0x246202dc05b006e)) (q (w 0x16c047837d12a2 0xde01b88fd0076 0x1e84116845f106d 0xd0419382af03de) (w 0xdc1be89190606 0xde01d80870076 0x230a01dc52f0d91 0x1bbc4c8405b8c56))))) (q (q (q (q (w 0x23e2548a0e810f 0x261201bc03700fd 0x13ec53c407f8de6 0x2f605e814a819b) (w 0x1aa41d086f30dd1 0x14ec077876a81a7 0x198a077c52916ea 0x11e43eb411f8d6e)) (q (w 0x25c02480470f52 0x1e6209dc0a1013e 0x69c03c87bb165e 0x1ecc1d6803d12e2) (w 0x2f6c3aa83930682 0x34181835f067e 0x1240078005008e 0x28404f80970096))) (q (q (w 0x160cc813b06ae 0xda006c669006d 0xe4c597400f824a 0x1262f38036808f) (w 0xda025c59d006d 0x173c01b40978b46 0x2862eb8036813f 0xda092c5cb006d)) (q (w 0x173401b413b8bb2 0x5362ee8036828b 0xda0b0c5e1006d 0x178c01b41658bbe) (w 0x70e2f280368333 0xda0e9c5ed006d 0x17c401b41ef8bd2 0x7d62f5803683e3)))) (q (q (q (w 0xda10fc5ef006d 0x169401b424d849a 0x9862ea803684a7 0xda13ac66f006d) (w 0x174401b42878ce2 0xbf6335803685cb 0xda18bc407006d 0x92401b424f849e)) (q (w 0xcce2ed80368493 0xda128c251006d 0x27a401b439d93d6 0x101e4f0803687d3) (w 0xda204ca63006d 0x22ec01b441b95d2 0x11e6449803688bf 0xda250cb6d006d))) (q (q (w 0x12ec01b44c5953a 0x131e39880368977 0xda145c28b006d 0x29ac01b45158e86) (w 0x14de58780368a47 0xda29dc9c9006d 0x2e4401b4543947a 0x157e59880368aa7)) (q (w 0xda2becb45006d 0x273401b45939342 0x168e56280368b3b 0xda044c089006d) (w 0x274c01b45a59196 0x16e64df80368b53 0xda037c06f006d 0x180c01b45cb8eae)))))) (q (q (q (q (q (w 0x173e42680368b9b 0xda2e8c787006d 0x3cc01b4147828e 0x1b6036803681e7) (w 0xda2eac605006d 0x263401b417782ee 0x6260c480368baf 0xda18cc319006d)) (q (w 0x262c01b45d99426 0xa6e14d80368bb7 0xda2eec883006d 0x25b401b45df905e) (w 0x178e51480368bc3 0xda146c28d006d 0x257401b41a98352 0x1d603a80368bcb))) (q (q (w 0xda2f3c613006d 0x2ebc01b45e9942a 0x17b64e380368bd7 0xda062c0c5006d) (w 0x27401b429f853e 0x39e0738036813b 0xda189c313006d 0x290401b45ef9582)) (q (w 0x17d634580368be3 0xda2fbc673006d 0x2b3c01b45fb97de 0x6160c280368c07) (w 0xda302c749006d 0x30f401b43b18762 0x11f623e80368c17 0xda09fc13f006d)))) (q (q (q (w 0x123c01b42dd85ba 0xee61dc8036891f 0xc6a01bc209006d 0x13e406540f581ea) (w 0x19fa065ca27025e 0xc3d8420985a2 0xc6c18186148637 0x1aa421d8445088e)) (q (w 0xc0c0904447800a 0x4863c783d3034e 0x54a0d3c4470f1d 0x1401e87af14e6) (w 0x484191833882a7 0x4f43dd83930246 0x1e640d68a5b076e 0x4dc0a980dd0302))) (q (q (w 0x48600187b1007a 0x48609081a70f71 0x23fa0a9c4f309cd 0xc0c4394181854e) (w 0xc43942a78006 0x29e00280a68647 0xba2308c0050e65 0x1417142e9800a)) (q (w 0x184e002894e85c7 0x10ea060c0050181 0x141ea443b800a 0x1116002844487ab) (w 0xf421ebc00507ad 0x141ee43d1800a 0xb9e00282e687bb 0x276228ac0050a29))))) (q (q (q (q (w 0x1439d461f800a 0x18d60028a168c47 0x25e231bc0051775 0x14037463d800a) (w 0xa6002802880df 0x71a2efc0050bbd 0x142f441c7800a 0xc4e00283128bd3)) (q (w 0x1812333c0050e05 0x140af4605800a 0x1856002861482bf 0x342334c0050dc1) (w 0x141fc40d1800a 0x1600280d487f3 0x23a06ac0551499 0xd2c2f8466b8226))) (q (q (w 0x19be126833c8cdb 0x19c637387830c25 0x6961cb81a5076d 0x19ce129830d0d4d) (w 0x9342eb84ad0b9d 0x1aac04b8c1a8b9f 0x79e0f386e88d07 0xc436837d1215)) (q (w 0x142416e87ba8d13 0x1fc401e88f90e0e 0xc4368689113a 0xa842ba81e68d17) (w 0xa94368864b0162 0x242425486a70b4e 0xc43683070022 0x23e448586a90ef2)))) (q (q (q (w 0x1a2444e87f1007a 0x21b4345838906e2 0xd0c486890b0006 0x2922058c00310da) (w 0xe1c428838915e6 0x1fc4001886d1216 0x2c60588689113a 0x242c001838910d9)) (q (w 0xa861c3885083cf 0xa96001830310d9 0x183c3dd812f130d 0x2c41a882f5054a) (w 0x17da152c00310da 0x2c418f81c1024e 0x2c6001886d054a 0x28fa0e0c00d0dc9))) (q (q (w 0x28fc41942a595e6 0x79e0f38af30162 0x85218fc3930a75 0xc0c030435189ea) (w 0x289419d460f868a 0x82c166833b825e 0xd1418180b11066 0xc43681e70fe2)) (q (w 0x79e09785ea8163 0x17ac002818d088d 0x12c353812f0962 0xd14181890b0d52) (w 0x1ae2344c00310da 0x2412345c3450606 0xf43f880b10d12 0x12c353468991f2)))))))) (q (q (q (q (q (q (q (w 0x24140258c328d23 0x1a2448586a90162 0x2434001886d0606 0xc436890b0542) (w 0x2c41be889c8163 0x2c6001886d1216 0xa8624781070625 0x1b9a247c3930e9d)) (q (w 0x12c3054689801a 0x9dc5d9460b8092 0x29a455283b88d6f 0x1ae6126834705ee) (w 0xd1418182431219 0x1b26097800310da 0x2c236fc48f1501 0x7ec12d46e18d7e))) (q (q (w 0x12c02485c30e07 0x18ac3188909120a 0xb3405886e10c2e 0x904364889d10a2) (w 0xd144f6824d1066 0x1b26001886d0606 0x24220fcc24f03f1 0x1c1e0588851059e)) (q (w 0x1baa386c5390d79 0xd0412183a109ca 0x148c37b800d0606 0x1c1c001886d121a) (w 0x93c3bb4243920a 0x1b8431882428a47 0xc9a121c0b110a2 0x2bca370c3030682)))) (q (q (q (w 0xb3448683bd00f2 0x23e4001886d10a2 0x1fc4121889d007a 0x93441947078d92) (w 0xd0c19347078e0e 0xdbc436470f8606 0xd0c19b436f8006 0xc14383890d074e)) (q (w 0x20ca383c00310da 0x21441b78707054a 0x90c44e86c90fe2 0x243403c838e854b) (w 0x227401e88f9054a 0x21b436487f10486 0x90e05886bb0006 0x1c3c151c1230545))) (q (q (w 0x90c11383030bee 0x90a152c10315e6 0xa941b7c103070a 0x1b2609785f6854b) (w 0xc43687078606 0x21b2152c2a50fe2 0x90c38cc00306f2 0xa96152889d0e3b)) (q (w 0xb8617682e1014d 0xbb647c89510161 0x2d5a390c6f70d11 0xc43682430512) (w 0x1c7a176c60f05da 0x21b417687f115e6 0x22d43e0881301de 0x2c4152883311c2))))) (q (q (q (q (w 0x100c0b040ef86de 0x3bc38c889c85db 0x22408140ef8486 0x3be12180ef1212) (w 0x1afa081c4930311 0x221458a81a502da 0x6c44a0886d06da 0xa9441982430a52)) (q (w 0x2c407789051742 0x2d5c4a0886c8163 0x20cc12182890162 0x2c60778905054a) (w 0x3be181834506a1 0x2c638e80b11139 0x5b624085310b09 0x11ca0d8cbc111fd))) (q (q (w 0x8ac01b42438a5a 0xd4618b8160854b 0x54009800b0eb1 0x11ce32884c686df) (w 0x2c2240c4fd0161 0x1be405841d783ae 0x1bc637880b089fb 0x2c237cc6fb0161)) (q (w 0x13fc058454b8a96 0x161e2c380b089ff 0x2c20eac1d50161 0x153405841d183a2) (w 0x1bd637a80b08a9b 0x2c2248c4910161 0x1544058454f8a9e 0x15262a480b08aa3)))) (q (q (q (w 0x2c224bc4970161 0x15b4058456f8ade 0x15ce2b980b08adb 0x2c22b8c5710161) (w 0x127c058449d893a 0x128e25180b0893f 0x2c224cc4990161 0x140c058458d8b1a)) (q (w 0x13de27b80b08a07 0x2c227cc4f90161 0x77405844f189e2 0x14fe29f80b083bb) (w 0x2c22a0c5410161 0x72c058456b8ad6 0x7260e480b08397 0x2c20e2c1c50161))) (q (q (w 0x76c05841df83be 0x166e2cd80b083b7 0x2c22c8c5910161 0x165c05845958b2a) (w 0x2c62cc80b08b2f 0x12922bcc57b0af1 0x15ec38244a58af6 0x15762bd855c8b33)) (q (w 0x78a2b0c57b0ac1 0x15ec28241e38af6 0x79621e81e48a0b 0x1a9421ec3450429) (w 0x1bee2b78aa68af7 0x1c1644b803d0fd5 0x27b238cc2d915bd 0xb54384471d849a)))))) (q (q (q (q (q (w 0xdf444b83871096 0x2c82384c00310ce 0xdf444b856f0366 0x10ac218838913e6) (w 0x10cc04680930122 0x1bbc354800d0dca 0x219c47a870911da 0x11bc20647098006)) (q (w 0x30c2c8471f88e2 0xc5c0a9472b8b2a 0xdbc183847c8e63 0x41c2a4853f0eb2) (w 0x1cce26784cb0236 0x23d439983d90e3d 0x13c42548317119a 0x13c44aa800310ce))) (q (q (w 0x7bc02589c08e3f 0x8e408980728e67 0xc4c212841f045e 0x120415083ef080e) (w 0x15242c8407383de 0x12a43df42a1892e 0x10960be836e8627 0x23d239cc2250eb1)) (q (w 0x1c7e38f873b8ade 0x107a0eec1dd029d 0x15ac18b855f01a2 0x19f220fc49d0902) (w 0x23c423a846f0c4a 0x12c35b47418e12 0x34235bc4a908fa 0x34618b855f1516)))) (q (q (q (w 0x23d403c8a5b13e5 0x244046800310ce 0x10cc218842b0126 0x23638f870911e2) (w 0x2374384824311e1 0x43c3ac4091811a 0x4bc09482150bd6 0xf43f584f9068a)) (q (w 0x23d427e8303112e 0xc43380910e76 0x23d2049c08d11ba 0xfac1b7407580ea) (w 0x185c2738b93095e 0x90c33e84f70ade 0x11bc0bb845f11da 0x7bc38488f108ea))) (q (q (w 0x23446e803d112e 0x23d403a87eb062e 0x9341e0826c80eb 0xc0c0fa822f0bea) (w 0x5de01a83628253 0x7d411788bf0b8a 0xc433808d0096 0x8e439c424380ea)) (q (w 0x212c30b81e88783 0x103402d8a9507b2 0x1c24478847108de 0x1c1202dc00310ce) (w 0x22fc01a868b0dc2 0x219c04688dd0b8a 0x3447a40358006 0xff423081e98d1e))))) (q (q (q (q (w 0x8e404680930b7e 0x16c4768049006a 0x219c0258243105a 0xfae03a88cd0006) (w 0x12cc35386b311e9 0x27542e0864706de 0x12401a83c107d6 0x20b4181805b11da)) (q (w 0x233400188670486 0x103201ac04b00ea 0x2374238846f07b6 0xb6c611405b811a) (w 0x16741b786130926 0x3418b855f091a 0x1d60e9809311ea 0x7a6049846903d1))) (q (q (w 0x100427b8317084d 0xd404681e907f6 0x90e296857e83d3 0x16e0e9805b1199) (w 0xd4472809103d2 0xd402d88e483d3 0xf6c26d85ae80b7 0x1d447a88cd001a)) (q (w 0x2394049808d11ba 0x16e02d81e9006a 0x24c2b7848d0849 0x16c0488497001a) (w 0x1d04476405b91ea 0xd601a88e500b6 0x210a02dc22f12e5 0x1a9a03ac7dd007a)))) (q (q (q (w 0x702046c5190a36 0x41c21d40918ade 0x9342f24093844a 0x1c008823a83d3) (w 0xb6e01a894c8023 0x1daa1b7c0350e25 0xd439343c1806a 0x25601a809487d7)) (q (w 0x1c5a1fdc0350e51 0xd43b84401806a 0x10ae01a875c884b 0x1d9a218c0350e21) (w 0xd421b4433806a 0x117e01a8b6a886f 0x2baa237c03512d1 0xd46054471806a))) (q (q (w 0xfe01a803e88eb 0x115a16fc03505bd 0xd41e24457806a 0x124e01a8714878b) (w 0x7f226dc0351265 0xd457d41fd806a 0xb2601a82c88a33 0x2b228dc0351691)) (q (w 0x49c1af4035806a 0x167632f814c815b 0x2022dfc38910d5 0xfe200dc01b08aa) (w 0x1bd40be43f98c0a 0x15cc0bf45e58ade 0x1bd416082e3076a 0x17e38d805e82ff))))))) (q (q (q (q (q (q (w 0x1a9a382c4a90e61 0xc52147098606 0x1c4e01e8711914e 0x1c56001838910ed) (w 0x229a20fc1d3083d 0x54a38bc85b06f2 0x54e2548317083e 0x107e2a4853f17ed)) (q (w 0x1c6e255853f1249 0x202215bc701056d 0x4bc10a802b01fe 0x1c06181834513da) (w 0x1c0228bc5170af1 0x15e6001887709f2 0xc0c1a2812f11ed 0xc2bc887703b6))) (q (q (w 0x1c061c488108af3 0x1c7e31c864708b5 0x116a393c56f0dd1 0x1b940be82f30d66) (w 0x29a0bec6eb0c26 0x1a520e5c1cb03be 0x93c3d741df85c6 0x1cc61c389008e53)) (q (w 0x15bc27347398d7e 0x1d061cb89428e77 0x93410f82ef04d9 0xeb2136c2270686) (w 0x1762177c2fd001a 0x128c24b845b0c26 0x296c2b6857303be 0x185c481800d02fa)))) (q (q (q (w 0x9dc22d417d8e72 0x1d4c2cb456d8606 0x15b4233856f0e87 0x23fc30985d9094e) (w 0x119c2b1456d8096 0x163427c800088cf 0x9dc233872b0e86 0x240c51d856d0ade)) (q (w 0xdc2e3883105b2 0x23fc0c082350096 0x1aec39c861702fa 0x5f6408836d0606) (w 0x1272233c2350975 0x604481818914b6 0x185c408817d08ce 0x1ac422d417d8e72))) (q (q (w 0x74c08186710d66 0xe140be4103801a 0x5f639883791136 0x5f44ac87010369) (w 0x1c1c3f741819062 0x226c0d889030302 0x62618185f48303 0x606418817d0301)) (q (w 0xdf4233c2cf1201 0x5f442781810ac7 0x142c480418191fe 0x1b9a2c6c37d0adb) (w 0xe4c480865f0cea 0x240c54082cf0cfe 0x604168858d1136 0x23ec0be884f0c4e))))) (q (q (q (q (w 0x100c0e1418191fe 0x1b42380c2410b1b 0xc0c4cb47318a9e 0x19d404889028e73) (w 0x20423a4c9010302 0xdf41c4889b165e 0x24040c0853b0726 0x226a3a4c9030e92)) (q (w 0xc6432e475186fa 0x20c410f84c51846 0x23ec42786bb0a16 0x142c4184319801a) (w 0x213c18c82f7098b 0x1d240c088fb02fa 0x1b2441841819206 0xc0c0be884f0a16))) (q (q (w 0x6d218cc8fb0e92 0x1fbc26281b584aa 0x60444d89030632 0x213c47d87490d76) (w 0x11843ba418182fa 0x12408185930d1e 0x40e00681810096 0x34081848d0e3d)) (q (w 0x1a3a081c9030302 0x11ba18cc5c108c2 0xe2423344c5872a 0x213c1688a3b1022) (w 0x185c25d446791fe 0x197c12d867f03f6 0x7bc1ce85a30482 0x36a364c04b0a0a)))) (q (q (q (w 0x3fc2588bed0a2e 0x4bc04c824f0f5e 0x1454345838d13da 0x226c1a083030d92) (w 0x5f442782d108ce 0x145e08188ff0302 0x60428b85ef1061 0x119c2b1889a8a2f)) (q (w 0x1032233c8ff109e 0x8bc0fa85c507b2 0x233c24284671062 0x5f428b8403062e) (w 0x40c47f81810096 0x102c0bb88be88cf 0x8bc02581f50b8a 0x9c420e85a882ef))) (q (q (w 0x12c0fa85c5049a 0x5dc4678343045e 0x28ec40841778302 0xb441be83891136) (w 0x5dc418817d109e 0x1592138c10311fe 0x179a20ec62b05a2 0x240c1a2810b02aa)) (q (w 0x226c1818b3b0fde 0x233c168846706f6 0x20c41388901083a 0x213c08188ff02ee) (w 0xd9c408415582fa 0x213c138890102aa 0x55608188ff02fa 0x27b410a824f016d)))))) (q (q (q (q (q (w 0x13e41a283030d16 0x213a05bc1550302 0x40c47f817d059e 0x24043e1875082ab) (w 0x204405b87ef02aa 0x40c47f817d109e 0xe241e38900816f 0x2de0be8103016e)) (q (w 0x152c36841038e8a 0x87c126855282ab 0x9345f485de82ef 0x153440e417d8606) (w 0x2f5403788da8303 0xd32037c7070ff6 0x93410f8a33178a 0x1be037891f0686))) (q (q (w 0x9c61bc82cf10b5 0x166c2a4811d0cb9 0x1e3c50182470786 0x5240578bc50236) (w 0x307448184a909e2 0x1aec1818343122a 0xd0c09488db10b6 0x18d2057c6b916be)) (q (w 0x2bc251868d12f6 0x1ae418183430e0e 0x2a945478634815f 0x128c10f8698823b) (w 0x2d7c1bc80af023a 0xd0c138891f05ee 0x229c40e806f0606 0x229c1bd8a311242)))) (q (q (q (w 0x28ac1c985f080df 0x46440e83030686 0x1fec01e89030e1e 0xb72037c06f0e0e) (w 0x1bc5e280af8686 0xb842d2830080df 0x2fa425682b105ce 0x7a40fa85cf0352)) (q (w 0x163a08ec24d0bae 0xe842fa41298612 0x10ea0a4c303103a 0x21ca123c1070236) (w 0x20e2138c91d0712 0x170a158c1f50092 0x6dc40242e18096 0xc0624e868e836f))) (q (q (w 0xc2627f854b12a5 0xd36240849d0b35 0x926129824906a1 0xd462a78541131d) (w 0x13e4393872b0c25 0xf1e25683d48787 0x10ee0ed81c9014d 0x145e27884a90e75)) (q (w 0x154e1a582a70e39 0x2a942b1c12f0bb9 0x29422280ca8b1f 0x17740a583a10066) (w 0x1a94187830d025e 0x163c0ec80990696 0x19b41d080228067 0x9341a589ef0066))))) (q (q (q (q (w 0x9a414685148067 0x17a41a5803300d6 0xc3c186831a8067 0x19403585150606) (w 0x9342f4803304d6 0x13e437d40338696 0x1ae18185f680cb 0xcc065c707052d)) (q (w 0x76c19888f683b3 0x4bc1a5802b01c2 0x1c720edc4f90ac6 0xd2c27c81db040a) (w 0xcc4070820483b7 0x1c742b1812f0696 0x1a9438e40e18696 0x1a8c4f642698696))) (q (q (w 0x21dc371824d0386 0x13bc2b1834b00d6 0x1ae001812f04d2 0x2002134c0031001) (w 0x21ac1d4810905a6 0x13d4001887310ca 0x87c0ec856303b6 0x261c51983d301e6)) (q (w 0x1ac126835f0696 0x21dc09780e109f6 0x4bc126835f0006 0x38604c88f680d7) (w 0x52c0a784fb00ed 0xc0c00380ff01c2 0x1de1a2812b0132 0x2fa405c810f1011)))) (q (q (q (w 0x1ce409583030672 0xac40440b9868a 0x2fa447b80b909f6 0x1ce409580990606) (w 0x83a03bc077068a 0x248204cc3450606 0x24a41d6852d06e2 0xebc3a789ed0572)) (q (w 0x236a05cc3450606 0x2e62bc80b909f6 0x8540858b2f1039 0x2e42bc874f0726) (w 0x2e603b83450606 0xbd43c7834503cd 0xd941d640e1868a 0xae406d804b0e12))) (q (q (w 0x49c3a789ed0962 0x38411282ff0f1e 0x1dc1a28303075e 0x2e605c89150d16) (w 0xd1418184f90429 0x2e4030890281b7 0x18205cc3450606 0x198440d4061868a)) (q (w 0x8d4112878481c3 0x281c34840f38d16 0x3cc02581288213 0xb6451d80da81e7) (w 0x76626a87088257 0x304061809f0d2d 0xcd404c814b03b2 0x179c29d800d0382))))))))) (q (q (q (q (q (q (q (q (w 0x1d8437783450606 0x7b411e802d0256 0x213c13380f30cc2 0xd14181885913da) (w 0x18fc009402d8c1e 0x23428e40998ca2 0x2a9431e8a66811b 0x1472061c347073e)) (q (w 0x72c1e440f3832a 0x4aa0cacb5f0257 0x13fc0ee412b89fa 0x7cc270800e83b3) (w 0x1b9419081f70812 0x1aac2ec827508f2 0xe6c2bf41dd8d9e 0x28a0f6c4851572))) (q (q (w 0x28a0f9c6730cce 0x151452880970e12 0x1d20f9c1f30aaa 0x79c3c241f780d6) (w 0xd14181818d05ea 0x2adc06d41e780ea 0x79c192802d041f 0x207c03a884310b6)) (q (w 0x1e12016c83f03ee 0x1bd43444075849e 0x7de0f8824883cf 0x215a11ec2250525) (w 0x185c38780870732 0xf642d985af03f6 0x27442987dd09a2 0x7cc348802909ea)))) (q (q (q (w 0x1e425487ff0ce6 0x213c421830310b6 0x216a04ec83f005a 0x213a04ec09d0d52) (w 0x7ce41f802d0c1e 0x235c376826109cd 0x1ad425484f10ade 0x28ac1c7839310b6)) (q (w 0x216c03c87ff14b6 0x1f74016884f107e 0x210c04e885903e6 0x27635a81e6805b) (w 0xb20f3c4f11659 0x72c2cb402d8006 0x9261868abe83e7 0x30e12681f10185))) (q (q (w 0x20fa146cab30059 0xa4e14680030312 0x16409189990679 0x37408987dd13fa) (w 0x20fc01683410dc2 0x207c146884f0006 0x28843ee42b98526 0xae40fd8adf05ff)) (q (w 0xc41f83410606 0xa4c40f828d005a 0x147c36088588573 0x12b408384d106fa) (w 0xc6c11e84068637 0xb415c884907de 0x8f64278003107e 0xb41be86c710b1))))) (q (q (q (q (w 0x8f44298003107e 0x2ac4174423d8582 0xd04181823d10ae 0xa340168003107e) (w 0xd041288194847b 0xa34001883f005a 0x178c0f14195847a 0x216c56586f70326)) (q (w 0x20fc1bd8341032a 0x4dc11e802d0006 0x214c29a80728327 0x64c42b86c70d82) (w 0x2164427837b0ffe 0xb4001883f06fa 0xa341a0830305fe 0x64e0168003107e))) (q (q (w 0xa341a083031441 0x656001883f005a 0x7ec0ca825d0fb9 0x207c0c988490482) (w 0x41c03a41938526 0x213c0c986e10236 0x103c0168003107e 0xb4001883f051a)) (q (w 0xc444a880ce80eb 0xb41be885900ea 0x1d60c780a6805b 0x332016c02d0145) (w 0xbdc1dc40a381f2 0x16e02d8036819b 0x16ec2db859d0cf9 0x740a1418f8c2e)))) (q (q (q (w 0x1c6a012c3e3004a 0x13c426641938902 0x46c26741958952 0x30140a841e387e2) (w 0x1cf42524151829e 0xa360068670847b 0x6ee0d581bb07f5 0x2552149c4f10fdd)) (q (w 0x2cc0a042b989e2 0x9a2059c0550826 0xe0401641498292 0xa04159816485ff) (w 0x2d428c42b38506 0xc6e3098336816b 0x204190c7250849 0xcf65fe88008663))) (q (q (w 0x21ac1a5c03d0fbd 0xd9632f821686bf 0xe0616e824d0b95 0x1642073ca0701cd) (w 0x12041af4399882e 0x147c0ca435f8a06 0x6a60d485f08737 0x19fa1cfcad50cf9)) (q (w 0x8ac01643ad8c56 0xee612983d68457 0x12e21ebc03d0fe5 0x4c1e943bf877e) (w 0x18521e9c0150016 0x1a9425684ab08da 0xb2222cc0308f6 0xe2c01642238446)))))) (q (q (q (q (q (w 0x264c17880e68717 0x2e3420642f18a6e 0x1554043440d8826 0x1aa437c8090810f) (w 0xf0e2b783c288f3 0x6c22a850d0641 0x5bc2c085850156 0x6e0d7814302e6)) (q (w 0x832055c6490059 0xb20b7c51f0d9a 0x1a43db4173870e 0xc6c1398a331756) (w 0xd0c12681f703e2 0xcfa034c3170606 0x7de0998bed0dc6 0x13dc2cc844f02e5))) (q (q (w 0xc5c33b86e909ce 0x1374214805c841b 0xcfc2e9820d0aea 0xa1c0fb87b716ee) (w 0x5840cc869b0d42 0x1fcc18b800f0606 0x1f6c3bb87e3073a 0xc3ef87fb00d2)) (q (w 0x7de35487f882c3 0x13643ec86a714b6 0xe42108adb09ee 0x174041849507da) (w 0xcfc2e9806304ee 0x83600187df0606 0x13dc3ec81b30e6d 0xfb401c842115b6)))) (q (q (q (w 0xc3ef8083092a 0x17201cc063062e 0xe4c309803904ee 0xc0c0928287041a) (w 0x1ddc3f18317001e 0x1f7c3fd80690fb6 0x1f6a007c1610006 0x1f8c034803996ee)) (q (w 0xc3ef87fb0eee 0x10e4af80428107 0x16640f187ef089e 0x1bb42b3856f09ba) (w 0x1a84041833f0dce 0xc0c00781c30d36 0x1a418b87db0cee 0x1ddc3f1839d0fe6))) (q (q (w 0x3e00187df0ff6 0xc0c0998b77067d 0x1a43ed87770fc6 0x20e00187df0ff6) (w 0x3c119844f0059 0x1f6c1ce87f30f6e 0xc3ef87fb00d2 0xe1c3fc400f8106)) (q (w 0x1164016867f0c4a 0x197c16c87f30107 0x93c0e187e303de 0x1edc1dc852300da) (w 0x1a43ed83170516 0x1b600187df0ff6 0x70c16c865f0105 0xc5c291824f0fc6))))) (q (q (q (q (w 0x1f7c3fd80690fb6 0x1aa409440838006 0x58447187f882c3 0x1f7c3fd80830f6e) (w 0x13dc27987ef0006 0x5a4021408380da 0x238c3fc807f0fc6 0x2fb412080a10ace)) (q (w 0x1a6c12983b9001e 0x1a43ed83170106 0x1fbc00187df0ff6 0x10e03684f709e6) (w 0x1edc5f686dd0251 0x12c0f7824f0b46 0x1f7c02187f3073a 0x10e18b87fb0006))) (q (q (w 0x18c036c4950845 0xb9436e85b90ba6 0xfb434e8251062e 0x1fe35886b30016) (w 0x139c3f788e309ed 0x119a041c3170e0a 0x125421084f311c6 0x15dc36a80a700c6)) (q (w 0x7bc3f980830ade 0x2c1f6807f0b46 0x1aa435886b30ff2 0x1f7c3fd83170d3a) (w 0x2400782510006 0xb64114407f8086 0x1f6c1be87e30712 0xc3ef87fb00d2)))) (q (q (q (w 0x8e40f789f88107 0x1fe447187f3041b 0x15bc61987ef0106 0xc3ef87fb0606) (w 0x109a041c07f0086 0x1bb4031849f05ca 0x13dc2e883350ba6 0x5ca114c251062e)) (q (w 0x1fcc47187f902d2 0x1f7c03487db041a 0x8a43f782410006 0x10c004800f00fe) (w 0x1a604187050ff6 0x1fe2dc83350dd9 0x2c03183ed00d9 0x1fc2bb8575014e))) (q (q (w 0x1a8404b80a1013e 0x3c12880690d36 0x1fec18b80430012 0x134428f857e8013) (w 0x3e00187df0236 0x238c57681730ff1 0x1fcc00187df0fde 0x1f6c00487e90096)) (q (w 0xfdc0074043849a 0x12142b386a10086 0x17400487e90ade 0x3e3fd80970aea) (w 0x26b41a083710b31 0x41c4b7816717ce 0x4cc275850500f2 0x4ec050800f0772))))))) (q (q (q (q (q (q (w 0x19dc00187df0606 0x15dc2b786a10012 0x1f6a007c7fb0aea 0x17dc01c4043974e) (w 0xc0c0998039867e 0x1f7c3fd87770fc6 0xc0c01c40638006 0x1f7c3fd87770fc6)) (q (w 0xd940cc40398006 0x19dc1a187db0bfa 0x1ddc3f180090fd2 0x1a600187df0ff6) (w 0xa43ec82d30fdd 0x6642fe850915b6 0x139403483370dc6 0x1f8c03187b70072))) (q (q (w 0x1fec2b7800f0eee 0x19dc00187df0606 0x12c34d80090fd2 0x1414273400f84a6) (w 0x14245d58029028a 0x1a8434d8303062a 0xe4c02182530f6e 0x18c0048303066e)) (q (w 0xc3ef87770fc6 0x3c14d80390ba6 0x1bb2031c7fb0d36 0x18c196806904c2) (w 0x12c34d87fb0072 0x2845ef4039801e 0x18e350869b0276 0x1fcc37286f100cd)))) (q (q (q (w 0x1a618a8baa80cf 0x1a6c03381250086 0x1ddc3f180390096 0xc3ef800f00c6) (w 0xcb43fd86130726 0x17dc02140678266 0x1f8c181839300ce 0x1fec00780630eee)) (q (w 0x2df2033c0030fbe 0x139c3fc829307b6 0x1bb439382610de2 0x3c031803900ce) (w 0x1a6c350804b0fe6 0x3e00487e90ff6 0x1f6401cc3850059 0x1f8c16c8951075a))) (q (q (w 0x18e37884fd0ff2 0xb2033ca730e85 0x1fe1bc806d859e 0x174c24c80670fc6) (w 0x1acc27787f900ba 0x18c374869d0d52 0x17d43ed85170fde 0x197c00187df0606)) (q (w 0x18e3fd8275050e 0x1a9a033ca730e55 0x19c0fb40838da6 0x174c26f80830dd2) (w 0x18c199833f09c6 0xc3ef8303001e 0x1f7a031c7fb050e 0x1fe4036800306f2))))) (q (q (q (q (w 0x18c10b87e301a6 0x243f487fb0cbe 0x1f7c18185f50fb6 0xde401640638006) (w 0x19dc03f859880cf 0x1b63fc80030fbe 0x1b0458c851f0f99 0x17f204fc4b50107)) (q (w 0x18dc0f384a107ea 0x1fbc14985490f2a 0x1b427e87e3013e 0x1aa4358805d0ff2) (w 0x1bb437589cb0d3a 0x17d43ed80631586 0xc3ef83030ff6 0x1fca031c0090cee))) (q (q (w 0x28cc03481f50d8e 0x2e9c3ed8343049a 0x184c1c980030fbe 0x18c3fd83a10fc6) (w 0x1fcc06e8b5080d3 0x93418a85cb0e1e 0x1fbc02187e90686 0x1fe435481611866)) (q (w 0xe4c1d087e300d2 0x1f7c18187fb00c6 0x10e00780090006 0x1f8a031c95f1649) (w 0x30cc3f7806306fa 0xc3ef83030d52 0x10c2b78567001e 0x8d4016400f8ff6)))) (q (q (q (w 0x1a6242824280c7 0x1e43ec85350afd 0x3c3fc80690fde 0x10c2b3856f090a) (w 0xc3ef80090fd2 0x296c2b740098ff6 0xa4c150400f8ff6 0x12d40078a5b0dea)) (q (w 0x9dc02e80090fee 0x1f64254830308fa 0x1fec00187df00f2 0x10e0e985a2801f) (w 0x1fec03c8a5b0fb1 0x242034c0030fbe 0x1a6c034806d8dea 0x243fb87fb001e))) (q (q (w 0x1a6c55b806c801f 0x1fbc3fd80090fee 0x15bc3754069801e 0xbcc01640918dea) (w 0xe4c309805d1502 0x179437a8091091a 0x1a409f87db156e 0x243fb87fb001a)) (q (w 0x242034c00f0fde 0x1a43f183a1156e 0x1fdc006800f0fde 0x1fca007c7fb0012) (w 0x12d420580e71252 0x1aa4377806d1656 0x1a600187df0ff6 0x157c146864b00b9)))))) (q (q (q (q (q (w 0x1bbc24686a903a6 0x192c043409f801a 0x1fbc254847d00ba 0x123404f87e900d2) (w 0x3400787f90dde 0x1fec18180090fee 0xc62004c0030fbe 0x176024800f8c8e)) (q (w 0x1a61de82c102dd 0x1162043c0c30351 0xb2c1b7409f8cc6 0x28606c874108ea) (w 0x30e1e3830f0d4d 0x194c33f82d10059 0x2fd42c140d38c2e 0x49605b886a81cf))) (q (q (w 0x19a2099c64502a9 0x1ac412413b844a 0x5861e884ce828b 0x23fa0b3c4610b25) (w 0x154c3fb803d00f2 0x6a61bd832282df 0x228c001816f10e5 0xdec451416f8352)) (q (w 0x5bc48f41a9807a 0xd8c124801682df 0x11a40f341f78952 0x1a9c30481f70cb2) (w 0x1e0435489910952 0x21cc181854b123e 0x7de0b7838f0006 0x112114c4f109d1)))) (q (q (q (w 0x116001887309fe 0x28aa11ac5a704fd 0x89c387801717b2 0x206402287f703ee) (w 0x228c001887302de 0xf42a987f6808b 0x1140fbc8ff1146 0x11600188730686)) (q (w 0x21cc38780af0639 0x41c1dc42438006 0x12a435382430236 0xc43983030d52) (w 0x206452d891d123e 0x11602281f702de 0x16520b7c3a10be1 0x5bc48f41f789f2))) (q (q (w 0x11602282a7068e 0x247c0b7c3a70be1 0xc43983050686 0x6a42934045808a) (w 0xdf445141a991fe 0x14c59c4243807a 0x247412188fe80a7 0x1b3c1e141a98352)) (q (w 0xd42121c6f104ce 0xe1c121899103ba 0x1fdc47f891f0de2 0x156c1de41dd8352) (w 0x2064451802d0366 0x774138837d070e 0x90e18880450d76 0x2472124c10b0a4d))))) (q (q (q (q (w 0x92406d4253956e 0x90c129891d0fee 0xb20d4c8ff0352 0xdfc016424386e6) (w 0x89e113802c8493 0xb2119c2330059 0xdb401642218442 0x9861ba802c84a7)) (q (w 0xb2138c6530059 0x193c01642738c9a 0xa36144839084ff 0xb2149c289071d) (w 0x1954016429b8cae 0xa161448284854f 0x8ea140c2890501 0xa2432c423b8512))) (q (q (w 0xbce320802c85a7 0xb2188c6430059 0xa2432d429d853a 0x216042802c862b) (w 0xa0a171c2e30059 0xa2459b42838512 0xc6e30f802c8633 0xb218ec46b0059)) (q (w 0xa240984237846e 0x8d611a802c8263 0xb2190c2891271 0x1734016432d8bc2) (w 0xa7e14f802c867f 0xb2044c0890059 0xa9401643518baa 0x461448010854b)))) (q (q (q (w 0x6d20d8c2890361 0x5fc01641b58512 0x9b6136802c82ff 0xb21b1c9c30059) (w 0xa2413241df83be 0xb6289802c84cb 0xbd2144c2890565 0x11b426542b38642)) (q (w 0xf5c44f432188d2 0x2c09087b686cb 0xd9447d436d8026 0xa40fd870e86cb) (w 0xc0c25486730b62 0x19442a789908053 0xdb600a836c86e7 0x21da1bac0451071))) (q (q (w 0x2074124837b1292 0x92649086c10a6a 0xde63fc803d1201 0xdb43ba8575183d) (w 0xe161e384d086ff 0x27545fb8647098d 0xe1e2f983ef0326 0xe3e07685390979)) (q (w 0x20721c8c7131242 0x229c1c883b986f6 0xc43b8903007a 0x153408c81948723) (w 0xc43b83c38722 0xc044887687af 0x101406f803e87b7 0xfe02c8a1d0282)))))))) (q (q (q (q (q (q (q (w 0xe4401f815311b5 0xef41638b631456 0x1bc41e83d7103a 0x19c453800310ee) (w 0x248201fc00310ee 0x9ec215415382e6 0xe5c1ca83fb00fa 0xecc03d8299052a)) (q (w 0x82c5fb8507059a 0x185c325863b114e 0x554447837d122a 0x1be433a83710266) (w 0x1bc41e88c90faa 0x207400188770722 0x2c0a03dc03f07ae 0x14c56f82790586))) (q (q (w 0x23243ea81fd09b6 0xa3c1488ade80a7 0x18cc029815902e2 0x147c20f86c30bfe) (w 0x50406e80df032a 0x236c02c8a1d0e8e 0xf5c40e8391070e 0x21dc037883d007e)) (q (w 0x14e03d89210006 0xfc029850b1229 0x1bc41e807b1242 0x223a029c00310ee) (w 0x28fc453805306d2 0x21dc037883d007e 0x4e440e403f8006 0x1bc41e87150e22)))) (q (q (q (w 0x14e0018877007e 0x1ccc0fd8adf11b5 0x296c490407b8a86 0x229c1dc803f00a6) (w 0x21dc037883d147e 0x5cc43b40538006 0x248203ec0530006 0x1f601f807d16f2)) (q (w 0xc43b805302a5 0x39c0c585828267 0x2b8450e813d0a32 0x133a0fec4310ef6) (w 0x236c2798a5501a2 0x62c2b440d18952 0x3ec1ef84d68317 0x504064818b1296))) (q (q (w 0x7f406e80d100b2 0x1dec1e087350ec6 0x19dc01f807d0862 0x20f448181331192) (w 0x326001887700de 0xe436285351039 0x232409980c908be 0x21dc01f805300fa)) (q (w 0x2d2064c6770006 0x2d629689290402 0x136c05a845f0d79 0x2484296858501c6) (w 0x1f4064871301e2 0x1bc41e88c90faa 0xc43b803f00a6 0x14c1ed407d8cee))))) (q (q (q (q (w 0x2d45d08914816b 0x21dc02981731242 0x114c35e40b58006 0x1f401f85310b0a) (w 0x21dc0298153016a 0x6b4388403f8006 0x14e01f8715103a 0xf40d681811205)) (q (w 0x1ec33284c280fb 0x2d7c20f86390092 0xc43b806f107a 0x1ee01f807d114e) (w 0x240c1dc80ed0979 0x229c001887700f6 0x1ee01f851f00fa 0xf405ac37b114d))) (q (q (w 0x24841c7881d0046 0xf644ce40c980a6 0x34627881e70b36 0x2812071c06f0045) (w 0x20740ca80dd0232 0x1ec01f81ad01e3 0x34207dc0c91206 0x229c5af80d180b2)) (q (w 0x240c1c388db01f6 0xfc0d0807b0192 0x20f41a3838080f7 0xe1c07d88a700f6) (w 0x1ee09b80c91206 0x6b403e80f11205 0x24a40ae407d807a 0x2d7c48a81a10a72)))) (q (q (q (w 0x248403d807d114e 0x236a064c03f00a6 0x324481834d01a2 0x2d7c0d083c3103a) (w 0x38c41e807d114e 0x5d403340c9807e 0x229c48a80c90a3e 0x14c490807b00fa)) (q (w 0x250443b407d807e 0x2454071883d00fa 0x14c124407b80f6 0xfc03d81b9114e) (w 0xfc071883c807f 0x14e15e843a807f 0x1ee01e806b0fb1 0x1c203ec06b0ff9))) (q (q (w 0xbd43cc81470726 0x2c9c0fd8bb7031a 0xb3419d83450606 0xd1418186bb01c2) (w 0x2004593803d0fb2 0xf43ec807d0006 0x1c60018801164e 0x22203ec16f1039)) (q (w 0x32601e87d90dbe 0x15bc1c989d70b29 0x24637a809109f2 0x9fc068c49703bd) (w 0x1bac359880f0ae6 0x1bd400686890bb2 0x244231880e81c7 0x1bd40bf848d0bca)))))) (q (q (q (q (q (w 0x3401e87d9156e 0x32440a850b103a 0x206c40c80031002 0x19c048c80500e2) (w 0x206c28580031002 0x1acc40740c980e2 0xe84078c6890bb2 0x4ce1d0881c81f7)) (q (w 0x3437b805d01e1 0x20540258133103a 0x24640c80910192 0x3437b8c2301f5) (w 0x1ff410f82f7103a 0x2012064c8190122 0x2443fe80c900f6 0x1c440d82cf00f7))) (q (q (w 0x32600180ce8123 0xe5c20040f18122 0x1ff40548ba7162a 0x16c1a283030bce) (w 0x1b1c30b8425102a 0x1afc58683e116ea 0x206c03d88070f2e 0x244001880100e2)) (q (w 0x3c4402803d0fb2 0x16c396880280b7 0x16e0488003103a 0xa4c038c30500f9) (w 0xa7412683e880f7 0x7d417086bb00f6 0x281c08e407b845e 0x16c408807b1036)))) (q (q (q (w 0xc0c1ac85f080f7 0x1b1c40280e105aa 0x206203dc07b102a 0x137c302407d84da) (w 0xbbc1ae81650332 0x9342fb81770336 0xa4c35d83030be2 0x1ec03e8819043e)) (q (w 0x1c6038805b1022 0x41c08d81210db5 0x1c0c193407b8226 0x2044120824f00f6) (w 0x1c43fe82cd00b6 0xc0c19b8303100a 0x1ff44028a810726 0x2dbc237407d80e2))) (q (q (w 0xe5c071809196f2 0x117458a87970726 0x201c40e86c10d7e 0x1d045bc89f28153) (w 0x3c636086bf08ba 0xeac30984a303bd 0xb5c07880e30dea 0x20545d080a9076a)) (q (w 0x185c58a8089001a 0x199a054c81d0d7e 0x12a412783270992 0xcdc02580630b8e) (w 0x2e9c3638393102a 0x147c18180a91032 0x200c35f86c10c2e 0x1ff403e80e104a6))))) (q (q (q (q (w 0x16c408880500e2 0x1f61f185ae80e3 0x198c40a842f0c02 0x13c405848b00e6) (w 0x1e243b984c100b2 0x2541f5872f0e96 0x2cec5b183c508ae 0x2c541cb83450fb2)) (q (w 0x20443cb8b19076a 0x200c027c2d900b6 0x2064129880500e2 0x3861a187fc812b) (w 0x38204ac071012a 0xdc440d404f809e 0x2540278803059e 0x13e03888051032))) (q (q (w 0xa4c628809d1039 0x2a041a287d90726 0x2560388805009e 0xe4c04a853b1039) (w 0x1ff402788051502 0x200a04ac0710686 0x13c40282530152 0x1c4070881b012a)) (q (w 0x13c04a8172809f 0x1c60558542809f 0x1302027c04f04d1 0x24a02bc08b00ae) (w 0x147c2e384d10472 0x1b045d9880f0c2e 0x1a7435986b10d7e 0x22e02d88110d36)))) (q (q (q (w 0x2d32049c4850829 0x16c42d782130406 0x2a60dc8068812b 0x12070c149009d) (w 0x38e37084cf095a 0x12c254808b0e11 0x20440018801103a 0x13c4197408b80b6)) (q (w 0xebc593826881e3 0x3ee045881b009e 0x41e1ec8ae7031d 0xffa08dc00d0dd5) (w 0xe84027411d8bf2 0x3410f8c228267 0x2a8c17b8575101e 0x46c02786f70266))) (q (q (w 0x46e02786f70266 0x37426888291131 0x118c33587d913fa 0x15dc00182e91002) (w 0x3402186eb1016 0x16c40884a90d36 0x144407811b0ffa 0x10e02786f71546)) (q (w 0x2002028c721009d 0x10c0918003085a 0xe8402780510d3e 0x2062021c81d009e) (w 0x1f1c40a80431102 0x206a028c0fb01c2 0x113c027805105fe 0x10c40c80e10ffa))))))) (q (q (q (w 0x33a028c0fb102a 0x13c3bb824102d2 0x10c40c80fb102a 0x1ff440e80511002) (w 0x47c122404381c2 0x5a40df8621166a 0x10a027c6270416 0x24841bd805192a2)) (q (w 0x33e03780b880b7 0x247c0b986c71241 0x113c06787fb007e 0x33c3fd803f123e) (w 0x38648a806f107a 0x28c207dc1d70085 0x142c490411b81c2 0x245407087170236))) (q (q (w 0x10a070c06f107a 0xdf445383890f86 0x1fec01f891f02e6 0xdf405c88a68237) (w 0x10a08dc11b00de 0x296c628811f8072 0x46c49080cf0ff6 0x22a067c06f107a)) (q (w 0x2484070837b14b6 0x22e06788a70236 0xfc48f82cf0071 0x10c08d89210ff6) (w 0x1bc05c80b48073 0x1cc0390086 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117522257818525302825),(1,53),(2,1031440325292630162),(4,1245208),(5,128657491853445),(6,17114734831),(7,77380144857964065217855693),(8,810740302977589293),(9,128657491853459),(10,128657491853475),(11,8855396521617889861744),(13,262472608174124444365267083284),(16,663568504858214719061443706896),(17,2080948),(18,97926090784102505085403161),(20,9224331403092550320229),(21,7969822190145161576581),(22,8744788135111842758700),(24,125357748953229),(25,12953395353),(26,237704134358433848958984093720),(27,129757741392036),(28,17047134236),(29,436895898468065305),(30,5704785945),(31,17047625753),(32,8560226109437931724809),(33,1277980),(34,16107511920),(35,105009870544925),(36,16175145189),(37,1876195),(39,508967787566571561),(40,10470006869),(41,1076465325107781728),(43,1324098425842901009),(45,1144052856770699349),(46,9445818464106740203725),(47,207996898847158481117142654980),(48,117110136520857),(49,125906229436460),(50,140201021349984),(51,12953493548),(52,626470506440747350607083872288),(53,1384601),(54,140204511731808),(55,17047134377),(56,132506520420396),(57,1031441426146566240),(58,95668317380752),(59,99517077905561),(60,140202028212381),(61,959366237305086017),(62,97926976340414631367999492),(63,106115019808881),(65,64079931312986636633514025),(66,86321394720812),(67,1031434828539953321),(68,132506520559660),(69,17047134305),(70,75566202654155718390333618),(71,120960574496916),(72,20771337609740637238386352007225262086),(73,508960089106317320),(74,267425576961982726305195638790),(75,1925347),(76,1139541013222342803),(77,117110136447109),(78,1148550408882839648),(79,110620881936336318045208621),(80,14610330266466534252550),(81,7416419875630926250137),(82,13356130436),(83,11678236816),(84,626470506440747350607083872281),(85,132507057823788),(86,99516943638675),(87,12148088979),(88,9445732883617782431840),(89,328801257382920209),(91,140751716917332),(92,1144013822429962305),(94,55617118570335098304102545),(96,12819243169),(97,9224389967479422738564),(98,9335137994715539538120),(100,12952371228),(101,105564458917952),(102,1085473625820561577),(104,633898146676459623464479490092),(105,9335119980310385508393),(106,436889300727177233),(108,62128917061649),(109,99516071182432),(112,17047519413),(113,69218973125751848501158036),(114,837725059920863261),(115,1576313201262592030),(119,117110136316052),(120,122060086075488),(121,75566055071195379098968215),(122,46732801245213),(123,7084364964907732607040),(124,905319193217540233),(125,106113677393948),(129,17181605972),(131,8744788123562474602569),(132,139103590564018),(138,16912908412),(141,17047724213),(142,77380144857947019230388369),(143,12147064860),(144,729663412841750553),(146,140751716122676),(148,137454121558163),(149,77076142299430157857177696),(152,1135032463308357677),(154,144131132672335880),(156,436884901003075613),(157,1031432628711235730),(159,140203907629225),(162,105563384447016),(163,104464544637077),(166,130857454813382),(168,534850550051423518200377278596),(170,9445872513899808071776),(173,1139541012483276900),(175,8892235966570250403998),(176,65289853518010367826083972),(178,130857454813350),(179,1062977070777901261),(182,563003284903239712),(185,16980025388),(187,16175161513),(188,563005485268443165),(190,1085468677414133896),(194,104465551401110),(196,12752167081),(200,7084364968756828586048),(201,1031444725486919776),(202,120960574455904),(204,130857454583974),(210,35738087579677),(211,139099093745796),(212,131955623895152),(216,8855392024060341133357),(218,77078319114301793599070233),(219,1135012665723715612),(221,14462684238689358585862),(224,1153061709118578910),(225,130857051930790),(226,88521357631584),(227,106114550341785),(228,88521357598816),(229,106114550341728),(232,88521223381088),(233,16175145161),(234,88521223315552),(236,64382421166437909583265888),(237,11342651488),(238,9335133481767982202976),(239,77380144857966262831267884),(241,7969952822025367494789),(242,72846414752968926645887181),(243,120960574849120),(244,15973785769),(245,178678089465902),(246,631424984909541562621983531056),(247,15638241481),(248,15638012073),(249,77379443800611274406346848),(250,15638241449),(251,9445732885813584404576),(252,1017911383730454691),(255,959367886572560530),(258,118759269539972),(260,508967238280519721),(262,1031448572972146821),(263,815235655126720597),(266,972878686528413844),(267,4169459609948582846505),(268,1126024166354886803),(269,1126028564334477490),(271,16175145129),(272,99516876611628),(273,125905155678252),(275,99517145063468),(276,999916229358698592),(277,125905424130092),(280,9335106465120168443968),(281,99516876365868),(282,8670771446647633502252),(283,1085497816954929196),(285,6641584561993418833965),(286,5192893617573557357046250717380705),(287,9224444023324234522794),(289,12550643756),(291,959379432719794325),(294,1384615),(295,1368227),(296,1433767),(297,12550840364),(302,328785315336847385),(304,16980074540),(306,1080994217999425581),(307,16980598869),(310,132503299235884),(312,139104127590444),(313,139104396091436),(314,17114718443),(315,140202900938930),(318,508942494772469785),(320,837765199679471661),(321,131403116462125),(322,1053944579064422445),(323,17114718383),(324,8560307165983076007981),(325,14497161363),(326,1135009372759621677),(329,1135012671697158189),(331,12886376512),(333,139104127393836),(335,1139536613296480300),(336,77380144785897674012991584),(337,83023127379993),(338,129757741391916),(339,130307497500716),(343,12752191635),(344,128108473483304),(345,68915560935096889872900141),(347,72846340952480183121256612),(348,122060086493280),(351,26391030816776),(354,8191327245212867690548),(356,2292174755704602402217194485432326),(359,8389533741),(361,8855504637150434525229),(365,21762362033678585266511876),(366,12349415571),(367,277313379838514095941922979846),(368,129757943210148),(369,132503030710316),(370,16040927399),(371,132503030800542),(372,132504104607902),(373,139098757431340),(374,127558516785223),(376,9445872508951871660232),(377,130307900350508),(382,16175194287),(383,16980123692),(384,77380144857966264442232928),(388,1139527813981954144),(392,139104127639596),(393,8412706208291128705224),(394,9298240007368015970349),(395,1646791),(396,864753254150807593),(397,1058471817587605548),(398,1031441426414854188),(399,140204713058367),(400,1067471873238515917),(401,16107602032),(404,490945691871977504),(406,9445818464107209498668),(407,14899937427),(408,262470491963644308404633182212),(409,16040648871),(414,7859123712403637174300),(415,1085493418573504556),(421,810731501515186228),(422,77380144776888824685133920),(424,125907236102188),(425,1135008823070654504),(426,58035449914996010752606358),(428,12818325552),(431,8006792250477536354356),(433,8707894651364685422636),(434,1026937276159164516),(435,563012082338209821),(438,1053962173263577153),(439,1783450743219552262),(441,9445881522747860426848),(442,16107044904),(444,1135023664531472449),(447,2854842512643151653324974376467799225606012993),(448,1031434278180036760),(450,8117526766915844997252),(453,16979828780),(454,140200686035097),(455,68725181227033),(460,633892403614643593133537402976),(461,117107921256541),(462,15369576614),(463,18777576772945426987448546528529203206),(465,1062977070777671843),(470,563012083210649645),(472,9445872513899539767501),(479,97926681151977605124653077),(483,117112149655684),(485,815242252061605928),(488,108312768168068),(489,128657491853511),(490,116009349562500),(494,1125997774250328196),(496,8389353557),(497,11953868503918762827780),(498,68726725288021),(499,99514124288044),(501,1751925545827958790),(505,12080840728),(508,1126020867618939061),(509,1765436344710070278),(510,954875284611965060),(511,77380144857964063338397841),(512,1841997538375368710),(514,34636696854536),(515,125908377215140),(516,137453047791779),(518,97926681115946059326627910),(519,106115624247462),(524,8117526774615044055188),(525,8560320636643676069936),(526,4612194978516494032937),(530,1837526928123854914),(537,1751958535203815490),(539,1824016129241743426),(540,508960088569258009),(542,972877037260972180),(544,8855468579212129091696),(545,4381456091033199315280126414258216),(546,619041657131609973800453087380),(547,1148557004073222276),(549,8634067138275356352716),(551,62129185333289),(552,53332622811168),(556,508967237810921517),(557,1053962173800874068),(567,262470491963644309505084358662),(568,15053020599040051159106),(569,139103590523081),(571,68726658211932),(572,140204713058400),(574,140203504844978),(579,436889300592893960),(582,140754603065563),(583,12147957823),(584,114912724066400),(585,277327586008310771481005129734),(587,132505178579040),(590,132505178546272),(592,15973810339),(594,941364485729419361),(595,1080978822957408400),(603,508960088569225245),(605,129757741654180),(607,508966136890007597),(610,17614096549201299612075530763752308742),(617,1053962173263970376),(632,14564368480),(635,14564270176),(636,14563876960),(638,141304358510688),(639,119311307055200),(641,119310501748832),(645,68726255099945),(650,106114818711696),(651,140202028351584),(653,207187025617731600),(657,140200686035107),(660,8389353501),(669,140204713058494),(670,8389435437),(671,121510733455456),(672,139103053766752),(673,132506990715044),(676,121510330736736),(677,139103053717600),(678,121510330343520),(679,139103053652064),(680,121509793472608),(685,1080956273908129837),(686,8154442781860312612961),(687,16175161545),(688,9298154428527721807969),(690,508966138030923824),(693,14967070816),(694,9298113831801591275561),(695,17114587232),(696,14966579296),(701,972893530136715412),(702,12752019606),(707,122610379333728),(708,7010564410185925992456),(709,9297974253752878801020),(710,130857051668551),(712,9445732885817342951520),(713,129757943210180),(714,9445732885817342558304),(715,9445732885816805687392),(716,1157563658807017569),(717,9445723876418527690848),(730,486444290798067748),(735,1139527264494059572),(740,62126769283089),(747,1126025815219912873),(749,77078245372377996098683030),(754,140203907702880),(757,12349366422),(758,14295834777),(760,104465954128041),(765,130857454346403),(769,1071984269562937545),(773,140203907653798),(775,14295670937),(776,122607426191521),(785,13221912708),(794,869295895099064464),(798,106114751733918),(818,16175194347),(821,120960574726297),(823,104465954054294),(825,16778936483),(833,1139543212715499690),(837,125906229338245),(855,2072827),(859,1148543813356658866),(867,8389533797),(880,106115020128404),(888,141304359002208),(890,141304358903904),(895,141304224292960),(896,130857050890279),(898,14899912905),(900,137454121795765),(901,14499438098204019703812),(902,68726725189661),(903,99517145055380),(908,4169292959168036372505),(913,3219725),(916,954854940022440020),(917,9445732885817342435424),(918,102807827218460),(920,9445872513899808006240),(921,129757741752521),(928,53330676506655),(930,14228553812),(931,184665178854596613),(935,12752167065),(943,3252549),(946,110514274730036),(948,1139532766214004890),(951,7822149154515257950292),(954,71335183677961896250147016),(955,140200686035110),(966,756693807639068712),(968,1026909785281298532),(970,990910679573217413),(984,810737003167514676),(985,864780198695960640),(988,1134996176338190460),(993,508942495040905241),(999,990909029164671124),(1044,1067470223769706644),(1084,68727060865116),(1085,14295810201),(1096,1053967671761666148),(1111,1130524467246309524),(1115,4612122903327317114900),(1119,70126147164364328548991108),(1123,4169401049959085973529),(1169,62126769553453),(1171,508960089374457885),(1172,55531511914569),(1175,1153060608667246805),(1183,53330676531225),(1187,6778429485),(1188,3557138473),(1192,8389304349),(1196,35737349365785),(1197,292758717542408217),(1199,436900846606229533),(1211,104466155503782),(1215,1148555359906414687),(1220,8560320698775009566884),(1223,1080992568060772464),(1229,110514274631720),(1256,8449581680390569140357),(1258,1085496718383685828),(1263,4169292948172920094745),(1270,101167016493209),(1274,83015275585556),(1277,53332018438169),(1278,328785314464317460),(1281,104465954054307),(1283,16980599013),(1288,59380406591561),(1294,328785314934104084),(1296,104465954128025),(1297,3726679198787327729689),(1298,91812442480676),(1301,35738288889881),(1305,12349390995),(1308,3579051196402905620505),(1309,53330676416541),(1311,35737148137504),(1314,508960088569258013),(1316,62126769414176),(1322,120960574890132),(1325,8389402653),(1326,120960574849172),(1335,68727060791341),(1336,1080989263283986477),(1337,1810557),(1344,35738289020969),(1345,9372026889091900743705),(1348,77380587593335931865243849),(1362,12953575568),(1365,138001461477542),(1368,104465954128031),(1371,8389402709),(1372,508967237542551600),(1385,1941629),(1387,1053962173263904832),(1388,1053962173263806516),(1391,328789163828871193),(1394,55531042054180),(1402,6789216997048699789320),(1403,59380406263849),(1404,9335119980317432512564),(1408,9335119974268373172288),(1410,53332421550100),(1411,62129588445220),(1413,1053962173263708200),(1414,68727060734029),(1416,141304223629376),(1418,35738087710761),(1419,35738087579673),(1420,62126769381408),(1421,508960088569225241),(1427,139100368142364),(1428,2147688455),(1431,53330676531229),(1438,1135035763589218428),(1439,508960090515644448),(1449,97314363261036),(1457,35736879570961),(1463,53330676359185),(1466,8389533803),(1467,105010944286761),(1468,8389402715),(1471,81915763957768),(1488,8389484645),(1491,62126769553449),(1497,1053968221517553861),(1499,99516809420948),(1505,8412530538214551486492),(1508,990909029164441747),(1512,828761849185075237),(1514,4612194978516493901849),(1516,101166412488767),(1535,98968060067892),(1545,68726255525965),(1550,563005484463366189),(1553,9445818464106941358256),(1554,8449599694786998206597),(1557,9408970009754893353000),(1559,8855247895676850700337),(1561,137454121820338),(1569,12818325536),(1576,436884901003075609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2369361 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c5db81270275 0x240c08984ff03b2 0x46c070834f00b6 0x1fc48f405b8116) (w 0x248402d87fb007e 0xfc541405b8236 0x16c45380b90ff6 0xe6037883d0072)) (q (w 0x175a01fc54d0085 0x434021405b8952 0x8e01c802280df 0x3d201cc1d10085) (w 0x11c510407f8422 0x20ea045c30309f2 0x10c1c4810b041e 0x22e27a88310116))) (q (q (w 0xdd205ac38d0045 0x18d409582fb059e 0xe843bb86eb0576 0x15bc27e83410606) (w 0xdec028883a8173 0x20ea028c82506fa 0x3fc22340cf92a2 0x27b410a824f021e)) (q (w 0x8c18183450116 0x144067803d0fb6 0xd140458214819f 0x33c021810b0606) (w 0x146028803d0fb6 0x1e641880790085 0x1f6a045c02300a2 0x1abc1fc40cf8c1e)))) (q (q (q (w 0x156c023853a81c3 0x8c04581731476 0x38e52d883a808f 0xb7a023c08b008e) (w 0x2c2a059c6c70166 0x1adc13b85c70642 0x20ac05988350096 0x12a43cd899b08fa)) (q (w 0x48c0d683bd0806 0x3c411487db0796 0x1d3c27885170ade 0x11c02888310952) (w 0xebc045816b0526 0xe5c1c9883b06ae 0x2ce1818023072a 0x13fc1a28443176d))) (q (q (w 0xedc3ed81a10226 0x20c414980b31456 0xebc045816b00a2 0x20c2059c04706ae) (w 0x384023805109e2 0x20c402380b30a96 0x274011404780a2 0x29241ba8a2b0726)) (q (w 0x10f204eca5b035a 0xc1402888310226 0x1f6a059c0471046 0x94c04580b3013a) (w 0x11c41183711076 0x8c35a8c32813b 0x38609381508167 0x2cba07ac11301b5))))) (q (q (q (q (w 0x296c278410d891e 0x208c1b8883b013a 0x22c0288831008e 0x20941be80e2808f) (w 0x20c4278808b008e 0xa84615409d80a2 0x38e2b785e50382 0xadc2b083250999)) (q (w 0x123402e84a901c6 0x144418804b0562 0x2741be808b02d6 0x11c41286f70cee) (w 0x14f441a40e3801a 0xdf441d806701c6 0x38e0118047104a 0xa2c3c685230045))) (q (q (w 0x14441884a903c6 0x1460238825013a 0x2e41c68bd50fb5 0xdd4028882b0046) (w 0xdf4033883b01c6 0x11e0458047104a 0x1f6c01e8a5b00f1 0x1441a0882480a3)) (q (w 0x10a028c0231076 0xc6445140798232 0x1bbc011408b859a 0x15042a78ad6813b) (w 0x209401e88308173 0x4660018ad881c7 0x112a08dc0031041 0x1b42095c54b09fe)))) (q (q (q (w 0x94403a41338d3e 0x8a03ac3370672 0x6141aa413b88f2 0x3b4075886a8283) (w 0x52617e869481d7 0x21d20a9c3791149 0x112c22d415d8d8e 0x5920b4c5910922)) (q (w 0x15bc011416f84a2 0x5fe378802282eb 0xc8a0c0c5470085 0x1ab438441858352) (w 0xdec021418b8956 0x16841128988831b 0x6fe11e868e831f 0x70600180b510dd))) (q (q (w 0x47a0e8c6f50045 0x49401186f514b6 0x6120ebc00310d6 0x75e47d81d70d8e) (w 0x2404001817310d5 0x78e377810283b3 0x1fba0ebc1d703b1 0x1d0404841d980d6)) (q (w 0x304c1984091962a 0x16fa0fec5291742 0xe2402142038006 0x24043788a3b041f) (w 0xc285886b024a 0x75c47d82d50046 0x4940358830824b 0x8443e187ee8423)))))) (q (q (q (q (q (w 0x942d7421183ae 0x10a109c3eb0eb6 0x762101c2110406 0x80c0ecc023036a) (w 0x4960eb81251062 0x1ac3f781e30369 0x4940c281d70046 0x15b40f18022836b)) (q (w 0x4940c281b51062 0x82092c1d711f6 0x6ec237872304f6 0xef40d58b6f162a) (w 0xce4127876e8043 0x20c1a2868b066e 0x7a4418800310d6 0x49450389010d3e))) (q (q (w 0x1bd40c286d30dae 0x20e01186b50206 0xb04131825b1061 0x164c0fd84610d26) (w 0x124323824105c2 0x1b4c04185990c16 0x1ac4359810308b6 0x49401183af140e)) (q (w 0x40e32385428107 0xe241c5820710d5 0x40c2cc8a3b0086 0x4941d7825b03f6) (w 0x1240b386928207 0xb6416681850156 0x7aa0b3c1250582 0x159420682ab0c02)))) (q (q (q (w 0x6142018485042e 0x16ac120860b0386 0x6ae092804b0046 0x1743738b770309) (w 0x8c0b381ab0206 0x113404181250096 0x3410b818480bb 0x1b9a081c0230cbe)) (q (w 0x59e041802316ee 0x28ec0d5c38b0085 0x6140b3859905b2 0x6d61d788cf0206) (w 0x28ec02189490b7d 0xb640b38599036a 0x233c08183af030a 0x1dd4569890082cf))) (q (q (w 0x1740b38049018a 0x233c092804b0206 0x12c09f802280bb 0x316092805d1062) (w 0x8ac1a88107006d 0x614242841b05aa 0x17441881f5018a 0x9ba02ec8cf024a)) (q (w 0x22fc017861716a6 0x12c1158351006e 0x185c1bf402f83ea 0x19fc37883730726) (w 0xbc0d881d91246 0x76c0c2865f04ea 0xebc09f81e9049a 0x7d402e804b0046))))) (q (q (q (q (w 0x194011402f824a 0xaa428d40378fde 0x1645b1825f057e 0x2c645d3818305b2) (w 0x6140178831006e 0x174011808300da 0x2ddc2ed4037919e 0x12c181870909c6)) (q (w 0xbc41880370ade 0x20c02e806d030a 0xbe3a28023024a 0x1c2425887290739) (w 0xbc435820d0106 0xbe00181250096 0xba01bc2430085 0xddc43a405d956e))) (q (q (w 0x98443a406580ba 0x1bbc374406d80ba 0x2cbc16a8393030a 0x159c011806d1476) (w 0x99c032804312be 0x196017805d10ea 0x1ac410831f1501 0x61443a803d0fbe)) (q (w 0x1b6017887700ba 0x11c4010c61d0041 0x100451d85210a56 0x36416a83b5072a) (w 0x8423740838e82 0xe5451d80d90e82 0xefa010c2d5076a 0x8421a8b05013e)))) (q (q (q (w 0x10043c580a10ebe 0x36416a83b5072a 0x1a1a010c0830e82 0x7b4010862d0906) (w 0x1ac1c988210106 0x21dc03682d5076a 0xf43ef87a310c2 0xbc02e887504ce)) (q (w 0x10a010c06510ba 0xe4c597806585d6 0x28ec032406d8a76 0x21d443b806d185e) (w 0x1f7c035802100ba 0x86001802f007a 0x22032c43f03c9 0x20e017806d807a))) (q (q (w 0x27e15382f306d9 0x28632f897f0045 0x19fc242862b11b1 0x40407040c58d0a) (w 0x5cc14d8ad881b3 0x77443940e18622 0x18fc11f41038276 0x4fe1238828824b)) (q (w 0x226a0b3c26d1145 0x18ec34141b1805e 0x4963558124836b 0x7720ddc04b0419) (w 0xd1c04341c38276 0x47617c811c810f 0x17a0bec34302f9 0x1ac1c0401d803a))))))) (q (q (q (q (q (q (w 0x1e00380d880bf 0x4ea054c0a90275 0x1ad4011406980d2 0x75e358802281b3) (w 0x8a0ecc6b30045 0x1bdc01141db8de6 0x78e1d3802283bb 0x8a0f2c6d90045)) (q (w 0xe84011400d801a 0x7ae143802283d3 0x8a0f6c5770045 0xeac01141f58aea) (w 0x8361d480228407 0x8a108c3a50045 0x13f4011422984ea 0x8be37580228457))) (q (q (w 0x8a11cc6e70045 0x1b94011423d8dd2 0x8e3768022847f 0x10a121c5570085) (w 0x414021410b8216 0x3f607e8042820b 0x10a122c3830085 0x1564021424786d6)) (q (w 0x73e0e780428493 0x10a0e6c1cd0085 0x2140214117822e 0x9462a88042810b) (w 0x10a0eac1d50085 0x5ec02141c5838a 0x58e0b581628087 0x7820bdc16b0519)))) (q (q (q (w 0x5ac2b041e182d6 0x98e0b5855c84a7 0x1a5a0b5c16b0525 0x2140634267843e) (w 0x31e2b3823c810b 0x8a4134c175047d 0x9d632f823884df 0x9de32f8567047d)) (q (w 0x9e625483210625 0x8a13dc0970461 0x8e2011c0d903c6 0x1bc047427f83c6) (w 0x23e0e9830080df 0x12a4278817509d1 0x3361a380cc850f 0x6fa145c1d307fd))) (q (q (w 0x191402483b10cca 0x6fe09d8a0705e2 0x1a52079c19d01e5 0x8e20cec64b0936) (w 0x34357828d83d2 0xf4c0a6428f8dfa 0x53634d81d903ae 0x36a148c1e90479)) (q (w 0x12c38442938216 0x7640eb8890852b 0xa761b68ad68533 0x582154cc430479) (w 0x2c00a801307aa 0x4e29f84ff0226 0x24020b0c1750571 0xaae46c89131422))))) (q (q (q (q (w 0xac60ec81d709a5 0x13e411781e90539 0xade1e9817509ce 0xfa15cc20d0471) (w 0x75c15b42bb835a 0x11b4134869d03b2 0xba15fc00d03a2 0x75c13742c1807a)) (q (w 0x152429f8b3d03a2 0x24a446c42c38276 0xafc28f81d1011e 0x3409d82c31202) (w 0x9601285b2811f 0xb0e03c803f14a9 0xdd216bc1230af9 0x2cbc1da813b05aa))) (q (q (w 0x340ee823885b3 0xbec0ee83c885bf 0x24e02c809285c3 0x1cb40ab835b10b9) (w 0xd7c01880430a7a 0x30943ca87cf10de 0x24fc08b81a1007e 0x6c43528a2b076e)) (q (w 0xc600183af007a 0x1e52021c00d0471 0x21d4360851f09e2 0xf40d886a50006) (w 0x1542434157875e 0xfc45d0886508de 0x30943e7886f07b2 0x55c52d8b79022e)))) (q (q (q (w 0x1afc360851f08ba 0x6c442e8395162e 0x1e8c43083af007a 0xc2c00188750062) (w 0xb4a018c00317fe 0x55461286071052 0x69c0bf81170472 0x152c187830d0726)) (q (w 0xb5421c83b512b2 0x6c4352869f0cee 0x15601883af007a 0xedc1c9809d0085) (w 0x154191813b0372 0xa7202ac0310d3e 0x2a42aa85450cca 0xf40d881370266))) (q (q (w 0xc402a8273075e 0xc2054c031013a 0x39a099c0550356 0x1f3a073c865090a) (w 0x102c1f882db16fe 0x6b401e81b101ce 0x1dfc018817f04fa 0x1e8c2e481a50802)) (q (w 0xc3c3d88019072a 0xc8c42e81331456 0xc3418583af0152 0x17fc1cf40e78006) (w 0x2c33d867902b2 0x15542a2858502e2 0x6404080e70a3e 0x249c391830f0f62)))))) (q (q (q (q (q (w 0xe540bf83bd07f6 0x6b451585c9034a 0x218401e81b10266 0xc2c42e80310f46) (w 0xebc054832300aa 0x31a073c30d0006 0x6e451585810726 0x1a7c28f854b0492)) (q (w 0xebc018803d0362 0x114403e40c781ce 0x159c2b5875f167e 0xe4c1ca823d06de) (w 0x2c5c0d68a2b0b92 0xf400c81ab01c2 0x185c185885d0f46 0x31c368827110de))) (q (q (w 0xc402a80e70d3e 0x6600180a90646 0xc3400c830f034d 0x7d414e40198062) (w 0xa0c15a82388063 0xc1c182869f0502 0x6c40dc82ba80ab 0x8e203ec3af007a)) (q (w 0xc0c00c40a99886 0x31e0ba823c8033 0x34552814d05bd 0x39e0d7858081c3) (w 0x88c1b180c30635 0x199403440c38b3e 0x94c31d885f0366 0x94c1478449087e)))) (q (q (q (w 0x2b62034c449087e 0xe4c11c41338956 0x42c03c836482af 0x6960b989128343) (w 0x69408f8951005d 0x94e1818061034f 0x4f436080dd0735 0x296c140c2870246)) (q (w 0x1fcc0d381a5035a 0xb8c0a441a584a6 0x69408f4149814e 0x29c1068074834b) (w 0x83c4894075839a 0xebc0d080ee834f 0xef455b803481df 0xb3409b80ef005e))) (q (q (w 0x2f4441a81a5034e 0xebc0d083450606 0x8b410e8790805f 0xbe035802e81df) (w 0x68438780af01dd 0x31440ca40af875e 0xbc3f983650342 0x6940578835075e)) (q (w 0x3bc03e8a3e81df 0xbc3f980af106a 0x4e40d2402f834a 0x78c19c407d805e) (w 0x1f40358834815f 0x183436680a880fb 0x224435784a90d4e 0x296c48985450aaa))))) (q (q (q (q (w 0x6cc03e87f30032 0x25c353407d805e 0x6414c80a98952 0x14fc2a488910fe6) (w 0x1f603e80f500fa 0x27d427440ef8cd6 0x102207ac4a9035a 0x13c452d89130d5e)) (q (w 0x6406e807b01ea 0x12a401780ef0fe6 0x244404e82a881eb 0x296c48986af1492) (w 0x1f40d280f5032a 0xbc07787f3035a 0x56c04e86d081eb 0x244c3e186af1222))) (q (q (w 0x3d40ba81f514b6 0x1fcc03e802f034a 0x4e406d407d81de 0xacc1278791021e) (w 0xbc03589ed106a 0xd941a28303034a 0x632017c3af00fa 0xbc44f807d94b6)) (q (w 0x3453886be81df 0x227c0f48175045e 0x227c0778067005e 0x77448840ef805e) (w 0xbc44f853514de 0x227c11080f5831a 0x227a087c0ef005e 0xaba07ac02f01ea)))) (q (q (q (w 0x1e44017889f03d2 0x43c07780f50466 0x43e0f4818881eb 0x48c5e181af0279) (w 0x227c0f4833901ba 0x103c1278303005e 0xc9c017889f03d2 0x3bc11580f50606)) (q (w 0x227c1a0802f113e 0x7043f940ef805e 0x3be017889f01de 0x227c077837d1225) (w 0x15ac148402f805e 0xbc001886e81df 0x16540e48162805f 0x8f434f85f081eb))) (q (q (w 0x56e1e4863d0ae2 0x25da0d0c12f050d 0x5d414841a583c6 0xd1c0e5824b1556) (w 0x3820d3c1e90456 0x7740e9828b1846 0x7061c9827481c3 0x217a01ac0350779)) (q (w 0x21920e4c0030526 0xbc31280031422 0x5d416241cd823e 0x140c2058003043b) (w 0x47c25a8185039a 0x88606c827e839b 0x8b60018ae510c9 0x12e428f817503ed)))))))) (q (q (q (q (q (q (q (w 0xe435f822d0b5a 0x7de08f81d1005e 0xbf407c8085014d 0xafc2b882e303be) (w 0x140c24e859b0162 0xe40e681d103ee 0x3e60d081b0810b 0xb3401a4085810a)) (q (w 0x11c41040358416 0x7240428947006a 0x21d201ac137005e 0xd40d58085823e) (w 0x13c22c41c98006 0x229448e802f039b 0xa5a0efc1c9006a 0x197c13441f7841e))) (q (q (w 0x12d40c281f708b2 0x3e4357817f005e 0x165207cc1c903be 0x23c27c81d102ea) (w 0xd401c802f01f2 0x20ec107811a8073 0x217a01ac0350072 0xc8a01cc003023e)) (q (w 0x3e6017811f0d8e 0x3e4042c0030109 0x100c0b040f98356 0x5220e4c0590826) (w 0xd3424e81c503aa 0x18bc24981c910ca 0x1afc58a8b170c2e 0x1e8c01b8b6310ba)))) (q (q (q (w 0x6c401f80030fbe 0x74433b802f00da 0x6ac07c811f022a 0xeb207cc0350072) (w 0x13e04588a3009e 0x22e318820b0b69 0x74c27b81750c05 0x6c4006808b112a)) (q (w 0x52603c81948117 0x22c01f800310be 0x13e01780f9009e 0x13e02781f71149) (w 0xc191871910c9 0xfc10581490117 0xc8a0e2c03d0362 0x714161802f039a))) (q (q (w 0x3e4004803d0362 0x7160278035005e 0x71409d814910e9 0xc01e81b1007e) (w 0x3e4027850b0012 0x522027c035005e 0x38c410803f807e 0xd402787db0006)) (q (w 0x13e13780b8806b 0x14c11e40e38d5e 0x1abc0ba82690b2a 0x93c07b405382fe) (w 0xc0c1a289ed042a 0x52614b80f989f2 0x129a0e2c879005d 0x79c2c8872b082e))))) (q (q (q (q (w 0x147c0ba816109e2 0xe3c0d888a3038a 0x72601a81490fc6 0x7360eb866504d1) (w 0x7562ca872b03c1 0xa740ec853f01e6 0x12a427882a1039a 0x724079c175050e)) (q (w 0x5243f1838f0362 0x1c1444a41c9806a 0x65409180dd13fa 0x71428f8175050e) (w 0x6c40e481d11146 0xd40a487e3071e 0x14c11480b88293 0x5fc35784f904d2))) (q (q (w 0x2e40cd81d4832b 0x13dc11e822909da 0x22540ba8269062e 0x82c35781950b6a) (w 0x228c0bf81730c4e 0xe6413c40b98276 0x5d40b084f103ce 0x2e40d881550a96)) (q (w 0x52445286af02fe 0x2e60178035052e 0x2b620a4c9510361 0x9a42a785410452) (w 0xc43a86af00a6 0x14e01a84f90292 0x14c0bf81490229 0x254401a4053806a)))) (q (q (q (w 0x123c5d341958362 0x36400682688337 0xadc09680d08393 0x1a740ec84e9046e) (w 0x73427c817504d2 0x6140e4800d02d6 0xd40ca819b0386 0x6a2068c0530172)) (q (w 0x2e406881d10336 0x6c401e800900a6 0x152400940538172 0x3460d080528027) (w 0x3ca096cb1508dd 0x1b1c191819583a2 0x4ec13e88728337 0x66c004800310ea))) (q (q (w 0x240d682808337 0xd405c805301a2 0x9f4079891c8393 0x14c01a819b02e6) (w 0x3440e480090172 0x9f448e4053805e 0xd4029817f03a2 0x3440e480090172)) (q (w 0x14c4ad800880a7 0xd601a80b901a2 0xd4029c0470235 0x228c1368296806b) (w 0x346006832c8173 0x6c401c85390389 0xc42f803502ce 0x59e312870c81e7)))))) (q (q (q (q (q (w 0x228a0cdc0cb0069 0xbc0cd86c7032a 0x3d201cc03901e6 0x3ce2a584ff0612) (w 0x229407ac173052d 0x181c0b440398072 0x4c6098803882d3 0x4c20cac2031561)) (q (w 0xcbc0c8413183ee 0x307444a84f702be 0x59c4518175032a 0x1fc42f83030686) (w 0x1fc07188a480ff 0xbc01c81310362 0x30413540e3806a 0x28cc2cb81910176))) (q (q (w 0x181c169824d08ca 0x217c1a180e30da2 0xaf410180a70006 0x4ec0ba8269047a) (w 0x6c403f88a50d5e 0x4c401c8035005e 0x5ac0f18a0280ff 0xa5c04d83430f66)) (q (w 0xd404dc17501e2 0x2ee03f81310072 0x13c4134816904f1 0x152c0aa826502ea) (w 0x12d405d86af0276 0x6c203fc03900fe 0x2294318870d0136 0xe4098807f02fe)))) (q (q (q (w 0x99a01cc035005e 0x1ac004407f801a 0xe40d8803d0137 0x3cc3b440bb806a) (w 0x2ea060c12b0ad6 0x622071c0090342 0x342078c16b03c6 0x185c312804503a2)) (q (w 0x3ce01780350d7e 0x3ce079853d005d 0x89c38782a3050d 0x21d401f81ad01e2) (w 0xd4071800301e6 0x1162071c0bb0072 0x6ac16a83b50382 0x4ec02286af02fe))) (q (q (w 0xc4413080c081e3 0x1abc0bf81550536 0x6b42b582a88183 0xa6c060800906da) (w 0x1abc0bf81550622 0x1ac4ac80088183 0x11407880c105aa 0xe405d80e30276)) (q (w 0x22ba01ac02f006a 0x44c27f81d70026 0xe62b58ad88027 0x2ee0eb82290471) (w 0xba060c1e90069 0x3443940e38d8e 0x7a411780670006 0x38c0ba80350456))))) (q (q (q (q (w 0x103c199816081e3 0xb3c00188730352 0x3411581e9045e 0x8ac0f48175045e) (w 0xaaa078c0f1006a 0x11fc05884f709e2 0x19c08a40b18d02 0x2c2079c0f1006a)) (q (w 0x72c017862705a2 0x8bc32f883b03d6 0x3c40ba80f303d2 0x7ca058c0350456) (w 0x247404782fd092e 0x7640eb8b3d0162 0x5d40f48291045e 0xd4115802f01e2))) (q (q (w 0x2c6072885c811f 0x7a41a381a702b5 0x23e01a822b011e 0xd411580c1018d) (w 0x6da01ac08f0d5e 0xd4452808f94b6 0x396086811e8183 0x96c1208359066d)) (q (w 0xd1407282cd0416 0x841818ab702a6 0x3040d88035005e 0x394023802081cb) (w 0x28a060c0c1006a 0x8145108195041a 0xd2051c12f0056 0x183c14b40e58042)))) (q (q (q (w 0x7f2078c0c10fc6 0x61c45b8171003e 0x2dbc60982c708de 0x2cbc2948477077a) (w 0x11ba00fc5350366 0x304c5bc8b150e82 0x1cb442e8b6f1742 0x21843d1850b003e)) (q (w 0x3c401a802f0006 0xc0c03080c0803f 0x45200fc009003e 0x30400f87f90c1e) (w 0x7c023811b003f 0x23e0478034803f 0x30608281170241 0x2e846098b170259))) (q (q (w 0xdc42e8b6316f2 0x2ca4285800310c2 0xbc285811f0372 0xde00f808f006a) (w 0xde01b8a5b0069 0xd40dc8a3f0109 0x21601b801f114a 0x23e02c858904b9)) (q (w 0x23c01285330651 0x6e400c803d0b62 0x95c09a870a804b 0xfec3af80250402) (w 0x2c5c58a839306de 0xf9c1de83b716c6 0x23143e8802f0e8e 0xc43a80350372))))))) (q (q (q (q (q (q (w 0x21401b801f114a 0xdc45280850272 0x7dc00fc053006a 0xde07a801e804b) (w 0x2f2042c00d02ad 0x17ac0ce80f70c22 0x143c053812f04c6 0xae411c823f0406)) (q (w 0x1b441a286af001a 0x185c31388a31622 0xa5c35784b515ee 0xd43f18025006e) (w 0x30ca012c01f005e 0x1abc0da809700aa 0x9430781b080ab 0x394012c7e3052e))) (q (q (w 0x23e00f8173096a 0xfcc037c24900dd 0x2f625b8034812f 0x1a62aa806915b1) (w 0x27449786d10006 0x25c05e832304e6 0x6c401286af006a 0x7c0b9801f011e)) (q (w 0x340e98a88811f 0xd404b8020817b 0xd451d8025003e 0x83c012808f059a) (w 0x940478139003e 0x2c6c01b4025806a 0x6aa01bc025006a 0x27449786d100d2)))) (q (q (q (w 0x5cc357832304e6 0x3d4001803d0362 0x9400f8035006e 0x2f4018823e806f) (w 0x28e444a800d0abe 0x1abc001885f164e 0xc658888a3026e 0x2c0400681f5047d)) (q (w 0x1a658888a30d5e 0x1a436880550461 0xc40d8800310be 0x314435788a31622) (w 0xbc0128037089e 0x7e029801f006a 0x121459f82770cf9 0x2e407188a4804b))) (q (q (w 0x26c00f4031803e 0x90c0c0836c806f 0x8c272814080a7 0x2c5c262402383c6) (w 0x21741db8ba116f2 0x4dc0b680d50046 0x21843d181b90032 0x1062011c4030006)) (q (w 0x304011886500a6 0x5942fd81990d42 0x87c0068177049a 0xf40d88003026e) (w 0x296c08f802394b6 0x7c01780e3008a 0x14e0188037006a 0x1c3c03d8bd9076d))))) (q (q (q (q (w 0x6c40dc825506a6 0x21d400f8227007a 0xd402980310006 0xde07a8031806e) (w 0x20201ec1ab0061 0x56400d817101d2 0x19f200dc4250a4a 0xf8c2428b3f0142)) (q (w 0x18642d78b07004e 0x10043af87230036 0xe4c1cb836f07f6 0x17241db80b10596) (w 0x21844938261077a 0x12d400183f30f46 0x1ac0d986af0042 0xd4017803d02e6))) (q (q (w 0x6e01b8031003e 0x114139809d01a1 0x6e00f80310036 0x6c2013c06b003d) (w 0xc6452863107ca 0xd0c38782dd0321 0xc42f803100f2 0x7c00d8035005e)) (q (w 0x8e01180088063 0xedc01bc3930311 0x1fe400188750372 0xbc01880270a7a) (w 0x9e00d801f006a 0xd4013806f0041 0x9540a28027041e 0x2141db4031803e)))) (q (q (q (w 0x27400187df0372 0x742d7403d8d5e 0x11641568213080a 0x121424484830776) (w 0x1f7c3d181b9097e 0xdd4313800305aa 0x95401084b5007a 0xbc013801b003e)) (q (w 0x9c10780350062 0xb6200ec02703ee 0x954022809d010a 0x1abc00e801b003e) (w 0x1ac0118114804f 0xbc5228045004e 0x7400d801f006a 0x7c01b8b2e8047))) (q (q (w 0x8e01a8023003a 0x8fc0cf820d014d 0x1abc04e8043023a 0x2292013c045001a) (w 0x7c01a802702f2 0xbc011801d0036 0x32c4fd87e2804f 0xfe413d87088063)) (q (w 0xc42f84a909e6 0xc635780310362 0xc401bc3671149 0x6c00f8035004e) (w 0x5f2013c023003a 0x1fc61184a5017e 0x10c11f819f05ce 0x3410f86af013a)))))) (q (q (q (q (q (w 0x296c4524031808a 0x7c001885f0062 0xd40118027003a 0x6c431380288063) (w 0xc42f87e31446 0xc401b86af0196 0x740118027112a 0xd4017801f0036)) (q (w 0x34110817a8037 0x1a7c28a401d83ba 0x8e122801a803f 0x308c013c14d0519) (w 0x774006821f05ee 0xcc41040298036 0xa416788728063 0xc01188751042))) (q (q (w 0xa428588748053 0x8e001802f0046 0x50c23f87650081 0x6bc076803b0b5e) (w 0x4f406f80948053 0x7a41a3866e806f 0x7c401480370246 0x6bc493802510ca)) (q (w 0x21cc31380310fbe 0xbc0ed86af051e 0x8c3d1801b006a 0x21ca012c0031042) (w 0x940f480cd02ba 0xc00d802f1042 0x82432f828c804b 0x1abc14788730c4e)))) (q (q (q (w 0x74439402983b6 0x940148875059e 0x8c001802f0036 0x11c00d810f003b) (w 0x2d400e4023803a 0x7b411740258036 0x77407082e90422 0x90412e4029801a)) (q (w 0xa446c81e9081e 0x1fe4017820b003a 0x8c00d828f004a 0x941be891c804b) (w 0x6a012c01d0036 0xd4012801d00fa 0x7a4512840e804b 0xbc105801d0036))) (q (q (w 0x76012802305a2 0xbfa011c01b0192 0x19c08a801b003a 0x1ec200dc01d0036) (w 0x8a00ec1010222 0x6e00d803514b6 0xcf2011c0cf1061 0x17ac0ff402580f2)) (q (w 0x13d42f6812f000e 0x2082003c0330692 0x6c05582a50112 0xd4424281068053) (w 0x6c4108865054a 0x1ccc039802c805f 0x2ca018c01b0326 0xd600d804b060a))))) (q (q (q (q (w 0x5aa01bcc51036d 0x1c0412f4035806a 0x31402c88c70cbe 0x6c168804b11b2) (w 0x14fc255808c8077 0x30ca01ec1d90ad6 0x1240068065029a 0x1112020c01b0096)) (q (w 0xb411181d9003a 0x1ccc203850105e6 0x75c56c40438036 0xd1c02f404583b2) (w 0xbb2029c01b010e 0xf6412e84110482 0x21942c981fb00b2 0x12c19f80ab00e2))) (q (q (w 0x15600d80490fbe 0x19400681dd004d 0x9e00d804b0092 0x12ac0c0802509a1) (w 0x1ccc203802d0446 0x171a012c01b07de 0xb456c80450186 0x1a600d81810486)) (q (w 0x37419e82d713f9 0x24c1ec806914ba 0x12c52d802510ca 0x3ba034c01b0fbe) (w 0xe12037c22b03b2 0x12c35f861706c6 0xb22038c01b14e6 0x14a456f81a30c36)))) (q (q (q (w 0xcf40fd8a1d0d7e 0xb422685c701ba 0x2b645d9831d00e2 0xc405d886500de) (w 0x1e8c02580690456 0x14c01388731042 0xb3c00d81e90fbe 0x21d4003802710e6)) (q (w 0x9e02a8028800f 0x296c0128b1b005d 0x217c01383230fbe 0x1044114858c804b) (w 0x171c12083d91766 0x22c02c81fb04be 0x27c1528821185e 0x94018803d10ca))) (q (q (w 0x1f7c00c804b004e 0x30ca012c01b10be 0x12c0248065008a 0xb3c19140278036) (w 0x6401280270053 0x30ca012c85f0fbe 0x164c02283630c46 0x12c02480650156)) (q (w 0x186c04840278036 0x8842b2885d0c52 0x1e8c2cc82170cbe 0x684191885f10ea) (w 0x10c4328027185e 0x21d4012806b1042 0x1112013c00710be 0xfbc399850113aa))))))))) (q (q (q (q (q (q (q (w 0x30ca016c01b0092 0x13d44e881510656 0x7401684a9025e 0x3402284a102ca) (w 0x6c025804900ca 0x9403580270052 0x6a003c875000e 0x170400d401d8b8e)) (q (w 0x9e328801a804b 0x6a014c2a70035 0x16f400d402d844a 0xc62e2801a805f) (w 0x6a021c63f0035 0xc7400d404595f2 0x1965d9801a80ab 0x6a034c9d10035))) (q (q (w 0x1400d40718746 0x126024801a800b 0x6a039c39d0035 0x7bc00d4079880e) (w 0x1f6044801a80f7 0x6a03fc4bb0035 0x12c00d40818882 0x216239801a8097)) (q (w 0x6a043c68b0035 0x1ccc00d400f801e 0x22e084801a8113 0x6a046c0990035) (w 0x17c00d408f8376 0x246111801a80bf 0x6a04ac3630035 0x9c400d406380c6)))) (q (q (q (w 0x26614f801a812f 0x6a04dc0d30035 0x63c00d405b80b6 0x286092801a813f) (w 0x6a053c2950035 0x75c18a401b837e 0x2ae1e380a7027e 0xc0c0208089011e)) (q (w 0x15245e480808163 0x19400b898f0dc2 0x8ac03780bb059e 0x1040c6806714b6) (w 0x93c1a083030672 0x5e00381e9081e 0xb443fc805915e9 0x43c0238041123a))) (q (q (w 0x103c12780b111b2 0xc0c1a0806703d2 0x21c09387b88103 0x103c19c824f0102) (w 0xc0c1a0801703d2 0xd0c0284017800e 0x14402f804680a3 0x23c055806280a3)) (q (w 0x22403c807b013e 0xa74014801c80f3 0x75c054402980ca 0x296c01e80298052) (w 0xc0c0258063023e 0x14452d80368103 0x75c032403780f2 0xfa028c0a709a2))))) (q (q (q (q (w 0x1040408037006a 0x1c2201ac0090606 0xde02581d90956 0xac202fc34300bd) (w 0x5ac121898f083a 0x14406c81d70026 0x18c01683c7014e 0x44c0438023176e)) (q (w 0xdc02f8035026e 0xc0c25a804100f2 0x8e0898bb68027 0x8c03183030051) (w 0xec01f402380c6 0x247441d87f90f86 0xdc03c805f0046 0x12c45283030082))) (q (q (w 0xc0c00b801300c2 0x81c4ef4007800e 0x5e00180068027 0x1f7c432809310e5) (w 0xdf443940239042 0x27400d4029851e 0x217c0b182448037 0x641b0819701ae)) (q (w 0x15ac01e823d0ed2 0x1abc0bf8155008a 0x1ec4187808a806b 0x25c04a8173078e) (w 0x4cc33940378096 0xc341278091046a 0x5cc357803700aa 0xee0fd801c806f)))) (q (q (q (w 0xf635784a9014d 0x62c045801910bd 0x104200cc29d0956 0x22a402f882700b2) (w 0xf3c181804100f2 0xc430403f879a 0x5e00b87e5007e 0x2ae404d808910c9)) (q (w 0x208414682d10cbe 0x16c1be81db0052 0x1c62014c0370d5e 0x217c43983d90076) (w 0x6c43280231042 0x16c0258089007a 0x5c00480290d5e 0x9c02180188037))) (q (q (w 0x2402580290036 0x10c10d4019802e 0xc0c0c5801b804e 0x12c0bf803502aa) (w 0x5c00480190d5e 0x218400340178006 0x1e00180170c1e 0x29200cc6af0035)) (q (w 0x13d42548c3300d2 0x1abc00b804b10f6 0x12bc0454007800e 0x6e2888262802f) (w 0x9a2011c34b10bd 0x532014c00d03a2 0x12c00681d1001e 0x3f43d8400d8052)))))) (q (q (q (q (q (w 0x36024800c801f 0x9e35780270e61 0xe4c11e80bb0071 0xa6410885f174e) (w 0xd635782190119 0x15ac11e8b77008d 0x5fc00381c30d5e 0xe60038744806f)) (q (w 0x2b6412882470001 0x607d80071042 0xee0038ab710d5 0x1bc11580bb0001) (w 0xc02981e90076 0x3ac25e886a8003 0x21aa01dc7df000e 0xc01ec00712a2))) (q (q (w 0x7ac0b740018002 0x408a403f8096 0x6c400180228003 0x28a000c0070002) (w 0x73c1a4802389f6 0x3c0a740418002 0x4bc27c85eb0056 0xb7c170801e801f)) (q (w 0x32200fc1e90692 0x20844328873083a 0x7c020803310ea 0x7e0018001039e) (w 0x73c00f8003001d 0x8a007c0010692 0xd2403d803f038e 0xc01e8874803f)))) (q (q (q (w 0xd7c10e400f801e 0x8e003805d0816 0x1cfc3a680570379 0x2c340c18433086e) (w 0xed458c8b7507c2 0x218409b802310ca 0x1740068c2f1042 0x340c2806b000e)) (q (w 0x6c443a885f00ba 0x40078003000e 0x6c44a888748003 0x3c0008003000e) (w 0x934039805e8003 0x6c403681b6801f 0x8e000818d000e 0x340d482cf023d))) (q (q (w 0x40c6802302a6 0x2adc0d84023800e 0x36c0038001031a 0xae00080230216) (w 0x9040a5804d04b1 0xb34056812700ea 0xac45287b900ee 0x47c02381fb005a)) (q (w 0x21c0858bb7031a 0xc0c011806b068a 0x18ac38640238002 0x3411581a9016e) (w 0x36003806714b6 0xae0d889fb0011 0x8c003800d0291 0xabc3dc400d8002))))) (q (q (q (q (w 0xd0419b824f011e 0x2362016c30303d2 0xce4091802d13fa 0x20ec1a081e901da) (w 0x3448081530ff2 0x41818007001e 0x2bc0b5400d8046 0xb61a28303024e)) (q (w 0xce05a80070291 0x1ee412781a502d5 0xb60438345005a 0x2edc2c58b77028d) (w 0xb403e80630352 0x2d40238033114a 0x4011800d00d6 0xf440184001800e))) (q (q (w 0x12cc046400d8476 0xc3c008808b00fe 0x54005800c8023 0x20c400988fe8017) (w 0x2006c86b119e 0x14bc01d4013848a 0x5600180130072 0x2ec00a806f0015)) (q (w 0xbfc00881e903b6 0x14c025807b010a 0xbfc000400b8002 0x39c297800c8023) (w 0x1bc0138118801b 0x2ec1488567001a 0x2c00881e903b6 0x1abc029828f0026)))) (q (q (q (w 0xa5c0008009000e 0x2ae2005c0070106 0xb440ed828d0cbe 0x1abc410887310ca) (w 0x1bc56c400d8006 0x9c357828d0452 0x7c17f800d0dfe 0x4001806b051e)) (q (w 0x9c014400d8016 0x217c010810302fe 0x3400186af000e 0xe000800b00d6) (w 0x2e001820f0001 0x36003837d0055 0xce410d81e50141 0xa241ee81270432))) (q (q (w 0x1abc02586cb00e2 0x21404c807b0606 0x461b88345011e 0xa1400281f907b9) (w 0x443688043006a 0x6c006803f06e2 0x29c18180070096 0x21404c807b0d5e)) (q (w 0x2c0018001011e 0xc401a80048017 0xcd4276400d804a 0xc5c063817509ee) (w 0x2c357817f00e6 0x4a4002400b8002 0x83c015804b176e 0xc1be86af014e))))))) (q (q (q (w 0x27b2008c0070002 0x4407f83dd049e 0xc0c0158345010e 0x83c003837d0d5e) (w 0x62008c0010006 0x5fc18186d1002e 0x4400080030d5e 0x24160817f009e)) (q (w 0x4400386af06fa 0x3e2004c0030002 0x161c11f401386fa 0x2b42bd86d105ca) (w 0x29c0028325005e 0x62002c17f0d5e 0x1400e8013006e 0x5fc01383fd001a))) (q (w 0x2c0088009010e 0xc18180a7001e 0x1c02580010d5e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h44 h52 h59 h60 h64 h91 h94 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2369361 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3962,(R u1 Z5 1),(R u1 Z5 1)⟩,Z868,Z1763,(R u37 Z2703 37)⟩,⟨⟨(R Z270 u5 5),Z4055,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1070 u69 69),Z2022,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z470,Z4138,Z470,Z470⟩,Z1232,Z2264,Z3310⟩,⟨(R u7 Z710 7),(R u94 Z1541 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3981,(R u1 Z41 1),(R u1 Z41 1)⟩,Z895,Z1866,Z2760⟩,⟨⟨(R u71 Z328 71),(R Z4074 u51 51),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1132 7),Z2056,(R u121 Z2942 121)⟩,⟨⟨Z490,(R Z4167 u63 63),Z490,Z490⟩,(R u94 Z1325 94),Z2330,Z3372⟩,⟨Z758,(R u91 Z1586 91),(R u121 Z2523 121),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4001,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,(R u101 Z1895 101),Z2786⟩,⟨⟨(R u71 Z368 71),Z4095,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u91 Z1421 91),Z2358,Z3470⟩,⟨Z785,(R u94 Z1634 94),(R Z2588 u122 122),Z3925⟩⟩,⟨⟨⟨Z179,Z4020,Z179,Z179⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1932 101),Z2810⟩,⟨⟨Z443,Z4118,Z443,Z443⟩,Z1209,(R u107 Z2207 107),Z3253⟩,⟨Z632,(R u94 Z1474 94),Z2379,Z3644⟩,⟨Z805,Z1732,(R Z2644 u123 123),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z876,Z1814,(R u101 Z2732 101)⟩,⟨⟨(R u7 Z303 7),(R Z4060 u51 51),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1076,Z2031,Z2888⟩,⟨⟨Z477,Z4149,Z477,Z477⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3318⟩,⟨(R u7 Z722 7),(R u94 Z1545 94),Z2465,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3986,(R u65 Z62 65),(R u65 Z62 65)⟩,Z902,Z1870,Z2767⟩,⟨⟨Z334,Z4079,Z334,Z334⟩,(R u7 Z1146 7),(R u121 (R u107 Z2093 107) 121),(R u121 Z3132 121)⟩,⟨(R u107 Z523 107),(R u91 Z1368 91),Z2339,Z3384⟩,⟨Z765,(R u91 Z1597 91),Z2537,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4005,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,(R u101 Z1901 101),Z2792⟩,⟨⟨(R u1 Z389 1),(R Z4101 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1189,Z2158,(R u94 Z3194 94)⟩,⟨Z584,(R u91 Z1426 91),Z2366,Z3500⟩,⟨Z791,Z1657,(R Z2593 u122 122),(R Z3929 u51 51)⟩⟩,⟨⟨⟨Z183,Z4024,Z183,Z183⟩,Z1012,(R u101 Z1937 101),Z2837⟩,⟨⟨Z451,(R Z4122 u51 51),Z451,Z451⟩,Z1217,(R (R u107 Z2219 107) u123 123),(R Z3260 u123 123)⟩,⟨(R Z651 u69 69),(R u94 Z1527 94),(R (R Z2408 u43 43) u63 63),Z3663⟩,⟨(R u1 Z814 1),Z1749,Z2676,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z315 7),Z4065,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1095,Z2048,Z2907⟩,⟨⟨Z481,Z4154,Z481,Z481⟩,Z1288,(R u101 Z2307 101),Z3324⟩,⟨(R u71 Z739 71),(R u94 Z1551 94),Z2482,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,(R u37 Z1879 37),Z2771⟩,⟨⟨(R u7 Z342 7),Z4085,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),(R u121 (R u107 Z2106 107) 121),(R u121 Z3142 121)⟩,⟨(R u91 Z531 91),(R u91 Z1378 91),Z2343,Z3390⟩,⟨Z772,Z1614,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨Z156,Z4010,Z156,Z156⟩,(R u91 Z961 91),(R u37 Z1907 37),Z2796⟩,⟨⟨(R u65 Z415 65),Z4107,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1195,(R Z2168 u122 122),(R Z3205 u122 122)⟩,⟨Z596,Z1434,Z2370,Z3524⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),Z2627,Z3935⟩⟩,⟨⟨⟨Z187,(R Z4029 u51 51),Z187,Z187⟩,Z1020,(R u37 (R u7 Z1971 7) 37),Z2850⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,Z1223,(R u107 Z2250 107),Z3293⟩,⟨(R (R Z676 u30 30) u142 142),(R u94 Z1533 94),(R u107 Z2415 107),Z3670⟩,⟨(R u65 Z847 65),Z1753,Z2683,Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,Z3976,Z35,Z35⟩,Z889,Z1846,Z2754⟩,⟨⟨(R u71 Z320 71),Z4069,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1102 u30 30) u150 150),Z2052,Z2911⟩,⟨⟨Z485,(R Z4160 u51 51),Z485,Z485⟩,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3351⟩,⟨(R u71 Z746 71),(R (R Z1578 u27 27) u63 63),Z2486,Z3898⟩⟩,⟨⟨⟨Z87,Z3995,Z87,Z87⟩,Z910,(R u101 Z1889 101),Z2780⟩,⟨⟨(R u71 Z364 71),Z4091,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1172 71),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3155⟩,⟨Z551,(R (R u91 Z1390 91) u123 123),Z2348,Z3427⟩,⟨Z777,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2577,Z3919⟩⟩,⟨⟨⟨Z161,Z4015,Z161,Z161⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1911 37),Z2802⟩,⟨⟨(R u65 Z431 65),Z4112,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1200,(R u107 Z2200 107),Z3246⟩,⟨Z609,(R (R (R (R Z1469 u25 25) u30 30) u61 61) u157 157),Z2374,Z3613⟩,⟨Z801,Z1712,Z2636,Z3939⟩⟩,⟨⟨⟨Z191,Z4050,Z191,Z191⟩,Z1028,(R u101 (R u71 Z1997 71) 101),Z2869⟩,⟨⟨Z462,Z4133,Z462,Z462⟩,Z1227,(R u107 Z2256 107),Z3300⟩,⟨(R u94 Z694 94),(R u94 Z1537 94),Z2432,Z3742⟩,⟨Z859,Z1758,Z2692,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z871,Z1765,(R u37 Z2710 37)⟩,⟨⟨Z286,Z4056,Z286,Z286⟩,(R Z1072 u69 69),Z2025,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z472,(R Z4139 u63 63),Z472,Z472⟩,(R u121 (R u91 Z1265 91) 121),Z2267,(R Z3313 u124 124)⟩,⟨(R u7 Z713 7),(R u94 Z1542 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,Z1867,Z2762⟩,⟨⟨(R u71 Z331 71),Z4075,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1137 7),Z2057,(R u121 Z2943 121)⟩,⟨Z493,(R u94 Z1326 94),Z2332,Z3373⟩,⟨Z759,Z1588,(R u121 Z2525 121),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4002,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z918,(R u101 Z1896 101),Z2788⟩,⟨⟨(R u71 Z369 71),Z4096,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1183,Z2144,(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u91 Z1422 91),Z2359,Z3475⟩,⟨Z787,(R u94 Z1635 94),(R Z2589 u122 122),Z3926⟩⟩,⟨⟨⟨Z180,Z4021,Z180,Z180⟩,Z997,(R u101 Z1933 101),(R (R Z2832 u51 51) u63 63)⟩,⟨⟨Z444,Z4119,Z444,Z444⟩,Z1212,(R u107 Z2211 107),Z3257⟩,⟨(R Z646 u69 69),(R u94 Z1475 94),Z2380,Z3645⟩,⟨Z806,Z1734,(R Z2645 u123 123),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,Z877,Z1818,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z305 7),Z4061,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1083,Z2033,Z2896⟩,⟨⟨Z478,Z4151,Z478,Z478⟩,(R u121 (R u91 Z1274 91) 121),(R u37 Z2285 37),Z3319⟩,⟨(R u7 Z723 7),(R u94 Z1546 94),Z2473,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,(R u37 Z1873 37),Z2768⟩,⟨⟨(R u7 Z335 7),Z4080,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1148 7),(R u121 Z2096 121),(R u121 Z3136 121)⟩,⟨(R u91 Z525 91),(R u91 Z1369 91),Z2340,Z3385⟩,⟨Z768,(R u91 Z1598 91),Z2541,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4006,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u91 Z948 91),(R u101 (R Z1904 u69 69) 101),Z2793⟩,⟨⟨(R u1 Z392 1),(R Z4102 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1191,(R Z2164 u122 122),(R u94 Z3199 94)⟩,⟨Z593,(R u91 Z1428 91),Z2367,Z3501⟩,⟨Z794,Z1659,Z2621,(R Z3930 u51 51)⟩⟩,⟨⟨⟨Z184,Z4025,Z184,Z184⟩,Z1017,(R u101 Z1938 101),Z2839⟩,⟨⟨Z452,(R Z4123 u51 51),Z452,Z452⟩,Z1219,(R (R u107 Z2220 107) u123 123),(R Z3262 u123 123)⟩,⟨Z652,(R u94 Z1529 94),(R u107 Z2409 107),Z3665⟩,⟨(R u1 Z817 1),Z1750,Z2677,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 Z2746 101)⟩,⟨⟨(R u7 Z316 7),Z4066,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1097 u30 30) u150 150),Z2049,Z2908⟩,⟨⟨Z482,Z4156,Z482,Z482⟩,(R (R (R (R Z1309 u25 25) u28 28) u30 30) u154 154),(R u101 Z2310 101),Z3325⟩,⟨(R u71 Z740 71),Z1553,Z2483,Z3895⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,Z907,(R u37 Z1880 37),Z2773⟩,⟨⟨(R u7 Z343 7),Z4086,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨(R u107 (R u91 Z535 91) 107),(R u91 Z1381 91),Z2344,Z3412⟩,⟨Z774,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3914⟩⟩,⟨⟨⟨Z158,Z4011,Z158,Z158⟩,Z966,(R u37 Z1908 37),Z2797⟩,⟨⟨(R u65 Z418 65),Z4108,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1196,(R Z2169 u122 122),Z3239⟩,⟨Z597,Z1437,Z2371,Z3545⟩,⟨Z798,(R u101 (R u65 Z1698 65) 101),Z2630,Z3936⟩⟩,⟨⟨⟨Z188,Z4030,Z188,Z188⟩,Z1021,(R u37 (R u7 Z1973 7) 37),Z2855⟩,⟨⟨Z456,Z4129,Z456,Z456⟩,Z1224,(R u107 Z2251 107),Z3294⟩,⟨(R (R Z678 u30 30) u142 142),(R u94 Z1534 94),Z2418,Z3689⟩,⟨(R u65 Z849 65),Z1754,Z2685,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3978,(R u1 Z36 1),(R u1 Z36 1)⟩,Z891,Z1847,Z2755⟩,⟨⟨(R u71 Z321 71),Z4070,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1113 94),Z2053,(R u121 Z2939 121)⟩,⟨⟨Z486,(R (R Z4161 u51 51) u63 63),Z486,Z486⟩,(R (R (R (R Z1313 u25 25) u30 30) u58 58) u154 154),(R u101 Z2322 101),Z3352⟩,⟨(R u71 Z748 71),(R (R Z1579 u27 27) u63 63),Z2487,Z3899⟩⟩,⟨⟨⟨Z88,Z3997,Z88,Z88⟩,Z911,(R u101 Z1890 101),Z2781⟩,⟨⟨(R u71 Z365 71),Z4092,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1174 71),(R (R (R Z2139 u41 41) u44 44) u170 170),Z3158⟩,⟨Z557,(R (R u91 Z1391 91) u123 123),Z2349,Z3443⟩,⟨Z778,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2579,Z3920⟩⟩,⟨⟨⟨Z162,(R Z4016 u63 63),Z162,Z162⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z1912 37),Z2803⟩,⟨⟨Z436,(R Z4113 u63 63),Z436,Z436⟩,Z1201,(R u107 Z2201 107),Z3247⟩,⟨Z618,(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157),Z2375,Z3632⟩,⟨Z802,Z1726,Z2639,Z3940⟩⟩,⟨⟨⟨Z261,Z4051,Z261,Z261⟩,Z1032,(R u101 (R u71 Z1999 71) 101),Z2875⟩,⟨⟨Z465,Z4134,Z465,Z465⟩,Z1228,(R u107 Z2258 107),Z3304⟩,⟨Z700,(R u94 Z1538 94),Z2435,Z3754⟩,⟨Z864,Z1759,(R Z2697 u124 124),(R Z3959 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3965,(R u65 Z19 65),(R u65 Z19 65)⟩,Z873,(R (R Z1791 u43 43) u51 51),(R u37 Z2716 37)⟩,⟨⟨Z287,Z4058,Z287,Z287⟩,(R Z1073 u69 69),Z2028,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z473,Z4147,Z473,Z473⟩,(R u121 Z1268 121),(R Z2275 u124 124),(R Z3316 u124 124)⟩,⟨(R u7 Z716 7),(R u94 Z1543 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,Z899,Z1868,Z2764⟩,⟨⟨(R u71 Z332 71),Z4077,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1139 7),Z2059,(R u121 Z2944 121)⟩,⟨(R (R Z519 u27 27) u43 43),(R u94 Z1331 94),Z2333,Z3380⟩,⟨Z761,Z1589,(R u121 Z2529 121),Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4003,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z943 u27 27) u51 51),(R u101 Z1898 101),Z2790⟩,⟨⟨(R u71 Z370 71),Z4099,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1184,Z2150,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z573,(R u91 Z1423 91),Z2361,Z3488⟩,⟨Z788,Z1641,(R Z2591 u122 122),Z3927⟩⟩,⟨⟨⟨Z181,Z4022,Z181,Z181⟩,Z999,(R u101 Z1934 101),Z2833⟩,⟨⟨Z446,Z4120,Z446,Z446⟩,Z1213,(R u107 Z2214 107),(R Z3258 u123 123)⟩,⟨(R Z647 u69 69),(R u94 Z1483 94),Z2381,Z3651⟩,⟨Z807,Z1735,(R Z2646 u123 123),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z878,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z306 7),Z4063,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1089,Z2034,Z2897⟩,⟨⟨Z479,(R Z4152 u63 63),Z479,Z479⟩,(R u121 (R u91 Z1276 91) 121),(R u37 Z2291 37),Z3321⟩,⟨(R u7 Z725 7),(R u94 Z1547 94),Z2479,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,(R u37 Z1875 37),Z2769⟩,⟨⟨(R u7 Z339 7),Z4083,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1149 7),(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨(R u107 Z526 107),(R u91 Z1373 91),Z2341,Z3386⟩,⟨Z770,Z1603,Z2560,Z3910⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,(R u91 Z952 91),Z1905,Z2794⟩,⟨⟨(R u1 Z398 1),Z4103,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1193,(R Z2166 u122 122),(R u94 Z3200 94)⟩,⟨Z594,Z1431,Z2368,Z3505⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),Z2623,Z3931⟩⟩,⟨⟨⟨Z185,Z4027,Z185,Z185⟩,Z1018,(R u101 Z1939 101),Z2841⟩,⟨⟨Z453,Z4124,Z453,Z453⟩,Z1220,(R (R u107 Z2221 107) u123 123),(R Z3263 u123 123)⟩,⟨Z659,(R u94 Z1531 94),Z2411,Z3666⟩,⟨(R u65 Z840 65),Z1751,Z2679,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,Z884,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2748⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4067,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1098 u30 30) u150 150),Z2050,Z2909⟩,⟨⟨Z483,(R Z4157 u63 63),Z483,Z483⟩,(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R u101 Z2313 101),Z3327⟩,⟨(R u71 Z742 71),Z1555,Z2484,Z3896⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3993,(R u65 Z70 65),(R u65 Z70 65)⟩,Z908,(R u37 Z1885 37),Z2776⟩,⟨⟨(R u7 Z344 7),Z4089,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),Z2117,(R u121 Z3144 121)⟩,⟨(R u107 (R u91 Z538 91) 107),(R u91 Z1384 91),Z2345,Z3415⟩,⟨Z775,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3915⟩⟩,⟨⟨⟨Z159,(R Z4012 u51 51),Z159,Z159⟩,Z970,(R u37 Z1909 37),Z2798⟩,⟨⟨(R u65 Z424 65),(R Z4109 u51 51),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1197,(R u107 Z2197 107),Z3240⟩,⟨Z598,(R Z1446 u124 124),Z2372,Z3610⟩,⟨Z799,(R u101 (R u65 Z1703 65) 101),Z2632,(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z189,Z4032,Z189,Z189⟩,Z1022,(R u37 (R u7 Z1974 7) 37),Z2858⟩,⟨⟨Z459,(R Z4130 u63 63),Z459,Z459⟩,Z1225,(R u107 Z2253 107),Z3298⟩,⟨(R u94 Z681 94),(R u94 Z1535 94),(R u107 Z2420 107),Z3690⟩,⟨(R u65 Z853 65),Z1755,Z2686,(R Z3955 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3979 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,Z892,Z1848,Z2757⟩,⟨⟨(R u71 Z322 71),Z4072,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1117 94),Z2054,(R u121 Z2940 121)⟩,⟨⟨Z487,Z4163,Z487,Z487⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2325,Z3353⟩,⟨(R u71 Z749 71),(R u91 Z1584 91),(R u121 Z2516 121),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3998 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z913,(R u101 Z1891 101),Z2783⟩,⟨⟨(R u71 Z366 71),(R Z4093 u51 51),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1175 71),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R u91 Z1392 91) u123 123),Z2353,Z3446⟩,⟨Z780,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2580,Z3921⟩⟩,⟨⟨⟨Z163,Z4018,Z163,Z163⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 Z1913 37),Z2804⟩,⟨⟨Z440,Z4114,Z440,Z440⟩,Z1202,(R u107 Z2203 107),Z3251⟩,⟨(R Z621 u5 5),(R (R (R (R Z1472 u25 25) u30 30) u61 61) u157 157),Z2377,Z3633⟩,⟨Z803,Z1727,(R Z2641 u123 123),Z3941⟩⟩,⟨⟨⟨Z267,Z4052,Z267,Z267⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z467,(R Z4135 u51 51),Z467,Z467⟩,Z1229,Z2260,Z3305⟩,⟨Z705,(R u94 Z1539 94),Z2450,Z3756⟩,⟨Z865,Z1760,(R Z2699 u124 124),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,Z875,(R u107 Z1799 107),(R u101 Z2729 101)⟩,⟨⟨(R Z298 u69 69),Z4059,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1075 u69 69),Z2029,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z476,(R Z4148 u51 51),Z476,Z476⟩,(R u121 Z1270 121),Z2276,Z3317⟩,⟨(R u7 Z719 7),(R u94 Z1544 94),Z2462,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3985,(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,Z1869,Z2766⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4078 u63 63),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1143 7),Z2060,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u91 Z522 91),(R Z1338 u122 122),Z2335,Z3382⟩,⟨Z764,(R u91 Z1592 91),(R u121 Z2532 121),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4004,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u91 Z945 91),(R u101 Z1899 101),Z2791⟩,⟨⟨Z386,Z4100,Z386,Z386⟩,Z1187,Z2152,(R u94 Z3188 94)⟩,⟨Z575,(R u91 Z1425 91),Z2362,Z3491⟩,⟨Z790,(R u94 Z1648 94),(R Z2592 u122 122),Z3928⟩⟩,⟨⟨⟨Z182,Z4023,Z182,Z182⟩,Z1003,(R u101 Z1936 101),Z2834⟩,⟨⟨Z450,Z4121,Z450,Z450⟩,Z1215,(R (R u107 Z2217 107) u123 123),(R Z3259 u123 123)⟩,⟨(R Z649 u69 69),Z1499,Z2382,Z3661⟩,⟨Z810,Z1737,Z2674,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,Z879,(R (R Z1841 u52 52) u164 164),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z311 7),(R Z4064 u63 63),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1092,Z2035,Z2906⟩,⟨⟨Z480,(R Z4153 u51 51),Z480,Z480⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2304 101),Z3322⟩,⟨(R u71 Z736 71),(R u94 Z1550 94),Z2480,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,Z905,(R u37 Z1876 37),Z2770⟩,⟨⟨(R u7 Z341 7),Z4084,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R u121 (R u107 Z2102 107) 121),(R u121 Z3138 121)⟩,⟨(R u107 (R u91 Z529 91) 107),(R u91 Z1375 91),Z2342,Z3388⟩,⟨Z771,Z1606,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3912⟩⟩,⟨⟨⟨Z155,Z4008,Z155,Z155⟩,(R u91 Z958 91),(R u37 Z1906 37),Z2795⟩,⟨⟨(R (R (R Z410 u25 25) u41 41) u137 137),Z4105,(R (R (R Z410 u25 25) u41 41) u137 137),(R (R (R Z410 u25 25) u41 41) u137 137)⟩,Z1194,(R Z2167 u122 122),(R u94 Z3204 94)⟩,⟨Z595,Z1432,Z2369,Z3506⟩,⟨Z796,(R u37 (R u1 Z1672 1) 37),Z2624,Z3932⟩⟩,⟨⟨⟨Z186,Z4028,Z186,Z186⟩,Z1019,(R u37 (R u7 Z1962 7) 37),Z2843⟩,⟨⟨Z454,Z4125,Z454,Z454⟩,Z1221,(R (R u107 Z2222 107) u123 123),Z3292⟩,⟨(R (R Z675 u30 30) u142 142),(R u94 Z1532 94),(R u107 Z2414 107),Z3668⟩,⟨(R u65 Z845 65),Z1752,Z2680,Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3975 u51 51),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z887,Z1845,Z2753⟩,⟨⟨(R u71 Z319 71),Z4068,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1100 u30 30) u150 150),Z2051,Z2910⟩,⟨⟨Z484,(R Z4158 u51 51),Z484,Z484⟩,(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),(R u101 Z2317 101),Z3328⟩,⟨(R u71 Z745 71),Z1556,Z2485,Z3897⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3994 u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,Z909,(R u37 (R Z1888 u5 5) 37),Z2778⟩,⟨⟨(R u71 Z361 71),Z4090,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1171 71),Z2135,(R u121 Z3150 121)⟩,⟨Z546,(R (R u91 Z1389 91) u123 123),Z2346,Z3424⟩,⟨Z776,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2573,Z3916⟩⟩,⟨⟨⟨Z160,Z4013,Z160,Z160⟩,Z982,(R u37 Z1910 37),Z2799⟩,⟨⟨(R u65 Z430 65),Z4110,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1199,(R u107 Z2198 107),Z3241⟩,⟨Z599,Z1447,Z2373,Z3611⟩,⟨Z800,(R u101 (R u65 Z1704 65) 101),Z2633,(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z190,(R Z4033 u63 63),Z190,Z190⟩,Z1023,(R u101 (R u71 Z1988 71) 101),Z2859⟩,⟨⟨Z460,(R Z4131 u63 63),Z460,Z460⟩,Z1226,(R u107 Z2254 107),Z3299⟩,⟨(R u94 Z690 94),(R u94 Z1536 94),(R u107 Z2427 107),Z3691⟩,⟨(R u65 Z854 65),Z1756,Z2689,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3980,(R u1 Z40 1),(R u1 Z40 1)⟩,Z894,Z1865,Z2758⟩,⟨⟨(R u71 Z327 71),Z4073,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1125,Z2055,(R u121 Z2941 121)⟩,⟨⟨Z488,(R Z4164 u63 63),Z488,Z488⟩,(R u94 Z1319 94),Z2329,Z3359⟩,⟨(R u71 Z751 71),(R u91 Z1585 91),(R u121 Z2519 121),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3999,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z915,(R u101 Z1892 101),Z2784⟩,⟨⟨(R u71 Z367 71),(R Z4094 u51 51),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1177,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R u91 Z1393 91) u123 123),Z2356,Z3469⟩,⟨Z782,(R u94 Z1633 94),Z2586,Z3922⟩⟩,⟨⟨⟨Z164,Z4019,Z164,Z164⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z1915 37),Z2806⟩,⟨⟨Z441,Z4115,Z441,Z441⟩,Z1205,(R u107 Z2205 107),Z3252⟩,⟨Z626,(R (R (R Z1473 u25 25) u61 61) u157 157),Z2378,Z3635⟩,⟨Z804,Z1728,(R Z2642 u123 123),Z3942⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4054,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1056,Z2011,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z469,Z4136,Z469,Z469⟩,Z1231,Z2262,Z3306⟩,⟨(R u7 Z707 7),(R u94 Z1540 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩,⟨Z866,Z1761,Z2700,Z3961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
