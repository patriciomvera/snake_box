import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1736711) (lf 286725) (lf 286725)) (lf 106113677861009) (lf 139101174472877) (lf 1062975421309026468)) (node (node (lf 112710479093893) (lf 136350717116456) (lf 112710479093893) (lf 112710479093893)) (lf 6715398561535624495238) (lf 1728707) (lf 8121147479)) (node (node (lf 117108525703317) (lf 123158187999296) (lf 117108525703317) (lf 117108525703317)) (lf 16040452267) (lf 6510223437) (lf 3424537)) (node (lf 120409073885339) (lf 11437512784544503578662) (lf 6241869851) (lf 3539287))) (node (node (node (lf 872488965) (lf 94568200896536) (lf 872488965) (lf 872488965)) (lf 15235063971) (lf 35738356211743) (lf 991333)) (node (node (lf 927837191354318982) (lf 136350985551916) (lf 927837191354318982) (lf 927837191354318982)) (lf 828759099802173604) (lf 15503909063) (lf 8255266875)) (node (node (lf 47832447000599) (lf 16644595832) (lf 47832447000599) (lf 47832447000599)) (lf 91880723694654925561987088) (lf 14698569875) (lf 3522857)) (node (lf 121506840682651) (lf 101717107974297) (lf 123709890978005) (lf 3244399))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 95119098552483) (lf 140200551866527) (lf 8389500973)) (node (node (lf 14027202705) (lf 17047126068) (lf 14027202705) (lf 14027202705)) (lf 102266259726498) (lf 630851) (lf 2089150)) (node (node (lf 48930482233367) (lf 15034122336) (lf 48930482233367) (lf 48930482233367)) (lf 3959873587) (lf 118761685926086) (lf 3359031)) (node (lf 10805829783) (lf 136902151184537) (lf 9298167940976811278492) (lf 3539321))) (node (node (node (lf 11342520453) (lf 138548935098396) (lf 11342520453) (lf 11342520453)) (lf 6641602578041397330052) (lf 106115557171377) (lf 892977)) (node (node (lf 1220629) (lf 12482797626) (lf 1220629) (lf 1220629)) (lf 8707709974640019669132) (lf 6241755149) (lf 3211529)) (node (node (lf 7969822190145161576596) (lf 17047486560) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387137825643986964) (lf 16711885015) (lf 3506497)) (node (lf 53328528744465) (lf 846779546229620890) (lf 123709823778976) (lf 11275395112)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033171975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7084274890716363292816) (lf 139100905971869) (lf 1892455)) (node (node (lf 385041) (lf 100067101294636) (lf 385041) (lf 385041)) (lf 26940786663461) (lf 14295867589) (lf 7986667575)) (node (node (lf 99516339626117) (lf 138551351017536) (lf 99516339626117) (lf 99516339626117)) (lf 1450033) (lf 14027432081) (lf 3244315)) (node (lf 981871590655615122) (lf 93696104730988573316399126) (lf 14832853147) (lf 3277151))) (node (node (node (lf 4630618117) (lf 105563317338136) (lf 4630618117) (lf 4630618117)) (lf 29139809902627) (lf 106115691405495) (lf 7315742763)) (node (node (lf 3288473609) (lf 102266661453876) (lf 3288473609) (lf 3288473609)) (lf 828759099802157192) (lf 13356277897) (lf 208915598884972)) (node (node (lf 100615985504407) (lf 1736783) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 117112149942421) (lf 3326251)) (node (lf 6936696433977169445004) (lf 136902151184567) (lf 121510733455517) (lf 3457393))) (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (lf 125905692565667) (lf 1581121) (lf 139104127590605)) (node (node (lf 1812111379) (lf 13087719478) (lf 1812111379) (lf 1812111379)) (lf 26941055082509) (lf 876611) (lf 3195139)) (node (node (lf 10330573015638421454868) (lf 16913170556) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12148170915) (lf 118211594469526) (lf 3522871)) (node (lf 12819095703) (lf 9150449853405433495704) (lf 12913148743045081579550) (lf 3391869))) (node (node (node (lf 11342651529) (lf 100066832859176) (lf 11342651529) (lf 11342651529)) (lf 30239724216359) (lf 869299194305118384) (lf 1007735)) (node (node (lf 29139004497941) (lf 14228602938) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 15906513101) (lf 3244301)) (node (node (lf 1269787) (lf 17047519332) (lf 1269787) (lf 1269787)) (lf 103915996995733) (lf 136904298930389) (lf 3227975)) (node (lf 88521357631641) (lf 106115557187741) (lf 7181475939) (lf 12080701492)))) (node (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 9298023808194401632412) (lf 130857387704486)) (node (node (lf 9961593105864873607174) (lf 13087637548) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10920688686960707141640) (lf 15369543813) (lf 2039992)) (node (node (lf 6641530511650192507012) (lf 1736899) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362477615) (lf 6107619411) (lf 3522845)) (node (lf 51129505521691) (lf 105015642742935) (lf 68725987057755) (lf 3408225))) (node (node (node (lf 13221568645) (lf 14228324376) (lf 13221568645) (lf 13221568645)) (lf 29140078370853) (lf 106115691372719) (lf 8389501035)) (node (node (lf 9731940489) (lf 12080242740) (lf 9731940489) (lf 9731940489)) (lf 58827831877675) (lf 14564237449) (lf 139104127525053)) (node (node (lf 118209782210711) (lf 15301640271) (lf 118209782210711) (lf 118209782210711)) (lf 797232803100295312) (lf 972894631594852500) (lf 3522861)) (node (lf 8117414155484147122316) (lf 106115288703145) (lf 123709890928797) (lf 3424627))) (node (node (node (lf 1630343) (lf 10469629980) (lf 1630343) (lf 1630343)) (lf 125905692598437) (lf 175926223028256) (lf 138554371768524)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 11068532857727317475340) (lf 1794243) (lf 3326211)) (node (node (lf 88520954929301) (lf 126458199326806) (lf 88520954929301) (lf 88520954929301)) (lf 12282388627) (lf 66526426882073) (lf 3522875)) (node (lf 53328528793625) (lf 11585104751532957909018) (lf 53332555735073) (lf 3506557))) (node (node (node (lf 42334217707533) (lf 13087604776) (lf 42334217707533) (lf 42334217707533)) (lf 100616656707747) (lf 869298094524989600) (lf 1007667)) (node (node (lf 86321931657363) (lf 126456320278586) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 663631) (lf 3244303)) (node (node (lf 50031738707987) (lf 138555109113976) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 136903762026649) (lf 3293515)) (node (lf 123705863954585) (lf 139100906021045) (lf 1876069) (lf 12483354682)))) (node (node (node (node (lf 1597587) (lf 16912539772) (lf 1597587) (lf 1597587)) (lf 2886000675) (lf 35738356244535) (lf 8121016421)) (node (node (lf 1302663) (lf 117659287601196) (lf 1302663) (lf 1302663)) (lf 97318121824393) (lf 125908377182341) (lf 16711876792)) (node (node (lf 30238247673875) (lf 15033983072) (lf 30238247673875) (lf 30238247673875)) (lf 4362477613) (lf 14698586323) (lf 3227941)) (node (lf 10478164982626875768844) (lf 855785096552431766) (lf 53332555702301) (lf 3391845))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 55528894341157) (lf 140200686117023) (lf 8389501029)) (node (node (lf 11879456905) (lf 123157382692916) (lf 11879456905) (lf 11879456905)) (lf 102816082665643) (lf 118760544960648) (lf 139104060407996)) (node (node (lf 7896026205551422750854) (lf 16913129596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691421747) (lf 103367511432038939215151174) (lf 3424565)) (node (lf 2080595991) (lf 136901614280873) (lf 139103053717709) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 123155772080156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 99517413499013) (lf 106115691421881) (lf 13503516619794991923246)) (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (lf 95119232770189) (lf 7315529805) (lf 3482023)) (node (node (lf 88520954912905) (lf 125359358771296) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 136903762043093) (lf 3375425)) (node (lf 35736342732817) (lf 105015911211163) (lf 12986944728738332016672) (lf 10201653272))) (node (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 127005875314855) (lf 680003) (lf 1859763)) (node (node (lf 117108525670547) (lf 12885549120) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 1712335) (lf 3178773)) (node (lf 102815008792731) (lf 846776247694688404) (lf 16711884953) (lf 3359063)) (node (lf 123705863938201) (lf 106115557138605) (lf 125909316706469) (lf 1105987))))) (node (node (node (node (node (lf 548869) (lf 1736839) (lf 548869) (lf 548869)) (lf 123705863905425) (lf 139101174472861) (lf 125909249589412)) (node (node (lf 112711552966797) (lf 138549740404776) (lf 112711552966797) (lf 112711552966797)) (lf 8486285992611741450374) (lf 1859779) (lf 8121147447)) (node (node (lf 99516071190661) (lf 125357211287616) (lf 99516071190661) (lf 99516071190661)) (lf 12819226791) (lf 6510223377) (lf 3490073)) (node (lf 102815008776339) (lf 11437512784544503578646) (lf 6376087579) (lf 3277149))) (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (lf 11476983971) (lf 34638576148527) (lf 827433)) (node (node (lf 1187857) (lf 138550008840236) (lf 1187857) (lf 1187857)) (lf 792726454291169416) (lf 8486466157489704943750) (lf 8255135803)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (lf 97318524526761) (lf 8043744303020015894674) (lf 3195179)) (node (lf 103914386186381) (lf 136901614297269) (lf 139103322218715) (lf 3285391))) (node (node (node (lf 73735) (lf 94568469331996) (lf 73735) (lf 73735)) (lf 99517145063587) (lf 140200551833775) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 745549) (lf 17114710206)) (node (node (lf 48930482233365) (lf 15302557796) (lf 48930482233365) (lf 48930482233365)) (lf 3691405331) (lf 118761685926038) (lf 3408183)) (node (lf 12819112095) (lf 136901614182553) (lf 53332690034775) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 17046929436) (lf 92919001391241) (lf 92919001391241)) (lf 8412490009117514285188) (lf 106115557171361) (lf 7315529777)) (node (node (lf 29138736029715) (lf 13087752250) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488437388) (lf 7315496973) (lf 3227913)) (node (node (lf 7969822186296669536392) (lf 126459138850916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 169328347742228) (lf 14564384921) (lf 3522881)) (node (lf 53330676293657) (lf 855786745484361882) (lf 123709555343520) (lf 11543085063)))) (node (node (node (node (lf 1106053) (lf 15033491552) (lf 1106053) (lf 1106053)) (lf 8265006124671624773784) (lf 139100905906333) (lf 7449927719)) (node (node (lf 647185) (lf 102266124582956) (lf 647185) (lf 647185)) (lf 2751782949) (lf 15369609413) (lf 2039929)) (node (node (lf 117108525670533) (lf 17047224384) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622125) (lf 15101206673) (lf 3277083)) (node (lf 981886983952629915) (lf 105015777091751) (lf 14698569883) (lf 3318163))) (node (node (node (lf 2483200005) (lf 10201096216) (lf 2483200005) (lf 2483200005)) (lf 29140078338083) (lf 106115691405487) (lf 109412288176133265261609002)) (node (node (lf 3288604689) (lf 105565196386356) (lf 3288604689) (lf 3288604689)) (lf 1400875) (lf 14564335815) (lf 208915598884956)) (node (node (lf 118209782161559) (lf 1736911) (lf 118209782161559) (lf 118209782161559)) (lf 97318390276241) (lf 121510599237781) (lf 3391789)) (node (lf 8117288054694580748428) (lf 101717107875993) (lf 139103053766813) (lf 3482023))) (node (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (lf 125906229436579) (lf 35738356162593) (lf 139104127590573)) (node (node (lf 5570207763) (lf 12214460470) (lf 5570207763) (lf 5570207763)) (lf 11068262641749675245580) (lf 12175328519692063703106) (lf 3227907)) (node (node (lf 10330573011789929414664) (lf 2080980) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12148170899) (lf 1777753) (lf 3359035)) (node (lf 1318945) (lf 1531963) (lf 1843297) (lf 3416479))) (node (node (node (lf 6198790635083801870468) (lf 102265856147496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56628540153895) (lf 869299194305118368) (lf 974899)) (node (node (lf 29138736029701) (lf 117660227125306) (lf 29138736029701) (lf 29138736029701)) (lf 3154468903) (lf 14832738501) (lf 3326221)) (node (node (lf 32437673631771) (lf 136354877866086) (lf 32437673631771) (lf 32437673631771)) (lf 99517816152213) (lf 123709622493337) (lf 3195211)) (node (lf 106113677910173) (lf 139101174472891) (lf 15504023779) (lf 12214255623)))) (node (node (node (node (lf 1204359) (lf 16643981319) (lf 1204359) (lf 1204359)) (lf 2617548835) (lf 9298010295745849426076) (lf 127008761233574)) (node (node (lf 1187975) (lf 11543371820) (lf 1187975) (lf 1187975)) (lf 97318121824421) (lf 125908377247941) (lf 16711876792)) (node (node (lf 7822122132367603810436) (lf 14362001475) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605737) (lf 5839151123) (lf 3178785)) (node (lf 15944730714125) (lf 855785096552530086) (lf 53332555816989) (lf 3440993))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (lf 29139809902597) (lf 106115691372703) (lf 68726792478821)) (node (node (lf 10805715085) (lf 13893009460) (lf 10805715085) (lf 10805715085)) (lf 10994736874783114616866) (lf 118761216065732) (lf 16980476124)) (node (node (lf 6715326495144419672198) (lf 16643981391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 864788446912544912) (lf 990909030104334484) (lf 3178801)) (node (lf 8117414157133615890572) (lf 106115288703129) (lf 139103322218701) (lf 3252619))) (node (node (node (lf 1122313) (lf 13892812828) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 1441187619047604256) (lf 130307430383788)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (lf 11068532859376786243596) (lf 119860593524930) (lf 3350935)) (node (node (lf 88520954929289) (lf 136353804124246) (lf 88520954929289) (lf 88520954929289)) (lf 12550824099) (lf 66526963769369) (lf 3277119)) (node (lf 53330676293663) (lf 11585104751532957843482) (lf 53332287299617) (lf 3539325))) (node (node (node (lf 24740957888517) (lf 11274936360) (lf 24740957888517) (lf 24740957888517)) (lf 127004935774371) (lf 1597507) (lf 679987)) (node (node (lf 99516071190675) (lf 136351925076026) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 647239) (lf 3260687)) (node (node (lf 10404368998033204142098) (lf 17047683192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571364) (lf 16711950553) (lf 3342667)) (node (lf 123708011454623) (lf 103916399599773) (lf 59930162520101) (lf 12886007872)))) (node (node (node (node (lf 1597603) (lf 2080903) (lf 1597603) (lf 1597603)) (lf 11208532131) (lf 35738356244527) (lf 991335)) (node (node (lf 1433735) (lf 123156845821996) (lf 1433735) (lf 1433735)) (lf 101716705222821) (lf 8412670172895966150788) (lf 8389615723)) (node (node (lf 47830433718291) (lf 15301640259) (lf 47830433718291) (lf 47830433718291)) (lf 35737416572945) (lf 14295916691) (lf 3211559)) (node (lf 88521223397525) (lf 855784546461073558) (lf 68725987057693) (lf 3424613))) (node (node (node (lf 13221666949) (lf 136349643374616) (lf 13221666949) (lf 13221666949)) (lf 55528357404677) (lf 105015911309487) (lf 7315693645)) (node (node (lf 14026940553) (lf 125356405981236) (lf 14026940553) (lf 14026940553)) (lf 102815948431523) (lf 118761216065672) (lf 139104060407996)) (node (node (lf 1253401) (lf 2080847) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 103367511432038939215151126) (lf 3473717)) (node (lf 4228112407) (lf 136901614280857) (lf 121510330736797) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 125354795368476) (lf 92918464454789) (lf 92918464454789)) (lf 125906229502117) (lf 106115691389105) (lf 140203773452463)) (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (lf 130304812916909) (lf 5436448781) (lf 3547567)) (node (node (lf 119309428072601) (lf 126458870415456) (lf 119309428072601) (lf 119309428072601)) (lf 169328347856932) (lf 119311441764505) (lf 3408193)) (node (lf 53328528777233) (lf 855787295844221098) (lf 12986944727638820388896) (lf 10469212167))) (node (node (node (lf 112710479126669) (lf 123156577386536) (lf 112710479126669) (lf 112710479126669)) (lf 127005338427555) (lf 811075) (lf 1728691)) (node (node (lf 117110136283283) (lf 13893107776) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 1695943) (lf 3227925)) (node (lf 120407194837147) (lf 846777897163456660) (lf 9150593986187843240088) (lf 3408215)) (node (lf 106113677893777) (lf 106115557138589) (lf 130307497435301) (lf 1597575))))) (node (node (node (node (node (lf 286739) (lf 14362001415) (lf 286739) (lf 286739)) (lf 123708011454617) (lf 103915996946589) (lf 1062975421309026468)) (node (node (lf 918828891648401540) (lf 17047027752) (lf 918828891648401540) (lf 918828891648401540)) (lf 8486322024707362447494) (lf 1613893) (lf 7986798679)) (node (node (lf 117108257235077) (lf 126456722931776) (lf 117108257235077) (lf 117108257235077)) (lf 16040452263) (lf 12396644407632502292496) (lf 3522841)) (node (lf 120409073868947) (lf 11437512780695877238806) (lf 6107586587) (lf 3342685))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (lf 8338730055520019054755) (lf 11732417495893935505438) (lf 8120999977)) (node (node (lf 1140957193) (lf 17047060524) (lf 1140957193) (lf 1140957193)) (lf 828755251310133384) (lf 14027382981) (lf 2072701)) (node (node (lf 100615582834835) (lf 16913031292) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783085) (lf 119311307530437) (lf 3244331)) (node (lf 103914654638229) (lf 106115288719529) (lf 123709890977949) (lf 3408241))) (node (node (node (lf 188423) (lf 98966515908636) (lf 188423) (lf 188423)) (lf 125905424130211) (lf 140200551833759) (lf 68726792429613)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 59926672416811) (lf 745551) (lf 17114710206)) (node (node (lf 48929945329673) (lf 15436775526) (lf 48929945329673) (lf 48929945329673)) (lf 12282405043) (lf 972895731106496662) (lf 3424567)) (node (lf 10671579287) (lf 7084382990303170461848) (lf 53332690001951) (lf 3219847))) (node (node (node (lf 10268844169) (lf 94569274638376) (lf 10268844169) (lf 10268844169)) (lf 8412526040113556504708) (lf 106115557105825) (lf 663601)) (node (node (lf 29139004465171) (lf 12482895930) (lf 29139004465171) (lf 29139004465171)) (lf 3288719403) (lf 14027432133) (lf 3178765)) (node (node (lf 7969822190145161576584) (lf 136354743648356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973740181) (lf 136903762043033) (lf 3547567)) (node (lf 53330676293649) (lf 106115557187765) (lf 1013430876934635680) (lf 11543830572)))) (node (node (node (node (lf 1204357) (lf 15301640199) (lf 1204357) (lf 1204357)) (lf 8265006124671624741008) (lf 7084401006900703232156) (lf 131407143297191)) (node (node (lf 647199) (lf 105564659515436) (lf 647199) (lf 647199)) (lf 3288670247) (lf 15369674949) (lf 206716307161176)) (node (node (lf 117110136348821) (lf 1597519) (lf 117110136348821) (lf 117110136348821)) (lf 3288719405) (lf 1008921229322190992) (lf 3326235)) (node (lf 981886983952621714) (lf 105015642841255) (lf 120960977617050) (lf 3342687))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 55528357404707) (lf 106115691405471) (lf 1941613)) (node (node (lf 5436219409) (lf 12080144436) (lf 5436219409) (lf 5436219409)) (lf 32438747504683) (lf 14564253833) (lf 1711436586065690716)) (node (node (lf 100615985488019) (lf 14362001487) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766673) (lf 990910679573217476) (lf 3440941)) (node (lf 8117414157133615939732) (lf 136901614297257) (lf 123709890928845) (lf 3359091))) (node (node (node (lf 1237127) (lf 10469531676) (lf 1237127) (lf 1237127)) (lf 99517413531813) (lf 1441187619047604256) (lf 130307497500845)) (node (node (lf 1812127763) (lf 13893025846) (lf 1812127763) (lf 1812127763)) (lf 11068532859376786292772) (lf 1679555) (lf 3252619)) (node (node (lf 10330573015638421454856) (lf 123159664394326) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12550856883) (lf 66526963769431) (lf 3391803)) (node (lf 35736342749213) (lf 11584834533905444192282) (lf 53332689952801) (lf 3441021))) (node (node (node (lf 1155085) (lf 105564391079976) (lf 1155085) (lf 1155085)) (lf 88859811084653856798556166) (lf 869299194305052832) (lf 1007715)) (node (node (lf 29139004465157) (lf 123157785346106) (lf 29139004465157) (lf 29139004465157)) (lf 4228243499) (lf 15906480325) (lf 3162383)) (node (node (lf 32437539397651) (lf 138553901154406) (lf 32437539397651) (lf 32437539397651)) (lf 103916265447589) (lf 16711885013) (lf 3244363)) (node (lf 123705863954589) (lf 103916399665325) (lf 15369789603) (lf 12214919222)))) (node (node (node (node (lf 1335431) (lf 16644104312) (lf 1335431) (lf 1335431)) (lf 2885984291) (lf 9298023808193998979228) (lf 130857387475110)) (node (node (lf 1302673) (lf 13892943916) (lf 1302673) (lf 1302673)) (lf 101716168335525) (lf 117111747289221) (lf 16711876792)) (node (node (lf 7822230220957683957892) (lf 14362894422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288703017) (lf 12470404365078690807826) (lf 3178789)) (node (lf 10478164982626875818004) (lf 855785096552530070) (lf 68725718605853) (lf 3490145))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (lf 55528894308389) (lf 140200686117047) (lf 59930565189677)) (node (node (lf 11879456909) (lf 14228553780) (lf 11879456909) (lf 11879456909)) (lf 10994736881380318601250) (lf 972891882010476680) (lf 16980476092)) (node (node (lf 7895918115861830975622) (lf 16644694136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 864788446912512144) (lf 990910679573102740) (lf 3375413)) (node (lf 2214846491) (lf 136902151184565) (lf 123709890863261) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 14228357148) (lf 22541666230281) (lf 22541666230281)) (lf 125906229469349) (lf 1441187619047604256) (lf 138554371571884)) (node (node (lf 14161191059) (lf 125356540198966) (lf 14161191059) (lf 14161191059)) (lf 97318390292645) (lf 1679437) (lf 3416479)) (node (node (lf 119307817394327) (lf 138552827412566) (lf 119307817394327) (lf 119307817394327)) (lf 12550824083) (lf 123709622509781) (lf 3326271)) (node (lf 35736342732825) (lf 11585104749883086422042) (lf 12986944728738600517712) (lf 3383707))) (node (node (node (lf 9887797112474236461060) (lf 13892911144) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100617059377319) (lf 565315) (lf 13651140118577370775602)) (node (node (lf 117108257235091) (lf 138550948364346) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 778319) (lf 3326223)) (node (node (lf 10404369013426501148690) (lf 17047715964) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 846777897163571348) (lf 15101272217) (lf 3244369)) (node (lf 88521223381137) (lf 139100906021037) (lf 7315693605) (lf 548871)))) (node (node (node (node (lf 873787397950718084) (lf 85772107743256) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476967587) (lf 35738356244511) (lf 843817)) (node (node (lf 1433759) (lf 125355869110316) (lf 1433759) (lf 1433759)) (lf 101716168319113) (lf 1630279) (lf 8389615707)) (node (node (lf 30238650343447) (lf 15302418532) (lf 30238650343447) (lf 30238650343447)) (lf 4362477609) (lf 14698602707) (lf 3227943)) (node (lf 88521223397517) (lf 106115288719541) (lf 68725718491165) (lf 3457381))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 140200551866551) (lf 7315693613)) (node (node (lf 11879587985) (lf 136351522422836) (lf 11879587985) (lf 11879587985)) (lf 95669055742114) (lf 118761216049288) (lf 2089198)) (node (node (lf 18143619768341) (lf 2080975) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 103367511405016791359471638) (lf 3506485)) (node (lf 6375858207) (lf 106115288604825) (lf 139103053717661) (lf 3473785))) (node (node (node (lf 92919001325701) (lf 126454307012636) (lf 92919001325701) (lf 92919001325701)) (lf 125905692565637) (lf 106115691389089) (lf 131407076245678)) (node (node (lf 12013756563) (lf 17047142454) (lf 12013756563) (lf 12013756563)) (lf 6936768500368374268044) (lf 6241755205) (lf 3383707)) (node (node (lf 6789122479188201341064) (lf 136354475212896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 169328347856916) (lf 15101272279) (lf 3440961)) (node (lf 53330676293661) (lf 855787295844221082) (lf 123709823844560) (lf 10470088732))) (node (node (node (lf 112711552868493) (lf 125355600674856) (lf 112711552868493) (lf 112711552868493)) (lf 127005875298467) (lf 1614019) (lf 15168323762)) (node (node (lf 86321931657349) (lf 14228652096) (lf 86321931657349) (lf 86321931657349)) (lf 11745452199) (lf 1958095) (lf 3375385)) (node (lf 102814874558611) (lf 1499191) (lf 1794139) (lf 3473751)) (node (lf 123705863938193) (lf 139101174472885) (lf 129757741859012) (lf 1105999))))) (node (node (node (node (node (lf 548899) (lf 14362402902) (lf 548899) (lf 548899)) (lf 123708011454609) (lf 139100905971885) (lf 129757741613220)) (node (node (lf 918828892453707908) (lf 98967589650476) (lf 918828892453707908) (lf 918828892453707908)) (lf 1384489) (lf 1459208065340948484) (lf 7986798647)) (node (node (lf 117110136316053) (lf 136352327729216) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 15101206733) (lf 3195163)) (node (lf 837756402579759250) (lf 11437512784544503480342) (lf 14832853203) (lf 3211615))) (node (node (node (lf 2483134469) (lf 102264782405656) (lf 2483134469) (lf 2483134469)) (lf 1351717) (lf 11732412989545260630046) (lf 991273)) (node (node (lf 2214731789) (lf 100067638165556) (lf 2214731789) (lf 2214731789)) (lf 828759099802173576) (lf 14564253893) (lf 1711436586065690716)) (node (node (lf 118207768879251) (lf 2080963) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 119311307530389) (lf 3309867)) (node (lf 121508719763613) (lf 106115288719513) (lf 139103053766869) (lf 3441009))) (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (lf 99517413499043) (lf 7084410014100092207262) (lf 68726792233005)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 59926403964965) (lf 876623) (lf 3162371)) (node (node (lf 10330320810210796666888) (lf 16644735096) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550840499) (lf 118761685827734) (lf 3506487)) (node (lf 12819095707) (lf 9150418326558640242840) (lf 12913153249393756454942) (lf 3375485))) (node (node (node (lf 11342585993) (lf 98967321215016) (lf 11342585993) (lf 11342585993)) (lf 1368103) (lf 7121298999747529801888) (lf 1657385143260282928)) (node (node (lf 15944596496389) (lf 13893058618) (lf 15944596496389) (lf 15944596496389)) (lf 3288719399) (lf 14832771277) (lf 3195149)) (node (node (lf 7969822190145161560200) (lf 138553766936676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996995749) (lf 15101272277) (lf 3227973)) (node (lf 87046200935750735069642768) (lf 106115557187757) (lf 1859683) (lf 12080021511)))) (node (node (node (node (lf 1335429) (lf 15301927012) (lf 1335429) (lf 1335429)) (lf 8265006124671490523280) (lf 9298023808194401697964) (lf 130857387704518)) (node (node (lf 647215) (lf 11543273516) (lf 647215) (lf 647215)) (lf 2751782921) (lf 14295801989) (lf 2040024)) (node (node (lf 117110136283269) (lf 1736771) (lf 117110136283269) (lf 117110136283269)) (lf 35737416622121) (lf 1728595) (lf 3391773)) (node (lf 1286173) (lf 105015642841239) (lf 1810525) (lf 3375457))) (node (node (node (lf 11074084997) (lf 10201194520) (lf 11074084997) (lf 11074084997)) (lf 55528894275619) (lf 140200686117051) (lf 7315742821)) (node (node (lf 82209907429036952849055752) (lf 13087703092) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 32438613270563) (lf 14564335813) (lf 208915598770268)) (node (node (lf 118209782145171) (lf 15033172047) (lf 118209782145171) (lf 118209782145171)) (lf 106114751733905) (lf 990910679573217428) (lf 3457325)) (node (lf 8117414157133615939724) (lf 136901614297241) (lf 139103322218709) (lf 3391859))) (node (node (node (lf 1368199) (lf 13087506460) (lf 1368199) (lf 1368199)) (lf 95119098552453) (lf 175926223028272) (lf 139104127393965)) (node (node (lf 10134659219) (lf 14228570166) (lf 10134659219) (lf 10134659219)) (lf 11068532859376786292748) (lf 1794253) (lf 3285391)) (node (node (lf 10330573015638421438472) (lf 125358687682646) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12282388643) (lf 53332287348761) (lf 3440955)) (node (lf 35736342749209) (lf 11585104751532957909034) (lf 53332555800609) (lf 3473789))) (node (node (node (lf 24740957921293) (lf 11274838056) (lf 24740957921293) (lf 24740957921293)) (lf 88859811120685952352403462) (lf 869299194036617376) (lf 1007699)) (node (node (lf 10182728842672787832836) (lf 125356808634426) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4228243495) (lf 15906611405) (lf 3211535)) (node (node (lf 50031738724379) (lf 17047535718) (lf 50031738724379) (lf 50031738724379)) (lf 101716973625493) (lf 14564368537) (lf 3260747)) (node (lf 106113677910169) (lf 103916399665309) (lf 15504007331) (lf 12482723847)))) (node (node (node (node (lf 1335443) (lf 16912449543) (lf 1335443) (lf 1335443)) (lf 6644080675) (lf 1564735) (lf 843877)) (node (node (lf 1433745) (lf 14228488236) (lf 1433745) (lf 1433745)) (lf 92919941079177) (lf 125907840311429) (lf 16711876792)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 35737416605713) (lf 14430150867) (lf 3195173)) (node (lf 10478164982626875817996) (lf 828762948696850582) (lf 68725987057741) (lf 3514795))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 29140078338053) (lf 140200686117039) (lf 68726792478765)) (node (node (lf 10805715081) (lf 117659824472116) (lf 10805715081) (lf 10805715081)) (lf 96218878664867) (lf 114362498449544) (lf 16980345020)) (node (node (lf 7896026205551489900678) (lf 16912449615) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1466419) (lf 1761367) (lf 3391797)) (node (lf 4228128799) (lf 101716973658265) (lf 139103322218653) (lf 3408249))) (node (node (node (lf 9739988966106397196292) (lf 117658213859356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125905424130181) (lf 175926222913568) (lf 1957999)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 103915728511147) (lf 6241787981) (lf 3449251)) (node (node (lf 119307280507017) (lf 17047404630) (lf 119307280507017) (lf 119307280507017)) (lf 6863008549520194945170) (lf 14564384981) (lf 3350935)) (node (lf 53328528777241) (lf 105016045559963) (lf 12986944728738600517664) (lf 10200743943))) (node (node (node (lf 9887797121270329483268) (lf 14228455464) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005338443943) (lf 581699) (lf 1859795)) (node (node (lf 99516339626131) (lf 13087801408) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 909391) (lf 3457297)) (node (lf 87421711769747) (lf 828761849185206420) (lf 136904298930329) (lf 3227987)) (node (lf 106113677893785) (lf 139100906021021) (lf 13134568224772871192612) (lf 1597447)))) (node (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 12013838499) (lf 35738356211759) (lf 8121016361)) (node (node (lf 1695903) (lf 126455380754476) (lf 1695903) (lf 1695903)) (lf 6789194545579406164104) (lf 12027664488512300269574) (lf 8389615675)) (node (node (lf 47830836387863) (lf 16643981379) (lf 47830836387863) (lf 47830836387863)) (lf 4362477585) (lf 14430134419) (lf 3457321)) (node (lf 103914654638235) (lf 101717107974313) (lf 12839366271999406604316) (lf 3359083))) (node (node (node (lf 7231862348606289805445) (lf 17046896664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 140200551866543) (lf 8389501005)) (node (node (lf 14027071633) (lf 138550545711156) (lf 14027071633) (lf 14027071633)) (lf 102266259734699) (lf 647245) (lf 17114710206)) (node (node (lf 48929945346069) (lf 14363033686) (lf 48929945346069) (lf 48929945346069)) (lf 3557187603) (lf 103367511432038939215052822) (lf 3522869)) (node (lf 10805829787) (lf 136902151184553) (lf 139103053652125) (lf 3506553))) (node (node (node (lf 10268778629) (lf 136349911810076) (lf 10268778629) (lf 10268778629)) (lf 125906229436549) (lf 106115691323553) (lf 139654017433774)) (node (node (lf 7748434236364146507923) (lf 105565599039546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488486564) (lf 7315628109) (lf 3178761)) (node (node (lf 7969714099905612644488) (lf 138553498501216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387137825643986964) (lf 136904298930391) (lf 3473729)) (node (lf 35736342700049) (lf 855787295844155546) (lf 123709823844512) (lf 11274616839))) (node (node (node (lf 95118293049477) (lf 126455112319016) (lf 95118293049477) (lf 95118293049477)) (lf 127005875364007) (lf 1630403) (lf 8121147495)) (node (node (lf 99516339658901) (lf 117660629778496) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 1712209) (lf 3408153)) (node (lf 120407060603027) (lf 11437260579116744491030) (lf 6376104027) (lf 3490135)) (node (lf 123708011454621) (lf 106115557073053) (lf 129757741858980) (lf 1695879))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10644bbc319089d 0x188430d896292f3 0x25f6246852c92f7 0x25fe2a685531065) (w 0x164e2c985c30bad 0x166628085990bb5 0x108429d86730705 0x14f24c0c1230b8a)) (q (w 0x260e34481210a9e 0x28234ac3b90d29 0x1cca4c2c1fd03da 0x1cda399c6ed0f86) (w 0x26263db89878f96 0x262e3e487cb0f6d 0x1ce24c6c69f0d51 0xff435a498f8dae))) (q (q (w 0x264e2d786b29323 0x132c36587b30ed9 0x10f420649958012 0x45c1c14997886a) (w 0x16e426949998a92 0x1b6c3b1499b8b4e 0x267e19c835c933b 0x1e724d0c33b06b5)) (q (w 0x1b34365479d8f56 0x1ba4366c0090d97 0x1bba374c07702da 0x2404886c90f8a) (w 0x26963dd875c9347 0x26a622889a78f72 0x26ae006801704c5 0x1d644d6c7d50e81)))) (q (q (q (w 0x26c61dc8690935f 0x1a424d9c5210cf9 0xec423449b58746 0x26e64d687b4936f) (w 0xebc4ddc5710d25 0x26fe3e587c8937b 0x114435589c18eb6 0x27164e084509387)) (q (w 0xd724e1c1e31385 0x263c3e649c78676 0xcec356835d1393 0x1aa4162844e9397) (w 0x1f243ae82c5879e 0x1b7436a86d70e96 0x273e36d87c0939b 0x27460f982070141))) (q (q (w 0xd6a4e9c23906b5 0x166c2eb49d58462 0x24436986f493af 0x1bd61f783788da7) (w 0x1b7a4ecc10d06f1 0x24402c86ed0f86 0x276e029814c8dbf 0x14ba3d6c7ad0ce9)) (q (w 0x1f1a4eec0f50a36 0x10d436049df8faa 0x278e31686a893c3 0x279639b87cb0dfd) (w 0x1cfa4f3c5170a81 0x27343dc473f8db6 0x273634687b50f6e 0x115a3a2c7bb0e89))))) (q (q (q (q (w 0x17ac30849e983aa 0x27b628d867c93d7 0x1d224f7c7bb0f71 0x3ec1ba47498db6) (w 0x1d6c22b49f18696 0x1f243e5879093e7 0x27de1dd89ba93eb 0x115a3cac7970f29)) (q (w 0x16bc29749f99382 0x27f620b86c093f7 0x1ada4ffc5bd0d6d 0x16c4297499b9336) (w 0x280e2f6867c9403 0x281633b85250c05 0xe4c1cb81c90269 0x28262778654940f))) (q (q (w 0x132c37787c50ed5 0x1f5437e4a0b8122 0x19f23a0c1490e82 0x14ac35b4a0d8442) (w 0x283e2ac86928a57 0x1a4a508c5ed0c05 0xedc4404a138746 0xff435b4a158776)) (q (w 0x240c1028958942f 0x238c3f8801c9433 0x1e6e3dd879a8fe3 0x72471c51b01bd) (w 0x24ac0504a1b81ea 0x15bc4a34a1d9006 0xedc45e4a1f8af2 0x244400e4a218786)))) (q (q (q (w 0x288e2bc86989223 0x1c8a512c24d1139 0x3d40b147238f8a 0x261c3ad4a278ade) (w 0x28ae12882a29453 0xa7a516c64b0d69 0x28be194824d0762 0xdd2396c7bb0e59)) (q (w 0x1ce2518c34b01e6 0x1f2c395472d8e5a 0x1c1a519c75b0e57 0x128430947078f8a) (w 0x1b543c885da946b 0x17b450d85308f23 0x100435a4a1b8cee 0x1b5c3c94a378c96))) (q (q (w 0x14642974a398bb6 0x28f621786c09477 0xf7251fc34906e5 0x90c1b94a41885e) (w 0x291615583e09487 0xaa4153821b04c9 0x1e663e5879884cb 0x180a523c3270141)) (q (w 0x1cba524c48d1436 0x292e3e7872f8f56 0xe5a388c6db0e21 0x282526c271069e) (w 0x294617c8a4f8386 0x9d4529c4310731 0x10b621680a094ab 0x12e252bc3390701)))))) (q (q (q (q (q (w 0x296600e847d08fe 0x180a1afc33906bd 0x15b434c4a5b891a 0xb4c52586a88d33) (w 0x297630686c49497 0x14c252fc69f0d55 0x7407a8a618a36 0x15bc2468a49048a)) (q (w 0x298e32286a89493 0x1ee436b875d08ad 0x299625085448daf 0x27ce39b86d513e5) (w 0x1b044b04a6786c6 0x29ae325882094d3 0xa92536c40706e5 0x13ac3594a6f84f2))) (q (q (w 0x17ac30144eb89da 0x1c3e3e5870e94e3 0x21e2539c24714d9 0x19fc340887f0942) (w 0x29de32585fe94eb 0x17f253cc98906bd 0x100435b4a7b8bd6 0x29fe12282a494fb)) (q (w 0xaa2540c2ff0141 0x15b43474a8384a2 0x2a1e13a80a0950b 0x2a2621b84390141) (w 0x2182545c6810d19 0x1a0c346499b9336 0x2a3e2a6868c951b 0x2a462de84030d6d)))) (q (q (q (w 0x1a32283c5070bc9 0x115c3b1c763139e 0x2a4e33b852e939f 0x1ada54ac4090d6d) (w 0x18a415a4a978b6e 0x57a54cc2cb05a6 0x288a54dc56f0202 0x10f41ca4a9d8786)) (q (w 0x2a861fb86b6953f 0xc8c0504aa38b7a 0xf840e18a80954b 0x2a9e0df8a8187ba) (w 0x10b2554c32708d1 0x19ac346442b8856 0x16f428b852e885b 0xaec1f04aab8202))) (q (q (w 0x1b743a583d0955b 0x2abe0bc83e08dbb 0x1a32558c241053d 0x28236ac6d50f6e) (w 0x29a2559c43f0882 0x273a0f8c1f10386 0x10641e84a698d06 0x1dac2654ab58682)) (q (w 0x152625085488ed7 0x14ca55bc48d0bf9 0x19c43554ab98b1e 0x2af615d83da9577) (w 0x2afe45e823512c9 0x82e1058095041d 0x197c183830107b5 0x2b060e38186841f))))) (q (q (q (q (w 0x1aa2561c7bb0f99 0xcec1b08ac59392 0x145c0958a64958f 0x2f417d80a09593) (w 0x2b2e25089e685f7 0x2172566c1050a61 0x14642964acf8c36 0x277e4ef874a95a3)) (q (w 0x282569c22706b5 0x95c3014ad58252 0x21042f5848d1492 0x2154310862710b6) (w 0x213c3ee8551103a 0x279c42a4a49959e 0x150256bc4a10a96 0x2b5c42b4ad98a3a))) (q (q (w 0x211a524cacf1492 0x17ac3098279151a 0x1884313885b1082 0x215a546cacf1492) (w 0x186c42e84a11516 0x180a42eca49151a 0x2a2e12b8a498932 0x296a546c5170cf9)) (q (w 0x14642994acf8bd6 0x2b6e249852c95af 0x3bc36387c30df1 0x2f405046f98012) (w 0x2b7e12b82a495bb 0x1d4a570c98b0d51 0x24421386f30f46 0xf941a3837295c7)))) (q (q (q (w 0xcbc1de846e95cb 0x13bc2694ae78402 0x1de63ea877895d3 0x2bae2d785690a69) (w 0xd6a56bc5a715ad 0x27e43544aed9312 0x19b43544aef83c6 0x114023838495e3)) (q (w 0x1aa44e0844e95e7 0x2bde34f841915eb 0x2bda57cc98906b9 0xe0257dc3190c82) (w 0x28d257ec68704d6 0xcec4ea4a358bd6 0x15962b2868e95ff 0x11344d2c9a50e01))) (q (q (w 0x12443014b018292 0x2c163cb87029607 0x632583c1490f7e 0x88c1604b09838a) (w 0x1b3c3b74b0b85fa 0x1812367c7830996 0x9c41c9476f8926 0x54e0a9829e8f07)) (q (w 0x1a32586c2ab07a9 0x6340d64af995f2 0x2c4633f896e961f 0x115a589c12b0729) (w 0x35c5844b158632 0x2c5e09585449613 0x132a58cc1d508a1 0x1a0c46e476d8eda))))))) (q (q (q (q (q (q (w 0x2c7609783969637 0xdca58fc25b06f1 0x1a42590c2550762 0x9e41c94b23876a) (w 0x1b6636c871e964b 0x1c7e3ae874515f9 0x26ea593c10d06e9 0xf044dd4b298786)) (q (w 0x1bbe37780909657 0x1c0236dc6db0e09 0x18e435447018f76 0x2cb61fc83728e0b) (w 0xc8619087330121 0x1cce19683250141 0x2cbe09086890705 0x1a4a598c271140d))) (q (q (w 0xce41ad4b338abe 0x11344d78b2e966b 0x12e259bc4190682 0x28e43dc4b3980d2) (w 0xddc33d85308f73 0x14c433d83789473 0x26a64d4868c9677 0x1f2259ec62112d1)) (q (w 0xaf41f146d58daa 0xe541818a4e967f 0x159c29a4a4f872e 0x169c2c64b418b62) (w 0x2d162ab852e9687 0x3a41ae4b478a2e 0x2d2e39e835c9693 0x2212381c7030f2e)))) (q (q (q (w 0x2a144b94b4d8c4e 0x2d4619c8384969f 0x1a3a381c703029d 0x269422b4b538ae6) (w 0xde25abc14d16ab 0x11425acc34707da 0x2d765978b5b935e 0x2d7e1ae89e5028d)) (q (w 0xdea3b9c7730995 0x166c3554b618762 0x1a425b2c69f16c7 0x15642a14b67875a) (w 0x1e443e44b698a2e 0x1f261df86908f23 0x2dae4ab868911b9 0x1aa5b6c3b906f5))) (q (q (w 0x2dbe05b802d02b2 0x2ba252ac3a514a9 0x120435b86b50b0e 0x2dc62f7867c95d3) (w 0x2a3a371c7b30dc5 0x1a41534b738d02 0x1d9e3d9876696eb 0x2dde3e186c70011)) (q (w 0x170e28885c30a71 0x6b25bcc067054d 0xaec1124b7b82fa 0x90415d82dc96fb) (w 0x2e0608b854296ff 0x2aea5c1c43d0d81 0x1aaa5c2c66b0daa 0x19a4561c7391586))))) (q (q (q (q (w 0x2e1e5c28af906ba 0xd725c4c6d50d55 0x9e451a4ac39586 0x2b7e0308ade9717) (w 0x21ea5c6c2790731 0x19a43554b8f8c4e 0x1eec3db87cd0d1a 0x275439b87390f96)) (q (w 0x196c3084737970a 0x1aba5c2c2770e73 0x1a4152498b9316 0x2e4e32086ae9723) (w 0x1b025cac6211205 0x3841ae4b979512 0x2e6e28585e29733 0x2e7622184450141))) (q (q (w 0x2752523c32f148d 0x8c443e4b9f8672 0x189c4344ba18472 0x10cc21880a09747) (w 0x2e96092815c8863 0x2a1a043c035010d 0x2a1e1ca83930252 0x2e9e27e84fb0c29)) (q (w 0x180612885eb0c01 0x181a5d4c25114e1 0x49c2a14bab8c5a 0x2ebe2508540975b) (w 0x6a224dc47d0935 0x1a0c4684bb180f2 0xce457e4bb38d02 0x2ede11a889c976b)))) (q (q (q (w 0x119a5dcc62d0d4d 0x1e8c3794bbb878e 0x1e8e31388648de7 0x10aa5dec621101d) (w 0x151a5dfc42f127a 0x1f1438b4bc18942 0x1fec3ff84d28e2f 0x1bb43e187128ff7)) (q (w 0x16240d447138122 0x2f0e51e88628fff 0x59a5e2c627103d 0x24f42184bc780d2) (w 0x151a5e4c4351036 0x13c1cd4bcb8256 0x1b2c3844bcd809a 0x1eb2365c1730012))) (q (q (w 0x5f41ee47ad8faa 0x2f4619580a0979f 0x1c5252eca5d0735 0x2411f86c70f86) (w 0x2f4e2f682248d8f 0x21f2528c0bd14a1 0x1f543a54bd58c42 0x2f5e1e887350e97)) (q (w 0x1d943a84bd9938e 0x16e02d829e8ea3 0x225edc2c105b9 0x8cc36646c98d92) (w 0x2425eec33f067a 0x128459c46f38de6 0x2f7e250860e9673 0xaf25b7c04b16dd)))))) (q (q (q (q (q (w 0x11fc2514be18602 0x197e27e865e8947 0xa02291c4810a45 0x13f432e4281809e) (w 0xa0e02782828cbb 0x4da142c04f0509 0x1340994137809a 0x4e602681388267)) (q (w 0x143209ac04d0269 0x12c03544f989f2 0x14361a48a7280d7 0x1b1217dc4fd05f5) (w 0x13c42824a73887a 0x126024849e8a0b 0x16202bc04300ad 0x11d424340598086))) (q (q (w 0x127e27a85c6890f 0x19622e3c4f50b91 0x11e428a44f789ee 0x9b6023826c8a2b) (w 0x2d0a137c04704dd 0xf0451145c98a32 0x2d0e22286c08cb3 0x286a36fc0430dbd)) (q (w 0x27c5534a1b8906 0x83e27e820e813f 0x266a4c0c6891301 0xeac543499b909e) (w 0x263688008950f 0x242368c6f10121 0x1bdc05740918dda 0x132e3b884ca815f)))) (q (q (q (w 0x18aa28ac7770a29 0x1ebc33a462b8f3e 0x19d63d886748ddb 0x1ea2315c7d50c55) (w 0x1eac05746f18f56 0x1bde3cb877e815f 0x1bb23a6c7cb0e99 0x1eec33a46ed8f96)) (q (w 0x1cc63b287308ceb 0x242390c7650e41 0x1f1437340918f86 0x1b263e286c88dcf) (w 0x1da23b2c7c50ed5 0x1ecc37d47698f66 0x1c663d987188df7 0x145238ec7b30e39))) (q (q (w 0x1e2c26545158f66 0x1bae3ab86ea8997 0x1ca2386c7570e19 0x1d5c3aa47298eae) (w 0x263ab80088eab 0x72241c4830039 0x133400e447d88fa 0x1206240801c899b)) (q (w 0x72239c4730039 0x134400e447f88fe 0x1d5e3fb801c89a3 0x723b5c90d0039) (w 0x21c400e47719122 0x1dfe493801c8eef 0x723c5c91d0039 0x245400e4797909e))))) (q (q (q (q (w 0x1ea6457801c8f3f 0x723d5c8f70039 0x248400e47af9192 0x1ece416801c8f63) (w 0x723ddc9250039 0x64269401d9232 0x4600884d28033 0x12200dc01b09a5)) (q (w 0x128a024c4f308ee 0x1fe423944a389f6 0x11fe028847e88e7 0x1daa020c0410ead) (w 0x1f943b844d38ffa 0x1d5e3f0877689f7 0x1e2a3b5c81b0efd 0x1f743cb4771901e))) (q (q (w 0x1dfe403879e8eef 0x1ea23c5c8031221 0x1fcc3d547978fd2 0x1ea63f687ae8f3f) (w 0x1eca3d5c8150f61 0x20643dd47af8fb2 0x76405801c8f63 0x2b1a04fc099013d)) (q (w 0x214c4cd47b38d3e 0x1db4321823e8f77 0x1f0e5bb86cd0e2a 0x1e2a3e2c47d0a65) (w 0x61426847cb8032 0x1f541aa83e08fab 0xce41c147d989a2 0x1f9633d85328fbb)))) (q (q (q (w 0x59c0ae855b0271 0x1f641a983e08fd3 0x1a6c3b647d98b12 0x1abc35485950b3a) (w 0x2840bc83de8fef 0x18e443e442b8856 0xc94196842a8ff3 0x10f41ed47fd87ce)) (q (w 0x1f541ee4803869a 0x13bc27685329017 0xcf419f86cc901f 0xd541a984d0905b) (w 0xd3421e83e2909f 0x22464c3874290e3 0x22be19c87dd06ba 0x25fc4a685511069))) (q (q (w 0x742a987ae9193 0x234c2a9882491ef 0x1ebc2a8877e921b 0xf432882e29223) (w 0x14642c649158932 0xc443188a0a9233 0x24bc40489a2923b 0x1e416e4921922e)) (q (w 0x35c09c492587e6 0x158449f4927838a 0xcc604a83309337 0x1a4a553c9a5029d) (w 0x643d54ac7876a 0x78c59b4b778036 0x2f964fe8b2e97c7 0x1dda3e5c01b0f95)))))))) (q (q (q (q (q (q (q (w 0x1fc25f3c01b0032 0x12d25f4c01b0032 0xc4c22744b58942 0x2fb633b854097d7) (w 0x2fbe00c801b09f5 0xdd25f8c5011415 0xdca5f9c34b01ee 0x1a3a5fac349048e)) (q (w 0xc742274bf78ac2 0x1d6c4c389d497f3 0x42407b87aa97f7 0x2ffe311896497fb) (w 0x6c00c80110f3d 0x6400887969803 0xf143484c038036 0x2fbe0088bee980b))) (q (q (w 0x2dda603c55f0bbd 0x18b43594b778022 0x2fa60088be89813 0x20da605c5610d2d) (w 0xea43484c0d8c46 0x184c182865e981f 0x97c581465f8c1e 0x304e2f585fe9823)) (q (w 0x1bf206dc0db0cf9 0x643d446fd8ef2 0x3056466801b0022 0x305e0f181d510b1) (w 0x1924459c8b31805 0x27ce4f989c69807 0x2f9a5dbc231176d 0x28a42274be78022)))) (q (q (q (w 0x23ee47d8c009833 0x2352600c6231205 0x188c4a14c1b8c46 0x1f2e00887ca983b) (w 0x17f260fca2906b5 0x27844b94c218916 0x9ba612c8d91847 0x1ba40cc426f8e3a)) (q (w 0x1d5a0ccc1950b32 0x1ba6008801b0032 0xdea613c63b0ed9 0x21d43744c2984b2) (w 0x11e423d87ac8dd3 0xc3c20d844e90eb 0x73c20e8450861f 0x13c427a85d89857))) (q (q (w 0x1204241867c985b 0x101c2048842985f 0xdec1a283c89863 0xe741ba4c3386f2) (w 0x10244254c35868a 0x10c0a64c3787fa 0x7742284c39808a 0x76e0ed85da9877)) (q (w 0x30f61a2839d06e5 0x30fe18a831d1119 0x177a620c683114d 0x27f45f54c438aba) (w 0x1f2e49587ca988b 0x1ec2495c1e308a1 0x24e400d80110032 0x312621a8394988f))))) (q (q (q (q (w 0x1812625c1cf08a1 0x77c3684c4d8bda 0x2c1e583868c989f 0x2192628c51d0cf9) (w 0x27844344c538632 0x20345054c558d06 0x282a62bc9311236 0x316644987e3111e)) (q (w 0x1ea262dcaf30fd5 0x13d42ea4c5d8696 0x3dc4214c5f89e2 0x97c12d824b09f6) (w 0xe741a28c3506e6 0x6e60dc83d098c3 0x318e1fd83f91085 0x532367c6cf0b3d))) (q (q (w 0x115a0e8c1d1023a 0x319e18d8c6583be 0x2cb2634c34b0f5d 0x9f43084b2d84b6) (w 0x1c8c3774c6b8bde 0x1f6c4268a0a98db 0x31c60da83d098df 0x1e2a639c9bf14bd)) (q (w 0x114263ac10901ee 0x6ca638c41d18e2 0xc4c5774c7780f2 0x2b86570868c98f3) (w 0x31ee290834b0cf9 0x31f634f831d15dd 0x31fe1a583490f55 0x29924f4c31d13d1)))) (q (q (q (w 0x1ea2640c12f0a3e 0x3182641c8470212 0x97c27d4c6198c6 0xdec1a5834904b6) (w 0x1c343b94c8586ea 0xf3c1e8862902e6 0x1a3a066c3d1019a 0xc141404c878abe)) (q (w 0x3226309860f0503 0x31f2645c9c914bd 0x27241ad4c7d8c72 0x18e411a8c8d8d52) (w 0x32461fd8848991f 0x14c24fcc9f90d5d 0x12343018c938cee 0x47c08d89a2992b))) (q (q (w 0xd3c1a8847c8237 0x14442898994823f 0xe5413f8ad49347 0x2b561d384310726) (w 0x4e264bc5a10bbd 0x70409940d981b2 0x2c145c081489933 0xd1c1f683729937)) (q (w 0x7240994c9d849a 0x147c59986c1075a 0x157e2af85410a8e 0x1b02599c3a90d25) (w 0xd545e74c9f8872 0x2af61a98abc979f 0x299c22b8025154d 0xee464e4aa781d6)))))) (q (q (q (q (q (w 0x32864e086a8993b 0x328e18c864108a6 0x1142652c6f10ebd 0x32a62108ca783a6) (w 0xf8c1ed83e90311 0x230c34f88da8313 0x32b62b785309957 0x17ee29985fb0d75)) (q (w 0x2d82657c5af0d6d 0x126456b4cb184aa 0x32d633d852e9967 0x2fa265bc5eb0c25) (w 0x15642a048e791ce 0x32e61dd869097d3 0x19f265dc1d70291 0xe7c5984cbd81a6))) (q (q (w 0xff45904cbf8692 0x14ec37e81489983 0x330e2b486928dfb 0x331607d810f0fe1) (w 0x1b0435e83070cb9 0x33262b4868e998f 0x332e347856d11d1 0x1a3a666c5cd0a7d)) (q (w 0xcbc2384ccf8ab2 0x1b04221865c99a3 0x78c22a4cd38d7a 0x335e27786b699ab) (w 0x1a3a66cc6b50ca6 0x169c35b4cdb8af2 0x14642b6897c99bb 0x3386514835c99bf)))) (q (q (q (w 0x2b325f8c50317e1 0x169c2974acd891e 0x339628b852c99c7 0x304a613c62f184d) (w 0x32943334ce784a2 0x192c673445588aa 0x2443728074994b 0x29b61268a6c99cf)) (q (w 0xe6a3a0c7410fb9 0x28e2674c34f04fa 0x27d42ea4ceb820e 0x75c4eb49f58d4e) (w 0x93c03f8bda93af 0xb401c82a497b7 0xd8c5ee835c99db 0x33be34d86a897bb))) (q (q (w 0x33c6188891d1416 0xd8a677c63119dd 0x2b3c29a822701c2 0xebc3484cf3891a) (w 0x20b4071835c99eb 0x33de37786d10d92 0x20b267cc5b10bbd 0x33ee1b1835b01d6)) (q (w 0x33f618d81e508ad 0x32a420f81e51415 0xd6a67fc44f08ae 0x1db2144c3810512) (w 0x1aac35484df0b22 0x340e34e86aa9a03 0x165c6784d058b22 0x34262c886ae9a0f))))) (q (q (q (q (w 0x113a2e8c5d10d5d 0x267439f87490512 0x19c435442898672 0x34360868a009a17) (w 0x1fc2687c6730a79 0x1b02688c3490696 0x151c28f81330392 0x165c3b24d138a82)) (q (w 0x6dc5974d158b22 0x48436d8749029a 0x1a5e1df86969a2f 0xc7c48ec63f1239) (w 0x222c32288ee9a33 0x34762b48cf89a37 0x247268fc1e308ad 0x247635586af0d3a))) (q (q (w 0x348634d86370d51 0x108448e85911a0d 0x145c2ac852e923b 0x348e1158cf69a0f) (w 0x1d64692c91d08a1 0x349e3a189ad137e 0x1aba694c3b9141d 0x19c459747918f22)) (q (w 0x5ee0bd858c9a57 0x2f925e5c4a11795 0x7ac0504d2d8672 0x332c31088f29a5f) (w 0x34ce14b84b69a63 0x1b32697c1fb1a5d 0x3941ae4d35845e 0x8f441686c91a6f)))) (q (q (q (w 0x19ec2a14d39845e 0x34f638e86d09a77 0x175c05681bd0da1 0x58a69fc2e90bb6) (w 0x5926a0c1670382 0x115a6a1c3ab0252 0x351e0ec8d45863e 0x261c4f7842d06b9)) (q (w 0x29ba216c75b0eba 0x10dc35f4a6f8756 0x16546814d498cb6 0x352e2a9868c9a07) (w 0x166c0748553170d 0x4ac2ad85469a9b 0x35460928a269a9f 0x10c405081290731))) (q (q (w 0x10c61de832f064e 0x18ce34d86330d51 0xf226a9c40513b1 0x35561bc837707f2) (w 0x30ba6abc4fd0d79 0x6400887fb06ae 0x6400881109ab3 0x1484068858c9ab7)) (q (w 0x356600d8d589abb 0x89251fc24b147d 0x2b72181c2ff0606 0x19245bb4add837e) (w 0x214c5f34d5f926a 0x91423f861290a7 0x2c725f3c5eb04ae 0xbe45e84b1d86a2))))))) (q (q (q (q (q (q (w 0x2f46074883085f3 0x358615080b90549 0x5926b1c34f08fd 0x27ea6b2c161005a) (w 0x15bc29a49fb8aaa 0x71409a4d678202 0x25042a7893e838b 0x10141bd4d699062)) (q (w 0x35b61a5879e9ad7 0xaf26b7c9e111b5 0x11f26b8c3e105fe 0x35ce297852d01f6) (w 0x35d64828319113d 0x225a6bbc3fb1869 0x22626bcc8fd0632 0x126a6bdc8ff0632))) (q (q (w 0x2f84438449b89da 0x1f343cd85f690e3 0xdd41218c828f37 0x35f64238bf306e6) (w 0x199a6bfc25316d9 0x2f843624d818cae 0x35fe0848d7e9b07 0x31a2521c3491485)) (q (w 0x2db41ba824304a6 0x18412b82a898d3 0x35e06b81c49b0b 0x7160308491096d) (w 0x42c6c3c6770a65 0xd3c3c14d899516 0x362e12782a88f07 0xa9a598c34f1661)))) (q (q (q (w 0xe4a6c6c2a1005e 0x1e426c7c2750886 0xdda3c8c1d70b36 0x1e0a07bc34b01ee) (w 0x13c1cb4d91882e 0x163c3574d93809a 0x16ec2d480109b2b 0x12026c4c4991b12)) (q (w 0xdda6cbc24304a6 0x366628d8d970cf6 0xe626cdcb9d0d81 0x1af26cec04d009e) (w 0x101c35a4d9f8cba 0x11a421b8d2e9b43 0x7241c94d2f88e2 0x5f40d84da3872e))) (q (q (w 0x146c2994da587e6 0x18ae158862a9b4f 0x1842598c0171661 0xe4a6d4c5ef04e6) (w 0x10ee1a682750876 0x1e5a503cd93140d 0x16a6d5c34f06a2 0xd341c9405b849e)) (q (w 0x1eaa6d7c4291b5b 0xd443d54db18216 0x346b8880a9b67 0x202e0c28355002e) (w 0x35c64a3851712a5 0x36d62d085ad0035 0x1aba6dbc9c90d5d 0x19bc3544db98c5a))))) (q (q (q (q (w 0x36f633789829b77 0x32ea5adcb5b14ad 0x22ba65dc1210a9e 0x12342984dbf8832) (w 0x370e05d806a9b83 0xdda6e2cd410271 0xa0a6e3c10304a6 0x7943684dc98446)) (q (w 0x372e22784570836 0x128a479cccb11e5 0xd1c68844a380a2 0x24d649a8b769a23) (w 0x31d244ac89517dd 0x25404f4b77821a 0x24662d08918813f 0x16a5f7c5eb1841))) (q (q (w 0xcec5a4405b8656 0x2cc600a8b309693 0x10aa527cd93149d 0x2144637442b87d2) (w 0x268e23c89a298df 0x2f6a63ac017197d 0x11408d4bdb801e 0x2fc62788bf08237)) (q (w 0x34fa48ac0371229 0x355c5cb4cbf985a 0x33c618f8cf0972f 0x202a4fdc51713f5) (w 0x5463a480b8026 0x245624a891498eb 0x163269fc5a70d65 0x6040d84d578302)))) (q (q (q (w 0x373e1f983dc9b9b 0xd4c2f7824116f9 0x374628585dc96fb 0x374e12382590f61) (w 0x1b320f3c71303cd 0x1aba389c2330452 0x190e3218dd58b2e 0xf725d6c51f1759)) (q (w 0x5a436e4dd78302 0x78402a814c8dbb 0x31761a48c5c80ab 0x1aa26ecc181035d) (w 0x26fc1ea835b058e 0x1f043db874b0e7e 0x354a163c33b0f6a 0xbfc16e4ddb84b6))) (q (q (w 0xde01b87e485ff 0x320a6eec4990fc9 0x377e1bd83730692 0x117c21c818d0351) (w 0x11ac0f582fa9bc3 0x1ffc0d94de38d7e 0x34bc6f1845f1bc2 0xdac3f688cd11ba)) (q (w 0x377c62e8035068e 0x306a22fc18f17e6 0x35f44348c83147e 0x63c5f9845f06ea) (w 0x1ffe21783da88bf 0x233646a862310d1 0xfcc0c0884f1559 0x27964f28362955b)))))) (q (q (q (q (q (w 0x305260dc0ed1059 0xd72641c5a70b72 0x34be4c389bf1576 0x6b40d880b30109) (w 0x377e33486a89afb 0x299a66bccd70d69 0xd72533c0e903aa 0x24942154de19a16)) (q (w 0x9ee10d822304f6 0x378e24485bb0a59 0x6a6f2c3f31579 0x185c43f4de78b76) (w 0x18744b14de990fa 0x37b66f48deb8c46 0x354a6f7c64d0035 0x193c00d4df1848e))) (q (q (w 0x37d630b89689be7 0x540078aad0035 0x37e6041801a9bef 0x3c55683f316fe) (w 0x2ab46fc4dfb802a 0x2cba6fcc015001e 0x379c0d74dfd8672 0x540078aad07e6)) (q (w 0x924326876e9bcf 0x37fe2b8868e8edf 0x38061248def05c1 0x38045288dfb1bd9) (w 0x3c55682bb1bf2 0x25c26fdc3f3002a 0x37b2701c9650c72 0x3c55682bb1c02)))) (q (q (q (w 0x37b66fc83f3002a 0x71c6f682f916fd 0xfcc00a8dfb1bce 0xcac55242f99bf2) (w 0x2af2552c01516fe 0x2f5217cc3f305f2 0x3c55682bb1c02 0x2a1444083f3002a)) (q (w 0x2df61398b7c9bcf 0x6ca6fdc62312cd 0x18944b34e058b76 0x2a143138bfe9c0f) (w 0x380417c8b7d1bce 0x3c55682bb1bf2 0x21f217cc3f3002a 0x158425a4de78c4e))) (q (q (w 0x2ab42df801a896b 0xfcc35c8015001e 0x2ab47008dfa8ac3 0x9044418015001e) (w 0xfcc6fc82bb05c2 0x105c55e45618ac2 0x382e27781ae9c13 0x37ec4418aaf1549)) (q (w 0x38042b08df306a6 0x5455682bb1bf2 0x18422b0c00f07e6 0xd4c5b84aaf841e) (w 0x1ffc2f78aae9be7 0xfcc00a87fd04f6 0x25ca13dc3530576 0x83c63547fd8c4e))))) (q (q (q (q (w 0xfcc15d83531006 0x2abe3118968841f 0x26b44df8ddf0701 0x99c22787590eb6) (w 0x31ae16e82250612 0x37ee5be82f910ed 0xaec6fc8e011801 0xfcc00a800f155a)) (q (w 0x37ea600cdfb04f6 0x38245fc4e0d8c46 0xce41ad898f0eba 0x38046008e0d11aa) (w 0x3c55682bb1bf2 0x37ec10783f3002a 0xce47048c6a9803 0xb8448188d50c5a))) (q (q (w 0x37ec6008227046a 0xaec6fc8e0106a6 0xfcc00a800f155a 0x83c13d85ef0ac2) (w 0x2dc425a8522841f 0x3c5568235802e 0x259225ac353002a 0x126c25a85238c4e)) (q (w 0x91c00783f305c2 0xcd405c80c10576 0x91c16e822505ee 0x37e470083531176) (w 0x540078aad0576 0x2df42f782f907e6 0xcd225ac20f04f6 0xcd616e822505ee)))) (q (q (q (w 0xdfa25ac6230969 0x26b41bfc3870cd6 0x37e47008dea870f 0x540078aad0576) (w 0x2dfc6f4456187e6 0x3006514899e96ff 0x2a9417081791c15 0x2dfc5288ded0482)) (q (w 0x37e470085611bca 0x540078aad0576 0x5222b0cdf707e6 0x12d42b04aa58376) (w 0x2dfe3108880896b 0x380425a8c6b90fa 0x15845be800f155a 0x541f982bb1bf2))) (q (q (w 0x2e41a982349bcb 0xb8424d84e9066a 0x12d4433824705ba 0x2df413d820f1bca) (w 0xbe46fb85610bde 0x2ab415d8df91c02 0xd4c00a800f07e6 0x83e1dc8a428173)) (q (w 0x8d66d1843b0141 0xd4c1fb8ae90cf9 0x15b44a4427b8bde 0x9cc5d3827b0d1e) (w 0x9ec30b896c84f7 0x180c276865484f7 0x17b412285ff05c3 0x259a19ac9390172))))))))) (q (q (q (q (q (q (q (q (w 0x24f213dc33504f6 0x6a19ac4fd0d7a 0xfdc66b86b70b56 0x290a13dc27b066a) (w 0xed41b9449b8762 0x13f60ea8b36896b 0x273a2b0c39f06e5 0x282a49cc1d50aa2)) (q (w 0x31c1c2493d862e 0x2ab60868d7692db 0x347a574c1e50da5 0x96c5ac4ba78626) (w 0x37962aa89e69aef 0x30ea6f4c3f106e9 0x8c41b14deb8832 0x37de09283969bdb))) (q (q (w 0x37e61a283a106ed 0x1c4a6fdc57f0d55 0x1202700cd0101c6 0x92c12f8e0b8a36) (w 0x145c08385309c1b 0x306e60d83629c1f 0x1aa2708c5af142d 0x16743574e138c82)) (q (w 0x375270bc63f1c2b 0x160468c4e198c7e 0x38761e8844f1c37 0x1aaa70fc56d1929) (w 0x3ac0044e1d9c3a 0x140c0ed4e2181c6 0x35160f28d4483b7 0x27fa711c22f19ed)))) (q (q (q (w 0xfd435b4e258816 0x1ad61fa86b49c4f 0x1ada714c419089d 0x155c4f34e2b87e2) (w 0x214a717c4a11c5b 0x38c62de85a70b72 0x21842dd85a9188d 0x135c2ec4e339292)) (q (w 0x16f44b845d98bae 0x226271ac94710be 0x14d271bc94f0c96 0x28d44b24e39891a) (w 0x323a71dc96b12a6 0x115a71ec6690cd6 0x38fe3358c1f983e 0x3906297803b023d))) (q (q (w 0x19ac0748ce113d1 0x390e248847c99c3 0x355a035c0b700d5 0x25f26abc5a50a3a) (w 0x38c0044e458aae 0x39261d686989c8f 0x392e06983530f51 0x2ee05d80c1054d)) (q (w 0x39362d385b91269 0x393e296803b0a5d 0x3840748a0110bd 0x394611787c29403) (w 0x181a729cbe70541 0x14d224bc25d092e 0x12f224ac10b092a 0x193424b4e558a12))))) (q (q (q (q (w 0x6cc2c4818c892f 0xcd44c2418d8352 0x28619a80a0930b 0x2742540c3351501) (w 0xcd452749d1866a 0x2a1e19a8a86949f 0x2aca544c3351511 0xcd45ce4ab3866a)) (q (w 0x294619a8a50973b 0x10aa00dc3350035 0xcd4399442b866a 0x6619a80188e67) (w 0x2b52008c3350021 0xcd46c44ad5866a 0x366e19a8d9a9b13 0x356a6acc3351ab1))) (q (q (w 0xcd42184d5b866a 0x2b7619a8adc8863 0x36d217cc33505f1 0xcd46f74db5866a) (w 0x291e19a8a469bdf 0x8d205cc3350171 0x145c7224235866a 0x2d8e3348b62866b)) (q (w 0x261c4df8e0106b9 0x347c71f86310eb6 0x24a4400890f15de 0x19ac0f18949063a) (w 0x18c643b89410cd2 0x347a700c9830b8d 0x1142692cd451a4a 0x263c3ae8e5793fa)))) (q (q (q (w 0x2edc4324e5983c6 0x33244af4bb79742 0x397600d877e9cb7 0x397e00c817f0b19) (w 0x28b2730c9fd0899 0x252444b88550816 0x338471f8231145b 0x15cc4a081e3063a)) (q (w 0x15cc3184ce1950a 0xea447e8ce10d4a 0x2a1443b8a850d1e 0x338618c8d1e8c63) (w 0x18c63188a851839 0x21da731c57312b1 0x24fa318ca850c62 0x233c3448e6597ee))) (q (q (w 0x18c63188e67950a 0x18c631883ad1ccd 0x397a733c2e919ed 0xd443c54e5f8926) (w 0x39ae0dd814c9cd3 0x1adc736c5ab0f95 0x1a42737c40b19ae 0x16dc42a46318c62)) (q (w 0x1a2446745b79282 0x19a43824e71927e 0x13402885449ce7 0x1ff631887fc9ceb) (w 0x221273bc62512d1 0x169c4be47fd8ffa 0x17ac55b8d5f0a32 0x78c18e8e3e9cf3)))))) (q (q (q (q (q (w 0x192c61f8e3e9cf7 0x17ac5678ab7044e 0x2afc73d4c3f920e 0x1a144b58c3f1cf7) (w 0x241c4ae895303c6 0x30fe313863106b2 0x391273ec5a71269 0x39ec73fc5171c9a)) (q (w 0x18c41ac890712ba 0x38bc61f4e7b987e 0x38464d8b4a9d03 0x145c335848d0a62) (w 0x258a5a5c1e30aae 0x256c2a98b4b0c4a 0x39ec33f8e81120a 0x155c2a04c3f987e))) (q (q (w 0x29d471688789937 0x18c461f88810d02 0x89c3168c8c987f 0x19ac2f58acf156e) (w 0x3845614e2d8cd2 0x155c72285310b1e 0x25ac34289531ae2 0x19a4335848d1c5a)) (q (w 0x2b0c64789649587 0x39ee31886690cd6 0x25c26d9c34f1b65 0x30fc73dc6311cf6) (w 0x163c0708b869d03 0x19f2722ce450a62 0x189c7404e83869a 0x3a1631289029d03)))) (q (q (q (w 0x220433f8e2d10fd 0x22044418bd50c62 0x30fe3188c3f1d02 0x3a062df85ab1269) (w 0x18c44a34e8790be 0x30fc43b8627187e 0x27545eb88f2987f 0x228420b816907ae)) (q (w 0x357c32586c10b92 0x19ac2d789930d6e 0x22045ebc9470cd2 0x2ffc61f87fd0c62) (w 0x281a3fec6311102 0x15542a0427d84fa 0x18c456189469d13 0x3a2e31887fd12e2))) (q (q (w 0x22047458e3d12c9 0x1ff631887fd12e2 0x3a2e360841717f1 0x442746c6270ff9) (w 0x1adc2ef80cf034a 0x16bc4fd85431c9e 0x2a7a0d2c5170aaa 0x29d44f349fb869a)) (q (w 0x30fc34088790aaa 0x3a3443b87fd1d1a 0x1adc66b8e7c8ffb 0xe456b8d5e94eb) (w 0x2b3c2468261156e 0x45c4b28ce90bd6 0x1cf458281490c46 0x217c4ea80e903ae))))) (q (q (q (q (w 0x29d420084031142 0x25ac2a783590cd6 0x1a2446c84350d0a 0x275631889730ffa) (w 0x39ea24ac5bb0929 0x18c44ae895313aa 0x18c473f8bfe93ab 0x2a7e31889471cf6)) (q (w 0x181a61fc5a91269 0x2752674c4930c9a 0x189c3188947153e 0x2a7e32486b293ab) (w 0x278446b4e7b8b72 0x3a362c78a5e9cfb 0x3a3e00c801b08f9 0x12642498e918ff6))) (q (q (w 0x180c01784b69d27 0x1f2c2488bef09d2 0x17ac28e851f0902 0x3a5651a804f0942) (w 0x180a74bc01104c1 0x6c00e4e9988fa 0x2a5a74dc0190022 0x10d446c4a978806)) (q (w 0x3a764b586c10d0e 0x18c44b98bd712e1 0x19f47208ce497af 0x39062d785170aaa) (w 0x1a044ab84a10cbd 0x197e5eb8b110bd6 0x397600880191cb9 0x2a7a74fc9e11765)))) (q (q (q (w 0x3740c34a9f8b66 0x168c28e8c510b1a 0x10bc46b85eb182a 0x3a7c36084350872) (w 0x1a0c33f8a97153e 0x2f5c32f86831ade 0x18c473b897281bb 0x3763fe89d501ba)) (q (w 0x197e34489e111b1 0x12846894a978c62 0x1a1c2ae896b153f 0x254c360843511b2) (w 0x2a5e318813b152e 0x284285855d0bc5 0x10e421b87ed13a2 0x1a0c74f86c1086a))) (q (q (w 0x27543fe80dd152e 0x25cc7168b1081bb 0x1fb606e894b0c62 0x141e2d685670a0d) (w 0x1ff44ea8a970fd9 0x2a5e55787ed8c4e 0x310c4a94aaf8d82 0x205446c89d10d12)) (q (w 0x1a0c46649d18c62 0x2abc21a843713a2 0x1ff44ea8a970fda 0x1f3470186ac919b) (w 0x19ac55f835b131e 0x1a9431883590cd2 0x11fc4f349d18b1e 0x15546da80110032))))))) (q (q (q (q (q (q (w 0x233c557c5a10b5a 0x1a0c36084351766 0x1fb454b88cd13a2 0x3763fe89d501ba) (w 0x22044428c550ff9 0x358a06ec63101ba 0x2e2c58d47ed86a2 0x1a044ab80dd1622)) (q (w 0x378a3fec63112e6 0x25ca466c5170aae 0x1ff44b486310c42 0x2f9c6d989ec8ffb) (w 0x9e42f58acf1516 0xa8c1278db293a3 0x45c18488a10736 0x1d740a4845719c2))) (q (q (w 0x1cf44c78053160a 0x18c4335835d0e06 0x8324eac1e301ba 0x6b40d881c10166) (w 0x8e418c8e3e952f 0xe6c06b8a96957f 0x24d456b848f023e 0x38d420586bb0c9e)) (q (w 0x275407080e910be 0x23644ae854f102a 0x241c4b889530d12 0x26824eac13b0c62) (w 0x1d6c1518987044e 0x114447980670656 0x275420b843d173a 0x27444b28abf1142)))) (q (q (q (w 0x9e44ae81e3102a 0x254c34488d901ba 0x38bc3fe8631120e 0x2e2e30b896493ab) (w 0x1a144a989711cfe 0x2754318896b0c62 0xa8c08d89da93ab 0xd6c0758227045e)) (q (w 0xc7c39f86db06ba 0x2bbc3e983090622 0x2b0c4b28e031ce6 0x247c49986690cd6) (w 0x9e42a786a503c6 0x1a144b5868911b2 0x18c44a9863101ba 0x276e72c835c8237))) (q (q (w 0x25744ea8e2f0235 0x2e2a08dc631120e 0x625ebc6311586 0x180a62ac5bb0b52) (w 0x2f5c4ea4d139d26 0x46e318811b12d6 0x253c44c83091455 0x18846708d1f00a6)) (q (w 0x9e4335842d0e06 0x1a0433f89511766 0x3972216c1e301ba 0x123455b8ad70c92) (w 0x18844a747038bd6 0x10b4070870313ab 0x2554340867f12a2 0x1a0409d88c9129a))))) (q (q (q (q (w 0x38c4719442d8236 0x9e43f68cb68e07 0x10f41a6839a97af 0x35be2dc8e9a9ac7) (w 0x256c2a98b4b12f5 0x46c33f842d1c5e 0x2a2c5eb867c885b 0x145c5ca8b4b8bd6)) (q (w 0x1a0c462868111fe 0x37408d867f120a 0x129c299442d885a 0x38b44ea4b958a5e) (w 0x10b408d86811b6b 0x78c72b4de39c5e 0x396631089589c7f 0x145c2ab848d1c89))) (q (q (w 0x19fc4a8862112c6 0x378c4ad85530d02 0x46e216811b0cfe 0x18c4216c65f12a5) (w 0x38bc08d87fd1d3e 0x184c6c687ec8cbf 0x25aa6c6c67904f2 0x25426f1c9530d0a)) (q (w 0x378e6f1867f0d02 0x46c32f86311d39 0x1a0c73e4e458ffa 0x391433f87fd0236) (w 0x193c49a411b8cbe 0x18c408d89468cbf 0x188451a89429c8b 0x391408d8681127e)))) (q (q (q (w 0x233a73bc0dd04f2 0x39dc72286830236 0x3a8631089429cef 0x19fc08d8e771289) (w 0x2c140a4411b9c8a 0x39de58d89729c8b 0x11f2751cb1112e5 0x339472785ef1902)) (q (w 0x16bc2aa85171c82 0x1a044ab881b0236 0x32064a5863112e6 0x2e742d785671ba1) (w 0x3e46d84dd1902a 0x390602982a29b63 0x18c408d8dd10d81 0x37463188c81128e))) (q (q (w 0x1154104840b1af5 0x17740e584ff0a16 0x159c35e86570bbe 0x16bc35b88ff082e) (w 0xd640d289930c5a 0x1b04340811b0276 0x1156340893e834b 0x15742508bed0c25)) (q (w 0x11140d2845588aa 0x46c6408dd10d82 0x24d20d2c0dd04f2 0x217c28c8b410912) (w 0x159c07080e91402 0x274473989649403 0x28041ae898f0f9a 0x37408d86310cd6)))))) (q (q (q (q (q (w 0x18c44a3863112e2 0x36d44aa49d1834a 0x27440d28e2f0d02 0x9e422a811a834b) (w 0x3764e881a501ba 0x254c6b88555175d 0x37408d88d90d12 0x155456541a58c62)) (q (w 0x37408d81a51766 0x11562ae8a9e834b 0x1a244a98e770276 0x37408d863111b2) (w 0x274434188ce93a3 0x3a8a06ec0dd034a 0x1a1c46c81a599a6 0x274631880dd12d6))) (q (q (w 0x1a0c46b86310349 0x37606e89d10cfe 0x10b40d2c9e108a9 0x46c31889730276) (w 0x18c44b98e9d01ba 0x69474f442d81ba 0x46c3fe842d0276 0x1a0c3fe8e7d01ba)) (q (w 0x37606e842d0cfe 0x1a4406e83af107d 0xe414f411b92e6 0x1746b2816314a2) (w 0x33b4528815c834b 0x9e41cc83971b1a 0x2daa216c05d0756 0x25cc06e883f0aca)))) (q (q (q (w 0x1d74745411b8236 0x1596335835b131e 0x89c1188a6b1825 0x207c60680dd0aca) (w 0x159634883af01ba 0x37441e8e2d1061 0x38f441b463199ea 0x33d406e881f107a)) (q (w 0x159608d85650c62 0x282318c1f502cd 0x194318466b80ca 0x37467a88288c63) (w 0x1a1441c45658aca 0x37451186859066 0x2fdc06e8685075e 0x9c453f45658aca))) (q (q (w 0x364c5ce8a868d0b 0x15965b385648ffb 0x37441d856f1cf1 0x2b0c4b849d19bc6) (w 0x23ca4e8c94713a2 0x27445ff4a019706 0x16b449a49d19102 0x27462b289d094d7)) (q (w 0x251c6b8855b0a85 0x14dc06e883b0256 0x14c24e8c56513a2 0x1eac33d8ced091e) (w 0x1eaa53fc7830726 0x16e02d832b1562 0x1ff405086790e71 0x36ca39cc2790756))))) (q (q (q (q (w 0x20541cb8399034a 0x2dc43d54a9f8756 0x29fc1c7848f0a52 0x12f40b3894704f2) (w 0x1a415380bb017a 0x4a439c81250756 0x20ec6f18279153e 0x20ea1c7c81501ba)) (q (w 0xe3e1c780dd143e 0x1ce6242879b0d51 0x1a43cdc0390551 0x1eac07a894694ff) (w 0x2f40b1827114fe 0xeac095806902ca 0x29fe1c780dd1076 0x4ac1d58d3b0ff9))) (q (q (w 0x37441d838f14fe 0x3f407887aa94ff 0x2b0e0fa815d1563 0x37441d8563071d) (w 0x158c54f4a7f94fe 0x27441c7812b14fe 0x46c06e85651076 0x336c1ac8c04871f)) (q (w 0x1acc69f8d6e8acb 0xe3c2b249d19326 0x29fe66b8d588acb 0x1dc254fc5a91d25) (w 0x2dae00880190036 0x2dc641286891065 0x2dc25d7c1f50141 0x2fb65fb80dd153a)))) (q (q (q (w 0x301620f8311089d 0x15961c78bed0ac9 0x2aaa5f6c0190f5d 0x10644794aab8ab6) (w 0x32063268934981b 0x1eaa53bc25114ed 0x58a669c257048a 0x39fc4a94ced824e)) (q (w 0x25ac71789469a77 0x236434489530d0e 0x2dc21c7c565071e 0x1a4460783c117ee) (w 0x2d40d5456581ba 0x15962b2838e96e3 0x36d610081ef0141 0x374624c825d0c09))) (q (q (w 0x38b613c8431054d 0x46e1c789e10235 0x220271ec0390f55 0x156c5654bff97fe) (w 0x23643448953128e 0x159406e883b0236 0x2b2e13c84308237 0x46c4b586871849)) (q (w 0x189c08dc38f0aca 0x15961d58b8c871f 0x151c343c7ed072d 0x22141d582791aca) (w 0x255c58d812b071e 0x46c06e883f0d02 0x1a1e3438cb6971b 0x37441f85631719)))))))) (q (q (q (q (q (q (q (w 0x2e3608d868112ae 0xeac13c842d0d0d 0x36d413f8a52885b 0x93c452427f874e) (w 0x25a402e8abf053e 0x29441a78e530ed6 0x9e42b28b1d072e 0x242c1c788850756)) (q (w 0x4ac5c681cb04fe 0x2c6c41f881b12ae 0x9fe08d868101ba 0x1a1e008801b17d9) (w 0x28d440dc621106d 0x207c13c86811066 0x294e08d80dd071e 0x4943bf8adf13a9))) (q (q (w 0x9e41d585650f06 0x46c340838f10f2 0xc2460c89a0957f 0x1a453782a7044e) (w 0x2f2a58dc2790756 0x294e5298b8d8ac6 0x2b7e13c8adf17ad 0x12ec2728ad91829)) (q (w 0x158c25080691672 0x374412838f10d2 0x2afc41944bb9766 0x139606e811b0d02) (w 0x105c21e8b1b11d5 0x20cc13f88ff09ca 0x1a041c7887901ba 0x2b2c6c644e58236)))) (q (q (q (w 0x139421a8d9d0726 0x20cc43c83ab04f2 0x9fc08d868101ba 0x1a0c25d8a53071e) (w 0x189c43f427f8236 0xe3e13f811b0cfe 0x27cc1848a831ae9 0x58c0b280e10396)) (q (w 0x27ec478890500d2 0xe3c588812b0756 0x37441c868311ae 0x19fc13f868b1bc6) (w 0x37441c85630236 0x19fc13f868b1bc6 0x18844b140dd8236 0x46c33f827f01ba))) (q (q (w 0x1a0c46b8b1113c2 0x37608d827f0cfe 0x46e07d810f185d 0x12da13ec01704f9) (w 0xdca13fc02f007a 0xe3e52183751c7a 0x1eaa066c1b90199 0x293a0dcc24304a6)) (q (w 0x1e2a0adc15b03ea 0x1a4225dc0f101fa 0x40c3d544e58756 0x40425d483981e6) (w 0x21fe60d835a8977 0x235e19f80e515f1 0x1b42478c71310fd 0x56a47fc1cd03b2))))) (q (q (q (q (w 0x93c3c5415b82aa 0x106c63682b2920b 0x1eb41e883d50bd2 0x34c447742b38e96) (w 0x294e189845692c7 0xa0a541c03d0a65 0xa0e1cd83db05fa 0x71e0c681c70351)) (q (w 0x88e1cd822307b5 0x4c0be8bb10141 0x12e025866a957f 0x3722111c2230505) (w 0x7a45d7428385fa 0x1f1624087c48cd7 0x1dfa588c7950f7d 0x1e2a58dc24304a6))) (q (q (w 0x725d7c24304a6 0xa7a5d8c24304a6 0xcac0504bcb84ea 0x2f5e120829f0646) (w 0x31e28980c70a79 0x144e33d87ed162d 0x1b42111c34d0445 0x123c01f431b8636)) (q (w 0x58405b8a4e97db 0x30660958c1582c6 0x30640b1805f0fd9 0xdca2a3c12b0a8e) (w 0xcfc69b47ed87e2 0x6ec29d48f191e2 0x30961fa88869837 0x1eaa042c0b10109)))) (q (q (q (w 0x1a1472140b1820a 0x31b640a89650972 0x34de034848d0971 0x359613c8be714dd) (w 0x35d6513810508fd 0x3676079812502c5 0x14c26e4c54d128d 0x1341218d9708fa)) (q (w 0x41c0b183771b8e 0xd141d580691b3a 0x367618c89ce9b2f 0x35d268acd150ddd) (w 0x4ac6a78547149a 0x92c3ab45478756 0x192c35a4d4f84be 0x35d61a3867c8d6b))) (q (q (w 0x183c140c21b0501 0xd1c6f4460f8c26 0x37a618e8e289bc7 0x38f6022804706fd) (w 0x35ba574c1d315d1 0x9641bc4d6f8b4e 0x394e5c083829c87 0x39ce125825f0f55)) (q (w 0x26ca73bcc0108a1 0x40c61449b386aa 0x39e61a9867c9853 0x146c24084950021) (w 0xdda17cc2f90a32 0x125633d851b1a9e 0x39f6416822b06b5 0x3a2e1db825506e5)))))) (q (q (q (q (q (w 0xdec1ba834b0371 0x2cd274eca431072 0xb2403b4e9f931e 0x6540cb80ed09b6) (w 0x24438586e502ea 0x32fc056887f0de6 0x34e443f40778bb6 0x338a0bac6ef0da2)) (q (w 0x3cc1bb41978a32 0x7340ba42c98696 0x115c478831a89b7 0x1ae218dc99d0e7e) (w 0xc5c53446b98c9e 0x21fe0828a1a8dcb 0x14c24ffc40913fd 0x123459d8cbf9c1a))) (q (q (w 0x123465f8ace99c7 0x348449e8cfe997f 0x19146db493d9952 0x3fc6b54d3993a6) (w 0x35ae2a9883081ff 0x39026ecc5ab1bb1 0x14543d64e0d84ce 0x192435d4515905a)) (q (w 0x31a61dc8c689c83 0x11ec23a85f71235 0xd141cf8a6c9d47 0xd141cf83749d4b) (w 0x9341a584fa9d4f 0xee45b6837504a6 0x16fc7204ea9841e 0x2ff605c8bfc8b7f)))) (q (q (q (w 0x39061f6825b06e5 0x2ff64508bfd10bd 0x220a3f6c3470fd9 0x23ca755c8db073e) (w 0x77c3774ead8682 0x96412387569d5f 0x94c27d4eb190ca 0x3ac6758824d0486)) (q (w 0x21026a7c2551a9d 0x2202759c86b07de 0x27415e4eb58372 0x3ae606883e29d6f) (w 0x227407fc24d01fd 0x20e41ba4ebb90b6 0x1eaa75ec4070a1a 0x120a75fc259048e))) (q (q (w 0x18c0b34ec18442 0x62e2c4818a9d87 0x37a762cbcf1d69 0x6206fc12d02ee) (w 0x2a02096c5a50b6a 0x6b20bbc1ad00f2 0x6ba763c17d025a 0x8641364ec9930a)) (q (w 0x313e0e78c4e9d97 0x621ecc3d90351 0x22526d2cda50106 0xb0c3294ecd8c92) (w 0xc7c18884da9d9f 0x267439f844f08a2 0x3abe0e78eae89b7 0x3b461e183b91045))))) (q (q (q (q (w 0x6cc769c07f0f55 0x3fe1db80fe9dab 0x226276bc1df139d 0xc8c0504ed9963a) (w 0x3b760ea89a89db7 0x2820ecc1d908ad 0xd7276fc04d0262 0xfc46124ee1867e)) (q (w 0x3b8e031829e984b 0x3172772cbc51075 0xd246f84c5d868a 0x392e1a68e4a9be3) (w 0x35ba24dc3fd0935 0x37452b4d6f8b5e 0x1f7606e87dc94af 0x117a3b7c5ed0edd))) (q (q (w 0x155c564445f87f6 0x371e1db8dc69593 0x3762566c56f1599 0xd4406f4dd987ee) (w 0x36fe06e8dbe81bf 0x9f259cc5631671 0xeac3fe427d869e 0x5600a8bd68ffb)) (q (w 0x3aea5ebc3b71d39 0xfcc7634e9d876e 0x2be606e8af89d77 0x1d02457c0dd115d) (w 0x364c11a474181ba 0x69600581a4846b 0x235a55fc3f3157d 0x37414448d781ba)))) (q (q (q (w 0x2d6e06e8b5a8513 0x38b249cc6811271 0x37476e4e2d874a 0x1de17480769d8f) (w 0x8d2720c3471c81 0x1a7c1634235869a 0x3a5628b8e94858f 0xe0a76acab11da9)) (q (w 0x3ac41bd4ee78ce2 0x4400d8c2e9dd3 0x3bb61268b589dd7 0x115a5fec8a117fa) (w 0x314e0ea89e918a6 0x3bbe081825f06ed 0x3bc608780fb0f5d 0x3bce07c810b0f5d))) (q (q (w 0x25dc514ca291669 0x2bac27586e89deb 0x1dbc00d4aeb832e 0x3a4c29a81050902) (w 0xf423e4ef78a32 0x296c43f8c949df3 0x2c277dc48d10ff 0x168453540b181ea)) (q (w 0x3bf605c8b7694d7 0x2dda63cc64518f1 0x3bfe1bd83730692 0xd1c780c3ef164d) (w 0x393c07c847c9e07 0x43c3bb4f058a5a 0x3c267278d729e0f 0x72687cd0f165d))))))) (q (q (q (q (q (q (w 0x1cd2785c0f90216 0x42c0d94f0d90ea 0x3c16782852e9e1f 0x39de0ea80e91ced) (w 0x2f72788c0e9115d 0x1c4e67d871301c6 0x4844d687791a1d 0xd341d18f0097bb)) (q (w 0xe1e1c387589a1f 0x2492789c3ef13b1 0x3b221ecc07907b2 0x27c41c749258106) (w 0xd341cf8f00871f 0x191c31b87729d93 0x6cc75d8ed29e03 0x376a769c0b907e6))) (q (q (w 0x16447804ddb868a 0x43c07d87aa9e2b 0x3c4e1a38f129e2f 0x3c6618c823914cd) (w 0x1e2a78dc5a71165 0x10246bf8bf3041e 0x14ac6f1420f8772 0x5f40dc4d7f87e2)) (q (w 0x3c760868f13035a 0xe3e1a2839f071d 0x210a769cdb11da5 0x221a78fc3ef07da) (w 0x3c7e78f884507e6 0x3c86420840510c9 0x3c8e33b85ef1e11 0x393c29684891d21)))) (q (q (q (w 0x347c51982cc9d23 0x3c962f6811a9467 0x3252793cd6f0d6d 0x123412a86031e4a) (w 0x19dc535897c9e4b 0x3ec7394a6b8ace 0x3cae12683c89e53 0x296c29985ed1b61)) (q (w 0x1f12796c48d140a 0x3cb41228db11b4e 0x369e24688151b12 0x17f2796c12112a5) (w 0x29ac4be85191abe 0x29ae24685af0ace 0x2c4a77ac2391de9 0x1b32797c3450742))) (q (q (w 0x8dc1b14e7d9cfa 0x5de0bb81b09e63 0x1762799c31f139d 0x26fc70945d98b8e) (w 0x8ee11d85f69e6b 0x217a79bc6470d5d 0x9c03a4ec59d8a 0x282a013c2cf059a)) (q (w 0x29ca79cc913100a 0x97c1bc4a7397c2 0xc043624f3b8212 0x4247214f3d87b6) (w 0x27bc6ef868c8213 0x1e943d38e43937e 0x1e9618c86410cce 0x1e9e5058cf118c9))))) (q (q (q (q (w 0x2b82632cc811141 0x219443e86810c8a 0x24b479c4c8190f2 0x6dc0dd86fc9e73) (w 0x1a7434d87a68dfb 0x2a960db8aa48f4f 0x1bf279fc31f13e5 0xbb401346fd837a)) (q (w 0x2c46588868c804f 0x3baa7a0cb8f12b9 0x77c7994f438032 0x3d0e3fd8f429e67) (w 0x3d0a7a2c3010cb9 0x106446d4f4799ae 0xde479583749e93 0x140e28185da9e57))) (q (q (w 0x34b27a5c06f0dbd 0x2be2696c735135a 0x192453d4f4d8672 0x193c35944eb89d6) (w 0xcec57c4f4f8b66 0x114433487629ea3 0x1d6c721875c8ec7 0x390e18c8641089e)) (q (w 0xdfa4d4c1e31351 0xe7c3f0437f85d6 0x15827a9c3451b26 0x23622b0c345049a) (w 0x1aa27aac8f315f6 0xafc11249c5938a 0x3d6657d88689eaf 0x26fc7adcd0b165d)))) (q (q (q (w 0x113c3ac875b135a 0xe4a7aec3190c82 0x19046504f5f887a 0x127a650c69f17d6) (w 0x70c2234f618f12 0x2f763448bdc9ec7 0x1a0c7b2c1e31b39 0xce419d88c29ecf)) (q (w 0x1af418384469ed3 0x111e3608c430386 0x310e5ce80bf0bb9 0x3dae52880b7054d) (w 0x11427b6c6231101 0x19c438249a5934a 0x1d6c4d689bf0706 0x27043574f6f8eb2))) (q (q (w 0x1976304865c9ee3 0x24927b9c51d0a85 0x4b45e78019087e 0x4843a0412d82fa) (w 0x249621f8f3c8e83 0x3cf60d880b30359 0x2f3c1f0843f0579 0x8746c142bd82fa)) (q (w 0x261419583d89b07 0xc0416e43d98142 0x2f6a180c07f17b6 0x181217fc07f05fe) (w 0xc0435f4bdb9bde 0x8f469a42ff85fe 0x35c42aa85428603 0x251c08b812112a6)))))) (q (q (q (q (q (w 0x52418c8b549a6b 0x257469a88a116ab 0x3dde4d787dc9eeb 0x5f45224f7988a2) (w 0x3c4c11381b9059a 0xb3a522c3ef068e 0x1c9436882b5014a 0x33bc20f84210456)) (q (w 0x38c7bc8b351cfa 0x261c4df8a45117a 0x2d5c3ad80230e56 0x3dd418c864108ae) (w 0x247c49988130796 0x34d44508971128e 0x2ba052c8d912ba 0x33dc4ca84d700e2))) (q (q (w 0x8dc34e814501c6 0x33bc20f84210456 0x3de459a86a9133e 0x26fc52286af117a) (w 0x1d6c3af872b130e 0x29418c864108ae 0x23644b8895d1a6a 0x247c44089471142)) (q (w 0x2eba038c8131266 0xee45f98eff164e 0x2502052c3ef068e 0x27f47bc40af96a6) (w 0x22da392c121028b 0x182c27b4a459eba 0x484333841f070a 0x25343d084d71eba)))) (q (q (q (w 0x1a7468386cd132a 0x8ac11b80e101c6 0x2cd44cf8cef0d52 0x26b44c389bf0de2) (w 0x163c3ac875b0ebe 0xce418c89f908ae 0x202444d864101ba 0x257c45c8917125e)) (q (w 0x234a26bc0af1992 0x135c27bc8cf1992 0x332443d460b814a 0x1c430588770f43) (w 0x35c42aa852e80e3 0x26b40868b2f12a6 0x11447bc8759117a 0x10641a08d350b62))) (q (q (w 0x182e4a388d912ba 0x257c4698afb1135 0x233c57d8948975f 0x3bd44a74bf3912e) (w 0x2ebc6648bf29ae3 0x1c4479860b175f 0x182e1f78f1c80e3 0x39f4227830b189d)) (q (w 0x3ddc4bb4bf38eb2 0x2cd411b8cf69dff 0x3dd64fe8efe9e3b 0x251c2d8860b117a) (w 0x25744508d350396 0x182e46c888100e2 0x1d344df87590589 0xb1634f8743135a))))) (q (q (q (q (w 0x22843058afb11e5 0xad2305c8d912e2 0x261c5f94f778432 0x1d0c4d680e301d6) (w 0x2fce0908dfd115e 0x22d45f98c87127d 0x2fce4948801121e 0x2fca6b8cd71116d)) (q (w 0x3c725f9c9fd1992 0xad27bdcb350456 0x138416782d3042a 0x190435786a90f4e) (w 0x1d743e687a79a42 0x3dec39d898f0e5e 0x107c22586ef0e46 0x24bc48b81df039e))) (q (q (w 0x4f4600444b9012 0x112c7beceff12ee 0x2941e58bf31172 0x225c68e889a8897) (w 0x112e27b81cb0896 0x112e2258e5b1291 0x112e2258baf11e5 0x112c43b8d1d10f5)) (q (w 0x1c603881cb0c16 0x1914228858f1ee1 0x238c4b28417152e 0x6e412a8ec502fa) (w 0x11241f783471e26 0x112e0868881031e 0x1abc305c58f0669 0x26fc4a38641152f)))) (q (q (q (w 0x26b459789530eb6 0xd040f184510eb2 0x298c4b24baf8832 0x11443ad89bf175e) (w 0x112c47984190d3e 0x251c0f185cb0276 0x24744e48f7a8897 0x298e210841f062e)) (q (w 0x3c044ca859713f1 0x1b340048d010d3a 0x3484115823701c6 0x261c4df8b35133e) (w 0x2ebe0f18d1f0eb6 0x2fce3ad89871ef5 0x298c1c18451023a 0x2ebc18b830b1a4e))) (q (q (w 0x112c45e80dd0672 0x247c45088d912e2 0x1c40f188131266 0xf6c6c189d88897) (w 0x2941f7834710ee 0x298e20b841911e6 0xd045978c0b127d 0x21dc05283b911e6)) (q (w 0x353c12582bc9817 0xaf6789834707de 0x19c46838b2f10f1 0x191435786a90b1e) (w 0x43405282bd10fa 0xddc1a4877e857b 0x9545078d8901ee 0x14c207bc10d0772)))))))))) (q (q (q (q (q (q (w 0x156428b8d07153e 0x3de08680f710f2 0x23cc54fc69f1c25 0x26b44df8c0b057a) (w 0x78c22887590eb6 0xee434c42bd94c6 0xaf44a488831817 0x2cbc07b889c857b)) (q (w 0x1a7c4d689bf0e0a 0x23cc3ac875b0682 0x228c43280a508a2 0x78c53182bd112e) (w 0xc5c1858f1c81ef 0x2cd45d7811d0456 0x24a448788b50fba 0x26b471e875b130e))) (q (q (w 0xaf60f184510eb2 0x2aec35586691ca5 0x156428b83350b1e 0x1d6c4df8759135a) (w 0x2eba531c1e308a2 0x37f449689130632 0x1d644d68e3d148a 0x291653181e308a2)) (q (w 0x1214108823b0011 0x339478287730232 0x165c2c88f6f0cda 0x1abc6ef86a90b1e) (w 0x22c445688bb0c8a 0x1d644d68e3d0f32 0x39d43ad89bf1a42 0x1f7208cc5590a2e)))) (q (q (q (w 0x156428b81191702 0x3d6a08cc759135a 0x8ee45d88b70c8a 0xce46fe89d3129d) (w 0xaf452281190476 0x1d6c4d68987137e 0x78c4fe84510eb2 0x63c38183348233)) (q (w 0xc241138e0c8477 0x115c59a814d070a 0x267439f86db0e92 0x4da15ec33901ba) (w 0x5f447183e31d6e 0x9ec3d880f906aa 0x338211dcd890476 0x2cd413dc98f0eba))) (q (q (w 0x23cc11d89670472 0x252409d84170832 0x121610f83568477 0x25543ccc1211ef1) (w 0x22fc4a481e3199e 0x46444188bf0476 0x466038844b01ee 0x8ee2dd85a91129)) (q (w 0x351448e4a45866a 0x84c3634a639a3e 0x267c59a80eb01c6 0x1d6c4d68987070a) (w 0xaf43e98a630eb2 0x291444c81210a9e 0x219444b81e30be2 0x374449888f0fc6))))) (q (q (q (q (w 0x112c07b88870672 0xaf608c88a300e2 0x267c59a80eb1c45 0x351453187d30e7e) (w 0x2652522c421083e 0x38c117869d0b2e 0x18cc38286af01d6 0x261c4df899f166a)) (q (w 0x227431c8a450eb6 0x224c44787e3057a 0x1c422580f7110e 0x226215ec1191146) (w 0x3de408b812116d2 0x46444b8887057a 0x112c03881e301ee 0xc646558aee81ef))) (q (q (w 0x21a446d80a50c82 0xc6430589f8814b 0x236c46781e30c82 0xd740718e7c8233) (w 0x1a6c305c76d057b 0x261c2cb85910ce2 0x1d6c4fc8aef154e 0x153c67086410632)) (q (w 0x231c0f1811911a2 0x236c44488cb0fd6 0x261c33889d28233 0x338418c875b15de) (w 0x222408c88d50c8a 0x165c305411991b6 0x348435486af0ce2 0x29408c88a68c17)))) (q (q (q (w 0x1c422580f71112 0xf341568c4e80e3 0x163418c8169089a 0x1b344b28d5f0a32) (w 0x3ac071822b0472 0x24cc4098dbf166a 0x251c4c98d35123e 0x1d343ac83410832)) (q (w 0x37f43a189ad130e 0x23cc45e89530832 0x11245518a95088e 0x63c3528e3511b2) (w 0x38d454a40a5928e 0x32ca07bc18f0d4a 0x375c1a9884f1b62 0x23cc1fb86bb1abe))) (q (q (w 0x46640a84170832 0x3bfc7968335128d 0x1a9471a89470232 0x9ec4ae4119831e) (w 0x8e459a40a5814a 0x112c08c89648897 0x236407b88bd014a 0x21da052c0711142)) (q (w 0x3de54a85bd041e 0xfdc5508cd71cd9 0x399208cc41911e6 0x4640f18f790242) (w 0x29407b88b5015e 0x2f8c45b411980e2 0x1a3c66485591172 0x337c6ac420f8632)))))) (q (q (q (q (w 0xc6459b444d9cf6 0x83e07b820e8d77 0x2562382ccc91299 0x1d0c4c3844b1992) (w 0x1c165fb87051bfa 0x1c140f186bb1ae1 0x1134107841917ee 0x4642de8aa311e6)) (q (w 0x46603880a501ee 0x29408c8a85119d 0x22640f187988233 0x1a3c66485591136) (w 0x2a8c4798419112e 0x46444b8889110e 0x1c603880a501ee 0x259411387390a65))) (q (q (w 0x251c33e85e718aa 0x6e412a89650c8a 0x23cc1bb8d990d3e 0x3b241a2839f021a) (w 0x348a052c947102a 0x26840ef841b01d6 0x31c422b8977138e 0x1f4c3a5899d0e7e)) (q (w 0x190418c86a90f8e 0x2e0c479869f0676 0x22f448f89331026 0x2964508971014a) (w 0x26fc1ae80eb0c15 0x1d6c338869d130e 0x190418c8ce115de 0x83e41682bc8233)))) (q (q (q (w 0xaf63b6869d1a01 0x29603880a51101 0x3baa226c409071d 0x10f42df8dd7179e) (w 0x17fa2f3c3f7069a 0x89c0cb8a931abe 0x369c4f989a101c2 0x261c0f183190b7a)) (q (w 0x113445e8ce10eb6 0x179c479895d128e 0x179e4a3881514d6 0x159c2838c971269) (w 0x1d7418c8e610396 0x2e0c47989a1131e 0x28ca283c239128e 0xfdc40182ab0632))) (q (q (w 0x23cc13d89a08c17 0x141c4ae82390c16 0x113445e85e712ca 0x2942de8c09128e) (w 0x1c444089471142 0x9ee0388b67014b 0x11362dd85a91d35 0x14ca283ccc910ed)) (q (w 0xddc24a867d0bf2 0x219c1d18345021a 0x26fc357858f0232 0x141c43d8ce10eb6) (w 0x21dc3ef886f10e6 0x4958c82 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(8,14631403653),(10,55616971036922052972101768),(12,14631403667),(13,14631403683),(14,1008895386771816544),(19,49851485795126144282287151867448492048),(27,8117526757569056579717),(32,89070240825351),(36,21878194247),(37,95668116070537),(42,84628386437713650757320721),(43,1188963496839159812),(44,1188972292932182020),(45,5030493195932348730587519055364216),(53,756693258285949060),(56,631404432506723498298645479449),(59,1186364371467711703749784309651682463020188205875874771498514654576646),(66,918828891447042180),(67,918828893057810573),(72,14351918195407746891782),(79,846779546229547167),(80,95668115996806),(82,631424379782747139680028131353),(87,16711843936),(88,9150544416351278243960),(92,102815948365981),(93,941353488532947089),(99,103367511405016790553763859),(102,3501383072076922303766703468608220092350824471),(107,117658147291287),(108,963870387829194903),(109,124256760553619),(110,974901),(111,7748456757111532191891),(123,1139547607070384168),(127,815246651652546713),(132,6936791021115491459205),(140,2535541384400568912232851265757190),(141,7859128224800230776966),(143,887309743919513732),(150,5172571587842248366267507108110470),(153,819742003801809042),(154,963857191877664914),(155,963870386419859607),(156,963870386419851410),(162,9408132241807777202198),(169,455615133428830169469295992983),(173,8006711184589094887577),(186,51177326554227825285614408649511403526),(187,4462595634781988683334969405374598),(189,990912328638914717),(196,539800194809827224721590304914),(197,995397782834741403),(198,465521675725584822268471689356),(203,1139531116745236628),(204,2157966244430632154888174609812821192214690106926539259908),(210,534847829968333896031388483717),(220,9150400305012298367096),(226,1031438677166071941),(227,472949921383446610264605212812),(232,84628386437721347741392904),(236,1441187618107924497),(237,12986944727638819971089),(243,1947304454500553425822304321011718),(248,88521357598816),(261,1008911880453062808),(263,983017480915911197966957854724),(273,69520245237368733740368022),(282,6899911046515465175184),(285,995412627181248556),(306,564556275143456272935235420292),(310,10847144907794660253730),(311,14647174191377277050914),(317,631401410081493997283451404313),(318,8523359633541422145688),(319,114362498195589),(320,1076460377775333541),(321,126455314186407),(322,1035927981531660455),(324,15975173135896802664489),(345,2531773935528423506101384423571959977234200415936241074182),(350,980563363679048020811141709890),(354,93998594453823910320685101),(355,13909408013969573388314),(356,828761848245592211),(368,9298226492170550214820),(380,65289853522527713026613382),(381,1076457628526428294),(383,5172479970607491906299768809431173),(384,119989614136321549866778630),(385,8338788606713825362083),(391,1441187618846269481),(397,589382020818824303714407374620712511971334),(400,1582186420220897410657437207363590),(408,797232803100295327),(410,125908847091925),(431,1387138925356941332),(447,11437260579116543205398),(451,1445689568937689110),(455,74961259975859756508455032),(492,2509093841803673842805686148230605094289309830),(533,58337570662409229239976070),(534,69823915515782244624154758),(536,58337423101966889293914246),(541,842274297670394025),(547,77077323026175907593666742),(549,1387164214258737197),(550,1008927826861334624),(554,9408879932815281930392),(559,7121271974851029213238),(569,89070240825411),(574,887298196832829572),(575,109412279795844),(576,950348591616016516),(577,1022406185653944452),(578,6863008549520194969746),(579,178125984538628),(586,41376866493741577832371698545555996697),(587,125907840114821),(589,1139516820744904867),(591,1576312652513886238),(593,15436792007),(602,9187347846801680384164),(605,89070979195029),(613,14942340130748496445506),(614,923326993851793540),(616,986377388634980484),(617,89070240825423),(619,5111783768667793061212578082193433),(621,8782533445845597685855752194072582),(626,136901479964825),(629,139103724937421),(635,136901412257846),(636,123159329734800),(637,774708206148550700),(638,26296534919090384597655577),(641,12986944727638819995665),(642,1513262256791060496),(643,136904298528808),(646,1139511872942612643),(649,7969961814379738636420),(650,4605644272168364631723755325084682172206465028),(657,136354743484457),(661,1139530017032077461),(675,65289927318509007827837064),(676,127008023134358),(687,77078208492409444191510680),(688,846777347407716521),(690,8523251546599669833878),(713,106389051204313617468227613),(716,12986944725439058542621),(731,1139532215987470364),(735,1139536613564973213),(737,103367511445551387431854150),(739,1576312102422495262),(740,139102919499930),(744,14020088505352818663457),(748,7140274767832659691373938421792798),(765,626466878999102131233380147348),(768,8707903660212067082409),(775,8523413684433464918181),(789,1022575348745992497062811754541),(792,7969822188495894118545),(793,208915598762085),(801,1711436584656314445),(812,16711688345),(814,16040444007),(815,9335169524311380041848),(821,783714856385847430),(826,15532708014095745040434),(834,8449437548707067486344),(835,119860458881048),(842,136903694655657),(843,136903694753961),(844,16711852216),(858,139103590375597),(860,1139531665762648237),(867,2028404381750012634529708617285636),(868,14499438098204019703812),(869,1825580282690812405835944039596036),(870,14647012050793696116740),(871,262472305979671133941301526556),(872,14610172612439680614406),(873,15089787958356128956422),(874,209465086230616),(875,207262304305184),(876,3481897),(877,3547417),(878,15237708729900702588978),(879,23575750763100529028571140),(881,3252489),(882,36573252963063720784953361),(883,3219725),(884,119860459012136),(885,3350797),(886,15385134061506068627506),(887,14462598659850004201478),(888,3481969),(889,14794640053176776130566),(890,6899897532967468376212),(891,3514711),(892,163418362088262686699541282820),(893,3252501),(894,292180448849484065349640069140),(896,3449113),(897,121510330073116),(899,3219739),(902,3350811),(903,3416349),(904,3547421),(905,119997251088368065889640454),(907,3219749),(908,3252517),(910,3252519),(911,11843273600171703156777),(912,3547433),(913,3219755),(914,77072231026665651255377945),(916,3350827),(917,3416365),(918,2531629),(919,3481901),(920,3547437),(921,869292046472691846),(923,37783396389402547207905321),(927,3547445),(928,217903743338447538825491324948),(930,3449143),(932,3547447),(933,3383611),(934,3416379),(936,3547451),(938,3350847),(939,756693807639068712),(945,4538444026070335733792),(946,14499618272979467206722),(947,3252549),(948,3252551),(949,139648849559684),(950,14610298737421724516418),(951,1031441426414936227),(952,1026909785281298532),(953,15053020595190753755202),(955,729668911339962396),(956,3383639),(959,963859390498111574),(961,855785096552456355),(965,116559105376388),(968,37782916796574630708224025),(970,3514721),(971,810737003167514676),(973,6789194545578265084037),(974,3481957),(975,864780198695960640),(976,1121513416478687272),(977,94569275269164),(978,37783396470467342312677421),(979,2329632701950890040981961524386759869124297402620387205126),(980,819744202422255670),(981,1116981777828708472),(982,15237560108916392214578),(983,729666712316706840),(984,1134996176338190460),(985,4612172439626294001684),(988,13909281931324297969696),(989,959370085192925212),(993,11419197076555677939049360733958707010131013451780),(994,66498779121444518171295876),(996,16711688361),(997,14631469260),(1002,8080516166485946712196),(1004,66801232054392092378579076),(1006,1396149973036736534),(1010,990909029164671124),(1012,4320608862524291282464005604655240),(1014,1139513522411446436),(1016,837758600931737658),(1019,119697676230353639839383581),(1020,1026913082406707240),(1021,14631403655),(1022,9408663734191557648528),(1023,9408708775686597656746),(1025,1148521271623344298),(1029,986391685037916307),(1031,1067470223769706644),(1037,125354527105048),(1046,14647012061241271173124),(1052,9150400301163202388088),(1063,986391134744920196),(1065,119860458913820),(1070,206718655995932),(1080,77077839386373590229467290),(1082,1860053724232704050),(1087,69218973125751846554771590),(1096,2548021),(1098,119860459044908),(1111,279253417023684628),(1113,119860459110452),(1124,1008923974476701785),(1126,118211795853469),(1131,544983936980459539),(1137,7859114700806403817619),(1139,119860459159610),(1144,119997251088368065889673222),(1145,12483231802),(1147,67705823328126532246773849),(1149,119860459208768),(1151,119686534126683053747314694),(1154,7822198702908191817874),(1158,8264961083725065166902),(1160,64683508779089959310008409),(1162,76170185836009530773053573),(1164,123709756711066),(1166,517249968874847473924858459855352206852102),(1168,554626153516774707917492453380),(1170,1148521271623303343),(1171,117659959255191),(1173,1441205211435089945),(1178,136354073247864),(1180,4464503914742642090009),(1182,34714232175998011382568290275386300969195655241734),(1201,15302344762),(1206,93696104699460626340290579),(1211,175926223028269),(1212,1441187618846335021),(1213,15436906617),(1214,1031445275444158674),(1215,963853891261964377),(1216,846844682201284956692020650015),(1217,103366736637259346346434585),(1218,1013405584475791494),(1219,3416373),(1220,3088693),(1221,207266331328604),(1222,208915598770235),(1223,3449141),(1224,139104060186805),(1225,139104060448981),(1226,2150158270771006118228631549427716),(1227,77076068507949713904205980),(1228,767587811868264345315175751730),(1229,136903762018390),(1230,3547457),(1231,169328482099220),(1232,169328750534692),(1233,262469585527588075253608267780),(1234,154485746286624),(1235,3088705),(1236,36574359911841474718187545),(1237,1026915284316102803),(1238,3383607),(1239,2629943),(1240,16711590057),(1241,124259512311955),(1242,16711606453),(1243,7121298999747328475305),(1244,3088695),(1245,136903493353625),(1246,136903493345433),(1247,3416445),(1248,3121473),(1249,37783433305410892592562201),(1250,4612235516959917588512),(1251,169328750534676),(1252,3121461),(1253,37783433354950488090910740),(1254,20771662187728112083574090005259632685),(1255,4464643538976615301152),(1256,139104060350560),(1257,1387164214124494893),(1258,125358687854678),(1259,106390084249006641569308697),(1260,7859159751647963676829),(1261,77072599961546025733398548),(1262,990910679572750483),(1263,3121467),(1264,17114341559),(1265,208923115102330),(1266,154484940767252),(1267,118761685950662),(1268,1441187617638162457),(1269,130857387729062),(1270,124259109585043),(1271,3449209),(1272,959370087072440467),(1274,309521886043776935682948923472),(1275,136903493329049),(1276,4612172457769041264672),(1277,1148520721666203798),(1278,2089023),(1279,139102516584605),(1280,140200014446650),(1281,125908175700131),(1282,1031443625975373988),(1283,64684320575458385446764690),(1284,138554371711148),(1285,2150158270771006118235229424582662),(1286,115460667646115),(1287,136903627808952),(1288,125907236061347),(1289,136903694672053),(1290,833265447134494760),(1291,139102986444981),(1292,8412440461270913384512),(1293,567045152502920110435027959940),(1294,116559910781072),(1295,14563876984),(1296,833258850064728116),(1297,16711614617),(1298,8412530542063915925548),(1299,7859141721854412218504),(1300,176475307679780),(1301,8449401514412490408072),(1302,1031440871222247452),(1303,7121258459103539544200),(1304,846777897163366547),(1305,267424367335060721241883443225),(1306,127008962699430),(1307,139103590424749),(1308,65289853454972069885542548),(1309,990912329042010260),(1310,17114341563),(1311,1031427681110368419),(1312,9408708775686597656730),(1313,846777897163497635),(1315,869292046204256390),(1316,1031448573777313925),(1317,37783433354926297895436300),(1318,828762948092846230),(1319,6789226075724264423568),(1320,105015240040582),(1321,1441187617906696224),(1322,869295345141883030),(1323,1396149973036736550),(1324,7969723103255637049476),(1325,125909249728676),(1326,77077544292515455434113174),(1327,208915598639163),(1328,972894630654935187),(1329,517282369375199245499814467817048390180870),(1330,1040450275608510614),(1331,2398315446753187569689),(1332,4464508418342739378208),(1334,9334881263146218397865),(1335,8523220013705361301640),(1336,127008962543780),(1337,9408681751339047674018),(1338,1139547059462307960),(1339,1139536614974136489),(1340,1697887299645505556),(1341,129757876101316),(1342,139102986444973),(1343,9335034389382376636596),(1344,56826413405900393277423750),(1345,8117526774612627718277),(1346,2040021),(1347,57430728741759516167766150),(1348,1148524020670529670),(1349,1031448573777354885),(1350,124259244089522),(1351,1693419988264427607),(1352,139102516682909),(1353,1022438076189417620),(1354,139102986346653),(1355,14020556938545722269804),(1356,6085460710890110692861538700902412),(1357,7859033637662579933320),(1358,16711491737),(1359,208915598368813),(1361,139102516633757),(1362,10330573032681254363156),(1364,7121298999747529793705),(1365,1139528917520195737),(1366,959372835784401053),(1367,123709890945237),(1368,9150314730021503279224),(1369,1148522920890466438),(1370,11585104753182225391642),(1371,129757741859029),(1372,959382182505381981),(1373,208915598639155),(1374,855787295844180131),(1375,463042169349179571497212215443),(1376,860289793879400594),(1377,5030493192607359946244923663122552),(1378,169882936098924),(1379,136903694753973),(1380,1040449725718257817),(1381,69822587350213336656715910),(1382,117112082473093),(1383,127008962683044),(1384,990912329042010308),(1385,169335864074290),(1386,69822587350213885338714246),(1387,1139531116543770772),(1388,120411020517574),(1389,8449599696438547857613),(1390,797232802361991302),(1391,8523427187535832834217),(1392,4612235524110300315736),(1393,193137688850243785514731831302),(1394,869297544769216676),(1395,869299193029795985),(1396,123616244075262640916799494),(1397,626472923812681157563156430888),(1398,207261499015204),(1399,37783433354953237272592409),(1400,208915598770275),(1401,1396180759362289671),(1402,4612235516959917588528),(1403,4612172442925231693872),(1404,544983936980631572),(1405,562985691509088301),(1406,11437445230550093021225),(1407,1387141124380270633),(1408,217897094246408121622296969236),(1409,125909249327237),(1410,3514649),(1411,36574359871278289061593108),(1412,119859250946199),(1413,12483649703),(1414,11585325460900047896602),(1415,4462669911486872350414054800654482),(1416,194071923441752),(1417,7932955736791659724953),(1418,175926222888992),(1419,7969961829224420925593),(1420,1441187619047448601),(1421,7896021708000048857174),(1422,968375087236694163),(1423,8449455562006669402260),(1424,8449478083853298319529),(1425,16711688373),(1426,8523251547150365376681),(1427,7859159753297432559773),(1428,136903493230745),(1429,136903493427353),(1430,8449478081654275063981),(1431,11437373172956055093273),(1432,7896035226495780937880),(1433,136903694753975),(1434,169328482099236),(1435,26296534919090384597680153),(1436,1040449724577292441),(1437,65289853454974268908798100),(1438,17047519353),(1439,57430876315714855898464410),(1440,1013427027301343380),(1441,17114259615),(1442,990910129817403540),(1443,120960709206164),(1444,1387141124380139545),(1445,8523427203480563409065),(1446,17047027833),(1447,17047396472),(1448,11437512780696078565398),(1449,2040033),(1450,26598766310931001180864532),(1451,26598766324441800062976008),(1452,842272647731773588),(1453,2398355982999265525792),(1454,26296534932601183614009369),(1455,16020111928430140967780360),(1456,7121289988698977632404),(1457,1711436585864273949),(1458,1711436584387567645),(1459,16711606441),(1461,125358956970084),(1462,9187325324954447413396),(1463,92369782481033),(1464,66497450946868960168149137),(1465,206716306989143),(1466,828759099802173593),(1467,99516675235989),(1468,828759099802173585),(1469,66497856896837421186056339),(1470,1040434329870999715),(1471,136350716960808),(1472,118761685925911),(1473,17114292407),(1474,1148544913740521641),(1475,4612231004565740625940),(1476,4612235524110300184664),(1477,136354743648359),(1478,127008022913177),(1479,123156577591392),(1480,828755251310133401),(1481,208915598639149),(1482,990909030104359060),(1483,140200685731974),(1484,169334790332466),(1485,123709554950289),(1486,1148522920622030982),(1487,1387138925357015081),(1488,1026913077574344741),(1489,100066833408054),(1490,55617339931263982684496008),(1491,11806353092075116109849),(1492,1040457421158719657),(1493,125907236061293),(1494,118761685459091),(1496,8264956589474239889504),(1497,117659958976631),(1498,11437445230550093045801),(1499,1026915284315185189),(1500,1711498158918287452),(1501,41209982844859937989801820252569600152),(1502,15301927033),(1503,869299743993495686),(1504,127008090284182),(1505,106115422715932),(1506,92369178271768),(1507,7969822195093433688212),(1508,106115691372688),(1509,55617340003333672759754888),(1510,104465887019143),(1511,855787295844049043),(1512,954846687443263509),(1513,8449410519962276364451),(1514,125355600846888),(1515,9150431836807028220024),(1516,36874525160252848241590292),(1517,69219342083151319486726307),(1518,124824837894019089818902553),(1519,130857387704535),(1520,131403183644834),(1522,11438129791437348683801),(1523,8523427179288354660498),(1524,1121514519011147974),(1525,1441187619047579689),(1526,7859051647112414560389),(1527,129757876101325),(1528,262472608100405034160608231430),(1529,436935520438219113282029860899081032957958),(1530,846777897163530403),(1531,2040023),(1532,175926223028265),(1533,1445684620799877161),(1534,74960300713635025544118300),(1535,136354744041592),(1536,176475307679764),(1537,9335119980317432512564),(1538,175926222970927),(1539,1121520017039089824),(1541,136903493329065),(1542,837735505751171127),(1543,16711688375),(1544,125909249466501),(1545,129757876101284),(1546,65288783485265699161686164),(1547,1008892082800304153),(1548,65289927187904619238072468),(1549,846786653651262990050518360095),(1550,15302557737),(1551,2398315447853504561184),(1552,129757741859021),(1553,136352395354232),(1554,1139514622123343916),(1555,14610312254268725903426),(1556,6936804533563640979589),(1557,1441187618846138393),(1558,1585320401054588960),(1559,801729803912790148),(1560,1139514621720625180),(1561,614076294861681134167680811156),(1562,869298094457921684),(1563,1139514621720789020),(1564,1261056276323049479),(1565,1441205211435089949),(1566,869298094457921700),(1567,9150580473189266333816),(1568,819754096349077556),(1569,631417430230437538056988008582),(1570,1441292072853545001),(1571,138553096503420),(1572,9408708773487305965718),(1573,1441187619047464985),(1574,1062975419295498403),(1575,119686534126683053747281926),(1576,124259512541362),(1577,11806690918673359806489),(1578,121510330343571),(1579,564532698138107373520033136656),(1580,425883413369146834369548369936),(1581,1396215947962236935),(1582,99517815881782),(1583,1585320401323098191),(1584,8449478081104518152220),(1585,869298644078395420),(1586,9150652539580336504876),(1587,1441187617638129681),(1588,75262569062026832405233688),(1589,136354744041512),(1590,41210449360086653717811972865256259684),(1591,386269332112014665571836854288),(1592,96725650673923516201844767),(1593,229256563753019),(1594,7896030721796641939608),(1595,66497856833787026402869393),(1596,309521885785522502704942096409),(1597,124259512262803),(1598,37782658542144952981594137),(1599,1116992225403764856),(1600,4624919279959403911872482791587880),(1601,1139532216055283766),(1602,8449455563656137965612),(1603,16711950551),(1604,8523413684433464918178),(1605,169882935853115),(1606,4612235516959112183844),(1607,4612235513110821486633),(1608,7121294495048188510236),(1609,1022435876964696212),(1610,1031443076219175060),(1611,1013430327178862752),(1612,819743653069250706),(1613,118211795894470),(1614,1121499123700572329),(1615,17114341535),(1616,4611978786491987238953),(1617,4612235493320216125472),(1618,1139537714687090857),(1619,1441205211435089951),(1620,1441205211435032607),(1621,1135009372893569078),(1622,959382182505422996),(1623,139103322153148),(1624,8449478083853298245780),(1626,990910679572963476),(1627,127008962560166),(1628,16711590041),(1629,84628386433217747979804692),(1630,124258908020883),(1631,69823915664425223462224006),(1632,9335083931726721204393),(1633,136904298897592),(1634,7859150744447635071034),(1635,2089190),(1636,16711950549),(1637,16711630906),(1638,6936876267617840779204269000892438),(1639,16711868629),(1640,7121289990348245041297),(1641,9150616477794412150904),(1642,11806353092076257017881),(1643,16980222140),(1644,139103523274924),(1645,2039961),(1646,139102919499964),(1647,1121522216062378197),(1648,1441205211434950681),(1649,69218973125747449649070214),(1650,990910679707459780),(1651,1582216129874555527191914881269764),(1652,1031441426414936228),(1653,65289853454972069885542553),(1654,65289927187888124550340744),(1655,25502392427),(1656,63140865323836744350787136037151031302),(1657,93095811537533775709380661),(1658,16711606425),(1659,419240837358325359305714266051415610802180),(1660,1013428677709660317),(1661,119997251088368065554096134),(1662,1441205211434917905),(1663,435579043897361967706576557386363226685446),(1664,980563363679120083354257047618),(1665,208915598630941),(1666,208915598680155),(1668,1711436585126076507),(1669,208915598770227),(1670,8302007727800892956829),(1671,9187437918244606222493),(1672,99517815881786),(1673,1031448574113259684),(1674,20771337609745775615846075549136060422),(1675,1072082673599152034199323746312),(1676,2535571098588731946571302363709446),(1677,8412553061708635938874),(1679,1441205211434975257),(1680,208915598762029),(1681,3434420939639401343435736071774076892465905668),(1682,517282369375199245499814467812648800165894),(1684,1121514519010910377),(1685,11437535316287005581337),(1686,11401236303289929605145),(1687,1878069770264682516),(1688,12483076154),(1689,7674737355152875118757),(1690,9150598436450484822039),(1691,8449581680389763965081),(1692,4612140932570844381229),(1693,9335169519912997552214),(1694,10883930309550351187974),(1695,139104060399829),(1696,7969822189595405746312),(1697,65288746528717261757423752),(1698,175928370536465),(1699,175926222757905),(1700,140203236270255),(1701,1693419988264427545),(1702,4612231007312170688537),(1703,1031423831544315944),(1704,7859141738347287961736),(1705,7859128224800969097373),(1706,5030488246590375301226297874907284),(1707,1013430327111540893),(1708,981896881436541108),(1709,8043699249427864813717),(1710,120960977117331),(1711,9335169524312118607992),(1712,828755251310133393),(1713,1148520721598955670),(1714,69823915515782244624121992),(1715,990909029164490905),(1716,1008923978503487577),(1717,954846692007223385),(1718,7084364974254185283648),(1719,139103053717600),(1721,544758907139085341769740632196),(1722,124258908332213),(1723,1031427131153162388),(1724,116561118855217),(1725,963875884916981809),(1726,544755279439118144216222564484),(1727,9335029899526711738549),(1728,1657456061760274480),(1729,1148522370128240805),(1730,1031425481550143621),(1731,1022438075987951764),(1732,1031441423998886021),(1733,6789194547778630516869),(1734,8523224525002576887977),(1735,9408668240540568248489),(1736,828762948092846143),(1737,101167352135815),(1738,208922041360492),(1739,7969952807180618244249),(1740,64383085249239957564981382),(1741,140200014643334),(1742,4464643538976615276576),(1743,17114644654),(1744,139104060088493),(1745,828762948696850591),(1746,66498963701488990584733843),(1748,130857387237539),(1749,824257699868868660),(1750,855786745887121574),(1751,869297544769233062),(1752,9150544416351546679416),(1753,1116993324915392632),(1754,869290396399902854),(1755,169882935984220),(1756,208923115102300),(1757,208915598770259),(1758,103367695912989924295893017),(1760,1031443076219551892),(1761,941344691298836612),(1762,4381530368342877960579801465110664),(1763,815249400431583365),(1764,1117009262330716247),(1765,8032626513990533241755717719015430),(1766,66499000599488434212601996),(1767,7010605019008093888666),(1768,8707894651364685750405),(1769,9297974259800998035580),(1770,1711436585126076493),(1772,9335038892430503157900),(1773,8449568153097066619037),(1774,8449599694786998206597),(1775,208915598860396),(1776,14020912673431214268436),(1777,1139513522411446420),(1778,123709488275654),(1779,125355600846948),(1780,1441187618846335017),(1781,11806353092076055748637),(1782,1387137825308483604),(1783,1067479020399337635),(1784,959366238043398301),(1785,127007687401635),(1786,17047519335),(1787,6789226075724599992467),(1788,824258248618221716),(1789,1711436586065584219),(1790,11437373172956055117849),(1791,16711852185),(1792,58160661639863601241189436544296140825),(1793,1135043460841013357),(1794,64382863906313925882445964),(1795,1135032458745421865),(1796,846779545894019135),(1797,959382729979379844),(1799,7969961830873554133145),(1800,1139534415078629557),(1802,1711436585125912605),(1803,208915598516253),(1804,208915598680141),(1805,20771398447066532342024390612902699014),(1806,284378992093234247449779208708134702832377378155773958),(1807,1121522215592165524),(1808,123615100264523036400721926),(1810,139102516519069),(1811,139102986395821),(1812,1441187618846335024),(1813,139102986395829),(1814,69822587350208937536323718),(1815,15503909077),(1816,139103053717532),(1817,138553297174556),(1819,9335119972063175688236),(1820,1031445275444158612),(1821,9150332724075624693846),(1822,170428463505415),(1823,1441292075001192473),(1824,1031427131354554541),(1825,4612231002365173940269),(1826,15827702749603867836436),(1827,1012654901366972714194714017796),(1828,136903493345449),(1829,842271546609270838),(1830,1139547059999383672),(1831,990910679573217413),(1832,93546062451159088094922321490890741462446933677228036),(1834,972890232608399496),(1835,175938973736992),(1836,125359358943328),(1838,119861130395734),(1839,69219120699712135027204243),(1840,1441292072853569568),(1841,1121521666104262752),(1842,16711843926),(1843,3434420939639604184864141953612790400483901444),(1844,954863738330300548),(1845,84628054283725385901481992),(1846,1139532215988355229),(1847,139102449410205),(1848,117661972742263),(1849,9150616484391481917560),(1850,118761685926023),(1851,2398355982999265452057),(1852,124258908332195),(1853,139103590588621),(1854,983017480915911197966488092676),(1855,9335169519913132531832),(1856,1139547059998924920),(1857,124258908332215),(1858,1026926276277436457),(1859,1139547059998621724),(1860,1013428127954256070),(1861,8449455562006669369497),(1862,208922041360443),(1863,981896882174345348),(1864,990911779286196434),(1865,125908712857797),(1866,1040457422434099362),(1867,65893984251321865720864930),(1868,69219341839938246098862212),(1869,123159933714528),(1870,68915450200581002192322588),(1871,231450889068580),(1872,15302557817),(1873,1603406818917769252),(1874,1139511323186798761),(1875,846777347407683732),(1876,9187325324954447282220),(1877,9297992278594801811496),(1878,102262634897459),(1879,118477608307068424572575750),(1880,815242252061605928),(1881,6973684503757633945628),(1882,9150400302811999830056),(1884,7010605019007892496531),(1885,68008977214817165452148883),(1886,626472620068435594633603653752),(1887,9150400307211321622648),(1888,1022407834921386116),(1889,65288783422205408773832849),(1891,36573252963067569612496921),(1893,10847144907794861588519),(1894,9335119980317432447020),(1895,130307430383661),(1896,1121498023382646808),(1897,41210631956251213171186702333485752440),(1898,41210530464962942217978345482055991416),(1899,36574359871296432546979857),(1900,55617339985314324970913836),(1901,6530926617748053295238),(1902,36574359871296433486536729),(1903,968374536876777616),(1904,169328347611155),(1905,55617081717386495296479377),(1906,136350717378584),(1907,11437535333329435811862),(1908,56826302738939602538954792),(1909,981896880899375238),(1910,842272647731814548),(1911,8449437547608159756421),(1912,7859128216003466666008),(1913,7859042644861767557144),(1914,3726535070953660391469),(1915,4645216558143371616924891262107782),(1916,887299847174111366),(1917,8449581680387482132614),(1918,842272647731716245),(1920,123315045777652445849600045),(1921,959369537316626589),(1922,66498890031626627358892166),(1923,64381978345502597952192540),(1924,66498890031626628634001542),(1925,8265100700813488201824),(1926,1391679362986172466),(1927,66498779238544706290942085),(1928,2287643992258494275606),(1929,959369537115160733),(1930,1010196855010560369844457848877),(1931,9150544426797242687608),(1932,3726535066005186781209),(1933,9335047913926362038324),(1935,851283137400242204),(1936,6973684503756694421532),(1937,69823841895464978548695174),(1938,69218973125743601157218438),(1939,139102516641888),(1940,74961850384259005312835704),(1941,5030513007506928803144281770623124),(1943,968378385771700377),(1944,1387137825308311557),(1945,4464643538976615112721),(1946,229256563998765),(1947,1711436584052170797),(1948,529870376669163829950157144080),(1949,8449455562006669271173),(1950,8117414155484147122321),(1951,2398342471099462352913),(1952,136354475606112),(1953,14631403698),(1954,16040902827),(1955,139102852186290),(1956,9297978736455878959163),(1957,1582141853170335893367583911518212),(1958,544983937114873876),(1959,139103322087597),(1960,544983937383309332),(1961,100617461751848),(1962,74960263824626288496746541),(1963,559605119375428575655932231843),(1964,55012323461460085367480360),(1966,37782141889194051502448665),(1967,9408681751889541742758),(1968,1801492633882411038),(1969,7084410014100092207265),(1970,36574359911841474718048281),(1971,36573585108045337215737881),(1972,102266795630643),(1973,57732997049617275503648902),(1974,136350717116517),(1975,97020909241572704186195990),(1976,176480005750876),(1977,120411020517526),(1978,9408132241807777308694),(1979,10994736881380318601255),(1980,2398355982999265476630),(1981,419240837358330313181934381312629085962246),(1982,19647332212729983657058329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c43d831915dd 0x343c1d188f31986 0x125443e864510ee 0x141c08c887a892b) (w 0x21bc3ef849510ce 0x1c413d888310e6 0x392444b427b814a 0x9ec03880a510ca)) (q (w 0x39ec66f86e884f7 0x33843d0449590ee 0x2edc1ad898f0eba 0x219c2de833b092a) (w 0x23cc5b3887710ca 0x29413d8b8301ee 0x3b9c354407180e2 0x1d6c4d689bf1bbe))) (q (q (w 0x3c92052c4510eb2 0x106447983470ace 0x166c4ae8d35014a 0x115c3ad89bf0d5e) (w 0x23644a388150632 0x25c432088a103aa 0x2c5207bc8a110be 0x267c13dc98f0eba)) (q (w 0x236407b88bd01d2 0x2284038885f03aa 0xb3c11682b481ef 0x1084369806f05a6) (w 0x1dcc7b78729083e 0x25743198ddf1a6a 0x16742ca872b137e 0x115c4fc875b0b36)))) (q (q (q (w 0x24cc409831915f6 0x8b632281d5123e 0x141e16980731e95 0x25c407b822d12c9) (w 0x1c445088d910be 0x25042ac894c81ef 0x21546648858845b 0xee434c80ae8ab3)) (q (w 0x156427b81d509ae 0x4646058844815f 0x21343ed88511086 0x338208cc85510c2) (w 0x225a26bc6411ee2 0x13de2cd84d71816 0x263c3ad87cd14c5 0x3a473b835d1a5e))) (q (q (w 0x1f8c27b88870672 0x166c26b8893111e 0x13de2cd84d71112 0x181a2f3cc0b1291) (w 0x255419a848d1412 0x299c4b38cbb044e 0x179c45f8f1901d2 0xc64670875d0e02)) (q (w 0x13dc4a488a311b6 0x1c407b80af0232 0x111c27e8952815f 0x16bc46c844911e6) (w 0xf5c36040f7928e 0x1adc4c98d5f1232 0x108428341198b5e 0x2d7c457872f083e))))) (q (q (q (q (w 0x259422582390e76 0x22f419c80e90232 0x18b435b80f707e2 0x24cc69a89930b5e) (w 0xc640ea894711b2 0x46673f894681ef 0x2594717861712d5 0xdfa08cc9470232)) (q (w 0x1bc1ed86df082e 0x18f451982d30556 0xde4113825512ca 0x39c47983f1068e) (w 0x2cdc4c08b5701c2 0x254c090854f1976 0x75446c89330232 0x1d643bc89ad0632))) (q (q (w 0x1d74380875b0e56 0x39e07b895d19c2 0x3c6465d8d3b12c9 0x1c0407388bd01d2) (w 0x3dc4ae8ce10eba 0x251c45088d910be 0x1d02073c0af00e2 0x3a42a580f793fa)) (q (w 0xdfe59b88f28233 0xf5e1dc8d7f0d25 0xdfc1eb81451089 0x78c66788570242) (w 0x210c42385590632 0x2bc073807110aa 0x5166438940815f 0x3a407b8b531ad1)))) (q (q (q (w 0x233c49f89b1116a 0xf5e5fb81d50276 0x15a445c80e901ed 0xf5a223c1d50a96) (w 0x2be07380af150a 0x26fc357859b0f41 0x21dc3208c530eb6 0x2bc42088651102)) (q (w 0x333c43b40e780e2 0x1adc2d38f4687af 0x141e1f8834709ef 0xf1443381190d25) (w 0x21e418c837f0a0e 0x754073888307ae 0x2204434884110ca 0x112409d80af10ee))) (q (q (w 0x2fc10440af80e2 0x150c2ef813101cf 0x166c4ae85550bba 0x1d6c4df86af0b1e) (w 0x4ec18c864108ae 0x217c0ea88a10892 0x4664b889470a2e 0x4c652f89c9138d)) (q (w 0x19f440a8f231b3d 0x363c4a38e4d0a2e 0x4642ab8345073e 0x1c40578881128e) (w 0x3c6473f89648413 0x217c4508209117a 0x1c40578119128e 0x1afc06b88708233)))))) (q (q (q (q (q (w 0x31d4208843d13f6 0x1fda104c38f073e 0x8dc4c389bf041e 0x190422b8a670eb6) (w 0x4ec10488bd0632 0x24cc40980af0892 0x22844a38881123e 0x464038885f03aa)) (q (w 0x159c784420992e2 0x1cc4ca437f8b5e 0x1e5416985930b32 0x1d8415782b10e56) (w 0x33842a78a330eb6 0xc6431e837f12ba 0x6e412a80c512ca 0x46c6cc8377044e))) (q (q (w 0xe7c1f88c7511e6 0x204c09d838f068a 0x75448f8933102a 0x1b02039c94712a6) (w 0x251c0398a75132e 0x464104885f1142 0x1ce05780711102 0x21da062c59b09ad)) (q (w 0x1cc057811996ce 0x1cc5b380ae8413 0x219c0748de0855f 0x15a44c389bf1426) (w 0x31422b887b0eb6 0x82405783190c82 0x1c442081d500e6 0x1ba2062c2af10ca)))) (q (q (q (w 0x125473d837f8b4e 0x1d7418c8e6087af 0xf5c5db8363131e 0x220c4da886701d2) (w 0x210443281d5018a 0x8240578071055e 0xbfc63f407180e6 0x217c5fe84051aa6)) (q (w 0x30ea039c24d0586 0x2be20c8b651382 0x217c6a98d8918fd 0x296a062c24d128e) (w 0x20542ab8f250cf2 0x2bda104c947049a 0x2ff403988f30612 0x27f405242af8586))) (q (q (w 0x382461d42ff9a6a 0xd1c5ac899d0236 0x1abc47987d307da 0xbfc4ae859b015e) (w 0x82470182af03aa 0x23644a38815049a 0x3a4c302420992e2 0x72c67c885e855f)) (q (w 0x15544fe8f791cee 0xa8217fc9471a6a 0x3de21ebcd611db6 0x267a24ac1e31702) (w 0x27f424a44d781d2 0x22f417f895d0aae 0x220403885170412 0x14ea104c8d9128e))))) (q (q (q (q (w 0x3b4a17fc5850b06 0x46a24ac5b10172 0x9341a38b5916fa 0xc247018af68a0f) (w 0x2ff403980c511e6 0x1ce4a389710586 0xd1c5ac8abd0235 0x105c20c88f307da)) (q (w 0x2942468baa818b 0x3142288f6f12ca 0x1a2440a807303aa 0x93446c89530242) (w 0x2fb2039c94712e2 0x18603f824f00c2 0x2e45e78db10f56 0x251c440807107e6))) (q (q (w 0x31620b841911e6 0x340c68c8e1519e1 0x263c3ae87cd08ae 0x31442f80e9133e) (w 0x24cc4098f790842 0x1aa22acc971123e 0x1d344df87591c3a 0x23cc3a189ad0d3e)) (q (w 0x257406284951bfa 0x7540e781e310be 0x204c03885590396 0x4844a3891f1266) (w 0x1cc45e89710672 0x2204038820912a6 0x39dc45e407391b2 0x1064712885f080e)))) (q (q (q (w 0x251c53a83f511e6 0x1ce038807311b2 0x5402989a5028d 0x1e0c6d18117082e) (w 0x7543d58271149a 0x217c070810f01f6 0xe7c126840506ee 0x3164a3838f068a)) (q (w 0x1f0a104c54f12b9 0x18a4064858101d6 0x268452f86a9042a 0x26fc1e783d1138e) (w 0x1d643ad874b130e 0xe3e19d869f08a2 0x28022acc5550bbd 0x24cc40982c3071e))) (q (q (w 0x25c406288bd123e 0x1c4440807313fa 0x113c70d86a88b07 0x1d2c3ae87cd07a2) (w 0x271c0988735131e 0x19d22c2c33b0d3e 0x346467b8511042e 0x268422786a90622)) (q (w 0x1d2c4c787590f8e 0xcec34f80dd0e9e 0x366a2ccc58501d6 0xf440b481ab00f2) (w 0xcec2c280e10b32 0x156447989530d3e 0x217c4ae85b1092a 0x7540e781df03c6))))))) (q (q (q (q (q (q (w 0x22f44fe85830396 0x204c0388971018a 0x220448f8933102a 0x14ba062c073128e) (w 0x172456080d10ace 0x3d3c49a85190d82 0x29d41fa8e250b5e 0x1d6c4c389c6892b)) (q (w 0x12544ae89fd1256 0x217c1fa80e911e6 0x3a947128a75117a 0x22040388073018a) (w 0x10647bc4073928e 0x125631c8942818b 0x34922c1c9b11169 0x24a40a2858583c6))) (q (q (w 0x1f343ae890f1002 0x160c467899f131e 0x267a0a2c07310ee 0x233c0a2893f1a5a) (w 0x1cc43b89490b06 0x46608c8072828b 0x4b44824145828a 0x355c21f844107b2)) (q (w 0x2e42af86c100a2 0x17644ca412d87e6 0x1b343c38d010d3a 0x2cd467782130d92) (w 0x4fc4c389bf0f2a 0x2d6c3ad8761023a 0x24a44fe892b1ef2 0x3ac29b890f1002)))) (q (q (q (w 0x2154096894101c6 0x4ec070858317a2 0x78c4a0411d919e 0x2f4442a812d023a) (w 0x47609d80e10b06 0x301c3a1858f18e5 0x78c09e89410706 0x23cc20c838f0396)) (q (w 0x160c06e8339023a 0x24a403980710586 0x252443b890f1002 0x2c6208ec8cf028a) (w 0x2154096cb2f135e 0x23cc20283370832 0x93464e8ea906ee 0x157e16188b50772))) (q (q (w 0x24fc2af8725127d 0x2c12783d88b07 0x3aec21f84410f16 0x72c0f189410d82) (w 0xf6605c83f30b06 0x1b2a1c7c419071d 0xe3c0e7814305fe 0x2cd41e783d1042a)) (q (w 0x1d1c4c3874d0dee 0x1a7c20c8dfd0e86 0xce442a83d911e6 0x157c5e880eb01c6) (w 0x47449f8e710242 0x1c4161813b119e 0x243c400892900e6 0x514070894910ee))))) (q (q (q (q (w 0xd5475c41198232 0xd040f18b5c823b 0x106409641458832 0x36242418e98825b) (w 0x14647a142ff84a2 0x1fc48a803e871f 0x1a3c039403f87e6 0x157e2d48dcc87b3)) (q (w 0x464039856d07b1 0x2164223822c8233 0x312116c56906b2 0x39dc46740c58242) (w 0x22d43608417087a 0xf667378855193a 0x233c223c4191ced 0x23cc4d888b510aa))) (q (q (w 0xf665b38e6f07b2 0x3de074854f01ed 0x327466b8f1b0d6d 0x14ac5b6458387ea) (w 0xee412684070d26 0x22dc1a0812c8a57 0x14ac4228ccf114e 0x160c4798b671c4a)) (q (w 0x3dc72e412d87b2 0x169c6418e311ade 0x32bc66b86b7182e 0x215a07bce2507ea) (w 0x211a223c8d1088e 0x1a3a062cc17018a 0x276a116c8d3045a 0x23cc22380c501d2)))) (q (q (q (w 0x3dc5a9822d1ed2 0xf64712812d199e 0x2d9c039811900e2 0xdfc35b40c580e6) (w 0x21e2096ccd701ef 0x283c20c854b0e82 0x4ec43483c50d26 0x8b643388770892)) (q (w 0x356c3608c43192d 0x16bc2b48f4f15d6 0x4b42038e250fc2 0xdfc4ed887a86ff) (w 0x23cc074822d0676 0x4b420383f510ce 0x21dc712884103aa 0x1c40398119018a))) (q (q (w 0x247449540718276 0x1f043db899d137e 0x154c534868d062e 0x2512039c68303c6) (w 0x154449f84550c36 0x233c341813b1b3a 0x28742a58b9a818b 0x249420b84411c86)) (q (w 0x1c8c3d3412d8d82 0x3abc4ce8731137e 0x4b2116c7c10f6e 0x72c0ea885507de) (w 0x2bec4748347018a 0x24a446780731282 0x252444b890f1002 0x27f47be412d80e2)))))) (q (q (q (q (q (w 0x25044678897018a 0x233c0968073116a 0x225c48788011252 0x2bd2062c0711292) (w 0x1b046bc8641082e 0x23a434f88970892 0x31606289491706 0x1aa42c086470d9d)) (q (w 0x1a7c1638a5f1692 0x26fc69087c10e7e 0x1084116412d8f6e 0x3d74534868d083e) (w 0x8b657d86830aa2 0x115c4cf81430d19 0x1f344ce873f13de 0x1e9a1bfc6830fa6))) (q (q (w 0x77c3918f7b0e5a 0x25dc22b8eaf0842 0x395a1eccafb180a 0x26744f7885d03aa) (w 0x39a223c7d30f9a 0x150c2ac85dd0382 0x2abc073c5550a2e 0x11562aa85171a1a)) (q (w 0x14ae2ac81cb1cad 0x267429585b1088d 0xc1c4c244478fa6 0x156407386c10d7a) (w 0xc6432089f90b1e 0x11242aa85171cea 0x14ae2c78b9281cf 0x111c07381cb0ab2)))) (q (q (q (w 0x16c42ac40e78276 0x39dc7bc88430396 0x155428b8543022e 0x39c444888713fa) (w 0x39e224813b08aa 0x1f1430a861b1021 0x2f3c14a8be108fe 0x90c1298b2707b6)) (q (w 0x43478985b107de 0x3d8429d4295868e 0x214409085510de6 0x37ec29d444790ae) (w 0x4842a8869d0a22 0x111a2acc85718de 0x156426186471b76 0x113a223c7db1a42))) (q (q (w 0x130e20f830b8616 0x1a7424fc49f0a75 0x15fc29d45598cde 0x1aac3548f010a22) (w 0x1bcc36987890ab2 0x134c58d81210a23 0x6b471e817d08e6 0xfbc20b824304a6)) (q (w 0x4342e582951e26 0x1ed43bc89ad0b62 0x5044e6457f8d1a 0xd0420c82c50706) (w 0x2dec75842c58d3e 0x160e0868f1307de 0x16661a08419165d 0x210c2d885831116))))) (q (q (q (q (w 0x8b22c1c1cb03aa 0x23843f788e50632 0x3c944ea422d91d6 0x1a342a58551100e) (w 0x1f044ce8b148bb3 0xd1c57d88ea8bcf 0x179c34685d90aa2 0x23442a88d9c8c17)) (q (w 0x2442305cbb30c16 0x6b4121825302fa 0x16c41f78f130afe 0x26fc2618447021a) (w 0x1f043db8779133a 0x8b41a385d90f6a 0x72c2e5813b058a 0x8b60ef81cf03aa))) (q (q (w 0xa544df8cab0d51 0x390c34684170f6e 0x234442386410aa2 0x2ecc30581d5045a) (w 0x340c7898842845b 0x1aa444e8d1904aa 0x1bcc3c485590c42 0x114420c84211116)) (q (w 0x224c44787e314d2 0x1edc4df87b50ef2 0x1a343e0899d180a 0x1a343da89ad0b06) (w 0x226409085511e66 0x2ecc2e5822d1112 0x8b603880c501ce 0xa5623b84790a79)))) (q (q (q (w 0x144427984f50a7d 0x1f9c19c8af2858b 0x26fc14a84c3058a 0x1edc4d68779133a) (w 0x154434687b50f82 0x8dc67d44478242 0x261c679420f841e 0x253c4a8875b0b1e)) (q (w 0x188430d845713f2 0x15446bd88b70c82 0x11242f3868d0a96 0xf6420f8bf28a23) (w 0x244c45b837f1efa 0x11244028d7b125a 0x77c22381df039e 0x1412223c511039e))) (q (q (w 0x83c35784e10eea 0x1cc44df82cf0f4a 0x2b8c17682f30e7e 0x73c3e087b7025a) (w 0x3674799868d1c86 0x234418c86410aa2 0x231c3f588cb114e 0x4b65d985cb088e)) (q (w 0x10841098f3319ed 0x37f41c28b35083e 0x1ed43e089ad0e7e 0x154457c868d01d6) (w 0x221c44c83390242 0x1f8c44788931112 0x39c5d9822d025a 0x3672073c0c500e2)))))))) (q (q (q (q (q (q (q (w 0x25542a8812d8d06 0x16c42b385de845b 0x8b40e581d510c2 0x112409d845500e2) (w 0x39c46d88a3018a 0x150c08b8f74888f 0x348a22ac5170aaa 0x1cfc6fe8b35083e)) (q (w 0x1ed43e080eb135a 0x73c0ef868d15f2 0x11544aa822d0aa2 0x1a0c22388bf0672) (w 0x248c40b88a311b6 0x31403880e7126e 0x2384472807281cf 0x267471f422d91da))) (q (q (w 0x1c4341868d0f82 0x256c2c78f22888f 0x256432286190d5e 0x39d41a3867d1e4a) (w 0x25f44ac44558a2e 0x1aac354858f0c8a 0x26fc22a88ed0d3e 0x2ec222ac5170eb6)) (q (w 0x305c1f78f13179e 0x105c09681e30a0b 0x78c476451180e2 0x390c20c812d0a22) (w 0x111c44d451180e2 0x14460628511088f 0x115c11684170a09 0x115418c8afb089e)))) (q (q (q (w 0x152c2a9889b1012 0x1c407380c50a22 0x11561078c4e845b 0x114445c8917125e) (w 0x1ed44d6892b1c7a 0x1f044ce84c30e7e 0x114409f8c008a0b 0x50c457413f9ef2)) (q (w 0x115209fc13f0282 0x22e448b892f1012 0x1cfc4ce8ce1025a 0x107c341868d0f82) (w 0x1a0c34684470a0a 0x112c4ac412d80e2 0x163c3ad897d130e 0x19041bf86af07b2))) (q (q (w 0x245c49788090632 0x152c2a9889b1172 0x31428b822d025a 0x1b92096c07101ce) (w 0x484162414183be 0x50e48b8809129a 0x11dc23c89831225 0x78c6168c3900e6)) (q (w 0x1f0436d87b50ef2 0x1a0c34687bf0f2a 0xb162108c4a845b 0x130c0a0822d0285) (w 0x1edc4df87b50ef2 0x1a343e0899d058a 0x506341813b1192 0x223c44985851135))))) (q (q (q (q (w 0x1f044ce81410fc6 0x232434687b7137e 0x39c09686830276 0x19a4577412d80e2) (w 0x78c18c86411b3a 0x4b444488d3121a 0x4b603880e70276 0x236c4af85531ecd)) (q (w 0x1c4073812d1146 0x4b627082ce81cf 0xe4a0a0c1b71cd5 0xe4a0a1c345073a) (w 0x1b020dbc21b043e 0x2f405b82a70722 0x1f1447180df041a 0x26146cc82530486))) (q (q (w 0xddc0cf81a70cd6 0xe7c7538d8f1ea6 0x4345568345050e 0x69c5418262845b) (w 0x4341ba8377080a 0xe462c6801886ff 0x163400c87fb08f9 0x14cc24784890a66)) (q (w 0x67e086819f034e 0x24c79e817f08f9 0x12247a1817b041a 0x3d0a0bdc533007a) (w 0x5ec2d481a78b76 0xdfc1d0810d155a 0xd140cf89d9045a 0x254c104883a82f7)))) (q (q (q (w 0x1a7c63c419f9192 0x259447988a112e2 0x241c75a883b12ba 0xdfe742886c8413) (w 0x2b3c125825f08fd 0x16a41a281a687b3 0x111e5d3883c834f 0x11561be83a11d56)) (q (w 0x1aac357869f1a35 0x228c223888289c3 0x26744df84e112be 0x20ca223c7c10f6e) (w 0x255444c887918f2 0x19a4340894d129e 0x16441878c5889c3 0x222c6158c670b2e))) (q (q (w 0x1416410889b1146 0x189441b8ba712b1 0x1a7c64045058a0a 0x2272288c86b1106) (w 0x228a2acc6331a42 0x14142ac895f08aa 0x1edc223899d137e 0x1384288868d0f82)) (q (w 0x3c4c6a9845586fe 0x67c1cf8aad068a 0x11522bfc3a10746 0xe841d1819f073e) (w 0x11566c183da833f 0xdb41a2819f087a 0x358c1068b0e8b07 0x13402780930132)))))) (q (q (q (q (q (w 0x160c6f88109185e 0x146c28c857f06da 0x69c5568345021a 0x31f43f8404d8742) (w 0x1e7c00e87af0ee2 0x3d0c0bf8dd31d62 0xb6440182c3068a 0x10140bd81ad0366)) (q (w 0x2ab41a28df11aa6 0x67c084c1a7021a 0x434299848f0912 0x2ab41d0804d034e) (w 0x3c4c506826282f7 0x123c244810902f6 0xd14086804d0a66 0x1361d0839f034e))) (q (q (w 0x2f3c5e6803d1d81 0xfbc21e8f131d06 0x69c0868533068a 0x69c0868b448213) (w 0x6aa026c04d0a2e 0x154443c417b9612 0xe3c686419f903e 0x4345a084890ace)) (q (w 0x1202026c04d068a 0x3cec5e6820d8496 0x10f47898bcf0212 0x2922084c34507de) (w 0x19dc28d8c2f04be 0x397c23e42d9868a 0x43416c85330932 0x105c65042d9834e)))) (q (q (q (w 0x2f343f984fb0fe2 0x4c00588191ea6 0x376c084834505b2 0x3d5a005caad009a) (w 0xd14009c4430716 0x92c2f68ddb0212 0x2e360804d0016 0x31da026c1a71529)) (q (w 0xe7c7b6438b880a 0x13400583a312ca 0x17b400986c0871f 0x2c40a82d90496) (w 0x376c084804d0746 0x4d2005c345071e 0xe5c28b85250c62 0x86c5068445173a))) (q (q (w 0x4341bb8017036e 0x4e1a2800b1b26 0xe5c15380d716e1 0x30c0d18390809b) (w 0x12c4257804d0526 0x14bc05085570ade 0x363c1168d9901be 0x122400982631df2)) (q (w 0xdd42028d93034e 0xd140058377007a 0x27b477c4013821a 0xddc009824b0bf2) (w 0xd140058d93021a 0x13612f820c8027 0x37e0ad817b02b9 0x26fc28285591c0d))))) (q (q (q (q (w 0x1f043db8447133a 0xdfc27085110d1a 0x37c2b68b410412 0x2ab4131802f006a) (w 0xdd4202840907de 0x152c6cc85190a2e 0x14cc28d804d0a6a 0xddc6c981a70026)) (q (w 0xbe08683450016 0x55c06f807b1e85 0x86c5ce8397140e 0x146c28c802f036e) (w 0x4c29985350a2e 0xdd41bb8d9307de 0x4341a281a70016 0x4e6e281628017))) (q (q (w 0x1a52017c28701cd 0x1a3203dcbd70ae2 0x1d744df89ef16c6 0x19942ed40df8eb6) (w 0x1a345b187d10f2a 0x37c68f859b03c6 0x1e2470041098aa6 0x282c3798ae308ee)) (q (w 0x19bc34d81bd015a 0x275c2ed8c2d09b2 0x2d9468186af0d56 0x1b6c4df87951872) (w 0x1f043db87bf0ef2 0x347c17481090f6a 0x78c2a9859b01be 0x109c0908294815b)))) (q (q (q (w 0x136434d869f1416 0x1bcc3a986af0d56 0x1ed43bc85c70d02 0x1e242ed87b7137e) (w 0x1f0436d8c390de6 0x154c2eb81bd185a 0x4263df879503c6 0x154c0abcaed0d19)) (q (w 0x16bc296415b81ba 0x5ee267865282c7 0x620d1c627120d 0x1c441d41a78c9a) (w 0x6f66c38604836f 0x274a104c1dd08ad 0x734678420d8676 0x8b6681844f08a2))) (q (q (w 0x348435785970ed9 0xc7c18881e684c7 0x2a2c1228e0a8527 0xa562f58acf12fa) (w 0x145c33e83491e11 0xdfe05c882085b3 0xe3e1ed8f450d7d 0x212a1c8c609198d)) (q (w 0x3441ee43a387de 0xf7416b83e2884f 0x11160748cba85af 0x33da223c69f0f59) (w 0x333c4b944af8056 0x12c6038894b12ae 0x14b226cc1971e85 0x4400c847d0902))))))) (q (q (q (q (q (q (w 0x22da270c7fb0036 0x227a282c0dd0d02 0x1362288c89d0c32 0x14bc29a867b0912) (w 0x14960908f1089b3 0x11fa2bfcaf711e5 0x3bec69b8a8b048a 0x123c2448e8e8b07)) (q (w 0x16be7b4835a8b0b 0x5460a880cf1931 0x7622e3c43f0d81 0x340c70b8a0b19e2) (w 0x108411641d999de 0x175e6028e1703b2 0x42c07c891115f1 0x1fc42745d981c2))) (q (q (w 0x5de0c081b102ee 0x11c42348201177d 0x17e62cd8b928bcf 0x49e28f81270a89) (w 0x147e034855b0a8d 0x278a2a2c0e31dc1 0x2a44e745478d3e 0x3a40ea8175029e)) (q (w 0x3c54354460b81ba 0x2f6c24046158d56 0x3132318c6770a36 0x13bc2fe46659bde) (w 0x19d603f8f0e8cd7 0x1a561e889df0d51 0x3b2a35dc5531351 0xb9c055828d1a7a)))) (q (q (q (w 0x11441c083cf18e2 0x26743a487511c52 0x2ae20c83410d06 0x1a7c35486611c51) (w 0x1c6c313826c85cf 0xbac10c86290eca 0x1d2c1e883cf0b02 0xd041c082e70eb2)) (q (w 0x1aa435584df0832 0x1a7c34180ab0fa6 0x173c0c886ce8433 0xf3c22885810c52) (w 0x26b43a6875907a2 0x1aa426f82190e86 0x1a3405587d30d56 0x1a7c20c83410d06))) (q (q (w 0x1a7c05587c085cf 0x9c477187fc8703 0x25ba330c3ab069e 0x15b456346df998e) (w 0x2b406f8c3a8dcb 0x14a431846f78aa6 0x3cc5d245298a32 0x156c0838c188c63)) (q (w 0x1c964d689988e0b 0x1cb6344855115c1 0x175a39cc3470ffd 0x1edc4df87c1133a) (w 0x40e08183788baf 0x157c0c080351af9 0x26245474741899e 0x2a40128e668e93))))) (q (q (q (q (w 0x53c22889cf0376 0xd8c06e81e30292 0x21fa012c35d067a 0x36e2054c48d0ade) (w 0x286c4c785fd0f9a 0x53e070810506c6 0x14520ddc0eb1e61 0x156c297451581ba)) (q (w 0xef42f347518a2e 0x154c06e8f648ea7 0x1dd618e8d1e8ecb 0x1e1e03483bd0551) (w 0x297a3c4c56f1a6d 0x1e6620e841b1a2a 0x17d607485f506c5 0x182a3d0c8f10ed9))) (q (q (w 0x1f0437e873f0db6 0x1a3476382e90ce6 0x3742a8893915f2 0x261c3d0460b81d2) (w 0x19ce6818cef1c2e 0x179c235832f177d 0x38e22f3c3bd07d6 0x32dc5de46fd8b1e)) (q (w 0x186c028804f1022 0x14610b8514809f 0x1b7a10bc6090945 0x18244bd44a38bd6) (w 0x17ae30986de8a2b 0xa12308c6110dbd 0x9e436f42858c12 0x17be2f786de84f3)))) (q (q (q (w 0x1b7a309c65b0dbd 0x9cc36f44a18942 0x183630686de84e7 0x1b7a13bc2770dbd) (w 0x28d436f465b94ca 0x1e9656786de8f43 0x1b7a300c6010dbd 0x304c36f47a7970a)) (q (w 0x1f0e5f786de8f5b 0x1b7a3f0cad50dbd 0x29bc36f47ef9912 0x1fee53d86de8fe7) (w 0x1b7a3ffcbdf0dbd 0x2f9c36f48039a92 0x201e65b86de900b 0x1b7a408cb7d0dbd))) (q (q (w 0x37cc36f45498a92 0x21c65e086de9033 0x1b7a141c6090505 0x38b436f442d885a) (w 0x227e59c86de90ff 0x1b7a475cba90dbd 0x297436f49059696 0x245674a86de921b)) (q (w 0x1b7a2b2c5650dbd 0x2b7c36f49199b1a 0x24964f586de923b 0x1b7a4a2cb8d0dbd) (w 0x2b2c36f427d84fa 0x255e56486de92a3 0x88a307c60f0dbd 0x359436f42238c12)))))) (q (q (q (q (q (w 0x25ae53886de92b7 0x1b7a4b7ccbf0dbd 0x2c9436f497b994a 0x26166d486de9303) (w 0x1b7a4c4cf230dbd 0x141c36f44eb89d6 0x144630485108a0f 0xe3a1ecc3d90dbd)) (q (w 0xa5436f438f8c12 0x13e0278814852b 0x24c04d80991439 0x1e2a027c04f150a) (w 0x12042a588f702c6 0x3a22049c04f08fa 0x266027848108fe 0x38407487030f89))) (q (q (w 0x3d343d4409b809e 0x24c24084831d06 0x1e5c3c5809b0276 0x1fc20b1c04f0d4a) (w 0x1e2c04d81631ea2 0x1e5c09d80930d4a 0x1e2c2b684e08127 0x133426880930f56)) (q (w 0xda435b409b809e 0x26c3c587c51dd6 0x26e02784cd09a2 0x172c2b58d6f09c1) (w 0x15a42ec893482c7 0x16c40868f050f2e 0xcdc24084cd09a2 0xda6027847f1bca)))) (q (q (q (w 0x188431686050ee1 0x1ec449a869f0e5a 0xdac1b28e111986 0x1dfc1b4811118ba) (w 0x134423f878b1bca 0x1ebc24184cd08fa 0x28f44734369809e 0xda402784cd09a2)) (q (w 0x244472243698ed6 0x330c1c189350e8e 0xd9420c81210d12 0x1ddc08881d518ba) (w 0xcdc07084cd09a2 0x1ebc3c58de50efe 0x24d21b2c04f08fe 0x17662a5856915f2))) (q (q (w 0x16c40868f050f2e 0x120426684d106ca 0x1e7c3c5833701c2 0x17647824365809e) (w 0x34443cb81110b62 0xcdc1b4878b06ca 0x38424084cd09a2 0x13c7754365809e)) (q (w 0x13c1b28c2e86d3 0x26c5b98d6e86cb 0x317461745d98f16 0x17643da89ad0b32) (w 0x120c0498d750fe2 0x239a2ecc04f0902 0x1c943ac46099aea 0x317420c8deb0d06))))) (q (q (q (q (w 0x17643bf8c2f066e 0x38c4049848108fe 0x1766027878b1ade 0x120c26684d10c11) (w 0x26a304c04f0902 0x24e04986090bb2 0x1dc432286251ca1 0x1a6c34e862d0c0a)) (q (w 0x1aac35780eb044e 0x1e5c6978b350a8a 0x1edc39f89bf0c12 0x1ea4341868d0f82) (w 0x14c4741858f0a96 0x104239847d0f8a 0x1e2c240848309a6 0x134447380930f62))) (q (q (w 0x722ecc04f099a 0x384012860986ca 0x4ec269804108e6 0x267439f86db0f8a) (w 0x163c3c5868d0f82 0x244236fc04f01ba 0x1b7c04cc8f70132 0x1dfa36fc78b0276)) (q (w 0x16c400e854f0a82 0x152c29884e10222 0x133423e84d108fe 0x1e2c1ac813b0902) (w 0x4843bf4725809e 0x3a0c0a487a90a82 0x4c469788e70dfe 0x163c2d8801d03c6)))) (q (q (q (w 0x14c427080e10222 0x133423e84d108fe 0xd6409d84810906 0x15b402787250f16) (w 0x1b7c0a4c78b0f56 0x1e2c09d80988dbf 0x1762392c1490133 0x1edc07089bf14be)) (q (w 0x52406e868d170e 0x3d0a0a4c7250dbe 0x1b7e346868318ba 0x1e2c3e28e8d0bb1) (w 0x1bdc30445d9809e 0x26fc2ec8b770eee 0x5243cb813b0f6e 0x133426880990dbe))) (q (q (w 0x26602781490f2e 0x14c45bb83650b81 0x133423e84d11ae6 0x1e2c0a487970d4a) (w 0x15b402784810276 0x2663c580990f56 0x38c43bf831d09f9 0x344462e809b17d2)) (q (w 0x1ec433e878b08fe 0x1c424184810132 0x526027868b0ed6 0x4441b2c56d0a61) (w 0x11f40a4809b0b7a 0x2643d8813b0902 0x24d204dc04f0f16 0x2643d8809b0126))))))))) (q (q (q (q (q (q (q (q (w 0x24e02784cd09a2 0x1ddc38184bb0f89 0x164c03b4099809e 0x1f142ad858f0efe) (w 0x2be465480e10a62 0xf2c74187a90672 0x134c020847308fa 0x24c3d784810906)) (q (w 0x30ec10488d703ba 0x3846564041809e 0x1e5402087f1138e 0x1efc4ce873f0e22) (w 0x120423e868d0f82 0x58c00e86a50132 0x134426680930f5e 0x41c6564041809e))) (q (q (w 0x120423e80410f2e 0x10602780930f5e 0x1a0c7758c5d0f2d 0x1334268804101ba) (w 0x106c1854041809e 0x267457c8c2b095e 0x1f0439f835b0456 0x1de19d80dd0d1a)) (q (w 0x297c16385811e01 0x1edc4df869f0d52 0x1dc18b8ed68133 0x262c547407781ba) (w 0x13c050409b8b36 0x5260278a1a8143 0x2a020b1c04f177d 0x13c17d430b809e)))) (q (q (q (w 0x120e0278a8685f7 0x2aca257c04f1511 0x13c5ce44bb809e 0x18260278a508bb3) (w 0x1332215c04f0855 0x13c3ec44cd809e 0x120602784808dbf 0x1342381c04f14b1)) (q (w 0x13c23e44d1809e 0x1c96027873288fb 0x1f52399c04f109d 0x13c6174747809e) (w 0x1f5602787e08f3f 0x2e5a08fc04f023d 0x13c21847d9809e 0x1f860278adc8863))) (q (q (w 0x46a3f8c04f148d 0x13c216411b809e 0x2056027887e885b 0x2542427c04f1b69) (w 0x13c3e2487f809e 0x239e0278d988f8b 0x25ba47bc04f19c5 0x13c17c4911809e)) (q (w 0x25460278f0885f3 0x3bea4b7c04f1ded 0x13c4c4498b809e 0x264e0278f049313) (w 0x141a4cbc04f1e49 0x13c1eb4507809e 0xbfe02782fe87af 0x160a4ccc04f1ed5))))) (q (q (q (q (w 0x13c77c4583809e 0x16160278584934b 0x5da16cc04f05b1 0x13c0264177809e) (w 0xa560278294809b 0x2a2294c04f0a51 0x13c0a740a9809e 0x1d4e0278752829f)) (q (w 0x12d2027c04f0bcd 0x143c29944b5868e 0xd7c09080e10a76 0x70405e80a08a77) (w 0x44217bc46b05ee 0x23c447f45e78072 0x3c9a18dc73f0636 0x1f2448049a987ea))) (q (q (w 0x270667a88d2935f 0x25724e6ca851281 0x4a405049d38c36 0xeac13c8b9093b7) (w 0x278e1d5898093bf 0x15c03a86e70dc1 0x1d61f5875280af 0x11b2370c16307b9)) (q (w 0x4ce09981c90382 0x1142373c0e51241 0xa520e6c41d039a 0x18842a589591ade) (w 0x15bc14a47538d1a 0x35bc41a862112b2 0x1f044ce8457182e 0x26a444d83190ea6)))) (q (q (q (w 0x274c4ae818f01ba 0x8dc11586e69243 0x7341ad89c70836 0x267439f8d4712ee) (w 0x1f043a946e78676 0x39644bd889b0dce 0x257406e892111da 0xa544ac46e793a6)) (q (w 0x1d4e34686210a96 0xd6c11387a51cb1 0x1f0439f88ed0676 0x1b9c42c85bd0ea6) (w 0x2a8c06e895d13a6 0x27344af86e710b2 0x1b9e4e68f411282 0x1b9c6b78a7d1201))) (q (q (w 0x2b5a373c94112be 0x15bc2c1490181c2 0x24865e484828b07 0x3a6a4f5cd6f1d21) (w 0x186c310895909d6 0x152c14a49f392ba 0x27344f9895e9403 0x2b5c65e801c93e7)) (q (w 0x2a2c52d848d048a 0x194c28c861b0946 0x2574313887b099e 0x1b9c4f985a70d66) (w 0x1b9e4af89cd1282 0x14ca4f9c5570cb5 0x17b408d8d6f091a 0x1b9c45c86770cf2)))))) (q (q (q (q (q (w 0x9544a08a5b12be 0x1b9e72c86e71172 0x2e3a4afc55b1831 0xd1477746e78dce) (w 0x128c33e4a078742 0x283e2508126941b 0x3362081c2590205 0x286e1fe8a138586)) (q (w 0x257250ec28700e1 0x1b9e4a086e7150a 0xf64519c0fb1221 0x1a2c50e8960946b) (w 0x146c0268a04948b 0x87416a8be0948f 0x10bc39c84690d7e 0x3cba25ac3b5096a))) (q (q (w 0x296c4a04739882e 0x294630d8a498946 0x123464a8a050a65 0x291454e8834940b) (w 0x29761de8b7494b3 0x1e923a9c7531281 0xa544a04a63844e 0x186c346858f0a96)) (q (w 0x261c3e687b70d5e 0x299637380dd131e 0x128c170c2e10f59 0x1b9c31089590d4a) (w 0x2cd4534c2270c36 0x21ec310895914ca 0x1b9c44d86410c4e 0x29ac4e6895c94d7)))) (q (q (q (w 0x145c07a853094d7 0x91412b82170e06 0x1234034898b0f12 0x29be17782909317) (w 0x1aa43388a6906b5 0x1a3453287b7137e 0x1884313895910f6 0x1b9c44d80dd0c82)) (q (w 0x89c30d87a490f7 0x123429880e106c6 0x29a628b862112b2 0x19043108a6512b1) (w 0x23242a586e714d2 0x226c43d8b8f1282 0x25742b6894090f7 0x1a3c4ae489b90f6))) (q (q (w 0x270243dc87b1136 0x274c44dc87b14d6 0x234c2168b8e9383 0x226c4ae887b14d6) (w 0x226c4ae8e591382 0x2564034895a93a7 0x274c0928b8f0c42 0x21ec53588d31382)) (q (w 0x3d0243dc89b12ba 0x15bc488489b939a 0x274e310895c9383 0x111a532c2011d85) (w 0x9cc5c844478682 0x1b5e0ea86d694d3 0x25622a0c4a10a81 0x257430d86211492))))) (q (q (q (q (w 0x9545c74a49939a 0x27344ae862112b2 0x21ee43d88b91492 0x27361d883fb164d) (w 0x29261a2839d06ed 0x29ae1a2839f06ed 0x39e352800b01cd 0xe7c13c8da307ad)) (q (w 0x29c643d824d068a 0x234c173c38105cd 0x202428388ed14e2 0x250443d892f122e) (w 0x186c3738a4512ba 0x2562283ca4512ba 0x1edc3a94a718f5a 0x271c09889870b1e))) (q (q (w 0x3743738a4512ba 0x216428388b901d2 0x18b42fa8a708ea7 0x1bfc4c389bf0d52) (w 0x305c5af81470ce2 0x141c45c80e90dce 0x3b7c464414790b2 0xc241958323139e)) (q (w 0x45c0a380530546 0x29144ae813b10f6 0x141c45c80dd182e 0x358c4b0414784f2) (w 0x4bc305894c8beb 0x93c128801d12b2 0x23b440885f5028e 0x245c40482790ea6)))) (q (q (q (w 0x29144ae887b125e 0x7628388b910b2 0x263c3ae87cd03b1 0x39dc4cf8421083e) (w 0x245c404801d11a6 0x22e407486e7125e 0x257430d88590a0e 0x3c2c299401d948a)) (q (w 0x180c33b85ed089a 0x250443d8251091a 0x29144e9401d803a 0x37da00ec01d12b2) (w 0x394180412f86a2 0x25020a3c35d06b6 0x7600e88350152 0xa4a226c0630ff9))) (q (q (w 0x2bdc34a89c5036a 0x4944fd41b58d3e 0x2564128801c8527 0x21ec52c895d0c42) (w 0x3cf418581ac803b 0xca41fc89b68617 0x21ec1288a508a0f 0x744d745f59cb2)) (q (w 0x295200ec5f512ba 0x54e427827502a6 0x17d619583230141 0x1eb2305c3b31851) (w 0x7444d46e78c5a 0x19ce4df8672803b 0x73418d87d303b1 0xc6e339875b061e))))))) (q (q (q (q (q (q (w 0x19ce2b883af02cd 0x1f94302858f1771 0x44224cc6790932 0x522007c017001e) (w 0x264a0a4c48d0ade 0x373a17cc0b905f2 0x1640a047538302 0xaf467880eb0dc6)) (q (w 0x26fc4e786bb004a 0x30b436d8c390f6e 0x165c0f187bf0f2a 0x1f044ce8d450b22) (w 0x16606e85530d1a 0x5062a981e31859 0x24ea371ce8311c9 0x48429f48098722))) (q (q (w 0x15ce2b9801c8a7f 0x7229fc54f0a7d 0x2a14494483596a6 0x21ee664801c90b3) (w 0x24ca44dc2510f59 0x22e649888590c42 0x1502464c4a10bd5 0x188449848d38a2e)) (q (w 0x5042a98b1091db 0x227c56c8584922f 0x44269492f8942 0x134a498c01b0032) (w 0x16e42d382450032 0x24a425187a51516 0x232a49dc8091172 0x2414070868d14f2)))) (q (q (q (w 0x14641138ad70a96 0x24a43d2848d052a 0x22e4275893b1262 0x2164499880901ba) (w 0x216431389329173 0x10aa45cc8b910e6 0x72215c09d012a 0x7fc00e45678ace)) (q (w 0x15a62b4801c83ff 0x722bbc5770039 0x7f400e456b8ad6 0x7e60fc801c83fb) (w 0x722d8c5b10039 0x16d400e45b38b66 0x16b62d6801c8b6b 0x72285c50b0039))) (q (q (w 0x157400e45758aea 0x15562aa801c8abb 0x72102c2050039 0x168c00e45a18b42) (w 0x16962d2801c8b47 0x720f9c1f30039 0x81c00e41ed83da 0x80e101801c840f)) (q (w 0x722f2c5e50039 0x177c00e45dd8bba 0x17862f0801c8bbf 0x82a00ec5e30039) (w 0x172c27c420b8b96 0x17062e585c089f3 0x16da2bdc5cb0af5 0x158c50745b79ade))))) (q (q (q (q (w 0x178e1de8a648b97 0x262a49dc56713d5 0xef40a949418ade 0x1d062d4874082a7) (w 0x1a524a6c69f191d 0xa1c07346958d3e 0xd2c58184d281cf 0x2c8412a849b0946)) (q (w 0x189c310887318ae 0x12fc047808d0116 0x22c41fe84c7098a 0x2c8c499449b9172) (w 0x126e45c88b10936 0x245a4acc8591265 0x159c417892d0d02 0x14c248bc56f0aae))) (q (q (w 0x234c79c495d8b0a 0x5043c989ef16e6 0x12fc047808d0116 0x256448b84c7098a) (w 0x25620a0c49b11f2 0x126c47c81d51b3a 0x224c49686810aa2 0x26242038c6f05b2)) (q (w 0x5046b78f2713fe 0x23c046808b105e 0x245c26384c5097e 0x50624d88f912b2) (w 0x1e4e6b785850a69 0x14bc2c785d51add 0x1de43ca85390a1e 0x13c434687b50f7e)))) (q (q (q (w 0x245c08384f509e6 0x17564ac849b11f2 0x1e4a3dfc51712b9 0x24b434085d50a9a) (w 0x50408381970f7e 0x126c47c8959122e 0x22e445841419252 0x1a4a0a0c8090282)) (q (w 0xc1c32e449b8aee 0x177c05f85dc8bab 0x16b42d08930817f 0x1efe2508c9a8f27) (w 0xa5245cc4a3156d 0x18844398c570f26 0x202449985670c4e 0x23c046808b10b2))) (q (q (w 0x1e4e26384c5097e 0x95412f81071b85 0x1e9448884b90966 0x12ce2b38a35091a) (w 0x134a25cca851265 0x24b242cc34b0692 0x383c41749318a72 0x152c2a685531e72)) (q (w 0x12fc047808d0116 0x24ce3c984c7098a 0x1e9412589ed09a5 0x21424acc61b0946) (w 0x1e4443988f9139a 0x187c48b862d105e 0x1e9464a86070152 0x13c44ac810f04be)))))) (q (q (q (q (q (w 0x24cc0a089370f26 0x216412f86028f23 0x1e4624687910cf2 0x224c3f2858f0e6d) (w 0x95c12e803910e6 0x20243d28141126e 0x163c4fa4859891a 0x34c47287e50d3e)) (q (w 0x87c42c84d306aa 0x24dc3c984f509e2 0x17f431687a50282 0x134e24688090946) (w 0x19bc3bc8a8d1261 0x13c462f89f50f1e 0x24dc3c984f509e6 0x128c2fe862d0282))) (q (q (w 0x22c4269848d1012 0x143c37144d38f22 0x14ec29c89a11196 0x1ed43e087790e7e) (w 0x24b46b3882f0d1a 0x163c2cd833510a2 0x1e4c27a84f309a6 0x12342518141126e)) (q (w 0x22c440487a5044e 0x251414041418f22 0x20bc46487ff113e 0x5042a685531e72) (w 0x12fc047808d0116 0x128c3c984c7098a 0x23b424688090f4a 0xa0628b87be8283)))) (q (q (q (w 0x50433f86811e72 0x12fc047808d0116 0x24a425c84c7098a 0x142c103801c8117) (w 0x23e12a8a24811b 0x3a5a0a0c58b0cf9 0x63c08844b98036 0x13162dc8532897f)) (q (w 0x30f2198c09d0661 0x5c13044c787fa 0x22c57144d3801a 0x13ce04587f689e3) (w 0x1b4227ac08b1a31 0x22c3b645398116 0x24604580908a77 0x1bca2c5c08b0ddd))) (q (q (w 0x22c36946d18116 0x1b8e04587728da7 0x1b3a265c08b0995 0x22c50546cf8116) (w 0x1bce04589a28ddf 0x33fa066c08b0199 0x22c673476d8116 0x1e3e0458cf68ee7)) (q (w 0x33c23c8c08b1a01 0x22c6e547938116 0xc8604583208f7f 0x23fa0f3c08b03cd) (w 0x22c15947f78116 0x1ffe0458ae88567 0x5d2404c08b1279 0x22c62741758116))))) (q (q (q (q (w 0x21460458eae905f 0x265226dc08b09b5 0x22c78048598116 0x1ce045807290e7) (w 0x762116c08b0459 0x22c61341d98116 0x98e04582629127 0x1e62012c08b0049)) (q (w 0x22c03b47998116 0x266045809880ef 0x8621c0c08b0701 0x22c2eb42198116) (w 0x2ae04580aa8baf 0x6d230ac08b0c29 0x22c17341b58116 0xc6e045831a85cf))) (q (q (w 0xf12045c08b0579 0x2a1447e42bd99b6 0x22c673d8f42878b 0x2682465c49b128d) (w 0x4a3a4c6810e92 0xb62009c75113ba 0x1d9c29d42d99312 0xff45b04487890e)) (q (w 0x123456b80188ecf 0x23b61a2867c91cb 0x23e628c85a112f9 0x24fa185c1810615) (w 0x7ec1c548ff8aa2 0x245e05b80a08717 0x1e743e68af10bed 0x24a659a873b131e)))) (q (q (q (w 0x2152496c69f1395 0x81c050493183ba 0x96c60e493383e6 0x24de4a38c9d10ee) (w 0x152c58081211335 0x21540ea80e10d1e 0xeec41883791dfa 0xc741a383ed06e6)) (q (w 0x233c49b8c9d10ee 0x1b0447e8417087a 0x12d61f68947096a 0x2c0c33e80d50f15) (w 0x186c43b84a31022 0x12d412d8d770c4e 0x12d625a8ea1068e 0x252a49bc5a30d6d))) (q (q (w 0x35ac34644b5896a 0x197435e493d8d06 0x25164da89468cbb 0x2fe44acc9b110ed) (w 0x251c4a288cf0832 0x1f4c4ce89430c42 0x12d4474869f0d52 0x2586591894692bb)) (q (w 0x25764ae88fd1d42 0x23f44c4c31d15ed 0x256425a88e91646 0xaa24acc9b5119e) (w 0x3a2c03483b705b6 0x2c0c3c5498b84b6 0x265633c834b0692 0x186c49f84a318a1)))))))) (q (q (q (q (q (q (w 0x23a434f89950e5a 0x26544c5499b84b6 0x189c43b498b84b6 0x266c418898b1347) (w 0x257432687cb096a 0x9e24c5c959128e 0x158416d82a10c36 0x233c4d1825b073e)) (q (w 0x25744ac89471316 0xd045f2894a8543 0x30ec47e42db935a 0x1b043488417076a) (w 0x24fc16d87591296 0xb6e4da88cf17ee 0x14345188c290f15 0x251c16d88310776))) (q (q (w 0x250c25a88e90c42 0x101c35b85a30c96 0x193c3e58e6f10aa 0x1eb2150c2a11292) (w 0x186c43b8943049a 0xa8416dc6270c42 0x23a22b0c9450a1b 0x27124acc4b51312)) (q (w 0x20c407f88cb1262 0x256443b81190772 0x1a7c2b088cf0832 0x14344a38da11292) (w 0x3fe25a88e90542 0x3fc150cb2311f9 0x3fe4a5850d128e 0xd0420c871f17f1)))) (q (q (q (w 0x143630e8876896b 0x125412d87ad1362 0x3fc3168da11292 0x173c0c886ce892b) (w 0x114426f85810c52 0x1d6435583cf07a2 0x1d0c4d687d30e9a 0xe0410c868d0156)) (q (w 0x1a0c1a0869f0832 0x18b416d89468323 0x329a07fc49501fe 0x176436042db883a) (w 0x158612d87ac892b 0x11a423581f30fe1 0x5bc42c46298762 0x32e44a3416d82da))) (q (q (w 0x307443b471f9d42 0x3a844a58a1d1197 0xa8438f88311263 0x1aca150cea1128e) (w 0xa1c062471f8b66 0xb24139878a818b 0x9541db8b031722 0x58c1ed49598946)) (q (w 0x25764398dd482c7 0x143628689b1128d 0x1d624c4c691128d 0x12744fe8cd517ba) (w 0x252c07f8d79119e 0x152c4c483bb1062 0x23f44a2868f0ae6 0x251c5fb893f12c2))))) (q (q (q (q (w 0x27f41c38cd49317 0x4844c585eb04ce 0x1a3c2b98bf7127e 0xeec418850d0946) (w 0x23f46bc894b1312 0x251c4a288cf12c2 0x189c1c3c2a101fe 0x1f2c4ca8c508a1b)) (q (w 0x1eb4251860309da 0xa84286887704aa 0x25144ac857a928b 0x1a2c150850d10ee) (w 0x3d9c47e457b870e 0x225c1cf83b1119e 0x3fc4ac8d6b1062 0x24fa4a2c3870542))) (q (q (w 0x196c4d688cf0b32 0x354067875911da 0x23f4474811319c2 0x2c0c66087ed0812) (w 0xddc4ac88310946 0x195412a899506e6 0x1eb430184ed128a 0x128c07f889704aa)) (q (w 0xe1c4d1857b0542 0x15ee62887ca8227 0x330447e8d791271 0x3fc2bd893f0caa) (w 0x20c44ca8855070e 0x128c30184ed12b2 0x143443b82550f5a 0x16dc54a450d8542)))) (q (q (q (w 0x152c2ef457b831e 0x7f60fe80a08b33 0x189c43b825505c1 0x15ec251838701fe) (w 0x186c15081130a1a 0x4944ad40ff870e 0xac3664113885a 0x15141728215105e)) (q (w 0x113c22889a1138e 0x1d2c4ce873f079e 0xa8619d87b50f82 0x15444a187a1127d) (w 0xb8606e868d0c42 0xc4441783011285 0x114458c8977145a 0x243c150869f089e))) (q (q (w 0x15144d0899d1002 0x3fc45a87c10e7e 0x9e417089fd070f 0x1a32170c0ff116a) (w 0x233c20c813f070e 0x3fc45a80dd05c2 0xa8c05e8332827f 0x45c11380e102be)) (q (w 0x1f744d089c704ce 0x1d6c4d6898714ae 0x29dc44b89770eb2 0x1e9c46782e71292) (w 0x250c03484a30226 0x243c34686210a96 0xb8622480dd1002 0x18844a4897b1285)))))) (q (q (q (q (q (w 0xe1e400890f05ce 0x18c02e8e690ff9 0x9e41d58661053e 0x35e41138387119e) (w 0x1cfc22789a10612 0x112417087c1133a 0x278c48e8ea085c3 0x105c20c88cf0756)) (q (w 0x22d409f883105c2 0x186c4a589a301fe 0xaf4348413f91d2 0xd3c1a8876a857b) (w 0x7746ce42e19242 0x26b430d8218870f 0x10b64d38e288433 0x26321c0c61b0701))) (q (q (w 0x9543d2450d8daa 0x186c31089690af7 0x19864a589b112e6 0x1b5620c834116b9) (w 0x1dae00b856712a1 0x252a3f6c0dd16a1 0x213c0b34921950a 0xe9413c8dae9273)) (q (w 0x229c22f8846928b 0x1a42b7816688bf 0x256612b8b0292a3 0x25f2213c0d3084d) (w 0xc9c427495b8ade 0x237e64888de92c3 0xe8e46f83e50745 0x21ac4208f0310ed)))) (q (q (q (w 0x20741bf8ef291bf 0x15d45e3437f904e 0x15ac6b789dc9313 0x265628d88049317) (w 0x2824cdc56b0bbd 0x45c3f641c38386 0x21c6464887104ce 0x17be2f782731191)) (q (w 0x269e28d848f0901 0x10fc22081f5157d 0xfcc0788bcf0976 0x26de28585e4935f) (w 0x76101850b0039 0x176425d83071ec5 0x2fc2ef86bd0d82 0x272e28d8480938b))) (q (q (w 0x147c3c482170225 0x7c4050451f80d2 0x15544f347898406 0x24064808362939b) (w 0x22724e9caa509e1 0x27ae4b388ef153e 0x205403189190fa9 0x11ba40ac87f0756)) (q (w 0x18c5e483ab02a6 0x21fc14c843090ff 0xb8619782e08533 0xb8401d86031be9) (w 0x4a40ae8679102a 0x1fc40f782990756 0xee01d811e83df 0x1fc421986c103dd))))) (q (q (q (q (w 0x7be0588946823f 0xa7c0a9838d08dd 0x47e1d58299023e 0x2b9a0a9c59b0d5d) (w 0x25cc08f87fd086a 0x47e5b388150c36 0xa66034857502c9 0x25ca170c61b1029)) (q (w 0xeac1a881251892 0x259430b88148863 0x2d9c08f843119a6 0x282170c2e1023f) (w 0x1746c5443184ea 0x9c412182a4902b 0xc8e1918bca90ff 0x3066c280c10389))) (q (q (w 0x254c034861b0225 0x254a48cc3ab1446 0x24644a784e50c42 0x19ec2b185429233) (w 0x246409583ab1626 0x18c101816493db 0xeac03481648407 0x144a4fac9190256)) (q (w 0x4ac1d5838d034a 0x1e6a1c6c9ed1232 0x30640ac89ed0c12 0x24641d5838d13ea) (w 0x29345d6847e82b3 0x56448c83ab0256 0x2c5c0938480871b 0x4ac5268159071a)))) (q (w 0x24642b183ab1232 0x4ae31088ba824f 0x15e445e415992b2 0x6941cb867902b2) (w 0x1598756 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,15089733908562725355524),(5,1148535015250239645),(7,810737553594581141),(8,14631403653),(9,544758907138968248728580948104),(10,55616971036922052972101768),(12,14631403667),(13,14631403683),(14,118757524643936),(18,3568538506166380563053765629552914523060600838),(19,49851485795126144282287151867448492048),(23,77078318979195461024882713),(27,8117526757569056579717),(29,108314177724565),(31,41875002483513201614377615823303934085),(32,626462041155699576105889103937),(36,21878194247),(37,95668116070537),(38,1031440325292630162),(39,9334921798840795529369),(40,4605644272167796694537037362930274126914437124),(42,84628386437713650757320721),(43,22970623698441270076710916),(44,419248647688464360947454777582931891519513),(45,5030493195932348730587519055364216),(48,7859092191055073935493),(53,756693258285949060),(56,1148483880039546905),(57,2535600811264852253656634515202054),(58,9334921798841265365145),(59,2454389459438440714338481368932358),(61,7859159751647359606904),(66,918828891447042180),(67,918828893057810573),(69,119697676230352541602906178),(70,118760208998496),(71,815244452360388652),(72,1751925545827958790),(73,729663412841750553),(76,123324343008709994086834221),(77,37783396506507135588950045),(79,846779546229547167),(80,11678236816),(82,37782916652445147303510038),(84,125908376912025),(85,1072092950723209032990261174278),(86,37783396411907901631995929),(87,4612122903329330618397),(88,9150544416351278243960),(92,102815948365981),(93,941353488532947089),(95,120960775757920),(96,8449500599651606339717),(98,77078319114303449845997593),(99,103367511405016790553763859),(102,427414925790639929054189556803002207272983),(107,117658147291287),(108,963870387829194903),(109,124256760553619),(110,974901),(111,11843372711801917210653),(115,5172541866098151308821639423598617),(123,9335011880180466909224),(127,1736885),(129,6936791021115491426437),(132,513166580958621092431371072901723399069712),(137,8449433037409784758374),(140,9408974450673028759577),(141,959366238378934421),(142,855786744947318931),(143,869295344739098744),(147,100616656592982),(149,125356406153268),(150,90673421386694209130831914),(151,828762947891437715),(152,563000534916046868),(153,58337607591929471877439634),(154,963857191877664914),(155,963870386419859607),(156,963870386419851410),(159,116560715784257),(160,124259512238235),(161,869299193969549478),(162,3579060199205322022937),(163,983017482207241834321506705414),(164,1031449123533037700),(167,38053532907239305368790955268642349092),(168,100066363891861),(169,1711436585126076445),(171,4464643538975810011172),(172,3874393374759745129991425615765556),(173,4464548944141980303385),(177,7121289991998116544656),(182,2150123604822501335320604474130436),(186,6247232241761881723086555094056966),(187,66499000599488435286417556),(189,130307430506668),(196,539800194809827224721590304914),(197,995397782834741403),(198,465521675725584822268471689356),(200,2535600814892957882582927252316166),(203,1139531116745236628),(204,2157966244430632154888174609812821192214690106926539259908),(207,7895963151856090947624),(209,136352327270441),(211,1067479020399337619),(218,170159129985684600992166132798790010339334),(219,9408956453870396514344),(220,9150400305012298367096),(221,1387137825308352517),(222,71335072956957909446852756),(225,105015038714000),(226,1031438677166071941),(227,472949921383446610264605212812),(230,1441187618846138397),(232,84628386437721347741392904),(236,7708107968794144530410048858595334),(237,12986944727638819971089),(243,237698391407338813264566026246),(246,88521357631584),(247,1116981778298609784),(248,88521357598816),(249,106113677910112),(252,88521223381088),(254,783714856452989024),(255,106113677893728),(257,65288783422201560281784416),(258,106113677860960),(259,106113677795424),(260,1441205211434975261),(261,864779649611399265),(262,1387164214527172653),(263,119997251088368066158075910),(267,14362927207),(268,1022576255845996403379591897094),(273,57430913249740347497693287),(278,7708107968794513469805570184945670),(282,6899911046515465175184),(285,995412627181248556),(305,980563363679057028011201675309),(306,564556275143456272935235420292),(310,10847144907794660253730),(311,14647174191377277050914),(313,92919941062758),(315,96218610196582),(316,100616656707686),(317,169878908936224),(318,7896035226495378194534),(319,114362498195589),(320,14430150758),(321,94019519832167),(322,819750800968704103),(324,15975173135896802664489),(329,9408681751889541537939),(330,8449599696438547521638),(332,6789163015433339715680),(336,7646770497895939762241768792465414),(343,8707894651365021622436),(345,309054435489309510021877967085213273018297121681571846),(350,1121501872546807976),(354,1441187618577702937),(355,13909408013969573388314),(356,828761848245592211),(363,7010605019008362455194),(364,8117540288163510394982),(365,1441205211435065375),(368,106115154387097),(371,309521583590821475607558676486),(379,58337681405931764204232855),(380,8117540287062253871261),(381,131403519107230),(383,69218862265128575661482130),(384,119989614136321549866778630),(385,8338788606713825362083),(389,66499000599488435621961876),(391,1441187618846269481),(397,309504959495711181206230114310),(400,158471136067117589551607054342),(401,55617339998828973620756616),(408,97318323159199),(410,125908847091925),(431,1387138925356941332),(434,1121513419298078868),(436,119860459094162),(447,64380908375745644525223960),(448,113945870729668520103567366),(451,36574359911841474718048285),(453,66498041337263707342930065),(455,9408695264887715545191),(456,2089063),(465,851279839670779932),(482,16711680064),(491,6789181034780524052638),(492,8449568161893159420006),(531,855787295843983507),(533,869297543829512349),(534,1697892797606453296),(536,824251651749822608),(541,842274297670394025),(546,84628386433217749590450201),(547,124826203092707527279206455),(549,1387164214258737197),(550,9408663734191557648521),(554,77076031609960165746770085),(559,7121271974842505527324),(569,89070240825411),(574,108312768168068),(575,109412279795844),(576,116009349562500),(577,7010587004609315938448),(578,6863008549520194969746),(579,3911115109378961195012),(586,17114259600),(587,125907840114821),(588,7707882690307532032794962535882874),(589,136901546942560),(591,58160661691857385122657342692778033174),(592,14430036070),(593,15369789542),(599,140200686117008),(600,540479238646857753),(601,1031441424803741792),(602,463906499706937385),(604,8043699249428938686629),(605,140200551866512),(607,6641512495602214141981),(609,1441187618577834029),(610,9335011883480142872724),(611,1139516820879220900),(613,1824016129241743426),(614,112710814679172),(616,120407396073604),(617,810742502202318995),(619,1387138925356883993),(620,1139531666501050516),(621,1072086601833347573243160272902),(624,990911779286196428),(626,136901479964825),(629,139103590522982),(632,19042721724462630468452358),(633,14611532742963090702365),(634,309517956370640773950334025734),(635,139102516641970),(636,114912656490593),(637,774708206148550700),(638,26296534919090384597655577),(641,12986944727638819995665),(642,117659824758903),(643,869299193835266217),(645,14026940512),(646,4612231018860734251067),(648,1026915281161478188),(650,15301812327),(655,1031441424938508441),(657,136354743484457),(658,3210012722242485723161),(660,69218862436267560658968708),(661,208922041360429),(668,1783450743219552262),(669,1783483732595408962),(671,846786653761970476089734520857),(672,118761685925990),(674,169328347652115),(675,208923115102267),(676,118211594076262),(682,119311441764448),(684,1711493214270103659),(686,14564384864),(687,66196547783655892404306060),(688,1062975418288939110),(690,7010586999660439847014),(691,14564368480),(692,136903762026592),(693,119311307055200),(697,16711884896),(698,14563876960),(699,136903761535072),(701,1031441424804290662),(703,56219662838590017286627376),(705,8449626716384091381906),(706,14631477445),(709,1765436344710070278),(713,106389051204313617468227613),(716,120957017260121),(720,121510733455456),(721,139103053766752),(722,121510732996704),(726,121510330736736),(727,1387210952025743396),(728,121510330343520),(729,139103053652064),(730,121509793472608),(731,139103052759068),(735,1139536613564973213),(736,9298154428527721807969),(737,103367511445551387431854150),(739,17114292399),(740,139102919499930),(741,118207768846438),(744,14020088505352818663457),(746,16040583271),(747,113945870481970540329541638),(748,140200551833744),(750,120960776274016),(751,120960775880800),(752,120960239009888),(753,7969862727489610219665),(754,990910679237263456),(755,6641571046246063448210),(757,124258102853734),(759,118208842719334),(762,97318390276254),(764,1711436584387452957),(765,626466878999102131233380147348),(768,8707894634869326946406),(772,12819243169),(773,7121289988699245977733),(774,131404995551334),(775,8338820134109770457190),(776,130857051668582),(777,140203772993638),(778,123324453689205225219964973),(788,7121298999747328417888),(789,1022575348745992497062811754541),(792,55617340025843423485517960),(793,208915598762085),(801,1711436584656314445),(812,16711688345),(813,972895731106103398),(814,17114185831),(815,9335169524311380041848),(816,17047134377),(818,8449590678241492107427),(821,1031448574314520772),(825,75263491408232769402339464),(826,66498779238551853317988485),(834,8449437548707067486344),(835,119860458881048),(842,4612172441275964211226),(843,136903694753961),(844,16711852216),(858,139103590375597),(860,1139531665762648237),(861,4464643543924417740825),(867,2028404381750012634529708617285636),(868,14499438098204019703812),(869,1825580282690812405835944039596036),(870,14647012050793696116740),(871,32040076413534073833144348),(872,1805968741356404742),(873,1841997538375368710),(874,3210026235240525332505),(875,1697892796868042777),(876,3481897),(877,3547417),(878,15237708729900702588978),(879,8154447272264659714180),(880,7121289991998116413584),(881,1837526928123854914),(882,136903493427381),(883,125905088127078),(884,119860459012136),(885,3350797),(886,15385134061506068627506),(887,262470491963644309505084358662),(888,3481969),(889,32039744327097051387052036),(890,6899897532967468376212),(891,4612231007312975994905),(892,163418362088262686699541282820),(893,3252501),(894,1031443076219043933),(896,3449113),(897,972866589752885380),(898,64987621946024667307720857),(899,3219739),(902,3350811),(903,3416349),(904,3547421),(905,119997251088368065889640454),(907,3219749),(908,3252517),(910,3252519),(911,139104060285024),(912,3547433),(913,3219755),(914,106114751766686),(916,3350827),(917,3416365),(918,37783433413506081218813977),(919,3481901),(920,3547437),(921,120409074065540),(923,37783396389402547207905321),(924,968374537346555967),(927,3547445),(928,542282119443709078823553441940),(930,3449143),(931,986391133604241540),(932,4464548962834282094628),(933,3383611),(934,3416379),(936,990910129816936596),(937,8080529691030267994269),(938,3350847),(939,756693807639068712),(945,4538444026070335733792),(946,4464548950739251470361),(947,9334921795542260678804),(948,3252551),(949,8117526774613701451872),(950,53171270007002193249724695823788670982),(951,1031441426414936227),(952,1026909785281298532),(953,188180789725234124029280960516),(954,1441205211434917913),(955,729668911339962396),(956,3383639),(959,963859390498111574),(961,855785096552456355),(963,869291496448491673),(964,95668317397088),(965,116559105376388),(967,51176616607988650182734148460234194948),(968,119697676230361338300080194),(969,7707625161601091249870353375412230),(970,3514721),(971,810737003167514676),(972,63140865363456567636623088149843804166),(974,3481957),(975,97867407704196),(976,125908511146086),(977,94569275269164),(978,125908376911974),(979,1148542161538850918),(980,819744202422255670),(981,1116981777828708472),(982,129757741351014),(983,729666712316706840),(984,1134996176338190460),(985,4612172439626294001684),(988,13909281931324297969696),(989,959370085192925212),(991,980545228758551464768329465862),(993,129757741686886),(994,8117526748223207784580),(996,16711688361),(997,14631469260),(1002,7121267469050499432550),(1004,17114341520),(1006,1396149973036736534),(1008,97318457319579),(1010,990909029164671124),(1012,4320608862524291282464005604655240),(1014,1396146124611698710),(1015,8338820134109770432614),(1016,106114751733918),(1017,6752269529484943753318),(1019,14610114065644726231046),(1020,1026913082406707240),(1021,129757741613158),(1022,9408663734191557648528),(1023,15089873537195483340806),(1025,140200685985894),(1026,8449369985366539518054),(1027,125907370295398),(1028,4237577169921632248848063414657918930960883718),(1029,986391685037916307),(1031,1067470223769706644),(1032,842268249416818790),(1034,6789194547778630656133),(1036,115461271609446),(1037,125354527105048),(1046,14647012061241271173124),(1047,14610114065644726198278),(1050,2039904),(1052,9150400301163202388088),(1063,106114550341785),(1064,14462540113055049785350),(1065,119860458913820),(1068,262470491963644302907209203716),(1070,206718655995932),(1080,93700089921350801614626869),(1081,15053106174029839482925),(1082,1860053724232704050),(1085,16711852128),(1087,6789226077374068842632),(1096,2548021),(1097,1783485382601162818),(1098,119860459044908),(1101,1062975417752035430),(1103,968381683366830182),(1111,279253417023684628),(1112,1139536614437593266),(1113,119860459110452),(1116,129757741752422),(1124,124259243704422),(1125,15302557864),(1126,118211795853469),(1129,118761685950566),(1131,544983936980459539),(1135,6789217063020538429468),(1137,7859114700806403817619),(1138,9335083942723380740243),(1139,7859263336088862007444),(1141,1031432078418583654),(1142,124258908299445),(1144,119997251088368065889673222),(1145,12483231802),(1147,8449581680389092974740),(1148,1031444725688344672),(1149,119860459208768),(1151,963886876610732057),(1152,93096623149233173021761572),(1154,8449568167940607778918),(1158,77076363660358492750004326),(1160,8449581680388622942310),(1162,1031442526329127014),(1163,95668317438089),(1166,8449437548707738624102),(1168,2081017),(1170,130857252995174),(1171,117659959255191),(1172,37782916814578032423903268),(1173,1441205211435089945),(1174,4612172457768638652436),(1175,7969961830871741964390),(1176,125358553178137),(1177,106114550341728),(1178,136354073247864),(1179,139102919295072),(1180,65289115531160426537713800),(1181,1139530566788071520),(1182,13872906390121590038583),(1184,1031441423998853223),(1186,869297544702009446),(1190,4612140914428902522921),(1192,7859141730651176378516),(1195,968391030155190374),(1196,125909249368197),(1197,1031445275242807449),(1198,1010273924621856611163716468781),(1199,64987621946024667106189460),(1200,869292046204280985),(1201,15302344762),(1205,125907236061286),(1206,93696104699460626340290579),(1207,567043036882735793081651765394),(1211,175926223028269),(1212,1441187618846335021),(1213,1139536611417333862),(1214,1031445275444158674),(1215,963853891261964377),(1216,7010591510958326489190),(1217,103366736637259346346434585),(1218,130853226438758),(1219,3416373),(1220,6789163015433339699296),(1221,1139527813981954144),(1222,208915598770235),(1223,3449141),(1224,139104060186805),(1225,8117540287063797285021),(1226,69218862436265361770061926),(1227,8449581680388623188137),(1228,7047484991408358826129),(1229,990909026748538976),(1230,3547457),(1231,169328482099220),(1232,169328750534692),(1233,14228455545),(1234,108312969625746),(1235,117112149942434),(1236,1139527816263868512),(1237,1026915284316102803),(1238,3383607),(1239,9408681745840482754707),(1240,16711590057),(1241,124259512311955),(1242,16711606453),(1243,990910676015915104),(1244,3088695),(1245,136903493353625),(1246,136903493345433),(1247,3416445),(1248,8449568151995675738214),(1249,37783433305410892592562201),(1250,1148538865755619424),(1251,169328750534676),(1252,3121461),(1253,117112149655684),(1254,118211795796064),(1255,4464643538976615301152),(1256,139104060350560),(1257,46524764860515153265428420516976394246),(1258,125358687854678),(1259,106390084249006641569308697),(1260,7859159751647963676829),(1261,824254399589310608),(1262,990910679572750483),(1263,824251651548455014),(1264,17114341559),(1265,7010587004609315938406),(1266,154484940767252),(1267,118761685950662),(1268,1441187617638162457),(1269,14020660528482165817444),(1271,3449209),(1272,959370087072440467),(1273,968391031967105126),(1275,136903493329049),(1276,4612172457769041264672),(1278,2089023),(1279,139102516584605),(1280,8449599694786326741081),(1281,125908175700131),(1282,1031445275242430612),(1283,1031424932129742981),(1284,138554371711148),(1286,125908175700070),(1288,125907236061347),(1289,139103523274797),(1290,833265447134494760),(1291,139102986444981),(1292,8412440461270913384512),(1293,1139536063003795501),(1294,1148510821765619737),(1295,14563876984),(1296,833258850064728116),(1297,16711614617),(1299,7859141721854412218504),(1300,176475307679780),(1301,8449401514412490408072),(1302,1031440871222247452),(1303,7121258459103539544200),(1304,846777897163366547),(1305,8449581680388622934118),(1307,139103590424749),(1308,65289853454972069885542548),(1309,990912329042010260),(1310,17114341563),(1311,1031427681110368419),(1312,9408708775686597656730),(1313,846777897163497635),(1315,1031443625975374005),(1316,869295345544495252),(1317,37783433354926297895436300),(1318,828762948092846230),(1319,6789226075724264423568),(1321,1441187617906696224),(1323,1396149973036736550),(1325,125909249728676),(1326,869291496448508057),(1327,208915598639163),(1328,972894630654935187),(1329,125908376404005),(1331,2398315446753187569689),(1332,6789163017633034084454),(1333,824258248953856148),(1334,9334881263146218397865),(1335,89462835157434469720555528),(1337,9408681751339047674018),(1338,1139547059462307960),(1343,9335034389382376636596),(1346,2040021),(1349,1031448573777354885),(1350,124259244089522),(1351,1693419988264427607),(1352,139102516682909),(1353,1022438076189417620),(1355,14020556938545722269804),(1356,6085460710890110692861538700902412),(1357,7859033637662579933320),(1358,16711491737),(1359,208915598368813),(1361,139102516633757),(1362,10330573032681254363156),(1364,7121298999747529793705),(1365,1139528917520195737),(1368,9150314730021503279224),(1370,11585104753182225391642),(1371,129757741859029),(1372,959382182505381981),(1373,208915598639155),(1374,855787295844180131),(1377,5030493192607359946244923663122552),(1378,169882936098924),(1382,117112082473093),(1384,990912329042010308),(1385,169335864074290),(1387,1139531116543770772),(1389,8449599696438547857613),(1394,869297544769216676),(1403,4612172442925231693872),(1404,544983936980631572),(1405,562985691509088301),(1406,11437445230550093021225),(1407,1387141124380270633),(1410,3514649),(1411,36574359871278289061593108),(1413,12483649703),(1414,11585325460900047896602),(1420,1441187619047448601),(1422,968375087236694163),(1423,8449455562006669402260),(1425,16711688373),(1427,7859159753297432559773),(1428,136903493230745),(1429,136903493427353),(1430,8449478081654275063981),(1431,11437373172956055093273),(1432,7896035226495780937880),(1433,136903694753975),(1434,169328482099236),(1437,65289853454974268908798100),(1438,17047519353),(1439,57430876315714855898464410),(1441,17114259615),(1443,120960709206164),(1444,1387141124380139545),(1446,17047027833),(1447,17047396472),(1450,26598766310931001180864532),(1451,26598766324441800062976008),(1452,842272647731773588),(1453,2398355982999265525792),(1456,7121289988698977632404),(1458,1711436584387567645),(1459,16711606441),(1461,125358956970084),(1463,92369782481033),(1465,206716306989143),(1468,828759099802173585),(1469,66497856896837421186056339),(1471,136350716960808),(1473,17114292407),(1475,4612231004565740625940),(1476,4612235524110300184664),(1477,136354743648359),(1481,208915598639149),(1482,990909030104359060),(1484,169334790332466),(1487,1387138925357015081),(1488,1026913077574344741),(1489,100066833408054),(1491,11806353092075116109849),(1494,118761685459091),(1497,117659958976631),(1498,11437445230550093045801),(1501,41209982844859937989801820252569600152),(1505,106115422715932),(1506,92369178271768),(1508,106115691372688),(1511,855787295844049043),(1512,954846687443263509),(1513,8449410519962276364451),(1514,125355600846888),(1516,36874525160252848241590292),(1520,131403183644834),(1525,1441187619047579689),(1528,262472608100405034160608231430),(1530,846777897163530403),(1531,2040023),(1532,175926223028265),(1533,1445684620799877161),(1535,136354744041592),(1537,9335119980317432512564),(1538,175926222970927),(1541,136903493329065),(1542,837735505751171127),(1543,16711688375),(1544,125909249466501),(1546,65288783485265699161686164),(1549,846786653651262990050518360095),(1551,2398315447853504561184),(1552,129757741859021),(1553,136352395354232),(1554,1139514622123343916),(1556,6936804533563640979589),(1557,1441187618846138393),(1560,1139514621720625180),(1561,614076294861681134167680811156),(1562,869298094457921684),(1563,1139514621720789020),(1564,1261056276323049479),(1565,1441205211435089949),(1567,9150580473189266333816),(1568,819754096349077556),(1570,1441292072853545001),(1571,138553096503420),(1574,1062975419295498403),(1578,121510330343571),(1581,1396215947962236935),(1582,99517815881782),(1584,8449478081104518152220),(1585,869298644078395420),(1586,9150652539580336504876),(1587,1441187617638129681),(1588,75262569062026832405233688),(1589,136354744041512),(1590,41210449360086653717811972865256259684),(1592,96725650673923516201844767),(1597,124259512262803),(1599,1116992225403764856),(1602,8449455563656137965612),(1605,169882935853115),(1606,4612235516959112183844),(1609,1022435876964696212),(1610,1031443076219175060),(1613,118211795894470),(1615,17114341535),(1617,4612235493320216125472),(1621,1135009372893569078),(1622,959382182505422996),(1624,8449478083853298245780),(1626,990910679572963476),(1628,16711590041),(1629,84628386433217747979804692),(1630,124258908020883),(1634,7859150744447635071034),(1637,16711630906),(1638,6936876267617840779204269000892438),(1639,16711868629),(1640,7121289990348245041297),(1641,9150616477794412150904),(1643,16980222140),(1645,2039961),(1646,139102919499964),(1648,1441205211434950681),(1650,990910679707459780),(1652,1031441426414936228),(1653,65289853454972069885542553),(1654,65289927187888124550340744),(1655,25502392427),(1662,1441205211434917905),(1665,208915598630941),(1666,208915598680155),(1668,1711436585126076507),(1669,208915598770227),(1673,1031448574113259684),(1675,1072082673599152034199323746312),(1679,1441205211434975257),(1680,208915598762029),(1684,1121514519010910377),(1685,11437535316287005581337),(1687,1878069770264682516),(1688,12483076154),(1689,7674737355152875118757),(1692,4612140932570844381229),(1695,139104060399829),(1696,7969822189595405746312),(1697,65288746528717261757423752),(1698,175928370536465),(1699,175926222757905),(1701,1693419988264427545),(1702,4612231007312170688537),(1703,1031423831544315944),(1704,7859141738347287961736),(1706,5030488246590375301226297874907284),(1708,981896881436541108),(1709,8043699249427864813717),(1710,120960977117331),(1711,9335169524312118607992),(1712,828755251310133393),(1713,1148520721598955670),(1715,990909029164490905),(1717,954846692007223385),(1718,7084364974254185283648),(1719,139103053717600),(1723,1031427131153162388),(1724,116561118855217),(1728,1657456061760274480),(1736,828762948092846143),(1738,208922041360492),(1739,7969952807180618244249),(1742,4464643538976615276576),(1745,828762948696850591),(1746,66498963701488990584733843),(1749,824257699868868660),(1750,855786745887121574),(1752,9150544416351546679416),(1753,1116993324915392632),(1755,169882935984220),(1756,208923115102300),(1758,103367695912989924295893017),(1760,1031443076219551892),(1763,815249400431583365),(1764,1117009262330716247),(1768,8707894651364685750405),(1772,9335038892430503157900),(1774,8449599694786998206597),(1777,1139513522411446420),(1779,125355600846948),(1780,1441187618846335017),(1781,11806353092076055748637),(1782,1387137825308483604),(1784,959366238043398301),(1788,824258248618221716),(1790,11437373172956055117849),(1791,16711852185),(1793,1135043460841013357),(1794,64382863906313925882445964),(1803,208915598516253),(1804,208915598680141),(1807,1121522215592165524),(1808,123615100264523036400721926),(1810,139102516519069),(1811,139102986395821),(1812,1441187618846335024),(1813,139102986395829),(1816,139103053717532),(1817,138553297174556),(1819,9335119972063175688236),(1820,1031445275444158612),(1821,9150332724075624693846),(1824,1031427131354554541),(1827,1012654901366972714194714017796),(1828,136903493345449),(1829,842271546609270838),(1830,1139547059999383672),(1831,990910679573217413),(1834,972890232608399496),(1841,1121521666104262752),(1842,16711843926),(1846,1139532215988355229),(1849,9150616484391481917560),(1851,2398355982999265452057),(1852,124258908332195),(1854,983017480915911197966488092676),(1856,1139547059998924920),(1857,124258908332215),(1859,1139547059998621724),(1865,125908712857797),(1870,68915450200581002192322588),(1871,231450889068580),(1872,15302557817),(1873,1603406818917769252),(1875,846777347407683732),(1878,102262634897459),(1880,815242252061605928),(1881,6973684503757633945628),(1882,9150400302811999830056),(1886,626472620068435594633603653752),(1887,9150400307211321622648),(1889,65288783422205408773832849),(1891,36573252963067569612496921),(1893,10847144907794861588519),(1894,9335119980317432447020),(1895,130307430383661),(1896,1121498023382646808),(1898,41210530464962942217978345482055991416),(1900,55617339985314324970913836),(1902,36574359871296433486536729),(1906,136350717378584),(1908,56826302738939602538954792),(1910,842272647731814548),(1912,7859128216003466666008),(1914,3726535070953660391469),(1921,959369537316626589),(1923,64381978345502597952192540),(1926,1391679362986172466),(1928,2287643992258494275606),(1929,959369537115160733),(1931,9150544426797242687608),(1935,851283137400242204),(1936,6973684503756694421532),(1939,139102516641888),(1940,74961850384259005312835704),(1941,5030513007506928803144281770623124),(1945,4464643538976615112721),(1946,229256563998765),(1947,1711436584052170797),(1951,2398342471099462352913),(1953,14631403698),(1956,9297978736455878959163),(1958,544983937114873876),(1960,544983937383309332),(1962,74960263824626288496746541),(1964,55012323461460085367480360),(1967,9408681751889541742758),(1972,102266795630643),(1975,97020909241572704186195990),(1977,120411020517526),(1979,10994736881380318601255),(1980,2398355982999265476630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a0d2c3ab025d 0x5641d581a5149a 0xf3433883d282b3 0x1972172c2e5034b) (w 0x564460827904ea 0x5bc0b586ee82b3 0x159430d88bc84eb 0x5661d58a2302b2)) (q (w 0x95c06084310549 0x44c34282170f2e 0x49c29b83ab00d2 0x22f40958129024a) (w 0x420acc4e502b2 0x276a1c6c5ad0b42 0x176433c83990f4e 0xe5e13c83ab0ffa))) (q (q (w 0x30521e6c49512e5 0x23b21e9c3a1068a 0x168c2f044318946 0x13963248018892b) (w 0xd3c138805b0ff9 0xeac1a7844d002e 0x289c4a3405b92e6 0xd443fe80630756)) (q (w 0x1136440812512e6 0xe5a289c3ab1029 0x25cc289832b0c2e 0x15d424b84f88657) (w 0x259463680c1038a 0x277c10b805d0756 0x14dc02d87ab049e 0xcac3d540c1824e)))) (q (q (q (w 0x220422680c100b6 0x3062c785de80b7 0x1fcc04b865d12e5 0x1761e6888100ba) (w 0x4940ae80bd0551 0xeac13887ab03de 0x25cc6d987fd00c6 0x1ff403183ab054a)) (q (w 0x220402e89731b66 0x103453a894680bb 0x114c2e98ccc838b 0x1de4378875d0cce) (w 0xa9639a873b131e 0xd840708951128d 0x71474085e1054a 0xcec06e82270632))) (q (q (w 0x22844b2863d11e6 0x2ec5268117082e 0x1e0c2f5849d1332 0x56430886570756) (w 0x9c409387fd19a6 0x88408f890712e6 0x64c0c6885e8177 0x1ecc34a8a4b01c2)) (q (w 0x2ec4b8840f0d3e 0xc641538999016a 0x1ff40318095044e 0x18f447981590676) (w 0x9c44508cd312ca 0x25cc1d58783082e 0x259430b811f120e 0x26644f140bb99a6))))) (q (q (q (q (w 0x1ff41d5861704f2 0x287c0b3415992e6 0x2ec3d5803902b2 0xeac75a8cd312ca) (w 0x1ff4031805b00ba 0x17ea05dc88112e6 0x25c428d88e30316 0x26fc2fc894703de)) (q (w 0xc640ee84530eb6 0x251a0acc85f002e 0x10340ac82030ad6 0x105c30b896504aa) (w 0x4bc1ca8ac304f2 0x18c05d8017024a 0x25cc1d587fd012a 0x220408f890700ba))) (q (q (w 0x251a02dc05b1142 0x36cc04ac67b159a 0x2e2c13c405b80b6 0xd341498f5f19a6) (w 0x25cc1d5805d00b6 0x1c44b9405b9102 0x2f243f88b7880bb 0xb6205dc3a50866)) (q (w 0x174483411f8aaa 0x17602d883b1846 0x5662d185b31269 0x33a447c8d5b1929) (w 0x3c5c5b0418b8ace 0xec44f88a431d6a 0x244444e418d9102 0x22720c9c6250c3e)))) (q (q (q (w 0x169c56841c58c46 0x34fc2dc88948407 0x27f445242218d66 0xa9618283928527) (w 0x1a3a153c3911149 0x16cc44a43058aee 0x43c27d432b8b46 0x169c44a439193e2)) (q (w 0x22821cbccd70727 0x1fb21e6c897150a 0xdb434c440d84d6 0x103e2b68e1f11ee) (w 0x7d44d581391535 0x2252219c3b700ca 0x39c1e4444d919a 0x2084217888d01cf))) (q (q (w 0xf34345856f08aa 0xd640c78f1f068e 0x2082229c00b1e06 0x12ec446843301ce) (w 0xf343458441085e 0x244422a800b1e06 0x113455188a308a6 0x3c7c0868741068e)) (q (w 0x39e4528359031e 0x3c7c08688f70a21 0xf340738359031e 0x114c4ff88a281cf) (w 0x2252073c0e7114a 0x18841e644338b76 0x2834229c89d089b 0xee297852d0076)))))) (q (q (q (q (q (w 0xee01d85b90725 0x721c9c7a30799 0x64c432401d8aea 0xf34083856f1b2e) (w 0x16b444a4193910e 0x13e600588a48977 0xe7c52183911d4d 0xe4427c84108723)) (q (w 0x13e644388970726 0x14bc29885a10b09 0x14462b3839f11ce 0x9c4289cf5f1149) (w 0x144408780fb0126 0xe4427c8f1f0dee 0xd144518393073e 0x225c0c98821110e))) (q (q (w 0xb6227cc3cd111a 0x22741cf8b310c32 0xd146b78567132e 0x154c76e42d9879a) (w 0xe446c88c3105b2 0x3ec0878093079a 0x2cc216cc39f1042 0x24c16c867f0bde)) (q (w 0x20841e6810f01f6 0x9e476c42d9873e 0x14461e6867f0d02 0x2c7444c85511db9) (w 0xf344c08279082e 0x18641e645118a22 0x23c75885110a5b 0xe4461882d914d6)))) (q (q (q (w 0x20841a28287073e 0x225c44681930726 0x14d2047c4f9110e 0x39c7894193934e) (w 0x26fc2ac86e285b3 0x1edc71085970b22 0x1a341178af91712 0xe4606e815b0aa6)) (q (w 0x14c42c780e10261 0xe4e2468517066a 0x2e2427cc0e10df9 0xe4c44c855115f2) (w 0x3742b3844d113a 0x222c34f83cd0676 0x28141c8889c8727 0x2be45c480e10b1e))) (q (q (w 0xe4c0ad8553044e 0x223c3f188a30d3e 0x222c19d83cd01ba 0x281444e4391811e) (w 0x16f411383938c42 0x3a439f88431342 0x1a3457c87c101c2 0xcec1e680dd0aa6)) (q (w 0x14461c8808f1116 0x1c1c0ef83110b15 0x113c0d286a302e6 0x1b1c10a82a108a2) (w 0x267439f8c2b1342 0x3a407580e30e96 0x1a3457c87b50f82 0xf3406e888f0fc6))))) (q (q (q (q (w 0x22622acc88b0676 0xa4c2ac8551066a 0x23c44683cd113a 0x14461c885111ade) (w 0x226428b86190075 0xee1e6854b0aa2 0x77c3c786cb05c9 0xa843518451089e)) (q (w 0x2be407180eb1d8e 0x1cfc3da874b0676 0x1a343e0899d1856 0x8bc14981df81ba) (w 0x1a343e0873f1342 0x223c3f185110076 0x222c44683cd01ba 0x5d201dc391011e))) (q (q (w 0x147c44e42938836 0x219401d8821089a 0x9e4289403b912e 0xeac01d834d0a5a) (w 0x20146b042e590ca 0xeac13c812f046a 0xe4612b84fa846b 0xb9444e82a70469)) (q (w 0x296a11ac8650076 0x296a172c5ed048a 0x144644b844d8cee 0x219444b861b1209) (w 0x131420a4513879a 0x1d1c0be8e93112a 0x341ed83e3023a 0x1444289411d94e6)))) (q (q (q (w 0x24c28d811c87c7 0x10f417283e304ae 0x23c1ac888d114a 0x208401d834d10ca) (w 0x2cfa01dc235112e 0x23e09a80d7013a 0xec04ec6211139 0x1554672403b879a)) (q (w 0x8d6633878e823b 0xee1e686270075 0x89c070858f0379 0x1cfc4d089c714be) (w 0x6f63db89bf0f82 0x14ea01dc9e10075 0xf8e68188f119de 0xf8a20ac62d0379))) (q (q (w 0x9e405d43e39c2e 0xee01d88a48177 0x1fb217bc2f708d1 0xd0c4b644c58242) (w 0x1a6c34e853a8687 0x144e0748af88a23 0x17b473c451f8672 0x14ee2cd8b888a5b)) (q (w 0x13ea2acc71d0a71 0x39c0e3821f006a 0x21201ac9f1164e 0x14d40d5848f0912) (w 0xec493823b0202 0x4042b7816102ce 0x12a464d408583ee 0x4042b781670a6a))))))) (q (q (q (q (q (q (w 0x8ec042851703ee 0x14d424681c4810b 0x21942b781010476 0x196a042c085077a) (w 0x2bf459788990a2e 0x21944d583410266 0x39c1d8845b1116 0x22240428821006a)) (q (w 0x43447b84170076 0xd2c24784fa806b 0xd44ec8b3b0692 0xb644434035821a) (w 0x39e1228390810b 0x4ce01d8e291111 0x22740d5c5670529 0x21941e686210c36))) (q (q (w 0xcac44b8133063a 0x359c51d85848267 0x78c41081010ade 0x210c44b85bd08a2) (w 0x222420c81331bd6 0x186c17341338076 0x4cc451888f0fc6 0x4ce01d8889079a)) (q (w 0x71608383b712a1 0x225a0e3c2190eb1 0x3dcc44c854d11f2 0x2224341868d0a96) (w 0x3b3410cc3cd0076 0x86461088948477 0x26b41c181170476 0x10641a086830eb2)))) (q (q (q (w 0x1f8c44781c71146 0x27bc310889d0946 0x22241e681330eba 0x2082099c2a70076) (w 0x256c612854b0a3e 0x146432986b712fa 0x22241e684cf0b4e 0x222c55188430076)) (q (w 0x10840ba42198266 0x267426d8d47180a 0x3b3404e41758e7e 0x225c11083cd0432) (w 0x7960f285028433 0x225a110c4210705 0x195430d84a3156e 0x8ee26783cd0432))) (q (q (w 0x1e8a16cc56711f1 0x210c6b38821005e 0x223c3f188a50bae 0xec44486830d1a) (w 0x228c44b848d079a 0x10cc42142e78432 0x8ec44787e30bae 0xec44486830d1a)) (q (w 0x8644518897079a 0x19ac2e042e785ce 0x2b3429881490202 0x22642468517066a) (w 0x152c2a9854d1042 0x8641e6889705ce 0x8ec25d42198476 0x160c3d1423b8432))))) (q (q (q (q (w 0x8ec4be89dd0cee 0x225c10c856b079a 0x15440908b0685cf 0xcd429a889901c2) (w 0xf34341823b03aa 0x159c410803b1112 0xb9c44b848d0432 0x3842a88af88477)) (q (w 0xcd429a83391132 0x8ec42185b1010a 0x22241e68567091a 0x864099888b0076) (w 0x21617388971042 0x4ce28b85550a5d 0x2161e680850139 0x297c04eca3d1115))) (q (q (w 0x16445c442198b1e 0x163c1c9423b8d3a 0x1cfc1ad822701c2 0x1a3419c8af90f82) (w 0xf3401d88890d06 0xcae246860685cf 0x1abc3168639113a 0x26fc1ad822705ce)) (q (w 0x1a343e087b70e7e 0x22241e683390d06 0x152c64a42e78076 0x4c404e439185ce) (w 0x214446839101c2 0x11344be409d914a 0xb9c2a5809d0b1e 0x146c07387a2813b)))) (q (q (q (w 0x8642a583cd12fa 0x89c1ad898f0f9a 0xce4042888d013a 0xb9c452803b1112) (w 0x32f456b409d88a6 0x219476680e70a32 0x189c3fd87a50946 0x114c24683cd054e)) (q (w 0x177a04ec09d1146 0xe5c50b40e79266 0x866042888d07fa 0xa9e247810f0a61) (w 0x1b0425785670119 0x352a173c085111a 0x19449c43918d06 0xd2032c3b3020e))) (q (q (w 0x210c63189ad03f6 0x154c1c8853b0f6a 0x222434180651042 0x221c042888d0076) (w 0xe4201ac3cd013a 0x22644108b2f1372 0xb9c01a85570ade 0x10dc44583410d3e)) (q (w 0x1b0420b842f095e 0x22241e682191146 0x221c042888d0076 0xd644b88a5013a) (w 0x1f64499850b0bc1 0x297201dc61b1006 0x2584027408584ee 0xdd41a58eb0809f)))))) (q (q (q (q (q (w 0x27614383b10ece 0x86628b85550a85 0x39b2173c05d11b1 0xaba1c9c6b70b7e) (w 0x19dc28d8519009a 0xe5e399867c855f 0xd6a0f6c1ed03f9 0x1aa473e8671046e)) (q (w 0xfc479341fd84c6 0x10ce5a48962879b 0x1fc2226ce310d6d 0x114e23584710872) (w 0x1a4a22dc62110b5 0x100401a44898ad2 0x213c21b8aa88803 0x27e2229c3bd08a6))) (q (q (w 0x10fc1ed44af83ba 0x12be2cd84ae8977 0x22d21f3c3e70069 0x4aa27dc68f0ada) (w 0x13ec45e812b866a 0x16842d688b28a07 0x22dc2a985030a3f 0x13ec45e88b50aa2)) (q (w 0x279c25285dc8a07 0x3cda2aacd6f19ca 0x26fc26188090b2e 0x8ec3e087b7133a) (w 0x1596341854d16e6 0x2eb44ac85ef0f2d 0x189c45d84a310ce 0x208c2a586210c36)))) (q (q (q (w 0x13ec45e868d0a06 0x13ec45e8683116e 0x22f409588b48af3 0x26fc5c9858f09f6) (w 0x4ae45b85790f6e 0x219a2bcc5671169 0x189c45d85bd852a 0x13ec45e86210c36)) (q (w 0x159445a851f0af2 0x13ec45e88ab0256 0x306a095c7e7115a 0xba4013451f8b8a) (w 0x1d5428f84250112 0x19bc2cb86e30dd6 0x342469086a90d5e 0x22648e8980804f))) (q (q (w 0xd22dfc071103d 0x3a44f245d384a2 0x21d43cc45d9888a 0x15a2eec0dd0d3e) (w 0xb2c166802109c6 0x2a64690879880af 0x1cec4c7872f0f9a 0x4011802106c6)) (q (w 0x1e62010c0430006 0x268434f833b1e1a 0x1dcc54c42cb81ba 0x162c39180070982) (w 0x1a744ae876c8983 0x13c426084e38c2a 0x1ffc1048d210596 0x10c2c587230042))))) (q (q (q (q (w 0xb2e227845703a6 0x1cec59a89a109e1 0x74c0218231089e 0x17ee67e831308ae) (w 0xb2e4c787cd0595 0x84260882d06b6 0x162c29c872f0e46 0x113c10482310bf6)) (q (w 0xc4c22b81d319fa 0x1cbc02b40218086 0x19cc41540578462 0x2164487891f118e) (w 0x173c2c885970d1a 0x8c19f833d1576 0x34846f6835b01c2 0x15c3e7873b0f7a))) (q (q (w 0x8c406e84c305da 0x347c67e844f0412 0x10c18984570396 0xb2c4d0402380a6) (w 0x8c2fd80210e5e 0x8667e82310626 0x2e7c148804709e1 0x1cfc57f82310042)) (q (w 0x74c67e844f0e42 0x8e189899d08ae 0x250a021cd2109c5 0x188c02bc965150a) (w 0x170c02a86ee8597 0x9a4023854f03a2 0x1560908689051e 0x25c431685d10ccd)))) (q (q (q (w 0x217c4a38a911172 0x26fc378814d03ae 0x1e043bd877d0db6 0x184432b828f051a) (w 0x153c48381210946 0xb2c2f8826b1c76 0x203c61f41d184ce 0x75c070885f172a)) (q (w 0x25c20a5c14d0296 0x9a62c78e4d0d4e 0x3841af8f291179 0x261c4df8269172a) (w 0x296c316814b0dfe 0x143c33789471172 0xa2c2a781d11306 0x128c2f5849d051e))) (q (q (w 0x17c41358e3b0242 0x24d20a5c2670596 0x159c16c80e709de 0x184c0a589471172) (w 0x9ac48384a30c22 0x282073c2670596 0x184c64f804b1caa 0x122c48380e71076)) (q (w 0xb2c2518611126a 0x20ec50f826704d6 0x9240f7404b81ce 0x296c28c86551b82) (w 0x128c4a38a1f1172 0x322c4d0414b899e 0x19046db8b3483a3 0x52e352814a84d3)))))))) (q (q (q (q (q (q (q (w 0x251c28c8e4d12b5 0x20ec025814b12e2 0x12e13582cb01ce 0x1b0433e842f0909) (w 0x21c06140e78b0e 0x1adc201846308c2 0x12ac30184d301ce 0x1a3c25184ad094e)) (q (w 0x28dc2678691076a 0x21e25187d90bd6 0x6c008801908fd 0x2524275808701cf) (w 0x17ac1be8287150a 0xf1413582670946 0x20c46778054810f 0x1de458287cd121e))) (q (q (w 0x135439a873d131e 0x1a941458655166a 0x1a7c56289a080ab 0x148433e87331996) (w 0x92412e847f034e 0x2a1424e828b00aa 0xed427d85730782 0x1fec316896b0d22)) (q (w 0x128c2f5868f094e 0x1e8449f826b04ce 0xf141358267150a 0x12e165804b010e) (w 0x146c28c84ef06d1 0x1566e08e390cf6 0xaf2043c2490069 0x12c224837d050e)))) (q (q (q (w 0x92654280fe8297 0x158401a414b8296 0xe406981108517 0x29d456b895b06ce) (w 0x44628c848d1c9a 0x26fc088815312e1 0x217c0ee84570eb6 0x16a46d88b948223)) (q (w 0x146433e821f0222 0x4842a78b568223 0x12bc42f415383c6 0x25c40a9883b1ace) (w 0x44449a8d5f09de 0x22e4316848d0946 0xa344a384a314b6 0x12c25185eb051e))) (q (q (w 0x17c40a5826b1c76 0x177a025c2670596 0x2dbc2f241118aea 0x13bc0a9c4bd1c72) (w 0x22e4246893509d2 0x12c4a3856705b2 0x9ac14382cb0296 0x52e3208c8c8097)) (q (w 0xd5a025c04b12e5 0x168c5b5426b81a6 0x42c07c8770851b 0x9461288786851f) (w 0xaf627d868d1179 0xaf433f82810a09 0xaf645a84fb117a 0x1d2c52b82eb0349))))) (q (q (q (q (w 0x20920d2c423135a 0x207c76883ad02ea 0x1abc4fc87d3063a 0xb2e3eb882b0c72) (w 0x76219eca851061 0x33bc377433f8f9a 0xd9e2b3897c86af 0x18141b4c25b0069)) (q (w 0x1a1a1e2c62d0c82 0x46a230c5a30b66 0x118e6bb83ed157a 0x1ada0b6c6a102d9) (w 0x12ae203848588c2 0x177c05f83070385 0x15cc23086c10d7a 0x271441f40bf907e))) (q (q (w 0x13fc6c041c388c2 0x72c20b85e10d86 0x267418c8d9d12ee 0x1a343de86f10f82) (w 0x73414944ad81ba 0x20744138d4709b6 0x192c20583f5106e 0x267439f84ad006a)) (q (w 0x70c2a5868d0f82 0x118435986b70c5a 0x20ec06e87d71056 0x70e414883f017e) (w 0x20fc05f803b1075 0x22201dc4610386 0xec41140898176 0x20da05dc4ab0077)))) (q (q (q (w 0x207c310854b052a 0x20cc34086270d1a 0x20c46b7861b023e 0x20ec227875d13de) (w 0xff44148319017e 0x2ec01a803b090a 0xee41f86c1082e 0x2ee3d289951209)) (q (w 0x186c3108279106e 0xc4429c411f978a 0x70e6a282db0f7e 0xd208fc11f1061) (w 0x101c01a41cd946e 0xb6e348883a8527 0x20c408f8a851075 0xf8e4df83e2823f))) (q (q (w 0x22c2203c9cd1285 0x216a230c97d0cf6 0x250c4a789671556 0x255419a8948890b) (w 0x28e402685308957 0xd2256c3b3020e 0x3fc45a44c18cca 0x19dc566814889ab)) (q (w 0xbe62d882f88293 0x59a271c0550c09 0x215a0b2c165019e 0x208a278c81d0242) (w 0x52427144ff8a06 0x96e12d8107091a 0x209217cc2f90069 0x11f429844e3823e)))))) (q (q (q (q (q (w 0xb7616e80348a0b 0x233c2a6828111a1 0x23522c8c61f0ac3 0x164443489410c32) (w 0x15844678553104a 0xbc41798a568ac3 0x13e027807485e3 0x391a03ac2b90069)) (q (w 0x3d4404c822b046e 0xae62a9868d02b6 0x20608580811c09 0x26fc710887303f9) (w 0x1edc11580e30e7e 0x56c11d8af90f82 0xce406e85530722 0xcec06e82b885e7))) (q (q (w 0x14ee34f853a8573 0x212289c5530a25 0x1442232c84f08ca 0x1bd22c8c6471cfa) (w 0xfe401a45c3868e 0x1016202803487f3 0xd21f9c3f30069 0xcb401a43ff87fe)) (q (w 0x9361268034865b 0xd212ec25d0069 0x91c01a425984b2 0x9061208034848f) (w 0xd2127c24f0069 0xfd401a43ed87da 0x173e325803487eb 0x1042209c2c30825)))) (q (q (q (w 0xb8c01a44118586 0xb7e16f803485c7 0xd22e8c64f0069 0x1f401a45e18c9a) (w 0x20e041803480fb 0xcca15fc2c3057d 0xb0c13043338586 0xca6194803484c3)) (q (w 0xd2205c40b0069 0x1fc01a42bb8576 0x17ee161865480ff 0xd2192c3250069) (w 0xadc01a42d585aa 0x1e603c8034856f 0xd2132c2c304c9 0x28ac01a4605945e))) (q (q (w 0x18565ac80348c0f 0xd230cc2c317c1 0x2cb401a464b8e4a 0x193e53680348c9b) (w 0xd2329c2c31015 0x2af401a46558ede 0x19766f880348cb7 0xd224bc4970069)) (q (w 0x2e401a4665963e 0x19ae71280348173 0xd2339cce90069 0x3af401a4015802a) (w 0x1a1e72080348d0b 0xd2349c97b0069 0x3b5401a46c39d7e 0x1ad635a80348dd7))))) (q (q (q (q (w 0xd237ac96f0069 0xbfc01a43d787ae 0x197e32f803485ff 0xd201fc03f0069) (w 0xb0c01746fd9e56 0x69e0d38034805f 0x28220bbc1770069 0x19d401a471d8586)) (q (w 0x1c8e71380348ceb 0xd2392c8110069 0x14a401a473d97ea 0x180630080348a53) (w 0xd23a0c8eb0069 0xb0c26947479136 0x12e616184b889a7 0xd2283c5070069))) (q (q (w 0xb0c6bc45f58bea 0x1d4e3a980348ecf 0xd216bc2d70069 0x30a401a460b8c16) (w 0x40e08180348edb 0xd23b7c9a90069 0xb0c19847739aaa 0x31616180c48663)) (q (w 0xd23bdcda50069 0xe2c01a406180c2 0x1df66e880348717 0xd235cc6b90069) (w 0x3bb401a4781935e 0x1e6616189ea8f07 0xd20c5c18b0069 0xb0c22a43238646)))) (q (q (q (w 0x5ee161817a88ab 0xd2047c2c3011d 0x94401a42c3902a 0x118e231803484a3) (w 0x1dea01ac25b0069 0xa4c793425b8616 0x1dee2d68b6a8617 0x51641e814512a9)) (q (w 0x1eba0c9c1930a5d 0x16ec5b5479b8126 0x19f23d1c85b0b52 0x443cd47af9396) (w 0x169c00847bf8032 0x1f8e294897c8f9f 0x21f2165c1dd0595 0x1efa3f9c369049a))) (q (q (w 0x2fc41e47bf8036 0x10a05fc68f0aee 0x294c26180438ffe 0x48c11044c38626) (w 0x88636988728247 0x348473e85910f21 0x3ec33241fd83fa 0x9cc15145918696)) (q (w 0x21c26042a3848a 0x2ac45bd86ea8983 0x2a1442a46eb8172 0xc1e18387888f23) (w 0x211a3fec63f10b1 0x26b420b8429176a 0x1e4442f885d0f6a 0x1e4430f885e8853))))))) (q (q (q (q (q (q (w 0xe8431847ff9082 0x23b406a804c8c63 0x131e25184c7186a 0x200e3c8862110bd) (w 0x20263c8862710bd 0x1a42f785cb0e05 0x200e401885a8b97 0x942404c8091081)) (q (w 0x15ec42d42518652 0x21543c8885f0c42 0x204628b89f29017 0x3ec08780931de1) (w 0x202c4044093820e 0x1eee3dd88549013 0x202e3c187250125 0x358c4f18b430269))) (q (q (w 0x2cd4531885a826b 0x215409a88470896 0x26744bb84170e7e 0x2024422885d0f82) (w 0x4d6425879110be 0xd4c09a85171031 0x9cc00b88550e4a 0x1e9422d401790c6)) (q (w 0x21244d08135844e 0x1f0439f8855002e 0x217c404884510ba 0x189c42040178f22) (w 0x1e4442f8017102b 0x20663d2885a802f 0x21543c8813510bd 0x19f43be89ca826b)))) (q (q (q (w 0xcdc33886a90c5a 0x128c35a886106b6 0x5c3db89bf10aa 0x1cfc09a89a11092) (w 0x1e4442f885d0f82 0x5e4018809108a 0xd6c3388f350f6d 0x217c42e87c10e7e)) (q (w 0x146445841358f22 0xd6c19b8855141a 0x1f0439f813510c2 0x21143c8885f10ba) (w 0x4d63c8885f08b6 0x4d411382391031 0x21544048845002e 0x5e3c8885f0c36))) (q (q (w 0x4d60f3820f0a71 0x642fa807d05c5 0x1d40c281830142 0x1f61aa83db07ba) (w 0x1df40c1c679071d 0x1407741858eee 0x30ac11a40ef847e 0x26841198229061e)) (q (w 0xe3e1a48a02846b 0x15bc6cb45298a52 0x19604b80648a73 0x1cdc11884f906c5) (w 0x92c4e58cac812f 0x21140838a0719d6 0xb842b78841012e 0x1f0439f8017074e))))) (q (q (q (q (w 0x12343c8885f10ba 0x146c026409790aa 0xe8c316850c809b 0xe9e1258a3f189a) (w 0x3ee42a80fb1e0d 0x1a7c4e58ab91711 0x30d452483a304be 0x11241ce83a701f6)) (q (w 0x1e4442f8855002e 0x15140dd81fc84bf 0x207412f88450377 0x1cfc42687db012e) (w 0x21743db89bf0f82 0x12343c8885f0476 0x89c054409790aa 0x1f6c1798b35103a))) (q (q (w 0x1f0439f8855109a 0x97e3c8885f10ba 0x15bc0838a610959 0x9c69543a7891a) (w 0x1f0439886410d52 0x97c42283a7103a 0x1de404b884710aa 0x5c22487b5135a)) (q (w 0x217c42e87b7137e 0x26fc54f884d0f22 0x1e4442f885d0f6e 0x1edc4df8a96804f) (w 0x215c3c8885f10ba 0x9e3208855004e 0x21142c780e11a5d 0xe9c28b83350a62)))) (q (q (q (w 0x153440e8857091a 0x5c013854b0aa6 0x1e4442f885d0f6e 0x1b7c3f1402790aa) (w 0x21c26082bb07ce 0x3d44e387771092 0x1f0439f80e1020a 0x12343c8885f10ba)) (q (w 0x5c1d388450ade 0x1df4266409790aa 0x146c2e084c10bc2 0x32b429a825f8a32) (w 0x1a940a4856f012e 0x97a04bc855091a 0x215212fc5311926 0x88c5dd44ad8ce6))) (q (q (w 0x12dc06b82d500d6 0x174c10b83dd07b6 0x1032035c3e706d2 0x21743da89ad09e2) (w 0x1aa06bc79110be 0x297c42483550852 0x174c1b48841108a 0x1f0c24b8777095a)) (q (w 0x26fc00b85e109ce 0x1e4442f885d0f6e 0x97c2ab858f012e 0x1ae42a86a5091a) (w 0x218c52086790bf9 0x5c52f884907ce 0x217c42e87b7137e 0x36e442a848d0f22)))))) (q (q (q (q (q (w 0x26fc03585c10b12 0x1e4442f885d0f6e 0x2842035c6a50b1e 0x2154246806b010e) (w 0x1784429406b804e 0x146c26087770efa 0x85e42a86770a32 0x3a0c42080d7108d)) (q (w 0x218c217818312b2 0x14cc00b80390f4a 0x35e42a8335091a 0xf9c06b8d5d0eed) (w 0x3ec422898d1092 0x21743db89bf002e 0x18b404b879110be 0x85c29985e110a6))) (q (q (w 0x296a06bc855091a 0x215406b85ed010e 0x1edc4df862d1b2a 0x35e3c8885f10ba) (w 0x10bc32d84270309 0x218c00b83e710aa 0x9c06b88b91092 0x3ea0c1c85500d6)) (q (w 0x211407dc369189a 0x1ac07081830262 0x35c42a848d0b1e 0xcac42a406b804e) (w 0xf7c141839a8307 0x392c21480d1019e 0xd7c4208777108e 0x60c11385d304ba)))) (q (q (q (w 0x3c0de884907ce 0x14cc07080fb108a 0x85c06b88b900d6 0x1cfc00b848d012e) (w 0x1e4442f885d0f82 0x23b2013c02710aa 0x128c42b88470a2e 0x19fc3408683108a)) (q (w 0x21543c8885f01ba 0x25e54f83a280d7 0x1b3c249857d10a5 0x263411386e6819f) (w 0x26fc3e0873f1342 0x1e4442f885d0f6e 0x33c1e240d19092 0x1aac35484df19de))) (q (q (w 0x21743db89bf109a 0x1a7c251879110be 0x28f406888451092 0x1ac0138855002e) (w 0x28f420940cf90c6 0x34600b88630d4a 0xf9c42484151319 0x1edc4df801701a2)) (q (w 0x21543c8885f10ba 0x34642a848d108a 0x1124068809707f1 0x21743db89bf002e) (w 0x2204bc79110be 0x8dc11586cf02e2 0x268452f8099058e 0x1edc4df87c10e7e))))) (q (q (q (q (w 0x2665e180168013 0x26fc320898d1092 0x1e4442f885d0f6e 0x33e3ff80ce81a3) (w 0x18b42c08b0d05bd 0x1aac35484df0d9e 0x264424869f0682 0x211c06785d30652)) (q (w 0x1ed43a58017109a 0x34404b806b004e 0x21743db89bf19de 0x62a04bc79110be) (w 0x9c42a85d305c2 0x5c04b8c6100d6 0x1e4442f881501a2 0x2812035c7bb004f))) (q (q (w 0x89c1ae809781c2 0x264424833b06b6 0x217c42e87c10e7e 0x11240358c37108a) (w 0x218442a8e31002e 0xf7200bc791004e 0x1004226402787ce 0x217c00b845a80d7)) (q (w 0x2c8c4b940178f22 0x24c1b78a108133 0x25a4207848d0d32 0x22144a589730c46) (w 0x26604c890b0cc2 0x2d32067c5b30d71 0x5a04cc0990cc2 0x1cf404940d183fe)))) (q (q (q (w 0x5a06bc6fd0792 0x261c1f140fb83aa 0x189c490897282e3 0x33bc70c808a8307) (w 0x1d6c4c389bf0e26 0x52a045c31d1a3e 0x5a0c2c33b0d3e 0x18c4ed418b81d2)) (q (w 0x5863c4816702c2 0x1720dec5b1002d 0x221446e862116ce 0x25ca0ffc9690306) (w 0x221446e8b670c36 0x9e405d42178306 0x2261d280888177 0x7fc10b80bb1295))) (q (q (w 0x60e0c1888511ba 0x5a0ffc0dd151d 0x158c2e542179546 0x8de05c80168447) (w 0x160c07a851b1959 0x124444f425f891a 0x128c12f894a8507 0xb565a68b3d0c36)) (q (w 0x1e92195c66b002d 0x186c4b4894b15a6 0xe443e0873f0c42 0x60c04c88c10672) (w 0x25a1afc2d5107e 0xce41ad899f044e 0x35bc04c88c10306 0x221204bc94b06be))))))))) (q (q (q (q (q (q (q (q (w 0x1a34313854b052a 0x25c4c387b70c36 0x26446080dd1ade 0x280204bc94b06be) (w 0x1abc30d868d0b1e 0x263c4c387cd0f6e 0xdbe04c88c101ba 0x3a400b85b11409)) (q (w 0xd6c4cf822701c2 0x189c320888506de 0x230419c809712ea 0xb5441f81830132) (w 0x296a04bc94b06be 0x221404cc4a30ba6 0x25c4a586270c36 0x1574438409792d2))) (q (q (w 0x25e31080968307 0xfa16ac3ff002d 0x1d7419f403f8216 0x39dc4c78421083e) (w 0x1084116433f89ae 0x7666028e1703b2 0x115a116c75d0f9a 0x272c4c9435f8fee)) (q (w 0x252c04b8b4e86df 0xe6e2b98696812f 0x14d41d1c101002d 0x2821e2c58f0b36) (w 0xa3435b42f585ea 0x5a067c401019e 0x16b4374428d83f2 0x5ac11043e38b42)))) (q (q (q (w 0xf4435682ad02de 0x1a7c3a787cd079e 0x3c840058f5882df 0x21b420488831d66) (w 0x25c43b801707f6 0x207c01a8bd48443 0x10442a588770aa2 0x1124110818f0d4a)) (q (w 0xf8c09940358796 0xb6426043e390ee 0x24c5ea83ff891a 0x21dc01a887907c6) (w 0x8840c786a50822 0x1c1201ac3cb0892 0x207c43c83450742 0x2bc37b854d10d2))) (q (q (w 0xd61108877006a 0x152c01a85551105 0x41c26c43a190ee 0xe8443c8551103e) (w 0x220c2a588771ade 0x65c2c243a1806a 0x41c29880351106 0x21e428b8553103e)) (q (w 0x21dc1d0854b0a9a 0x145c2ab8dc0806b 0xdc44728d4e8743 0x21dc30d87a509d6) (w 0x1ce443c437197aa 0x1a0461d881f10d2 0x14ec06f86f7015e 0xd411083711106))))) (q (q (q (q (w 0x37e18c84fc806b 0x188430d84b310f9 0xd601a837190ee 0x12ca1c7c38f08f9) (w 0x1bdc1b843e38c36 0xfc44418221103e 0x2a21b8c03510d6 0x188443e8dc1009a)) (q (w 0x13643b8371020e 0x207a054c9bf0bf1 0x1342b3856f0dee 0xd443583f11106) (w 0x10c201ac22110ee 0xe444348a470c36 0x166c52f87cd13de 0xf94435856f103e))) (q (q (w 0xff444188770442 0x159c5ea803510da 0xe441f1404d90ee 0x27bc43b83a7103e) (w 0xf944358a9f0f9a 0x21b41fe888307f2 0x8864348bd5006a 0x1961a280650fa9)) (q (w 0x46c310891110f9 0x145c30d806504fa 0x21f208dc345073a 0x9f431087571466) (w 0xa0443c427d8a6e 0x186c1ce806504fa 0x21dc110811b054e 0xd601a886d009a)))) (q (q (q (w 0xd444086e510ed 0x21b42df8096809b 0x27dc01a804d00cb 0xd601a888110ee) (w 0x13634583b500c9 0x5a032c6910776 0x1bdc1e488770016 0x207c03288810892)) (q (w 0x10bc22a85c28017 0x43454f886b068e 0xe443db89bf006a 0x194440888310d2) (w 0x26fc2fc801710ee 0x220443483910f6e 0x2f5208dc88300ca 0xd1c217887708c6))) (q (q (w 0x1f62110c0651102 0x1fe4353858f0716 0x5c086869f0be2 0x26fc110886b16ca) (w 0xe7443483910f6e 0x220440f800b10da 0x12643ab427d80ca 0x21f43f985910cca)) (q (w 0xd4086865d04fa 0x21ac5b280170d3e 0xe443db89bf0442 0x2c436839d10d2) (w 0x21dc0328881103e 0x2c436839d0236 0x96a005c883103e 0x2c04b411b98aa)))))) (q (q (q (q (q (w 0x43608680168017 0x88630b851512c9 0x22fa12dc0dd1881 0x3b3a095c8a70256) (w 0x24fa13ecddd101e 0x2524400890f0aca 0x25a1b8c947119e 0x1b0404b438b8d7e)) (q (w 0x16942da8010874f 0xf8e27d88bc8777 0x4fe4a3813f11f9 0x10366b7856b09c1) (w 0xf3c1e882ad04e9 0x544099813684eb 0x9cc11241378382 0x24fc09088ce82a3))) (q (q (w 0x1bac1dd87aa8383 0xfcc05c81f90f02 0x204c48f8175002e 0xfcc0fc86ea8777) (w 0x13cc4c7814683f3 0x163c0fc8017045a 0x247c1dd87d30d5e 0x17c470183391026)) (q (w 0x25c31181b70d4a 0x136c3e94147920e 0xce420c898d036a 0x1bbc05382d2836b) (w 0x1a7434d84dd0e5e 0x1cec210841f183e 0xc6469c814b1252 0x51c11c8b351dea)))) (q (q (q (w 0x188c08c81b511e6 0x17c448380971c06 0xce43528813123e 0x220c0d589668233) (w 0x27520a3c6270c42 0x1e3a0d5c68d0aa2 0x2be420d841d01d6 0xcec79981df0e7e)) (q (w 0x6ac47785510f82 0x17bc06e8725129e 0x22ec406891b10fa 0x84431386210c36) (w 0x3a40de8132836b 0x1df43bf41b781c2 0xcd41ff86770a36 0x145c15341df92fa))) (q (q (w 0xd720fcc8d10f52 0x16b456d41b7836e 0x103e4fe80968777 0xb7220ac613012d) (w 0x10a630283291616 0xff404e802d0066 0x16a400b402d84b2 0x27628c88ec8067)) (q (w 0x52a12cc5ab002d 0xdac2f344558462 0xdae10f8db101a6 0x92e2f6824b14b5) (w 0x31fc7398bd30f55 0x118e31a862a88b7 0x37e202dc62300b5 0x16e02d896506d2))))) (q (q (q (q (w 0x25a0d9c1b3002d 0x41c4a3443d887a 0xdda02dc05b092f 0x91e1a48247092e) (w 0xb241bb80950f55 0x15fa04ac2471072 0x28c4701831d07da 0x93436183691102)) (q (w 0x1a9402d88d9012a 0x31fc1ba4095920e 0x20e404a83f90c16 0x1db463f4095848e) (w 0x25c2123c2930d0a 0xa1204ac247012a 0xaec32d845b0606 0x40c41c80f30bda))) (q (q (w 0x16c1a383ed0c2a 0x40e1b48095076e 0x285408184b511e5 0x16c46c83b3120e) (w 0x91e1458103812a 0x50441c82bb07c1 0x23cc1a383ed0c2a 0x173c632897115ee)) (q (w 0x128c18e82470c5a 0x285402d88d90206 0xda404a83b3120e 0x25943118a1480b7) (w 0x25a02dc09500b6 0x3cc6764095947a 0x1a42b182530ee2 0x40e229809681e7)))) (q (q (q (w 0x4061de810112a1 0x253c0a0c56f125d 0x250c04d82478a2a 0x402142c64101ba) (w 0x250c142801703ee 0x40454e89648203 0x32e44b241019176 0xa2e43e8627050b)) (q (w 0xaee30d82810355 0x203448d80710542 0xb2604b869f01ba 0x3ac11485810ff9) (w 0x151467786ab131a 0x26fc1e8835d1342 0x1d643ad874b130e 0xb2419d869f17f2))) (q (q (w 0x142164c80d1236 0x3ccc18f8c1f0aa2 0x1c2c38386d110a2 0x37436581730e12) (w 0x263426f86ce80a3 0x56c4c787cd0d56 0x56e19d869f1342 0x1410a805107a9)) (q (w 0x1d2c20d841d0676 0x2444178f3e800b 0x8fc07187150e32 0x106c20e80050d8e) (w 0x253a002c09700e2 0x186c03b85510502 0x1464a1880d1236 0x163c2a581b506dd))))))) (q (q (q (q (q (q (w 0x7c075813115f2 0x1444a1833b06b2 0x143da82ba803f 0x203448d8051003e) (w 0x63c4a1869f01ba 0x7e1648942800b 0x56c4c787cd19dd 0x63c48d80051342)) (q (w 0x1600f809700e2 0x7e06e85530475 0x13243fa833b0bb9 0xfcc5e782fe80a3) (w 0x21bc02888e10172 0x26fc79986270eca 0x5c34687b50f6e 0x1aec0568553082e))) (q (q (w 0x243c310891b01ba 0x1a7c19d887480a3 0x159c17c409181ba 0x1a343da809111c2) (w 0x246487805101ba 0x25c017861b0175 0x1a94048862710de 0xbe310891b121e)) (q (w 0xba411f87170b15 0x273c6ce8363154a 0x75407489e91d8e 0x1cfc36d802f002e) (w 0x1a3479987c1133a 0xc3fa862101ba 0xeec3df4003800e 0x154448982d90a2e)))) (q (q (q (w 0x246c09d80030a96 0xe028890f0c42 0x25a003c449027d 0x2a7443b402f8d7a) (w 0x20c44a189470c46 0x12ea028cea11262 0x2a74418409180ea 0x25c34580ad943a)) (q (w 0x2e7c4e484c281c7 0x32e41d788b5119e 0x1d6c5d388311446 0x38c43b890f1002) (w 0x22d45cf88ce82b7 0x6d65118cb9075e 0x2004487808b09a9 0x56c4c381b51062))) (q (q (w 0x25a0adc0e310ee 0x23cc19d8bfb188a 0x14400b839307ee 0x56c26a868b1292) (w 0x6d666d883082b7 0x1d9c118815b14ce 0x21da0adc4d50892 0x25c345815b015a)) (q (w 0x152c0f28198815b 0x8cc114868f0b1e 0x1c3c3ca86b311e6 0x173c35a8a6701d2) (w 0x2524516875b0ec2 0x20040f1808b0eea 0x22d4028868b121e 0x21dc18e80ad0492))))) (q (q (q (q (w 0x2b641a81b501c6 0x38e33e8355027d 0x25642f7878b122a 0x251c224862710ee) (w 0x4fe02884a3015a 0x122c2748d330c05 0x38a0adc4a30f86 0x1e2c0ad87cb0a42)) (q (w 0x2b4224860d04e6 0x38e02884a312b2 0xe1a003c0ad000d 0x37642f280170a9a) (w 0xa8c19980b5017a 0x129c25484a50bf6 0x1e2c3d686030e4a 0x19f42908587100a))) (q (q (w 0x112426780070e66 0x24fc056894701ba 0x128c4ac87a7027e 0x25c02880e3100e) (w 0x44c1b88574816b 0x3144188069097a 0x1f0c24585e109d2 0x2b4028809709d6)) (q (w 0xe5c00340c5827e 0x2d44c2878b0a42 0x128c4ac80c50f96 0x2b44a389a300a2) (w 0x1461f78016800f 0x5a003c00709a9 0x186c00340b587e6 0x25a003c0ad128e)))) (q (q (q (w 0x189c43340ad9706 0x38e31386e8818b 0x11402387ed0fd5 0x203c47285fa808f) (w 0x39cc1b489cb1e2e 0x92c2518c111172 0x2362089c61d0f4a 0x14ca09fc0170bb2)) (q (w 0x14ca0adcdb10b52 0x357c632848d0e3a 0x10ac2ec80168333 0x243430c88d90312) (w 0x23c274827f0d8a 0x22c483842f0bf6 0x187448f88131076 0x6144798953012e))) (q (q (w 0x152047c971044e 0x134c6af808f143e 0xe40cc867b0742 0x22e43d28c6504c2) (w 0xa1c08983e30c3a 0x22e42b38054811f 0xa1c1308039011e 0x22e463287a50226)) (q (w 0x10ac09f408f8c3a 0x23cc217818913c2 0x20ec0458185120e 0x247c4098e39143e) (w 0x4fe6af897118ca 0x98c02582eb04dd 0x1f3414882cd1a0a 0x1cec4c786d90e5e)))))) (q (q (q (q (q (w 0x12f4029891f06c6 0x1ecc479852d0a4e 0x18b4246813f01c2 0xc541f18971044e) (w 0x844143811309a6 0x17c471d821d043e 0x86c2fd84e90e3a 0x357c04b87a5011e)) (q (w 0x12e30e88b918ca 0x13a4025856702a5 0x357c63285fb0e3a 0x187445c848d050e) (w 0x87c0f7836a8097 0x4c439988f2811f 0x25c441d825d01d2 0x2b5c656858f0e3a))) (q (q (w 0x56c00b808f0a66 0x12c28c867d043e 0x123425188b90f4a 0x12e08983e30c3a) (w 0xe52089c9e1012d 0xe741a2814305ee 0x42c07c87b0827f 0x46e1aa811a8287)) (q (w 0xb7401f8075122d 0x24404b403f80fe 0x13420a9c0a10123 0x2e40bb80f90216) (w 0x5de2dc86b882b7 0x186c7728747106d 0x16e435941898c42 0x6d63df85d10333)))) (q (q (q (w 0x206a0c4c68b0311 0x65a0c4c1890b9e 0x261c4cf80e10ada 0x5c4138deb0eb6) (w 0x47c20583f5104a 0xec0c4883b0d6e 0x1c20c4c1b50b4e 0x1dc20f2c0970c46)) (q (w 0x65c727800f1aba 0x1adc4b2840b0ada 0x169c28c835903ca 0x34fc2e78189036a) (w 0x754195400f836a 0x5fc03084d0832f 0x30ac3c782110b1a 0x5c205815b11de))) (q (q (w 0x9407080eb01d2 0x3ccc406891b0a32 0x18842e7862710fa 0x1b6c39f89cf0622) (w 0x37434687c1133a 0x3c0da85a70d66 0x10ca030c189032e 0x18433580170ede)) (q (w 0x37434687c10e7e 0x169c0c486b30b9e 0x38da030c00f036a 0x152c2a985510aaa) (w 0x3c359862100c2 0x3e0da85a70312 0x18626782d90ca1 0x253c28b85150a81))))) (q (q (q (q (w 0x6262a8854b02b7 0x1efa0cbc5e10f7d 0x65c0c441b58b5a 0x311a030c62100c2) (w 0x18840ad41898b42 0x6d20adc54b0aa2 0x1840ad81df05b2 0x77a030c5510a96)) (q (w 0x56e16c8197036a 0x1f0419d86db13a5 0x1a347638af90622 0x3a406e89cf1e66) (w 0x3a0dac33f03aa 0x23ba0efc0070276 0x3d3403b88d5015a 0x188448d880d01d2))) (q (q (w 0x145c30d854083cb 0x15440f7c94f000e 0x18840f282118a96 0x353403081b483cb) (w 0x1c09d81df12ce 0x18840f2891b101a 0x19d42e381ec836b 0x157c01b877083cb)) (q (w 0xfcc05c8bcf0ea6 0x8d400240378b52 0x246c00f81b5002e 0x1f0439f880d133a) (w 0x18844b385530d1a 0xfa002c0dd03be 0x13bc04081b1037e 0x1fc1f982e316d6)))) (q (q (q (w 0x93c3ba887c807f 0x2f3c01b8771007e 0x1447783f30172 0x1cfc36d802501c2) (w 0x1f0420b8309133a 0x154c34686bb139e 0x5c00380dd03c6 0x188448d880d036a)) (q (w 0x7943b8400583be 0xfcc05c828f0236 0x1e12012c0070b62 0x16042cf81730e1a) (w 0x1b1c26f821507aa 0x268452f898d01d6 0xcec61589c7046a 0x151401288ef0d3e))) (q (q (w 0x1d2c4ce873f137e 0x1a343da87c10f6e 0x246c4b3800500c2 0x25c0ef8621101a) (w 0x5c003813b01ba 0x84403b4005836a 0x9648d880d000a 0x1abc176812d0a21)) (q (w 0x190409a820f0d52 0x2a8c4b34037839e 0x1cc44df8977006e 0x1f043db899d0e7e) (w 0x15440d58d9d1e66 0x37418c81ef0a6e 0x23bc48d880d000a 0x6d400b8007004a)))))))) (q (q (q (q (q (q (w 0x942b38006804b 0x1631080050eca 0x16c42d68d5b0741 0xb641ac84ab12aa) (w 0x1c002813b0aa2 0x35bc23040258aa6 0x186c14a403785b2 0xfe003833510f2)) (q (w 0x163c2d880fb13f1 0x943208627007e 0x15440ad8319006e 0x1c09d854b0aa6) (w 0x62c5c34025800a 0x342a01bc58f0b62 0x38455b8af90c5a 0x159c4be8e390cee))) (q (q (w 0x1a343db89bf000a 0x1c012803701ba 0x22c02c8108800b 0x30e41748f3319de) (w 0x78c35d801f1a3e 0x1cfc36d89bf000a 0x1a343e087b7133a 0xe01280dd0006)) (q (w 0x1f044ce840f1255 0x1601280dd0d1a 0x50c33a811b0f89 0x255200fc0b907e6) (w 0x4f433786a3093e 0xcec4e382a1036e 0x1b4c3c6801f11ea 0x73c2d888171246)))) (q (q (q (w 0x5c0ef83110396 0x3b1c4bb844f08a2 0x1de47998003000e 0x1f0439f899d0f6a) (w 0x1401280dd0d1a 0x2a140034003881e 0x7e2d68188800b 0x14012c04b12c9)) (q (w 0x25c03880070c46 0x188c01240038006 0x4ec0cb877c800b 0x7b400b4025800e) (w 0x1c6401580ee806f 0x70c1ae835b0df6 0xcec001899d0e7e 0x166001833c807f))) (q (q (w 0x162030c5d30c05 0x18fc066405999b6 0x2ad44c683830b02 0x37420c869f03a2) (w 0x1cd43a589ad0672 0x1c659a898f0f9a 0x1084053804303cd 0xc644bb82d3183e)) (q (w 0x1cec39783390006 0x263c3ae8c050f9a 0x52412f4043966a 0x4e406c80da80ef) (w 0x22e1e1849a8103 0x16a053c00711f9 0xbac765405b8492 0x1361dc804c8173))))) (q (q (q (q (w 0x21fa06cc5a3142d 0x128c60840db873e 0x3be28d876a81d7 0x131a07dc475090d) (w 0xeac0b0410987fa 0x48e34481228237 0x1bd2096c6a108c5 0xcec4a641358a36)) (q (w 0x4f630d81468273 0x1dca0a1c2490df9 0x92406b41478492 0x52621a809681af) (w 0x25a0adc42f012d 0x10dc04b41618886 0x62621c809682e7 0x25a0c5c441012d))) (q (q (w 0x5f400b4097887e 0x5fe0bf801682fb 0x5a0cbc19d002d 0x68400b417982f2) (w 0x6060c08016833b 0x5a0d0c5bb002d 0x3e400b40838106 0x3c6078801681f3)) (q (w 0x5a0d8c3fb002d 0x102400b41b58806 0x6fe1f48016836f 0x5a0e1c3f7002d) (w 0x7d400b41cf83ee 0x7960fd801683bf 0x5a0cdc19b002d 0x3f400b410b8216)))) (q (q (q (w 0x1fe03f801681fb 0x5a03cc079002d 0x7a400b41e783d6 0x7ae205801683d3) (w 0x5a0f6c405002d 0x6bc00b41ad835a 0x5e0d48016835f 0x82a0c3c18f030d)) (q (w 0x63c08a41a9831e 0x7be0c78412822b 0xe9a0c7c18f0821 0x2cba0fac02f0baa) (w 0x1e406141f7881e 0x278a033c0670a16 0x3f40b341fb887a 0x15b4053405f80be))) (q (q (w 0x37f428f842482cf 0x1da43aa80490a9e 0x19bc06e85110dc6 0x6f429a40498d36) (w 0xcc51d420b8746 0x19042e985fe841f 0x59c34742118c5a 0x14ba0d1c1a302cf)) (q (w 0x8562b583a3037a 0x6ba10dc4a11399 0x18241cc41af80f2 0x5414f81291a86) (w 0x56138856f00d2 0x23ea094c7b90d19 0x5cc050421d8f7e 0x6c423842298312)))))) (q (q (q (q (q (w 0x18c114423381a2 0x642408504846b 0x15ac08380110036 0x7540de423f8b42) (w 0x68e0d1886c84bf 0xde2130c65b0125 0x1e0a131c3490486 0x251446d426184c2)) (q (w 0x9be19d833911ea 0x144a042c085109d 0x1e9412a88bf04de 0x220c31089671292) (w 0x1312137c61b0c4e 0xe843da8955135a 0x1ec445f80f90722 0x128c3d28a8b04aa))) (q (q (w 0x9e446d827304ce 0x259c137883d1292 0x186c31388830c42 0x95445f426f907a) (w 0x24244a480030f4a 0x259c30d883d04de 0x9be31388830c42 0x9bc13fc0771291)) (q (w 0x189c441862112ce 0x14cc07c880484df 0x252428787a5091a 0x201c24e853d1c66) (w 0x1b6c46d84450242 0x1ed43e080890ef2 0x22fc0018b731212 0x2522044c6810a9a)))) (q (q (q (w 0x20f4044825514b6 0x9bc464895504fe 0x18844b3861b0946 0x1d02044c6271106) (w 0x22e4246813d0e3a 0x22431388831292 0x22630d862112ce 0x1eb209ec2830445)) (q (w 0x16e43e742238bf6 0x6f42bc8e4e84df 0x29c33d8b191256 0xaf43e0899d0892) (w 0x9fe20780030a06 0xa0e1aa83530f2d 0xa3e3f3838107c5 0x22a41478dab114d))) (q (q (w 0x684008428f8506 0x9fc14742918066 0xc28182bd117e 0x5dc3e7872304ff) (w 0x9fc001828307ea 0xaf2147c449014e 0xa5600185030dae 0x29c1478319042e)) (q (w 0x2742147c27f0892 0xd3c020810b04fa 0x229c14a8d6f06a2 0x19ec4bc831919c2) (w 0x26741f18449014e 0x9fc28182bd0f82 0x10614780031152 0x38c413ec40f1631))))) (q (q (q (w 0xaf43e0899d014e 0xc224827f0a06 0x1adc13e81ea851f 0x140c15e87c1133a) (w 0xc13f8041051e 0x9f657d88d48083 0x1e6c13fc48f0fc9 0x29c049813b0696)) (q (w 0xa3e02083490892 0x29a06fc0df0961 0xd2c3cd844904de 0x104147813b0692) (w 0x11241c680a6852b 0x4ec1a4834b0f36 0x1a7c4e18041051e 0x92446c89710832))) (q (q (w 0xd141a388f3052a 0xa56147858f0082 0x27bc355839111b5 0x11443ad875d137e) (w 0x1124053838d03c6 0x4ec1a4834b0f36 0xa3c2c78041068a 0x152c153429f852a)) (q (w 0x29c0f1825e8543 0x1d8c14f425f8892 0xd241a5879b0542 0x112405380410276) (w 0xa54147825f0cf6 0x53f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4362510361),(2,136353737015337),(3,1736769),(4,513166580654382467659928696580814684782598),(5,76169152746272812272721960),(7,9335011851584909254700),(8,14631403653),(9,544758907138968248728580948104),(10,527418074075543799534678384684),(11,6936696432327499284508),(12,14631403667),(13,14631403683),(14,10268844128),(15,1135028616427438176),(16,792319407653467446512659537929),(17,1072093856531963388639928754217),(18,69219342083116677621710873),(19,7121298999197371154476),(22,76471679371606795022802988),(23,238),(25,121510733455388),(26,103915996905512),(27,95668316930076),(29,139098422247448),(31,71946493752998951630847978587239448582),(32,98968059519001),(33,20771378097804237154147269260521734150),(35,170436516552711),(36,2096685880863766288667298425703405334003503727870692671513),(37,1117018615964434473),(38,1121498024188772392),(39,1139516821147558041),(40,103916399665180),(42,1067479020265447572),(43,15301804132),(44,16710639669),(45,99516070953004),(46,136351723749416),(47,7969822190145161437212),(48,1031448572636504108),(50,136901345738792),(51,53198971783196258930622492),(53,1139527816665464860),(56,309504959495711182306547105820),(57,2535600811264852253656634515202054),(58,102816082649132),(59,125908376952985),(60,79724055724060),(61,7859159751647359606904),(62,584365129455949222403034472492),(63,77524495597596),(64,1017931175745011863),(65,112709404557340),(66,7121235938905842458726),(67,125905155678252),(68,16912449657),(69,136900540309600),(70,118760208998496),(71,9150544425697932386424),(72,846779546229661740),(73,959366237305086017),(74,1581243),(75,12819325103),(76,1031441423998435372),(77,37783396506507135588950045),(78,1017933926604660917),(79,846779546229547167),(80,11678236816),(82,37782916652445147303510038),(83,1736896),(84,1878069770600161309),(85,1072092950723209032990261174278),(86,1532087),(87,4612122903329330618397),(88,9150544416351278243960),(90,103916398542876),(92,1324114368425951271),(93,1031441424938508390),(95,136897519943704),(96,118757994004573),(98,98967321780276),(99,103367511405016790553763859),(102,427414925790639929054189556803002207272983),(103,9335079428121657344044),(104,106113677393948),(107,35394590075937753811403797627438374956),(108,1139531115201470560),(109,824258248953847944),(110,974901),(111,297125256650023527118807474201),(113,119860459012217),(115,14631403719),(117,125906229174374),(119,990909028157775968),(120,84122639949852),(121,4624921759466739755004862418591844),(123,9335011880180466909224),(124,117107988783132),(125,477431043625361412),(126,84122639835164),(127,1736885),(128,4624867288895642584720780221489197),(129,106115489931417),(132,9335083931726855446630),(133,117107988668444),(134,117110136283164),(136,120957017727072),(137,1581239),(138,7822230217109191819293),(140,614076292537116624464803979317),(141,65288746551240207293907040),(142,990910129817288800),(143,12282167320),(145,11437373174605322534943),(147,100616656592982),(148,36574359911843675285094432),(149,9298023804345707298861),(150,124825649640847370432765997),(151,828762947891437715),(152,563000534916046868),(153,990910129816895584),(154,69219120713224584116248620),(155,66498779211523657947078752),(156,563005482718371881),(158,1031442523510480998),(159,869299194305110197),(160,968391029215666278),(161,475425801314538005362042372140),(162,623986462939549739302179528759),(163,450664884761013567181590528044),(164,12953575607),(165,4612235486722341052452),(167,38053532907239305368790955268642349092),(168,68310876614821645363994726),(169,6936818042712248942636),(171,4464643538975810011172),(172,1139547059998621792),(173,12953575611),(176,12819292335),(177,7121289991998116544656),(178,7969822190145161552008),(179,2040000),(182,2494924568084579732527707745992708),(183,571695147480755868290649956702293539815430),(184,126035128678110234067312646),(185,12953575599),(186,1072086601833347569394869575686),(187,1139527817471950892),(188,102815008776220),(189,130307430506541),(190,102814740275228),(191,120406926319644),(192,120409073868828),(193,93700089916785079177633845),(194,562982392571469860),(195,837756402512576541),(196,12953575583),(197,12819325087),(198,74961259998380503423975464),(199,9298023808194400591901),(200,2535600814892957882582927252316166),(201,990910679572824212),(203,88521089064988),(204,139104060350669),(205,88521089130524),(206,121506840666140),(207,7895963151856090947624),(208,121510330736668),(209,12886278208),(210,15237276347502231412762),(211,1067479020399124524),(212,864779649342513181),(213,13872978481800488599577),(214,8117414157133414563868),(215,66497856775236931906011164),(216,106115557138460),(217,8117414157133011845148),(218,139101174472732),(219,139100905971740),(220,9150400305012298367096),(221,63144577091455758270603334582184124422),(222,121510329843740),(223,106115557187612),(224,963886880703848471),(225,139100906020892),(226,959366237774938265),(227,794795288617486432798153039878),(230,139103590424620),(231,106113677860892),(232,563000534916046884),(236,940931148534441470997924388870),(237,12986944727638819971089),(239,88520954880028),(242,106113677795356),(243,106113677910044),(244,88521357598748),(245,139100904849436),(246,103915995889692),(247,9298010295745848385565),(248,88521357598816),(249,106113677910112),(250,103),(251,1396163716932059161),(252,534854478986608841193046065206),(253,6899906540167058628710),(254,517280375533205571752782516897251877502980),(255,1693419986855059509),(257,1139531116745236676),(258,106113677860960),(259,106113677795424),(260,1441205211434975261),(261,7969952814325564178460),(262,1387164214527172653),(263,986407079945338908),(264,1031448570824204397),(266,959382179619274780),(267,139102516633628),(268,118211795402848),(269,118211795009632),(270,119860459208856),(272,16644866151),(273,9298190449625474580525),(276,12953575568),(278,126941823042827803957633030),(281,7121271974300937355292),(282,869299742785609865),(283,102815276302364),(285,4612231018859996078168),(287,8154420259462585720928),(288,92919806844972),(291,68916630792201721013370966),(292,2039989),(293,125908377051299),(294,99517145063468),(295,92919806599212),(296,1031430428882575404),(300,139103053766684),(301,100067638714487),(302,125905155432492),(303,121500397215769),(304,527419887648821736355079397420),(305,846776247090700436),(306,564556275143456271283753353261),(308,4612100379833232891940),(309,6863008549520194945173),(310,10847144907794660253730),(311,139103053717637),(313,92919941062758),(314,3501383071578177821898116451357111458084290566),(315,96218610196582),(316,100616656707686),(317,169878908936224),(318,68915486895881626600300589),(319,990909028023566469),(320,14430150758),(321,842272098378350644),(322,1026920231111426148),(324,15975173135896802664489),(325,1026920232118329444),(326,88520954478620),(327,120958292074521),(328,121510330146844),(329,139100905971756),(330,98414344282137),(332,6789163015433339715680),(335,1135005516750635033),(336,959382181498626137),(338,8818399452329718202543),(343,1062975420436734133),(345,309054435489309510021877967085213273018297121681571846),(347,96218744381484),(348,2535600811264852226633937239351302),(351,102266259726381),(353,6789194545578533494828),(354,1441187618577702937),(355,13909408013969573388314),(357,41375973990953736704457188358838525976),(362,106115556016156),(363,7010605019008362299436),(364,125908779966560),(365,101165271285784),(366,6936768498718703976492),(367,8707709976289287110700),(368,106115154387097),(370,125908376952995),(371,136347495350312),(376,1396176911071617071),(377,2535600811264852208619538729869318),(378,97318255968400),(381,131403519107230),(384,119989614136321549866778630),(386,16711360608),(387,1076465325107781728),(389,1139527815860584492),(391,1441187618846269481),(397,309504959495711181206230114310),(400,158471136067117589551607054342),(401,55617339998826774261727276),(402,106114751782956),(404,106114751733804),(406,106114751537196),(408,97318054649901),(417,11437512780695071793171),(427,7707625161601091249859906739765254),(431,119695462350815829554339846),(434,1121513419298078868),(435,1031445275242807392),(436,125906229436460),(447,64380908375745644525223960),(453,1949886),(455,8449554649994765680772),(456,1693419986854797337),(461,136902151053408),(464,125908511531156),(465,117108257234972),(467,190),(482,65289853454955023696666717),(486,1139527816263934048),(489,7969817698090406297748),(491,6789163018732612861996),(492,8449568161893159420006),(497,12080578612),(499,106115557187628),(502,103916399665196),(506,139100906020908),(508,106115557138476),(511,1031441423595733036),(512,139101174472748),(515,1026938925828833376),(518,9335034403127479705696),(519,63),(522,16040452198),(531,855787295843983507),(532,3914970575181272789438627425878060),(534,1697892797606453296),(536,1031439775671165030),(537,11364221272378262659097),(541,842274297670394025),(542,12819325111),(546,84628386433217749590450201),(547,124826203092707527279206455),(549,1387164214258737197),(550,139102516641820),(554,4612235486722341052457),(559,7121271974842505527324),(562,7121294485700998275174),(569,89070240825411),(574,108312768168068),(575,109412279795844),(577,7010587004609315938448),(578,8412404416530975735836),(580,136903493353568),(586,1139531116207931488),(592,14430036070),(593,15369789542),(599,4612172460517820334109),(600,540479238646857753),(601,1031441424803741792),(604,8043699249428670226477),(607,6641512495602214141981),(613,1824016129241743426),(614,112710814679172),(616,120407396073604),(624,990911779286196428),(625,10200989720),(626,1139541013222342803),(629,139103590522982),(633,14611532742963090702365),(634,309517956370640773950334025734),(635,139102516641970),(637,16711581748),(638,26296534919090384597655577),(639,98966247776308),(641,98962019614745),(643,869299193835233324),(645,14026940512),(646,4612231018860734251067),(649,4464548944141980246041),(650,15301812327),(657,136354743484457),(658,3210012722242485723161),(660,567040919971058679549296410668),(661,208922041360429),(662,125908175773859),(668,959367338091946137),(669,37783396506501087670788125),(671,846786653761970476089734520857),(675,208923115102267),(676,118211594076262),(684,1328587180855132166),(686,14564384864),(688,819721659145199670),(690,2535600811265627021416828173131782),(691,14564368480),(692,136903762026592),(693,119311307055200),(698,14563876960),(699,136903761535072),(701,1031441424804290662),(706,14631477445),(709,1765436344710070278),(713,106389051204313617468227613),(716,120957017260121),(720,121510733455456),(721,139103053766752),(726,121510330736736),(727,1387210952025743396),(731,139103052759068),(734,567043036882735776034455978024),(740,139102919499930),(743,139104127590444),(744,139104127393836),(745,125905424130092),(747,113945870481970540329541638),(748,29319661106850701928275993),(751,120960775880800),(752,130307497500716),(753,7969862727489610219665),(754,990910679237263456),(757,124258102853734),(759,118208842719334),(764,1711436584387452957),(765,138554371571757),(768,8707894634869057962028),(771,8449401512213265580076),(775,8338820134109770457190),(776,130857051668582),(788,7121298999747328417888),(792,6752323570481449033864),(793,208915598762085),(801,1711436584656314445),(805,106114751643692),(806,8449478081654275063852),(807,9334881263146218364972),(809,986391685037711405),(810,1031441426414854188),(812,16711688345),(813,855787295844098092),(815,9335169524311379607596),(825,1031441426414862380),(835,1031427131354554412),(841,1139536611148349484),(842,4612172441275964211226),(844,16711852216),(861,4464643543924417740825),(867,2028404381750012634529708617285636),(868,14499438098204019703812),(870,14647012050793696116740),(874,3210026235240525332505),(877,3547417),(878,15237708729900702588978),(880,7121289991998116413584),(881,1837526928123854914),(886,15385134061506068627506),(887,262470491963644309505084358662),(888,3481969),(889,32039744327097051387052036),(891,4612231007312975994905),(892,163418362088262686699541282820),(896,3449113),(897,972866589752885380),(904,3547421),(910,138554371711021),(911,139104060285024),(912,3547433),(914,842266049990410284),(916,3350827),(917,3416365),(918,37783433413506081218813977),(919,3481901),(921,120409074065540),(927,3547445),(928,1031432078149599276),(930,3449143),(932,4464548962834282094628),(933,3383611),(934,3416379),(936,990910129816936596),(939,756693807639068712),(951,1139527816263237676),(952,1026909785281298532),(956,3383639),(957,8412710712990266851424),(958,8707894651364685422636),(963,869291496448491673),(964,95668317397088),(965,116559105376388),(969,7707625161601091249870353375412230),(970,3514721),(971,810737003167514676),(972,14020660528482165227565),(973,729666712316706881),(974,3481957),(975,97867407704196),(976,125908511146086),(977,1026942225370349596),(978,125908376911974),(980,819744202422255670),(981,1116981777828708472),(982,129757741351014),(983,1017930625720795268),(991,119860458881089),(993,129757741686886),(996,16711688361),(997,14631469260),(1006,1396149973036736534),(1008,97318457319579),(1010,990909029164671124),(1012,4320608862524291282464005604655240),(1014,1396146124611698710),(1015,8338820134109770432614),(1016,106114751733918),(1021,129757741613158),(1027,125907370295398),(1029,64382199792007019057651756),(1032,118211795402854),(1050,2039904),(1063,106114550341785),(1085,16711852128),(1096,2548021),(1097,1783485382601162818),(1111,279253417023684628),(1116,129757741752422),(1125,15302557864),(1129,118761685950566),(1131,544983936980459539),(1135,6789217063020538429468),(1139,7859263336088862007444),(1144,119997251088368065889673222),(1145,12483231802),(1151,963886876610732057),(1152,93096623149233173021761572),(1170,130857252995174),(1174,4612172457768638652436),(1177,106114550341728),(1178,136354073247864),(1179,139102919295072),(1181,1139530566788071520),(1182,13872906390121590038583),(1192,7859141730651176378516),(1195,968391030155190374),(1196,125909249368197),(1199,64987621946024667106189460),(1205,125907236061286),(1215,963853891261964377),(1217,103366736637259346346434585),(1219,3416373),(1220,6789163015433339699296),(1221,1139527813981954144),(1222,208915598770235),(1223,3449141),(1224,139104060186805),(1229,990909026748538976),(1230,3547457),(1231,169328482099220),(1232,169328750534692),(1233,14228455545),(1234,108312969625746),(1238,3383607),(1240,16711590057),(1241,124259512311955),(1242,16711606453),(1243,990910676015915104),(1244,3088695),(1245,136903493353625),(1246,136903493345433),(1247,3416445),(1248,8449568151995675738214),(1251,169328750534676),(1253,117112149655684),(1254,118211795796064),(1255,4464643538976615301152),(1256,139104060350560),(1259,106390084249006641569308697),(1262,990910679572750483),(1263,824251651548455014),(1271,3449209),(1272,959370087072440467),(1276,4612172457769041264672),(1286,125908175700070),(1289,139103523274797),(1290,833265447134494760),(1292,8412440461270913384512),(1293,1139536063003795501),(1295,14563876984),(1296,833258850064728116),(1300,176475307679780),(1304,846777897163366547),(1311,1031427681110368419),(1319,6789226075724264423568),(1323,1396149973036736550),(1326,869291496448508057),(1332,6789163017633034084454),(1333,824258248953856148),(1335,89462835157434469720555528),(1338,1139547059462307960),(1343,9335034389382376636596),(1346,2040021),(1349,1031448573777354885),(1350,124259244089522),(1353,1022438076189417620),(1358,16711491737),(1359,208915598368813),(1371,129757741859029),(1387,1139531116543770772),(1394,869297544769216676),(1403,4612172442925231693872),(1404,544983936980631572),(1405,562985691509088301),(1422,968375087236694163),(1425,16711688373),(1428,136903493230745),(1429,136903493427353),(1431,11437373172956055093273),(1433,136903694753975),(1434,169328482099236),(1443,120960709206164),(1450,26598766310931001180864532),(1453,2398355982999265525792),(1458,1711436584387567645),(1459,16711606441),(1461,125358956970084),(1465,206716306989143),(1471,136350716960808),(1476,4612235524110300184664),(1481,208915598639149),(1484,169334790332466),(1487,1387138925357015081),(1488,1026913077574344741),(1489,100066833408054),(1497,117659958976631),(1506,92369178271768),(1512,954846687443263509),(1516,36874525160252848241590292),(1525,1441187619047579689),(1528,262472608100405034160608231430),(1531,2040023),(1535,136354744041592),(1537,9335119980317432512564),(1538,175926222970927),(1541,136903493329065),(1542,837735505751171127),(1543,16711688375),(1561,614076294861681134167680811156),(1565,1441205211435089949),(1581,1396215947962236935),(1582,99517815881782),(1588,75262569062026832405233688),(1589,136354744041512),(1592,96725650673923516201844767),(1597,124259512262803),(1599,1116992225403764856),(1602,8449455563656137965612),(1617,4612235493320216125472),(1621,1135009372893569078),(1624,8449478083853298245780),(1626,990910679572963476),(1629,84628386433217747979804692),(1634,7859150744447635071034),(1637,16711630906),(1639,16711868629),(1640,7121289990348245041297),(1643,16980222140),(1645,2039961),(1646,139102919499964),(1648,1441205211434950681),(1666,208915598680155),(1668,1711436585126076507),(1673,1031448574113259684),(1675,1072082673599152034199323746312),(1679,1441205211434975257),(1684,1121514519010910377),(1688,12483076154),(1695,139104060399829),(1696,7969822189595405746312),(1698,175928370536465),(1699,175926222757905),(1702,4612231007312170688537),(1703,1031423831544315944),(1704,7859141738347287961736),(1708,981896881436541108),(1711,9335169524312118607992),(1717,954846692007223385),(1718,7084364974254185283648),(1719,139103053717600),(1738,208922041360492),(1742,4464643538976615276576),(1745,828762948696850591),(1750,855786745887121574),(1758,103367695912989924295893017),(1760,1031443076219551892),(1763,815249400431583365),(1764,1117009262330716247),(1777,1139513522411446420),(1779,125355600846948),(1780,1441187618846335017),(1781,11806353092076055748637),(1790,11437373172956055117849),(1791,16711852185),(1812,1441187618846335024),(1813,139102986395829),(1816,139103053717532),(1828,136903493345449),(1830,1139547059999383672),(1841,1121521666104262752),(1842,16711843926),(1857,124258908332215),(1859,1139547059998621724),(1870,68915450200581002192322588),(1871,231450889068580),(1873,1603406818917769252),(1875,846777347407683732),(1878,102262634897459),(1889,65288783422205408773832849),(1895,130307430383661),(1906,136350717378584),(1908,56826302738939602538954792),(1914,3726535070953660391469),(1928,2287643992258494275606),(1931,9150544426797242687608),(1939,139102516641888),(1953,14631403698),(1956,9297978736455878959163),(1958,544983937114873876),(1962,74960263824626288496746541),(1972,102266795630643),(1975,97020909241572704186195990),(1979,10994736881380318601255),(1980,2398355982999265476630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a434186ab11b5 0x1d744df89ef0d1a 0x155c0fc42a38eb6 0x7e634086831766) (w 0x13d2153cf4911e9 0x32ac34f82c511c2 0xa9c5c486af0d3a 0x1edc4d689bf18b6)) (q (w 0x115c0fc868d0f6a 0xd1c19b829f0546 0x1e6c150858f068a 0x10409d83490696) (w 0x97c33d8449014e 0x29c1378295051e 0xd2c3cd828f0892 0x10609d80410692))) (q (q (w 0x293a0fcc3ed04c1 0x16620aac15503be 0x29bc011425f8b1e 0x2fac18987210042) (w 0x1e40504021933a 0x2d40bc83dc8047 0x203427a86ae84c3 0x9be0e98d051236)) (q (w 0x203413785970f25 0x74e68281d31236 0x1adc66b825916d5 0xa3e086894284df) (w 0xa5643e82490a45 0x2daa14fc54d129d 0x259c149817719ba 0x62c13042a19286)))) (q (q (q (w 0x6443e9898c84c3 0x203434f861f0156 0x7e20c8c8d51236 0x145440541f9882e) (w 0xa544a1824912ca 0x186c05587d28547 0x2ae34f81c703b2 0x24c1388da307ad)) (q (w 0x9341a2839f14d6 0x76405588d483b3 0x9244b2891b101a 0x23bc14a89430542) (w 0x10441b40ab8546 0x7b41478e9d06f2 0x2ae14a824d0156 0xd1c477834504f9))) (q (q (w 0xdec0db89670156 0xd241a5877104a6 0xa3c0208837076e 0x76602088370516) (w 0x2bec477805106e9 0x76414780ab04e3 0xdd213ec28b076e 0x18c214ac967036e)) (q (w 0x4bc1e9829702aa 0x371c1218771024a 0x1dc2097c3b706ee 0x23520aac2530486) (w 0xedc14a827d025e 0x4be14781d90516 0xa3c05582710529 0x3ba129c8d503b2))))) (q (q (q (q (w 0x20340398271837a 0x23544a180ab1236 0x259a039c12f106e 0x1344b28073089a) (w 0x250c0aa825306da 0x259a039c287025e 0x1440db88ef15f6 0x2ac46a807306f2)) (q (w 0x552039c1d9051e 0x1cc4a18a6b04e2 0xc5c3774253851e 0xba420e86370c8e) (w 0x1aec286823b139e 0x253a138c1e30aa6 0x19fc3408279163a 0x246c406825304e2))) (q (q (w 0xe7c14a88370156 0x23bc535815503b2 0xa3c0398ea700a2 0x2d9c4b2412f825e) (w 0x1132039c073025e 0x1cc6f3412f836e 0x6845b5407380ae 0x169c2dc8b6a83b3)) (q (w 0x90c079425392ce 0x253c477834706ee 0x246c4068565015e 0xedc08380730156) (w 0x49421e8394815f 0x29ac7538155031e 0x1a9405788d5068a 0x112408383b704a6)))) (q (q (q (w 0x189c43e80730156 0x20dc37b8252815f 0x1dea057c073015e 0x14ba057c0af0b42) (w 0x41c1db88e70ade 0x1792079cde7015e 0x12a425280db026e 0x8644e6811d0126)) (q (w 0x15442a9894f0266 0x3cc41b80af0a96 0x45c5aa40939bce 0x155c28b81d50a86) (w 0x3cc41b80ab01c2 0x2bc5a3809300e6 0x253c3408d9c815f 0x20dc0ea8093015e))) (q (q (w 0x1c055807301e6 0x24c4da89648127 0x36e0498284815f 0x26fc4b385f910f5) (w 0x75418c84570eb6 0x3cc1f884f681e7 0x13f447980411286 0x36c41b80af11aa)) (q (w 0x1cc05589650632 0x333c4a740738126 0x24c4b2894300e6 0x337466b8b6a80e7) (w 0x335c0bd8b6a8127 0x1cc59189028157 0x36e17d838a815f 0x3ce234846b0662)))))) (q (q (q (q (q (w 0x8a408ec20719a1 0x1dc2092c0731206 0xdec1b9810f0692 0x4946f3413393e2) (w 0x3ca092c0af12ca 0x1cc48181250c52 0x11ac192893281e7 0x5cc499412588d2)) (q (w 0x8a209bc0731206 0x49409b8471065a 0x3ce039890301e6 0xf72092c149027d) (w 0x79c5b288ef068e 0x11ac192864b0fc2 0x4de039890308d2 0xcb429d81e508e1))) (q (q (w 0x4dc0ad822911de 0x1a0c1c887b7137e 0x1cc481812511aa 0x2bc4b280f30aa6) (w 0xe0c32380cc826f 0xd0429d850d1a0a 0x105c0ad88ef0d3e 0x1a0c03989031236)) (q (w 0x143209fc0af12ca 0xbd40b141738c82 0x5cc4778347013e 0x4fc234846b017a) (w 0x1edc4d6874b137e 0x235434183910f6a 0x154c0398903024a 0x4dc057896501e6)))) (q (q (q (w 0x2f608988d4813f 0x2d943e689ef0722 0x23bc0d880af12ca 0x1cc481809f07ca) (w 0x496089890281e7 0x101a09bc8d500e6 0x1cb44a7813f8942 0x1a7c1fc86410c36)) (q (w 0x4dc057896501e6 0x240c04f83e511de 0x26e41c2409f80e6 0x1b840bc80a081e7) (w 0x1fe03f8770826f 0x20e0d080830365 0x27c0b1c3b11bcd 0x2bc4b280731206))) (q (q (w 0x40c23281c4813f 0x186c313887d02e7 0x1cc481809f106e 0x27e4a180af12ca) (w 0x259403981631205 0x5546f34163815e 0xff40b189f10266 0x1cc481809f12ce)) (q (w 0x1ce4a180af12ca 0x250a04fcd3f1285 0x27e04f8b6b0332 0x23ca057c61b0281) (w 0x8a41d34133812a 0x58e7318b3282ab 0x5e643e862700ad 0x25920c7c4010205))))) (q (q (q (q (w 0x7160bc81998f92 0x2ae04f80ab019d 0x1ac4102899b1285 0x7da067c09f0156) (w 0x10cc39a89ad0676 0x253c28b893a83ef 0x5ec03988bb03ee 0x20dc4a180bd11de)) (q (w 0xfac0da8401019e 0x4a055c09f0156 0x2be407080690ade 0x22ec057894f0a9a) (w 0x250c17083bd00e6 0x13c7b481030d62 0x5e404f88bb05c2 0x13e0558073038a))) (q (q (w 0x27e35b85131c61 0xce404f85130369 0x13c41b80731176 0x2f44a181c50156) (w 0x27e0f5826e809f 0x2592049c3f50125 0x22ec001883719b6 0x2ae027890300e6)) (q (w 0x2f62ef81f1030d 0x17445b585190b1a 0x262c79389d107ea 0x20dc4a18d6f0ad6) (w 0x240c03988bb0006 0x1a067c09f009e 0x24e02789030126 0x5044f781ff129d)))) (q (q (q (w 0x20dc6f5861b0eba 0x189c43e80070006 0x30ea0c3c0731176 0x2dcc3e0899d081e) (w 0x21f40c388d5024e 0x2ac00188370c4e 0x27c0278903019e 0x1cc45d809311de)) (q (w 0xc05f89648127 0x240c35280731176 0x44204fc627009e 0x13a425e40bf851a) (w 0x27440bd8ecf0b0a 0x20dc2ba80691286 0x1cc04988bb0006 0x27c43e804f1206))) (q (q (w 0x33e0e18a12813f 0x36741108141053d 0xc41b80dd03ba 0x22ec04f80070d16) (w 0x240c313887d00e6 0x4460558093009e 0x85c5b9842d11dd 0xc41b8111090a)) (q (w 0x2ac00386a51176 0x24c18c8073013e 0x49a088c04f1206 0x189c6ce887d0a9a) (w 0xc41b80dd03ba 0x2ac04f80931176 0x506027890300e6 0x72c5d083ab12a1))))))) (q (q (q (q (q (q (w 0x15344778d9d0e92 0x50424282170746 0x20dc06e811111aa 0x24c35288bb0006) (w 0x1cc04f80ab000e 0x177a027c04f1206 0x250c2b48093837a 0x24c003409f81a2)) (q (w 0xc41b828d0aee 0x1cc45d809f1206 0xca46f3409392ca 0xb540ad809f88da) (w 0x240c06880931206 0x5a40708bd88157 0x8a403c81af0366 0x22ec34f833b05aa))) (q (q (w 0x105c027896700e6 0x2ac4778943037a 0x34404f890301a2 0x24e049890305aa) (w 0x6b40d9817d00fd 0x3f43b8407f816a 0x1c049409f884e 0x4460de899a8157)) (q (w 0xc41b828d0156 0x24e03988bb0126 0x1fc07c810b0ee1 0xeac761848280ff) (w 0x250c3d1807e8157 0x1f9401e82dc80ff 0x6740cb819b0ee2 0x1d404883df06aa)))) (q (q (q (w 0x7940f3864b0142 0xb540ad865b00fe 0x2daa01ec9431206 0xb5404181b30066) (w 0x6ba07cc9431206 0x271c2c787350dba 0x1e407c80e10262 0x1a7c19d84170452)) (q (w 0x1cc45d803d11de 0x240c16a804f12ce 0x7940aa403d874e 0xb7201ec903007a) (w 0x65c0cd87e5134a 0x2441ef8355033a 0xf207cc65b00ea 0x20c5b54141800e))) (q (q (w 0x15c41d1820f016a 0xf400188370282 0x1f72041c0731176 0x1d2c31f8d05019a) (w 0x1d6457b87d3135a 0x10646f4831d0512 0xebc1e188d510fa 0xc41b80931236)) (q (w 0x1cc45d833b007a 0x33602789670d3e 0x50404188ef1376 0x22ec01e8003106e) (w 0x15c4297408380e6 0xf7c33d819d1286 0x1d40488237013e 0x7a405080b5012e))))) (q (q (q (q (w 0xc41b808303be 0x1d603988bb007a 0x1dc413382b70449 0x1c40188b5b044e) (w 0x246c46a80130832 0x2a4c4ee804f12ce 0x20dc1d18cb50a6a 0x1cc45d803d0006)) (q (w 0x584152838a8063 0x83c0ec8cb50062 0x3344a183a30ae2 0x7a4050807511de) (w 0x20dc04181cb03be 0x1cc45d803d0006 0x1d611b807e8063 0x28404b80db01f1))) (q (q (w 0x2d403a81df03d2 0x1c45d8003106e 0x1a03ac03d00e6 0x74a03fc03d0f46) (w 0x38a401f84510fa6 0x23540c88419038e 0x13c4b3891b101a 0x24c01889651176)) (q (w 0x1d4477803d00e6 0x20c1d58de68107 0x22ec01e8003106e 0x27e018896500e6) (w 0x31c46a2830f06ad 0x267401f89bf0b2e 0x1edc5c4823b0e96 0x2dcc2a687b50f82)))) (q (q (q (w 0xfe34f833b01ba 0x253c2ad8cb512bd 0x1fc041809f007e 0x13c4b3891b101a) (w 0xc44b280070746 0xf400188370126 0x1d447780731176 0xf61de89888063)) (q (w 0x21f201fc1cf0221 0x13c4b386270202 0x2cac4b2803f00e6 0x2e84021403f8062) (w 0x246c40686411652 0x13c4b380731176 0x1d601f89030062 0x1fe4a181bd017d))) (q (q (w 0x189c2b2824710f9 0x240c03f807512ca 0x246c4068943007e 0x235402789670062) (w 0x1d61df8488807f 0x6f406885670bbd 0x1cc45d80031206 0x191c31b800880ff)) (q (w 0x2606e868d0a1a 0x1fe41b807f1285 0x246c41b82f300ad 0x259c40680731176) (w 0xc401f807f009e 0x26f4291403f91aa 0x240c00188371286 0x21f401f80731176)))))) (q (q (q (q (q (w 0x21f4291803f02c6 0x46c0b080aa80af 0xa341d1856b196a 0x250c00181bd106e) (w 0x22ec02b81131206 0xfa02bc03f00e6 0x1fe0018837137a 0x20e4a180731176)) (q (w 0x187c5b98957129d 0x20c4b280210f82 0x13c4b38003106e 0x2e8443e8057007e) (w 0x250c01880731176 0x240c607803e8043 0x8643e85230042 0x1cc45d807f1205))) (q (q (w 0xd340fd407f9286 0x26fc01887990c36 0x1fc4b28b730f6e 0xc41b812700ae) (w 0x13c4818021007e 0x1a4203fc0731176 0x119a041c03f074a 0x6fc09b81e5065e)) (q (w 0xae4477834d0876 0xe9441b808312ca 0x8403f814905c2 0x22ec48d880d00ae) (w 0xc4027896700e6 0x30141af4021807e 0x5c44c7875b11e2 0x250a018c31d045a)))) (q (q (q (w 0x2340aa403f90f6 0x1fe594894280af 0x57c1c584150f11 0xe1452b8117082e) (w 0x3b403486c70426 0x267c59a80e101ca 0x8b430d898f0e8a 0x8406e891b101a)) (q (w 0x259c19c8179050e 0x15ac01f8965009e 0x22ec00188371286 0x30142c5408380e6) (w 0x13cc3e9899d1a8e 0x3b411586cd0d92 0x267c59a812301ca 0x2bc4c78745129e))) (q (q (w 0x246c4068641045a 0x13c4b383390042 0x1cc45d8003106e 0x25940bc89430106) (w 0x178c1144083807e 0xef450c856b08de 0x38407488371286 0x5e401080731176)) (q (w 0x9cc3b8408d9206 0x297403482c302ca 0x240c19483bd1432 0x20dc09f81aa8127) (w 0x2be428a854b0126 0x261c3db833901ba 0x5e4194808d133e 0xfc4b280831206))))) (q (q (q (q (w 0x7ba046c0731176 0x1cc0108103012a 0x20c4818179009e 0x253a041c8d5011a) (w 0x2be44a185510436 0x1454041883701d2 0xfc4b283390042 0x20e46a80731176)) (q (w 0x236120824f0ee1 0xc8c3b881050235 0x35442ba808d002a 0x20dc1d580691286) (w 0x5e403988bb0006 0x10f46d640158106 0x277c113818511de 0x20dc1d5861b04f2))) (q (q (w 0x259c03988bb0006 0x20c0bc8015009e 0x20c092803f12ca 0x20dc03f8178802b) (w 0x1cc45d89030006 0x2bc5b9894e807f 0x259c48d880d0bae 0x20dc0bc8021009e)) (q (w 0x5400388bb0006 0xfc46a807312ca 0x198c4e740079206 0x49c04d854d0252) (w 0x20dc01f8965000e 0x374481800303ba 0x542cd80731176 0x5e402789670042)))) (q (q (q (w 0x7441138786800f 0x166c19483e711de 0x546a688370206 0x259c45d802102f2) (w 0x20dc0808073009e 0x1cc45d80211a9a 0x5e400a804f12ce 0x1c0bc8199000e)) (q (w 0x24401181b2800f 0x1884003401584c2 0x8e0b389068043 0x1a01fc1eb0d6d) (w 0x6dc35b404f8c46 0x1fe0f58f2680e7 0x1cc041c00307c5 0x282039c5b70076))) (q (q (w 0x194635408d81f2 0xe9a048c00310ce 0x24e01785df060e 0x8a04dc5ad047d) (w 0x26da04fc0070c42 0x10543c480a102b2 0xc2c4b840ab8aea 0xc1440f40af8492)) (q (w 0x21b403284fb0006 0x1c0278b7f009e 0x239c04d852e817f 0x262c05e409b820e) (w 0xa6205ecd6f0ad6 0x46446c40cd8392 0x9840a940db92e2 0x185c00340f9816a)))))))) (q (q (q (q (q (q (q (w 0x2ac0f880cc8203 0xbe04583a7005e 0x36c1f18a210135 0x1c2b5808b00ba) (w 0x26e05380bf050e 0x1c055c87b01b5 0x50a066c37d014e 0x23ca06dc1ed021a)) (q (w 0x18e436a80a503f2 0x36c0ea81038242 0x2bc41d89530082 0x1c06683e30492) (w 0x26c053809f017e 0x12c441d40cd86fa 0xa1c0668537199e 0x26c053809f017e))) (q (q (w 0x20941d68488819b 0x92417340db9076 0x36e06d800307c6 0x27c05f8287019a) (w 0x2aa066c09b014e 0x13424440ab86fa 0xde407781b88223 0x3be02881bd021a)) (q (w 0x1c9c1c28f77059d 0x1bbc265867100de 0x1cac4df86330d52 0x10842ce85950eb6) (w 0x2944fc8457083e 0x3bc11681d50e8a 0x247c57d831911e6 0x1c32280411026)))) (q (q (q (w 0x25c44a981210d12 0xf8c14381111076 0x334003809b0156 0x1be05f809f014e) (w 0x20ec03785370961 0x1c05583e30222 0x29c04f80bf050e 0xa1c04d80db0136)) (q (w 0x1be053809f017e 0x3c20680bd0b91 0x2bc3b785d107c6 0x1fe4e886a500fe) (w 0x1bc6b7856b0125 0xf344794093814e 0x1cc00183e301be 0x2fc14380930076))) (q (q (w 0x27c053806f00fe 0x444041803a80e7 0x1bc03982e70116 0x29c04f80bf050e) (w 0x16c41d406f8042 0x157402b405b8492 0x2ffc43d88ca80af 0x48410c895280e7)) (q (w 0x3ab4597407f822e 0x1ca041c41702b6 0x7c2ef40738042 0x22e1588274803f) (w 0x24e06882d508d9 0x1cc1cd801d1075 0x251a00ec06f0452 0x26e1f18f1100fe))))) (q (q (q (q (w 0xf440de81690359 0x22bc3a6894701c2 0x20c1f187430a4a 0x81c20b83b108b2) (w 0x23cc1a0869f0452 0xa1c173812102b6 0x37f4448820c8107 0x29616a823307c6)) (q (w 0x5bc1e7859d0115 0x1a7c3a187450e9a 0x2e40b585588117 0x2ae1e783d1055a) (w 0x26c1fc808b165d 0x254c041811d014a 0x28c1a0801d00ae 0x62411488f30fe2))) (q (q (w 0x204c48f841702b6 0x1c037839b05ce 0x761d38073050e 0x11ac23481f305f5) (w 0x76010801c80af 0x1c310839b12e1 0x76037801d00e6 0x29fa041c3290125)) (q (w 0x22e22c815b126e 0x364124865f1321 0x1164509408b8116 0x84037801d0116) (w 0x22e0378113074e 0xe2a049c621128d 0x15e08e822900ae 0x8401d8617005d)))) (q (q (q (w 0x74003808b00e6 0x1c3488092805f 0x1fc788403b8116 0x105c01083e311b2) (w 0x15c1fe8075036a 0xbc04580730226 0xe9c037801d0076 0xbe0ef80f8803b)) (q (w 0x1be406580c90565 0x1cfc6388d4506ba 0x1f1c3e9874b133a 0x37419d869f131a) (w 0x5201dc23d045e 0x92453a4015805e 0x5dc07b402f8526 0x207c66d888080af))) (q (q (w 0x21b40488021009e 0x35b41bc406f809e 0x32d400a407384c6 0x24d200ac0b50746) (w 0x5600a81a10066 0xee479803b00e1 0x247c409856f002a 0xa1c0538b2905ce)) (q (w 0x5602d83e30c72 0xb9c48f881302e9 0x1abc3e980a71652 0x18e414380150b36) (w 0x1bc00e805b07c6 0x1efa00ac007013e 0xdfc10781930342 0xec2b683cb0e4a)))))) (q (q (q (q (q (w 0xf8c3eb882b0c72 0x20ec724882500b6 0xec2cd82ca8077 0x5441d80a70d32) (w 0x1bc00e80070c2e 0x560038621013e 0x1bc01dca9d1079 0x56010801512e2)) (q (w 0x92417381030961 0x78c001828707c6 0x540378621014e 0x16e04f801d000e) (w 0x1c6124802112e1 0x16c04f8003117e 0x1a8c3764015802a 0x18ec2f988930de6))) (q (q (w 0x3c43d5405b8c5e 0x3a1c01f407581fa 0xfe00a806f153a 0x335c35b82590439) (w 0xfe00a81eb007e 0xfa03fc51d0a91 0x29a01fc0070c42 0x540378a9d14ea)) (q (w 0x3c01783e28117 0x27c00a808b014e 0x9b2017c0070c42 0x14040b6408b8c2e) (w 0x6941758667079e 0x16c045831105e2 0x1c6c726875112a6 0x39411783010d92)))) (q (q (q (w 0x271c59a80e101da 0x1d2c4c386f1123e 0x1140078b29135a 0x29c3ac875b0ebe) (w 0x37461d8f7916b6 0x10640ee828707c6 0xfd469886210682 0x1c01f802f0526)) (q (w 0x27c00e801500de 0x5654e82e6801f 0x13ec00184e3050e 0x188414382e70492) (w 0x27c0378007001e 0x10c01d8970801f 0x26b43ce80471d46 0xdf422587350e76))) (q (q (w 0x8e401180030c7a 0x3924412402f800e 0xbc17380a71652 0x1bc14383e30006) (w 0x1ba017c023001e 0x72c4a8403b953a 0xec4b8869f1946 0x1ec02888f30832)) (q (w 0x8c0378287142a 0xbc053810d001e 0x31a402083748077 0x51201fc287009a) (w 0xfc02888f315f6 0x3dba01fc10d1a52 0x347c3448121081e 0xfc4b8883b0962))))) (q (q (q (q (w 0x1bc14380a70076 0x3c18c8007003a 0x29a01dc02f0046 0xb9c1dc803f8d32) (w 0x1bc143802f0076 0x229a017c0070c42 0x6ca01dc8250006 0xf6c1a980751d0e)) (q (w 0x115c155806d0396 0x1d740e182cd05a6 0x1cec4c788f30e5e 0x112c20b8419153a) (w 0xf8c11c802f1dea 0x1bc18c80070c7a 0xa1c00a8023001e 0x33c606401580de))) (q (q (w 0x5408f88251dea 0x3c00383e30006 0x29a00ac023005e 0x840178015025e) (w 0xb9c13d8b34802b 0x77414380a71652 0x7400383e30472 0x8e00a800f00de)) (q (w 0xbe01d8a290411 0xc6401783ad007d 0xc11c80231076 0x1bc00e800707c6) (w 0x1c3108015001e 0x14e472680128047 0x29c50f81071652 0x8c03783b700d2)))) (q (q (q (w 0x20ec06f82e68027 0x38465d84b0805f 0xb9c670875d0e02 0x5400989b11076) (w 0x740378287001e 0x142449a403f8046 0x62c04b80a10186 0x194c155806d07b6)) (q (w 0x6e414e82cd05a6 0x378c1bc82270536 0xbc47983f1007e 0x104670875b0e56) (w 0x6a414389b11076 0x4c18c80070c7a 0x7403780150046 0x12bc4b84013801e))) (q (q (w 0x18f418c80a71816 0x74007806f000e 0x840098023002a 0x4e50d800f813e) (w 0x220200ac6591101 0x2cd4173402380ca 0x794114402f87c6 0x6c401fc46908e2)) (q (w 0x8a40f3846a808b 0xec4022832f0fe2 0x284a022c0230362 0x2202023c00f036a) (w 0x1fa2026c3bd0782 0x18c132800d020a 0x62411487f10402 0x2a744a383a7001e))))))) (q (q (q (q (q (q (w 0x3c026801505c2 0xe0c08b8810801b 0xce406e8101082e 0x251c2ec8953074e) (w 0xd8439a89ad003a 0x8e4006883b01d2 0xb9c19c8047000e 0x2fdc43c405187c6)) (q (w 0x8e41d488690bb2 0x1f2440f801d000e 0x11c0288691001e 0xad2006c3e3001a) (w 0xa416982d1061a 0x17dc39480fb0002 0x18cc684866d0dc6 0x1f34354898d0c86))) (q (q (w 0x263c322872f0f3a 0xbc48f89710e76 0x1c1f18239003a 0x600787c9001a) (w 0x220c04a818511e5 0xf8c11c800f0002 0x212000c00d000e 0x287c4a88d410fe2)) (q (w 0x188c000400d80d2 0x4c000c021000e 0x4022800e8027 0x251c083800c8053) (w 0x8c1d881011362 0x254a006c001001e 0x251c41d854f0502 0xd040558388805f)))) (q (q (q (w 0x195c2f4812c808b 0x105c211838b17e2 0x4842c985c5008a 0xa0434f89530d12) (w 0x176c4eb83e511e6 0x251c017818d03b6 0x1f444d6874b0f2a 0x166c2fc81d70f8e)) (q (w 0x204c17389711076 0x3401189b1123e 0x3c00e80070052 0x600980010202) (w 0x254442783270109 0x13c0108000801b 0x21dc3e489468003 0x8400780070c46))) (q (q (w 0x29d431280568027 0x10040038b2b031e 0xd92014c001001e 0x64008847d1396) (w 0x100466e81770036 0xbc0108a74805f 0x4400c8029097e 0x1004035817719ba)) (q (w 0x220a014c001001e 0x1c31189710f92 0x840098029001e 0x2b940168c7e8027) (w 0x8c1d8824d0c9e 0x400780210492 0x2dc2144029809e 0x11c40ad82290166))))) (q (q (q (q (w 0xca41d883f90a0e 0xa4038402d849a 0xefc41d40138026 0x232014c04d103e) (w 0x56c16a81e703ca 0xbe16a815b08ce 0x1e1c00682410161 0x419480070c2e)) (q (w 0x5454e8947001e 0xa416d800f0052 0x4ca006c021001e 0x1c009800f0272) (w 0x1c31283e3001a 0x2e6400b400d801a 0x1a543e981690e7e 0x23cc7b48079131a))) (q (q (w 0x56c0a4822908ba 0x561d382d5082e 0x3c00380130c72 0x192c01f40178002) (w 0x11a2014c2d50312 0xa423581e70c96 0x4007801705aa 0x9a00bc0070c42)) (q (w 0xd74479833702b6 0x1c440ca8169125a 0x18e435787d30e7e 0x3a46a681d70b36) (w 0x3c00e8007002e 0x3600680130002 0x36006802107c5 0x4006802d0045)))) (q (q (q (w 0xec40054001801e 0x4344f88ee88017 0x188c0108000801b 0x2c46f4001800e) (w 0x1adc12c8a7e800f 0x21a41d888a6801f 0x1c433401388be 0x4340d88cb0800f)) (q (w 0x2c00640178002 0x159c2de400d85aa 0x219a00ec0010966 0x36000800d0132) (w 0x6044e582451a25 0x6fc14183dd0cfa 0x2a2c00b88a902b6 0x26fc0068a9f000e))) (q (q (w 0x4ec25183910f6e 0x25445440078002 0x1c0de801c801b 0x14ec66240078026) (w 0xfe46428687147e 0x17e43a040138002 0xe443db89bf091a 0x5e00088a710ce)) (q (w 0x1934341810f18b9 0x400983f9190a 0xe442bd88688027 0x4c2fc87cd13de) (w 0x4ec2a980170016 0x2634006400b8002 0x84434687b7137e 0x128c433850304b6)))))) (q (q (q (q (q (w 0x124c111400d8002 0x128c12a80138c06 0x12cc00640178002 0x1e00080070016) (w 0x1c1f1857b1101 0xd1c54640078002 0x1a005c0010946 0x1e00380050c4e)) (q (w 0x943cb86550439 0x10433e851b0a32 0x4ec25188ab0256 0x7b4619400d8002) (w 0x760008369021a 0x954039804106f1 0x7400084a31516 0x76086813b03da))) (q (q (w 0x21a41e48afb11bd 0x7409d801710da 0x31ec1c7401d8c4e 0x1d04339821d0a32) (w 0x41b484a31516 0xd402080d68043 0x84313813b10da 0x2a43db40238276)) (q (w 0x12cc37b88c50722 0x1c006801d0046 0x43c294400d8002 0xda401081471e2e) (w 0x12c440401d8002 0x10400e80170047 0x1c00683e3120e 0x220a003c0010276)))) (q (q (q (w 0x128c009400d8c4e 0x2244b840138002 0x11ba003c007003b 0xca41de82a9046a) (w 0x2012c0010ba6 0xf8c062802780ee 0x2014c0071046 0xfe41d8bc50af6)) (q (w 0x28c41bd86271a9d 0x11600081070766 0x11401ac6270069 0xfc0b980010046) (w 0x2f12011c029000e 0x5c5e240218042 0x270200bc83b0042 0x5c010c001020e))) (q (q (w 0x1e00380290046 0x219a00bc5191d05 0x41f186270176 0x12340004023800e) (w 0xfe12a80008053 0x2022c5fd0001 0x178400040478c92 0x13624880008097)) (q (w 0x2027c2570001 0x180c0004051848a 0x16e303800080af 0x2031ca8b0001) (w 0x2adc00040659806 0x1b66af800080d7 0x2037c6550001 0xf640004071826a))))) (q (q (q (q (w 0x1d60d3800080e7 0x203bc7c30001 0x53c000407992d6 0x2163d6800080f7) (w 0x2045c7a10001 0x201c000408d8f4a 0x24e27580008123 0x204bc7fb0001)) (q (w 0x249400040998946 0x27e25980008137 0x2050c9590001 0xabc00040a385b2) (w 0x2a645c8000814b 0x2055ca0d0001 0x14b400040af85ca 0x2ce27280008163))) (q (q (w 0x205ac0eb0001 0xd9c00040b79b82 0x15602a80008173 0x2043c0870001) (w 0x180400040bd8efa 0x30e0e68000817f 0x2065c6930001 0x94400040cd8b9e)) (q (w 0x35e2e98000819f 0x206cc25d0001 0xe8400040db87fe 0x396084800081bf) (w 0x205dc0bb0001 0x18400040e98496 0x3ae111800080c3 0x2076c4310001)))) (q (q (q (w 0x84400040ef827a 0x2d44e580ec8003 0x2a14003802301d2 0x8540de8070800f) (w 0x234c4bf40238ad6 0x5fc2c640718a96 0xce4e5803309a2 0x11fc03a85850089)) (q (w 0x21c06b80990c1e 0x1c40ab40f181b2 0xce406e808d044e 0x1444040f7800e) (w 0x21c01980f081f3 0x37c4a9403381b2 0x89c41d80330bb2 0x12746de814a8067))) (q (q (w 0x4843f682670bd6 0xce404c80df12a6 0x2cd439a8779135a 0xce01982271076) (w 0x23c3d7805101f1 0x3dc04680330072 0x6ea019c0070132 0x26fc3e0873f0476)) (q (w 0x37e06e868d0f6e 0x5f41aa815b05ad 0xf1c3d488c3005e 0x35c04380d91342) (w 0x1cfc06f808d044e 0x3534462868d0f82 0x2364412803b0ac2 0x3741ac80330fd6))))))))) (q (q (q (q (q (q (q (w 0x28c078402f800e 0x37e046802f0067 0x272c357858f0171 0x26403180510002) (w 0x1a32000c98f0f9a 0x2640c18627033e 0x261c3db8735135a 0x3741138b350002)) (q (w 0x272c29580b88003 0x1f3404c806300a2 0x16427d40f7931e 0x3dc04a85ae80b3) (w 0xec4628ba3044e 0x37c017808d0002 0xee352800706b2 0x272c035871d0171))) (q (q (w 0x3e404c8051009e 0x23401780df0076 0xa4413f402f8d4a 0xd546a684730216) (w 0x2c33e80b1115a 0x260c47089130a2e 0xe443da8779088e 0x11ec23c84770132)) (q (w 0x247c46386831056 0xcc046400b805e 0x1a9400940338016 0x27c45640338066) (w 0x231c00580330002 0x1382000c02f123e 0x35bc05185670126 0xbe00080888017)))) (q (q (q (w 0x9aa019c0cd0151 0x2ac01c821f0506 0xa4032851915ae 0x1ca01cc08d0152) (w 0x272c30780ab0696 0xe405a80e9007e 0x2aa01cc099011a 0x89c4e5835b066e)) (q (w 0x264031808d015e 0x37434687c10e7e 0x89c48084b88077 0xd64014808d0126) (w 0x1a343e0873f0076 0x1c4019803901ba 0x2aa005c02f0016 0x1b428c8ad7011e))) (q (q (w 0x25c401480a9011a 0x3b2000c0010016 0x104455400b814a 0x87428c809d0156) (w 0x272c037801a805f 0x44c00040398a32 0x10605d80008077 0x1c001803b0346)) (q (w 0x13e05d81a28077 0xee01d80411dc9 0x10605d80e50189 0x1040548047005d) (w 0x401d811f0132 0x1060238f42805f 0xf8c04e806d0015 0x401d8099005e))))) (q (q (q (q (w 0xc089804e8017 0x2a14000811f0016 0x272c03d80b68003 0xf14113808701b2) (w 0x4014856f011a 0x3d405b4003800e 0x21c06c851908fe 0x15bc04680f10c1e)) (q (w 0x1fba005c0010132 0x9c000402f8132 0x152005c00b0077 0x2341e2822700f6) (w 0x4014856f0152 0x156044804f800e 0x161426685fb0089 0x272c33e873306aa))) (q (q (w 0x264031801300a2 0x15402789708027 0x89c74f822c808b 0x21a4014808d0416) (w 0x15ac313886f0fbe 0x68c044804f8002 0x10a02ac013012a 0x220432082310062)) (q (w 0x204c48f897111b2 0x4c04a81a300aa 0x4e00380450016 0x365400082051335) (w 0x89c2d7898f0f9a 0x7c054808d0c5a 0x1c00082050ad6 0x26a00fc0450026)))) (q (q (q (w 0x13c0d1403184ee 0xec00e81a31eaa 0x1140038013003e 0x4e089800b8016) (w 0xe405e804b0021 0x2641a680170cfa 0xe00180888023 0x2c001800500b9)) (q (w 0x1601180008007 0x28c03a80d90ead 0x189c054808d01b6 0x17418d88f2802f) (w 0x5c409891f12e2 0x440d18003000a 0x4c00580bb000e 0x16056800a8007))) (q (q (w 0x21ac0c282270119 0x612006c00d0c4e 0x25c402e88f30462 0x1c05d8005001a) (w 0xcc001c00b0006 0x24c10184b8800b 0x4014856f011a 0x401380050006)) (q (w 0x46ff80010042 0xe01f80848003 0x1f2002c0b508f9 0xbf43c582c102b6) (w 0xb7c2f7808b009a 0x35c1948001017e 0x99c08b80f2800f 0x33c045807f127a)))))) (q (q (q (q (q (w 0x1c02587cb0002 0x20c2003c3390002 0x36179800b81de 0x4400890f000e) (w 0x18b41908666800f 0x14fc05f81e10b9a 0x12a432b8d17029a 0x2443088053093a)) (q (w 0xe1413382ef00b6 0x33c4188b2f0382 0x200414384490132 0xca436d8001127e) (w 0x99c24e80908023 0xac0fe8343018e 0x4459a823b15f2 0x1de439f89bf0de2))) (q (q (w 0x1f043db87bd135a 0x24fc6e48b730f6a 0x2004487825b000e 0x1e00088b50672) (w 0x416a8d4d0015 0x6fc16388e88017 0x460fe88d70192 0x2004487800d0015)) (q (w 0x14ec474400b8002 0xac00882d507ce 0x1edc39f89bf06b6 0x2dcc11d8af90f82) (w 0x1c005893f1b92 0x20044a488b50672 0x1e000825b121e 0x233a005c4150061)))) (q (q (q (w 0x44d18001000e 0x3606c8056800f 0x22d2008c04b00ed 0x6241d340138002) (w 0x35405540178102 0x5c0ae811501a6 0x26405080ef00d2 0x5e005884f0002)) (q (w 0x3e0da8095001d 0x5e00783bd002d 0x5c6b58bd115f1 0xba007c001001e) (w 0x1adc12c80e70036 0x268a00bc093036a 0xce4007801b8002 0x233a003c0070026))) (q (q (w 0x1e003800f8002 0x29c003800101fd 0x405340078002 0x1c0008946803b) (w 0x1c0c0288a68800f 0x15d4034816500be 0x8a200fc0d1077a 0x86194808300ce)) (q (w 0x8e45484ff0a19 0x23fc3e389ad0305 0x23a44188009153e 0x404c890f1002) (w 0x843208023119e 0x96c00f8089012a 0x1c00580370002 0x2600d8001014e))))) (q (q (q (q (w 0x2f44098825f1e99 0x24cc04a802511d2 0x7e00080a70016 0x86070803d17a1) (w 0x152c3e680c11725 0x844cf8f4d131e 0x40538933003e 0x224003800f0016)) (q (w 0x2600d80130012 0x15c27680eb0059 0x29c0018099007e 0x2600d80010012) (w 0x81c28584951ab1 0x24c04a83a70452 0x1c7a007c0070012 0x3c00e4013808e))) (q (q (w 0x38ac2d18040801f 0xd240a8401b868e 0x2ca00ec03f0132 0xafc00e800518f6) (w 0xc03c800b0036 0x3c04c80cb007e 0x1ada001c0070012 0x4c07185a3006a)) (q (w 0x1c004800f0006 0x29c0898001128e 0x13400640038002 0x1e11b879e800b) (w 0x62004c0610fdd 0x1e04c80071366 0xd4c23e847f0011 0x1e04c800706aa)))) (q (q (q (w 0x1a2c042862d0029 0x151a004c0030d22 0x129c4c780970f9a 0x24113860f0b5e) (w 0x1a3c00084fb1292 0x59c0038ccb0f92 0xc0088099000a 0xb341768048800b)) (q (w 0x1cbc2cb8b2f1306 0x19bc34e89ad0ef2 0x1cd439d8269030a 0x2e7c118831508aa) (w 0x21dc49f83390c82 0x243c46789491062 0x1f2400084fb00b2 0x2fdc002800302ce))) (q (q (w 0x336c00140058006 0x1c0028834800f 0x1600182490006 0x140018c0f02cd) (w 0x1bfc2228e64800b 0x2524418887702e2 0x1c4878801119e 0xc41a80050002)) (q (w 0x303c00184fb0f92 0x59c0018b230006 0x8c42ec40058006 0x20c449f8877119e) (w 0x2fdc000883519b6 0x30c3e483a9002e 0x1434883b509f6 0x7d400181670006))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h42 h52 h56 h58 h63 h64 h100 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3921 u42 42),(R u1 Z6 1),(R u1 Z6 1)⟩,Z801,Z1541,(R Z2590 u116 116)⟩,⟨⟨Z291,Z3996,Z291,Z291⟩,Z964,(R u101 (R u65 Z1703 65) 101),(R u57 Z3002 57)⟩,⟨⟨Z479,Z4072,Z479,Z479⟩,(R u71 Z1171 71),(R u56 Z2025 56),Z3434⟩,⟨Z635,(R Z1363 u28 28),(R u37 Z2285 37),Z3724⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3941,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z847 65),Z1559,(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4014,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1018 u116 116),(R u100 Z1799 100),(R u57 Z3123 57)⟩,⟨⟨Z503,Z4098,Z503,Z503⟩,Z1203,(R u121 Z2109 121),Z3515⟩,⟨Z682,Z1423,Z2356,Z3821⟩⟩,⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z891,Z1595,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z370 71),(R Z4033 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1075 u69 69) u117 117),(R u37 Z1874 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z553,(R Z4133 u42 42),Z553,Z553⟩,(R u57 Z1248 57),(R (R Z2217 u111 111) u123 123),Z3572⟩,⟨(R u71 Z736 71),Z1439,Z2379,Z3864⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3978,(R u100 Z183 100),(R u100 Z183 100)⟩,Z911,Z1643,(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z440,Z4051,Z440,Z440⟩,Z1127,(R u37 Z1914 37),Z3352⟩,⟨⟨Z595,(R Z4152 u63 63),Z595,Z595⟩,(R (R Z1313 u30 30) u58 58),(R u100 Z2257 100),Z3618⟩,⟨Z776,(R Z1498 u125 125),(R (R Z2485 u111 111) u128 128),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3925,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z805,Z1545,Z2594⟩,⟨⟨(R u7 Z305 7),Z4000,(R u7 Z305 7),(R u7 Z305 7)⟩,Z971,(R u100 Z1749 100),(R u57 Z3015 57)⟩,⟨⟨Z483,Z4077,Z483,Z483⟩,Z1182,(R u100 Z2050 100),Z3445⟩,⟨(R Z647 u69 69),Z1367,(R u101 Z2311 101),Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3945,(R u1 Z42 1),(R u1 Z42 1)⟩,Z866,Z1580,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z340 7),Z4018,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1022 u116 116),(R u100 Z1848 100),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z525,(R Z4114 u42 42),Z525,Z525⟩,Z1219,Z2152,Z3525⟩,⟨Z699,Z1427,Z2362,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z897,Z1606,Z2796⟩,⟨⟨(R u1 Z392 1),Z4037,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1088,(R u37 Z1883 37),Z3319⟩,⟨⟨(R Z569 u28 28),(R Z4138 u42 42),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1270 121),(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨(R u71 Z748 71),Z1445,(R Z2408 u63 63),Z3874⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3982,(R u100 Z187 100),(R u100 Z187 100)⟩,Z922,(R Z1654 u128 128),(R u57 Z2919 57)⟩,⟨⟨Z452,(R Z4056 u42 42),Z452,Z452⟩,(R u7 Z1137 7),(R u101 Z1934 101),Z3375⟩,⟨⟨Z599,(R Z4157 u63 63),Z599,Z599⟩,Z1320,Z2261,Z3645⟩,⟨Z785,Z1529,(R u57 Z2493 57),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,Z811,Z1550,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4004,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z991 u28 28),(R u100 Z1754 100),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z487,(R Z4086 u42 42),Z487,Z487⟩,(R u56 Z1191 56),(R u57 Z2076 57),Z3458⟩,⟨Z656,Z1384,Z2332,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3951 u42 42),(R u65 Z65 65),(R u65 Z65 65)⟩,Z875,Z1584,(R u56 Z2755 56)⟩,⟨⟨(R u71 Z361 71),Z4023,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1032,(R u100 Z1859 100),Z3204⟩,⟨⟨Z538,Z4120,Z538,Z538⟩,(R Z1231 u120 120),(R Z2167 u122 122),Z3534⟩,⟨Z703,Z1431,Z2368,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3969,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z903,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u65 Z418 65),Z4042,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1101 u30 30),(R u101 Z1898 101),Z3327⟩,⟨⟨Z573,Z4142,Z573,Z573⟩,(R u121 Z1277 121),Z2233,Z3596⟩,⟨Z765,(R Z1470 u30 30),Z2450,Z3878⟩⟩,⟨⟨⟨Z263,Z3986,Z263,Z263⟩,Z945,(R Z1658 u128 128),(R u57 Z2925 57)⟩,⟨⟨Z467,Z4060,Z467,Z467⟩,(R u7 Z1148 7),(R u37 (R u7 Z1962 7) 37),Z3385⟩,⟨⟨Z618,Z4165,Z618,Z618⟩,Z1331,Z2265,Z3668⟩,⟨Z791,Z1533,Z2541,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z823 1),Z1554,(R u52 Z2649 52)⟩,⟨⟨(R u71 Z327 71),Z4009,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1002,Z1758,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z496,Z4090,Z496,Z496⟩,(R u56 Z1197 56),(R u121 Z2096 121),Z3491⟩,⟨(R Z678 u30 30),(R Z1392 u123 123),Z2344,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,Z882,Z1589,(R u56 Z2764 56)⟩,⟨⟨(R u71 Z366 71),Z4027,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1051,(R (R u100 Z1868 100) u116 116),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z545,Z4129,Z545,Z545⟩,(R u57 Z1239 57),Z2191,Z3566⟩,⟨(R u7 Z716 7),Z1435,Z2372,Z3860⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3973,(R Z164 u36 36),(R Z164 u36 36)⟩,Z907,Z1633,(R Z2832 u63 63)⟩,⟨⟨(R u65 Z427 65),Z4047,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1108,(R u37 Z1908 37),Z3335⟩,⟨⟨Z583,Z4147,Z583,Z583⟩,Z1288,Z2252,Z3614⟩,⟨Z772,Z1487,(R Z2460 u64 64),Z3896⟩⟩,⟨⟨⟨Z287,Z3991,Z287,Z287⟩,Z952,(R u37 (R u1 Z1677 1) 37),(R u121 Z2943 121)⟩,⟨⟨Z473,Z4068,Z473,Z473⟩,(R u71 Z1163 71),(R u101 (R u71 Z1988 71) 101),Z3412⟩,⟨Z628,(R Z1339 u122 122),(R u100 Z2269 100),Z3716⟩,⟨Z797,Z1537,Z2577,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3922 u42 42),(R u1 Z7 1),(R u1 Z7 1)⟩,Z802,Z1542,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z293,Z3997,Z293,Z293⟩,Z966,(R u101 (R u65 Z1704 65) 101),(R u57 Z3003 57)⟩,⟨⟨Z480,Z4073,Z480,Z480⟩,(R u71 Z1172 71),(R u56 Z2031 56),Z3437⟩,⟨Z637,(R Z1364 u28 28),(R u37 Z2291 37),Z3746⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3942,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z849 65),Z1564,(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z334,Z4015,Z334,Z334⟩,(R Z1019 u116 116),Z1817,(R u57 Z3124 57)⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,Z1209,Z2112,Z3519⟩,⟨Z686,Z1424,Z2358,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z892,Z1597,Z2770⟩,⟨⟨Z386,Z4034,Z386,Z386⟩,Z1076,(R u37 Z1875 37),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z559,(R Z4134 u42 42),Z559,Z559⟩,(R u57 Z1251 57),(R (R Z2219 u111 111) u123 123),Z3574⟩,⟨(R u71 Z739 71),Z1440,Z2383,Z3866⟩⟩,⟨⟨⟨Z184,(R Z3979 u63 63),Z184,Z184⟩,Z913,Z1644,(R u56 Z2875 56)⟩,⟨⟨Z443,Z4052,Z443,Z443⟩,Z1128,(R u37 Z1915 37),Z3353⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u100 Z2258 100),Z3619⟩,⟨Z777,(R Z1499 u125 125),(R (R Z2486 u111 111) u128 128),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3926,(R u65 Z19 65),(R u65 Z19 65)⟩,Z807,Z1546,(R u52 Z2601 52)⟩,⟨⟨(R u7 Z306 7),Z4001,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u52 Z974 52),(R u100 Z1750 100),Z3052⟩,⟨⟨Z484,(R Z4078 u63 63),Z484,Z484⟩,Z1184,(R u100 Z2055 100),Z3446⟩,⟨(R Z649 u69 69),Z1372,(R u101 Z2320 101),Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3946,(R u1 Z43 1),(R u1 Z43 1)⟩,Z869,Z1581,Z2722⟩,⟨⟨(R u7 Z342 7),Z4019,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1023,(R u100 Z1849 100),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z529,(R Z4115 u42 42),Z529,Z529⟩,Z1220,Z2156,Z3528⟩,⟨Z700,Z1428,Z2365,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z899,Z1614,Z2797⟩,⟨⟨(R u1 Z396 1),Z4039,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1097 u30 30),(R u37 (R Z1888 u5 5) 37),Z3321⟩,⟨⟨(R Z570 u28 28),(R (R Z4139 u42 42) u63 63),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 Z1271 121),Z2223,Z3589⟩,⟨Z758,Z1447,Z2435,Z3875⟩⟩,⟨⟨⟨Z188,Z3983,Z188,Z188⟩,Z926,(R Z1655 u128 128),(R u57 Z2922 57)⟩,⟨⟨Z454,Z4057,Z454,Z454⟩,(R u7 Z1141 7),(R u101 Z1936 101),Z3380⟩,⟨⟨Z602,Z4159,Z602,Z602⟩,Z1322,Z2262,Z3663⟩,⟨Z787,Z1530,(R u121 Z2516 121),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z814 1),Z1551,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u71 Z319 71),Z4006,(R u71 Z319 71),(R u71 Z319 71)⟩,Z997,Z1755,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z488,Z4087,Z488,Z488⟩,Z1193,(R u57 Z2080 57),Z3469⟩,⟨Z657,(R Z1389 u123 123),Z2333,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3952,(R u65 Z66 65),(R u65 Z66 65)⟩,Z878,Z1585,Z2758⟩,⟨⟨(R u71 Z362 71),Z4024,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1046 u5 5),(R (R u100 Z1865 100) u116 116),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z540,Z4126,Z540,Z540⟩,(R Z1232 u120 120),(R Z2168 u122 122),Z3545⟩,⟨Z704,Z1432,Z2369,Z3854⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,Z904,(R (R Z1630 u30 30) u64 64),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u65 Z421 65),Z4043,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1102 u30 30),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3328⟩,⟨⟨Z577,Z4144,Z577,Z577⟩,(R u121 Z1279 121),Z2242,Z3610⟩,⟨Z768,(R Z1471 u30 30),Z2453,Z3879⟩⟩,⟨⟨⟨Z264,Z3988,Z264,Z264⟩,Z947,Z1659,(R u57 Z2928 57)⟩,⟨⟨Z469,Z4062,Z469,Z469⟩,(R u7 Z1149 7),(R u37 (R u7 Z1971 7) 37),Z3386⟩,⟨⟨(R Z621 u5 5),(R Z4166 u63 63),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1336 u122 122),(R u100 Z2266 100),Z3670⟩,⟨Z794,Z1534,Z2548,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3938 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z840 65),Z1555,(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨(R u71 Z328 71),Z4010,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1007,Z1763,(R u57 Z3110 57)⟩,⟨⟨Z497,Z4091,Z497,Z497⟩,Z1199,(R u121 Z2100 121),Z3500⟩,⟨Z679,(R Z1393 u123 123),Z2345,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3957,(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,Z1590,(R u56 Z2765 56)⟩,⟨⟨(R u71 Z367 71),Z4028,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1054,(R (R u100 Z1869 100) u116 116),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z546,(R Z4130 u63 63),Z546,Z546⟩,(R u57 Z1242 57),Z2193,Z3568⟩,⟨(R u7 Z722 7),Z1436,Z2373,Z3861⟩⟩,⟨⟨⟨Z179,Z3974,Z179,Z179⟩,Z908,Z1637,Z2850⟩,⟨⟨(R u65 Z428 65),Z4048,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1117,(R u37 Z1909 37),Z3339⟩,⟨⟨Z591,Z4148,Z591,Z591⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2253,Z3615⟩,⟨Z773,(R Z1495 u125 125),(R Z2461 u64 64),Z3897⟩⟩,⟨⟨⟨Z288,Z3992,Z288,Z288⟩,Z956,(R u37 (R u1 Z1678 1) 37),(R u121 Z2944 121)⟩,⟨⟨Z476,Z4069,Z476,Z476⟩,(R u71 Z1165 71),(R u101 (R u71 Z1997 71) 101),Z3415⟩,⟨Z629,(R Z1340 u122 122),Z2272,Z3718⟩,⟨Z798,Z1538,Z2586,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3923,(R u1 Z15 1),(R u1 Z15 1)⟩,Z803,Z1543,(R Z2592 u122 122)⟩,⟨⟨(R Z296 u69 69),(R Z3998 u63 63),(R Z296 u69 69),(R Z296 u69 69)⟩,Z968,Z1712,(R u57 Z3013 57)⟩,⟨⟨Z481,Z4074,Z481,Z481⟩,(R u71 Z1174 71),(R Z2033 u36 36),Z3439⟩,⟨Z644,(R Z1365 u28 28),(R u37 Z2294 37),Z3749⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3943,(R u1 Z38 1),(R u1 Z38 1)⟩,Z859,(R Z1577 u63 63),(R u52 Z2662 52)⟩,⟨⟨(R u7 Z335 7),(R Z4016 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1020 u116 116),(R u100 Z1845 100),Z3158⟩,⟨⟨Z522,Z4100,Z522,Z522⟩,Z1210,Z2145,Z3521⟩,⟨Z690,Z1425,Z2359,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3962,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z894,Z1598,Z2771⟩,⟨⟨Z387,Z4035,Z387,Z387⟩,Z1080,(R u37 Z1879 37),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z561,(R Z4135 u42 42),Z561,Z561⟩,(R u121 Z1265 121),(R Z2220 u123 123),Z3575⟩,⟨(R u71 Z742 71),Z1441,Z2389,Z3868⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3980,(R u100 Z185 100),(R u100 Z185 100)⟩,Z915,Z1646,(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z446,Z4054,Z446,Z446⟩,(R u7 Z1132 7),(R u101 Z1932 101),Z3372⟩,⟨⟨Z597,Z4155,Z597,Z597⟩,Z1317,Z2259,Z3620⟩,⟨Z778,Z1527,(R Z2487 u128 128),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,Z809,Z1547,Z2639⟩,⟨⟨(R u7 Z315 7),Z4002,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u52 Z977 52),(R u100 Z1752 100),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨Z485,Z4083,Z485,Z485⟩,(R u56 Z1186 56),(R Z2061 u120 120),Z3449⟩,⟨(R Z651 u69 69),Z1378,(R (R Z2325 u111 111) u125 125),Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3947,(R u65 Z63 65),(R u65 Z63 65)⟩,Z871,Z1582,Z2753⟩,⟨⟨(R u7 Z344 7),Z4020,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1025,(R u100 Z1853 100),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,Z1222,(R Z2164 u122 122),Z3530⟩,⟨Z701,Z1429,Z2366,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z901,(R (R Z1627 u28 28) u30 30),Z2798⟩,⟨⟨(R u1 Z398 1),Z4040,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1098 u30 30),(R u101 Z1890 101),Z3322⟩,⟨⟨(R Z571 u28 28),Z4140,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u121 Z1274 121),Z2229,Z3591⟩,⟨Z761,(R Z1468 u30 30),Z2444,Z3876⟩⟩,⟨⟨⟨Z247,Z3984,Z247,Z247⟩,Z940,(R Z1656 u128 128),(R u57 Z2923 57)⟩,⟨⟨Z457,Z4058,Z457,Z457⟩,(R u7 Z1143 7),(R u101 Z1937 101),Z3382⟩,⟨⟨Z605,Z4160,Z605,Z605⟩,Z1325,(R u100 Z2263 100),Z3665⟩,⟨Z788,Z1531,(R u121 Z2523 121),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z817 1),Z1552,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 Z320 71),Z4007,(R u71 Z320 71),(R u71 Z320 71)⟩,Z998,Z1756,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z491,Z4088,Z491,Z491⟩,(R u56 Z1195 56),(R Z2086 u42 42),Z3488⟩,⟨(R Z675 u30 30),(R Z1390 u123 123),Z2339,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3953,(R u65 Z67 65),(R u65 Z67 65)⟩,Z879,Z1586,Z2760⟩,⟨⟨(R u71 Z363 71),(R Z4025 u42 42),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1049 u5 5),(R u100 Z1866 100),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z541,Z4127,Z541,Z541⟩,(R Z1233 u120 120),(R Z2169 u122 122),Z3563⟩,⟨(R u7 Z707 7),Z1433,Z2370,Z3858⟩⟩,⟨⟨⟨Z158,(R Z3971 u42 42),Z158,Z158⟩,Z905,(R (R Z1631 u28 28) u64 64),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u65 Z422 65),Z4044,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1103,Z1905,Z3331⟩,⟨⟨Z579,Z4145,Z579,Z579⟩,(R u121 Z1280 121),Z2250,Z3612⟩,⟨Z770,(R Z1472 u30 30),(R Z2456 u64 64),Z3881⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3989,(R Z269 u5 5),(R Z269 u5 5)⟩,Z948,(R u37 (R u1 Z1666 1) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z470,Z4063,Z470,Z470⟩,(R u71 Z1158 71),(R u37 (R u7 Z1973 7) 37),Z3390⟩,⟨⟨(R Z625 u5 5),(R Z4167 u63 63),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1337 u122 122),(R u100 Z2267 100),Z3691⟩,⟨Z795,Z1535,(R u52 Z2554 52),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3939,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z843 65),Z1556,(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨(R u71 Z330 71),Z4011,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1010,Z1765,(R u57 Z3111 57)⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,(R u56 Z1200 56),(R u121 Z2102 121),Z3501⟩,⟨Z680,Z1421,Z2349,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z884,Z1592,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z368 71),Z4031,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1072 u69 69) u117 117),(R (R u100 Z1870 100) u116 116),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z547,(R Z4131 u63 63),Z547,Z547⟩,(R u57 Z1244 57),Z2194,Z3569⟩,⟨(R u7 Z725 7),Z1437,Z2374,Z3862⟩⟩,⟨⟨⟨Z181,Z3975,Z181,Z181⟩,Z909,Z1638,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u65 Z430 65),(R Z4049 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1123,(R u37 Z1910 37),Z3341⟩,⟨⟨Z593,Z4150,Z593,Z593⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u100 Z2254 100),Z3616⟩,⟨Z774,(R Z1496 u125 125),(R (R Z2482 u111 111) u128 128),Z3898⟩⟩,⟨⟨⟨Z289,Z3993,Z289,Z289⟩,Z958,(R u101 (R u65 Z1692 65) 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z477,(R Z4070 u42 42),Z477,Z477⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),Z3432⟩,⟨Z631,Z1341,Z2276,Z3721⟩,⟨Z799,Z1539,(R (R Z2588 u116 116) u122 122),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3924,(R u1 Z17 1),(R u1 Z17 1)⟩,Z804,Z1544,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z298 u69 69),Z3999,(R Z298 u69 69),(R Z298 u69 69)⟩,Z970,(R (R Z1734 u36 36) u42 42),(R u57 Z3014 57)⟩,⟨⟨Z482,Z4076,Z482,Z482⟩,(R u71 Z1175 71),(R u100 Z2048 100),Z3443⟩,⟨(R Z646 u69 69),(R Z1366 u28 28),(R u101 Z2307 101),Z3752⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3944,(R u1 Z41 1),(R u1 Z41 1)⟩,Z864,(R Z1579 u63 63),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R u7 Z336 7),Z4017,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1021 u116 116),(R u100 Z1846 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z523,(R Z4102 u63 63),Z523,Z523⟩,Z1213,Z2147,Z3524⟩,⟨Z694,Z1426,Z2361,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z895,Z1600,Z2773⟩,⟨⟨(R u1 Z389 1),Z4036,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1083,(R u37 Z1880 37),Z3317⟩,⟨⟨(R Z567 u28 28),(R Z4137 u42 42),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1268 121),(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨(R u71 Z745 71),Z1444,(R Z2406 u63 63),Z3873⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3981,(R u100 Z186 100),(R u100 Z186 100)⟩,Z917,Z1653,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z451,Z4055,Z451,Z451⟩,(R u7 Z1135 7),(R u101 Z1933 101),Z3373⟩,⟨⟨Z598,Z4156,Z598,Z598⟩,Z1319,(R u100 Z2260 100),Z3635⟩,⟨Z780,Z1528,Z2488,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3928,(R u65 Z22 65),(R u65 Z22 65)⟩,Z810,Z1548,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u7 Z316 7),Z4003,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u52 Z980 52),(R u100 Z1753 100),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z486,(R Z4085 u42 42),Z486,Z486⟩,Z1187,Z2064,Z3452⟩,⟨Z652,Z1379,Z2329,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3949,(R u65 Z64 65),(R u65 Z64 65)⟩,Z873,Z1583,(R u56 Z2754 56)⟩,⟨⟨Z360,Z4021,Z360,Z360⟩,Z1028,(R u100 Z1855 100),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z535,Z4118,Z535,Z535⟩,Z1225,(R Z2166 u122 122),Z3531⟩,⟨Z702,Z1430,Z2367,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z902,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2799⟩,⟨⟨(R u65 Z415 65),(R Z4041 u42 42),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1100 u30 30),(R u101 Z1891 101),Z3324⟩,⟨⟨(R Z572 u28 28),Z4141,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1276 121),Z2230,Z3593⟩,⟨Z764,(R Z1469 u30 30),Z2448,Z3877⟩⟩,⟨⟨⟨Z261,Z3985,Z261,Z261⟩,Z943,(R Z1657 u128 128),(R u57 Z2924 57)⟩,⟨⟨(R Z462 u42 42),Z4059,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u7 Z1146 7),(R u101 Z1939 101),Z3384⟩,⟨⟨Z609,(R Z4161 u63 63),Z609,Z609⟩,Z1328,(R u100 Z2264 100),Z3666⟩,⟨Z790,Z1532,(R u121 Z2529 121),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z821 1),Z1553,(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u71 Z321 71),(R Z4008 u42 42),(R u71 Z321 71),(R u71 Z321 71)⟩,Z999,Z1757,(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨⟨Z493,Z4089,Z493,Z493⟩,Z1196,(R u121 Z2093 121),Z3489⟩,⟨(R Z676 u30 30),(R Z1391 u123 123),Z2343,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z881,Z1588,Z2762⟩,⟨⟨(R u71 Z365 71),Z4026,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1050,(R (R u100 Z1867 100) u116 116),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z544,Z4128,Z544,Z544⟩,Z1235,Z2170,Z3564⟩,⟨(R u7 Z713 7),Z1434,Z2371,Z3859⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3972,(R Z163 u36 36),(R Z163 u36 36)⟩,Z906,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2806⟩,⟨⟨(R u65 Z424 65),Z4045,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1104,(R u37 Z1907 37),Z3333⟩,⟨⟨Z581,(R Z4146 u63 63),Z581,Z581⟩,Z1282,(R u100 Z2251 100),Z3613⟩,⟨Z771,Z1476,(R Z2458 u64 64),Z3895⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3990 u42 42),(R Z270 u5 5),(R Z270 u5 5)⟩,Z950,(R u37 (R u1 Z1672 1) 37),(R u121 Z2942 121)⟩,⟨⟨Z472,Z4066,Z472,Z472⟩,(R u71 Z1161 71),(R u37 (R u7 Z1974 7) 37),Z3395⟩,⟨Z626,(R Z1338 u122 122),Z2268,Z3701⟩,⟨Z796,Z1536,(R Z2566 u58 58),Z3912⟩⟩⟩,⟨⟨⟨⟨Z35,Z3940,Z35,Z35⟩,(R u65 Z845 65),Z1558,(R u52 Z2656 52)⟩,⟨⟨(R u71 Z331 71),Z4012,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1017,(R Z1787 u36 36),(R u57 Z3112 57)⟩,⟨⟨Z500,Z4097,Z500,Z500⟩,(R u56 Z1202 56),(R u121 Z2106 121),Z3512⟩,⟨Z681,Z1422,(R Z2351 u42 42),Z3801⟩⟩,⟨⟨⟨Z87,(R Z3959 u63 63),Z87,Z87⟩,Z887,Z1594,(R u56 Z2767 56)⟩,⟨⟨(R u71 Z369 71),Z4032,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1073 u69 69) u117 117),(R u37 Z1873 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z550,(R Z4132 u42 42),Z550,Z550⟩,(R u57 Z1245 57),Z2195,Z3570⟩,⟨(R u71 Z733 71),Z1438,Z2375,Z3863⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3977,(R u100 Z182 100),(R u100 Z182 100)⟩,Z910,Z1640,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z436,Z4050,Z436,Z436⟩,Z1124,(R u37 Z1913 37),Z3351⟩,⟨⟨Z594,Z4151,Z594,Z594⟩,(R (R Z1312 u28 28) u58 58),Z2255,Z3617⟩,⟨Z775,(R Z1497 u125 125),(R (R Z2484 u111 111) u128 128),Z3899⟩⟩,⟨⟨⟨Z290,Z3994,Z290,Z290⟩,Z961,(R u101 (R u65 Z1698 65) 101),(R u57 Z3001 57)⟩,⟨⟨Z478,Z4071,Z478,Z478⟩,(R u71 Z1169 71),Z2011,Z3433⟩,⟨Z632,(R Z1362 u28 28),(R u37 Z2278 37),Z3722⟩,⟨Z800,Z1540,(R (R Z2589 u116 116) u122 122),Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
