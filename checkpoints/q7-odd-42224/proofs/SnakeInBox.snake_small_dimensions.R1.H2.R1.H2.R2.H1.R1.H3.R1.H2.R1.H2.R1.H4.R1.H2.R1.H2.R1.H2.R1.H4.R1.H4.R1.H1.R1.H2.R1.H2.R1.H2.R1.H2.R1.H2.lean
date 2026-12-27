import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2287715 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123156845821996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 1827023) (lf 69826438225983)) (node (node (lf 385041) (lf 1015875) (lf 385041) (lf 385041)) (lf 12819226795) (lf 68725718605909) (lf 3457321)) (node (lf 6715326495144419672198) (lf 94905178124558541550665754) (lf 108203214782563847118798886) (lf 3375461)) (node (lf 10625473221738958618640) (lf 5704851525) (lf 140203773485287) (lf 15435874311))) (node (node (node (lf 2483200005) (lf 15435874356) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 123709085524113) (lf 3162371)) (node (node (lf 5436088337) (lf 15033172047) (lf 5436088337) (lf 5436088337)) (lf 132503030849705) (lf 69825498701915) (lf 3408183)) (node (lf 32437673631771) (lf 68723570810909) (lf 7047028777) (lf 3309935)) (node (lf 7084274890716363292816) (lf 8486430125394151096454) (lf 111225898279995991998988336) (lf 13087473688))) (node (node (node (lf 1122439) (lf 12214829110) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 12544200348022960848916) (lf 3227913)) (node (node (lf 10134659219) (lf 131955757547606) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 8265145767599913156766) (lf 3375433)) (node (lf 121506840682651) (lf 106115691405495) (lf 8389533805) (lf 3391869)) (node (lf 3020234789) (lf 114362699792520) (lf 1007667) (lf 10469531676))) (node (node (node (lf 110511187435657) (lf 1572948) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 53332287348809) (lf 3473689)) (node (lf 86321931657363) (lf 11437512780695877238806) (lf 123709823778976) (lf 3490133)) (node (lf 86441664369572614550798358) (lf 12953575613) (lf 69826572574827) (lf 11543085063)) (node (lf 56628540137507) (lf 14027432133) (lf 8523833435) (lf 109962437656616)))) (node (node (node (node (lf 1597573) (lf 139649520484396) (lf 1597573) (lf 1597573)) (lf 57727112224777) (lf 62128917192781) (lf 115457138711704186097745982)) (node (node (lf 1433745) (lf 13422420040) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 68725987057749) (lf 3309867)) (node (lf 13745439023113) (lf 104466222637226) (lf 15973802182) (lf 3506533)) (node (lf 106113677910169) (lf 5167947781) (lf 8855513644349823500462) (lf 1015815))) (node (node (node (lf 11074084997) (lf 102266795671606) (lf 11074084997) (lf 11074084997)) (lf 10994520702001000833058) (lf 6107603027) (lf 3252619)) (node (node (lf 10805715081) (lf 16107823216) (lf 10805715081) (lf 10805715081)) (lf 132503030833321) (lf 69825364451415) (lf 3522871)) (node (lf 10404368998033204142098) (lf 106115557187741) (lf 7315742819) (lf 3441009)) (node (lf 2885984291) (lf 40136939708425) (lf 132507124990160) (lf 10201235480))) (node (node (node (lf 1122313) (lf 12482936890) (lf 1122313) (lf 1122313)) (lf 90673421238059478307602444) (lf 103367511432038939215151126) (lf 3244301)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 53332690051105) (lf 3490121)) (node (lf 121506572181645) (lf 140200686117047) (lf 68727060930605) (lf 3506557)) (node (lf 3557138469) (lf 1794253) (lf 13651140118577370775602) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 16107700336) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 53332287332377) (lf 3277083)) (node (lf 85772108734596) (lf 12282290327) (lf 6913024035) (lf 3424599)) (node (lf 10671579287) (lf 12953559201) (lf 69826572574767) (lf 12214919222)) (node (lf 127004935774371) (lf 14832738501) (lf 70926889607261) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 548916) (lf 1597587) (lf 1597587)) (lf 10920940888539839889416) (lf 62128917192721) (lf 17114710238)) (node (node (lf 1695903) (lf 126457259802696) (lf 1695903) (lf 1695903)) (lf 26941055115281) (lf 68725718556749) (lf 3309873)) (node (lf 10330573015638421454856) (lf 104466155389082) (lf 130857387475110) (lf 3424615)) (node (lf 106113677893785) (lf 112163408068740) (lf 1974385) (lf 85772107743256))) (node (node (node (lf 11074183301) (lf 109963377180726) (lf 11074183301) (lf 11074183301)) (lf 102816082665643) (lf 48933972369477) (lf 3449251)) (node (node (lf 14027071633) (lf 14362001492) (lf 14027071633) (lf 14027071633)) (lf 132504104607913) (lf 140202833862875) (lf 3277119)) (node (lf 102815008776339) (lf 34638576148527) (lf 16040960235) (lf 3359091)) (node (lf 11476967587) (lf 99135164195684672269221896) (lf 132507124760752) (lf 131951596797976))) (node (node (node (lf 40134926016521) (lf 131953878499386) (lf 40134926016521) (lf 40134926016521)) (lf 130304007577771) (lf 122609976533143) (lf 3244303)) (node (node (lf 46732801122323) (lf 15436054630) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 106390194929471084095471648) (lf 3293515)) (node (lf 8117414157133615890572) (lf 105015911309471) (lf 7315497005) (lf 3408255)) (node (lf 94569275629730) (lf 1053962173398220994) (lf 7986798679) (lf 139648446742556))) (node (node (node (lf 9887797112474236461060) (lf 688195) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468971) (lf 6376104027) (lf 3178785)) (node (lf 30238650343447) (lf 1499305) (lf 1603340847951921220) (lf 3211615)) (node (lf 14966579351) (lf 581699) (lf 110621361578709332567638062) (lf 13422362631)) (node (lf 127005875298467) (lf 15906480269) (lf 14020102025499227553884) (lf 11275305000)))) (node (node (node (node (lf 872488965) (lf 1695796) (lf 872488965) (lf 872488965)) (lf 11879653543) (lf 132505178579145) (lf 70927023841393)) (node (node (lf 2214731785) (lf 688207) (lf 2214731785) (lf 2214731785)) (lf 11216124826914795126800) (lf 123160135155916) (lf 3473717)) (node (lf 10805780629) (lf 33539064438813) (lf 62129454243881) (lf 3359083)) (node (lf 123708011454621) (lf 98531217785703672605851654) (lf 70926084186161) (lf 100065759117336))) (node (node (node (lf 73735) (lf 117659958689846) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 48933972254741) (lf 3547567)) (node (node (lf 1543675923) (lf 1015892) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 140202833862815) (lf 3227973)) (node (lf 51129505521677) (lf 69823216672815) (lf 1941613) (lf 3449251)) (node (lf 2751766563) (lf 114912455614601) (lf 974931) (lf 10469408796))) (node (node (node (lf 92918464454789) (lf 1597632) (lf 92918464454789) (lf 92918464454789)) (lf 130304007577765) (lf 122060220711062) (lf 3277079)) (node (node (lf 46730922074117) (lf 17046683772) (lf 46730922074117) (lf 46730922074117)) (lf 34638307581975) (lf 123709958095056) (lf 3375445)) (node (lf 2080595991) (lf 140200551833775) (lf 131957302051020) (lf 10200743943)) (node (lf 30239321546787) (lf 6241755205) (lf 8389615723) (lf 102265856147496))) (node (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 122060556427418) (lf 3309863)) (node (lf 47832447049751) (lf 1384601) (lf 1603340847951675428) (lf 3440993)) (node (lf 53328528793625) (lf 1630403) (lf 132507192090799) (lf 14362001415)) (node (lf 8486322021408760414342) (lf 778319) (lf 14020102025498287898684) (lf 12886310956))))) (node (node (node (node (node (lf 1106053) (lf 126455380754476) (lf 1106053) (lf 1106053)) (lf 57727112241189) (lf 1958095) (lf 115457138711704186634747998)) (node (node (lf 9961593105864873607174) (lf 1597564) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 51133398294557) (lf 3522857)) (node (lf 7896026205551422750854) (lf 94905178115550791936065562) (lf 108203214755541699262988326) (lf 3391845)) (node (lf 10625756950164884652048) (lf 46734143692805) (lf 140203773485231) (lf 15436144742))) (node (node (node (lf 4630683653) (lf 16107044916) (lf 4630683653) (lf 4630683653)) (lf 1400875) (lf 132505178546321) (lf 3187075)) (node (node (lf 5436219409) (lf 15435874383) (lf 5436219409) (lf 5436219409)) (lf 132504104607919) (lf 69825498701911) (lf 3424567)) (node (lf 32437539397651) (lf 68723570745373) (lf 62129453998121) (lf 3342703)) (node (lf 8264866511433774596240) (lf 8486466157489704943750) (lf 111225898279994892218925104) (lf 109961363914776))) (node (node (node (lf 1237127) (lf 139650191573046) (lf 1237127) (lf 1237127)) (lf 59927477755949) (lf 12544200349672429617172) (lf 3326217)) (node (node (lf 10403094675) (lf 14362312790) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 9371954918371161129118) (lf 3408201)) (node (lf 86322065875085) (lf 106115691405487) (lf 7584194637) (lf 3416479)) (node (lf 29139809902597) (lf 114362699776136) (lf 811091) (lf 109961632350236))) (node (node (node (lf 110512261177481) (lf 14362869846) (lf 110512261177481) (lf 110512261177481)) (lf 8707709974640019669132) (lf 53332287348761) (lf 3490073)) (node (lf 86321931657349) (lf 11437512784544503480342) (lf 843875) (lf 3539285)) (node (lf 10805829787) (lf 12953575601) (lf 62129856929839) (lf 425991)) (node (lf 56628540203047) (lf 14832771277) (lf 8523833403) (lf 11274936360)))) (node (node (node (node (lf 1204359) (lf 12214255668) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 62128917192777) (lf 115457138711701987074490430)) (node (node (lf 1302663) (lf 13422461000) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 53332555767837) (lf 3440941)) (node (lf 10330320810210796666888) (lf 104466222637210) (lf 15973802150) (lf 3539301)) (node (lf 123705863954585) (lf 5704818693) (lf 9372026984762365821102) (lf 1106044))) (node (node (node (lf 13221568645) (lf 12886392886) (lf 13221568645) (lf 13221568645)) (lf 10994736874783114616866) (lf 5704933395) (lf 3293443)) (node (node (lf 11879456905) (lf 1695868) (lf 11879456905) (lf 11879456905)) (lf 106114751766673) (lf 69825364418591) (lf 3359035)) (node (lf 102815008792731) (lf 103916399599773) (lf 7315742763) (lf 3457393)) (node (lf 6644097059) (lf 44535120437257) (lf 132507124990128) (lf 117657945423896))) (node (node (node (lf 22541666164741) (lf 117660227125306) (lf 22541666164741) (lf 22541666164741)) (lf 97318390292645) (lf 103367511405016791359471638) (lf 3326221)) (node (node (lf 29138736029715) (lf 15033401440) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 53332555735073) (lf 3162443)) (node (lf 6936696433977169445004) (lf 140200686117039) (lf 62129722466349) (lf 3539325)) (node (lf 3557072901) (lf 1925325) (lf 8523800679) (lf 126454307012636))) (node (node (node (lf 24740957921293) (lf 1572988) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 48933972287513) (lf 3326235)) (node (lf 1237015) (lf 104465886920854) (lf 6644342821) (lf 3473751)) (node (lf 12819095707) (lf 12953460897) (lf 61030076833839) (lf 12483354682)) (node (lf 127005338443943) (lf 15906480325) (lf 68727732019261) (lf 123156577386536)))) (node (node (node (node (lf 1597603) (lf 1597492) (lf 1597603) (lf 1597603)) (lf 10920940892388331929608) (lf 101553310987325458780586000) (lf 17114710206)) (node (node (lf 927837191354318982) (lf 131954818023496) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672361) (lf 68725718556701) (lf 3375413)) (node (lf 10330573015638421438472) (lf 1548349) (lf 7584161895) (lf 3457383)) (node (lf 123705863938201) (lf 1630279) (lf 62129856946225) (lf 92369177608216))) (node (node (node (lf 13221666949) (lf 12214460470) (lf 13221666949) (lf 13221666949)) (lf 102815948431523) (lf 51132995625029) (lf 3457285)) (node (node (lf 14027202705) (lf 15033172052) (lf 14027202705) (lf 14027202705)) (lf 132503030800529) (lf 123710025195679) (lf 3350935)) (node (lf 981871590655615122) (lf 34638576148511) (lf 15906726059) (lf 3391859)) (node (lf 11476983971) (lf 99135754527523827993837576) (lf 132506990543024) (lf 10201563160))) (node (node (node (lf 40134926082057) (lf 12483264570) (lf 40134926082057) (lf 40134926082057)) (lf 103915460059301) (lf 14899929286) (lf 3260687)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 106390194929471083827036192) (lf 3342667)) (node (lf 2214846487) (lf 140200551866551) (lf 110016824881924623630434348) (lf 3441023)) (node (lf 92370051022980) (lf 1679437) (lf 7986798647) (lf 94569274638376))) (node (node (node (lf 9887797121271134814221) (lf 1597524) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4228243495) (lf 14967087323) (lf 3359011)) (node (lf 47832447000599) (lf 1499289) (lf 1603340847951921188) (lf 3318163)) (node (lf 14966841503) (lf 680003) (lf 110621361574202983892762670) (lf 13422878792)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 14020102025499227553852) (lf 139649252048936)))) (node (node (node (node (lf 1409359877) (lf 688180) (lf 1409359877) (lf 1409359877)) (lf 11342766217) (lf 132506252353741) (lf 70927023841377)) (node (node (lf 3288473609) (lf 1695828) (lf 3288473609) (lf 3288473609)) (lf 97318524526761) (lf 121510666272924) (lf 3506485)) (node (lf 10268876937) (lf 68723570860077) (lf 57731273269289) (lf 3195245)) (node (lf 106113677861009) (lf 98531217821735768159698950) (lf 111225898279995991999184976) (lf 102264782405656))) (node (node (node (lf 188423) (lf 123157516910646) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 12544200349672429731908) (lf 3383707)) (node (node (lf 1812111379) (lf 17046683732) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 140202699612375) (lf 3211591)) (node (lf 85837127663781805736280084) (lf 69823216672799) (lf 7584194667) (lf 3187075)) (node (lf 3557072931) (lf 114362699792580) (lf 974899) (lf 100066027552796))) (node (node (node (lf 110510650499205) (lf 13423345736) (lf 110510650499205) (lf 110510650499205)) (lf 130303739076749) (lf 53332287348821) (lf 3375385)) (node (lf 46732801155093) (lf 11437260579116744491030) (lf 123709958095008) (lf 3391829)) (node (lf 4228112407) (lf 140200551833759) (lf 130307833036972) (lf 10201653272)) (node (lf 56627600613411) (lf 7315497029) (lf 8389615707) (lf 12886278184))) (node (node (node (lf 95118293049477) (lf 15435874371) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 1810525) (lf 3375401)) (node (lf 84023517438318590189256710) (lf 105565331456152) (lf 1892455) (lf 3490145)) (node (lf 18143888220177) (lf 1613893) (lf 140203907735783) (lf 14362402902)) (node (lf 8486322024707362447494) (lf 909391) (lf 2089087) (lf 109962706092076))))) (node (node (node (node (node (lf 1204357) (lf 131952938975276) (lf 1204357) (lf 1204357)) (lf 57727649128487) (lf 1712209) (lf 115457138711704186634747966)) (node (node (lf 1187975) (lf 17046683715) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 68725718605853) (lf 3195179)) (node (lf 1253401) (lf 105015911211163) (lf 108203214782563297027211302) (lf 3424613)) (node (lf 106113677910173) (lf 4899512325) (lf 140203773452463) (lf 16107044871))) (node (node (node (lf 78582687194285503361908741) (lf 1015860) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 32438747504683) (lf 132506252353681) (lf 3195139)) (node (node (lf 10805715085) (lf 15436734566) (lf 10805715085) (lf 10805715085)) (lf 106114751766697) (lf 53332690001951) (lf 3473719)) (node (lf 50031738724379) (lf 11658617006051033448476) (lf 1925227) (lf 3375473)) (node (lf 1335331) (lf 1646665) (lf 132507192107217) (lf 10201194520))) (node (node (node (lf 1368199) (lf 12886425658) (lf 1368199) (lf 1368199)) (lf 90673421238059478307651620) (lf 1761367) (lf 3178765)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 9371950412022486253726) (lf 3424585)) (node (lf 121506840682645) (lf 106115691405471) (lf 7584194605) (lf 3441021)) (node (lf 3557105701) (lf 12175328519692063703106) (lf 811059) (lf 10469670940))) (node (node (node (lf 110512261243017) (lf 15033958496) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488437388) (lf 48934106505241) (lf 3522841)) (node (lf 85772108734610) (lf 12819292327) (lf 876643) (lf 3359063)) (node (lf 10805829783) (lf 12953575585) (lf 69826572574823) (lf 1105972)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 8255266875) (lf 13892911144)))) (node (node (node (node (lf 1335431) (lf 12482723892) (lf 1335431) (lf 1335431)) (lf 10920940892388331929636) (lf 53331750363153) (lf 115457101795695841518534718)) (node (node (lf 1433735) (lf 117661166649416) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 68725987057741) (lf 3457325)) (node (lf 10330573015638421454868) (lf 855787295844155546) (lf 130857387475110) (lf 3359079)) (node (lf 123708011454623) (lf 97926090784102505085681668) (lf 9372026984762097385646) (lf 17046683655))) (node (node (node (lf 10000375941) (lf 12214362166) (lf 10000375941) (lf 10000375941)) (lf 10994736881380318609451) (lf 5839151123) (lf 3326211)) (node (node (lf 14026940553) (lf 17046683727) (lf 14026940553) (lf 14026940553)) (lf 132504104607917) (lf 105785658228184424664121374) (lf 3440955)) (node (lf 102814874558611) (lf 106115557073053) (lf 7449960491) (lf 3482023)) (node (lf 87650737709102135901454371) (lf 48933166948361) (lf 1085498367919390896) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 123157785346106) (lf 22541666230281) (lf 22541666230281)) (lf 103915728511147) (lf 103367511432038939215052822) (lf 3162383)) (node (node (lf 46730922074131) (lf 139653010145376) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136125476) (lf 106390194929471084095537232) (lf 3195211)) (node (lf 8117414157133615939732) (lf 140200686117023) (lf 8389501005) (lf 3359103)) (node (lf 95119098552483) (lf 1925327) (lf 8523800663) (lf 131951865233436))) (node (node (node (lf 24740957888517) (lf 17047224446) (lf 24740957888517) (lf 24740957888517)) (lf 3154468903) (lf 53332287234073) (lf 3440925)) (node (lf 30238247673875) (lf 12953510041) (lf 7315726405) (lf 3490135)) (node (lf 14966579355) (lf 869299194305052832) (lf 69826438291503) (lf 1572871)) (node (lf 127005875314855) (lf 15906611405) (lf 70926889492573) (lf 126455112319016)))) (node (node (node (node (lf 873787397950718084) (lf 13422362676) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331913224) (lf 101553901283135817486237712) (lf 17114579134)) (node (node (lf 1187857) (lf 13422788680) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 123709890977949) (lf 3391797)) (node (lf 10268893333) (lf 33539064504365) (lf 7047274569) (lf 3506535)) (node (lf 106113677893777) (lf 56630687899719) (lf 62129856913489) (lf 94568200896536))) (node (node (node (lf 13221798021) (lf 13893025846) (lf 13221798021) (lf 13221798021)) (lf 129204227498147) (lf 46734814781461) (lf 3482023)) (node (node (lf 7674638256168252833928) (lf 15435874388) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 140202833862871) (lf 3547567)) (node (lf 981886983952621714) (lf 69823216705591) (lf 16040943787) (lf 3539315)) (node (lf 93469629776035) (lf 99135754527527676485877768) (lf 1007735) (lf 139648178307096))) (node (node (node (lf 79791760533807327459983364) (lf 139650460008506) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130303739125925) (lf 14899929238) (lf 3293455)) (node (node (lf 46731190542357) (lf 16107143280) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136010772) (lf 106390194929469984315408416) (lf 3244369)) (node (lf 4228128799) (lf 140200551866543) (lf 132507057873069) (lf 3506559)) (node (lf 94569275629700) (lf 5436448837) (lf 7986667575) (lf 11274715176))) (node (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 14832853147) (lf 3211559)) (node (lf 30238650327059) (lf 1581225) (lf 1603338648525766692) (lf 3375457)) (node (lf 1318945) (lf 811075) (lf 132507192090855) (lf 688135)) (node (lf 6715398561535624495238) (lf 663631) (lf 14020102025499227422780) (lf 11543150636)))) (node (node (node (node (lf 2483101701) (lf 14362001460) (lf 2483101701) (lf 2483101701)) (lf 11342749833) (lf 132505178579089) (lf 70927023743073)) (node (node (lf 5435957257) (lf 14362001487) (lf 5435957257) (lf 5435957257)) (lf 106114751783085) (lf 1826911) (lf 3522869)) (node (lf 720660063086346376) (lf 33538661785629) (lf 7584161865) (lf 3211631)) (node (lf 123705863905425) (lf 127008023060679) (lf 111225898279995991999184944) (lf 12886147096))) (node (node (node (lf 319495) (lf 126456051843126) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 12544200349672429731860) (lf 3178761)) (node (node (lf 3422724115) (lf 123159664394326) (lf 3422724115) (lf 3422724115)) (lf 3557187619) (lf 140202699612319) (lf 3227975)) (node (lf 88521223397525) (lf 11732412989545260630046) (lf 8389501035) (lf 3219847)) (node (lf 29140078370853) (lf 936859236700815496) (lf 1007715) (lf 102265050841116))) (node (node (node (lf 110511187370117) (lf 1572943) (lf 110511187370117) (lf 110511187370117)) (lf 6936768500368374268044) (lf 48934106603593) (lf 3408153)) (node (lf 46732801187861) (lf 11437512784544503578662) (lf 1013431976714698912) (lf 3424597)) (node (lf 6375596055) (lf 7084410014100092207262) (lf 1957999) (lf 11274616839)) (node (lf 30239724216359) (lf 5167947789) (lf 8389615675) (lf 11274838056))) (node (node (node (lf 112711552966797) (lf 15436636262) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 53332555817045) (lf 3408169)) (node (lf 118207768879251) (lf 1531963) (lf 61029808365639) (lf 3514795)) (node (lf 53328528777241) (lf 46734412161093) (lf 132507192058031) (lf 15033171975)) (node (lf 8486322024707295297670) (lf 1712335) (lf 70927023595583) (lf 11543412780))))) (node (node (node (node (node (lf 1335429) (lf 11543740460) (lf 1335429) (lf 1335429)) (lf 57727112241161) (lf 53331750395977) (lf 115457138711704186634616894)) (node (node (lf 1302673) (lf 17047249022) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 53332555767885) (lf 3244331)) (node (lf 18143619768341) (lf 855787295844155546) (lf 131407143297191) (lf 3457381)) (node (lf 123705863954589) (lf 5704884293) (lf 9372026984762366017742) (lf 16107233392))) (node (node (node (lf 10000343173) (lf 17046683700) (lf 10000343173) (lf 10000343173)) (lf 32438613270563) (lf 5839167571) (lf 3227907)) (node (node (lf 14026940557) (lf 16107044943) (lf 14026940557) (lf 14026940557)) (lf 97318390276241) (lf 69825498701855) (lf 3506487)) (node (lf 50029859659795) (lf 106115557187757) (lf 7449976939) (lf 3408241)) (node (lf 2617548835) (lf 44535120453701) (lf 132507191877809) (lf 13892780056))) (node (node (node (lf 1630343) (lf 109963645616186) (lf 1630343) (lf 1630343)) (lf 90673421238057828838834188) (lf 103367511432038939215151174) (lf 3195149)) (node (node (lf 84672462880915) (lf 126458870415456) (lf 84672462880915) (lf 84672462880915)) (lf 3959840803) (lf 1843297) (lf 3457353)) (node (lf 121506840682637) (lf 140200686117051) (lf 68727060930637) (lf 3473789)) (node (lf 2751766533) (lf 1695949) (lf 679987) (lf 117658213859356))) (node (node (node (lf 6198790635083801870468) (lf 15436611686) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 53332287332425) (lf 3195163)) (node (lf 83572884127876) (lf 12819292311) (lf 811043) (lf 3408215)) (node (lf 12819112095) (lf 12953559217) (lf 62129856897071) (lf 12214255623)) (node (lf 88859811120685952352403462) (lf 14027432077) (lf 8255135803) (lf 11274977320)))) (node (node (node (node (lf 1335443) (lf 1572916) (lf 1335443) (lf 1335443)) (lf 89464347790445215167578120) (lf 62127843385361) (lf 140203773386943)) (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 68725987057693) (lf 3178801)) (node (lf 10330573011789929414664) (lf 103366643761306) (lf 15503769766) (lf 3408231)) (node (lf 88521223381137) (lf 109964384813188) (lf 9372022478413690945710) (lf 17046757502))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318601250) (lf 51133264076883) (lf 3350935)) (node (node (lf 11879587985) (lf 17047347326) (lf 11879587985) (lf 11879587985)) (lf 132503030833297) (lf 123710025195735) (lf 3244349)) (node (lf 120409073885339) (lf 1564735) (lf 109412288176133265261609002) (lf 3539313)) (node (lf 11208532131) (lf 99135754527527676485877828) (lf 1085498367919390896) (lf 126454038577176))) (node (node (node (lf 40133852274697) (lf 126456320278586) (lf 40133852274697) (lf 40133852274697)) (lf 97318390292621) (lf 103367511432038389123694614) (lf 3211535)) (node (node (lf 46731190509587) (lf 131956831289446) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674136125460) (lf 106390194929471084095537184) (lf 3244363)) (node (lf 8117414157133615939724) (lf 105015911309487) (lf 8389500973) (lf 3383707)) (node (lf 95119098552453) (lf 1925339) (lf 8523800631) (lf 10469998620))) (node (node (node (lf 42334217805837) (lf 13423370312) (lf 42334217805837) (lf 42334217805837)) (lf 4228243499) (lf 1794139) (lf 3440927)) (node (lf 47830433718291) (lf 1581239) (lf 7046996005) (lf 3539287)) (node (lf 12819095703) (lf 565315) (lf 110620845065368920025317422) (lf 1572999)) (node (lf 127005338427555) (lf 14832738445) (lf 70926889361469) (lf 131952670539816)))) (node (node (node (node (lf 1089541) (lf 647220) (lf 1089541) (lf 1089541)) (lf 11342766245) (lf 123709085556937) (lf 140203706269886)) (node (node (lf 1140957193) (lf 139651399532616) (lf 1140957193) (lf 1140957193)) (lf 11215841098488869093392) (lf 123709890863261) (lf 3424565)) (node (lf 10268893321) (lf 68723570860085) (lf 7047274537) (lf 3539303)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 62129856716849) (lf 10200973336))) (node (node (node (lf 7231862348606289805445) (lf 12214501430) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167038635) (lf 51133264076869) (lf 3514795)) (node (node (lf 1204243) (lf 16107044948) (lf 1204243) (lf 1204243)) (lf 8855301943827497287824) (lf 123710025162911) (lf 3178821)) (node (lf 1286173) (lf 69823216705583) (lf 130857723322538) (lf 3252619)) (node (lf 1351717) (lf 99135754527527676485861384) (lf 974947) (lf 92369446043676))) (node (node (node (lf 79791760605864921497911300) (lf 1572931) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130304812884139) (lf 14430027926) (lf 3326223)) (node (node (lf 29138736029701) (lf 139654083887216) (lf 29138736029701) (lf 29138736029701)) (lf 1499191) (lf 123710025212113) (lf 3342673)) (node (lf 6375612447) (lf 140200551866527) (lf 132507057627309) (lf 3539327)) (node (lf 1368103) (lf 6241787981) (lf 8523849851) (lf 100066832859176))) (node (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 14967070875) (lf 3227943)) (node (lf 47832446984211) (lf 1581209) (lf 1603340847549022244) (lf 3408225)) (node (lf 18144022470681) (lf 1614019) (lf 140203907735787) (lf 1106004)) (node (lf 8486285992611741450374) (lf 647239) (lf 14020088513050138345532) (lf 100067101294636)))) (node (node (node (node (lf 4630618117) (lf 15033172020) (lf 4630618117) (lf 4630618117)) (lf 11879653513) (lf 132506252353737) (lf 70926889525345)) (node (node (lf 3288604689) (lf 14362992726) (lf 3288604689) (lf 3288604689)) (lf 132503030849709) (lf 53332690034775) (lf 3359031)) (node (lf 1269787) (lf 68723570810925) (lf 7584161833) (lf 3285391)) (node (lf 123708011454609) (lf 7896134315035445444742) (lf 111225344864161882050265136) (lf 10201096216))) (node (node (node (lf 581639) (lf 131953610063926) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 12544182333624451366932) (lf 3211529)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 140202699579551) (lf 3342663)) (node (lf 88521223397517) (lf 11732696719070832476190) (lf 7315742765) (lf 3375485)) (node (lf 24741763391493) (lf 110514207752328) (lf 1007699) (lf 12886179868))) (node (node (node (lf 110512261111941) (lf 1695936) (lf 110512261111941) (lf 110512261111941)) (lf 8707709976289488486564) (lf 48934106603545) (lf 3424537)) (node (lf 46732801122309) (lf 11437512784544503578646) (lf 123709957996704) (lf 3473749)) (node (lf 6375858207) (lf 9371810785588483047582) (lf 62129856929895) (lf 11275395112)) (node (lf 56628540153895) (lf 7315628109) (lf 8523833451) (lf 13087604776))) (node (node (node (lf 918828891648401540) (lf 16107044931) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452199) (lf 68725987057755) (lf 3424553)) (node (lf 118208171548823) (lf 94905178124558541550665770) (lf 108203214782563847118798918) (lf 3539297)) (node (lf 53328528744465) (lf 5167980613) (lf 140203907735727) (lf 15033491552)) (node (lf 1384489) (lf 1695943) (lf 69827243663455) (lf 117659287601196))))))
set_option maxRecDepth 524288 in
private def p2287715 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84414781db01060e6425284468b2b122421385410c3e217442b876d0e7e1d043a2874f0e861ce437287270dba1c14508843b01b6034406f837b0f3a0be43ed851f038a1674279828f0b6e139c000862507761cf41c9864f088e1294041406590c21224213880f0816216c2088409080a150430f8a330aba16542cb8a2d0e061d0c3738a290dc21bf43a4870912e217c442285b50b7a175c4d884f309e221b40e2837b0c261f6c03283530f3a03cc4154a298c3e218440785410e061d0c33e8489142210ec06f837b145128ce22d886094632184407886510d2122421385410c3e28c428f87db05f21e7406d8a110db21b6c370874f0e861bf434f86f70e9213344b885f1093a128c42285c110da1854197835313fe20aa518c489084e150430f87030e861bdc39384cd0b3615745164a2f8726112a516c49d094618444364a2b85f21e72514c85b0a82217442b876d01b61e7403287db038a28a43a287390e0a13cc27188670a16083e1e181d70092083a514c5410be2176c2ec8927078a015436789d78e6e1902032c06507851c0e24486db0e061d0450885f90be20b2c4eb49598af61422374c4cf12b21ba2085c2b901a6042a513c8fb0cf528961678a23924610f2510c48f0be91b4e36983c482170b3c494810a924f071428f82148d2b11a406d84890226249c34a4a1f89c6145c4e589ed09e528760898929059d286e15c82e0876b10341da4971862e25c250cc5c10b8a17dc50bc70709e52856213845d070210fc509c96509e12846244843c941f16fc21e4a0d85722712505c0f101da23da504c1c5140f0ae41684905862e2412485c38112151a5634a86db140b0b444b0c5c708791a064b08680940717dc4d0843c940317cc49e85a293ff03cc2ea82de93fb0d14183c12b060d27ee1ca85028d1f0aac14e8092852f0a5c347808292df13c4383c96f0e0d19962a085f28cbf1ce432f46398c7219924fcc64f010527de494811293eb138c27f46358c6a1a0233fc7390cfd277e06a89de93e7075c1c9850e93e31b3c1e249ef924e1b6a4f6c95d0cf9242e27184f08e63138c21385d1087e242c36c874f0e611326264810c93d70e0428e84f893d3012410a49e781ba122c4f149e589ea170c21f49e388ce278a4abc38112ad278e1c0844293bf05f44ef49e188d6277e029811293bb036c21f41bf837e08524edc07d04c927660ee833105b9198e37e86628c631a5c34c86310c6a1d1438385f713af16f427949d5862a0aec48d419d831606724e9c52308160ed24e8c5d303be0b724e7c03b007a0b824e6c4f30b7a17ca4e5c51703be08324e4c1df0a3608424e3c0db05a907563a786e483a3074400381d4938b0c7c16646b18ca61c7c35849c3896a1842283c507044127062578452924b2494355474d8e9a1d3c34949bf91f21cfa4dec2a1012526ee15a82a301251b2e21180928c47188c36583c49373138c27949b78bae17ca4dac7390e8926ce298858b05120a0c18449b1884e11224d7c3b3013a0eba305c0db08d60b3c2e3843e8c13182c2da8608935b178c17f49ab8b76170430349a989ea269e47982cc934b15fc15085b0934706440c9886493431d144cfc7390db926762e7833505bd266e2e085f493330d3c049899782560d44185434f84620d3a4cac429090211024c9c39d08b1264636683c4869f0d3c184498f90520c543fb498d86aa0d5c049498b896a185231dc63b0d560c024c4c233061d259e1a18966930f128c303497982c6059e185830f02ce25e24c2c29b0125260e20b84e093030d2c1a6809292ff187c24484d492fb248c21f497b865e0c2a4bcc281012525de2bd861292eb0e7422b49738bae153c2f949718bba17d24b7c72d0e8d25b61a4861292d70ddc1bc83be92d323cc27a4967868a024a4b2c7070e5a1b7a4b1c27b02ce024a4b0c6350d311a36396868c92bf1c9c4aec7430e05256e1a3830a87c30f041df83e10721256631886f892af109c21f4955883e16ca4a9c321092617da333c73d0ccd254634b87390d15201640282a5055221a2402c7f905622012342c73d0d0921ce4398014929f107c1e0494d8eee226c049494b8e721c124a4c2e1128f23e433d494582da04ca4a1c3350c0d250634f874f0cb524fe04183c50c9e1cf436646fb8dfa1bea49ec9010e4d24ee49c87248e231ce438846a98c721aa249cc74f0e9924de0b480c5020124d624e860292671d4c351c7390d4524c63a9892f8e721ba2496c16b08f11a7631c869c9257043c494c695124f1d0c32e49258e9e1cfa491c6370d3506760ce809292431cc42e4463d8106015c326873b0c79247e095830a923b01dc13246578d7e18be041862f0cad246e0de82cc923301dc05a4917863e24560e482cc922706340cf8092922314e42fb490f85ea1f82486c1c50599242e21385c892130aec2fb82cf120f23943a246378c6e1b82482c2bb059d240e02480b492031d0c3a048ff8ba6138c0e081df09e6140447ec70111f71d3c38648f98e9e1a7a47bc0010106189439e864e8c530004314862691eb13cc479c69911e31cb438348ef85720b3a476c7430db523ae00083c511d3189c39b86ce91cf0f3c24d48e58c621a5a471c5dd0be523863a186948d1f193439d868e91bf0cac182826091bb065c0c3809291b7175407984630895159e0f185670a01) (q (ReplayFast.packedGroup 6 0x2a0e009801100121c4a499c5cf03ba15a416e89330c09296606d82ce9417102449f43b38a420eca4efc52d04570004344822a877b0e741de49d380a6274a39dc0130e7526460ee8990936727fc382832f093a18524ccc22511ed26460ec899c910f0e0c221465787ee195c1cd41698b9e0b72081c7e30fba23da062c169018a040a441c32b00ee097243ec32b123921e62c0853690e70aac437c4210169216615c8741059e20be47086a090270d4c188458d825e16323efc2bd057e18a21a8c12b06a20c323d0c35306110a76193829d05560c1a3c7c4e512411dfe27389208eef15043f7430792ce0c1c049474f88ea0c3a3a1c1c50f6d1d0615c82de8e7b0ae416e473b80221bca39cc6290a9a27c239bc26104ba1554009800903a51cd642f82370012217c119823700221c4a399c32b14b11cb619589988123022c04847058baa1c1200ac77f00291cae3c5872a8e371d6c38d47198ed21c62389c76f0e251bf63b286fc8de71ddc43946ed8f061bca368c78f0dd91ace3af86d087a31dcc359437987fe0de21cfc3ff073d0e861ff83a087370fdc1cd439987ee0e621cbc3f7072d0e6e1b8839a87330dc41cc439786e20e5a009c01307a1002600483d0802300441e8401590f20052395c88300291c6e3d080148e3320bc00a471390b2005237ec81300291bce43e80148ddb221c00a46d18fbe0052359c86f002918b6359862c8cd71acc335464b8d66192a321c6b30c850f1637983c481071bcc04140018de6000233bc7370ced1af639b86bc8d931cf44c846258e7a189235ac73d0e35191e39e86468c671cec31946838d6a1a0a362c7390d8919363a1864c8d8f1bf437646738dfa1b22012c72d004919be396872a8cab1cb438946518e5a1b1a297c74f0a5d06b63a781ac8b931cd42e4464d8e661722297c7190a5d0f1636883c4835b19cc0d641618cde0582041c655010518ce32680828c57194404140258c660092000c62b000118b63168000874f11841d3435b8e820d6a4cec03b141515be1fd856e92f3119c4ef496b880626ca048c09112f10f864b583e091ff145c47f463d807218f2382c45f1505159e2e985668b1b0d043824589858226720f3c03d03cd079601e81e48ae30fec2b8441587ea10522b9c3fb0ae512b61fc84ac871b0dbc1c640578072015a02ac03900a90e6e01f839a873300fc1cc4397807e0e5a209c3f5082503ee01d80fa80cf010403341038086040a080c043020107ee02281fa83ef01140fb44c3880616220fac04503e907f602281fc871f1004261437786ee0e3a2c3c4030b0d162e201858a898b100c2c644c1880213121d1c40109810de61bc83a2873f0de41cf458f8806163a0fcc04503f10e861bc83a08d9f0a0c3674937808624da547c42101252a362b28a8b89c61402544ca0f0be92a1e25a84da950b0e742844a83884e03cc22448e9800223a454146598cb2194e32980828dc3124c37046b18c0a167414786b09507120454146b18c0616740af8295067b1ac419e46258c4a0002541c49107890ece1c083b29503077c1084a7f81d6115a53ec11b0169258e18086930d571d3c35540af815e258a53dc7450bed29e62e284f294ef0f9405a49218e9e248253ac2af053e024a366c233061108d611a81b48adf0f142b786cd0e7a1c72539c30504b929c624e845292c3258416743ef87da0fbc1304a6f846e0c22535c1c50f2529561948a6b14a91ef619083170f7929b6523843a94d70d1c1948a69923e26ea533c57b0b5519c63388082874f13341d384468303020c0c086718c9a1cec3384a6581b61ed2370c32101ba1b82531c40107fa137a530c5d70be9297e075804902391c7e1478295067f0cfc358c6b10105194e38f865292330ab40ca891894bb0fb424c4a5b8572274252cc4750615246621189189477175c303435b86b628ea1c8c3770721295e1938a55868e0db2529c57b0b6129462bb85550b5d293e4c08093053a0db2526c39d08a5292e1688a498d020832523c5c3086a13d2522c0fd08a9290e213843c948315742d84a3f8e8a244251ec39314651a5e2eb8696947716c42d983ed0a620f424fec32913f928e6197855d0c0928de2398452946b0fa41f183ba926b157449a4a3386f60eea518c3290f7528b650c8631059928a615c891a936b12d4229435b86ee0de41dd435986b20d6c04949b181920b3a473c3cb11cd1d0620183fd0b611c362db84f28e0b0ca4185470387261b96213844a83d707ac2c2850a8dc31a5c16746dd8af6184234bc697136a17d236dc0eb093a1152367c53504791ae60e6823304b907a60e681e9046606d234fc1eb0c9f15f4285464185760c5c16946278af6142a310c5d70c36181a2cbc077031e0542032c865146621a40328a308b2b1cec310800083b71cdc35c406590c21224213880f0816216c2088409080a150430f8a3310ba215c3b680650b2a25c42fc85f1108a17042da85bd0bae176c2ec886d078a1b3c36687370e7a1af431386410c9e076c50886d90db61d3c3a1869f0dca1c3437b87270b2e1274252861501060cbc1a9882b0dba144c28f83990fb6236c51546dd8b3a099c16e4597884e133c22389b10732054c28985010106099c2ce41db884e150430f885d10ae1db406d80d101be0b2c3ce805500020be43ed851f0e061d0c373867d042a) (ReplayFast.packedGroup 6 0x174c27d879b03fe0414429876b1772212c1bc80f317560b8442686a108c623b45c7884897732e2c41482b903be174c3cd884909c6036c504869311f223ec1708503176f03ac5dac39308ad2e9e423851b174d2ece2e980f308ca0e545d9844b0b8e170c1708b4f0a052ece2e986ef0dd61aa432a82e10b8a140a5d8c16f0c292ebe2348489099d2eb65a489f89757107c1dd83c10056019c05480ab0cd6137c5d4c47306b506e629e81b911d52e9e3cd8849101a11ac5cb493b927618125d2c10f1747033406c862497432d241704b659562159449d4ac589e22b141d7479b96ca1e6a5cfc8ed08752e762e981df13920ea4281449f894a127c49f4b9b8a820714493867d11c2257453cca79059926e62a081c513712e662de85f09337036c4cd874b0e8a1a744cf89609337036c4cd85f514b2288e2df8a22972f0e045684b958c3226da5c9c51f038a08325c8c5690ac224fa5c7c42701b628425c6c25d0a6608fa594cb29076d0e9e37d83a7087527d628985cb0aca27d2546c51315192e2e177884489a7102c2694b8188ae114c0b880c10201197e35386a30d8e1d4c5c042cb8cfe197c08982cb04292e260de82148c6718cc322c64500e117862ef85e0970f109c22345e18bc224fa505c41114152e16079846313fe171c2244b838b8613da561c1c515852e0622485bf130d11f623e848715692dfe15c80db099229625bec5450b3903a615c890c81cb039400280e892830b844a0810e96f7109c21e844711da1b9a5bcc0db099228225bbc6c70d352dd61498a9a96e718dc353485981b621625b8c68115352b4606d8ad096df24843494b6d8882170c27a4b6b8a32077c2b282e1169e14025b4c2f510892d9e0be810c96cb0bdc4224b63905217744204b6188d20ae406d8a1116bf248c1674b5d850a0a1c3094b5b870214844f1896509f12d660e582d0965f04b418549bd93fe2cbc38242b3856626f25abc7f116ab0bd4435460b91c223b43054ad1838a2b442e285c312fa0b425a9c3970d7a27c2568c1c515a12d4620f83c2969f19543524a8f89b6138425c8a8e969b17043024b1d8a7e2c725a5c1c10526151450f4b4985860b143124b478afe12d448984de8dd311a43748704968b160c3094b438aba13fa5a0c2ad167f0cb41b64b3d966a153c59dc8f10e8e17ca59cc541038a17cc48382cc959317340ea8939088e2b24301437d88ce110c56c837d127d2cde18b8af7120e25c259ac54f157d2cce2878509050e07d2598c43f13df27bc087466b883e138205fc301017e0bfc180852b025219ac3694a018a920a4c5004b2f8d8e1a9a083c42708be12242f8873f0e8a1d240ea899f0df610f408380db104d2cb6400832d0f912cae3dc832d0fe92c8e2348489164617c2594c6510dbd2c9e22f8a4292ff11a4208817f12fd041e24484270b9a128c5088449020e133a592c46914212c8e3a2899f08852c86447839d11792476155891c963f10ac21f4b1d89ca2afa439c07710e52c6e24e8a3a82a7054c0ae84ce9633123c3e249d985822762199c2c101e20cca2b1c28f0ac52c5e2bb8610962b27c42738628962707c428549e592ba23b41c581c713c92c4618b880e961f020c586c69105312c2e214843a96131e34442893e960f05e40788110960b1584302415982b20c022a3c4910a8e17c2581c3f507f213324e7c9cf0ecd2c061fa83fb0b352bc62738af095ff2b2c575893e95fb157c27f41bf809606fa57dc2dd13220b7a2f3c5bf0bca179c57686d295cf01f41f945638ac61672199c33305bd150e29d8ae70a861b2244dc0cd087d1cae455801300120044395473b91361cea148c29104292be6026817b02252bde15d8a5895eb0cbc3094af386760ce44fc4af1837213ca274c4e90a050f5e1eb83d508851dfe369862d058e1dfa577c3db08852bb621e83d9087d2bae1b9836f087d11c62148471087919c60aa81570c0d060e338818295d30fec1fc860295cf14ec27c83870d912b963f28009002600443594ae381b607145664ae190822b7e177886a8cef19dc0f34add8aca172c3014adb8186039a29dc53b09ca13ca56cc42908fa10f256bc5610a76167256ac20d03ae142a569c08f010e0ada49dc93b0b391cee004873a95a313d438587090d3a18dc16885c713b92b3e0eb80eb05d52a0e42f8a82959b11ac5514acb807600e4087401f93ba007c1ee807095930e4c2ae8508958f195434c4ac389c6145c279497981aa122c5618978958b25743614ac38cba23b44f14ac191e213ca37ec8190df92afe0e084f2957b20d4009800900221c6255dc1d50cb52ae64af859c956f11a406a848b08792ad606880df11d52ace3018931088d10361c084f4880f10342038a9e930f17344c34ab18b9615943024aaf81e6175416086930d3623e40ea866313fe0b84225810f06660cc40ef8053009a2ab631586bd07312aa62e981df0a2e2aa2264c0f3084e11a4349869b03aa198c31b84c89557077c554c4e30a052a9e1ce83bf0092143c0eb8210954b0e74287845703ae03ac16d44c98e0a132421e4aa38a420e044f24aa1905e0b4254fc4a1094e24fa54ec04d02fe044a54dc0530a46085254cc113021a01344ce4a978096084254ac45f084e03cc21e8139021901ae148806b04912a4e215843c8dfb004c00880090df92a461c0852109f1))) (q (ReplayFast.packedGroup 6 0x20a211fc69b0d3218dc4788b27047e20e2611c495092e2af260fc843101605243fb80c9183e2102610c8ed1409307e23d831f0bae153c0e485f717cf1d2c5ddc69d05a92e7640587f7019211ec5c2c31f0a9e07240d8474f94aa210a11fc54f172e2b0c4188bbb107906c62ee8b8482930524064847b055a1d3c41481b10a7221045b1823f04ba06dc4058317170b190448385f6847f210429c81450446202c23d82bb062e17dc39f8b410d560cbc17f41b1847e0ab40a4826104ca06c45c2474f847e0ab40a281490ed220d452a874f04c209941198b8585ea074a3a7c8430a720fb42aa8841157a175c3a78473092a08cc41b883b0e32186c07080c10f32041c22a8838847f0ab40a281490ed220d400380e30062009c4058799106e099412e855516820a0417a823f0fae259c5cb891910612d56118825c967b04bc18545338a660c22570c84110520c5c4054a45896a291256fc4e30fae1fdc28b8b3c93d301dc13048ab838a138c15c85d303be0b8435086a512ba18d432a8b8509e903fe56f80fe8f17145c27181c50c6a23c456184f50a720dec2d983c3051a27a207fc0ff11722094570884110d60bdc17a87b30fe2036c5cb8a09112a1a64478878b02e22e74229478b8fe21e2c45581011376003c2d98539158623445a3c39d166503fe5aa8adf0fe22094570884101fe2d1c42087f111721ecc08080db172e001444a842300ce0f845cec393073a140c46840ff91722094570817101fe114c3d980db172e2e7444a4bad86560c2a5cec393073a23445ab85038a2e140a5cdc6a90e152b865cd897511a22b8428b8b5695c32d545cd88251172115c1c9897511a22d1c3d980db0fe22b84281c4e30ba6077c5048ac70a052e6e45c8825112a2d543f88b9717231ecc5a3c2f710d515d611b85550aea14da584c12f08f1094e04482528cc301343304ae98a3e2e6a3bfc403168d0dc61b88b088a1b18645f34045808a011c28646b186de1dfa334cae90d610df6334837c84a7011c12946618822198249ec61f12792e1628d8b9c90a3118c4284a9581aa2a525b5c03917590dfe1b7837e880f0fe42034a0b87f62e421fac3f51415127e1fc849e908f00f44234b538baa2e12547c5cf16d5298e5318a8e956717345594a9f87f22a7a584c3f916a526e628c89b88b2b0dbc2ca48ad915a2c22183c329060d040e3ae810290a718644294b8b8aae2e2a5c7c469171d21ce0cf887292171454485491d865a247232bc03f0cad0246043809086f3011c1bc43a1808e0e8260ec32b02a2053403d812d0da1239e457800911cd21be03b886e95fb10a4215862d15f907de0d981f695fb1afc369839715f92eb6026804b17592a8615c80db15420b8260dc6a90b9128ce08283e10092019c59880ad1465306611883088d031a041664b9f973e1b0a60bc237061d305630f85f896cf03cc2318b669767077c28d8bb291cf22bc00980110da1094e26183a10842137c26c819711cd01d603a8005006a00a4129824b04aa0c2c05a83f3028204ca609c4a313792d4e25184a116a530462a085f0981f25745fa439f808e0e7a594cb29087530360e4854517dd27ee30c85f0870b145427189fa86ff0dfc1c288ea9817175c30d860297d316cc5f485b089ff23f427f4c098c3e2192603c31f03920b4a602c00b0006003438949bf937e17c2544c46905762a22403cc05104a0c544034c05862e0c6c3fa4a8981b61224544493d8a8212242ce893d0be124d61ce8a85126a114a601c39107d616ca429c5d70a82214a600c3eb07212a2654482d297ff14e45fec4230b652fee3b585dd0bed2fe61a58bf78afe184a5fac54117dd2fce2e78af313f22fc6253860697df138c28984f297cf15042eb8be697db172c5464be78be2172c5f34beb880610043084be98a62163a5f3c5650e7e23ec27185130a012f9622f886297c72f8c5f288b308c622c25f2c46908be22f25f1c7a90f5a116c3d54be185ea20aa334c37306de1102329c6530cd224fc09485e506012f7e258861497bb00ac1c84a898d36239431b874515112f6e2498b2697b32c843d688b317af1fac5cbc46b0a422e5a032c86300ca21aa5eac005001e074a5e9c0dd01a61ea25e8c32110d528862eb8a2083db07b42854bcf88f628924b1c2bb0bba258c4e24bcd85020a140da4bcb86320c025e4c7f7037a1f5a3cdc79b05c12f1e50785f0978b071415f80cb05a12c5621f85c309e11ade2728b148b2b165435b838c978716141a58612978309ac1338500977f06ec3144bbd838a13e25b4c19516d12eee2ba8a84977315d42854b8b8552276a5b4c18501251b2e5298ae30d952d9604d809d0b452b8e2bd861102e6184a3ecc5bd0bed1dae3b58b690fb127ce15485aa925712244cd48f7870e2c8a429c51316c91bc622f80f30572036c4958a58895b1bc4256466182fe0a5408885a30cde1982423c1dd03b223da3cdc201021d1dae5c588290f36211c07985d510a61dac4278849101a117c06d8a090d2623e40ea82e113e61b92423c76b109e1e6c5c5882903fe04144258849101a036c504869b0d3218dc4788ae3108e2e9e1ce89751666114c0078b7382e20402429cb8b10520ae4406485181e60ae45c78b7305c11dae28b880d10921dac4288b8b10521e6c42980db141223cc4dc476b971620a415c8ba703be) (q (ReplayFast.packedGroup 6 0x2ad628f85410b7a176c2ec84f30e161a74430876d10ba215c4158ab5141129c6119800d15260cac130829d101d27f630c886c93eb0cac1198a93001e29c445c89f50d7209743f881af104a21ac0a489fd11b20bbc42085cf0a720bdc42087b30202036c5cb8a09112a1a4c34c81d511e22b0c46889750a1e230c1c98c3188be112a4fac00d046627d2617c3ed029d112e21380f3089530b62e285b705b929c6195800d04662a4c13089f5853a21aa36dc8fb127227d456e839314e1162e36d860684fb09f42c54c2b8f3a2e5c42d49479396251c52d490384c2097429c81b70b4608542028902985323844808a090be2032423d815095270cac54986cc930b003435c82a713093096130825d0a7206dc2794c0f8fde07144114bcd90da175c5e4cab1181e1d425cdc86716c7203c415898913712cde4108a091079214e3f787f310a61fb2570c50b06f12a26119832b06120c3c0b58a93001a19d453a8a8913d12b7e2eb8986957b20ac55cc2b913fd2a4e119800d0cea0cac03e80770026259c4c6830f02d61cb41af8bcd0512096c29b4a898466003419581cd11060c3c5e6816b012527a613085570e6d258e13d8962931f263c4f2c5170a3e233a4c7c7ef0a261fb24c4c2b9173627424b1c29d06bd1d3e28f852111251c662a084f883df06bc0d981ef11060c1a1dac051076905a619a81688ceb0cac09789888a67036c21e43f181b227921f3c0cd15250c6e14a828f153d079e33a81e682930d1c184407f86860c3203cc565157101a6405883500d206543b4807912ce20a44c088430bc62da41448199107606443cc8185137616ac29c88410c360c5c2f9874b0d3a2bdc41b407980d2066441d88350ed22da4420814900d206440cc807900fe2b840db88291016210441d8799151220da03fc06900f220a40cc883b106a1da45b4880b057601fc3fb898f05ea1f5c5e4884116c6271434c88e511e21d142a78ac30be620f430d8bc3108501fe03c882910160aec4208b63062e21040348199107620d43b4818513762da417a87d7038a0b344728745063614e403f85f68637097c14185aa8473122459b407980d21da441a8079032a059a0a2c5b107ca16aa03cc0690ed220d45b48185137601e43fb8199107605144208bf91086186c17a880b063e16ac42185d70afa0f9a0a2c069027e04b4097813d0ed220d45b48185137601e40cc883b032205d42998abd07d6210417a880b179207440a280370e3208e418441458f32012434a883680f308c4186812f027e0c6c130406980d22d0403c8069055a05143b4883512ce01dc0a788df025e0c6e2ab8555157901e60a2806910820ab44148b6310160aec18b8079029a047c1b6832f06021ab447282cd05ea07143eb4079906a01a40a2884110522d8c40582bb062e0324482807900ee1da4156836d1302210c472874505ea0bdc3eb8799063620ec3358c1e8637186c3a7807f891220da03cc6930d56053c08f8301065e2d02034c1450ed220d43fb8069056a01e40a6811f00fe210c52a836d10520cbc420831b05ea1f5c40581bd12c50f9e56f883c80ff2104034814500f2054405384e10fee20ec17a82f710161e645e4831f07ce1d2c34e89c7106d01e6420880b00f2210c3fb831f019201a40a2807f084a20ec1f3874b0d3a0b5417a8bc887cf186c4b9407f9016032418f81c905aa23943a289730c36138441d407990821fdc18f80c900d20ad40a28769106a29541b6882916c60cbc15d89050d261aac180811f029e01e405385b30ab614c42d840699082202c4f488290fee0c6c41a8769184a260442185e306c60cbc03480c9028a0aec48286930d560c0408f814f005a01fc1f883e70b6530961b682b10fae1fdc03489e9105203240a282f710161e645e4898f05aa1a6c34c863711e220dc56688310cd620ec4208c2389122e124f4c769106a259c4f4836c94d3122422149e992ce29a2034c145029a047c3fb8769106a01a44dd836d065e259c4148ae110820bd44058bc912c501a60a28151029a01a4095816b15c220a43fb836d051a0ac43eb884110162f2415d891b0d321a342a782488e4301ec1324145828a202a31dc60704ee180a11fc17f009a044211dc0830e41051e1a1823b061105160a3884108f61da441a8837047e0bdc3cc80db184620ec23481450fee0c7c4cd861b108629546124145847e308c41d8841028e20dc23d814505ee1e641568b4113d220a418b8b370c76186c42149e98ed220d44b380770296237c23a83ed157918ee19781471082051417b879901b61da441a8a55130220a45b18077057624140a58693023e18ea11fc147108227a411f4c2785ee1e6211fc3cb079e126441b82f50fae11ec17b879901b6309c20f835b038a0ab44e3823f0fed309e17b879905ea1f5c60fc837178f2e5c4184a6185ee2eaa3a7c769106a25c4530874f105127a63b48835062e0c7c41487f7055a2d042aa823713d2259a0a3c8410ed220d45b481851376066441d814903221e640a0817508f620dc23480db028e14e45ce86f709aa10142d8828905060c34414831713352e764768901178d051e420883703221e640cc883b08d21da441a8b69030a26ec0a48141028e11ec2d5828905060984186898f1335052630d8bf91085051642081450292307c41a876914aa2e744144c25970a) (ReplayFast.packedGroup 6 0x218243dc92314b11e9e434886b01b607fc08285b90b7607145cb82d110b61a6c3d38637164a219241ac5cf0b9620d4177883c906b173c2e685b905de20d2437c1c50b7216ec06d8b9705a22254447869b0c6e2c9242fc88d172e22c2429c92305a120d60ff8105107220fc41b80db183e0e743d38975166620ec075800708d228ca40ccb9711211c8639088928fcb147c27942e98fca0ba44ba47e5873a143a3d3c39d17551e064f684f48e432e5c45b46818b761a0410a46b98702277232fc4a30cbd19d64af859a8a6f18b435f45098196035c31642db85b60bd442f44c581e6216210cc21904b90b6e16d87e48807211c170440183be2a321ffc1c510f10b6e16d881887fb0e042a0843b063726842f842db90be0b6c1fe430789ce06b216dc85f05de0c1c41a82b907fe1004229889f06360b6c452431b81e60c6c2718a8e836706cc0fa43fd85ee1e9a18dc31b11520ff420185a8805700ac03343f3837a0b521e6c05513ae18aa1e3c1df03d10ef60e7872082d30b040b4431b879a0f1c2ad831b11510d460e2821086370ff4201885f055a16c2183cbeb115d0b8e05c82e085b70ffc2018508856f17ec1af41ef858a03b417041a588f61362057c1c5134e2b0a011c02300ca07bc4074023865600341198a93004602bc1a881cd05c6069213ec15b0219098e4fe886880f301e45f741cd94ea155c13041a586562a4c11980af06a226143d08023079627d40068587034a073419581b704ba0b6c18d41a5868206920e6c867056e21a2057c02307960cac006800704662a4c00780af053a052413083ef0aae0f942c381a512ce06540a8892901cd0696119832b1526003414e825d035e008c13083e507de001c007828b060e2da405a81510236039a057c023065600341198a93034a09f41de80af07e607344c28263025630ba1f9c1a50fb50ef635c87da84fb0694195823315260c34095827c86370a3453a8852834b08cc195800d034a0ef418d830d025629d443443bd834a008c195823315260ef4130431b834a008c195823315260c6c1de826286370a3419781a5036e2a2418d43bd8aae21a2171c32f0d99069619589f50d9a0cbc5cd402393ea0cac006867504662a4c00986cd061e0cbc095802304c6098429b81b7051a0a7453a827b05c6069426287a117360c6e467883f128e208a0d2c02304660cac187812b034a0ef2171c23306560034187812b1526008c130829d04fb26143ed402386562a4c119800d061e04ac4c286cd065e27d413e80230fb60a740a481ef04ba1fcc3f681b70bae18645e44023952608cc006827d0a3e008c16dc32b036e097414e81c5101d008e13e832b0d9a0cbc4fa82330046203c0328867056e1e845b142b793fa2f32011c27d001a19d4009853906562a4c11986cd065e14944fa829d029207bc1a0802312cd0186244850c8047065404a802317de309427c88a3107a208445a887b0f02234c2e285b70b7a0e2c1c383810c32224461486a10cfa1c9c3a88afb1206181c3d7831b00c2231a011c7011272008c41082b7104d008e385869d0e020b6c41e88d3166e175c01142db927223e452d8843056f175c30c8ab084fb003433a80130aaa14e41958a9304660c3c09589850d9a0cbc43487ef053a07bc1a0825d131e233c41f81b709c6208c4c484f284b3071441041f18a3e071c1c5871883d30b8c2dd82da836b23b44ae8b1480cb07c40e2806481671a6447288f10e8a2732032ca8903e207bc1958233152621a4059828d00ca0972059c32b000e08cc54981ef03e22a2443489f50a8221840f4806504ba098c0da8c0103ae09e45c982b70cfa02ac059895d13d60f0c42d4065835e07bc03241f183de07a43ed41a5846609f40f881b504b207bc0f481a50fb509f61958675046607c40f48a9313d20fcc130406180c221ba0f7c32b001a19d4119829d03d22a4c4f481ef04c2052413e496385ee1e4a011c2f70046186453288ba80470ae428f80c902a211ec12e81b704c214e42f88c290e8a1a84393875112962c0438c8c2506de008c2db8c2d15f60b7c3da80b90c0e0574423493b85ee1ed2494c36d14fa259a43cc0db091211a42f8874b0e8a1a744cf8a048e1b24a408643d385ee039a032c32b0cea069412c83d30a16143c298839d00260f9436682330656003433a801307de073454989e90512019446e84e087a72a4c4fa81b7039a0cac00686750466069412c89e90e1a14e443c8309131a24ec4b183d3101d258e0db818f02a203244b18a8710b62184432848916b5258e1cf850e92770fbc24c80130a62184428884b5073d21e640783d313fa0cac430886d1056216c2eb89eb0e16252c34e8745141217c4064847b0912268c0a8470d84660cac1f9c7a104f90f4e615886084fb25ac28541a5865600341198a9313ea098414e8a89034a08cc3d081b704c221a414683d304fa2c4a1e9c7a113fa147c2a08a6f0a6e0cbc2ae886d0b3a175c393893b12ba1c320d2c1cd04662a4c1958261001a0a745448ad3077a069443443bd84662a4c1958261001a19d400986cd10f2258a0d2ca7115120694195823313ea06dc0068a9304c20a741e98ab50a3e15040e68309015e09ec15b8861105602ac0598c330e3227ac1bd885b07e60ef424b806498671504385894b0d3a1d1450480c902a211ec24b8c090be1)))) (q (q (ReplayFast.packedGroup 6 0x27d408b87db10b6019429081c512522182032c11710b622a4437887b10d215ec285894712be08645ae806503e921ee43d89d3128e257c10c806512d621944d184b5148a137c54386110e260f8c24a8581001125ae435861f12d621824d4c7331611045e43789f510de21ec4e9839d1666115c003811707c1268623d84e0931315ec172496b88ce27f2494c3810b7716dc2dd89a8915321bc43685cf105522963da85cf0f31227e070871290f701143ce486f808a212e179879c90132ce43a5477f8976185239bc9a501251a064618317109516e645c8317109116d647984f68b5f04bc2cc45a986a60baa2ccc0110012004c00a435d880a16ba174c41509990b9e008801300121bb2165c39d12b1094e15a842306b504d62bd89c2816702cc16640598af616a2022c05905ea0b2c0228253074204d44da82e884a70164165804505d20b9c021898b096a2604229861108421dfc12942e785ce01640228379166e2a3453080db114a2a3a174c059008a0ba4021835d05de2da21aec2e700b20b2c02285b90b760d7406d846909122c9451286e306260c8418b869d0ed60b441a381490e8629bc30985350462295451984c286bb0bbc55a42e9808a29d2173c059008a0bbc56042cb80b2011417488d30ba60bbc421405980b2011417889f4842f122430f892880b301144048059074204d44da80590fb621bc4304135808a2a2202cc1351312202402c8045020a16e417d82d705ce010c0f584230fb621844338b130f16036c36f8b248087010c023845683d70d6430a8613097e15fc0494135808a1a0202cc04501fe29c2022c13505ea04d44b581050b720bc440481eb03660b2c2bd80ff15c6142c4e180450c260acc1ae8217028a16641898947063e01643fc45998b3221845b0882a8b3321ec44742cb820a25ac09a82f1036616e42db886b10c221a442d85410a3a227a0d9c39d12ea143c22981710202086c00283e0826b25ac22282e9020a16d42dd8ad305de2e9c5b98bc317920b2c4ac857b15c6011c28589c30c22184c4dd8093036607d45ec84bb06c20d941a385b10b56051400780070ed604d4053853914ba039c18b814d0e6e29bc16688e50e8a17dc2448b18859704144b58ad305de2e9c5e482e916e6268445487210e9e2e6c1658b970b310b2e5e1844509f604141898317063e1dac1a3830b1316185449b816d093a115c0238bd90c3e0b2c5f0cb970ff92f263f88bcd11292dce5b9889695a70ba408282fb10da0b942bd898892d725ac17882f513a526264c487da92d72f8460f82ef17862b4c5f7896b179229f42ea88a501b622c260fcbe1020a0bec172857b183d309646e8a62983f2b4c4c4c98910d12fbe4ac8ae3008e0e7c4dd86ca85cb142c172861297d71854097812b07452f8617488c50baa0b6a5e6cb9711712f264d0896a931321ac4c48860973722544c4888a92cb242c4b286b896e71fcc5cb88ba90f716e42dd88b310f62dca454c8a90fdd2a2659b8a8915192dce35c88b296d3231c2e9883a835f06bc0fa4b398d3a246a59bc8b50ba222c233bc6770c9116662da85bb1116166459c4ac191a2174c4204ab5906e174c45a46b988d61ae2544cb97156929d634082ef14ea2a22340c8630ba2219a2ccc0530b6e16ec0e282cd0d021a642cc8ac096272194177883a95a71f6c3f482ef0baa1f5a55ac8910ba22232549ca930fc214543f64a938a42145c4484a8f919e174446042e7896a262c1738454951b1fb42e887e894eb174c53a4a89907a175445f4a7d907e17544604a7194e2230a53ac5d1107129c62e888d094df07240e287d294cb2dcc22942db90860bbc436402385b6008a0e6c2db0399019616d806493d30b6c4f446cb85b61b2a52ac2db16d10ace16d82b280130b6c004401185b60042347c2db0d1d0a7616d829c8e6f0b6c39b401385b6004a1acc2db06b1293e16d8a4e931b0b6c4c6498185b62602519c2db14a9284e16d8a7493770b6c4dd419d85b60672489c2db1225059e16d81668e5b0b6c396496785b6259a049c2db0125237616d88dc91eb23d416642198ed62c44435405985b60bd41788a13000a000c03d821900b22a0a509c2db00461c4c0058b2f025a0c3c4c682370e6a0a9c43e84bb0dba156202cc4bb0c2a18441ab898d02020a9c02c850708b127f62dc85b509120ff210cc581046e086428549f59056174c43349d390561754431480985d221b237fc23106bd1b160b9816f08a9134e404831f11b10b2e16d846d00a6148c189868f01260db404a817509a61bfc37c86390d8a0b2c58389d3051e195a4d0c7d7107e20dc4c4c0db11490fbe03e825d07de2616018815092d721042ea88c292bf21ac18f87f8928f2f443df48af91e213c2174c2e90b9e22bc5f087d6913f11ac44f492986362c92457c2f1115d240e234846b111d22be17482ef0fb522a62c885b90b6e1f9c3f087f108d614743bb889f8d720e0450946978d2e0b3241ac31716711e9e0eb86990c6a0842174c5cb0f4e0ba445a80db114a2342174c8350b9e0ba42e6c2ef106d0ba606d87a70b9a173c44f82e9114b16dc2dd81c50a3e150447a82d085d3230c1748840913f036c3d385910b6e16ec3a781c5172e0b4434c88f109e6150444a48358b9a173c2e588671056218c4308b9705d2216a3d3c5cd0b9620d443388630f4e) (q (ReplayFast.packedGroup 6 0x163a056c3e10722019c05683ba809705643ce885d10ae1db4432886101b611a4435861b0912266c189894712be086418f804b036e0b240f6832f020e21a40e281bb03961f6c4028b8b00ae14e412f8b3d0e69015e24485d70c3611a459185f1173a13ac1c3873f0e8a197437b8921133e015c1fa8429085605fc312862d13f21b4c13b826f0a5d041e0ac879d10ca2184025846910d6186c244899b0592175c06d876d10ae21740e287db0376072c2a08107164617c45ce886309d613bc1c383810e7e1c3c42d892115fa219c17881b283db11a4435861b0912266c16481b7128e08644af8023063e0c4c06d876d10ae21740f68869038a1f6c4028b8b0376072c10585390a7a097c132873500f611bc38980b70e71082e24485d70c3611a43b6885710ba041c59185f1173a218c275838707021cfc3a2865d0dee1d4442d8921133e015c3028607085210ac0bf8179093a114c3168625073a1b4c4fc856b10cd07b606d85410912175c30d84690be22e743a286f70ea2267c1be404b82b221943ce846910d6186c244899b063e0c5c2eb80db0eda215c42e887907be1a8437b875100961f6c1058869100a07b41fa853d0a9a0eac19e8339082b0bc441543ab81b611a424483df0dee05fc50b8694867b24fc19e897d15b107b629c85d70c361db442b86050c0e157429385ad080a13540bf854d153e15b413a88670e7a07b4415420b82b21e74432886b0bae186c2a08878809705643ce80db10ca11a4435848907be1d4437b867d0cba175c30d88790eda215c42e8a9d07560f5c1fa8b970a7a1534174826904e618ec105820d0942012c27689f108861f7c42942e98c5e2a7c36b82e887eb186c2538155175d0f5e2a0886a8757036c234848907be197454e87510bae186c43c876d10ae181430389870aba149c4318b970a9a216c54f856d150a219a02bc46908861354089809d07ae0eac20a80570c861b5a1bec46915b21db442b885d087a16fc3038605094e15a42b08a3d07ea216c26a817f06f928f621e8b270b7e218c3038ab1093a2934433472d8e5a0abc43e4a3b8096044a4e9c429085604a24bec6e30d3a281a49ec38708850f7e4708c2086e70dcc1b7887113ba1e7a1ecc3d907be13e20acc15910d921be0688b5f080d202637286bb07311d5648b890712e5056617c81588e0f008c38946f58e8a252c4cf8b83087518060d381e48bff037c1c5897d08f913f606f838b08fa248c221447d81be2d62203c0d1163d0ed614d8b5482b3056443241818a82147c2f88707177904ce1848133061d05660ac861b10d50566407886110d612242eb82f31056056419c833b0eda217408282b90dc20ed443184a308b6109c0c086f503aa24e4490886f181613f45648866876b0bcc41582b910c221ac2eb86e10f7e056419a88450fb612243aa80230482180419c833b0eda215c42e810513a61c4c00b81c50bfe219c5a3885b08ce14841c0847d101219f4361849d127a114c1c983af076a101c423853d01a22d6a49ec20d04220144587480988ce11f437b81808bff0ae40ef85170bfe1a8438782e1176e2aaa2ffc51709c6071415c88e112ba17fc326475590d61fe44af88090be9180643582f302b22184082880f10561f6c2eb82b90dc2122419c833b0eda215c42e8755094218040e2851f0a8224f42f882950e8a2bcc4a585428eab12242eb876d10ba071428f85410be21d2c3a287490d3a252c37d8a0909f210e40c045ff948e28220acc86110d6186c24485ff10c6128c22d842715be05643a8875510b623b436386fb147917fe43082f3101e21ac24485d70c361f6c415876d10ae217408282b91476127425085ff038a290c470895d120228242f880d101be153435b864d148e114c290839d10b5290e350874101d611522ffc5ff10cd28ee30d85d705721b84244876d10ba28ec3ab87550d521bec3a08a5b0e7a03ac43381dd12ea216c2338a4282d714741c08b9f075d04ce0b58132947b133421d886f080a28f223ec46708f917fe0e282b903be296c28b84e30d421a94470895d0caa28242ff8a470c9900460968c17002129b60ef8a8a948b077c0b44a4382a60602515cb4d05b9193e0e3864e942f027426a49d381c2274a4fec1df070927d606e88ee8303133c0c084cc913f038c44f49d381fa031a29bc53707310566251848902b22b7a457c6df0b7a22ba327c38b09e907ce0f9864e9387072416a48f58b8216f447a496b88460f024b0c4e30a2e2cd2494c0e301c200522ffc5bd0bfe140213fc8e111da25820fbc27f03ed06060508180914b00ec01f844c90f7122c06e8a4290df128c5c345bb87ee2ab22b7c03b007e1b943bc447d8702257447681c509ea152c55184e509ce11f22a5c38112ba23b453689e2874f18ec2b7860282b3109c3a8875511da1b1c1d340bf82b202fa063c12d018d06260c4861480270024009886e8337108c5294189897e024a037c54b00de092208bca170be501960cd81890125011603282f7008a045c177887a822f0bdc02287b305ea29ac3c982ef022e22945d38bc300861ea43d183810a4216ec1898317063e0c843b587950f220d1c4ad8a550c2a05b4347836c822f01141778116914b011417b82ef114922a625d861090f71e642e987ae80cb01940228a2a90df004438d41178f3217543d5406590de) (ReplayFast.packedGroup 6 0x324434876d10ba215c15c8507039206ec0e287f90fb60aa417c82210f3a0394477845d0c16075c235869b10c61a8417082bf0c6e03ac31489950886115423d8491095e290c4f885250011141e06482b905ae0e0443582d30d3618dc49888630a0e170c35c84410f3a124c07187be8a0f21ac06482d30d3223c4013803110d2074427b85210a2a14e42a787db10ce1fe417c880513e6141c5c041d192d20b4a02bc86b10c2032402b87f9101e257c0e8854f03920b542dbc4890d36239431b87450bee16fc17c8b250f390a7e47285bf14f507463ed84c7101e1cb406480570ff200cc0138007184621140e8804b05e60d4c0728beb0b6d07463ed8033004e032441582fb1412038c34d87bf0c6e190202bc02d004e00c4064880f03a220ac4f380e5098e1cb4434879d10560904244800705f6201411081d700ae21444f1886310b606cc0fe876f0112023c5ae857f053e2bf411085ab108a1f6c29c81c50361015e0eb8241100a07fc41582b9008a005c00388690eda217442b86d90dc623e434e873d12fa0b441978313043206ec1de83b50a7207f402b897710d9279e01980270192038c3df89470c821b8c34e89f48c83279c174885b10c60be41df87db07260e74281886683a321a40188033101e131c01380c905e21f6c0e2804b10c6109c22d8a110dc61a74320884505e6203c07281d10e5b296443641d18ede0d4c0e8872c809721a4179879d008a1dbc5cb885b0786108c02581eb10d90cde56f83368dd3090440283bc835712242e785d70946109c2a580f30dd21c1419d833902fe1bbc37389f90d5223b459280d903552bd657a83c692df25bc2f84b5f852a0a3c49f4b5b8a920c8c2fc4b538bb214f42f846d583b61b5255dc3091576184a524c4230b61204e0de82b903be29244e24343868630621fac54f07e916a615d81c9062a0b3212bc237053a098203fc32b14aa08c403f41f7902607dc2d441d18c2615ec43385770c2a1f6c5ad831303a20c4412b87f9037a14e45a9879c83a30c4c29c879d0fb61dbc23b816d15062bf420e81d116a52d6e30985390af6219c2bb86150f3a1f6c3b7830b08ee05b45418afd083a07444af8b5395861c2c34e89c710c12d3e309861111520cbc1a9849d10c62d4c415492b88d224aa36bc4950dad0cde06a8b6684e30cdc17f82710c09164e43d859313952d360618c1696930b4c4a58b478b8a1f9259dc3c9079e156a526c2931499012e2fd804b101d2ce615c86e08c13180c30482690bc115c60ac8045101d07463fc81c10fb505760ae8740805f0744018802f065a052a1fdc1c5042908ee1fd823b0ae116de2db8812966f0404585470d8e1a23ba43ec87d15f92c7e4b8890712092c6e0e58bbe92af12c44ab4b19896a115248fc91f01252c3e5cc84f294c304b43198b2f00220d545304b0b89761152581c5f10b7a1f920d2c1d50c6e2e1c0d28b268a031854309849d0aba1402567c4050b3514060ea88fb08922b3c2804afd812626345fb4ae78afe184c2d583550a722fea2f4c5e9085e248256fc65d11da2b4e06a8bda95832f5c447493d839227aa243c487127920a615c82bb105126f624e89bc94db12ec5364a8b8bba2a2a299c47b0a6527464e88b4f15512afe15d8a24957714d414184c2956b1ca42cf4aad885210f2555cad915fd293628f81c1041915be3e784971195107620e82af1499111622f84450ade2aec565427d82aa09f20d5cba3169206ac3264aa181b625f422f80f30e192a7e15985b290bf217c3f44a8f8d260754382494588ee25122dbc6cf0c2506ae2db81ab05c10c1e24e8704845b08b41834a8d858e089c4d641b9950e0dd427a81b909e12a2e15d8b6f12092a2601186ec950f1204585449b87da126a0f1c00b00061c6a0f0c2dd05be078c0f0899c94eb171427b454b81e6118c251854a943f200c01180110dd9197e50f80d317cd152e32f89ff0a962d4a538c8b3172e207a4fbc9f705a929b622c893708f1298603e86d694b301140254a4d8aae16ca2c5c93911f2178c2c5858884bf011434988e112722c6c12f4a438836155c573482f81d220bc52d4a3d89c6306c4e84a3b94761eaa515c54d09e1220e096830501ce00c44414a21905e2822499c45f0dca0444029804d0b7515a649c88f90ad20774515425f8b9e290a03ac3c900e901e61498078807300e412f487b8ba62882174c45b10f5021e58182e880eb021c03a40798a2e01e235bc3391265097e04b825e86eb0dd435b486f80463072428c5d510a11a561958694857f0afc4374a218a2e29b250fc61b144127f62ea89fc898b175426245cb838a287a200c5cb080122ae28d88aa92d7011455041b1862e06c242cc04510b118ce19586328b7700fc2dd45d180c625aa1c2c5d10709004619580109477186c56f4a1785ea29823a0c0450e811cf6022873c9357170c220499b892215342f84957892a2c2222ec45d11de248c4ab4987843e017c601497d85722962498c45d12ad069624e81a48e7312541ad46f586de0dd427846d791ba053a34ac12d0c660532321c053042518ce24a8497002116b628e83810a822cec38c456d81860c4203cc1c10a8a01e22b5c4e30a2e2afa2a5c931135513ae06c8a3a87eb0e041bec6f50be10b263728abb021d097e00c863284170dd41b784f683db14842a541078506))) (q (ReplayFast.packedGroup 6 0x1dbc0258863036601644c3805b0566019e25b845502ca137a02dc5b10b663004003803504420a1c0fe405990d2036c43384e3008a012c431886b083e1dbc5a883bb0092017c031821d043e0e4c06385b10e2e1d5c2ae850500b203ac16c8455022a127443685d70c19016606d8869021e196c32e88f911c21d04477832f062608644a3895f06122cf45c587348097107c079804b06f62d441dd804907260b22025c427087e2cc436c804903aa1c0c4a74009901e0164432879d10c21cb4234805b10ce002417887db0a2e2b441bd83bf00960de2004c79d10ca2184396805b10d621a402c876f10560bec03385770afe04641598093084617445fe83c306f230041f58005166e002208cc86902322a0c20c83c106f212fc5d88454823312f430a832f06ae05bc10c8b0b098a218a033c0db10d21dbc309861102e60acc2d585b10a72108c57e8845043216dc57b405b90d621a44ac857b0c4e0e7417281d710c62144415405990d2203c02c872d0af6189c172821b05f50166432880f0f3a21a443380590846018c3ed886b10c207143c5848901b611a434c86df1409016602c806705e220ac432880f00921e74434876f10c21cb443580db08d2122402d8863022a03ac49b810f0cb6197447c827f0e820c4c4bd8218822b115422b84bf07721cda063c86b005a1a7431c890511de043c422894712be03ac063870680b711a406d80f313de2e3a02cc865101e01143ce88690ede017c02d87db05f62184396846903d60d6443588630c262e3c213857b0db2219c27185170a0100b6016880e80af02ac044842317d100b6434805710b605543ce82f310560be43ed811b022a00b4064886107c20e4c4358a090a061a6c433863712ea218c2138059083e219422d8a1080b321a402b885b0236046401683c3072230041f4805909c215c20aac86900ae216c016876f020a055407380e50182030c4ba845503ee0c4c10c895f169a2cbc18781730462284c04984230b62183c2c741f780ae216c0aa8869005a041407380c112ea219c271845501ca2184435804501921dbc0fb841f095e12dc1af809304f216c42d9835b0af20a0c144828718021384541856d05d62d440ba8a43108a20a402487f9151628742178b8484f30a8413c827b05d60bea1afc41f032e19ac24b835b072202ac5a841f780ae216c4348155005a041407380c108aa218443580c90ede21943968489097e07dc4228c230bba2bdc3fc88e514261d1457385f717fe024a0fbc05710b621a40aa802d020a039c060897508aa1cb425f80c30ede2bf421181f7075220aa0fbc86902aa00b408280e70182115439684bf10ca218443580c90ede0b5c4be82fb0b6e14e454f415583ee1cb4082805710b600b4434876f083e0d7c07380e501860554189895f0c6613840cb816682ab218c430842708be0414072805710b621a40fb886d01921dbc42e815510560bc43ed8bab038a0de416a81f30d36237431b85330cd50556213845f020a0b5c15c86f11542131417d85ff0132055419c81ff0c790d7e431886900ae216c06488450432218415d841f08be109c57b8abf0d3611ec31b84e113ba05d41bd8a1d00922d420fbc863020a011401680c90eda217442b886b10c2039c22f8427016e0d7c0fb884504320aec5458a250bfe139427388e883ef015c42d8869083e00b407380c30182218c430842701ca03243b7895703ee20ac17d82b9134a30945e7876f062629844af41f785e226240fb435f805a041443480e701860304430845f10d60114064886506be12245c7849d16f61b64371839303aa1a744ac8705120a20ac42283a985e207da1afc72d10c221941af8b8f10d50d7e36c86e311f21a741af8845120a21aa1afc615065e0d4c55e405786be203c415805710ca0e9401680c910d21dbc1d4850710ce0e84294846110c60be443080e701ca03040618459097e12ec15982b910d612244f186e30dbe1a7447888ef05a2242c189821912be06dc29c830f13b61cd2230c51509c60ae402b886501921184430886b0702285422e85eb0e6114a602b872c8a0f015c396886900ae03241d4882b10ca0e943b7857b0a0e0e7c45488610a5212fc15985ab028a21ac29c8a830aaa1fe44af81c90b6e2832294c6dd10d1141e4ac8868875320ac43487db06ee2824433869311f21cb42bd850b074f075c309832f0e7904d6313857b03ae16ac1468a4a80af0324434885700ae0be440787db008a0714290835f10562824349869b0d3224e431b88f106ee219c435811510c20e044988995177a13d443185290a9a16f42e18455026a110424e886d0bda0e9a1bbca090d3223c431a8521038a138c28189c9075213d21afc80f0a4a218202bc3a5005a0ddc430879d10d2203c07380e5172e030c3ed8057062608644af8633148600444ab8b3d16120c3c0b9823105e20d7a02bc8610f3a203c5cb87db005a039c06080e508d60324019886308ba1052019c86907020e943b784550a4a115c25b882b074223bc34f869b11ba024c31b84251342110a016c80f10d2009c019805710ca2d4442d802d00621dbc283831312be08644a380e30f3a21845cb87db0dd22e2c1da8555001204bc36b450790d2009c019805710ca2d4442d88610a0e20ac292c2f10fb62e5c425450787020114435805710ca00cc0138031002e) (q (ReplayFast.packedGroup 6 0x1f2c0258313064e2344401854f091e208412687ed10ce0bbc17b883d0f5e03a4069869b11ca18dc3a285f7116a11a4507404b8f96219c3c181fd056a09c402588d283fb1f2c0fe88d304e3208412687ed038a08f43d788d104c30c8432f423d85ee219a0fec24d10ce131c1a3836d0f06012c0a4830b01222fe43098615014a14d423b89450746003c5ea823d03fa09920a3cb3d0612051c141814505cd093617a8866831326040c4422b80ee01ec4b38b2f0dd9088652a807f046204fc130421f85760c0a10ec5db08fe17c20dfc293037d086e19c85688427178c4a142018bae08044c588d2840317742eb884f068e234a0fec5550aae1dfc17341f78d1e024c03b8b8d123907ce18089250be507ae195807f029d06ce2a0851d09e103be224844701de14da0d5c99b070206e20a6c21912be008c44f832b004605440a6807b025a1c4a0d4c51d0011069e0228453138212ec0ac411781de202200ec0f301b60ae402286d90dc623e40ea869d0c722ae417086e505a2043c086827d04e61e6c00e80990c7a020c1ca8679022d06960de829305a6254412440fd81fa115a0d0c48f0c3e2d6a091c5e3060226b40908123133106761ca89d081f70b8416e815b01f502ee1388021135a0c04302852d035202ec11540b984e2008419a858902d226b430280b9034e277a0c9c91314c5063e41482cc8317150405741738aa209241ee84f8822f080430040b3816623d42e2811682e30a54109416f866a162a0b2c1bd041900b627181df0059055631b8442823715742cf411989c60e0429087811391045630d875482030c7c3aa40c78a360e14513821080cf186c0d5406385820ccc201405b81b2221a027c51b0c8500b62e486a905c100264358009101e0be43ed82f31056013c03180e911ca1d1434c86350d26071402d886d10d21dbc2eb8067108a00b414689cb10ce218408087bf092617dc2a787f91426062c06384df02da05cc185824d0621031e146841f018d040600482f90fb6203c179882b009e018c07486990c6a0714016828d1396219c349805b10da175c033884511ca1d144348193020211ec24b84950bee2a0c2a785750ff10406434800905f21f6c40782f31056013c03180e90d3218d40e2828d1396219c33584e1018f216c2d3852115a900b602d886d0bae002440782f90fb60bcc415804f00c603a447287450d3223c43498869018e1efc0c9802d0ff2153c2fb847b10c219ac42d852107022ef2063c05b10da175c004880f05f21f6c179882b009e018c07488e50e8a1a6c31b82b910d221840e280dd092617dc29c85b3083e216c290838113560742033c93911f2016c436804f0012203c02282f90fb60bcc41588690ede0cd42c4816914b603ac0eb88670a1615742be850f0c1a0674063402d927223e402d886d009e0024407804505f21f6c179882b005a21a40c98067108a0cd42c4816914b603ac0eb88670a161574287860d018f127422a84df083e0e7a033c02306561a54389807b02a2125c24a873513d1018e407802d10d21dbc1898219128e257c01181930d2a1c4c03d81510296125c24a812b15061cd4509855504c1016e027800905f21f6c179882b101e21a43b7805b0d2603a41898219128e257c0258957055e109420e8a511505013e00482f90fb60bcc415880f10d215c402780e90d26016e47c88fb00b6184c1978a5b0e7a219c0eb862680b715742bd887b10cd013e2b8880f005a21a43b783130432251c4af804b031e165c20e8077093204bc0a5404b931a2bf430a803382da0c2a004c79d001200cc432885b10d21dbc430886b101e036c2448b970e5a278c3ed86d90dc61b7c17888f903aa1a74478882b11de281c15c83130432251c4af81b713660aa45c588630096219c1d0890b08a614e425f887c809715ec2ba8b4f150500ce004885b0f3a00b4434876f10c221ac407852505f6012c1cf83a10d3e00cc1898219128e257c46e8023055215d434a8713077a01ec2ab8151092a2a0a019c52510560e0423580db0ede25f434d8637088611ec24987bf0066237422884da8097149441582b9008a0e043ce846b01b621ac263876d10ba012c22e860b12fa218c350865d0d36115c31b80eb0886216438682e1021e124c13e82730132060a025c5251056131c3ce831304322f444af804b10c626d422b8453126e05c418586ff061d012e15c8045070211ac06d876d10ba109c49880f316621b64371804f11f218e455c82e1021a09f41398182801321a4004880f008a107c3ce886101b6012c17887db17560e4c0e2805b00c60e74431845f00ce0b5434981a50d35019e434876f062608644a3895f132e284a031c1c510d2107c3b7886706f21e2c03386991426257c16a405b85e21f6c0e2886b0726036c0228869083e1dbc2d885b30aba14e402c886714a60e740f9886d10c6175c22f842700b612745bd8b8715661bbc2f78bba80b7137c26c88dd08f6251c5014059808a138c28b84ff1585012e4348009101e2184022841f0f3a1dbc41582fb0572012c22f886310d606cc43384e300ce0acc54f85b10a7214c402c8455163212bc4368a830bae155c3fc895f039227143aa869311ca17a453d4059883e019c17d8101000a30045a883bb00c6114426f84d90e720682025c86900120bec415880f10c21e7406d8045083e) (ReplayFast.packedGroup 6 0x114460788a70f0a034406f809b01d21a4c11d869881bf077c27182b9008a22ac1c0811909ea0144380870b11f223ec3418a5b13fa272c0ad82690cb203ea04dc0df0fde077c22884e30572303c02288a70f0a0f4c31a88f10caa272c1a883cd158613d4523887b0486026c350852707b6193402a85eb0c7e1ad42a943d381be1fbc22884e30572303c02288a70f0a1a941e6867b0cfa25745618a47124217ac46a43cd83be0ae402282e114b6056c4e5835104d2026c1e6423b8fde23e452d88fb10f609dc0ef82b9008a0b840ad845109c6303c453878510fe18d447889cb06a22b0c27a8a470136149c1ed89210bc208ea1cbc1df09c60ae402280db12d6281c2818a4b01e603c43498699072e23ec31a86bf17820d44026862e84670e4c1818c31118104ce003800f07a5030e0078233004604ca001c003018504f6001813c83fb000c0fe418980060622110c003044107de00181f683d7000c0f542578006095a03fc00300fd01960018064839b000c0e643e980060fa2280c00314a913fe001868e853b000c14e44fb8006293a274c0031301130e0018a32897b000c50944a7800626ea0b3c00302cd118600189668127000c04941238632048a1f9c39709d10f8e18e83f28283150445b407580060cac1f183ed00f604ac0a0868f07de099446f823100ea024a034c82b0f7601a441f445d894e19c426743d181a60aa619088ee8547299422b40ad893a1832023c57f0696185a021c49301ba0c8400682d30d36239431b87450083283c2fb400d8b82171c501400b8912187c28e83810a82010c2df85c312dd000e151800d0016000c60282f70e361acc02082a907a1010660282f70006010402380ac820f13ec083405789f6015a09ac4fb157500a609a802888b313ec549419b833600a2165c2cb0051114627d89e4883313ec4c744178aea00a2208c9930051100e49a802887fb2f0c01443e98d9600a21f0ca8500510f765dc8028877b2b8c01443b992b200a21d4cac900510e865998028873b2c84014439594ce00a21c8cad500510de6553802886bf2a9401443598c4e00a2188c97500510c0e1ce802885d715f401442e78b0a00a2172c581005107ee27d81fa85bb13ec26142af8a2200a2143c50b0051078e2878028832715ec014408d89f60de2045c4fb0b1d021627d83a080870e04233861f09120ff4457843a80830104151875e80830034001800b0e260a1c046808b010a25340f187870a3e0abc3b9804100861dec0c9845f082e0f0c3b2837b15a1064e0c980430ef60034001800b002a2de43b242b3868e184a157c765011a022c0428b9712990a1e17b875a83c7301417b800d0006002c143877305461d7c0f182a98de62e5c3b2428788320a1a151c00d0006002c17a8712850f011c02083c084ff24544798c0c84b3120455642018c520802126c053150108ae06b8b5884031abc1924193801a000c005871305de1da2014c86705ee00a20a3c54f0c62286448d40e78c26185407386cf0611039e00789450615012e190849304fd00a6014824d0fd900a646887af0096231c410878301ce0c4c1908317063e219c45a87cb109e200c0cc822b0186125c24a82e7143e08dc14e836d04ba259c01488731031030e0a880c303d5039e43382ef028e096443380e71042234402588c7107a23bc4728745116a064c4678a170cd60de40cc836b04021f2c4aa84931221064e45a88d103fe16440c988d30c320a1a0c9c04b118e051c12c886711a21e0c0c982a30696124c5ef8b450f960b9c0cc898284b31ebc41088b5103222d43d78821055209644e342a98096231c45a847b10ce039c46887af0d36239431b8745164e22fc10085f7054614e42a7841f0b660ab440142a3919e07fc3d78821131e09642a08631138d08f64728a3e81cf1ebc41080db116902ee16685e30175012e025823d0f5d012e02588cf01ce187c46842a188220a542d1428b8e921c2458140e7916a219c17a82ef0fda20f4468882101b611a4073847b0096233c12c85411412288c43c41f98c6e283a073c23d0f5e012c46788d10c3e2084150804b11a2039c41087830626219c1908317063e1f2c427880305de008c11581eb02a2058c0ca8a550d1e259c118822105ea07e414585310292161a115c0230f0608aa143c8cf0a820a1a150c92b11690a1e41087ed131e096405942838c5624fc58d853a84f72c6c4f84143941618242ce40e791a222d413d87af10ce039402588cf10421e0c30f892b062e0c7c189884f1006030c0f5807700f6259c59780e68187039409e80c30256050c073868f006229cc1b6413d827a01fa13dc8b50192234413d84890096233c30f85410bf21d2c34e882105e623bc41e427b90420c5c18f8321109e200c3e580e101c62a2213cc341061109c615d8317059907f619689670686247a025c8d1116a2084025884f057609343f681c510ce011445183170bba122416686930d36239447c86630c6e1d142fb854d0a7a0bbc41e82f713b21ebc23480db06662a74555404b90ce0bdc12687ed0096051e44888210f5e2e5c45a404b90ce1e0c02581fd12ce0ca413882a3028d045618f811484e3219c0258783049a08f40fe896714aa2d044018a3311a61ebc41087ed038a234445a861b0bae153c43c41fd8f06022415a8195084628cc5f4404b90ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9444c885d006a0bd43f1403590ba036c1fb850305de20ca017c2f710b900a60978bac803f09f45f840158a82147c0e280b2800b219440f801f02b2213401a88cd064e0d1c3668005002a256c09884ff023e052411888cb116600bc3e484930642037452b817500ca04ec3d6866d11ca25f45894005805e05644268035119a0d1c00f8327000a00a418689450c2900a6465802f0f92207c190825102b2213400f82311166124c01a88cd064e00a446485270fd6295c03287ad01ca02440d180a9014a00dc0db89c70a82147c318403784a2007c0ac884d046e0c9c014803704ca0fac2ac425182b2213400f82310556207c01a88cd031222cc45e8427119600bc3e4832116260bdc15c8be30a5100be0ac884d003e00bc128891d03f909460ac884d003e00d44668327068e1b34597801500f600bc07d8231046e012c128825b0e66297207dc327053a0972025c327030a140427f8b54805f05644268035119a007c19383470d9a2cbc00a8029119222cc29387eb11421df40db881f0a3e00bc12a80fb0f42268c280883b0f5a29c41cb83fc805f007c018824b00f60c9c293822102a200bc03a804a8497092c14e425b803e01ec193815103d6009c095812f012629dc2cc40fb803e0564426802304aa096c186812d025e005452e8984806b207c45980291192219446586190bae2c4c59c87c902b2213400f80350a0e11ec07d88e50e8a304207dc8b310ca207c17b87ad01b603ea01ac035103e22cc01488c910ca0bdc3d680db119618642eb8b1316721f2415c804502b2213400f83270a4e1fac450887706da0cbc230850b012a11ec1af8a07036e070c48e8afb0a7226fa1afc8b3005223244328159109a118404a832f05ee1eb440f8b130572011429387eb1196228443b86930d3223e447881f115f500d600f8159109a00a446488cb0c32207c2eb88b316262ce43e4802310ca0bdc3d680db0572149c3f586b7064e228443b877d02ea0dac280807f044208c4096813f0a72005412e8017036e00d41688a7115821a6c34c851f072e198c31a88f106f22bc45f18a9882b300a446488b30a4e1fac465881f062e05643d68af70d3218d4478835f1582150428f81c513722ef41bd837886bf232c01488c906be3024177883b103e22cc0ac87ad01b60c5c57b85270fd622843be88bd17c6109c557435f9196207c15d85dd0052232429388350fd500a6014815985ee2192014c0290f9222cc29388cb0f5a21940ac83a7109a0d7c40f82ef02ea140418b8ac110760bac55083e1117906ae27589e1019a06aa1d3c01f10ca0ab401487c907d20d7e0ac801f048200a445987ad10ca2cb415685270fd60bbc40f836d1076036c1978a2106bd056600f8241005222cc3d68865165a0ab43e485270fd6207c17780db1076056442683e906da0cbc52d86a111c203ea0acc81f0572149c3f581df008a007c15688cb120a1a4c47c8a5b02d20b8419788cd01e62d0445e85250a01012e00f814b04ae16ba014c81f1166149c3f580290f5a012c4818be316260b5c0aa851702b10556181800f8742003c151404b8096055445980290f5a056645985270fd622843be8a71038a0e5c589404b82aa22cc06e88cb009619f419080290f5a149c3f58ac1038a2b4416a837b0d360de431b8ad31179055645980dd1196124c19085270fd6071416a80430d3613b40aa402991960c84179883b13ea0374022849300520bdc0ac40298d2623e429387eb0052145c169c193074e0d62014c5270fd61a6c31b81c50d3223c431a869311f2232c318853916da149c3f581c505720414450877d07020e2c1e68028854f2864169429b854e0a6c049452d870211042e181b28a1f2fe40c44413864e0d0a1f4c01f065a088403f85570aaa16ba1cec541172902e615d83170bba01144b88b1f0d2e1cfc47c86ab127202e200fc01f103d039e5fc839d01cd0f561ea838d0daa104a1dec3bd094e0fa200fc01f16250e7628084c2803f2004287801f10ca0bdc1ce452981ba124c512439d85721eb446589170d3223c418f832f0a9e149c3f5896111ca1d1434981d505ae22cc53888650a22233419a85d70eaa21344a985fd0f921c1419488bd073a2cbc151452785ea219200fc2b9119620044648527122e1a64478801f1165149e4658801063e0be43f58a290d32239447887451196200418f88c90a9206f428f89cd05ee3022292c57f11522d142bf81450b31143e43282f50a1d0d7e15c835f0f59143e400850f0572149434c88f111961fac4b0852705ee1eb2293c7eb05720d7e55c88bd06be29c44474525922e232a288c1930c25143e4658801063e0ae435088e11229142e3e4846100ee008c0ca832902a207ac49488828a0f0a7427f824f025607aa282c6190db513d618b88e285a718c4169431b89260c6c56940fd860603f2228c5fd0e090f6e230830a87a70c744e1424389d218520b2c29302c908ee19a84c4803f1eb40e4831f0a8221dc45080db0476219434d86990c6e18d434682f516261fac15c851f0fca0a4c0a381a509f22c742e1892702e6120424984370da60134325801e8477271c3d640fb90ca0bd4589881f14121faa06fc2f510d1026e60787ef114e1e14228809b172e0e5a04dc7ef08a2138c60788a70f0a026c50383770d261a6447c863511e2193c1e6409b8fde) (q (ReplayFast.packedGroup 6 0x52c0648031104e1b4407080c10f6a281c34988f9157223142ac88e701520e3c22a455988e6115203ac12f00ea239a125c327049608841b64075804604b403a86d08a97008c132807b165e1b42260c4690912036c43c85c110a6283a0fcc4690912036c0e28541051607e443c44b3863e24aa257c47b164e231224cc1c7152d11d60e480b2882f011450d4171809a05c21e4c2b906a2297c17043c183460d6a1c6c0e301c21b421c2ca3714d9040608088b685fb04c422942df8c3e005214cc56515ba166c130c49d080a0daa12fc27d067d091e2308308841b06141a2836c831b06340cb8004808f068c09884b1008e12cc002418f841a289c1c2417b87920f3c2ac4101806e218202bc18d033e024a01bc81b008a0bdc17782f50f5220dc3f382b90202077c01b869311f223ec17080eb01e622c45da8aa8806f040440d82ef106e0bd43f382f70f5200dc4458085095d00de40d82f70f520bd43f382ef106e282406987c501d2071408082b9006e22e44e285b90ffa07f402b89188273068c015c3bb0782015c015410190360bbc41b82b905ea1f9c17b87a9008a00dc45d810105fa04e434985b9071904e619a85e311f224e40b489ff0b12075c458810b850e157405641018216212440d82ef106e0ae417a87e705ee1ea401b88bb1172186c0e2810104c21ff43e282ad065a105c0fe819500ee1074001836d0e760cbc23a841b029622c4064825f1411042e424881b05de20dc15c82f50fce0bdc3d4803711720714019888b00a6148409c810b06a2063c33d867d01d623e447084550e7a0b340cb832f0642129c13687c4821700dc4248033111622e40eb828703c6157408541399116148402988b1073e03cc0f181d7031d00ce17a82ef05ee05540d182cf000a0d7c239825306b6130423083670065042e17a87e705de20dc0ee81d91036071442482b905ee1ea42c8877510e20e940298521073e042c35086a511c218d4166822b122e2f141fd832100021ff43e2869103fa025414c410b90360bd43f381c510920bbc41b82b905ee1ea40228037117621c408588e1059a08ac48b83210ffa1f1415681fd04da025419785348217148402981dd03b207142eb8849008a1dd433e875107f60a34056874105be0cbc19d84e504da1f1419080e902161a640ba817b0d1a0db427083270d0a1ff4117854f028e04e412340ad81d60b64056845485bf14840298741065e09b43e2832101d2042c34c817511e20db459a83270ff909b6194809106d9063e15c804512920d4201bc81b0ada0bd43f3826d069220dc0c7855d006e064a0c7c26d09d20ad404a82f50fce0bdc3d4856d093216ac29c88b9038a063a136c2ef106e0bd43f3856d0a22184c2ae8036831f01143ba8871065e0d1c1a48849106e20a40c785dd0d26239447c86ab0e8a0ccc16f873d05fe17dc076826d091e11fc246854a8adb22e42dc832100ca1f12257cbb3115629fc458449997f215c4257813b093215b43fe44af97f215c430a861109d2169425745718aea185427482b50ae115d60ac84a7012615c612a85b28adb2fe41208539167615b40ac84a70126095417785b1106e15740c982f511fe1f9a2b6c615162e1844274873b0b4a067c1f683e8896f177448444998aae155439d4425826218521c6c0e9106e0bbc430433183460c0c167849906be0f0451a8bdc859f067c0c6842484f7034c25b41db871a076c26d4183808a0aec167869311f20ccc26489ff15421bc419880998132060a017c02f04f506ae01781aa879b00bc1e64397805e0e5a141c02f0505019e0178066803b00bc00e4569805e2d7a031c02f00c5048e0178122837300bc0dc4553805e23aa0f0c02f03c10cf6017833c807300bc01c4375805e0dd22a8c02f16d50a5e017829686ff00bc1bf454b805e194a2a4c02f17e5150e0178846817f00bc05f433f805e0cfa29bc02f0bcd060e01781828a6b00bc57d4533805e2bca294c02f127d149e01786b08a4b00bc2a1451b805e2bfa1e2c02f0789142e017862289db00bc36444eb805e18ba270c02f13f1020e017808289bf00bc55744dd805e264226dc02f13e11366017862a89af00bc54c44c7805e1c7a261c02f133912e61b4835e896f0a4c0de8b7107c5000e0018b41096b01dc23044b3831a024a258c251095f067c002449986060eea058c3a701620daa24bc131162d12560d185b2805f00bc40b416b82d6170c56244258126129c17585b082872c040a143978a2e0e5a0f0c5d303c100b62e9802c8843174c51e4147837a051a145c541051507ce2ee81f2883f177441a424d8a36093210dc5cf0435106e2ea854a81cf0d1c07343f98a8a24f2109c5cf04250fde2638498871f131c1c743a3898e0e8a002c4df00090fa626e8004874f136c002436b89b200121afc4e10009067e0cf8004830f061c002418d831a001214ec4af0009096e24a800484ab10940024251884200120d1c41f0009066626b8004832f12dc0024159897200120a4c4b3000904ee2588004826312d400240e588360012054c497000902960cb800481230664002406589862fe428040358606078a017c85d00ca1f8c01787a505de0244419802f0f4a01943f1803507f20fdc022889901b6055444e845f170e1bbc34e8a08812322245cb889880cb0bd442e403781d22b1c43d4035805e) (ReplayFast.packedGroup 6 0x1d8c476895d12020fc455b8961040217d205bc61b0bae122423486a10d4e240433186fb16a6266c11f80868157186c2eb85d309120f1c35086a50d46240432a875316a6266c55483710c4102565fc8189056a108c2d985b10a7214c42ae88ff10f609e438b841d0d521bf425d8b0b0c2a03ac055402d90221d8c079842700ce0cdc41387b917f2019440685dd058200b41de408f847e018e0ef85d305c20f1c1618339067614cc2a88ba480c3209440d882305ea1f5403182ef10162d2c0ef82f70f2e2054408876300c2143404a80b7104d0186030808f104d02560ef850d104e0254234845f045a207205bc4e30a32077c2e986a10e1e19f443d856702e212642ae80c115e902ae19783c6811f09e423d8489092607343dc8b2b0112023c04884fa812b14642a084e312ba13c41c38af107e224044768b4b10221d8c1f3862900961abc171861f0bee08b440e80f3084e2b4c01682c10649018e17a87d505ee1e5c177880b104620544088763104a02dc4138155103620741fe845f084e1754079851f017a073423d8119093a05640cc870501261bbc37380950d5223b41f88ad307ce10ec3dc806306f61dac1e18347015609b2025c5f10bb6012a08cc4b1048502f62a0851f084e117c30f80bd0d421b9c46d89b30732170416186bb1746085a05ec48911da257448083e7043a012a05bc82505ee1e5c177880b102a02dc079882305ea1f5428f85cf10221d8c2eb86190a8202f440d845f06361ee40488119093a12ac1d3800508f610142f8873f0e961d1c0ea821b0c7219bc37289330b46027c2dd4119884e175c2a086190636117c079851f0b9e1c141d486e7125e196c380873f07e21d4c57885470be2181c301863b09020cec2b08099019a154a05ec6190bae03cc2e7841b0946118c19c833b0cc216ec22686e70dd624bc480866f0ea617c410e848d028502de17a82f702aa2072030c1df00c20a62010c32f0f2e014c40d846b0a420e041d2882510221d8c16b85cf017a138c0428bb3023220740e382a308ae02dc07583c70d4223b44ae8020817b0cbc3cb881b104a20443b18133017a0a2414282868267014c235852107020e944088763103a0e7c21380f303c62cc40eb80d9019a07a435088ed12ba10ec24881b8817b0b5c197805308d614840ff8381001e0e4c1d980bd012a1b1404940bd8d821b0c47c88ed12ba0fc41088535087e171405e8020814f0bd43ea83ef0f720bdc3cb82ef1016209440d800b10460e945fc850107ea0d84274834d06c6058c1dc819306b20e7c45485b1028a07d41fb80a7026605420b1c0650faa1e5c029880b074a02140b18bb303f6046413c881d036e10741c281f7046a1bf21fac5111682058c13c43f38c36175c233848903820fd21aec61b0bae1b644cf89390e8a1be430285f109aa157429c835c87df206c17b89790f2d0f4e06983d287db03cc0f181d7082d0f960e484f8879f103c2d143a395b2154a162c54305c1056e47c8b93058a006c14a815a845b04c421284b109d105b623b816d0745073602b83a706be05640e6415b91f20ae420b873d02b6138426c86850c4a2c6c11643cb82620e7a1c7c15b098d0b8e2ec85db09b508462e1842b004328ac0dc401b8036008410842c5858a0b8a051c59d0146166a1c6c0f3082d0dfe2998534868b124457742978cd216742cd82690147028c14b422b8a8208aa1a0c1df137223f45f6422b978a147c4ae83410fca13e457885950b8a08aa1a1c469003a2e3a1a0c5410a46187c470895d12022f145788bbd0a7608741bf42a5803a1ae213cc7f90fea0bd43e9827917c21fe417a82ef0fea1fec15287f70fa609e43b08a6f072e1ff2152c0450fee1f4c13c810502aa1ff453787ff084e117c06d80f3141225ac34981d703aa28bc0f1429983be150428f85d70c32100428688fb0e2211ec3928753053109e63ca82f70ff10996213845b09460ea2091c2c10245095e18a81c903a1092e34d86990c6e23c458a412595da11c427684ac82430494090852883d7138c28a840c82472a3409141cd84a2024a0e1c251000906be0eb80eb082d06460d1835e821b1e5c18b87b281ef10b407b84488143133c05084cc8133043404c810e82f7153c23a4163838225844f6824c827f0c5c19084d310aa009c3e8413d8386035c50340fb8ae6167a060c0f301e2136426186bd07e5012e5a98af10be216f4278864f070e154a014c63101d1009e49d88bb0046009c1e583cf00221b4411b807b01f6073c3f98827064e095c0db853104f2210c3c68b97072e0a1c1a181ae804f0c9c0148507009604f401388e7025e07ac03ac07707b5009e011807d029e04b409586d100620fbc013826504620f9405a8092809700a4011832710de064403f809102c6140409f87b5025a04bc118804b0da2239c0e681cf11ae209c3f988d90c3e07e445d4029864e01d403f802907da239c23980c1135212d40a540c180520fb4473825b00ea01fc45d847b004603241c688270f6a11a42c6884305720114442817b09fa0bd45a087f3065e11840e2809507be1a8429a402980ea01fc45d88d900460c9c060891d08c2152c186824f0296209c1c687b5049600a4473424b864e2474230854b054a1fcc15688d70152038630f81f8818301d403f8023064e06dc125832f08c20d141a080771086))) (q (ReplayFast.packedGroup 6 0xa4630f8823001205bc17b80df01360b5c3c282890f620d0c390828d82aa2302144c0df0fdd033e21580cf087909e625483a8835f06bc13c405b80b609e2008c01104f101d603a827880c3018413c4095812a09e2013c02704f1090612088068007000c13c40e78482039a061c0c304f10a1614d827883fb07f413c4221844209e2135c41304f109861208b3a80ff01fc13c425d876a09e212bc24112bd008e011827884a72d0413c424f923a09e2121c73504f108fe27f8278846f0d3c13c407780ee09e211ac24f04f108ce11b8278846309042ad407b80f609e203ec07d04f108b62aa82788437155c13c41cf839e09e2108c2ab04f1081e196827884070cac13c4201809a0a420fdc28905b9010e2a7804283ef1c2c37180dd154507d6118827883d309d413b873c82bb057c0ae41c784ba09e20dcc5df160904fe09f886c83671e4407987c6835f13fc59f401b83be21ec0e287170d3a1aa43418a0900360f320d5c0831619067e1498b7c8333170c218842b085200bc0e8416b87f223cc2d44169862a09fa0abc1a30971043e0d182ce81570aec12b409f8b4609ac2cd407387262d0a02dc2ad064e0db2027c25b009d0096007816902ae027c02d8203140e1a64478869b0c6e198c0b48157020a081c0ee803d0a3e05bc2348ad90226043c2438373160e2a740be80ed0a3613842a184e50c8e0e2c27b80250a7e01ca02dc16902ae080c04f805b140d027e06d851f02dd016e0b4851f02de148447287450d2624e447c81ff03be016c0228157013e081c0eb82870aba078c1c980ab033205ac3a7889505d6175c02b80ad01b21d043b5832f033e169c136836d0f860c4c1938493026609e20cfc00506be063414e84a704da126c2d941999272075408282d702aa08cc46181a30066175c16780050ed6127419a860c82df00dc45b405b82d2055c04f820303be22ec06d8a070d26075402d851f0a42235c44b81a306620b3c00283071189016e34d86370ce6198c04f88bb110a055c082820703be077416b81ff08d213245838a9d0226043c462865709ba055444b805b0706132c1d8416b8a4222320b4c51f0011055e0ab851f021500464d18219029a008c12d80a900221c4a0abc59100120bdc3d9800f008a027c0eb81df05ee1ed410182d703fe175c143855d05d6078c01b852107261e8c0aa87ab02ae068c02b8033000a1dac24e833504e21d343064157884e175c30d84a308b62aca0a1cba9000904ce2eb854f0bed01d6193809104b604bc03a814e823318a417141118276046204fc5210a3e077c10381d705ae027c1ac81e3006a003c45b8393118229f4055810b8f62033617b8008815703cc06d845f0591027e1ac889280cf0c0c18881af03c5018e34e8af6809f15bc395402d891217c2010c5cf067614cc2a18ba0801f00b40538827101e008440d80ab0f2e11ac41288110ec60bd417787d51016014c06688f903aa042c099840500ce197433e86c307660e4c007881d0e0a055c5d9849d10460b3c002400f80a611ac007845703be03ac0278063013e0442033c52108d60e04476895d07e2019a099c0530a4211ac1c08b29076e1b0c476895d07e20842085c0530a4211ac1c088110ec611ec24884930f7202441af8405076e1b0c476895d07e2084444d81b8819b014c290846b070220443b186c1019a0edc23d8493080a1ee4048835e81b3173c47c8939148a16240b481d702150336290846b07021b64380805b00cf084421d4021903602ac3cb846b014e209c41285d7101e20443b1861b05ea122400587d510460bbc1f7852107e6202c3dc82790b9e00840338b41055a20740ba819503fa203419a816f06ba196c380873f0355029e05380ab0f2d029e407802d014e033440e802d101e04cc4118131103611ac30a84e9033e02c4002847b080a209417e83930a3a0e042a0816a819b206c016880f0266208c0a1880b05ea1f5441284650ec6002c06686a102ad03361c0842711da2574498843b150e06cc06c80cd09220dd20abc3810a3a1754079842710221d8c0298b3101b2033406a87b90122066436c86e30dbe075431c865111e2112408883b70366055c20785c5058906661c08427087611ec24881b90e021c240ea867308920edc24e840507d105c62448b9882870bbc4074133815600b409980a7101d04ce09987d505ea203a099c02d074a050c099880e82c70ab413c414383260ee41e5861082670bbc405802d074a1e5c0428bb305fa2072078c28d05260db4060c32704f102f616c81710932130a05bc5d70e8a1ca43a985f10b36180c23d826081570bdc40740a1893a023e23d83a680c312f44f4402d901e2054030802d011e209c5fc8119039a056409d82530125023e0d1882505de202c17a87d505ee17ec047802b07262aa438b88fb0d5229143b580950e02258413c409583460ab424a85b10a62104c045408f8bf6068c40d82ef10160bdc3cb82f502aa00cc167881d101a00141608335137900b640a806110362094177880b05ea1f5417b87970b2220443b18469091200b440e81550ba6025441385d70c36023c07580f108aa115c24e839315521c3c38a871112021bec3a98b531336028431d8086811f186c2eb81df0ba611a4408876301560ce419a833b016e07bc17085c7058602f432e808e817b145c24484691022) (q (ReplayFast.packedGroup 6 0x23404487f115ca019414e816f012a0dac06d80750ed502b600181a3006601440b1810f0286044202cc03300a2058c0018495001e068c2d8855d0a72039405f839300b101d623d84b680cb02ac190876b02721eda001c03300a2058c177800f01ca0184023801b0b2205bc03280d90fe61f5c3f0838108d603fc2eb81070f6e02441038253065e02b4055876b000607f403a80a904aa2b9411685b2815b011430588590d421d44075873d015a115c0eb855d010a0a1a083c0db09260c84221892312f9036603280610066003c2c8805102de036c0b182ef008a006c5cb81c5112e20c45038693020e23e449c85d701b21dac060826b00ae0db419784610e7a1d0412a8a4101590196030800f0b2201440b780db05de0114072839f10be11140328b97038a20c401f80f303c6075c4b540658fae05143f040338b22002403280e50066055c05f80ff0119055e019800f05de01840ab8189106200fc01b418985de019442081570066003c0e48061049a19f4470800f0572018401b80db05a1055e07280650fe100ce032800f0b2205bc019810781ca01843f88b97112900ce2c8816f001e0bbc03280e500c2011c00d8155006621043b588d91186090411d406581ca0184023801b0b220194007831f03920024177816f01b6271c34d8637020e03e444b8155095e0442083c065001e0c7c03080e503921644004816f138e23943a2869303aa0bbc2eb854f01f204cc4a9847b0222041c3f088310f860364048876b074e0d7c0cb8255094e04e6230826c82231644004810f0321041e18f80f912e622344188451098901960728065001d03962c882f5001101962c8829b008e0bec0e4831f00c2006c2c8811102de036c4e3869911ca23c43a280e50346063425384950b6214e4130853106b608c404581070322055c1f58089048e05d404883c30ed620a402485dd096e27dc4a9842f0fa21edc03287ba8223011c17d8061011a02fc01b81c9063e271c34c88f101cb25840f587e0817f011c00d813880c3011c3d48591008e002400782f50f6604440b180bf062602ac190876b0f220834048825300ea000c23080a900ee004c1198060817f164402380090222058c3d9800f05ea1e4c1778799038a03a4349869911ca23e435588f10e8a031c0c487910122094c197882f0e7a1d040eb802507ba02fc3188bbd08f60e040c887a2817f0cbc2c8801b008e1ed4004800f05de1e6415c87b30bae1e7c29c85b304aa039423080130ed611bc05f4189808e1ecc2c8801b0f6a002400782ef0f320bd43c980e911ca1d140e2869911e2031c34d86370d3a04440b182b90bae1e7c3ac849301ba254c29c853d092a1e8c1c0852103ee06642204111808e1ecc2c8801b0f6a002400782f50f260bbc3cc85d7063e28a447287450a9e04444a980910f21044602387b30b22006c3da8009001e0c7c177879905ea1e4c51488e50e8a1a6447881bd0a9e04cc23d819115221e8a07cc54f0702036c0e480f90d72171c2e185b5180d03e60e4854f0dc61b7c34e88f114ea301a073c0db0305031e2a6838709221f6427b40ab862e003a032c3350bc61082028c5910011011e2c880cc8037164400d8008805f1d743f480f90f25006e053803705ee019401782b509d2129c30a81590a1e0ac40b181930aba01441b380e7018e1dac18a801b0fd22dfc3c9402f80a200bc4878037014e2fe405582f7005e014417782f50fae1d743c980470fd203e61a187f0805f01945fc802f05ee0bbc01b80ab01f2029a063c0a705de17ec2c880c681f3064c2ae80510bf6164400d80c785462102055c1cd02220f0200dc517007e1d6400d402f83fe01441778831005e01940c9805105de20c40ef855d111a02ac352865510f502ae17b87a3071a029a032c61309d20d342538a4900a2243c028896d0c2613a41a684a7149220c40ff8065005e066a032c0a712da014441882f70f461dc42c881d102dd014605383a500ca0e7c0c483b90a4207142fd859105ee0a9415c81df115600ec05587ab13fa06740c780c701f21c5c13480510d3a0cfc2d481aa815701940c4859101550a9617b82ef00ca06242c8879901572e5c0b7406585ea0bbc17b803700ca1f5c5cb879880cb0bdc01b838105ea0e940178363094e058c1b384bf01ce185c3b5819309c6116403280db0155062617a8189047b0bbc3eb41898fd2258c2c8875d02de05162328427054900be17b80a7005e1d643c981450f460b2c28b8bf90312006c2118a40828b00bc3c980a7006e14841c0806503260e540a282b3115214e4009876b177a08b447989d480cb0e9403287b2805f029c01b80db047a2e5c15584e30a2a00bc07f42ab83260e540a282b311522b943b58497045a308c3f8423d806e036c0238a09007e1a4c47c82d2808f036c15c87e1008e1fc4234848917f206241558a25084623bc2df823d0b6500fe06d8503007e07460e28396805f036c15c8b9708d60e043ae87dd05560afc47781d10d36092c31b853d0a9a096401740658f2629ac3d1837703d6037438587910d3a0194138876a828b064c0a2419b8772066c1cf42ab86420c5c3db80650ed50a8e00482ef00120bd4421800902de0a8c61387d7038a04145cb89c710621a6c34c8637171e20e40aa878b0846143a151c313064201a2148c61f052220fc14dc2ef0011) (ReplayFast.packedGroup 6 0x241c099403d92721aac15d8317008a02ec482403b807600f420b87668273080c01b41318262005a09bc0d307c504d60e084e7044e0b1c57881ad040a0912094c151006d048628f87b0804b0ae401280db01e6117c4b5820912810456001874e809f013c01b4113863e28a2088c8b90fe2230c3d9884101b606f43828b77140d043e00187b10f261ea428f8060821b12442a685f681ff22c4079883681cb0354069881a81b3052449640bf89ca14fc27940b985fe2f2c1128120801b036c22f8427001a2892027c137009d02b64128b890fe1023641588ab10b5012e0468840808f07140538a0901a2122428f85410c3e011410e8b530096154c380870b0d06011a053c5410c3e1a6447288f10e8a05c43f240a385122fd43f840958012002c42d4091839e0972046c5cb0fe1022e30c808980060a22021c1c9008501fe4d1803680eb057c0514017802e0bd44364017802e000c46b851f0fe5005e00b88ba80df081c01b401791b2005c3da806f104e04fc00188d7002a0bdc131406f85f21fca00bc01700ea236200bc8d910da0bd416d8827027e25f434c88f10d3618dc037803710da024406d81050006235c16b87f30a8226e40e28acd054e225c23d8155118a005c1d340758006209c09f8291125501be43688270006235c46c854100c2071417a87f280cb05fc5b2811280c30c8424980dd054d016e14981bd00dd0166048803680a707a42ce826704d21cf2023c1c5057223e427381d90e7a06b4137815a808317943c74037806e0bdc3df4037806e0bbc3df40378f8a00dc3db80030f9a147c02387bb008217ec3c887c1001e036c3a18b9714121f0c349869b0d32055447c81d50cc618dc47887c715721c1429d842708be2de413e8124808f010405387bb008200dc17d80470f9e1eec15c80370f6e000c3e687bd0315014600182910471011e00187cd006e1edc28c8347026a0da406087cf01e2204a020c7d10f7e0bbc3dd8041001e000c3e680370f6e0d043e740418f7e0bbc00787c50f9e1e4402087c30fa200dc3db80030f9a18640fc80030f9a18643c880db008a1eec01b87b702aa06cc3a1896b0a3e28242a081d711ca0a1c2ae80b6808300dc5cb87b6806f0bd43df4033893e2e1c22481530b7500ae27987e5004f14743f0401b838a08aa00bc49d00272a3c4be40038b220024015800f05ea0bbc0018047003616440b7803300a2004c3c88b9716f200fc3e181550f8d004e023800f0b2205bc001801308d2036c00d82ef005600cc028804100b2016c503869b0c6e0dcc3318a9d0d2623e401b804505ea005c029854f004d014e00185910036011c177800f005605bc01980510026036c020805900b6281c26480528047186c25940178652058c011820d044206bc19784610a6a093c00b81d280b70ca40db81bd049e058c230822106d901662c8816f0006004c007801b008e0bbc015803300a22de429c802700a703fc46140278b2205bc001801308d2003c06d801b008e0bbc015803300a200dc2448027063e28a414f8a24804f000c2c8816f0026003c020801b0056009c2eb861b07fd004e020800f0b2205bc01582f505de000c023801b0f6a1ecc2eb84890c36014c18f80590f46018429c822d043617c4009873f0e8a04bc49c894b00fe2b0c02d8155065e28ea030c163065208842d9805b0846118202cc047001e1ecc029831f00b2000c00d87b50c3616440b784890bae0104015804508ce0e040f6875106fa14e40b18329044216ac51c805a80b3003c02382f514d5014e001801b008e1ed43d9861b0b2205bc24482ef001e00cc01b82f514d61a5a020c5910036011c00182ef001e00ac0b7803300a200dc3b580410f6a1d643cf87b30912186c05c81bd021a1a5a020c76b0b22006c023800305de003c015816f0066014401b804501b611a4029897d0d261a6c47c86ab0cc618dc4e789d906662a7456c837309c213ac333853700820cd42c4830101da04a2020c00308d2036c4be869b0c6e2b64022869311f20ccc47287450d56006c46c848916c201044e98345043e14ac45640538ed6006c05588d9001e1dac055801b05de011c001859102de00cc01b8051066a304c07f868080a31e6442180690f760ca43b588410c3608e201bc2b9105228c403440338b2205bc00782ef0006011c00d8033006e0ae400d800305de003c2c8816f008e00cc0288037908600dc42040518006006c02382ef001e16440b7803302fa11a45e9802b05ea01441908337006e28744628053112e00fc0aa40518b2205bc001801b008e0bbc007803308d21e2407f88c3003a0ba201bc61b064224aa019c7b50f321ecc15c85d70c361b82015c03705ea1fc417a802b0fc20e040238793001e036c001846d05de1f5c15c801b0fe603e42eb861b1256041c534816316460c4c05587b70dc614e43b5869d04420b4402d81b7049e1182015c2f505de1f5c0078003008e1644019842300560554017816e80670bd400782ef0fae0ae43ae87dd008e006c3f980030b2205bc01780ff0bae186c2448115167202e43db81fd0ed500ae00782f505de1f5c15c875d0fba011c00d87f300061644015808d01fe05bc30d8115091202e40b1876b0b6616c4135822d0115000e00d859100c20394019800f00a2058c00181a3092a16c429c822d043602b405f808b00b2)))) (q (q (ReplayFast.packedGroup 6 0x1e43583a5002200143ce80010fb6203c0e280090a3e029c00389b90e021c2c47c805d8d06019a003c00900021f6c40781c500220524244828b0c6e00143ce805d000e01cc2df801706f610ec22d886306060bcc1d04017801200043ed880f038a150403985bd0fca252c39485d90b7e005c008814909120a2c363851f008a1db41e183bf080a0e4c181859b0b46027c4318573052a116c2238723094a13aa039c00900021f6c40781c500220524244828b0d8e150428f804510ae1db401681810e8a1d1c1bd8387129619bc1e183bf0fca14ec20283930606170c2d1809f10c60a5424f845b088d005e0048541002212240a480010fb6203c0e2851f0bae00b40c0873f0e960dec132868306f2218a008c0050f3a00043ed880f0012147c435801113721c0438588f90d3a1a0c00b83a500cf0bcc407876d10560ae423e8168802f21ac00087db0012203c00889b90e161a742a080050f3a07143b682f304e220ac5b1808d05320e3c2e54011800a1e7400087db0012147c4358541101e0714030807f0eda0bcc4158017002203a431886930d3211ec248848111f2075447883a700ce1f9438c81f1093a218c1ba843701ed004603f8001101e0c4c12b8011000e0174071807b0742047401b83030189005e15c851f10d615040e2806100fe011442d89eb0e021c2c4a588f90d3a1a0c3a28a09059a03240a683c908f602a40ce81d71506005c2eb89fa802f064c00b82af02620e7a002c00907ae21ac00087db0012203c5cb80db020a071428f804510ae1db417d807307160e1c0028863084e117c01e8bc505a20b5448285c10b8a0af43ef825704321f9434387010e12252c0ea86370e522c9c12c85ef0aa6158c114852f0abe1584077816f093a066201ec45f172e036c0e2851f008a1a4c34d869903aa18dc478825915861f94292811706e90016039837b0002203c3ed8b9710b6002406d81c50a3e001456187e5060617141df81e305a201243d34005820a000417d87db0012147c40781c500c203845cb885b01b60114380870b12961a743a282d105aa17041898257043200f430c85f108f60012039c10500020bec3ed80090a3e203c0e2806101c22e5c42d80db008a2b445de845f0e021c2c38488630d3a18dc16882d50b82171c18982570432110423d85ef000900f6098816f0331001649c8237016204c436d84028003203c00488570eda00f442d83810352105417c879d01b611ac0a2886310d61504125897d043200040da86a0800301f406d838108d615041258a07037625f418982b908fa041c005814505ae07fc0228001162a01cc37186df133e18e432883af135e101404281e9016e04c422a8005126e052a042c4c30e8209f404c400188d6036c384894b0ce618dc3948443080e17bc316800100a61afc33c81e50736105c4d784c280fb15040058085121625940c387010b7e1412039c39312160e6c35d81e30c4a075c0f7405f8a8a07241258a06807b105417c880f057200244358541007a12240a4805f10ae1db43ce80db08d20d0c58f8b9d09fa218c350870f0cba1bdc4bf807300fa1d04075831080fb036c244854108d22e7437b897f0e4e197435084c103760ae427e8b1f008a09f419f826904ee014c13985a109de07bc2048119164501ce28984e303c2159c12f405f90d600f4004861d101e011442b876d091215042eb85f105f21cfc3a587450e8e1d243ce88f912721a744cf894b0cde1bec06d846912562c7c502845d15b225fc591848707ce095c27782831416014c14b8604807b00f420a401184ae004201ec2d710d6203c00488570eda01f4039805f108a086404883350c320e7439f874b0d3a00f2048c80f05ae01f4039805f04322114004886b0a82000c3b682f90f3a036c4be818302c61a4c431847b11f2019c098819f0162064400b4073801221ac2a0880f008a03745e882a909260be434988e50f3a23e447d8745001a2e544a98863026216f40338187002e144c039407d901e0ae4004886b008a072412b89c504fe1a4c47c81d500ce218c17c879d02ce0fb202fc13900be0c2c18782810122090c03e80a90296053a048c19d08f2036415b813a80bf04e4095812d025e0a14061871300be01ec0488093014a094405a419f802e07ec0cc41878262114a0b3c30317ca0e4c181844b10c502c61d380b1030e024a0a5c0a502cd00de0a58036829f053c01b4187830e00da052c0a5006d02a60548036833b096c01b4185830a00da03bc077006d01ee03d803681c7038c01b4195832a00da0cdc329006d01f603e8036825f04bc01b412b825600da096c12d006d005e30880168333185400b41978c26005a0acc159002d064e17280168323160c00b418f86aa005a0c6c357002d062e1a6801683130d2c00b417f897e005a0bec2e7002d05ee1a3801682e30d2400b416f86a6005a05cc319017102de30c80b682d307141e640ef914a03ba00dc0e10035048e18c8122824b2bac092409995960262008c011128d058e18b84b6828f0c7c0a3401d88be00720a6c14d128d057e15d841e82b70aec0b440258baa009202dc31d00b5055e1b781da807f2e5c01f41538a3e067a06fc31f02f5026e06f809a82a31c8414440f78baa03da0a4c0030521050e0018784827704ec00b413f80061ec2099c00310fd02ee0e4831f141a) (q (ReplayFast.packedGroup 6 0x5c08283d10d3218d434688f100821f9c051849300c2003401381550fd101062a781c9063a02bc020810104f6147c0df805b0e32051c05f848502ad01060828003092600ac006828d02a1005e2a781c9002e0002012c00f0026000401288b9012a004c06e87890fe2000416b8a091722041401f8b9700ae22543b581551186109c22f84de804b0004012823d001e0c8400181c50082039416a869b0c6e013441f88b70092124c59388c0809b00ac2e640418006013c01ec10b0057071428f854100c1009600783210006000401287e70eee124c06e82f70f2600340b187e900ce1daa012c2d7001e0c84001800101d21a6c31b8025020a00ac0a888b70136055456988c080570b5c19080e90d2623e401d869911e20714022851f0a822fd451686f50a760f6402b84850ed613b44ec833309c215a40268ae8804b000c085800f038a00042a0801785ee043a009c013000208f400980010b9a003c00b80130082000404a81050006072418f854f138e1a6447288f10e8a082c4b080c700320bbc3b3883f02aa07c401e40198a9e07240a8808f0b8a00aa00bc00f002601040008019004a01cc042851f002d0216000879305da1f5a039c001009f1ea41768836804b00043d982ed108100660018001027e0bb441f40178526153c18f81c900f62ba403a88f5021a1a2c1248245012e006411180710c92275c02a816b016a1daa009c00f057201040e4800100b2000c00b80130fe222e404688d501b60a4c5048a4b0d32075c478866f009d004e007801700060ae402081c9063e153c48b86990c6a23c4337808f074a004c3f38101015e147c14981bf07ca08041c883d50235004e020854f03920ae448b869911e2082c34988f9063e041400182d7004a028c0aa87e9002627fc24e832f0331009606d82b9122e1a64478869b0c6e1a4c47c854f063e041400181c905ae02bc0aa807311820094213845f002602fc0ae812480e7036c15c89170d3223c431a869b0cc61a4c47c854f063e072428f8a4d037e01cc1f28af10402077421b8084811f153c0e489170d3223c41058635004e054404787e716ea222a047c1c9122e1a64478854f063e01cc1ec80bf07ca18d406d80f909020e2c3f0850b040219140d240178082000400b808185ee1eca00bc003001e0ae40e4831f0a9e023c1d2809f0f261e7c09f87a91452048400b8293169600a403a869909022ba41c5872911e2149458e8080811f153c007831f0006000401382f705721e4c3d487a3070200a2020c001011e010404ac2ef108101060008041011e1734007809501b60414037805900060bbc41f87d70ece20b40548541038a147c3b5882904e206c418b8491005202bc1c58155007b00f441c409585de2f1c3eb408f85ae0104082800100de0164007804501521dac001808f0fe222e401f8bcd01b6225450481550d261a6c46188f90cc603cc22f833313b20262047c00f00020164037810505ae02a43b58317011e0a240a18151116e00fc073828c811f000402c806f01521dac0078541013a04c404a8317004e02dc3f3808f002d02de06d808f02c502762a0800f0002016403780a90ed60c5c05b87e71162147c00b809d08f60cbc1b6823f02b20e9a05bc541062e0ae402280db15ee02940b186930d361a643f488750ef2120424888f90cc623c40e2851f0052276419981f115e214ec21b809901da154a052c04501b61114073409d9572131435087e711c203a2031c541062e005427a87e700c61d2a020c00100820bdc1778798808300040378059001e011415c809f0f2629ac3d98759027e1ea428f854101521dac05585dd04e201ec5168029015e1a4c34c810d08f6120421b837b07020e2c21981d50c6a1e8c020852706f20e9c04e87aa813f0bdc000409d893a03da03fc13900fd024e05281c2810318fc38e80550102027407d408d8a3e2352027c5450a3e2b0c027835f074e1014098859f0aba027a027c04f03260a1a03fc07f011a024a013c115004e0a22024c13100910256258809480cf04c403340578182029c02b80a8816b05ec0cd8308816306540c2807f012500ce0958032815305ec0cc836d02b208fa02bc17d00ad029e0bd8196803b036c00e409f95c20aba04ac05d0331007600e8b2681230f6c0958092811b0634046407f831e01fa046c13902560c2a03fc1f5061101f619a8123071202e203ac8e500e901ee3a587450d3a01d64a58a7880e70724516406782f6066202ec18b0312024a024c1710331011e03b814e806b127407584108067053c11a830c805307144d38bbc802f071401440118aca1cfc3a388fb127219bc2b38add00ea2ac2000c00110c1001e33a84f8800b0524495400190d6001400880010fb6203c16f8008800b00043ed880f0012001c00289b910d5001600380050f3a019c1d280010fb6002428f87010e1623e434e805c800f019c00380050f3a0c4c00880010fb6203c0e2800910d6095c10c814909120a2c31b8017030216fc21d845b10c60c0c07e81a701861c4a00bc80f00ce00143ce886b162200440a4825700021f6c004837b002e012401982f3105500ce1c3838b038a122414586fb0d8e029c2a083a50a3e011442b876d1412011c21a84390e7e1d2c3a2874711f21a0c4a5866f00a60d4410a853b03ae0a5401a803310c5019e008809510d5) (ReplayFast.packedGroup 6 0x4014803500060bd400782ef0fae00ac41f40358052124c16b803503fe000c007803d005600fc0a18151006f00741464035800a00a42eb8089001e186459c4029800202543d9882516ae000c04682d701aa282434988f900761a64478869b0cc600fc0e28b9703fe00140218881112a01240aa84831186149422f8ab915f214ca011c2ef004d007e00285530c4a06e456b82950a65006614a83ce802f001404f8b570bae186c00b80890fba1d743f387930a82003c016846901b6011439f874b0e8e13045918217127218e433781cb037613bc1c384290856007c0328553020606e41348ad6801311a4244861b0bae0eac1ef865d0dee1d4400f8086800f003c0028009000e008c0078001001200a45e680808013002400280070a8a003c5ab85d70c320c7c4db874b0d3a00d401b80190fce0bc441b40378fc20bc4418403583922832014c009112900660e4831f0b59002600c80070a8a001400485d70c320c8c332874b0e8a1d1c341894b0cde00a401a81c10526147c500815309f210142ae837b041e0a1a01ac007000a002430c85d700020bd401a4029800a175c003801906461864332874512963034007400980320e940008b5705ee1ecc007878911020bbc0698841000e15140e0831d052600dc345824900da0914035805b0d5a147c0028a290572292c47a80290d261a640ee81d911f218d44788927163a002411786870d121a144eb862901060f14299805501ea049c0bb815d02c100de4728b488033001400080070032175c30c82f5006a01840074035801e072418f86650fce1d2c4b180db1775008e30c80608033000400c8059104a22e400082f500460bdc1778155022202840244023800e1fc414980010a8a0bbc02540199172006400380051722003c0e480450c3a151423480db004600dc03c8ad106de0e1c01a82d10b8217143f287010e161c244a589390c7218dc394801f153a2b2c56c8a0b02a500de0078b910032008c00082ef006d008e06d846903920014003861d0a8a0b5c503805f0d261a6c34c836f11f224e4331863711e219bc01d8022806b07242a2869b0d3218dc31a88f10cde2b640b28af102a6149413a81e6805f11a4568838b008a0ae45048a4b0d261a6c34c81dd03b223e4331863711e2015c0bc84d680472b64279806500a614942de85488033001c28f8b56801b24e447c8213006a1622004c07d0009001e002800f000e010c2a785d70112033409f813711ca1d144a98100800f040400780430112002402082ef000a00240038059000607fc013811301761a4c34c847b03aa23c417b813f003205541d383071181001e002800900460bdc09f4005801e01340178321000e0004006803905be001c017804d001a0c84002810080730c8424782ef0112150460a874b0d3a0f4401bc2f50fad00be017804d0072000400680370c3e057c028405d8c3e150428f81c50e4a1cbc39388f90d3a013c01d848d003500de01c8001006e01463b5807300e100de003804d001a0144080402f807200040038105009a003404485410c3e00dc02e876b00e600e400082ef00de003400b87d706da066411f817f005e1f9a02ec04d001a187c00082f500c500de037832f02f605c402e83650ed620a403b831709ea07cc3a5811f0d3a26c401b404f920225745874007801e019c0268001001a027c3ac813f02920bbc2a0815f0f321dac027817b014e06642ae800709121ea2003c49d0292005418985410a3e07140ff828b0df601d43d1840b0b36001c26884cd0e5e05d41d6868301e20fea03ac15502da0c2a027c1c503be172c027873d071e105a039c06f016101c60bd806f06da084403f406780020bdc17a879280af2a742438ad90a36130c3cd853a809f138c35086a512ba18d432a85930fc901263f887b30f12210401f801d00910136000800d001e2d5c0ff88b9012a0bdc17787b3172e00fc5bc88950093055446140438006235201cc00d001e013401c809f009e147c1498545063a072403d807503421a2c3c488810f66016c12483d300da1a6c34c863711e222e45788b1d08d2012201cc04d001e07240218001001a027c01c876b02f6029c0cc82ef0aba127402785450a3e015c0a48061863e005202bc29303fe1ecc02b88951536102c33f8ab480af0554088404f8006235418f804e80730034021800f009a027c18a804f007205240af40398a3e0a4c2a2831503fe072402287b30b5201d434986990d1623e431a88f1026a09241228173015a29340df8201044a00e403883330ced013e001813f11aa001445b404d801e005c3f8831f001a052400082f70f2624ac3f340498916035406783a280870004006800f0086145c0248c0d1696252c394815b0ed6029c177855d108205240a94049800623540a480de8087003c0e4800d002e02242a285130fe2052418f80b280830004007800305de040404d883e804f000c41f4025808e2b6c094400d801a005e17a800080270164037836c801b000c0098001001e009418e81c9001a1fc445c88d50a8a0a4c04f87b3179a04dc44a869b0d32198c31b868d11e209242b582ef02aa210454a88c2801b009400780130002009c00b800d0fce1f5c021804908be1fa2006c54f063a000c026883f116e0124249800d1181005e009800f002e0092013c54f03920c7400182d70572))) (q (q (ReplayFast.packedGroup 4 0xbd43f34007802204040028619000605042eb809f0f52001c0078045000221c43ba81ff038a147c03180150ed60c8400982ef0b9a11ec15c8341006a06042f8804f0196035c1bd87450d421b9c33e872712962bc427985090c4a170c35f801d111600641bf401d801e01141d28379073222c407f8039003a113a008c00105ee004200ec49d012500460008007005201bc015800f05de0bd4013801308f600440e2801d00d21e6406d8034803b00ac000800700520bbc17a8027002611ec008800f000600740a1813f02a2026c01b401d801e0ae40e28045000a175c30c8541030200d41a085f1070e0e2c1c080db01a210e421a873f0f461d64490815506ea09e43d54011800e003c00180050bae1f5c04487770f261d7404580db003a17c43f48745133e252c29687e102aa138c20c801080270164037801306c6118403b8047004a04a41828031038d004e02c8033002500e6037826b0121009e002800100520bd4177800f000600ac3b58829015600e448688e50e8a0e7409f8151004e026c0aa80a5118100e6007800501121e4c0458062806b00142eb86190a8217c43a587450d3a252c5a382d0806701bc019823e8057000404a87b30002209406d802900b20b5c17a87f1172e282401f869303aa2254024815508f60e9c18388c28053) (ReplayFast.packedGroup 3 0xc46a800105de0034003846900122d5c28f800f15a20e2c1c3836f172e036c002861d038a01143c48841112a2de401f82b9005e2824461828f052a002a006c0091721002e349869b0d3223e433188f1001a14d429d827d0679002600280070bae186c24480110002003c02281c5001611a407080db172e0eac26083df0266050c009853d0d421d44004863b094213b4011853303ba1cf2005c011001e071400180070912001430d85d7013e04fc090800b0a8206043d1802d009e0dec39f87450e4e252c4dc82650f560f84181855d159e0eea009c007000a186c2eb854d11ed004600b8007802222e40088001000e)) (q (ReplayFast.packedGroup 2 0x15040e2851f0572017435b82a1001611fc246800d003604f45048bc50d4219f43a8801f0a6a00840ec810906a1003600380050d261a6449c88f10a9214ec276400b800e001430d85d705721adc28f81c50a82173c01a85f1009e032c06b87450d4219f44a5853500422bc405e400980060bdc3d440038012) (ReplayFast.packedGroup 1 0x8005000621c2002c2ef0012000c00380050eea20dc45c8101002e173c2eb861b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287715 : (runProg 6 (evenMask 217) (s2287715,get4 s2287715 0) p2287715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h60 h92 h122 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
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
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2287715 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z973,(R u101 (R u71 Z1999 71) 101),Z3231⟩,⟨⟨(R u7 Z305 7),(R Z4099 u126 126),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1169 71),Z2335,Z3512⟩,⟨Z540,Z1470,Z2616,Z3775⟩,⟨(R Z779 u32 32),(R u50 Z1726 50),Z2843,Z3929⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4029 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1019 u116 116),Z2055,Z3317⟩,⟨⟨(R u7 Z343 7),Z4118,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1215,Z2385,Z3574⟩,⟨Z602,Z1519,(R u50 Z2663 50),Z3824⟩,⟨Z805,Z1814,Z2883,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4048 u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,(R Z2142 u58 58),Z3353⟩,⟨⟨(R u65 Z415 65),Z4143,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1248 57),Z2430,Z3652⟩,⟨Z682,Z1580,(R u50 Z2764 50),Z3874⟩,⟨(R u50 Z877 50),(R (R Z1869 u108 108) u116 116),(R u57 Z2925 57),Z3966⟩⟩,⟨⟨⟨Z185,(R (R Z4070 u32 32) u106 106),Z185,Z185⟩,Z1126,Z2228,Z3436⟩,⟨Z467,(R Z1365 u28 28),(R (R Z2487 u108 108) u128 128),Z3713⟩,⟨Z728,(R u92 Z1633 92),Z2808,Z3901⟩,⟨Z932,(R u101 Z1932 101),(R u57 Z3117 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,Z986,Z2025,Z3235⟩,⟨⟨(R u71 Z321 71),Z4103,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),Z2341,Z3524⟩,⟨Z548,(R (R Z1495 u89 89) u125 125),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3782⟩,⟨Z790,(R u50 Z1731 50),Z2855,(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1044 u5 5),(R u57 Z2070 57),Z3322⟩,⟨⟨(R u71 Z365 71),Z4125,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1221,Z2394,Z3579⟩,⟨(R Z621 u5 5),Z1529,(R u37 Z2706 37),Z3828⟩,⟨(R u1 Z817 1),Z1822,(R (R Z2906 u116 116) u128 128),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4056 u106 106),Z141,Z141⟩,Z1102,Z2193,Z3375⟩,⟨⟨Z440,Z4149,Z440,Z440⟩,Z1293,Z2439,Z3658⟩,⟨Z696,Z1586,Z2768,Z3878⟩,⟨(R u50 Z882 50),(R u101 Z1891 101),(R (R u57 Z2929 57) u58 58),Z3973⟩⟩,⟨⟨⟨Z247,(R Z4075 u32 32),Z247,Z247⟩,(R u7 Z1137 7),Z2236,Z3446⟩,⟨(R (R Z492 u90 90) u106 106),(R u92 Z1375 92),(R u57 Z2503 57),Z3719⟩,⟨(R u71 Z742 71),(R u92 Z1644 92),Z2815,Z3906⟩,⟨Z947,(R u101 Z1936 101),Z3161,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4020 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z994 u28 28),Z2031,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z331 71),Z4109,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1194,Z2346,Z3550⟩,⟨(R Z571 u28 28),(R (R Z1499 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z3787⟩,⟨Z796,(R (R Z1763 u106 106) u114 114),Z2859,Z3939⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4038,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1051,Z2119,Z3333⟩,⟨⟨(R u71 Z369 71),(R Z4132 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1226,Z2411,Z3610⟩,⟨Z637,Z1564,(R u101 Z2729 101),Z3833⟩,⟨(R u65 Z843 65),Z1840,(R (R Z2910 u116 116) u128 128),Z3956⟩⟩,⟨⟨⟨Z160,Z4061,Z160,Z160⟩,Z1106,Z2214,Z3385⟩,⟨⟨Z450,(R Z4160 u126 126),Z450,Z450⟩,(R (R Z1312 u28 28) u58 58),Z2459,Z3668⟩,⟨Z704,Z1591,(R u50 Z2772 50),Z3882⟩,⟨(R (R Z912 u90 90) u114 114),(R u101 (R Z1904 u69 69) 101),(R u57 Z3013 57),Z3979⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4085 u106 106),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1145 7),(R u37 Z2278 37),Z3469⟩,⟨Z499,(R u124 (R u92 Z1429 92) 124),(R (R u50 Z2562 50) u58 58),Z3752⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),Z2830,Z3915⟩,⟨Z958,(R u101 Z1941 101),(R Z3179 u58 58),(R Z3997 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4024 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 Z1001 92),Z2049,Z3266⟩,⟨⟨(R u7 Z339 7),(R Z4114 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1206 u32 32),(R (R Z2376 u106 106) u126 126),Z3568⟩,⟨(R u92 Z584 92),Z1508,Z2654,Z3801⟩,⟨Z800,Z1788,Z2874,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1060,Z2132,Z3339⟩,⟨⟨(R u1 Z389 1),(R (R Z4138 u106 106) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1239 57),Z2418,Z3635⟩,⟨Z667,Z1571,Z2753,Z3861⟩,⟨(R u50 Z868 50),Z1851,(R u57 Z2921 57),(R Z3962 u90 90)⟩⟩,⟨⟨⟨Z179,(R Z4066 u32 32),Z179,Z179⟩,Z1115,(R (R Z2222 u105 105) u123 123),Z3427⟩,⟨⟨Z455,(R Z4167 u126 126),Z455,Z455⟩,Z1358,(R (R Z2482 u108 108) u128 128),Z3707⟩,⟨(R u7 Z716 7),Z1597,(R (R Z2800 u114 114) u126 126),Z3895⟩,⟨Z919,(R u37 Z1910 37),(R u57 Z3110 57),Z3983⟩⟩,⟨⟨⟨Z288,Z4090,Z288,Z288⟩,(R u71 Z1161 71),(R (R Z2325 u105 105) u125 125),Z3505⟩,⟨Z512,(R u124 (R u92 Z1440 92) 124),(R (R u50 Z2567 50) u58 58),Z3760⟩,⟨Z765,(R u101 (R u65 Z1698 65) 101),Z2836,Z3923⟩,⟨Z967,(R u37 (R u7 Z1973 7) 37),(R Z3184 u58 58),(R Z4002 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,Z974,(R u101 (R u71 Z2000 71) 101),Z3232⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4100 u126 126),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),Z2336,Z3515⟩,⟨Z545,Z1472,Z2618,Z3776⟩,⟨(R Z782 u32 32),Z1727,Z2847,Z3930⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1023,Z2056,Z3318⟩,⟨⟨(R u7 Z344 7),Z4122,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1217,Z2388,Z3575⟩,⟨Z605,Z1520,Z2666,Z3825⟩,⟨Z806,Z1817,Z2885,Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4049,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1091,(R Z2143 u58 58),Z3359⟩,⟨⟨(R u65 Z418 65),(R Z4145 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1250 57),Z2432,Z3653⟩,⟨Z683,Z1581,(R u50 Z2765 50),Z3875⟩,⟨Z878,(R (R Z1870 u108 108) u116 116),(R u57 Z2926 57),Z3968⟩⟩,⟨⟨⟨Z186,(R Z4071 u32 32),Z186,Z186⟩,Z1127,Z2230,Z3437⟩,⟨Z477,(R Z1366 u28 28),(R u57 (R u50 Z2490 50) 57),Z3715⟩,⟨(R u71 Z733 71),(R u92 Z1637 92),Z2810,(R Z3903 u90 90)⟩,⟨Z935,(R u101 Z1933 101),(R u57 Z3118 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4017 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z991 u28 28),Z2028,Z3236⟩,⟨⟨(R u71 Z327 71),(R Z4105 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1177,Z2342,Z3530⟩,⟨(R Z567 u28 28),(R (R Z1496 u89 89) u125 125),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3783⟩,⟨Z791,(R u50 Z1732 50),Z2856,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4035 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1046 u5 5),(R u57 Z2074 57),Z3325⟩,⟨⟨(R u71 Z366 71),(R Z4129 u126 126),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1222,Z2401,Z3589⟩,⟨Z628,Z1534,(R u37 Z2710 37),Z3829⟩,⟨(R u1 Z827 1),Z1831,(R (R Z2907 u116 116) u128 128),Z3952⟩⟩,⟨⟨⟨Z155,Z4057,Z155,Z155⟩,Z1103,Z2194,Z3380⟩,⟨⟨Z443,(R Z4151 u126 126),Z443,Z443⟩,Z1305,Z2450,Z3661⟩,⟨Z699,Z1588,Z2769,Z3879⟩,⟨(R u50 Z884 50),(R u101 Z1892 101),(R u57 Z3010 57),Z3975⟩⟩,⟨⟨⟨Z261,(R (R Z4077 u32 32) u126 126),Z261,Z261⟩,(R u7 Z1139 7),Z2238,Z3449⟩,⟨Z493,(R (R Z1393 u89 89) u123 123),(R u50 Z2551 50),Z3721⟩,⟨(R u71 Z745 71),(R u92 Z1649 92),Z2819,Z3908⟩,⟨Z950,(R u101 Z1937 101),Z3167,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4021 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z995 u28 28),Z2033,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4110,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1195,Z2348,Z3563⟩,⟨(R Z572 u28 28),Z1500,(R u50 Z2648 50),Z3789⟩,⟨Z797,Z1765,Z2863,Z3940⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1054,Z2122,Z3334⟩,⟨⟨(R u71 Z370 71),(R Z4133 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1227,Z2412,Z3613⟩,⟨(R Z647 u69 69),Z1565,(R u101 Z2736 101),Z3835⟩,⟨(R u65 Z849 65),Z1842,(R (R Z2911 u116 116) u128 128),(R Z3958 u126 126)⟩⟩,⟨⟨⟨Z161,(R Z4063 u126 126),Z161,Z161⟩,Z1107,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3386⟩,⟨⟨Z452,Z4161,Z452,Z452⟩,(R Z1313 u58 58),Z2460,Z3670⟩,⟨(R u7 Z710 7),Z1592,Z2777,Z3883⟩,⟨(R (R Z914 u90 90) u114 114),Z1905,(R u57 Z3014 57),Z3980⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z4086 u106 106),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u7 Z1146 7),(R u101 Z2304 101),Z3477⟩,⟨Z503,(R u124 (R u92 Z1430 92) 124),(R (R u50 Z2563 50) u58 58),Z3756⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),Z2832,Z3916⟩,⟨Z961,Z1957,(R Z3180 u58 58),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4025 u90 90) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1004 92),Z2051,Z3267⟩,⟨⟨(R u7 Z340 7),(R Z4115 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1209,(R (R Z2380 u106 106) u126 126),Z3569⟩,⟨(R u92 Z586 92),Z1509,Z2657,Z3811⟩,⟨Z801,Z1791,Z2880,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1064,(R Z2138 u58 58),Z3341⟩,⟨⟨(R u1 Z392 1),(R Z4139 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1242 57),Z2420,Z3644⟩,⟨Z675,Z1572,(R u50 Z2754 50),Z3866⟩,⟨(R u50 Z873 50),(R (R Z1865 u108 108) u116 116),(R u57 Z2922 57),Z3963⟩⟩,⟨⟨⟨Z180,(R Z4067 u32 32),Z180,Z180⟩,Z1121,Z2224,Z3432⟩,⟨Z456,(R Z1362 u28 28),(R (R Z2484 u108 108) u128 128),Z3708⟩,⟨(R u7 Z722 7),Z1598,(R (R Z2804 u114 114) u126 126),Z3896⟩,⟨Z921,(R u37 Z1911 37),(R u57 Z3111 57),(R Z3984 u32 32)⟩⟩,⟨⟨⟨Z290,Z4093,Z290,Z290⟩,(R u71 Z1163 71),Z2329,Z3508⟩,⟨Z515,(R u92 (R Z1441 u90 90) 92),Z2594,Z3762⟩,⟨Z769,Z1712,Z2837,Z3924⟩,⟨Z968,(R u37 (R u7 Z1974 7) 37),Z3211,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4013,(R u65 Z21 65),(R u65 Z21 65)⟩,Z977,Z2011,Z3233⟩,⟨⟨(R u71 Z319 71),Z4101,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),Z2339,Z3519⟩,⟨Z546,Z1487,Z2620,Z3778⟩,⟨Z787,(R u50 Z1728 50),Z2850,Z3931⟩⟩,⟨⟨⟨Z61,(R (R Z4032 u90 90) u126 126),Z61,Z61⟩,Z1025,Z2057,Z3319⟩,⟨⟨(R u71 Z362 71),Z4123,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1219,Z2389,Z3577⟩,⟨Z609,(R Z1521 u32 32),Z2700,Z3826⟩,⟨Z811,Z1818,Z2888,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4050 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1098,Z2170,Z3372⟩,⟨⟨(R u65 Z424 65),Z4146,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1251 57),Z2434,Z3654⟩,⟨Z691,Z1582,(R u50 Z2766 50),Z3876⟩,⟨(R u50 Z879 50),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z187,(R Z4072 u32 32),Z187,Z187⟩,Z1128,Z2232,Z3439⟩,⟨(R (R Z489 u90 90) u106 106),(R u92 Z1372 92),(R u57 (R u50 Z2493 50) 57),Z3716⟩,⟨(R u71 Z736 71),(R u92 Z1638 92),Z2811,(R Z3904 u90 90)⟩,⟨Z940,(R u101 Z1934 101),(R u57 Z3123 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z992 u28 28),Z2029,Z3237⟩,⟨⟨(R u71 Z328 71),Z4106,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,Z2343,Z3531⟩,⟨(R Z569 u28 28),(R Z1497 u125 125),(R (R Z2643 u113 113) u116 116),Z3784⟩,⟨Z794,Z1734,Z2857,Z3937⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1047 u5 5),(R u57 Z2080 57),Z3327⟩,⟨⟨(R u71 Z367 71),Z4130,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1223,Z2406,Z3593⟩,⟨Z631,Z1540,(R u37 Z2716 37),Z3830⟩,⟨Z833,Z1833,(R Z2908 u116 116),Z3953⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,Z1104,Z2195,Z3382⟩,⟨⟨Z444,Z4152,Z444,Z444⟩,(R (R Z1310 u28 28) u58 58),Z2456,Z3663⟩,⟨Z701,Z1589,(R u50 Z2770 50),Z3880⟩,⟨Z891,(R u101 Z1896 101),(R u57 Z3011 57),Z3976⟩⟩,⟨⟨⟨Z264,(R Z4078 u32 32),Z264,Z264⟩,(R u7 Z1141 7),Z2241,Z3454⟩,⟨Z496,(R u92 Z1426 92),(R u50 Z2553 50),Z3722⟩,⟨(R u71 Z746 71),(R Z1656 u128 128),Z2824,(R Z3909 u32 32)⟩,⟨Z952,(R u101 Z1939 101),Z3172,Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4022 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z996 u28 28),Z2034,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z334,(R Z4112 u126 126),Z334,Z334⟩,Z1201,Z2359,Z3564⟩,⟨(R u92 Z575 92),Z1505,(R u50 Z2650 50),Z3791⟩,⟨Z798,Z1773,Z2865,Z3941⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1056,Z2126,Z3335⟩,⟨⟨Z386,(R Z4135 u106 106),Z386,Z386⟩,Z1228,Z2414,Z3620⟩,⟨(R Z651 u69 69),Z1566,(R u101 Z2742 101),Z3841⟩,⟨(R (R Z859 u89 89) u113 113),Z1843,(R u57 Z2919 57),Z3959⟩⟩,⟨⟨⟨Z163,Z4064,Z163,Z163⟩,Z1109,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3388⟩,⟨⟨Z453,(R Z4163 u126 126),Z453,Z453⟩,(R (R Z1314 u28 28) u58 58),Z2461,Z3691⟩,⟨(R u7 Z713 7),Z1594,Z2783,Z3885⟩,⟨(R (R Z916 u90 90) u114 114),(R u37 Z1906 37),(R u57 Z3015 57),(R Z3981 u90 90)⟩⟩,⟨⟨⟨Z285,Z4087,Z285,Z285⟩,(R u7 Z1148 7),(R u101 Z2311 101),Z3500⟩,⟨Z505,(R u124 (R u92 Z1438 92) 124),(R (R u50 Z2565 50) u58 58),Z3758⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),Z2833,(R Z3921 u106 106)⟩,⟨Z964,(R u37 (R u7 Z1962 7) 37),(R Z3181 u58 58),(R Z3999 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4026 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1010 92),Z2053,Z3272⟩,⟨⟨(R u7 Z341 7),Z4116,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1210,Z2382,Z3570⟩,⟨(R Z594 u108 108),Z1517,(R u50 Z2659 50),Z3820⟩,⟨Z802,Z1799,Z2881,(R Z3945 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4045,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),(R Z2140 u58 58),Z3351⟩,⟨⟨(R u1 Z395 1),Z4140,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1244 57),Z2424,Z3645⟩,⟨Z679,(R Z1574 u32 32),(R u50 Z2758 50),Z3868⟩,⟨Z875,(R Z1866 u108 108),(R u57 Z2923 57),Z3964⟩⟩,⟨⟨⟨Z182,(R Z4068 u32 32),Z182,Z182⟩,Z1123,Z2225,Z3433⟩,⟨Z459,(R Z1363 u28 28),(R Z2485 u128 128),Z3710⟩,⟨(R u7 Z723 7),Z1600,Z2806,Z3899⟩,⟨Z922,(R u37 Z1912 37),(R u57 Z3112 57),Z3985⟩⟩,⟨⟨⟨Z293,Z4094,Z293,Z293⟩,(R u71 Z1165 71),Z2330,Z3509⟩,⟨Z523,Z1447,Z2606,Z3763⟩,⟨Z771,Z1723,Z2839,Z3925⟩,⟨Z969,(R u101 (R u71 Z1988 71) 101),Z3221,(R Z4008 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4015 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,Z2022,Z3234⟩,⟨⟨(R u71 Z320 71),Z4102,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),Z2340,Z3521⟩,⟨Z547,(R Z1494 u89 89),Z2639,Z3780⟩,⟨Z788,(R u50 Z1729 50),Z2853,Z3932⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4033 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1028,(R u57 Z2067 57),Z3321⟩,⟨⟨(R u71 Z364 71),Z4124,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1220,Z2392,Z3578⟩,⟨Z612,Z1528,(R u37 Z2703 37),Z3827⟩,⟨(R u1 Z814 1),Z1819,Z2895,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4053,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1101,Z2191,Z3373⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4148,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 Z1253 57),Z2435,Z3656⟩,⟨Z693,Z1583,Z2767,Z3877⟩,⟨(R u50 Z880 50),(R u101 Z1889 101),(R u57 Z2928 57),Z3972⟩⟩,⟨⟨⟨Z188,(R Z4074 u32 32),Z188,Z188⟩,(R u7 Z1135 7),Z2234,Z3443⟩,⟨(R (R Z490 u90 90) u106 106),(R u92 Z1373 92),(R u57 (R u50 Z2497 50) 57),Z3718⟩,⟨(R u71 Z739 71),(R u92 Z1643 92),Z2813,Z3905⟩,⟨Z943,(R u101 Z1935 101),(R u57 Z3124 57),(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4019 u32 32) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z993,Z2030,Z3257⟩,⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1189,Z2345,Z3545⟩,⟨(R Z570 u28 28),(R (R Z1498 u89 89) u125 125),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3786⟩,⟨Z795,(R (R Z1762 u106 106) u114 114),Z2858,Z3938⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1049 u5 5),Z2118,Z3328⟩,⟨⟨(R u71 Z368 71),Z4131,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1224,Z2409,Z3601⟩,⟨Z635,Z1553,Z2722,Z3832⟩,⟨(R u65 Z840 65),Z1839,(R Z2909 u128 128),Z3955⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,Z1105,Z2196,Z3384⟩,⟨⟨Z447,Z4158,Z447,Z447⟩,(R (R Z1311 u28 28) u58 58),Z2458,Z3665⟩,⟨Z702,Z1590,(R u50 Z2771 50),Z3881⟩,⟨Z902,(R u101 Z1901 101),(R u57 Z3012 57),(R Z3978 u126 126)⟩⟩,⟨⟨⟨Z267,Z4080,Z267,Z267⟩,(R u7 Z1143 7),Z2276,Z3463⟩,⟨Z497,(R u124 (R u92 Z1427 92) 124),(R u50 Z2557 50),Z3724⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),Z2829,(R Z3910 u32 32)⟩,⟨Z956,(R u101 Z1940 101),Z3174,Z3995⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4023 u90 90),Z35,Z35⟩,(R u92 Z998 92),Z2048,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4113,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1203 u32 32),Z2370,Z3566⟩,⟨(R u92 Z580 92),Z1507,(R u50 Z2651 50),Z3792⟩,⟨Z799,Z1787,Z2869,(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z87,(R Z4041 u106 106),Z87,Z87⟩,Z1058,Z2128,Z3337⟩,⟨⟨Z387,(R Z4136 u106 106),Z387,Z387⟩,Z1233,Z2415,Z3632⟩,⟨Z652,Z1568,(R (R Z2748 u113 113) u125 125),Z3854⟩,⟨Z864,Z1844,(R u57 Z2920 57),Z3960⟩⟩,⟨⟨⟨Z164,(R Z4065 u32 32),Z164,Z164⟩,Z1111,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3390⟩,⟨⟨Z454,Z4164,Z454,Z454⟩,Z1341,Z2463,Z3696⟩,⟨(R u7 Z714 7),Z1595,Z2795,Z3886⟩,⟨Z917,(R u37 Z1907 37),(R u57 Z3106 57),Z3982⟩⟩,⟨⟨⟨Z287,Z4089,Z287,Z287⟩,(R u7 Z1149 7),(R u101 Z2317 101),Z3501⟩,⟨Z509,(R u124 (R u92 Z1439 92) 124),(R (R u50 Z2566 50) u58 58),Z3759⟩,⟨Z759,(R u101 (R u65 Z1692 65) 101),Z2834,(R Z3922 u106 106)⟩,⟨Z966,(R u37 (R u7 Z1971 7) 37),(R Z3183 u58 58),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4027 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 Z1013 92),Z2054,Z3278⟩,⟨⟨(R u7 Z342 7),Z4117,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1212,Z2383,Z3572⟩,⟨Z599,Z1518,(R u50 Z2660 50),Z3823⟩,⟨Z804,Z1813,Z2882,Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4046,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1075 u69 69),(R Z2141 u58 58),Z3352⟩,⟨⟨(R u1 Z398 1),Z4142,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1245 57),Z2427,Z3651⟩,⟨Z680,(R Z1577 u32 32),(R u50 Z2760 50),Z3873⟩,⟨Z876,(R (R Z1868 u108 108) u116 116),(R u57 Z2924 57),(R Z3965 u32 32)⟩⟩,⟨⟨⟨Z183,(R Z4069 u32 32),Z183,Z183⟩,Z1124,Z2227,Z3434⟩,⟨Z460,(R Z1364 u28 28),(R (R Z2486 u108 108) u128 128),Z3712⟩,⟨(R u7 Z725 7),Z1604,Z2807,Z3900⟩,⟨Z926,(R u37 Z1913 37),(R u57 Z3116 57),Z3986⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4095,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1167 71),Z2332,Z3510⟩,⟨Z526,Z1469,Z2615,Z3764⟩,⟨Z776,(R u50 Z1724 50),Z2841,Z3926⟩,⟨Z970,(R u101 (R u71 Z1997 71) 101),Z3225,Z4009⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287715 ok2287715)
