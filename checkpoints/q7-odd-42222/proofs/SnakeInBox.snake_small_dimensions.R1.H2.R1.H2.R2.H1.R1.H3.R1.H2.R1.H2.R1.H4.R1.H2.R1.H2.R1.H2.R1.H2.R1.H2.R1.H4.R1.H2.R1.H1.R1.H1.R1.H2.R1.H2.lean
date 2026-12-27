import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (node (lf 128654538801323) (lf 138551887888456) (lf 128654538801323) (lf 128654538801323)) (lf 14832771277) (lf 62129856913457)) (node (node (lf 5436088337) (lf 12080701492) (lf 5436088337) (lf 5436088337)) (lf 3557187603) (lf 1108003719927611542) (lf 16846250171)) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (lf 11585104751532957909034) (lf 69825364451415) (lf 3482023)) (node (node (lf 123708011454617) (lf 123157516910646) (lf 123708011454617) (lf 123708011454617)) (lf 175926223028272) (lf 66527500754985) (lf 3260721))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 136353669906516) (lf 4228243499) (lf 4228243499)) (lf 53331750395921) (lf 811059)) (node (node (lf 29139004465171) (lf 14228185172) (lf 29139004465171) (lf 29139004465171)) (lf 103366442524850) (lf 8120868937) (lf 69826438225983)) (node (node (lf 88521223397517) (lf 117659019165736) (lf 88521223397517) (lf 88521223397517)) (lf 139100906021037) (lf 12986944728738600452128) (lf 3326223)) (node (node (lf 29139809902597) (lf 125356808634426) (lf 29139809902597) (lf 29139809902597)) (lf 55531042054213) (lf 7449960491) (lf 3522875))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (node (lf 62125695688745) (lf 126459138850916) (lf 62125695688745) (lf 62125695688745)) (lf 5704933395) (lf 8523800663)) (node (node (lf 116558702772373) (lf 85772107743256) (lf 116558702772373) (lf 116558702772373)) (lf 101717107859607) (lf 14967070931) (lf 17114800321)) (node (node (lf 6375596055) (lf 117659287601196) (lf 6375596055) (lf 6375596055)) (lf 35738356244527) (lf 13134568226422340206660) (lf 3244315)) (node (node (lf 100617059377319) (lf 138551351017536) (lf 100617059377319) (lf 100617059377319)) (lf 7896134315035445444742) (lf 68727060930605) (lf 3227975))) (node (node (node (lf 385055) (lf 3359103) (lf 385055) (lf 385055)) (lf 106114751783081) (lf 121510330671253) (lf 2039929)) (node (node (lf 963857191877664902) (lf 131951596797976) (lf 963857191877664902) (lf 963857191877664902)) (lf 101717107875993) (lf 105181121531399715726917660) (lf 1144052860462039232)) (node (node (lf 53330676293661) (lf 117659824472116) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405495) (lf 108203214755541699262988326) (lf 3326247)) (node (node (lf 10920940892388331929608) (lf 16107044931) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 745539) (lf 139104127393965) (lf 3277139)))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 59926672416805) (lf 14362001487) (lf 59926672416805) (lf 59926672416805)) (lf 15906611405) (lf 13577312605488510992432)) (node (node (lf 11879456905) (lf 12483354682) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 5839167561) (lf 208915598884972)) (node (node (lf 10404369013426501148690) (lf 136349911810076) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9224227824150620029098) (lf 123710025162911) (lf 3178761)) (node (node (lf 2617548835) (lf 136351656640566) (lf 2617548835) (lf 2617548835)) (lf 175926222913568) (lf 62129454227497) (lf 3391797))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 125358687682646) (lf 7449600047) (lf 7449600047)) (lf 62128917192721) (lf 2023635)) (node (node (lf 29138736029701) (lf 15033491552) (lf 29138736029701) (lf 29138736029701)) (lf 103366442524820) (lf 6510157849) (lf 14093884496544365527102)) (node (node (lf 8117414157133615939732) (lf 131952670539816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472885) (lf 6913040483) (lf 3326229)) (node (node (lf 55528894341157) (lf 138550948364346) (lf 55528894341157) (lf 55528894341157)) (lf 97926090784102505085681668) (lf 16040943787) (lf 3408193))) (node (node (node (lf 900812294115631238) (lf 3473785) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 62125695672361) (lf 139653278580836) (lf 62125695672361) (lf 62125695672361)) (lf 14698602707) (lf 7986667575)) (node (node (lf 30238650343447) (lf 100065759117336) (lf 30238650343447) (lf 30238650343447)) (lf 9076653869361651925158) (lf 53332555816989) (lf 16980582641)) (node (node (lf 14966595743) (lf 131952938975276) (lf 14966595743) (lf 14966595743)) (lf 35738356211743) (lf 13134568226422339960868) (lf 3391773)) (node (node (lf 819750800968704134) (lf 1597519) (lf 819750800968704134) (lf 819750800968704134)) (lf 40136939708425) (lf 59930162339885) (lf 3195211))) (node (node (node (lf 1433745) (lf 3473791) (lf 1433745) (lf 1433745)) (lf 106114751766673) (lf 990909030104334484) (lf 8523849851)) (node (node (lf 1677910025) (lf 92369446043676) (lf 1677910025) (lf 1677910025)) (lf 106115288703129) (lf 123709890928797) (lf 3187075)) (node (node (lf 53330676293649) (lf 131953475846196) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117047) (lf 130857387475110) (lf 3457321)) (node (node (lf 96768366002312) (lf 16912449603) (lf 96768366002312) (lf 96768366002312)) (lf 1679555) (lf 62129856897071) (lf 3490133)))) (node (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (node (lf 130304812916909) (lf 16107044943) (lf 130304812916909) (lf 130304812916909)) (lf 909391) (lf 16175194349)) (node (node (lf 7674638256168252833928) (lf 1597447) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 8120967255) (lf 208915598770268)) (node (node (lf 119859250970779) (lf 100066832859176) (lf 119859250970779) (lf 119859250970779)) (lf 106115557187765) (lf 6510338141) (lf 3195149)) (node (node (lf 24741763391523) (lf 12482797626) (lf 24741763391523) (lf 24741763391523)) (lf 581699) (lf 66528037642313) (lf 3522869))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 138552827412566) (lf 16040452267) (lf 16040452267)) (lf 132506252353737) (lf 1728691)) (node (node (lf 46732801187861) (lf 15436144742) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579116744491030) (lf 1794139) (lf 17114587327)) (node (node (lf 2214846491) (lf 98967589650476) (lf 2214846491) (lf 2214846491)) (lf 139100905971885) (lf 6913024035) (lf 3277079)) (node (node (lf 30239321546787) (lf 109964048269376) (lf 30239321546787) (lf 30239321546787)) (lf 954875284611965122) (lf 62129722712109) (lf 3522881))) (node (node (node (lf 9887797112474236461060) (lf 3219847) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 35737416572945) (lf 139653412798566) (lf 35737416572945) (lf 35737416572945)) (lf 51132995624981) (lf 16712130775)) (node (node (lf 47832447049751) (lf 13087473688) (lf 47832447049751) (lf 47832447049751)) (lf 9076653868811560468630) (lf 68725987057749) (lf 16980517057)) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (lf 34638576148527) (lf 1876164) (lf 3211553)) (node (node (lf 26940786663461) (lf 14362001475) (lf 26940786663461) (lf 26940786663461)) (lf 110514274869385) (lf 110016824868412175078228012) (lf 3342667))) (node (node (node (lf 927837191354318982) (lf 10201653272) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607913) (lf 6376054807) (lf 8523833451)) (node (node (lf 88520954929301) (lf 102265050841116) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 139103053652125) (lf 3260675)) (node (node (lf 106113677910169) (lf 102266795671606) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309471) (lf 62129454243941) (lf 3309867)) (node (node (lf 1400875) (lf 13422420040) (lf 1400875) (lf 1400875)) (lf 5436448837) (lf 69826438291503) (lf 3277149)))) (node (node (node (node (lf 2483200005) (lf 3195245) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 123159530176596) (lf 3288719403) (lf 3288719403)) (lf 1958095) (lf 974899)) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (lf 1387137825643986964) (lf 8120885273) (lf 1139548160517701820)) (node (node (lf 10478164982626875818004) (lf 13087604776) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 103916399665325) (lf 6510338081) (lf 3211535)) (node (node (lf 55528894275619) (lf 13893058618) (lf 55528894275619) (lf 55528894275619)) (lf 1630403) (lf 1925227) (lf 3473719))) (node (node (node (lf 40134926082057) (lf 3539315) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (lf 8855446076609906966672) (lf 8121147495)) (node (node (lf 117108525703317) (lf 16644104312) (lf 117108525703317) (lf 117108525703317)) (lf 11437512784544503480342) (lf 6376087635) (lf 17114833121)) (node (node (lf 2080595991) (lf 13087637548) (lf 2080595991) (lf 2080595991)) (lf 9298023808194401632412) (lf 59930162520101) (lf 3490073)) (node (node (lf 56628540203047) (lf 125357211287616) (lf 56628540203047) (lf 56628540203047)) (lf 56630687899719) (lf 68727060930661) (lf 3227973))) (node (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (node (lf 91880723694654925561987088) (lf 138555109113976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 51132995510293) (lf 17114783927)) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297269) (lf 68725718556749) (lf 16711950529)) (node (node (lf 35736342749209) (lf 13087703092) (lf 35736342749209) (lf 35736342749209)) (lf 69823216705567) (lf 61029808365607) (lf 3309861)) (node (node (lf 26940786647049) (lf 15301640259) (lf 26940786647049) (lf 26940786647049)) (lf 114362699792520) (lf 139104396091621) (lf 3260753))) (node (node (node (lf 2214731785) (lf 11275395112) (lf 2214731785) (lf 2214731785)) (lf 1466419) (lf 122609976533143) (lf 17114833147)) (node (node (lf 828750302635278484) (lf 109961632350236) (lf 828750302635278484) (lf 828750302635278484)) (lf 136901614182553) (lf 1826911) (lf 3326211)) (node (node (lf 123705863938201) (lf 109963377180726) (lf 123705863938201) (lf 123705863938201)) (lf 9371810785588751483038) (lf 66528037642343) (lf 3457325)) (node (node (lf 10994736874783114616866) (lf 125357748158536) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5167947789) (lf 132507192058031) (lf 3342687))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (lf 14832738501) (lf 62129856716849)) (node (node (lf 5436219409) (lf 12214255623) (lf 5436219409) (lf 5436219409)) (lf 3959873587) (lf 1108007568553853078) (lf 16846119099)) (node (node (lf 32437673631771) (lf 125354795368476) (lf 32437673631771) (lf 32437673631771)) (lf 11585104751532957909018) (lf 69825364418591) (lf 3514795)) (node (node (lf 8265006124671624773784) (lf 125356540198966) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 175926223028256) (lf 57731273269289) (lf 3309873))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 138552693194836) (lf 7449468971) (lf 7449468971)) (lf 62127843418129) (lf 679987)) (node (node (lf 46732801122323) (lf 14362001415) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 5704851481) (lf 14093884496544902529118)) (node (node (lf 121508719763613) (lf 123156577386536) (lf 121508719763613) (lf 121508719763613)) (lf 139100906021021) (lf 15101321437) (lf 3457297)) (node (node (lf 55528894308389) (lf 126456320278586) (lf 55528894308389) (lf 55528894308389)) (lf 55530236715013) (lf 109412288176133265261609002) (lf 3277119))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446959) (lf 131956697071716) (lf 62126769446959) (lf 62126769446959)) (lf 102157552558725185994768402) (lf 8523800631)) (node (node (lf 116560313417877) (lf 92369177608216) (lf 116560313417877) (lf 116560313417877)) (lf 135802102669463) (lf 14967070875) (lf 17114734817)) (node (node (lf 6375858207) (lf 123156845821996) (lf 6375858207) (lf 6375858207)) (lf 35738356244511) (lf 13134568226422340206628) (lf 3277083)) (node (node (lf 127005338443943) (lf 139650862661696) (lf 127005338443943) (lf 127005338443943)) (lf 8486430125394151096454) (lf 62129722466349) (lf 3342663))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849705) (lf 120960574963908) (lf 206716307161192)) (node (node (lf 1253401) (lf 136349643374616) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 139103053766869) (lf 1144052859925168320)) (node (node (lf 35736342700049) (lf 123157382692916) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117051) (lf 108203214782563847118569510) (lf 3375401)) (node (node (lf 10920940892388331913224) (lf 16107724912) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 876611) (lf 1957999) (lf 3375445)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11068262641749675245580) (lf 15033172047) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 663631) (lf 13577312605488510795824)) (node (node (lf 14026940553) (lf 12885426183) (lf 14026940553) (lf 14026940553)) (lf 12282405043) (lf 8120885333) (lf 208915598884956)) (node (node (lf 102815008792731) (lf 138548935098396) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029082) (lf 140202699612375) (lf 3211529)) (node (node (lf 2885984291) (lf 138550679928886) (lf 2885984291) (lf 2885984291)) (lf 7121298999747529801888) (lf 66527500738633) (lf 3424565))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 126458199326806) (lf 11879702699) (lf 11879702699)) (lf 101553310987325458780586000) (lf 2023603)) (node (node (lf 46732801155093) (lf 15301640199) (lf 46732801155093) (lf 46732801155093)) (lf 1499191) (lf 8120967193) (lf 14093884494345342271550)) (node (node (lf 8117414157133615939724) (lf 136350717116456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557073053) (lf 7181475939) (lf 3162391)) (node (node (lf 55528894275589) (lf 139650460008506) (lf 55528894275589) (lf 55528894275589)) (lf 117111747322053) (lf 1941613) (lf 3440961))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 131956831289446) (lf 35737416605713) (lf 35737416605713)) (lf 1744981) (lf 113039213253971785714155574)) (node (node (lf 47832447000599) (lf 102264782405656) (lf 47832447000599) (lf 47832447000599)) (lf 9076653869361651925142) (lf 68725718605909) (lf 16980582625)) (node (node (lf 10671579287) (lf 136350985551916) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 15839568068) (lf 3490077)) (node (node (lf 1035923583082487942) (lf 1695939) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 44535120437257) (lf 68726792233005) (lf 3244363))) (node (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (lf 132504104607917) (lf 120960574849172) (lf 8389615723)) (node (node (lf 2214797333) (lf 94568469331996) (lf 2214797333) (lf 2214797333)) (lf 136902151184565) (lf 139103322218653) (lf 3195139)) (node (node (lf 87046200935750735069642768) (lf 136351522422836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117039) (lf 135255433986214) (lf 3522857)) (node (node (lf 101166412513416) (lf 16913031292) (lf 101166412513416) (lf 101166412513416)) (lf 1794243) (lf 69826572574767) (lf 3490135)))) (node (node (node (node (lf 2483101701) (lf 3539303) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580123788) (lf 16643981391) (lf 846773498580123788) (lf 846773498580123788)) (lf 1712335) (lf 1085498367919390896)) (node (node (lf 1543675923) (lf 1105987) (lf 1543675923) (lf 1543675923)) (lf 1387137825643986964) (lf 6510272537) (lf 16980484317)) (node (node (lf 1286173) (lf 102265856147496) (lf 1286173) (lf 1286173)) (lf 106115557187757) (lf 53332690051153) (lf 3244301)) (node (node (lf 29139809902627) (lf 13087752250) (lf 29139809902627) (lf 29139809902627)) (lf 680003) (lf 66528037642281) (lf 3359031))) (node (node (node (lf 22541666164741) (lf 3359091) (lf 22541666164741) (lf 22541666164741)) (node (lf 12819226791) (lf 139652339056726) (lf 12819226791) (lf 12819226791)) (lf 123709085524113) (lf 137455463973042)) (node (node (lf 46732801122309) (lf 16107044871) (lf 46732801122309) (lf 46732801122309)) (lf 11437512784544503578662) (lf 6376104027) (lf 9408965512754617893054)) (node (node (lf 2214846487) (lf 100067101294636) (lf 2214846487) (lf 2214846487)) (lf 139100905971869) (lf 106993846205060452603936802) (lf 3293463)) (node (node (lf 30239724216359) (lf 116561118134336) (lf 30239724216359) (lf 30239724216359)) (lf 1026932878649893058) (lf 68726792478821) (lf 3547567))) (node (node (node (lf 9887797121270329483268) (lf 3375485) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62126769446953) (lf 136355548954736) (lf 62126769446953) (lf 62126769446953)) (lf 6241820741) (lf 16712130743)) (node (node (lf 84023517438318590189256710) (lf 109961363914776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288719541) (lf 53332555767837) (lf 16980385985)) (node (node (lf 14966841503) (lf 102266661453876) (lf 14966841503) (lf 14966841503)) (lf 34638576148511) (lf 15839568068) (lf 3277089)) (node (node (lf 22542605918217) (lf 14362894422) (lf 22542605918217) (lf 22542605918217)) (lf 114362699792580) (lf 139104127639781) (lf 3178833))) (node (node (node (lf 1187857) (lf 10469212167) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 52232641470487) (lf 8523833435)) (node (node (lf 101715094462613) (lf 105563585773596) (lf 101715094462613) (lf 101715094462613)) (lf 106115288604825) (lf 9298167940976811344076) (lf 3285391)) (node (node (lf 123705863954585) (lf 105565330604086) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866551) (lf 66527500755045) (lf 3326251)) (node (node (lf 32438613270563) (lf 116561655005256) (lf 32438613270563) (lf 32438613270563)) (lf 7315529805) (lf 110620845065368920025317422) (lf 3211615)))) (node (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (lf 1712209) (lf 1007715)) (node (node (lf 5570224147) (lf 1105999) (lf 5570224147) (lf 5570224147)) (lf 1387137825643986964) (lf 6510256201) (lf 2089087)) (node (node (lf 10478164982626875817996) (lf 109962437656616) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 103916399665309) (lf 53332689952801) (lf 3244303)) (node (node (lf 29140078370853) (lf 116560715481146) (lf 29140078370853) (lf 29140078370853)) (lf 1728707) (lf 7449976939) (lf 3522871))) (node (node (node (lf 79791760533807327459983364) (lf 3228023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416622125) (lf 136354475212896) (lf 35737416622125) (lf 35737416622125)) (lf 1728595) (lf 8121147479)) (node (node (lf 117110136316053) (lf 16912449543) (lf 117110136316053) (lf 117110136316053)) (lf 101717107957927) (lf 6376087579) (lf 17114833089)) (node (node (lf 4228112411) (lf 109962706092076) (lf 4228112411) (lf 4228112411)) (lf 9298023808193998979228) (lf 59930430971941) (lf 3522841)) (node (node (lf 88858040197222780681601030) (lf 126456722931776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 98530627489893313900199942) (lf 62129722662989) (lf 3293509))) (node (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (node (lf 91882494582086001678942224) (lf 139654620758136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12544200348022960848916) (lf 16577781975)) (node (node (lf 118209782161559) (lf 123155503644696) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719529) (lf 68725718556701) (lf 16175079617)) (node (node (lf 53330676293663) (lf 109963242962996) (lf 53330676293663) (lf 53330676293663)) (lf 69823216672815) (lf 108203214782563847118798918) (lf 3211559)) (node (node (lf 10920688686960707141640) (lf 15302418532) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 114362699776136) (lf 132507057823917) (lf 3342673))) (node (node (node (lf 3288473609) (lf 11543085063) (lf 3288473609) (lf 3288473609)) (lf 3691421747) (lf 1108007568553951430) (lf 16980598971)) (node (node (lf 828746454143238280) (lf 10469629980) (lf 828746454143238280) (lf 828746454143238280)) (lf 7084382990303170461848) (lf 69825498701915) (lf 3350935)) (node (node (lf 106113677893777) (lf 12214460470) (lf 106113677893777) (lf 106113677893777)) (lf 1581121) (lf 62129454243913) (lf 3522861)) (node (node (lf 10994736881380318601250) (lf 126457259802696) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 7315628109) (lf 9372026984762365821102) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 14227767375) (lf 26941055131685) (lf 26941055131685)) (lf 15906480325) (lf 62129722499121)) (node (node (lf 82209907429036952849055752) (lf 12214919222) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691405347) (lf 9076798001593970114710) (lf 2072701)) (node (node (lf 50031738740763) (lf 126454307012636) (lf 50031738740763) (lf 50031738740763)) (lf 94905178124557991190806554) (lf 105784551419033653416149022) (lf 3547567)) (node (node (lf 8265006124671624773776) (lf 126456051843126) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1441187619047604256) (lf 66528037642341) (lf 3326257))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (lf 62128917192777) (lf 13651140118577370775602)) (node (node (lf 15944596496389) (lf 14362402902) (lf 15944596496389) (lf 15944596496389)) (lf 101167217918100) (lf 8120868889) (lf 14093884496544902529086)) (node (node (lf 121508719730837) (lf 125355600674856) (lf 121508719730837) (lf 121508719730837)) (lf 106115557138605) (lf 15101321425) (lf 3490065)) (node (node (lf 55528088969221) (lf 131953878499386) (lf 55528088969221) (lf 55528088969221)) (lf 55531042086981) (lf 16040960235) (lf 3350935))) (node (node (node (lf 756688309946753158) (lf 3424633) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 35737416605737) (lf 136354743648356) (lf 35737416605737) (lf 35737416605737)) (lf 14430150867) (lf 7986798679)) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 1810525) (lf 17114734785)) (node (node (lf 10805829783) (lf 125355869110316) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 13134550210374361710628) (lf 3293467)) (node (node (lf 127005875314855) (lf 13422362691) (lf 127005875314855) (lf 127005875314855)) (lf 8486466157489704943750) (lf 68726792429645) (lf 3490121))) (node (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (lf 106114751766697) (lf 120960574963860) (lf 16712122552)) (node (node (lf 18143619768341) (lf 138548666662936) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297241) (lf 121510733455517) (lf 1144050660901912768)) (node (node (lf 53328528744465) (lf 125356405981236) (lf 53328528744465) (lf 53328528744465)) (lf 106115691372719) (lf 135255904018630) (lf 3408169)) (node (node (lf 828759099802173576) (lf 16643981379) (lf 828759099802173576) (lf 828759099802173576)) (lf 876635) (lf 69826572574827) (lf 3391829)))) (node (node (node (node (lf 1589382) (lf 3359079) (lf 1589382) (lf 1589382)) (node (lf 11068532859376786292772) (lf 15301640271) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 647239) (lf 13577312605488242360368)) (node (node (lf 11879587985) (lf 12886007872) (lf 11879587985) (lf 11879587985)) (lf 12550840499) (lf 5839167513) (lf 1711436586065690716)) (node (node (lf 120409073885339) (lf 94569274638376) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150619963546) (lf 9371954918371161129118) (lf 3227913)) (node (node (lf 2886000675) (lf 139650191573046) (lf 2886000675) (lf 2886000675)) (lf 1597507) (lf 66527500738601) (lf 3473717))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 101553901283135817486237712) (lf 2056403)) (node (node (lf 29139004465157) (lf 15301927012) (lf 29139004465157) (lf 29139004465157)) (lf 34638307581975) (lf 8120770585) (lf 17114718431)) (node (node (lf 8117414157133615890572) (lf 138549740404776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472861) (lf 6778806307) (lf 3211543)) (node (node (lf 88255274378863047984037892) (lf 12885450816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377215173) (lf 62129722712165) (lf 3473729))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446957) (lf 136354877866086) (lf 62126769446957) (lf 62126769446957)) (lf 6241820755) (lf 17114800375)) (node (node (lf 30238650327059) (lf 105563317338136) (lf 30238650327059) (lf 30238650327059)) (lf 9076626847213796245654) (lf 51133398294557) (lf 16980582593)) (node (node (lf 14966579355) (lf 138550008840236) (lf 14966579355) (lf 14966579355)) (lf 69823350956079) (lf 1933541) (lf 3522845)) (node (node (lf 1035927981531652230) (lf 14227767363) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 4899512329) (lf 110016382146554406048989228) (lf 3260747))) (node (node (node (lf 1433735) (lf 3539327) (lf 1433735) (lf 1433735)) (lf 132503030833297) (lf 1761367) (lf 8389615707)) (node (node (lf 2214797321) (lf 98966515908636) (lf 2214797321) (lf 2214797321)) (lf 101716973658265) (lf 121510330736797) (lf 3227907)) (node (node (lf 88521357631641) (lf 138550545711156) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117023) (lf 1108016365720617126) (lf 3195179)) (node (node (lf 828759099802173576) (lf 17046683715) (lf 828759099802173576) (lf 828759099802173576)) (lf 1925315) (lf 69826438324327) (lf 3211609)))) (node (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674252) (lf 16912449615) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1695943) (lf 1007735)) (node (node (lf 1812111379) (lf 1597575) (lf 1812111379) (lf 1812111379)) (lf 169328347856932) (lf 8120885321) (lf 16980484285)) (node (node (lf 18143888236565) (lf 105564391079976) (lf 18143888236565) (lf 18143888236565)) (lf 106115557187741) (lf 53332690051105) (lf 3326221)) (node (node (lf 55528088969251) (lf 109963645616186) (lf 55528088969251) (lf 55528088969251)) (lf 811075) (lf 62129453998121) (lf 3408183))) (node (node (node (lf 22541666230281) (lf 3391859) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040452263) (lf 125359358771296) (lf 16040452263) (lf 16040452263)) (lf 132505178546321) (lf 2023543)) (node (node (lf 83418980732527781374738436) (lf 16107233392) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11437512784544503578646) (lf 6241869907) (lf 17114833145)) (node (node (lf 4228128799) (lf 102266124582956) (lf 4228128799) (lf 4228128799)) (lf 139100905906333) (lf 1876069) (lf 3408153)) (node (node (lf 56628003282983) (lf 117660629778496) (lf 56628003282983) (lf 56628003282983)) (lf 1026937276964839618) (lf 59930565189677) (lf 3178821))) (node (node (node (lf 9887797121271134789636) (lf 3391869) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 62125695639569) (lf 138554572243056) (lf 62125695639569) (lf 62125695639569)) (lf 6241820693) (lf 17114783975)) (node (node (lf 84023517546408279781031942) (lf 10201194520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107974313) (lf 68725987057741) (lf 16712081633)) (node (node (lf 1318945) (lf 105565196386356) (lf 1318945) (lf 1318945)) (lf 69823216705591) (lf 1892455) (lf 3293473)) (node (node (lf 57727112241189) (lf 15033172035) (lf 57727112241189) (lf 57727112241189)) (lf 936859236700815496) (lf 130307900350637) (lf 3211601))) (node (node (node (lf 1140957193) (lf 10470088732) (lf 1140957193) (lf 1140957193)) (lf 8855301943827497320592) (lf 52232641372183) (lf 8523833403)) (node (node (lf 6789122479188201341064) (lf 10469531676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184553) (lf 9298167940976811278492) (lf 3293443)) (node (node (lf 88521223381137) (lf 12214362166) (lf 88521223381137) (lf 88521223381137)) (lf 140200551866543) (lf 57731273498697) (lf 3391789)) (node (node (lf 58827831877675) (lf 117661166649416) (lf 58827831877675) (lf 58827831877675)) (lf 5436448781) (lf 110621361574202983892762670) (lf 3277151)))) (node (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 126458065109076) (lf 4228259887) (lf 4228259887)) (lf 62127843418185) (lf 1007699)) (node (node (lf 1220629) (lf 1695879) (lf 1220629) (lf 1220629)) (lf 169328347742228) (lf 8120967253) (lf 69827243663455)) (node (node (lf 10478164980977407000588) (lf 11274936360) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 139100906021045) (lf 6510321745) (lf 3260687)) (node (node (lf 24741763391493) (lf 117660227125306) (lf 24741763391493) (lf 24741763391493)) (lf 1613893) (lf 7315742763) (lf 3359035))) (node (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (node (lf 62125695688749) (lf 138553498501216) (lf 62125695688749) (lf 62125695688749)) (lf 5839167571) (lf 8121147447)) (node (node (lf 117110136348821) (lf 16912539772) (lf 117110136348821) (lf 117110136348821)) (lf 105015777091751) (lf 14967087323) (lf 17114800369)) (node (node (lf 6375596059) (lf 11543371820) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 57731139018789) (lf 3162395)) (node (node (lf 88859811084653856798556166) (lf 131954281152576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98531217821735768159698950) (lf 62129722662957) (lf 3342661))) (node (node (node (lf 385041) (lf 3506557) (lf 385041) (lf 385041)) (node (lf 106114751783085) (lf 139654889193596) (lf 106114751783085) (lf 106114751783085)) (lf 121510330785989) (lf 16577781943)) (node (node (lf 118209782210711) (lf 125354526933016) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719513) (lf 68725718491165) (lf 1144052860462170336)) (node (node (lf 35736342732825) (lf 12080242740) (lf 35736342732825) (lf 35736342732825)) (lf 69823216672799) (lf 108203214782563847118798886) (lf 3227943)) (node (node (lf 10920940892388331929636) (lf 15435874371) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 630851) (lf 139104396091565) (lf 3195219))) (node (node (node (lf 5435957257) (lf 11543830572) (lf 5435957257) (lf 5435957257)) (lf 3959857203) (lf 999917328870719638) (lf 17114816747)) (node (node (lf 828750302635278472) (lf 116558702215196) (lf 828750302635278472) (lf 828750302635278472)) (lf 9150449853405433594024) (lf 69825498701911) (lf 3416479)) (node (node (lf 106113677861009) (lf 116560447045686) (lf 106113677861009) (lf 106113677861009)) (lf 35738356162593) (lf 62129454243881) (lf 3178801)) (node (node (lf 102816082665643) (lf 131954818023496) (lf 102816082665643) (lf 102816082665643)) (lf 7315496973) (lf 1974385) (lf 3514795))))) (node (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 59926672416811) (lf 14228774996) (lf 59926672416811) (lf 59926672416811)) (lf 13758931085) (lf 13577312605488510992464)) (node (node (lf 10805715081) (lf 12482723847) (lf 10805715081) (lf 10805715081)) (lf 3691405331) (lf 6510272597) (lf 1711436586065690716)) (node (node (lf 10404368998033204142098) (lf 131951865233436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7010609527555859234970) (lf 140202833862871) (lf 3383707)) (node (node (lf 8265006124671490523280) (lf 131953610063926) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1441187619047604256) (lf 62129454227529) (lf 3375413))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 123159664394326) (lf 7449468967) (lf 7449468967)) (lf 62127843385361) (lf 2056439)) (node (node (lf 29139004497941) (lf 15033171975) (lf 29139004497941) (lf 29139004497941)) (lf 103366241173652) (lf 8120967241) (lf 14093884496544902398014)) (node (node (lf 6936696433977169445004) (lf 126455112319016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557138589) (lf 1013431976714698912) (lf 3178773)) (node (node (lf 29140078338053) (lf 136351925076026) (lf 29140078338053) (lf 29140078338053)) (lf 55531042021381) (lf 15906726059) (lf 3375425))) (node (node (node (lf 900803498022609030) (lf 3449251) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055115281) (lf 138553766936676) (lf 26941055115281) (lf 26941055115281)) (lf 14698586323) (lf 7986798647)) (node (node (lf 30238247673875) (lf 98966247473176) (lf 30238247673875) (lf 30238247673875)) (lf 7010591510958326464662) (lf 68725987057755) (lf 17114603713)) (node (node (lf 12819112095) (lf 126455380754476) (lf 12819112095) (lf 12819112095)) (lf 35738356211759) (lf 13134568224772871192612) (lf 3326235)) (node (node (lf 127005875364007) (lf 13423370312) (lf 127005875364007) (lf 127005875364007)) (lf 1646665) (lf 68726792429613) (lf 3162443))) (node (node (node (lf 1302673) (lf 3441023) (lf 1302673) (lf 1302673)) (lf 132503030833321) (lf 117112082825364) (lf 2056315)) (node (node (lf 1677910037) (lf 139648178307096) (lf 1677910037) (lf 1677910037)) (lf 106115288703145) (lf 139103322218709) (lf 3162371)) (node (node (lf 53330676293657) (lf 126455917625396) (lf 53330676293657) (lf 53330676293657)) (lf 106115691372703) (lf 135255904018598) (lf 3424553)) (node (node (lf 101166882300070) (lf 16644595832) (lf 101166882300070) (lf 101166882300070)) (lf 12175328519692063703106) (lf 69826572574823) (lf 3424597)))) (node (node (node (node (lf 872488965) (lf 3424615) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786243596) (lf 15435874383) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 778319) (lf 13577312604388730732592)) (node (node (lf 14027202705) (lf 548871) (lf 14027202705) (lf 14027202705)) (lf 12550856883) (lf 6510272585) (lf 1711436586065690716)) (node (node (lf 119857371906203) (lf 98967321215016) (lf 119857371906203) (lf 119857371906203)) (lf 9224227823600260169882) (lf 1843297) (lf 3178765)) (node (node (lf 6644097059) (lf 105565599039546) (lf 6644097059) (lf 6644097059)) (lf 565315) (lf 57731139051561) (lf 3506485))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 132506252353741) (lf 2056371)) (node (node (lf 46731190509573) (lf 15435874311) (lf 46731190509573) (lf 46731190509573)) (lf 65425170161703) (lf 12691900407449786155080) (lf 17114718399)) (node (node (lf 1302559) (lf 139649252048936) (lf 1302559) (lf 1302559)) (lf 103915996946589) (lf 7181492323) (lf 3227927)) (node (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (lf 125908377247941) (lf 68727060930667) (lf 3506497))) (node (node (node (lf 24740957888517) (lf 3187075) (lf 24740957888517) (lf 24740957888517)) (node (lf 62125695672337) (lf 138553901154406) (lf 62125695672337) (lf 62125695672337)) (lf 5704933397) (lf 16712130791)) (node (node (lf 47832446984211) (lf 10201096216) (lf 47832446984211) (lf 47832446984211)) (lf 9076653869361651826838) (lf 68725718605853) (lf 16980517089)) (node (node (lf 12819095703) (lf 139649520484396) (lf 12819095703) (lf 12819095703)) (lf 69823350956063) (lf 15839568068) (lf 3178785)) (node (node (lf 1384489) (lf 14228676692) (lf 1384489) (lf 1384489)) (lf 99135754491495030974873608) (lf 110016824881924623630434348) (lf 3293515))) (node (node (node (lf 1433759) (lf 10200743943) (lf 1433759) (lf 1433759)) (lf 106114751733905) (lf 6376054867) (lf 8389615675)) (node (node (lf 10330320810210796666888) (lf 100066027552796) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614280873) (lf 139103053717661) (lf 3252619)) (node (node (lf 106113677910173) (lf 139650057355316) (lf 106113677910173) (lf 106113677910173)) (lf 105015911309487) (lf 1108016365720617126) (lf 3260715)) (node (node (lf 101166882300040) (lf 17047249022) (lf 101166882300040) (lf 101166882300040)) (lf 1053962173398220994) (lf 69826438324271) (lf 3178845)))) (node (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025420) (lf 117661971955796) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1827023) (lf 974947)) (node (node (lf 5570207763) (lf 13422362631) (lf 5570207763) (lf 5570207763)) (lf 169328347856916) (lf 5839069209) (lf 16980353213)) (node (node (lf 51129505521691) (lf 11274838056) (lf 51129505521691) (lf 51129505521691)) (lf 139101174472891) (lf 6510338129) (lf 3162383)) (node (node (lf 29140078338083) (lf 12482895930) (lf 29140078338083) (lf 29140078338083)) (lf 1614019) (lf 66527500509225) (lf 3424567))) (node (node (node (lf 40134926016521) (lf 3424627) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583343) (lf 126458870415456) (lf 16040583343) (lf 16040583343)) (lf 8855446076609906966728) (lf 8523817079)) (node (node (lf 99516339658901) (lf 16643981319) (lf 99516339658901) (lf 99516339658901)) (lf 11437512780695877238806) (lf 6241869851) (lf 17114833137)) (node (node (lf 6375612447) (lf 11543273516) (lf 6375612447) (lf 6375612447)) (lf 9298023808194401697964) (lf 59930430972003) (lf 3424537)) (node (node (lf 56628540153895) (lf 123158187999296) (lf 56628540153895) (lf 56628540153895)) (lf 1630279) (lf 68726792478765) (lf 3195205))) (node (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446929) (lf 139654083887216) (lf 62126769446929) (lf 62126769446929)) (lf 5704818709) (lf 17114783959)) (node (node (lf 100615985504407) (lf 116558433779736) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974297) (lf 68725987057693) (lf 16712081601)) (node (node (lf 35736342749213) (lf 12080144436) (lf 35736342749213) (lf 35736342749213)) (lf 69823216705583) (lf 61029942616103) (lf 3178789)) (node (node (lf 57727649128487) (lf 15033983072) (lf 57727649128487) (lf 57727649128487)) (lf 110514207752328) (lf 139104127639725) (lf 3244369))) (node (node (node (lf 3288473613) (lf 11274616839) (lf 3288473613) (lf 3288473613)) (lf 8855301943827497287824) (lf 103367511432038389123694614) (lf 8255135803)) (node (node (lf 720660063086346376) (lf 13087506460) (lf 720660063086346376) (lf 720660063086346376)) (lf 136902151184537) (lf 9298154428528259072156) (lf 3318163)) (node (node (lf 106113677893785) (lf 13087719478) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866527) (lf 57731273498665) (lf 3440941)) (node (node (lf 10994520702001000833058) (lf 123158724870216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7315497029) (lf 140203907735783) (lf 3318163)))) (node (node (node (node (lf 1105927) (lf 3260783) (lf 1105927) (lf 1105927)) (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 62128917192781) (lf 1007667)) (node (node (lf 29138736029715) (lf 14227767303) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447573) (lf 6510256153) (lf 69826975096895)) (node (node (lf 10478164982626875768844) (lf 116559507521576) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 103916399599773) (lf 6510321697) (lf 3293455)) (node (node (lf 55528357437477) (lf 123157785346106) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 7449960547) (lf 3391803))) (node (node (node (lf 110511187435657) (lf 3277175) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416622121) (lf 139653010145376) (lf 35737416622121) (lf 35737416622121)) (lf 6107603027) (lf 8523800679)) (node (node (lf 98966516727957) (lf 17046757502) (lf 98966516727957) (lf 98966516727957)) (lf 135802505339063) (lf 14832853203) (lf 17114800353)) (node (node (lf 4228112407) (lf 116559775957036) (lf 4228112407) (lf 4228112407)) (lf 35738356244535) (lf 59930162274341) (lf 3195163)) (node (node (lf 88859811120685952352403462) (lf 136352327729216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 127008023060679) (lf 68727060930637) (lf 3211591))) (node (node (node (lf 385031) (lf 3539325) (lf 385031) (lf 385031)) (lf 132503030849709) (lf 117112149942421) (lf 16577650871)) (node (node (lf 819742003801809030) (lf 126454038577176) (lf 819742003801809030) (lf 819742003801809030)) (lf 136902151184567) (lf 105180088500219139439820828) (lf 1144052860462170304)) (node (node (lf 35736342732817) (lf 116560312827956) (lf 35736342732817) (lf 35736342732817)) (lf 96114251522628260181950494) (lf 108202919607636519910162470) (lf 3309863)) (node (node (lf 10920940888539839889416) (lf 15436636262) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 745549) (lf 139104127590573) (lf 3227987))) (node (node (node (lf 3288604689) (lf 12080021511) (lf 3288604689) (lf 3288604689)) (lf 3557187619) (lf 1108007568553951382) (lf 17114816699)) (node (node (lf 828750302635262088) (lf 117658213859356) (lf 828750302635262088) (lf 828750302635262088)) (lf 1531963) (lf 69825498701855) (lf 3449251)) (node (node (lf 123705863905425) (lf 117659958689846) (lf 123705863905425) (lf 123705863905425)) (lf 1441187619047604256) (lf 66527500755017) (lf 3244337)) (node (node (lf 129205167038635) (lf 136352864600136) (lf 129205167038635) (lf 129205167038635)) (lf 14027432133) (lf 62129856946225) (lf 3539297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe0252fc62b0541 0x15cc5254a61849a 0x15e45214a638b0a 0x2602531ca631482) (w 0x118a532c97f0922 0x15e44c34a67875a 0x124450c4a69930a 0x12ac46c4a6b942e)) (q (w 0x12544fb4a6d8922 0x129c4fa4a6f944e 0x29be537849114e3 0x29ce0dc85e90ab9) (w 0xaca53ac2ed0541 0x29de0db855d0c42 0x25a453cc2ef0cc9 0xc941504a7b9252))) (q (q (w 0x1c5c427877c94fb 0x29fe031825b0efb 0x210c540c8570f11 0x2a1642b88429507) (w 0x2a263318a8790aa 0x1bec37c4a8b8d12 0x19bc34446f98016 0x2a3e37f878a951b)) (q (w 0x1f2a548c5ab0a99 0x2c1f386ed107a 0x2a562ec854c9527 0xad23f2c8570fc9) (w 0x1c143d84a97818a 0x2a6e13d82969533 0x1e3454ec82f1011 0x1bb2550c543153f)))) (q (q (q (w 0x1bbe00586ed8dde 0x18c37588510e31 0x211c3d54aa38016 0xe0c553c845154b) (w 0x2aae16b82a49553 0x271e44c89c70019 0x1e9c3c9c8630f25 0xdfc557c2b3155b)) (q (w 0x2ac63238245036e 0xa92559c8631019 0xa2c16b8ab58176 0x2ae605b82a4956f) (w 0x1ea442ac85710a9 0xa5a55ec3831577 0x2a3c42c4abf84fa 0x2b0e0d182949583))) (q (q (w 0x1532562c03d03d9 0x1c144264ac78bb6 0x2b2e0d482949593 0xa52566c0570121) (w 0x1bec3904acf8336 0x1c863e186fb80c6 0x85a568c2ed0551 0x188415b4ad380ae)) (q (w 0xa9a56ac6470aba 0x20cc3124ad7817a 0x2b6e383843b15b3 0x1a2a56ec17f00e1) (w 0x122c4fa4adf89b6 0x20cc431885295c3 0x1cd2419c6250d16 0x11ea39ac78910ae))))) (q (q (q (q (w 0x1c143c84ae3888a 0x2b9643187a68f23 0x15aa573c4470c65 0x211c3cb4ae9838a) (w 0x11fa575c8670f2f 0x1c144364aed888a 0x2bc627c86a295df 0x2112579c15d0711)) (q (w 0x19ec3194845908e 0x2bde14582a095eb 0x2be6407884710cd 0x199257dc86310c1) (w 0x1a5c1544afd8c52 0x1e6a580c46515ff 0x1944332479b8e0a 0x2c1631882a49607))) (q (q (w 0xca41544b0788ca 0x211c4074b098176 0x2c2e3298664901f 0x2bbe3d88aef0d4d) (w 0xe1c572cae510c1 0x2c3e18e82a0961b 0x2b943524b118516 0x2c5657d88269627)) (q (w 0x159258bc8551051 0x11142404b198b4a 0x2c763d483889637 0x1fea58fc2f10cc9) (w 0x2aec1c447fb8ffa 0x2c8e27384649643 0x1532592c4e908c9 0xb641524b278baa)))) (q (q (q (w 0x21443e44b298516 0x2cae03183e70e32 0x209a596c3550d4d 0x1e4c3b14b2f90c6) (w 0xcfc5584b31856e 0x1cae427872a9563 0x1a92599cb130701 0xbb40f545598ab2)) (q (w 0x2cde05d80fa966b 0x2ce617482ed1229 0x1dba59dc18101f9 0xaa23b7c7431042) (w 0xeb42a54b3d8176 0x264c444800c967f 0x201e42388069327 0x1c25a0c3ad07ad))) (q (q (w 0x25aa503c8a1140e 0xf625a1c2f905da 0x15cc3314b458862 0x2d2614682a0968f) (w 0x246648c88790019 0x24c45a5c5df0a99 0x2d3e1d68550969b 0x1ea23b6c8510ed9)) (q (w 0x279c0064b519502 0x278c00649e79172 0x215c3ba49e3916a 0x1cfe428873e8eeb) (w 0xefc2b54b538e5a 0x22344d7800c96ab 0x1ec45648662935f 0x2b262ef8b3e8f63)))))) (q (q (q (q (q (w 0xf641eb83ff0871 0x2d6626b811e96af 0xf641eb83ff0769 0xffe37b8732876b) (w 0x183a37bc3970aa1 0x152440286fd1052 0xe5c1cc83d68e67 0x2d7642b880496b7)) (q (w 0x24e40064b5f9052 0x984038493990fa 0x2016542880484c3 0x216c3bcc82f0ef1) (w 0x1d36382874c950b 0x2d86209841507b1 0x3d25b1c7010f19 0x193c2b340c38186))) (q (q (w 0x51e0a3807096cb 0x1512167c62b059d 0x2da614c8b67953e 0x15125b5cb5b0019) (w 0xa625b6c5290ae6 0x23440064b6f84f6 0x20bc42d48d190e2 0x83c542868896e3)) (q (w 0x193c32883c4950b 0x1a2a5bac66516e7 0x1a2a5bbc45b0c3a 0x1bdc0064b798cde) (w 0x1ec63d883888def 0x2dee33485c70d11 0x12024acc9590019 0x2ad25bec3bf0cb6)))) (q (q (q (w 0x1c044244b7f85da 0x2c725c0c8090cc6 0xa7437ec7890dfa 0x2c7619882a08f13) (w 0x7ba5c1c1c503d5 0x16ac59f4b8584ce 0x2e265a8829c970f 0x198a3a4c8570e91)) (q (w 0xbc5ba4b8b9506 0x2e360bc80fc96eb 0x325c7c26303d9 0x2e407d48a19142) (w 0x2e4e1b082ca9723 0x214a406cb2f1019 0x21d40064b2f95f6 0x2e565c08b6c90eb))) (q (q (w 0x21d24acc88112b1 0x273c450487591ee 0x12ec25b85209143 0x22a44eb800c91ef) (w 0x11aa4ebc179139f 0x16740fd4b97875a 0x3da5ccc20b041e 0x21843534b9b8172)) (q (w 0xdcc16547078e0e 0x2e7e27e86a6973b 0x13bc5d0c44508c9 0x325d2c0b91747) (w 0x2d2c4b2497792ee 0x272e4e5800c974f 0xc223a5c7030e95 0x1f241f34ba986de))))) (q (q (q (q (w 0x2eb62f386069757 0x10fe21f84cb08b5 0xc2a5d4c1fd1751 0x1c45d7c10b06e2) (w 0x187c3454bb19752 0x190c1aa82b49767 0x21643f48b76976b 0x1e2c3c786ff0e06)) (q (w 0x1c0e42387e68dff 0x188c345845b10b2 0x134437f829b0c3e 0x25ac0d18a448dff) (w 0x151454f82948fcf 0x2a7e30d861f0fd3 0x2dde30c861f0d4d 0x1aa25dbc6750601))) (q (q (w 0x1432354c6ab0c2a 0x1502355c14d0986 0x61a5dcc59b0b3e 0x29da0c1c18300ce) (w 0x190c1a585e70afa 0x8dc1188308830f 0x2162118c5a50bf6 0x19a43444bbb908e)) (q (w 0x95c214860e977b 0x2f062948542977f 0x1aa25e1c27d0529 0x12025e2c5e709fa) (w 0xf9a5e3c0db077e 0x198a374c6e90f8e 0x10c0f74bc98c6e 0x9c45e6c2f31797)))) (q (q (q (w 0x2f461df8564979f 0x1c25e9c1c50acd 0x1e4c429426384c6 0x2184431878697ab) (w 0x2f5e1a5838090c3 0x15325ecc0d700e1 0x213c39345d38ba6 0x1c9e00580b50dce)) (q (w 0x1e8a5edca870d11 0x18c1af871d1042 0xa3c1b0830a86bf 0x2f76055829c8f47) (w 0x1443e3884f0e1d 0x1f1e20f842907ce 0x1a225efca830529 0x77a5f0c1671642))) (q (q (w 0x2cca2c1c1b70b06 0x772599c61f0c32 0x1a225f1c577036e 0x2f9e2a18be58c36) (w 0x197c50e848b1455 0x9415b4be98cba 0x2aec1c04beb8046 0x19bc19f868917db)) (q (w 0x191c0db82b297df 0x2fce3278b5497e3 0xb325aac65b16a9 0x5cc56e4bf581b6) (w 0x2fde13e8ace95bb 0x1a3e347861b0a85 0x1ce22a7c5db0a9d 0x22fc00647398ffa))))))) (q (q (q (q (q (q (w 0xd4415949ef93de 0x1bcc3e643518366 0x1f363f886f387ce 0x27ba0cec19d03c5) (w 0xb8416546798cf2 0x36c1654bf981b6 0x2ff6129838897f7 0x2ffe29485bd0a85)) (q (w 0x1522600c2f90cc9 0x1202601c3a10b0e 0x18b43138c0581b6 0x30262948540980f) (w 0xe0a605cb5d0ec9 0x1f2c1f34c0d82ba 0x2a9655287668f97 0xa9a607c1e3070e))) (q (q (w 0x211c3b34c11816e 0x2a9655281e28ecf 0x1c5a609c1c50591 0x305603187d3109e) (w 0x2fc2380c7010ed1 0x44260bc7ab0f2e 0x59c51f414d829a 0x306e05e82a29833)) (q (w 0x2ec1514c1d8666 0x3086294855a983f 0x1c640314c238772 0x1c16382873a8e33) (w 0x1a2239bc8470e6d 0x2dc4404473b8b72 0x9643be80629013 0x9a412e80708efb)))) (q (q (q (w 0x32c32482b484d3 0x309658b860e96e3 0x6bc0f04c278d12 0x1da65b187689853) (w 0x2dba5b1c3a11811 0x31c5514c098346 0x9ec14a4c2b8192 0xdfc5568b70985b)) (q (w 0x2a4a1bfc33f0506 0xf5a298c52f0a62 0xc6c1504c2f8086 0x30ce40485429863) (w 0xaa261ac1c103cd 0x18c42334c37864e 0x18c41534c39854a 0x119a61ec4671877))) (q (q (w 0x8cc0a34c3f87a2 0x11aa0a3c2cd0596 0x13bc2324c4189d2 0x311631484629887) (w 0x1a62623c27b056d 0x302c2a14c498b56 0x312e294857717c6 0x78a626c1af05a1)) (q (w 0xa9a627c1a30b12 0xe0a628c28d0632 0x31565b88c53955a 0x1cd614b873501dd) (w 0xaa23e8c7d107cd 0x135c3454c5785ce 0x199262dc66f18b3 0x2acc3b14c5d8c9e))))) (q (q (q (q (w 0x28cc324898c8ec7 0x318617782a898bf 0x294652886471319 0x120424184490a19) (w 0x19542fb856498c7 0x1c3641e870c98cb 0x319e0e2804303d9 0x2a3dcc83d0f71)) (q (w 0x4b2373c84f0dce 0x1a9a634c05702ea 0xb140f64c6b8cd2 0x17e62fc8566858b) (w 0x31b606284f908fd 0x1a2a637c39d07b5 0x1c23c5c78b1776 0x31423f4bbb9112))) (q (q (w 0x31ce3c5829698e3 0x198a63ac1c516a9 0x274c0064c778b26 0x31e601580db13a7) (w 0x26c263acc7511a5 0x12844694c7b8942 0x31fe01e809098fb 0x3f2640c09d052d)) (q (w 0x9bc1304c8381b6 0x321624589b484c3 0x2262643c8590d15 0x27ea644c8790b2e) (w 0x249a645c91b0b02 0x322e64585970afe 0x2b3a646c4a11235 0x66c4924c8f84f6)))) (q (q (q (w 0xd940384c918352 0x196c5e8436586ce 0x2bc62f18af09927 0x196c1df85650906) (w 0x100c20083d2992b 0x325e02180fc8803 0x12fe25f84bd08f5 0x271a64cc63713dd)) (q (w 0x19a43c54c9b8942 0x277e4ef800c8f17 0x32524bbc88512ed 0xfac0064c9d81b6) (w 0x2b3621a8acc87d7 0x267c4d584fd1339 0x18ec31e897e9357 0x12742458a26993f))) (q (q (w 0x328e13d8bf09943 0x236a652c1a31289 0x15b2653c49d094a 0x32ae0d78ca98bc6) (w 0xc1e186862f060d 0x1582186c1af16a9 0x208438e462f88ea 0x32b601880f68e3b)) (q (w 0x120a657c6e90f69 0xaca658c65b077e 0x19a43454cb3835e 0x11f43148482996b) (w 0x120e245899c88fb 0x19a465bc4c50d15 0x32ee0588abe9973 0x2cee01580291675)))))) (q (q (q (q (q (w 0x32f606c850908f9 0x1d3a65fc0b118e5 0x27da660c717109e 0x18a661c4a1093a) (w 0x6bc0f64cc19982 0x331e0d78566998b 0x332628185011655 0x27ba665c4a11329)) (q (w 0x10c5c2436386c6 0x333e0d18a42999b 0x2372668c5f70ad9 0x1a1a669c8c30346) (w 0x33563348bc9150e 0xc7c34081ff0611 0x19745e941ff851e 0x335e02180fe97a7))) (q (q (w 0x2eea66cc5931791 0x36c23e49999332 0xac01480c29777 0x22fc32c82d08187) (w 0xa7266dc02b005a 0x337e3458cdd9582 0x338632f80dd0595 0x338e24584a511b1)) (q (w 0x1d4a672c4f908f5 0x149a3c0c7811042 0x214440e4ce78862 0x1f261f385f30f92) (w 0x41c00586ed0e81 0x1d0601f8acc8ddb 0x1c2566c6810611 0x2b6212fc26d04be)))) (q (q (q (w 0x13e43834ad990c6 0x33a631085428e0f 0x1e823cec8630f39 0x164c52147a18f66) (w 0x2740944ceb8b1a 0x1e7c42b886499db 0x1bae375800a99df 0xa0413f81a10ddd)) (q (w 0x32fe26d8cbe99e3 0x3238ec71d00c5 0x14a42ae49db93b6 0x105c3554cf38bce) (w 0xf0e1cc83c28d57 0xf121e0c3990781 0x10642fd43c58732 0xece1cb83b28bf7))) (q (q (w 0x29aa20bc4170a19 0xb40e6450d9942 0x72601681c8839b 0x37a0e5c02d0395) (w 0xac07040df8056 0x10de209843681c3 0x11a209c4130871 0xa402240478052)) (q (w 0x1260148048808b 0x2dca1d8c3970761 0x8c06944398732 0x35601180d481a7) (w 0xeea215c40b0855 0x9c1de43bb804e 0xee010803a877b 0x14121d4c38f0751))))) (q (q (q (q (w 0x10442fa4505881e 0x17ce20885f28beb 0x14ca216c40b0859 0xe4c2214533872a) (w 0x6f601281bc8887 0x6fa0ddc0250375 0x10c59a41bf804a 0x2cd61418bb494d7)) (q (w 0x2f025b9c28f1751 0x191c5394ba98ae6 0x2d1e31c8b4694e7 0xed25bac39916e9) (w 0x106411843b596b6 0x10661ca85308463 0x2ec2298c4110f91 0x102c3e347c9851e))) (q (q (w 0x2d6e0118c2a8f8f 0x1abc2d286110bf5 0x1bc6378800a9763 0x18a005c6f50015) (w 0x1c5c03146f58e36 0x18e38f80628e2f 0x21238dc7250109 0x1f3c1f340858e46)) (q (w 0x1c7e3ee844287cf 0x110a391c7e10885 0x200429944438fbe 0x1c9640b85a28a67) (w 0x18922d1c8150b45 0x20dc31247cf906a 0x189641c86248fbb 0x192a3efc83f0c95)))) (q (q (q (w 0x218c2d1464b9076 0x1f8641788108b47 0x212400c82f1059 0x20bc3924085905e) (w 0x1f163fe87c48e4b 0x1c6a3f5c7fd0fd5 0x215c3cf471b8ffa 0x1f3e42b87ce8f3f)) (q (w 0x1dea3eec8470fb9 0x1ecc3b5477b8f66 0x1cf6427873c8ed7 0x1c4238bc84f0e2d) (w 0x21443db471190a2 0x1ede42888188f67 0x2eaa375c8510dd5 0x214438f47fd90a2))) (q (q (w 0x1f0641e87c08e3f 0x1d72397c83d0e5d 0x20f4221475d907a 0x192e41e864a8887) (w 0x207a3ecc8210fb1 0x208437848119042 0x1d163fb87448de3 0x1eea3aac7f70ea9)) (q (w 0x1fdc00547bb8fee 0x18e3fb80628017 0x1c521f3c7f707cd 0x1e9439447158f4a) (w 0x1d1e3d287468e53 0x1dca3b0c7a50ec1 0x1e943c247738f4a 0xe5e1cb800c8f0b)))))))) (q (q (q (q (q (q (q (w 0x321f4c3e90019 0xfb4006439b8736 0xe361c6800c87db 0x321ccc3990019) (w 0x272400647a59122 0x364f5800c8fef 0xeea1f7c89507dd 0xe441de43bb8722)) (q (w 0xeee20683ba877b 0x272a1dec40d0779 0x10541e1440d913a 0xf0620a83c08787) (w 0x10e21e2c4150789 0x8dc5d84439882a 0xe36449838c902b 0x1e921ccc02f0731))) (q (q (w 0x226c3fb47a5803e 0xfbe44e83ee8fef 0x277a40bc8ad13b5 0x22944e948199162) (w 0x3645e800c903f 0x2ac220ac41516e9 0xc7c3e448218506 0x1f2c2e281ac8f93)) (q (w 0x1d5e37386ef0eae 0x11a2416c40d00e1 0x9ec1594469872e 0x20d613d82b4905f) (w 0x20de47481a31205 0x1f2a41cc62d08cd 0x1a2426784dd0cd6 0x16e4494483b8d22)))) (q (q (q (w 0x14b456c483d924a 0x1f4437987230df2 0x1bba391c4fb09fa 0x24241fc27f0502) (w 0xf0a21ac03f086a 0x211e23e847f0cb6 0x213e25584a711a5 0x213c46d84ad13ed)) (q (w 0x215e540879490a3 0x218e13d8835052e 0x29b4513849911b5 0x225625588d09123) (w 0x126440f489d939e 0x19740e549c991a2 0x272e14782c70596 0x274e13282f30715))) (q (q (w 0x97413480d71395 0xc4c16e89d30716 0x1fdc551425d86c2 0x1bec3fc4269871a) (w 0x12cc282807f1397 0xe0c1c0868b026e 0x2bec54c885518d6 0x19a4420884d1086)) (q (w 0x277e18f8ad293b7 0x27ae12185af1655 0x2a8a558c62d08c9 0x248a569c91d122e) (w 0xaca5baca350b1a 0x6bc5f94bab8c86 0x2ed632182b31763 0x15442a684050761))))) (q (q (q (q (w 0x193c3288a2a8763 0x32862d285fa9857 0x27fc50086cb13ed 0x2d543218cb299eb) (w 0x1ad45138a37147e 0x1234141849f0d96 0x1afc5da8a5c9967 0x32cc5188a3d149e)) (q (w 0x32ce141849f091a 0x296c32186750d4d 0x296a67bc4f90a0e 0x11f435c80c5166a) (w 0x28ec52683bf19ee 0x33d46598a59145e 0x1234251833f1042 0x1e9c57d8793093e))) (q (q (w 0x2086122815d0712 0x269c4d486cb133d 0x239a410c49f1042 0x234c46c86b5176a) (w 0x1b2c46d849b090e 0x1e9c3c98bf111be 0x238c141833f0702 0x91441088e51196)) (q (w 0x127c36589429043 0x20844a5894d118a 0x127c36589229043 0x2084461892d1256) (w 0x127c36589009043 0x208448488c11216 0x269e0cf8bfe9043 0x2ed624f86cb1301)))) (q (q (q (w 0x20844c4898b1192 0x92430748219142 0x32ce0d88b5a97ff 0x238a67acb031461) (w 0x33de47288cd0d9a 0x33e636686cb136d 0x33e44e086d91479 0x208467b849f13ce)) (q (w 0x12ec37648219142 0xc0c35381f319ef 0xa0c3218675176e 0x32ce0d98cb283e7) (w 0xaca67dcca90d49 0x190c1418b351966 0xaac4104cfd86aa 0x33fe57d86a49043))) (q (q (w 0x27ca680c2450701 0x341650c8d038952 0xe04181879f0f51 0xe642404d07848a) (w 0x128c4fa4d098736 0x2fc40628c2b1a12 0xcfc1418b3516e2 0x59c12983869a13)) (q (w 0x34044a189491a17 0x16542d5860e9a1b 0x295c34c8245084a 0x19e44a78a3f1406) (w 0x1e4c1998d051a12 0x34343d688010f4e 0x10a4282494f867e 0x17cc01a8163010a)))))) (q (q (q (q (q (w 0x1cfc408871d0fe6 0x4ac083804b0e86 0x2edc08084bb03ea 0x19d408982451a0e) (w 0x2fcc4a3412b8822 0x6bc0d9812b1282 0x1a9435380c70192 0x19d459a8beb0566)) (q (w 0xa0c5f88b710c86 0x127c51f412b867e 0x253c09581f5944a 0x1eb43c9879d15f6) (w 0xccc19f8d0d0f4e 0x204624f899e8257 0x127c4b1494f9336 0x253c095899f92be))) (q (q (w 0x4ae36586b50d92 0x2640838b5301a5 0x341c0a084fd09f6 0x190c33a8b350d4e) (w 0x1b2c46d86b511ce 0xe043d3879315f6 0x232c1228283067e 0x22c24a7c113118a)) (q (w 0x2dc45f88c2b0ad6 0xcfc1c087a70f26 0x21f444482450506 0x253c095802d005e) (w 0x21f62f185668257 0x253e57d88898d4a 0x2dda501c6c912d1 0x4ac41049ab9356)))) (q (q (q (w 0x2c3b881f88257 0x1740d885a11043 0xacc5db86a5018e 0x1e7457d8b3519fa) (w 0x190c33a87a70f26 0x281447e8a25181a 0xcfc141889f139a 0x13e41db847c96a7)) (q (w 0x28745f98d029a0b 0xe6a683ca19142e 0x342623e847f005e 0x27da686c41f1655) (w 0x289c51b8bf30946 0xacc0d78bf116e2 0x343e141833f0c86 0xacc0d78d07093e))) (q (q (w 0x2fc45b886cb0c86 0x1b2c0fa833f0506 0x342c50f41f58d6a 0x3b40ed4d079432) (w 0xc140fc81b10316 0x1412688c2830976 0x1dc43fa8d11091a 0x5640b180630e3a)) (q (w 0x94c2f585e5070e 0x19d419f88a71472 0x94c4f14d118822 0x1a9c6888167070e) (w 0xcfc32186750d4a 0x28fc6858a569a23 0x1e9c4338d071a22 0x1e4c3cb879f0e02))))) (q (q (q (q (w 0x342e19f87950f32 0x7d2688c0c51669 0x1ad436582031a16 0x159c52541f58d92) (w 0x264c0fa88d09a17 0x208c2f9412b8256 0x16c67e41f580c6 0x1ab42b2405b83e6)) (q (w 0x16f460141f388fa 0x2cd4063805a8d5b 0x4ae095800c80b7 0x28fa080c10119d9) (w 0x1ea41c181671a1e 0xa5c3c38a810f26 0x300e19f827b0156 0x12ec083876f03f1))) (q (q (w 0x3240d981b10b42 0xc0c35386a5018e 0x2bec59a882f176e 0x19d43d387930f3a) (w 0x300c5128d070c86 0x44c36586b50d92 0x2344101833f04f6 0x94c36489068edf)) (q (w 0x2a043d48c0d0702 0x2ac14b4c03867e 0x68435a8b5299db 0x33b447e80a70526) (w 0x80c468876f1806 0x2a04567476f84f6 0x23145a9cd010f52 0x94c36489489807)))) (q (q (q (w 0x2a043d48d010702 0x1ad45124cfd867e 0x2bec05380a900b6 0x1e9c14987930f3a) (w 0x281449f8d010336 0x33f4676889f139a 0x9ec19f876f1806 0x1b5451e405b9326)) (q (w 0xe0c129816714aa 0x2afc54087a90702 0x23944d480ab067e 0x279c095805b1446) (w 0x20bc2f18cc680b7 0x2bac352412b8d4a 0x6cc2f582b30527 0x127c4d9476f8c86))) (q (q (w 0x33f636689ae9807 0x83a683c6270acd 0x77a123c247009a 0x16c67e4d0f8066) (w 0x196c1df856e80b7 0xe42ca81e29a27 0x13ec27f8b2a9a2b 0x7e408383049a2f)) (q (w 0x18c38e87710e86 0x16e02d89e6860b 0x6dc2bb85290ac1 0x16c0064d198c8e) (w 0x18fc2f386a480b7 0x2e7e3208b9e9a37 0x346a68ec39b0c65 0xd1468fc38115ca))))))) (q (q (q (q (q (q (w 0x178c3044d218cea 0x10943994d238b56 0x722399c2490b7a 0x2d540e4c565046a) (w 0xe742a24d25877e 0x15ac11a85fa9a4f 0x127c4c042358aca 0x34ae16c8af69a53)) (q (w 0xb40e383ed0bf5 0x17ee1df8b550aca 0x1ad42fd84a3138d 0xb643324d2d8d92) (w 0xe1c0b389ce9a5f 0xb042404d318d96 0x34c2699c62d0ad6 0x19d41a286a515ca))) (q (q (w 0x25bc4b3863f0bce 0x346a69ac2530d6a 0x34bc69a4d378cea 0x2bbc6984d2d9a5a) (w 0x19d41a2864109fa 0x1b2c4b1896f12c2 0x34b41298d2f0d6a 0x34be33a8b9e9a5b)) (q (w 0x2ed2698c2330395 0x34da5dac8d11a5a 0x26340b38345161a 0x193c32989851302) (w 0x1b2c4688253176a 0x105c23d4bb58d6a 0x2d7c30440dd81ba 0x33e624f8cf89a5b)))) (q (q (q (w 0x204402d88d1176a 0x2c2a02dc6cb11a2 0x16c4f14bb585b2 0x574480405b8d92) (w 0x67c2a14d3582ce 0x19d41a28b9e9a73 0x34f654e85449a77 0x34fe29485770a85)) (q (w 0xe041c483451831 0x306655f8a810f52 0x35061a6834f0de9 0x20426a1c19b0f11) (w 0x1b2c05582531832 0x37424048118d6a 0x20464088cf881bb 0x59c60ccb510705))) (q (q (w 0x26f451c8345157e 0x1b244088a57134a 0x2ac36686cb0d6a 0x33e63b481e29023) (w 0x278a652c19b1949 0xd1460c4d458bba 0x3141684c19957e 0x106c6374d47835e)) (q (w 0x31be30785490062 0x16e468881100b5 0x286a408ccaf0751 0x3032657c93f1696) (w 0x2d4414a4d49868a 0x16e02d88a09a97 0x7726a6cb150c11 0xb4c1504cc7998e))))) (q (q (q (q (w 0xd6435343298652 0x17942d6860886b3 0x183428d86a89a9f 0x16b429585428a37) (w 0x179c31f86a29aa3 0x16e02d89e69aa7 0xe0a6aac75d037d 0x16c0064d5795ca)) (q (w 0x35661a28d3680b7 0x30626adc5bb0f95 0x22c0224d5d8156 0x2462022c3d707a6) (w 0xe943fe405b80b6 0x1a926afcd510a92 0xd5e33a83570bd6 0xd412a84290e35))) (q (q (w 0xe4c1ca8ad88e37 0x104420786a28727 0x4d409b86a69ac3 0x19d40a083589ac7) (w 0x5960b2871a86b3 0x1a6238dc7f30a09 0xd041c04d658bbe 0xd0c1c14d67847e)) (q (w 0x196c6924d6982b2 0xca614583289a4b 0x8a40ee853f0c11 0x3472120c241044a) (w 0x10443064d6b99b6 0x1aec4f74d6d8816 0x35c61a28d009adf 0x78202dc4a500b5)))) (q (q (q (w 0xe0a6b9c1dd0026 0x16c4684d7582c2 0x35de3778d4080b7 0x35da626c33d1899) (w 0x6542a14d778342 0x35ee41f87ca9af3 0x35f61ae835b0e31 0x33b26bfc63d12a1)) (q (w 0x17644f14d8184fa 0x331a6c2c8171b07 0x185c3314cc78bc6 0x362620d85269b0f) (w 0xd146c5c2530701 0x363e0b383829b1b 0x22826c8c5e31925 0x1fbc270405b80b6))) (q (q (w 0x1fbe60a842a89c3 0x3056304860f044e 0x1ff26c9c2890ddd 0x35446af8d958b76) (w 0xd4e1a982b49abf 0x7e26a3cd4703c1 0x6240f04d978b42 0x5641c14d9983c6)) (q (w 0x3676563894c9b37 0x367e01981a503c5 0xad26d0c1630de9 0x672659c2b31966) (w 0x2d2c486419d8066 0x369655383809b47 0x28344ec88ab1655 0x14b62968d789b4f)))))) (q (q (q (q (q (w 0x220a3e9c7d30855 0x16fc3434d7997d6 0x4e41814da989b2 0x1f363e684de9b57) (w 0x25226d6c2d3186d 0xe226d7c907065e 0x2caa6d8c25102c6 0x273a6d9c8a713aa)) (q (w 0xf9c40d4db58db6 0xd1463543e78b9a 0x36de1418bf08b9b 0x1baa6c9cd930601) (w 0x36ee38c8db98326 0x36f611f834d0701 0x2cac0ac834f0705 0x3241a94dbf9b7a))) (q (q (w 0xa0c1a843538506 0x370610f853086a3 0x2b7a098c1310605 0x87c0ee4dc38cde) (w 0x11043e74dc5844e 0x4c41c14dc78512 0x14ac69c41318686 0x36fe6d88dbe9b93)) (q (w 0x2f826e5c6c3139d 0xefc5134dcd848a 0x282c6d94dcf93ee 0x374654886889b67) (w 0x2fc46e9caeb1a6d 0x2dc26eac28306aa 0xd541418d2f15d6 0x2bce1298af29a5f)))) (q (q (q (w 0xa926ebc32f1a55 0x1b6451b4dd98516 0x17041248c269bb7 0x41c3a387d09bbb) (w 0x1d1e18083030b3a 0x15aa6efc3030132 0x34e20e4c64f0392 0x2b045bc4de18b8e)) (q (w 0x379656082949bc7 0x379e2dc81a30d12 0x37a63448b170c0d 0x37ae54e885b0d11) (w 0x7826f6cde10b8e 0x2c5c3044def836e 0x23c26f9cbbd1be3 0x2c843484df5864e))) (q (q (w 0x37e62838ae29bef 0x2ec6284dfb8cae 0xea43d9870a9bfb 0x54255849d0076) (w 0xa1c3754dff879a 0x16f46254e01850a 0x2c6a625c19f0492 0xb32701c65f01b6)) (q (w 0x3722702c28b05ae 0x71c5ec45b58b6a 0xb741b282c90596 0x372630f86a497b3) (w 0x1e62703c3b308c5 0x382e2b18e098fc2 0x383627480b908c9 0x2e2c14b4e0f8c62))))) (q (q (q (q (w 0x6d439083ba9717 0x1f2a390c55d0ab6 0x1c62708c3bb0f82 0x47c09d80530e22) (w 0x6846dd413b8232 0x2e4e1478b929b77 0x384e14683190541 0x385613d834b0569)) (q (w 0x98a70bc34b10c5 0x2c470b426384e6 0x6ac14c42738c86 0x386611782009c2f) (w 0x386e37587bf0775 0x2b8a70ec2ef1c25 0x2aec3444e1f8ca2 0x183c40087ac9c43))) (q (q (w 0x56c1c14e23870a 0x262a713c3491c4b 0x182a714c9710cde 0x154a346c68d162e) (w 0x18c42324b17872e 0x38b654c8d8e9c57 0x211a552caa50711 0x30e2717c0c509f2)) (q (w 0x2c642a64e31872e 0x119420183b29633 0x38ce1298d148807 0x2f5a71ac4450c65) (w 0x38de129834b182e 0x218a71ccad90f0d 0x2d446764e3b8156 0x38fe0d185449c7b)))) (q (q (q (w 0xe1a406c80d0ab5 0x9ec5614e4182ce 0x39162de86089c87 0xe24723cb51052d) (w 0x1832724c1610162 0x1832725c4250b2a 0x68c69f480d901a 0x34362148d0c9a7f)) (q (w 0x11f2726c6730d45 0x2dc1514e4f818a 0x394e3398b2a9ca3 0x346c35486711a2d) (w 0x11142314e558bce 0x16b62d68d5a9caf 0x356e1a68243070d 0x182a729c6711ca5))) (q (q (w 0xccc1514e599522 0x1c5c38780509cb7 0x397e2e982349cbb 0x318c318815319c1) (w 0x156a730c47d0902 0x37a731cd1b0c36 0x391c6c740df82a2 0x120406f847a9ccb)) (q (w 0x334632a8cd09ccf 0x2af2734c0bb1871 0x1c9a735cbbd0696 0xb943324e6d8036) (w 0xe0a738c6531cdf 0x3ac41f8e739a82 0x39d614e82950152 0x27c07586ef1ce5))))))))) (q (q (q (q (q (q (q (q (w 0x35046b1838281d7 0xa5c30c883f0dea 0x39d40d0819301d6 0x2a643c88db11b7a) (w 0x3ae429885f15f6 0x35040f08d991aa9 0x183c0b1842a9ce7 0x179c6114e758712)) (q (w 0x2ec7184c238c82 0x33ce2b88cf29cef 0x15c431f85e71841 0x8cc0a983789843) (w 0xb2a119c47f059a 0x301423e86310d62 0x2cbc5de46b181b6 0x39e642a8bbc965f))) (q (q (w 0x309a73dc44514cd 0x158a73ec5b90b0e 0x8dc1bc4e7f835e 0x1e4414a46af8d5e) (w 0x3a0e57d8c6a9d03 0x3a1614e8cf1052d 0x3a1e2f585e51655 0x2cac744c66b0d11)) (q (w 0x3a22745c24313d6 0xd3c5954e898b5e 0x68c0ee4e8d869a 0x2a7c6f54e8f8b12) (w 0xd7a54fc1a30a92 0xe241c0822502b2 0x1f2a748c1e11b62 0x186c3434e938b66)))) (q (q (q (w 0x30943484e958a82 0x16e40d18bc0984b 0x3a5e67482949783 0x3a4654c876b1d21) (w 0x1bac41f809f052d 0x20fa74cc7190dea 0xa7414a8e9b8152 0x27426284649d3b)) (q (w 0x3a861a78e989d3f 0x1502751c2491849 0x55407a4ea58c36 0x179c1298b3281eb) (w 0xe22753c34b1c6e 0x2caa754c25102d2 0x389c1a38eab82d2 0x2a64756c3810712))) (q (q (w 0x20c426384d50cd6 0x3abe3078c25184e 0x31aa758c6151ba1 0x3ace34585158a2a) (w 0x1e543cb885510ce 0x21647594eb58cd2 0xa543c38a8f15f6 0x9ec75a82b303a2)) (q (w 0xa52759c6430cd2 0x1f2a75ac2b303a2 0x1a2c34483fb098e 0x3ae6336868a9d6f) (w 0x2bec68d4ebb898e 0x3afe05c846a9d7b 0x6bc2f18293105d 0xa4e321856b0aca))))) (q (q (q (q (w 0x1e443cd8eb50701 0xf9a75ac27b1532 0x2b3c1fd85ed0966 0x1a2c3528c6b1c86) (w 0x217c4368a810d12 0x20bc71b8eb50f2a 0xd2c321866904f6 0x217c3454e37836e)) (q (w 0x179c6a64ec19d6a 0x380415b4d4d9a36 0x2f461d8b249d87 0x2caa762c32f1877) (w 0x2f45924ec78996 0x3b260628846964b 0x3b2e3528aeb0571 0x399a766c4bd082d))) (q (q (w 0x3b462228ecf8ca2 0x2b8a0f9c3bf03e5 0x111473340df81be 0x29f61758a7c9da7) (w 0x158406283b70901 0x3b563c98ab3056e 0x1a2a76bc4e914cd 0x2a8a74fc2971d3e)) (q (w 0x1ff276cc1b30362 0x27aa76dc4c709aa 0x363a4f5c2570b7e 0x166c3e64edd95ca) (w 0x31ac35284b307f6 0x21544338bbd0d16 0x218c3ca8797014e 0x190c33480cb16e2)))) (q (q (q (w 0x20245de4edf84f6 0x35362b88d4c9dc3 0x1a22771c1670711 0x363a772c66b0b6e) (w 0x16043314ee78f4e 0xefc7014ee98c72 0x1ec03e860e9dd7 0x3bbe5aa899c9ddb)) (q (w 0x1522778c65b0ad5 0x6643774ef38346 0xa5431085449deb 0x3be605082969def) (w 0x6640d5883f0dd6 0x68c5ef86629df7 0x3bf630b86210b1a 0xef61e784950779))) (q (q (w 0x71432e82e10591 0x3bfe41f8ef8879f 0x3c06283865708f5 0x1bd2781c3470de9) (w 0x2d9c14e4f058eba 0x1194231809d073a 0x150c1fb83a896cf 0x5141314f078a8a)) (q (w 0x7140f680ff01f6 0xefc6fc414585c2 0x2e0e1708b829e13 0x2ef2785c3bf1689) (w 0x1ed41d44f0d950e 0x19745ec46e78dce 0x133c26e8e9297b3 0x9fc5d986ef0d12)))))) (q (q (q (q (q (w 0xa5405080ad0c3e 0x133c75c4e93853a 0x3ae67778994899f 0xb1601e82c501f9) (w 0x1a22777c5e70ab9 0xa62787c66b0b66 0x3c460d18281013e 0x2442789c32f15ad)) (q (w 0xb1a78ac9330336 0x2c6411a42c7859e 0x2ba258cc64f059f 0x19a462c4ae98732) (w 0x79c04481ea9e2f 0x2eb428b86a28113 0x214c57d85710bce 0x1a2a28bc85b1002))) (q (q (w 0x2f561418bf117aa 0x2a8a070c14b01c1 0xdf4180818b0432 0x180c2d1414b82d2) (w 0x1040f7437d9a1a 0x236c24388d88083 0x12345134f1991ae 0x124c50b4f1b893e)) (q (w 0x3c6478d8a191e3b 0x3c6e42a8b7a9e33 0xaa278fc32f1271 0x1b5c51c4f21865e) (w 0x1b5c52b4f23936e 0x18fc6794f258d82 0x3ca61f885469e4f 0x3cae29485710a85)))) (q (q (q (w 0x35f438c84ff0d4d 0x16e47954f2d8c86 0xa401681ec9e5f 0x3cce1cb84629e63) (w 0x3cd636a86d91379 0x3c944e186bd1379 0x16e47708f2e937b 0x26ec12689469dc3)) (q (w 0x26cc126893e9e4b 0x26d412689409e6f 0x288c3648a1e9e73 0x295435a8a569e77) (w 0x28f43648a389e7b 0x3d0669589809e7f 0xa8a7a1c6bf139d 0xcbc6304f458636))) (q (q (w 0x3d1e35a800c98c3 0x37ca7a4cdd7127d 0x3d362b88f4b8b72 0x264a7a7c6c113dd) (w 0x16e46a64f519c26 0x17c43524d4d8cd2 0x11ea7a9c63f069a 0x2bc61df8c9315e2)) (q (w 0x2ef2357c14f0d5d 0x7141664f558b82 0x16a62d4830e9eaf 0x37ae2dc8deb1e5d) (w 0xb327acc6bd13c5 0x119a7adc02b005a 0x202434844038806 0xe7426285411ebb))))) (q (q (q (q (w 0x388a7afc46708ca 0xb22711c167084a 0x7aa0a7c2cd029e 0xe8c5494047808e) (w 0x3c6c472439f873e 0x3d865488bbc9e37 0x159a7b1cf0f1d6d 0x11a7b2c1c50ca6)) (q (w 0xa344c940478112 0xec27b4c2a11ecf 0x16f47954f6b8896 0x18c423d4f6d8352) (w 0x194c5744f6f8592 0x7041b782c89ee3 0xbc1e041c1851e 0x3dce7b88a408783))) (q (q (w 0x37a27bac02d0ded 0x32a43034f779522 0x16f411e86089953 0x13f427d8e10847b) (w 0xd8414782c89c23 0x28bc7018a209ef3 0x12a4247849b11c6 0x54c26084169ef7)) (q (w 0x28842228a2e82a7 0x2a7e2dc8a9e8983 0x25821bec60506f9 0x3832302c95b091e) (w 0x19344f74e0d8c52 0x21c1d680488c9b 0x3df607c846701f6 0x3dfe1d181ab0a89)))) (q (q (q (w 0x2f527c0cac10d21 0x20ba5eac66f067e 0x2b46dc4c5398a6 0x119a7c1c297052a) (w 0xbbc1524f85875a 0x443934f878c56 0x3140aa80f89f13 0x1da63b482949f17)) (q (w 0xf121e1c02f0785 0xbc21c43c5805e 0x3e3605b88d08873 0x3c8a7c7c0bd1141) (w 0x193c2b64f239e6a 0x301632f8c048adb 0x2d8a5e5c2f91795 0x18f433145758aea))) (q (q (w 0x308e2b88c2296c7 0x2b4a0a3cf5b028d 0x197c6994ad390ee 0x37632f80dc9a67) (w 0x7ca79ac1cf00b5 0xe3c37341f38caa 0x2f062be8bc08dcf 0x2d5a708c40f1c21)) (q (w 0x103c68b4b5796c2 0x9a63d2826896c3 0x29da664c40f1991 0x9476c4a778c8e) (w 0x34362058d0c9a2f 0xe7a743c4111d0d 0x1654399439f871e 0x9062c482408e67))))))) (q (q (q (q (q (q (w 0x2bc22fdc65d0bf5 0x35b460a4af18cb6 0xdf6205837c982b 0x1c8a745c2571d15) (w 0xbc2b44723881e 0x19745744ed9805a 0x2c8e2228b229f23 0x38425e3c65f178d)) (q (w 0x67c3994e118722 0x145e31f85168e67 0x25da60ac0251829 0xe4c3914f938516) (w 0x38563218e148e47 0x219c7cacb7717e1 0x1584409880f0f36 0x14a432181b70aee))) (q (q (w 0x3306660816a901f 0x1bba7cbc2dd0595 0x3d127ccc1a10326 0x3a6c7b14f45816e) (w 0x2a0442a829d052a 0x3e6e2638b2a9d37 0x3c3c5de868b0b8a 0x13543484f9d8cd2)) (q (w 0x3ba7d0c5c51f3f 0x401980a901aa 0x3743418ae69f47 0x2b9e147865f088a) (w 0x2494075c0eb0d15 0x28344ec88ab148e 0x3a0c3d34fa591ba 0xd2c4c14fa79b1e)))) (q (q (q (w 0x1cc406a4fa99492 0x25da7d5c71d01ab 0xa3456b4fad8696 0x169c5664faf8636) (w 0x2b363b581e28b4f 0x1a8a7b3cf67054d 0x381a7d8c6a70452 0x2745d04e07888a)) (q (w 0x1cce1d087329f67 0x31da7dac5e71a59 0x201c42285430c2e 0x12407b4fb78b26) (w 0x3eee056883e9f73 0xa7414a82511a82 0xa8a7dec3890706 0x2ecc14b4fbf851a))) (q (q (w 0x2eaa7e0ca8110aa 0x1af45214fc386aa 0x1b0c5294fc59492 0x260252dca5b1476) (w 0x26da4c6c98d0d7e 0x390a4dbc9c30d7e 0x1e224e1c38116a2 0x7ca7e3c0a702ba)) (q (w 0x3f265aa85fb0582 0x193c2b5802f0ded 0x36f47ce4fcb9eea 0x3f3e2dc85489f9b) (w 0x3f46521858f13f9 0x3f442c4859513f1 0x24a42b889269fa3 0x16245254fd3924a))))) (q (q (q (q (w 0x15f45214fd58aee 0x3f4e7e98fd51482 0x3f5e4b48d1b12cd 0x28ca7ecc5b91451) (w 0x28b45148a2b1dc2 0x161c4924a339462 0x2e7a7edc5fd1fa2 0x94c51c4b9f8cd2)) (q (w 0x109473e4fdd9246 0x25a4129890e9fbf 0x3f8e71b89869fc3 0x3f964b489e11496) (w 0x249a7f3c8150acd 0x24b4494892f1dc2 0x333c4b4492f924a 0x3c345e44ccf9252))) (q (q (w 0x2d8c13d8bde9e1b 0x1f4e37487d297bf 0xe1a6aacd551a81 0x146e3d5882b0a36) (w 0x2fd632982e517e9 0x38547f4cc6d0d4d 0xaca7f5c79315f6 0x34fa7f6c6210c2e)) (q (w 0x3de27f7c5891f6a 0x150a7bcc65305be 0x3fc642c8621100e 0x1a927f9c64112c1) (w 0x16345104ff590ca 0x362a7fbc91f1436 0x2f9a589c6691626 0x1e345478a9d10b2)))) (q (q (q (w 0xae430c82b09ff3 0x29040d189668563 0x3fee05b82a88573 0x28e27fecb511535) (w 0x3ffe50f88e1093e 0x400650d80ab11b9 0x25aa7dacfb51e55 0x400e4b2890f0b1a)) (q (w 0x40161c08abb16f5 0x1c2803c4d11bed 0x34b2038c14f0382 0x9342de8f6d0ae2) (w 0x18e45c08f6c9a5b 0x2f6c77450098af2 0x4b6096887497b7 0x2f5c805cabb1779))) (q (q (w 0x9140cd820ca01b 0x40460ae837ea01f 0x1c62809c3ad07a5 0x40563fe823b0496) (w 0x2eaa80bc33d173d 0x21d25d5c27b0696 0x2e045d450198666 0x24c15b4b818ae6)) (q (w 0x406e0d181de9753 0x3f0a6d6c0bd1b59 0x6dc1584fc38506 0x407e0b486faa03b) (w 0x1bd2810c01b107d 0xa8a811c03b0e1a 0xa346085025863a 0x409e19f8d749823)))))) (q (q (q (q (q (w 0xa8a5fdc65f17f5 0xa82814c28b05ae 0x21d2150c28b05ae 0xa2c555502b8172) (w 0x33c66788bdca05b 0x1a2a817c34b1f4d 0x2bec42a86a30966 0x40c633488271052)) (q (w 0x40ce75b809f1f31 0x146a61bc0b7186d 0x3e643e5451b90ce 0x40de33d8698a06b) (w 0xa7281cc0b72051 0x44c0874fbb9f76 0x307e1748c1ea077 0x40f62df84dd0d21))) (q (q (w 0x40e281fc3a50a81 0x108c3075041865e 0x41162df8690a087 0x37ca551c1891545) (w 0x2d8a823c24d0b82 0x12dc74550498b0a 0xc0c1c081310d16 0x412e3ce8a9910aa)) (q (w 0xe22826c0cb1c75 0x41460b4904f84ae 0x2fe632f828f17f1 0x3502829c1991d31) (w 0xcfc1c050558eba 0x40e61999038a0af 0x2d7e2ba8b5f0c0d 0x300282cc2e31615)))) (q (q (q (w 0xa3c166505b8c9e 0x417e1a28382a0bb 0xd3c0d081931d31 0x363c14a8db11b7a) (w 0x41863c88a990c32 0x3c1a831c5d10c11 0x13bc43a4f078c2e 0x28041df8e1ea0cb)) (q (w 0x419e5188a4f1446 0x288448484ef14b1 0x27cc2fd897ca0d3 0x185430c8de68bf7) (w 0x18646a58388a0d7 0x28742fd8a169a97 0x25f427788ee8bf7 0x418442f506d9316))) (q (q (w 0x2ef449e893710f6 0x66c2a685ab0bb6 0x40045d08a28a0c3 0xa3c57a5001813a) (w 0x3064838c99320df 0x41d642c8f60a0e7 0x418414a9077951e 0xdec34d86190dc6)) (q (w 0x3a02830c6850a1e 0x1a2c7d2885f0346 0x1a140e786150c32 0xa5c0d190009d03) (w 0x2b9a7d2c619052a 0x28a450d89f9077e 0x2b9a800c9831482 0x36fa83cc9770732))))) (q (q (q (q (w 0x41e44e888a31412 0x264c8008f0f1142 0x2a3c3d5885920be 0x131426a84c71f4a) (w 0x1a6c07190611d02 0x143c32086430c7e 0x3a0624f84a902ce 0x400606e84bd1e65)) (q (w 0x2df41df802b15c6 0x26242608a2113fe 0x3f52260ca4d145e 0x1e3454e85450d92) (w 0xae45278a410532 0xae614886170c32 0x2b9e1df8ae71da1 0x28b43c685891a79))) (q (q (w 0x28c40d186c90532 0x264c15c8ae71452 0x11941ce809d1832 0x185c30c8a6708c6) (w 0xae6320863f0d36 0x2b9e3208445103d 0x2744bc90731401 0x38c57384650572)) (q (w 0x127c74084c102ce 0x190c320850f0952 0x18d434d86370c7e 0x2b9e1df80dc8573) (w 0x41b448288ff11f2 0x1c447d180529a7b 0x10b43eb87d50e5e 0x1fec08f852107ea)))) (q (q (q (w 0x94c12887390e96 0xa646a5878f048a 0x12a40b386410c86 0x29c732869f069e) (w 0x8c0774fa38c32 0xfd420581d90276 0x47c29083891b62 0x1ce43a587fb0f56)) (q (w 0x66c0d0878f151e 0x1a7c7d18297069a 0x59c30c80a71cca 0x293c5738a0083b3) (w 0x41b469e84ef1462 0x1a7e271800c87eb 0x111451884ef11fd 0x13140ec869f07ea))) (q (q (w 0x190c31f869b0572 0x127c254850f0c82 0x1b242fd41d99d02 0x3a0426081d91446) (w 0x18d428784a9093e 0x190c31f86370d36 0x391c57941d98c82 0x153215cc619014e)) (q (w 0x1da40f143f58d26 0xae466744c18c32 0x17ee0e78291106e 0x279a34fc4a3143d) (w 0xb0465847398c6e 0x10c41e9476996aa 0x34f636589ce95cf 0x302c7194e4783b2)))))))) (q (q (q (q (q (q (q (w 0x3a063658a269817 0x2c62723ce470e71 0x391c0064fa3877e 0x3f562658dbe9c8f) (w 0x28b2830c6d513c5 0x111450c50738daa 0x36fc25884cb01ba 0x275450589811b9e)) (q (w 0x17148308a27114e 0x21645de8cb51e1e 0x41ac14a8a8f0f56 0x190c34d86190346) (w 0x37672381d90c82 0x34726dfcfcb1469 0xefc699802d0576 0x317215dc66517e6))) (q (q (w 0x36a47ea4d3385f6 0x1eac42c8cb51d12 0x185430c8ced151e 0xaec4e34dcf9c8e) (w 0x38c14886351a66 0x285a7e5c37b039e 0x1b545168dcf169e 0x228c50489f51452)) (q (w 0x3746df8fcb13a2 0x241206ec1d90c82 0x41ac15c8a411dae 0x3b5e22286d51496) (w 0x28746e786d51495 0x28ac51b89fb1dae 0x37450789dd115e 0x391c0ec86410c7e)))) (q (q (q (w 0x37425188a081bb 0x3b5e83a8e469b9f 0x2b3c7e5cac71285 0x1b8c30c8ed7151e) (w 0x1a6c723868503b2 0x13146434ed786f6 0xa545b38fd5951e 0x3b5c51a81a30b1e)) (q (w 0x185430c8a27088a 0x391c0ec86410c2e 0x28b20eccdcf01ba 0x68c8358b67088a) (w 0x39cc6c54ed78c2e 0x290c50688ab04a6 0x3e943c687011dae 0x36f46d88cb5098a))) (q (q (w 0x18fc07187ab10b2 0xe472386410c86 0x3741e38fd11b9e 0xa5427485fa9ce7) (w 0x18647398a8f1f4a 0x17ee6e7864101c6 0x1e4414b80a710e9 0x1314274868b10be)) (q (w 0x8d2739c6150c32 0x2e841e089410baa 0xa5c567809d0a9a 0x190434d86190c6a) (w 0x1b542fd8e7320ee 0x3741e38e4703b2 0x131407541d99b9e 0x27745078e470c2a))))) (q (q (q (q (w 0x3ae31f81d9115e 0x3ac2fdc3971cad 0x28ac1e18b1b0056 0x3741e38dcf03b2) (w 0x279c320863f0c6a 0x162469c40dd8c6e 0x16242a140eb8b7a 0x3ae30b80ea83b3)) (q (w 0x26026e7c6d71495 0x1b5c4c34e478952 0x128c24f89f69ce7 0x39cc16f8c5c9f4b) (w 0x18fc6e786430e72 0x127c7914dcf8e72 0x1ce406e8dcf1366 0x128c15d89b09b9f))) (q (q (w 0x26ec4b989b51366 0x1904321863f0c6a 0x1992739c73901ba 0x1b644fb4f2385be) (w 0x41d673987390946 0x41de51882bb1315 0x16242dc8aa10531 0x41ee30b86190346)) (q (w 0x41ec51482bb1305 0x127c83a86cd20ee 0x1ce432086430c6a 0xaee0558e731b9e) (w 0xaec29a86d91b7d 0x228424f87391ce6 0x287424f8dda8577 0x18fc39c8e730576)))) (q (q (q (w 0x36fe25489788577 0x1b644c08ed1077e 0xaec071898512fe 0x3c8c31f86430c82) (w 0xb042b542bb8c6a 0xaec4d742c19636 0x18442a640dd81ba 0x18dc06e89e68577)) (q (w 0x2a3c42c8dd081bb 0xb061df82c08c23 0x2da604e839d16d1 0x185c30c8ba108c6) (w 0x1e2c14a4dcf888a 0x118c5b484648f17 0x399a5b4c6170c32 0xc8481b4dd1877e))) (q (q (w 0x39ce32189769bb7 0x25dc82c80dd1231 0x31242a040dd8c86 0x22c04781eca0eb) (w 0x7b637e8cec8117 0x279a37ecf5b1a39 0x1f3206ec63701ba 0x1ad44f750778b8a)) (q (w 0x41f606e89eea0f7 0x72283fc3ef1a39 0x28c2840c8190732 0x2802841c98b0c92) (w 0x72440c50858952 0x422633f89eea10f 0x26d2845c49f139d 0x2412846c9730c92)))))) (q (q (q (q (q (w 0x26ea847c8ef0c8e 0xa52848c9730c8e 0x176c59f4aa19542 0x4c46b38e98a127) (w 0x1f2620687c8a12b 0x318a56ec40d15b9 0x10340a34c63881a 0x97e206825e828f)) (q (w 0x9721b2c40d06c9 0x1034131425d881a 0x2f662068bd884c7 0x39820a2c40d0289) (w 0x10341304e61881a 0x1c6206807084c3 0x3162206c4e91cf5 0x12a44fe50978c2a))) (q (q (w 0x3cf434485ab167e 0x1eac42c838904a6 0x3cf60b38615151e 0x16bc3d488551d6d) (w 0x42661298be11dc6 0x225c4e289fd1f32 0x4214254861513e2 0xa5c14a809f169e)) (q (w 0x1ad406e86191e7a 0x352a79ed07d0d7a 0x291c84dc2530346 0x15dc76b509d94aa) (w 0x3c3c37984930fbe 0x131c50889e11f8a 0x1a2c12984c509aa 0x2a3c3d588590712)))) (q (q (q (w 0x427433080dd0c2a 0x41f435a86bd02ce 0x276437790988fbf 0x64c6678a0d1156) (w 0xa54054809f0346 0xa4430a8619052e 0x59c79e909d0fbe 0xbec15586bd0d6a)) (q (w 0x41f436080e30522 0x184630a86108fbf 0x2a647488db12129 0x3ac4429885f0f3a) (w 0x2d3c4fb80390b2a 0xa5c14a80a90326 0x3f748358a350c22 0x27545058a3d1472))) (q (q (w 0x185430c87df114e 0x1afc35e86b501ba 0x38c14882fb0556 0x184648c907d0d82) (w 0x26e45a784a91361 0x26f44db89c11bce 0x185430c8611122a 0x41f436086b501ba)) (q (w 0x288c12981ec8c23 0x40cc14b41ed94aa 0x16bc3d48a8110aa 0x27345f08ee31a96) (w 0x127c1298a05113e 0x18640b381ed1ffe 0x35aa0f6c0e30c2a 0x359c4c9828f0cfe))))) (q (q (q (q (w 0xcf409a84cb1656 0xe243458e891b52 0x1eac42c8db11b16 0x28e47ee8ced151e) (w 0x27545058a19147a 0x186431a81ed114e 0x247a0f6c0dd0c2a 0x7b60f68923093e)) (q (w 0x7b406e8c03136d 0x38c14882fb0c22 0x1afc35e86c10d6a 0x3d1c83e40dda0fa) (w 0x2d3c25489c683db 0x27647138e8a8c23 0x131c4c18a0d1156 0x1a2434585b90b7e))) (q (q (w 0x18543d588591dc6 0x21542228e9e8fbf 0x3b8c2dc87a91452 0x26de30a861917c2) (w 0x3a7c34484451fb1 0x7ca4dcc6150c32 0x28a406fc3bf01be 0x37c4ee41f39482)) (q (w 0x7cc0cc86eb13a2 0x27e44e2905283e7 0x38c31a871903e6 0xa5c04f80a9052a) (w 0x37c44b41f38c32 0x18d40f988af1146 0x191c71384a901c6 0x37e12182570c92)))) (q (q (q (w 0x14840f9c4c51741 0x37c205840f1412 0x217c42e87fb1532 0x25dc32489b71372) (w 0x1f7c5478297013a 0x374171907d0c32 0x37e30881ed02ce 0x18d42548dd113f9)) (q (w 0x11143238a4b01c6 0x37c4c38649145a 0x374171907d0d7a 0x3747a1907c81bb) (w 0x37683e86c1135e 0x37e51e849f1445 0x7b606e849f1141 0x1a242dc8a911469))) (q (q (w 0x28646768a8f10b2 0x37406f8fff03da 0x186435a86bd0d7e 0x37683e80e30c2a) (w 0x243206fc45d0aa5 0x25fa0f6cc91194a 0x191c525445d8c8a 0x19245164553930e)) (q (w 0x19245154611930e 0x191c22e47df930a 0x26de6c2854a88bb 0x26e64c186491451) (w 0x26f64bc864913e9 0x32464fd84971455 0x373a652c8551d3d 0x35ae0d182951faa))))))) (q (q (q (q (q (q (w 0xf9a6c2c6150c32 0x11743ef459d8b3a 0x2904323898288bb 0x373e32389108fbf) (w 0x374621285951eed 0x3a464be86471439 0x3ac652786471315 0x3b5e51b86471301)) (q (w 0x27ea79ec64b0de9 0x18d43324f478c8e 0x207a06ec0dd1eef 0x1afc51a4fc59606) (w 0x426c4fc4a499492 0x16941f74fd59236 0xac01682c68b4b 0x285c324897c9fb3))) (q (q (w 0xac01784809fff 0x373e6e78926a067 0x279a829c12f082d 0x38c448909581ba) (w 0x426e27780bea133 0x11141d68a6708ce 0x33ae35b8ceaa13b 0x1c547e3824500a5)) (q (w 0x47c2a187bd07fa 0xcc3a58a9d1e0e 0x1cd43c7878d006a 0x34d448080a70532) (w 0x68c5b484c509de 0x33ac4d784ab146a 0x18645be80c5213a 0x112c07182910c2e)))) (q (q (q (w 0x41f484c8445078e 0x12ac51b4053a12a 0x246484a863900a6 0x28ec25489fe80a7) (w 0x164c4fe40dd81ba 0x214406e47358b2e 0x31ca029c05301c6 0x37623384c5013a)) (q (w 0x1ef633f828f0c65 0x42540718b4f10a1 0x12b464989f690a3 0x289c6f38a390bee) (w 0x12ac51e8a35146e 0x14c83e86150c32 0x214484a863b0c72 0x12ac84a40539232))) (q (q (w 0x21442528a1890a3 0x119a029c053212a 0x2da62068851817e 0x39ea206c40d1209) (w 0x3c245184c7389ce 0x292a675ca23149e 0x3c1e5168a1f1e12 0x3c1a7fccff90529)) (q (w 0x18e431d86c38d86 0x18ec40f4f078c6a 0x2e761478b9ca133 0x18e431a86b919d5) (w 0x2802675c4a50c76 0x33ae2568ceb0d72 0x3c1c5a7906b1451 0x2282783c63b142e))))) (q (q (q (q (w 0x427628383bf15c6 0x427450e840d1481 0x1b0c31a906b0572 0x18ec31c86351e0e) (w 0x14c84a8ceb094a 0xe6423d42b9a0fa 0x27d428384450c6a 0x14c83e82b913e6)) (q (w 0x425425684a50c76 0x26cc78489b08573 0x12b415c89bb136a 0x14c83e8635094a) (w 0x246484a863b0c72 0xae66c18b3e80a7 0x103684a84ab139d 0xebe1d783ef072d))) (q (q (w 0x2d54361c02d0735 0x26ee1d785509367 0x27e2645cb4f1915 0x41f2675c5970b1a) (w 0x14e029840d0d8e 0x2b8a206c1c71059 0xc8c1854f078732 0x41f657489769e13)) (q (w 0x42762c8858513f1 0x427e1b9828f05a1 0x41f26a2cd450d31 0x425431e80530c6a) (w 0x2ba631a8ae880a7 0x4274521858b13f9 0x19f633e8632a0fb 0x206284ec63d12ed)))) (q (q (q (w 0x31468250a18c72 0x2da61d68b689a0b 0x425431c80531031 0x42560518f9880a7) (w 0x14c851c2e511a1 0x239c31f88dea14b 0x42a602988d0a14f 0x2362852d0a51eed)) (q (w 0x68c51450ab9606 0x1f2413689dea15b 0x264c6b8894a93bf 0x279a857c323066a) (w 0x215465a50a5a14a 0x119405c8908a163 0x264a859c4c509ae 0x166c6e050b5868a))) (q (q (w 0xe0462681daa16f 0x14962928612989b 0x42e647386431191 0x317c321864112fd) (w 0x42ee0b08d4a98bf 0x2612739ce7313dd 0x2946528863f0c86 0x3c62739d0a51ce5)) (q (w 0xb9462e50a5969e 0x2372852d0a5217b 0x230c47288e120d6 0x429485fce6f00a6) (w 0x374446950a58c6a 0x230c46d88e511c2 0x15942f180530c2a 0x392a6e8c3c10c6a)))))) (q (q (q (q (q (w 0x37c434450c184a6 0x18d47378dd09be3 0x28026e8c6b5214a 0x429648d89f920d6) (w 0x1ad431a8dd1217d 0x5d407f4dd19ce6 0x430e01f882ca17f 0x42fa0a5c15b0295)) (q (w 0x1af46e850bf807e 0x18643f44dd19ce6 0x4d47cd47e98c2e 0x41441c4868b0452) (w 0x1eac42c90c11b16 0x18543c68a8f1002 0x28c6dc50c584a6 0x186414b82950032))) (q (q (w 0x3f267e48c5c9b73 0x10942ca8a91184d 0x23841298fc911a6 0x239402988db0c2a) (w 0x1af473780531186 0x39cc6e886350d6a 0xa545608f629f93 0x236c47288dd19a6)) (q (w 0x185430c88d5119e 0x3f2435a8e6f00a6 0x3744236864b0c6a 0xaac739869b0aaa) (w 0x192c85e88cc8c97 0x191446f464b80a6 0xb947bb464591b2 0x321a322c0530c8a)))) (q (q (q (w 0xeb406e4c8789a2 0x185430c844514ce 0x8942f4855e81bb 0x4d43df87190776) (w 0x362c1c490511b72 0x217c5598a990f22 0x235c268868b10a6 0x185c30a83c701ba)) (q (w 0x21bc46788d508da 0x1efe2be825300a6 0x1114819839708cd 0x374424d88d69ba3) (w 0x16bc8628297013a 0x234c2128c270b7e 0x185430c86350f7e 0x94c43788cf11aa))) (q (q (w 0x1efe02988df0afa 0x23943df86bd11c1 0x191402988c311b6 0xb9458147bf8d6a) (w 0x1efe32287bf1ec7 0x36145478c8711ad 0x23746698577052a 0x230c46d88df11ca)) (q (w 0x236e02986150c32 0x236a643c3991c05 0x18d432287bf1cde 0xb9435847bf8d6a) (w 0x1efc7b188cc8d63 0x39cc029864b0c8a 0x3dda322ce730d7e 0x19164f3864505c6))))) (q (q (q (q (w 0x1d02325cb4f0781 0x3afa136c26d02ea 0x178c860474189de 0x233662e88de8f7f) (w 0xa4446482fb0c8e 0x192449048db80a6 0x41ac3084cd39222 0x36165a786bd1372)) (q (w 0x25fc0ad8f991e05 0xe244518a0913a2 0x94c8288d8b090e 0xa5405186bd0c22) (w 0x217c54c8791052e 0x36147ff84d10d16 0x185430c86b52106 0x2a444dc4d85a11a))) (q (q (w 0x1ad4841906b184e 0x1844212859504a6 0x36144de83c118ca 0x334c22e908d0c2a) (w 0x26343248a2688bb 0x117634d845d0d7e 0x184673986451a4a 0x1bd42f481b50abd)) (q (w 0x25ec4c28f990afa 0x36ea0dac88312ea 0xd1c45789dd141e 0x386c0da455f8c8e) (w 0x64c2af888312ea 0xa540ad80a30166 0x41446c58389052e 0x217c5598a990f22)))) (q (q (q (w 0x3a44268868b10a6 0x154c758825301ba 0x1afc35e86b51dae 0x11b430b86150c32) (w 0x1ad473940dd878e 0x154e35e8552836b 0x1f7c0da8eb120d6 0x18448488dcf01ba)) (q (w 0x376739864508ba 0x3a241a385bf1f35 0x21641c086890d16 0x2a3c0ad81690f56) (w 0x185430c82951a96 0x6d627283ae82d3 0x23e46dc89f31742 0xd1c0b0809d0e32))) (q (q (w 0x41447138389052e 0x217c54c87910702 0x24ec2d585d50d12 0x5a40cd854d0aa2) (w 0x280444b89c513e2 0x94c30a861912f2 0x16ac613800c82d3 0x5a42ca84250a9a)) (q (w 0x1afc4e782530c2a 0x37141578f3c82d3 0x7747258d6d0702 0x56c38088010f56) (w 0x1e345478021006e 0x186414a84c11a96 0x2c8484b403784a6 0x68c40b42af82c2)))))))))) (q (q (q (q (q (q (w 0x1554236869b006e 0x5a485285fd1fa2 0x191406e86b508ba 0x41ac52440379ce6) (w 0x1afc0b48037147a 0x37435a845d0d36 0xe5a01bce730c8a 0xdc48c4169a066)) (q (w 0xde4d78e731eb2 0xeba260cf4712f1 0x40cc285846707da 0x157e2228e1f0172) (w 0x423c2af849b1d21 0x18d435f8ed7055e 0x154c83587df04a6 0xf0c26086b51d62))) (q (q (w 0x37401b90911b9e 0x191473988db08ba 0x18d460090a8806f 0xd1c121838081bb) (w 0x36401e882c855f 0xda22ec0f901fe 0x42e201bc9e701ba 0x28c206ec2f705be)) (q (w 0x289a260ca5d0c82 0x3dda2a9ca3f0c82 0x14e360805301ba 0xda06ec0db1725) (w 0x18fc527403780a6 0x1904516405394ba 0x190c4c5455f94ae 0x5c441645e994ba)))) (q (q (q (w 0xdc4f3461182fa 0x19166198688806f 0x39823efcc99006d 0xe6458d48db8732) (w 0xdc5a78a6e931b 0x26e601b863b142e 0x18f42538b4f12f1 0x18f46438981006e)) (q (w 0x129c4bc49bd806e 0x26f64de90a89493 0x228252bc9b3178d 0xda4dcc9b9137a) (w 0x127401b49bda132 0x2e4e0ba80f69643 0x330a590cb21139d 0x26f4854803714ae))) (q (q (w 0xdc31e89771372 0x309e25389b09373 0x129c4f98ba511f1 0xefc70188a09933) (w 0xdc0898c9899a7 0x73c2538fd49933 0x1adc4fe4d4b806e 0x5846a584a70fbe)) (q (w 0xdc6698c9910ea 0x1adc4c34c99939e 0x2e9443a90bb04a6 0x260c4be89810346) (w 0xdc3ef863d1932 0x32664de89b92152 0x288c8358c65143d 0x1f7c1df8e031436))))) (q (q (q (q (w 0x216465b846a99a7 0xa543f48a8f073a 0x18644fc8a010346 0x129c01b8ceb0c2a) (w 0x27ca65bc0370172 0x361601b8d4b894e 0x28040d18de5212d 0x21d4253861913f2)) (q (w 0xdc6698d85196e 0x28d46b58a18996f 0x186465b8b75147a 0x2dd601b81cf0c2a) (w 0x1a2c43a84c51d7d 0x2a3c1ce8859212e 0x16340d182950fd2 0x260c4be89811316))) (q (q (w 0x185430c8c9916ea 0x26e485480370c7a 0x18664d78b21137a 0x25da3f4c5071a11) (w 0x18d44de87e901b6 0x42a43ef80370c7a 0x427401b46198c32 0x228466180368fd3)) (q (w 0x3e5c3188c87178e 0x18d41b489bd01b6 0x1fa485486190fbe 0x1fa436387de8fd3) (w 0x2540a546198c32 0x52e0218b82812b 0x25dc57486191231 0xdc85080370c7a)))) (q (q (q (w 0xdc7f9896e806f 0x28943208a168c33 0x1fa605e8ba28fbf 0x35d24b7cdab1bbd) (w 0xdbc16849b98f4e 0x35c20e3c65d038e 0x264a4decbc316a2 0x66c4de4ae9863e)) (q (w 0x2c861228d42937b 0x2dd66ba8ae51a75 0x2f0a64cc67b1a39 0x330e6c68cb796a2) (w 0x334e7d885310d45 0x1b926a1c0b91141 0x361634c8d6b8bba 0xc0c1c081a10129))) (q (q (w 0xd1482f8bc3157e 0x227c4cd827d0cea 0xeca6d5ca05139a 0x34ec49a43b3880e) (w 0x405c16844079282 0xac01688bd103e 0x1f2431684689b73 0xa3c6348db91b77)) (q (w 0x36ac48f4db98172 0x28c469d89a89b57 0xd1428a905e9b9f 0x377e7dd82948a2b) (w 0x3592712c34f1c49 0x1fc6604e738642 0x3ac67cc8dde9d23 0x3afe0ab815f0de9)))))) (q (q (q (q (q (w 0x1c9a76bc2511a81 0x13f45184f038126 0x3cf635286a90cd2 0xe0c122816111d5) (w 0x3d6618c8f478702 0xe227b1c49d11f9 0x8bc0e54f97848a 0x3e6e1688309045f)) (q (w 0x3ef27d8c49d1141 0x34c41654fbb8346 0x3f2668089389a63 0xe227eac0292185) (w 0x2a647e44ff38496 0x403c4ac4fc9909a 0xcf418481f11272 0x16ac37285dd1f92))) (q (q (w 0x13bc33d83230d32 0x3e5a2eec84d0ef6 0x3f2647f894102c2 0xe027ffceb11dad) (w 0x4c4660834500fe 0x19d413e905f1ace 0x405e03c8cc0a01f 0x3e5c6de834f03c6)) (q (w 0x41461228d010336 0x176634c85d90dc9 0x1b967728eab1f2d 0xe041c182511981) (w 0x3e6e1478f9a9d57 0xa3c184822f0591 0x2a045bb8acea0d7 0xe043d387a915f6)))) (q (q (q (w 0x30644c95083848a 0x423e572905ea11b 0x34c61478d3120b9 0x3fd271cce391785) (w 0x3fd629785ed0f9e 0x2282588c2d71621 0x40e443a50918176 0x426618d82a8a12f)) (q (w 0x1a7630d869d0ab9 0x331207ac09d01e9 0xe6c2344cc58472 0x428685a8d74a13b) (w 0xc0c82f80950701 0x2104426879d1532 0x6413e83450cea 0x429600c8726812b))) (q (q (w 0xe0403f823b1981 0x5b47dc50a98706 0x197c1e18c6300ce 0x32dc82f416d81b6) (w 0x3ee61cc8c62996f 0x42e631883991809 0xdbc4168fd51725 0x14641c14b9386e2)) (q (w 0x2bec54c86a72177 0x11fa860c841109a 0x18b4341806f082e 0xc847cd41cb8396) (w 0x12744f350c38cf6 0xa3c16b85dca18b 0x55465645dd9142 0x66c7cb8c4d195b))))) (q (q (w 0x32b40f150c7848a 0x32b6122819b1f2e 0xdc45c9802f18c5 0x72c7cd4b938cbe) (w 0x197c0b68b9305a2 0x25120e5c31f051e 0xedc53385610a52 0x2c6c22281af098a)) (q (w 0x253449f82d1196a 0x197c0b681cb1726 0x124440f828f0aaa 0x210455990c50bba) (w 0x1dac656884310aa 0x1604774884d1532 0x2db 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(6,2064508),(27,974901),(29,9740205143287027277828),(32,905324691983769745),(34,905332389907333272),(35,900821091886612632),(36,109962438246537),(41,1144052859253260407),(45,66498742336053757865033852),(49,14942214005766452543494),(56,4989935807690343668851409366941830),(66,128451320029296518781566984),(68,101166412513425),(69,941353488532947089),(74,513166912778795158592266172502437232025606),(97,64079857652130375701569671),(105,10256777031044749778962),(106,14757782598224422559762),(110,74356870875548934120857753),(111,1062975420973621459),(112,117658147291287),(117,13134617770966043172905),(122,6789090952340601839637),(128,8117414157133614899221),(149,63476924954843184429500549613606068277),(150,8117414157133011845148),(152,96725650673923516201844767),(157,25942680003083386629978382538154258800297690316804),(162,596756921153905560773511413894),(163,74355727132375418508853392),(165,1040442027123482777),(166,122610177753243),(167,9076626847213796245663),(169,1144037465621422271),(178,129661463554701342867070988),(180,135254360342725),(182,57450579057408347853337015553589116371700677450315708006847473831090292432937),(193,1008911880453062808),(195,886458764565334368698143006761),(206,89464347790447414392070149),(218,8634107672321068671133),(221,10846928735012546469922),(222,10847144907794660253730),(223,10847144912193109418018),(224,9076640358562769789097),(227,8523238035801391882390),(228,1121523314097307816),(230,126456052433063),(236,107598567396306946577735716),(246,1026915284315185189),(249,118211795386461),(250,2271904730338006148787891343589382),(255,8670825501389309190301),(279,126455314186407),(280,628949106676212739968446455986),(281,345767762913781922678976229590952259764374),(282,9372054006909886062790),(286,111225344864159682825412653),(288,911213333594110427042786172969),(291,90673421170501635002310673),(302,58337570702943275355152518),(303,1085464828586475654),(304,869292046204256390),(305,1085464828318040198),(308,1697253593662491852804),(310,8892235962171398496401),(313,38386531012021222826549270),(329,609136322099972517501237387317),(336,103366375415961),(343,1441214007528054831),(344,1396149973036613654),(348,1139536614101950576),(349,16175194341),(352,74357461270452779420688567),(354,472948712347018595385086255249),(355,855785096552431766),(359,9372054006909684719814),(386,15768827496442123310264593983873584913044992463107832351424518),(387,855787295844155546),(390,127008023060519),(404,139101174423733),(424,11437512782895236112425),(425,11437512782895235981337),(427,14093884494345543311407),(428,14093884494341919203351),(431,2555776747748960717202868393869318),(433,106115691405438),(434,869299743725060230),(446,37726371512884956802973384372658518878577282498566),(447,26296534919090384597680153),(454,67),(457,1860053724232704050),(459,1613958),(460,199),(461,1728646),(463,2150185509078721673959301611405318),(468,11953868503918762827780),(471,1053968221517553861),(472,15369666760),(473,125357748953229),(474,1026937276763521160),(477,179226167279687),(478,6653437523477205392514944128811016),(480,14362935495),(481,15436677319),(482,15436792007),(487,8523251546600273944729),(499,2271899778577775274351287710793772),(500,1679494),(501,1794182),(502,1925254),(503,128657491853447),(506,16980418781),(511,3318039),(512,121509793833158),(513,1026937827123331220),(515,945850874408343397065137070124),(518,8523220012605446946950),(521,1080987069898653840),(522,16711737528),(523,1144037465621479582),(524,255045572327589054522597621764),(533,12396644407632368042000),(534,12396716465226405969936),(538,72845197015620544632070284),(539,1080987069898653896),(540,16712130759),(543,12544348970109400285204),(545,14647120165776485146642),(558,532369833900643925107808567430),(564,990909030103941254),(574,122060220711062),(577,963872582959538234),(607,1108007019066613958),(608,1144052858179518583),(615,208915598630941),(624,117270379727546007473979420),(642,12913153249393756520478),(646,123159665344633),(650,7748672788608087735584777700909115),(651,943348697831747054072993980513),(653,8518926504459893220884852127547440),(658,8892402629996791455920),(662,13134568226422339739683),(664,277332120402588647808542720046),(665,14905446649199623692322),(679,132506520682669),(681,1144037465016688736),(684,945824577910340329871881256999),(687,1144046261109710960),(694,1121527164602728614),(698,13134568225872584286281),(705,89464311009554755215458312),(718,2271899776764017556003574046359595),(721,124826092376219787239112746),(722,1076490617700843655),(723,8744815141316982169778),(724,75566682328031935172329626),(726,119687825596956837415600194),(730,13134563722822712401961),(742,115457101809206639326666811),(745,16980467941),(748,5152358512554417032524058875920572),(750,282128096204034697911562510674011039812469014846251049),(756,1144052856032034935),(761,13503521126143666995246),(762,13503584176538450182190),(764,1108018014987870374),(765,120960709206150),(770,963880283500453940),(776,869290396399902854),(780,139652339499127),(786,15938536383717355175986),(791,7261394823392441142182530987114519),(802,37783433354957087979618340),(805,125908444422343),(806,16712130686),(828,16980598910),(830,1148553160681996466),(838,309521886228302930911781584944),(839,940942028867007175288410570788),(846,886403456061535565374166917158),(847,1080980466318254105),(852,1720444884026638398),(853,139653010940059),(854,107598567364772951415431204),(855,1076465876877131927),(856,77078208586985036366405785),(865,1728679),(882,284378989985775709245999433935964577499117861069897734),(883,207996898847158477818741964804),(884,14352044320389790793794),(885,14499438098204019703812),(886,1825580282690812405835944039596036),(887,14647012050793696116740),(888,14794586003383372529668),(889,14794766178158820032578),(890,14610172612439680614406),(891,1876102),(892,15089733908562725355524),(893,15089787958356128956422),(894,1126035159122370738),(895,37782510914150816641482772),(896,3481897),(897,3449173),(898,3547417),(899,15238014977428169867326),(902,3252489),(904,3219725),(906,3350797),(907,14351918195407746891782),(908,14462598659850004201478),(909,14462679751585358856222),(910,14794640053176776130566),(911,14499546213186808733714),(912,32702415028987189600061777988242621852080230498310),(913,309054892253195809515466024032834398810279675540062212),(914,128452869835063674763231274),(915,1703885825068828578298268649308164),(916,3350805),(917,3186967),(919,3252503),(921,34155881083312061513310249),(922,1080973869852729385),(923,3449113),(924,16644038775),(925,1711436586065731685),(926,3186971),(927,3219739),(928,1139527816867717273),(930,3318043),(931,28683330126454147512456834814838538996538088325138),(932,3416349),(933,3514653),(934,3547421),(938,3318049),(939,11419197076555677939049360733958707010131013451780),(942,3252519),(944,3350823),(945,2941225),(947,3449129),(948,8523395679382079479991),(949,3547433),(950,3219755),(951,314473646385228250089387319337),(953,3350827),(954,3416365),(956,3481901),(957,3547437),(958,1582186420220897410657437207363590),(960,2498849),(962,3350833),(964,2398315446753187594260),(965,4686035995256739479588),(968,3547445),(969,3383607),(971,3449143),(973,3547447),(974,3383611),(975,3416379),(976,3547451),(977,9224241334949502181530),(978,7),(984,4464643547772708323360),(985,3219781),(987,3219821),(988,3252549),(989,3318085),(990,1148553159004086455),(991,111229993457173206344933417),(992,3252551),(994,3514697),(995,2292174757820739162940198795452420),(996,75564763632451740893315206),(997,14610298737421724516418),(998,2150173130585465956269840052797468),(999,15385134061506068627506),(1000,15053020595190753755202),(1001,2150173129678439523142843855552528),(1004,3285329),(1006,15532708014095745040434),(1007,1144031967324332116),(1008,3481959),(1010,3416405),(1011,9150611980239077974053),(1012,1139528917520392349),(1013,3514711),(1015,1947311891813782304172406491709446),(1019,79),(1021,3514721),(1022,14499618272979467206722),(1024,3481969),(1026,3088741),(1027,3449189),(1028,3121509),(1030,2393604140929073032062179803185200),(1031,314467903545007346266996662313),(1032,2150158272584468679683760567369732),(1034,16040960191),(1035,1867876),(1036,1884262),(1039,1753174),(1040,2150098839976533167854894152990724),(1046,95668115996806),(1047,11437512784544503603238),(1049,37783433399989785114329138),(1050,11437512784544503603222),(1051,8412471988114417819676),(1052,138003005079700),(1053,119697676230353639839383581),(1054,8855464068462991482920),(1055,14647012061241271173124),(1058,3449209),(1059,8191322758109069492358),(1063,109961364316257),(1064,7859258839086237188248),(1066,3416445),(1067,2548021),(1072,3137845),(1073,4353710854812477866004),(1082,1277980),(1086,135255433724015),(1092,945860547475080259136308297790),(1096,123159664853113),(1098,10201538657),(1102,15033630841),(1104,1736788),(1126,1121497472486391832),(1128,1245208),(1133,76775866352537744073744534),(1147,12986944727088527310875),(1164,1376296),(1175,628949711139082009937241767972),(1180,1409068),(1191,1022612829910773836180053999678),(1196,1474612),(1207,3501383072076922303766703468608220092350824471),(1211,1490998),(1222,135254360367254),(1225,1523770),(1228,837765198806908986),(1231,1008922876843556889),(1235,107598567378293647781240873),(1237,7748509409842637017749634058502195),(1239,1572928),(1241,127008023142601),(1243,1139536612960370788),(1244,1855536377153175581),(1245,128658230165717),(1246,4685765761137155350569),(1249,30527775301252385926938665),(1251,1638472),(1252,14362542201),(1253,12949965645805820968966),(1255,1835104),(1257,58337681405925716353351833),(1259,88521223381088),(1261,513166913346801671765374270730758477168646),(1263,619042866131027395395489865862),(1265,1966192),(1267,2031736),(1269,20771479616322655426023469252228661254),(1271,2080894),(1281,1139547607002906676),(1283,954858789118541908),(1305,628949711139082009940329152548),(1316,900819989153194038),(1320,139653413257335),(1323,1040449724912951449),(1325,1116961984874414176),(1327,135802304004277),(1328,1441214007528112173),(1329,1080990369707925609),(1330,1008923976489967670),(1332,8855473083358559150134),(1333,905323042246541465),(1334,117657945710689),(1335,123159665246329),(1336,963880279541030998),(1337,108203030288100962167349295),(1338,846776247694729369),(1339,886458763938104537795170590761),(1340,136905707921577),(1341,9187586566164601798696),(1342,1121502422235496621),(1343,2271823009066154195719340926566406),(1344,3416373),(1345,3088693),(1346,37783433354926297895436300),(1347,3121529),(1348,209465086230632),(1349,4612235524110300315752),(1350,208915598770235),(1351,3449141),(1352,1876077),(1353,2150158270771006118228631549427716),(1354,16980517093),(1355,11437661434119002185778),(1356,3547457),(1357,169328482099220),(1358,3481957),(1359,37783101295547711215804457),(1360,32644834507279761295163428),(1361,12961311711839042777250506621497425924),(1362,31434469602905265302405128),(1363,3088705),(1364,207262304419872),(1365,824258249557745812),(1366,2629943),(1367,11843341154166113714214),(1368,138003474981012),(1369,3383655),(1370,959367887847833753),(1371,117110270763161),(1372,828761849185149081),(1373,3121473),(1374,209461327675424),(1375,169328750534676),(1376,3121461),(1377,1387164214124494889),(1378,6789194545579406074001),(1379,16175112365),(1380,1139536614101950637),(1381,1387164214124494893),(1382,15975348768584749056008),(1383,1387137825644060713),(1384,846776247090618516),(1385,415961757322706005379592093700),(1386,886458763938104537794700689430),(1387,959370086871089309),(1388,15237560108916392214578),(1389,15237960931483593752626),(1390,1013405584475758726),(1391,1711436586065502237),(1392,963880279540932680),(1393,1108007568553976006),(1394,3137857),(1395,1085491218744918212),(1396,103915459944506),(1397,3137847),(1398,1108007568553975958),(1399,11843381719552337100862),(1400,945856013413159092984067604598),(1401,11806425149668885504025),(1402,1139545959749345458),(1403,103366442541237),(1404,3137895),(1405,3383679),(1406,16711835832),(1407,1139532214109118612),(1408,9335011883478733463700),(1409,16711868600),(1410,116010826244244),(1411,990909028359381140),(1412,9335011874132884627609),(1413,16711614647),(1414,1724914395571945504),(1415,1139513522411446450),(1416,1139513522344337561),(1417,314474553264290115616936280105),(1418,3137905),(1419,15839568006),(1420,9372067517708566831302),(1421,1108003720128938134),(1422,1139511872942653613),(1423,136905707921561),(1424,2398315445104255696916),(1425,1139534415213011092),(1426,1013427028241064093),(1427,15772459181),(1428,136901480063124),(1429,2150158270771006118235229424582662),(1430,115457101795695840444506167),(1431,210565000568940),(1432,10957897434779428896790),(1433,4685968426419525935152),(1434,1396185707433091094),(1435,7859141737247776358536),(1436,833265447134036008),(1437,1013416031379726471),(1438,959370087072440473),(1439,129757741752521),(1440,1031441426146705544),(1441,833258850064728116),(1442,1085491218744918152),(1443,206716307038309),(1444,103366643876021),(1445,16980418733),(1446,1139536611886137388),(1447,15369674953),(1448,2629941),(1449,2398355981899552628777),(1450,127008023060646),(1451,8855446072211323093128),(1452,85838345315523856779345932),(1453,1582191373794443236556237485244420),(1454,3416421),(1455,2292184664666116057855129167724617),(1456,2576128492272046993798200480104454),(1457,206716307046455),(1458,136905171460262),(1459,544758000333562740810340278308),(1460,567044548003116822672824500376),(1461,13489995910),(1462,13134626772667739963428),(1463,1387138925356941332),(1464,11437373172956055093273),(1465,9224218816401341014189),(1466,38386973832963681820303389),(1467,1720444882952634419),(1468,208915598639163),(1469,1711437685778587693),(1470,1040449725517078678),(1471,959366238378991769),(1472,4464643549974282149924),(1473,1040432130579177608),(1474,1085468676877262984),(1475,125908377215085),(1476,176475173322772),(1477,4464643547771903033364),(1478,8301863581822666064008),(1479,8892159402078050238600),(1480,7859141724053636825224),(1482,36574359943374920862957604),(1483,1031445275242733716),(1484,6085460710890110692861538700902412),(1485,7859033637662579933320),(1486,9408947465916891193494),(1487,14093884498192760496190),(1488,120960709206164),(1489,1139528917520195732),(1490,1139528917520195737),(1491,1139509673381888052),(1492,93696104699460626340290579),(1493,11437553318590417379366),(1494,111225861386506744800010320),(1495,75564800543959785789448349),(1496,1121523315238314023),(1497,208915598639155),(1498,16711606453),(1499,11585127269531094761514),(1500,13134581738870691110980),(1501,999917328065290393),(1502,208915733127276),(1503,111225344855152483302383633),(1504,107599010140683813456879657),(1505,169328750534692),(1506,115457101755155197662519358),(1507,8523364151435908800665),(1508,206716709838952),(1509,1121506819946389657),(1510,905329639786094745),(1511,1085478024068276377),(1512,1108016365720756425),(1513,130857387352233),(1514,37782732306603249683062825),(1515,1441221704109449264),(1516,69822587350213885338714246),(1517,4612235524109629186089),(1518,1387155418031357977),(1519,544992733207896100),(1520,37783433354953237272592409),(1521,89464311135655545251635236),(1522,208915598770275),(1523,114861087508179586827198500),(1524,1112505668474970214),(1525,1396180759362289671),(1526,209461327675440),(1527,4612172442925231693872),(1528,11437445230550093021225),(1529,1121523315238314150),(1530,9187446923244502040729),(1531,1387141124380270633),(1532,7932955738440927092889),(1533,7932955736791659724953),(1534,1441214007527940128),(1535,111225344855152482161369129),(1536,136905707823257),(1537,954868680628895769),(1538,968389381894627481),(1539,1130521717259034777),(1540,11363649243207575085076),(1541,107900798693564821878898713),(1542,1441187619047448601),(1543,257511175503540295367609548808),(1544,846779546430840985),(1545,74357461157846844609806505),(1546,500914421643819637894367853433639535886352),(1547,11843273600171703156777),(1548,4685765761137155244052),(1549,7859159753297432559773),(1550,9335011869184880951453),(1551,7859182273494592667801),(1552,13208440776058035019846),(1553,108203546837467422882717769),(1554,37783101313563760603562032),(1555,900825486711332928),(1556,10921224649951651635208),(1557,136905774383190),(1558,169328482099236),(1559,905332389907341465),(1560,842274297536200861),(1561,14056905430107817787428),(1562,828762948562706601),(1563,869295895300251801),(1564,959374485118951572),(1565,1013427026764669085),(1566,959374485387387028),(1567,7859258841836291260553),(1568,1013427027301343380),(1569,1139527817807241364),(1570,135804451725508),(1571,11437512780696078565398),(1572,1139548159443697773),(1573,4169428086949006385193),(1574,435610616084571177475839600679008529055752),(1575,89464680070535919931039752),(1576,102816485318804),(1577,35665710034614559919357984),(1578,26296534932601183614009369),(1579,869298094323605652),(1580,1711436586065600541),(1581,1711436584387567645),(1582,16711999672),(1583,139652339515511),(1584,9187293795359009251476),(1585,76775866352537745013063830),(1586,140203907670214),(1587,69822882502625414641688729),(1588,66497856833785376866992273),(1589,14093884498194169839678),(1590,1108003719926767639),(1591,61151708841611082080338183589055463433),(1592,1108007568553951255),(1593,9335083949321189236937),(1594,69823399006948180688961560),(1595,1693419988264558633),(1596,100615582834774),(1597,900825486711234624),(1598,900803496478679064),(1599,62870636635070971071570060),(1600,169334790332466),(1601,7932928714642595979400),(1602,963875881494421568),(1603,118211795673241),(1604,900812293511520361),(1605,8486533715330325225577),(1606,900812292571701288),(1607,1387138925357015081),(1608,1035945575461994521),(1609,130857387614409),(1610,945856013413118532549874761846),(1611,7416419872882147139734),(1612,1139545958205767814),(1613,13422764117),(1614,7748452461880267167281655739007094),(1615,117659958976631),(1616,1144046262788399278),(1617,11437445230550093045801),(1618,1032535087911376275762003222578),(1619,123155503849557),(1620,7464535870465914864165530463174736),(1621,1108012515214614567),(1622,53175123803494308010864339427736789033),(1623,1139527260668854316),(1624,1040453574143320214),(1625,421969742677092898114105378711087295365124),(1626,208915733127260),(1627,4685765761137155276832),(1628,208922041376893),(1629,1387155418434150429),(1630,1013428126947205273),(1631,4612235504314728464413),(1632,1947304454500553425822304321011718),(1633,38387564029691549584793636),(1634,828755249295925287),(1635,732934860717747141224803147812),(1636,2576128491667288936085706539925510),(1637,900822188176351290),(1638,8892235968219786322073),(1639,8855464075062946955301),(1640,1148550411634393254),(1641,519972560624373217060128007931353023217730),(1642,4686036011203349512284),(1643,7416419872882147139732),(1644,1693423287000768553),(1645,855784546460819582),(1646,209460522156052),(1647,4612235508163019046932),(1648,7932955736791659724959),(1649,117657945710677),(1650,1108003719927611487),(1651,8892344075504718520480),(1652,13134568226422339821604),(1653,1026930674324283433),(1654,1387155418031472665),(1655,3137851),(1656,8052879209406021828303816793202694),(1657,108203546859990918712041510),(1658,1135044007644069974),(1659,1926992330709070757955680296026116),(1660,11400556238304780255240),(1661,7748489604917038250108489502212158),(1662,16980582464),(1663,15237582629114894729278),(1664,1441187619047579689),(1665,954873078675570713),(1666,118203875909655),(1667,138004683088038),(1668,135254830145686),(1669,9076879079028693008486),(1670,2292174757820739162940200003551238),(1671,89464347758918368374235141),(1672,1396198906136059959),(1673,1071983719337238694),(1674,89464679944432381115793433),(1675,1582191373794258791636246970105860),(1676,13208332683067693391913),(1677,14093884496544566927422),(1678,137455463710854),(1679,38387896287281848531796016),(1680,4685981958109330366512),(1681,13577880128860883583024),(1682,1040449724912943272),(1683,13134969046789176180772),(1684,1008906377793814553),(1685,136901815623861),(1686,34156213151735781605679149),(1687,4685909891718796730393),(1688,74357424250847898308509846),(1689,75264155531563916032540824),(1690,1008892082800304153),(1691,14093884491596093177915),(1692,107598382910851810972770345),(1693,14093884482798926438459),(1694,16980582496),(1695,13134568225872584024105),(1696,119688341966159519812812806),(1697,86321931657300),(1698,9335178522162772680816),(1699,49186425787276915460566316993476747272),(1700,11806488200064876650521),(1701,954873080286290004),(1702,38388006967746293205024816),(1703,111225861386506195044180016),(1704,13134590746069945851940),(1705,14093884496544566927454),(1706,172880391634971897449285331096375063085062),(1707,210560839303200),(1708,14093884491596093202491),(1709,11806488226453558517792),(1710,38386531012023421849829401),(1711,65305546110558776927524043133746167844),(1712,1720444884832141391),(1713,14093884496544901898271),(1714,9335178527112722612397),(1715,1441187618846269481),(1716,1441187618846138393),(1717,76776124715053264376692909),(1718,1657386792259280944),(1719,16980123774),(1720,11806488200064876781609),(1721,10920940892388331929605),(1722,1441205211435089949),(1723,1416203499172623380134376723092128883114377222),(1724,1396215947962236935),(1725,2150158270771006118239079124484100),(1726,118479416146543790589607942),(1727,819754096349077556),(1728,1387155418434150425),(1729,139104127590512),(1730,5152358512554417010003859836731565),(1731,206716307046499),(1732,1013431976714305617),(1733,1441214007528112169),(1734,11806488226453558616105),(1735,1441205211435089945),(1736,127008023060591),(1737,65969308269519315966682973870110064644),(1738,973055027054580654505458253890),(1739,10994759392781251469346),(1740,10920940892388331905032),(1741,1441187619047464985),(1742,1135039612617457708),(1743,89464348029139843910148101),(1744,980472087565787576298069237766),(1745,1139536611080765480),(1746,207262304419888),(1747,564532698138107373520033136656),(1748,14020088513050473832525),(1749,435613608105142891903751753851597599809589),(1750,959372835784401053),(1751,8855288435223476666396),(1752,1441187617638129681),(1753,554629177676250378731163729936),(1754,16174817376),(1755,11437445230550361497641),(1756,285869357629806421538237780628894108398880850858467425),(1757,4462657531784137419789451054416006),(1758,1441221704109383721),(1759,900819987542229017),(1760,277332120402588647808542720049),(1761,1711436583582261277),(1762,10920972448372451778596),(1763,126035018231857714397929491),(1764,14093884494345342009395),(1765,17114734688),(1766,309521886043776919736875819033),(1767,945862360236710454566627057729),(1768,135254360367252),(1769,11474446833129336848443),(1770,4685981958108927680553),(1771,1121496924677316765),(1772,101167352160404),(1773,1139540462862295213),(1774,37783433377475084706750505),(1775,119997251088368065554128902),(1776,107599010100150317097525289),(1777,169882935853115),(1778,209460522270756),(1779,37783433377473433627410473),(1780,37783433377478385121165392),(1781,4612235519711247114276),(1782,37783433336941040000933929),(1783,89464348038150891925479432),(1784,37783433377478385121165360),(1785,38388006967750141965828144),(1786,7121294495048188510236),(1787,4612172457769041264672),(1788,9408947486809692741830),(1789,1148541614467752134),(1790,959369537115234457),(1791,4464548956787638927369),(1792,14499438109751106387972),(1793,968391031162069145),(1794,9076622342513851834518),(1795,8412706207741372891336),(1796,2941239),(1797,93998336402091954315771942),(1798,1112512817314111641),(1799,1013427026160492697),(1800,38387305919409498479984711),(1801,102816686710957),(1802,11437553318590417379350),(1803,11363649242107861958661),(1804,128654404575399),(1805,212947450041573385342862540804),(1806,1121499123700572329),(1807,1121518367436087494),(1808,176480005865580),(1809,2292179711696774707174586888618009),(1810,1441221706257014815),(1811,1441205211435032607),(1812,1135009372893569078),(1813,120960574709908),(1814,1950111969327955993),(1815,7933045817577011142679),(1816,959367887847587974),(1817,89464679944441726964629529),(1818,1126035161202991282),(1819,2576175535806301333335538858893353),(1820,302093036513242584691706839076),(1821,35666447904377508301316118),(1822,1445702213187289113),(1823,107598235323386771133603881),(1824,11806353092076257017881),(1825,1387164214258737193),(1826,111225344864159682825420845),(1827,1008906376988508185),(1828,29319587364910404303454237),(1829,111225344864155832655675433),(1830,14093884494345342271579),(1831,122060220710935),(1832,6936804533563976556697),(1833,2576170576490284032236265043787782),(1834,4259615215139179625607818890244983145778774022),(1835,120960709206212),(1836,13577835024694687432752),(1837,9334881263146218266772),(1838,1582216129874555527191914881269764),(1839,76776124706047714859458758),(1840,628947897159989207148763996310),(1841,63477898215840277688793395428265082942),(1842,29318849481636657039089684),(1843,9076766473646994014360),(1844,959374485118951577),(1845,4686036004053637849120),(1846,1703893262380692226441883934670854),(1847,136905707937945),(1848,16711606425),(1849,9335178527112722604205),(1850,4103794509202188410445798591619170311634026521),(1851,959367887847628934),(1852,229256698241132),(1853,1031445275377049801),(1854,37783433377473435439538224),(1855,108205022599515166275854406),(1856,1139547609284477014),(1857,15237582630764162039870),(1858,119997251088368065889599494),(1859,2576145827663652890332513010057222),(1860,208915598811243),(1861,517249969199395741771411336494911381028870),(1862,21103644591356310488466182758950109190),(1863,89464680070535919931039782),(1864,1947304455407727419391091312623622),(1865,63144577091456966753701091441725644806),(1866,940942028867007175288410570820),(1867,107605761626497342771732516),(1868,419240837358325359305714266051415610802180),(1869,567611759686263561220191520715571594469382),(1870,119997251088368065554096134),(1871,940927525004258135419468030002),(1872,28135322722119053798801067406695994182250092609540),(1873,309519165960714326864380141609),(1874,13134635782615975370820),(1875,4685981958109330333737),(1876,1441205211434917905),(1877,435577381976939552253579224846621923803142),(1878,435579043897361967706576557386363226685446),(1879,1393950400484699764411160911033982307113762822),(1880,983017480915911195768203132934),(1881,2576175533992322258557043017588769),(1882,130870573697653067947089961),(1883,980563363679120083354257047618),(1884,8523233522849740816442),(1885,208915598680155),(1886,15237582629114559127614),(1887,119686534126683053747314694),(1888,2535603293492750608089669339357225),(1889,7971754532725210308949869229817860),(1890,1013427026294841501),(1891,170158797617887948390144828080598986915846),(1892,8191322758109069361175),(1893,314473646569911867457222787094),(1894,1144037465621504158),(1895,9187446938089251324056),(1896,9187446939738518765720),(1897,9076766475296261456024),(1898,562187348275498763073344709732034985476134),(1899,980486897386778786308777385990),(1900,15973802119),(1901,118781573940590636859768898),(1902,1724931987959431193),(1903,172884213530597627657624640681799020093465),(1904,4686036006804967432228),(1905,1441205211434975257),(1906,208915598762029),(1907,1855536377153175577),(1908,206716307038249),(1909,8523364153085176242329),(1910,13577312604388730216457),(1911,886403455877045606638934573094),(1912,127008023036070),(1913,107598382910851808959569961),(1914,982954919004746136508650536964),(1915,107605761608481292780216356),(1916,1387137825643929619),(1917,8053089726611606117099180201844742),(1918,544991086893244457),(1919,983017480915911189170462179332),(1920,1148541614467727558),(1921,1703885825068828578299368362262532),(1922,10883930309550351187974),(1923,135254830145749),(1924,76473782318448895560229018),(1925,8892371098751414640776),(1926,572025880273846376),(1927,208915598762085),(1928,11363649242107258019859),(1929,959366238379024541),(1930,6715389554328785559589),(1931,1711437685778554909),(1932,123159665344664),(1933,126039814538455210204176408),(1934,963886875000078361),(1935,103915996815404),(1936,828761848849604756),(1937,136905708019895),(1938,8486367059600433004593),(1939,13208440776058035019814),(1940,107598382897339361682628644),(1941,13134590746619634556964),(1942,65139919988403118505392991128179048454),(1943,13134644792563942072356),(1944,101166882300039),(1945,120960574963846),(1946,66498742336049359281422377),(1947,7822284272946888998961),(1948,7896071249241727221809),(1949,1121512863770214484),(1950,945862360236444737239870349374),(1951,1121519460839981152),(1952,9187487458390128197686),(1953,17114800224),(1954,6899911045416557453465),(1955,96720411951746562608578601),(1956,75263454514756167123238956),(1957,38388006967750141697368112),(1958,38388006967750141630259248),(1959,16711688318),(1960,101167217877050),(1961,14093884496543895527471),(1962,1711437685778685997),(1963,74357461130824696754151574),(1964,6490839071027344900360501602009129),(1965,1107986675685277831),(1966,196271215050844),(1967,527425930801901020290755633250),(1968,208922578247805),(1969,954848891030478876),(1970,1121527164602605737),(1971,103366240927802),(1972,103366442524730),(1973,15369568341),(1974,13134590743870720876589),(1975,609133602644387476056846033062),(1976,136904701305001),(1977,9187505470039053353060),(1978,1876135),(1979,16711614583),(1980,1121502422638190758),(1981,9150476873899524759625),(1982,567040921041059910566045466772),(1983,107598235323386771469148165),(1984,169882935984220),(1985,7971749565248537874576325514248198),(1986,1031441426750709908),(1987,1121532109049372820),(1988,1703885825068828578298268649332742),(1989,828746454008078359),(1990,99516339626008),(1991,99516339626068),(1992,15503646889),(1993,12148170806),(1994,945879886450987580949023612969),(1995,1441187617906696224),(1996,119988322805682997972582406),(1997,5071211536932491250450796930990230),(1998,517250301749810843667535316035428029693958),(1999,1711436585126076493),(2000,1711436584656314445),(2001,76775977105068579482165449),(2002,123158724780057),(2003,314474553264218049226805329945),(2004,9371972910221762240575),(2005,1744480360882367976155257424183302),(2006,100064081485887),(2007,117110539198621),(2008,14228070497),(2009,120960709206037),(2010,314470926117855854012699901988),(2011,127243907135471696648413220),(2012,9372053998112517374102),(2013,3568538480744489448426805905059256703998205958),(2014,3568538480744022923295058299559571949009215494),(2015,846779546632364180),(2016,1878069770264682516),(2017,1396185707433091110),(2018,16711614550),(2019,2398315446753187569689),(2020,792346309020375334826327679017),(2021,1085493419310841900),(2022,34714232178724922839074593154772590066843644985350),(2023,107599010140684363212816420),(2024,1080989268317118505),(2025,1080990369708310633),(2026,905319193217540233),(2027,945858734049520399439909863476),(2028,104465954168967),(2029,8412616109903590531145),(2030,8855446054062535483441),(2031,37783433377473436580388912),(2032,8855247895676850700337),(2033,326701314757180570288255003461004795748393),(2034,39881505278420896719108804305882718249),(2035,1108015815964745894),(2036,7748489600081777517864607317213207),(2037,562187348275498765794091954187457110925365),(2038,1396170314471628838),(2039,314470926117851349310339678249),(2040,14056905430107817402404),(2041,1441187617906622481),(2042,314473646569898379200141180978),(2043,9150611997834485768276),(2044,37782916828106973113630756),(2045,846777897163399321),(2046,176475307679764),(2047,3434487636977423559423958423682459249766711302),(2048,5152286703870671640895210871251078),(2049,9150611980242299723828),(2050,38388006913682204338290733),(2051,37782916796572980434305056),(2052,4464621029227231617069),(2053,176480140107884),(2054,4686036004053637849136),(2055,3568546647521194138901608314881882788102078470),(2056,26296534919090384597655577),(2057,1031441426616492230),(2058,17614096554156082120668578286408024070),(2059,1947304454500553425822304320954374),(2060,139100905971740),(2061,89464348029142592689324040),(2062,11437445230550092947478),(2063,1012664271464551554390421651462),(2064,119988433544700833395023878),(2065,1582206226354241226135316910358532),(2066,9334894775594569318548),(2067,11806353092076055748637),(2068,846777347407552660),(2069,117108257234972),(2070,100617461899412),(2071,314474553264218049226805272601),(2072,13614269152277721628763),(2073,135254360342663),(2074,17614096554156082120614530692296097798),(2075,1139540462862303419),(2076,1139511323186667673),(2077,119857371897885),(2078,1711436585461456925),(2079,107598382910851810973098061),(2080,824258249222234265),(2081,111225344855152481960067089),(2082,1711436585461579853),(2083,38388006967750141697073197),(2084,1693419987928916023),(2085,324047161981408834964442985315477113953394280393752582),(2086,35666521794940442994188313),(2087,1441214007527866385),(2088,29233333429788165203385047530061068733626219429894),(2089,1144037465621479455),(2090,89162965020890133151481862),(2091,1441187618846335024),(2092,16711606441),(2093,136904701190297),(2094,9076640358562769715350),(2095,1441221704109482016),(2096,16711950448),(2097,500956126496728230441361391447662582431788),(2098,139103053717532),(2099,623997043623015540376983994440),(2100,9150580424255361155100),(2101,5071211536932491250450796998221992),(2102,8154280603887161753628),(2103,1139545959749345463),(2104,1139545959749312570),(2105,1121520016635592790),(2106,7221164292125854213384987365621828),(2107,170159296342097312103119500359980041125916),(2108,9371954913972778917942),(2109,16980582526),(2110,1080989268317249641),(2111,9224480051020600803506),(2112,136901412847718),(2113,38386863053418397889306665),(2114,1135017065582436377),(2115,1121505171081592934),(2116,16845856894),(2117,15033081881),(2118,6862760788310314188820),(2119,1724948480633823264),(2120,99516071190612),(2121,1085493418573504685),(2122,982950083301467680192250159110),(2123,1139511323186634780),(2124,842274297536028820),(2125,9335047913924751196309),(2126,120960574455942),(2127,9408947465916823945366),(2128,11806753946530302402589),(2129,136901614297112),(2130,1703885825975744321954173023305734),(2131,1144040759390822424),(2132,53171067135856878937199985573459329030),(2133,1121497472486260760),(2134,8412679115214369923109),(2135,6490997545788787330584058949804073),(2136,229256698241116),(2137,614082642533764725782048677981),(2138,102263104741439),(2139,277332120513269112250800029745),(2140,118209782374553),(2141,1441205213448380478),(2142,136904701304985),(2143,7416419866284607570065),(2144,113945944521177554177499198),(2145,5132058765743446257216839363133590),(2146,16643792981),(2147,3568522166964807085882987839524014530547261481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c23383ad03d9 0x58458d84451f7a 0x24fc43d893d126e 0x5541c141cb91d6) (w 0x318c1e18fd501ee 0x2dcc861833d06e2 0x155432f81cb0642 0x419447e41cb8cf6)) (q (w 0x68c5a78a2894cf 0x228c4e881611f7a 0x143453788ff1412 0x1e4486281cb0922) (w 0x213454c876b195a 0x5b60b685811dd2 0x72e4758f171299 0x35040d08eff1d61))) (q (q (w 0x28544f488bb1f7a 0xe0c1c482511e2e 0x124447f4b9382c2 0x5b60b686e098c7) (w 0x3e2277fc491103d 0xa7413f82810042 0x9140cd8acf03c6 0x250418f8db89f13)) (q (w 0x32d47c484c51b73 0x12442868a3113a2 0x160407181130bba 0x1dac3c8884115f6) (w 0x3ba44218855109a 0xac1478c988bbb 0x3ef45c98c629f7b 0x5b406d82c30bba)))) (q (q (q (w 0x21343c88a99218a 0x5b6774884310aa 0x177c19090650d31 0x19ec47e883711d6) (w 0x17767cc8d408587 0x24dc43d82811ffd 0x430c14b893d0712 0xb0c0b08383067a)) (q (w 0x27432f829d0336 0x228c4e885dc8587 0xe0c1c4849104a2 0xa046b0887502c2) (w 0xb0c14b829d0c3e 0x27454c884115f6 0x3ba442687911a86 0x3aa438c42c38aaa))) (q (q (w 0x9fc14081a10dd6 0xa7447a887311f6 0x36f47128b93052e 0x2740798d430586) (w 0x2a643c8885502da 0x4314774884d1086 0x5b616b89591232 0x2a64420879d1b55)) (q (w 0x3612161c84d0f22 0x13bc2038ab1066a 0x52407b4407974a 0x119c25e83d1082e) (w 0x11141e1847f08ca 0x26722eec65f1636 0x58482f88378922 0x101c2ee8c6390ea))))) (q (q (q (q (w 0x2a643b58cad0586 0x3ba4420884d15f6 0x5b486285550b02 0x350e2488920995b) (w 0x1554656891f0bba 0x26447c44cada18a 0x38c0898407137a 0x2a643c8876b18c6)) (q (w 0x210442682c315f6 0x318e6a185811dd2 0x5b48628cad01b6 0x36162aa85dc995b) (w 0x373c65a8515106d 0x2a644208afb0a2b 0x36ae4218855109a 0xb0c6d580db1b09))) (q (q (w 0x36c2ee4d859dd2 0x247c24889210bbb 0x43142aa8cad1b0a 0x17744b04cad82da) (w 0x1554656895f0922 0x264a656d0c505ae 0x21343c88dab957e 0x23a26e7c09d1dd2)) (q (w 0x247c60c80b902c2 0x373e04e8dcf1226 0x11143d3870708fd 0x23b44b08d750cbe) (w 0x2e433a83450922 0x3cc6e7895f12a6 0x431416b816d195a 0x5b61fb86e681e7)))) (q (q (q (w 0x11da079c0f313cd 0x42cc4ff843b0772 0x15dc2a24477875a 0x11dc52287e70a52) (w 0x32d4262846b073a 0x21ac5ae88550fd6 0x252a23bc4fd10ca 0x35c46c690af1a8a)) (q (w 0x28bc69d886d1532 0x24248348ba51562 0x28ba383ca210d0a 0x1e9c57d8d3b0bba) (w 0xd1451087071aea 0x3cc4d747079326 0xcd4558869881e7 0x21c0a347eb89de))) (q (q (w 0x197c06d80fb01f2 0x21ae86288a0810f 0x2884558c487145d 0x236e06d88da995b) (w 0x14346564d458cbe 0x34c2656c0f31a8a 0x3bca698c65f01b6 0x1a641ce8a290b56)) (q (w 0xc8c3a084ef0bb2 0x3eec51445d98cf6 0x3f2447f8ac902c2 0x2a643c88b5d0bb2) (w 0x2584774884d1086 0x29bc50488a313a2 0x21c65685810922 0x2464079828f204a)))))) (q (q (q (q (q (w 0x13147ec8dba8bb3 0x3e2465a833d1282 0x258485f86692182 0x12445378a3113a2) (w 0x21c22580e30226 0x1dac3c88581051e 0x3ba44218855109a 0x25845c988fe9593)) (q (w 0x1e4442a8ac90922 0x3ba442688431532 0x23fa564c28f010e 0x3e5a6a2ca311e2e) (w 0x5846e7c85f1532 0x124447f89411a8a 0x2b241518f450632 0x17646a1828f010e))) (q (q (w 0x3cc1478087195a 0x15dc6f045d993ce 0x197c37e4ac98a52 0x3cc77f867b051e) (w 0x35145438ee88dfb 0x34c42488f459242 0x2e407985550dfa 0x17664f38cad0bb2)) (q (w 0x318c37ec49112c1 0x3cc2aa85dd1bb2 0x318e2ec8cad0896 0x34c637e8d851a85) (w 0x2a646c2cd711281 0x198c7a2884d065e 0x350c2488581133a 0x1774698828b0546)))) (q (q (q (w 0x112c079855518c6 0xb2a631c5d9195a 0x36c22290b90466 0x30644b042338cbe) (w 0x21d40b08491133a 0x27405d80b90466 0x176465680f318c6 0x3e4062847698c7)) (q (w 0x417c383815514b2 0x34ec4368a990896 0x264c2aa85dd145e 0x2dd451744779bb2) (w 0x11dc05c89090466 0x318c4958993068a 0x26bc0798cad0bb2 0xe0c76b838881e7))) (q (q (w 0x3be2119cdbd1d7e 0x8cc23bceb10502 0x3ce07989ce8bb3 0x2ebc32f80db1f71) (w 0x207c191828f0cf6 0x1dac54c90c68e0f 0x13145d088a098c7 0x2154006849d196a)) (q (w 0x1b946dc4cad9086 0x36f426284c707f6 0x285c5de8cb51c4a 0x274424e8a310cba) (w 0x32b45158a091146 0x213454c884115f6 0x3cc383884310aa 0x1aac0a9830a8dcb))))) (q (q (q (q (w 0x36c1478bc71962 0x1114533846482a7 0x32d2355cf630896 0x127448588fd03e6) (w 0x215437288ff0d56 0x28720f9c4911086 0x1776515849d0bba 0x318c334886d1929)) (q (w 0x197449f8a2313e6 0x32e423246ab81b6 0x280449d8c6310be 0x197435584450582) (w 0x1aae04380db0b2e 0x271c1df8c0702a5 0x165c14786ab063e 0x198c24e8707103e))) (q (q (w 0x3cc0f985dd10ea 0x17620a9c49112b2 0x2a6445789dd141e 0x27342ec41f38f22) (w 0x1e4454c8a05113e 0x1c1e2228af48dcb 0x318e32e8a67851e 0x282445189d10bb1)) (q (w 0x12740f986e518c6 0x256a0f9c7911532 0x257c58d83bf094e 0x258432e80db093a) (w 0x318e42681f312ce 0x21343c88a991725 0x25b25c9c84310aa 0x210c42a8b931e2e)))) (q (q (q (w 0x2e4c2488c629727 0x295e52b89f298c7 0x19742cb828f0e0e 0x217c78b4707903e) (w 0x33aa656ca230dca 0x1aac1608735158e 0x3f22355c65d010e 0x28b442f90931532)) (q (w 0x1aac6a28a6f1452 0x16342c98707195a 0x127424886630bba 0x1bf2383c113051e) (w 0x257c253895b1dd6 0x318c3838967093a 0x25320a9c0f302a6 0x373c4a046fd8632))) (q (q (w 0x2aac0a947079a8a 0x42d43534153851e 0xb0e161895e8e6b 0x2f0a555c153093a) (w 0x23ec04acabf012a 0x23b447888f510e6 0x2aaa631c84d0f22 0x17344d14aab974a)) (q (w 0x271404a4cad949e 0x129c4ca889713e2 0x32b4775884d0f22 0x36c222847f09f2) (w 0x2564208afb0cbe 0x2544a985cd12d9 0xb0c222847f09f2 0x197c06d8aab093a))))))) (q (q (q (q (q (q (w 0x210457d815301e6 0x254c69d8960812b 0x101c4de88368587 0x2bec04a82c30a1a) (w 0x25428a81531082 0x210457d815318c6 0x210c42a884d1532 0x213454c81532142)) (q (w 0x2bbc1c14095a05a 0x58427c8675068a 0x3bac43a847f132a 0x127452b8ba3088a) (w 0x101e06d865f094e 0x14564f989b316f9 0x3bac4ad90b90d55 0x177420386630a2a))) (q (q (w 0x54c079846d01b6 0x101e04a84a7093a 0x28a451690931281 0x27d42c68593137a) (w 0x1244331899d12c2 0x129c0a984070a1a 0x25648c902d012a 0x129c0a9ca571439)) (q (w 0x198a203c0f3093a 0x26342034515909a 0x1434203c65f01b6 0x12440f988fe8b9b) (w 0x21342e689590172 0x7ce203809501e6 0x16342c982b91451 0x129c248866313ea)))) (q (q (q (w 0x101c0f982b98a1a 0x2e42ec887483e7 0x14344cb88871322 0x2a643c882c3157e) (w 0x274420884d15f6 0xae40f98407012a 0x40ac7d841f3880e 0x54c28642b99726)) (q (w 0x28a48498a2c82a7 0x2e4643870713ea 0x54c05c887502c2 0x1244331858d0b26) (w 0x7cc15c849d094e 0x28720a9c09501e6 0x197446d41f3893a 0xb5c05d81f30a1a))) (q (q (w 0x246404a80f302a6 0x2e24680409593ce 0x1e442ec40f38336 0x7ce42f81539532) (w 0x2544d742b99e2e 0x2e46b587ea812b 0x25604a89ce880f 0x24ea286c39b178d)) (q (w 0x39822e6c941091e 0x94c69045dd81b6 0x25673880948d57 0x23e2383c2531fbd) (w 0x2ddc14a47eb891e 0x1e9c3d48afb1502 0x1aac51648378706 0x68c66148db9456))))) (q (q (q (q (w 0xae4481498d945a 0x291c50688ab13b2 0x1d8e3b185629367 0x295e30f861b1541) (w 0x403a550c27d1c71 0x1e1c547879d0f56 0x41741bc4aab9786 0xb4035806d1fb2)) (q (w 0x10c5b54aef8056 0x12447bd89fe9727 0xf0c2ee881f0786 0x2bbc5c9809505c2) (w 0x310a2eec09505c2 0x197c40f4ba38172 0x3ee01480fa9887 0x17725a0c0431681))) (q (q (w 0x34b22eec4911886 0x17744f34c438bce 0x2c2c4e780951f22 0x354a04ac09505c2) (w 0x2acc57d855d0c36 0x25604a89ee8bbb 0x39b2550c66f1541 0x1c9a631c27f0502)) (q (w 0xa747bf827f0502 0x32b676d8718990f 0x34b638e82511ae5 0x34c39687311c02) (w 0x10442f8839109fe 0x15841438b770046 0x2fc480e8a771fda 0x2bec5598793036e)))) (q (q (q (w 0x34c6426876b1082 0x25c25b6c3a116d9 0x34c26a2c34b068a 0x3e52698c5810696) (w 0x14c26b5c79315f6 0xe9c2a24d738366 0x22260d788889b73 0xacc15a80cf1a2d)) (q (w 0x1cc469686ea9b9f 0x5042f880d30e5a 0x407453b8285050e 0xd2c0db8bf11ad6) (w 0x2bd22f8cab30f26 0x3fb43174af5851a 0x6dc2c08d6b203a 0x3f0a317cab30f26))) (q (q (w 0x2046604d2d9112 0x19a46d48e869c73 0x19a42688ec09cc3 0x3ac619982a89cdb) (w 0x4092760c0b72131 0x2dc7584ed7851a 0x217c54c8d009db7 0xcbc34589411df3)) (q (w 0x28c433484d10552 0x2544bb4f45942e 0x8c01282b09ec7 0x2af655e8cb49ef7) (w 0x2a6a7c4c15b203d 0xbc476b4f958162 0xa341788b0e9f73 0x3ef61468b0e9f77)))))) (q (q (q (q (q (w 0x3f26128815f070d 0x3262556caad1f85 0x187c67d4c99851a 0x196c15882b5035e) (w 0x34c66988ee899f7 0x24aa7efc3bf0525 0x89c1594fed893a 0x20bc65586a89fff)) (q (w 0x55412883869957 0x33ee0628cfaa01f 0xad280fc3bf1962 0x31c613c863118e2) (w 0x407e57d8793203d 0x3f0a6dcc1a51b71 0x18ac638430d861a 0x3ff67fe8382a04b))) (q (q (w 0x372415950698162 0x428610d821f2127 0x4262727c3b71c9d 0x254284cc0b705e2) (w 0x2d2c4c150af963e 0x1e5c43386a8a167 0x349440c8ca30bce 0x1b2424d89e3138e)) (q (w 0x126c4e350bf8696 0x4316243881ea187 0x42fe4358095217e 0x61a863c0b71f71) (w 0x21b4434879b0fc2 0x61e1a585e70d52 0x42fc863d0c712b1 0x3e285fcf6310d6)))) (q (q (q (w 0x256a864c0b705e2 0x259c5f990cb8936 0x433e2438960a19b 0x1a9c4368a991b19) (w 0x24c2868c34b0cea 0xaa2869c333066a 0x280c86ac0b705e2 0x35c48688eb521a6)) (q (w 0x19d4353886d1532 0x3d8c1a590bf1326 0x1e5c28d50bf90d6 0xd2c65185e70afa) (w 0x254840451b84a6 0x278a28dc51b10d6 0xefc0e450818d92 0x43463648a2c8393))) (q (q (w 0x146e435851b2101 0xc04410c0991041 0xe4c7bd8b350606 0x64c0d087930f3a) (w 0x330c3b785e50f4e 0xd2c13d8b531b1a 0x146c7b150818cea 0x15f434e8d1a8a37)) (q (w 0x219c3cc87e1036e 0x431c43547998f2e 0xbc44ac50c78a36 0x31423e83c318ba) (w 0x259a86bc993166a 0x43665818d2505e2 0x1e4c3d38519070d 0x13e41a590d921ae))))) (q (q (q (q (w 0x435e4c98dd504a6 0x396e05b82f11cb5 0x30ac86b8b1f12c1 0x37564c984fd1baa) (w 0x19446388e5b1405 0x434c86a895898e3 0x31c43c987a71ae2 0x264c6ea90d10696)) (q (w 0x13e427e851b218e 0x21ac7b18095217e 0x21b4635451b9142 0x34638c34b1d6a) (w 0x42fe58f896c9bab 0x264c863d09912b1 0x194485f84d117aa 0x3f0c57586a6a1a7))) (q (q (w 0x42c443250d58cea 0x42fc86bc4d118d6 0x3754435834b0ca2 0x433a86ccf630a36) (w 0x6dc86a89932132 0x193c85f50cf8696 0x433c86b90bf949e 0xd2c4358dd521b2)) (q (w 0x39b26eac51b1ec6 0x29da736c00d0696 0x15f468d879915f2 0x7244ad4a778bce) (w 0x25458f89670936 0x72673690d30ca2 0x258405b82f11e89 0x375427e8e6d0392)))) (q (q (q (w 0x146c7b1834b10d6 0x2be61788f208393 0x24fc75a895f016e 0xd2c4368a991a02) (w 0x39b62888cb49bab 0xd2c7a2ceb510be 0x2c7c4af50cf9446 0x285c32890cf21a7)) (q (w 0x288c6ea8c6b173e 0xd2c435851b0392 0x187c5f841c99ec6 0x23b228dc79914ee) (w 0x72443a4799963e 0xa046bb8b768393 0x10a4724878904fe 0x1484364898704a6))) (q (q (w 0x2c40a987ff10da 0x25ec4ba888302c2 0x2c343544a7789a6 0x2c360b082530bce) (w 0x2c346bbc6c9130d 0x375662e8984961b 0x3512586c2f1161a 0x25441788b0d1f7a)) (q (w 0xbc45814a7794ee 0x121c4a8897f161b 0x220c53b898b0572 0x29de04a897b12ea) (w 0x1d243a181090231 0xa040d087a90de2 0x39243c4838904fe 0x3064364898704a6)))))))) (q (q (q (q (q (q (q (w 0x25d444181610162 0x34dc6ea46f189a6 0x35141c287a715f6 0x261c1298c991326) (w 0x1bc44a882f10d92 0x1bc6328888502c2 0x1bc44c582b9215d 0x13fc27e897f0ca2)) (q (w 0x25ec4be8a7709f6 0x21ac04a888312ea 0x74462946f18392 0x58413d8e49106e) (w 0x1e9c1c14a778696 0x39260c389e29bab 0x264c7dd90cd12c1 0x121c1598675035e))) (q (q (w 0x1e4c57d8b770d4e 0x58412983870f4e 0x31727ddca770696 0x25a452590af85e2) (w 0x29dc3648e491f76 0x2b3c4e18cae94ef 0x287c12990d30696 0x2ddc50e86c90c9e)) (q (w 0x1ea457d8d6b1502 0xd2c53b8d750f4e 0x40743c989b894ef 0x2ab46ba49b9818a) (w 0x11f40178c991326 0x25a451686511372 0x13e41a581b70a36 0x407c86549b989fa)))) (q (q (q (w 0x25847f083870f4e 0x30ac58f834b12ce 0x58483486c91372 0x29dc27e84f90696) (w 0x287c3df85669373 0x6bc65886c913e6 0x328c5d580c5143a 0x1e9c3c986511c2a)) (q (w 0xd2c6ba87ad1002 0x26e450b865121a6 0x1efe53b84f909fa 0x134c55e848719e9) (w 0x25b417881610696 0x5842699069157a 0x317450e44d38696 0x1e4c42a8bb317e2))) (q (q (w 0x257c3d387a905e2 0x288c26b82b90706 0x134c44f89cd140a 0x584378834b0f7e) (w 0x34a0e4c86b0392 0x2462269c43d0882 0x2ec45d541c98392 0x1a9c3398e868de3)) (q (w 0x2b9469b47bf8d52 0x7244d749b99aea 0x1e54432812a8393 0x17762f385dc8257) (w 0x25e253bc64f1cbd 0x3ba425389851a4a 0x25ec4778153109a 0x2ab64c4888312ea))))) (q (q (q (q (w 0xa5c062809d1ef9 0x1ea43c98a811c2a 0x21d40b083830f4e 0x9ec1a5829105fa) (w 0x111404a8ba5155a 0x2e9443a4ae58392 0x198a657c1c91763 0x2a0461687e703aa)) (q (w 0x3ad41c1884d0f52 0xa44657816118a6 0x7245d28aad0696 0x24923f3cae5012a) (w 0x2df45a78927168e 0x1e4c4228e15018a 0x129c3d387ab1236 0x23a41a581610706))) (q (q (w 0x2e943f389111256 0x1f9e0e48445012a 0x292623383ad1491 0xa5414e90210a89) (w 0x1e445ae88551d6e 0x2a2c42688430b66 0x16340d18efd0cc6 0x23bc05c8a491306)) (q (w 0x25ec4c586690572 0x29264c4888312ea 0x31c2556c4a71401 0x198a572c34b1e8a) (w 0x2b940064caf8b1a 0x246a524c4451492 0x33d623383ad094e 0x23a454788591e2d)))) (q (q (q (w 0x392604e80b91536 0x397e334834b2181 0x129c32d8fdf1235 0x249472f8b47124e) (w 0xd2c3348e4919ea 0x2924488892b125a 0x2540e484450fce 0x2624248897e8fcf)) (q (w 0x3ba431788409493 0x252a67ac34b1a62 0x2d4c77f8909080e 0x254524827b0696) (w 0x75433189e6880f 0x21343d48a81185a 0x58475a838318a6 0x254524834b080e))) (q (q (w 0x101e532898883ab 0x7560e487e703a9 0x754524cd431255 0x124451841d58fce) (w 0x31c2572cae514cb 0x2b9452c8a2f09fa 0x1f9c0ea8a49080e 0x2a641c141d5812a)) (q (w 0x1f9e0b08aa8880f 0x198c2c98d830a99 0x25dc1a58bb10fce 0x2b8c27184169493) (w 0x2df41df846501b2 0x400c52080bb0cb6 0x1f9c3318ceb0b1a 0xd2c67a8bb11492)))))) (q (q (q (q (q (w 0x11140ea80e312ee 0x24644f380950392 0x1f9e18d8c1083ab 0x29265be83bf19f5) (w 0x2b960b084d71579 0x31aa675cd1108fd 0x1e4c57d82b51c5e 0x3bfc0ea86e099eb)) (q (w 0x209421086fa83ab 0x108668685f30a62 0x1220eac1d513cd 0x19c0a480f707a2) (w 0x2e8423384bd082e 0x31404e848108fe 0x1e4c5408e151536 0x5841c187a70f52))) (q (q (w 0x2ec41a58651088a 0x2540e481d512ee 0x19e1a58fea8093 0x1e4c6b58c6d2039) (w 0x12602489588293 0x2ec1788aff1741 0x1260ea81c90092 0x29da1e8c39b1745)) (q (w 0x175c1f7464b8c96 0x10145d1844707a2 0x19ec19184ef0d32 0x2d4c49c43d18e82) (w 0xf4613d834b07a2 0x251c0f686c90c95 0x1e9c27e8d6b106e 0x23ac7a3894102c2)))) (q (q (q (w 0x101613d834b16a6 0x37e34980df102d 0x37c2ebcd65102d 0x276206fc3210cf6) (w 0x123c21089c5169e 0x19cc208881f01a2 0x1a9c35485210ce2 0x27447c1872c8843)) (q (w 0x108427f84fd01a6 0x27406f8465098a 0x385454d8e430126 0x1ffc43687931502) (w 0x1ea401281b3036e 0x35d46298eb50f4e 0x38c202887502c2 0x37e1e8827b0696))) (q (q (w 0x34ec352908121a1 0x19d41a58eb510da 0x7247b180df1326 0x3ee206fc04903aa) (w 0x23ba1e8c9590176 0x25445ba82f11db6 0x1e9c6c2440592fe 0x2fc486a879309fa)) (q (w 0x2562210c283036e 0x192e5d186311cb6 0x1d064b08c2b163d 0x21b44758a991ae1) (w 0x10843a08d3b16ea 0xbc419882a88e83 0x29de4b087ff8176 0x29dc5ba87ff11d9))))) (q (q (q (q (w 0x3514202864b0e82 0x25406f83d11326 0x246402481d50392 0x194405c8dd08093) (w 0xeba06fc1c903aa 0xf9c4c184470b32 0x131c7ce846508d6 0x1a2412884c509aa)) (q (w 0x38946de8d8b0d16 0x420c54c88550702 0x2e7c27e886d10ca 0x25ec4c5897f0cd2) (w 0xe0a1e8c88312ea 0x7e2202c3811d66 0x322ccc10707ca 0x19a41c9464b880a))) (q (q (w 0x684781474193d2 0x1d0413d82951536 0x3dec70a8bab0362 0x1e9c3d487931502) (w 0x38c1e8827b0c96 0x44c024844b012a 0x3eb406f81c90172 0xae447740df812a)) (q (w 0x220c4ba897b1316 0x35d4202890a87a3 0x15342ed86e2880b 0x390c56789b30396) (w 0x10143d48a8110aa 0x12406f83d104f6 0x37c1e8834b012a 0x39da06fc049012a)))) (q (q (q (w 0x22144a881cb85e2 0x37c586895887a3 0x43544c9440583aa 0x42fc27e9099036e) (w 0x251a325ca3112da 0xd2c2108931215e 0xc0c06785988843 0x1e840d88b350602)) (q (w 0x435439f876d0f36 0xb0c27e871910da 0xd2c4b0887f12ba 0x9442108af90506) (w 0x264c6b383811c4a 0x2e40898d01218e 0xd2c202864b0cd2 0x37c04a81c907a2))) (q (q (w 0x1992161c1d50092 0x264c1418bf11856 0x2e7c4b082f12132 0xb0c3d3879315f6) (w 0xf441a584050c96 0x1240e481d5012a 0x221471842c381be 0x3d647df44058176)) (q (w 0x35d40e588ec8843 0x72e32884452066 0x52485f8ae50f31 0x111432881cb0f4e) (w 0x72e04a83d10696 0x2ec17884211325 0x28c44b6890b16ea 0x2cd47c583828b33))))))) (q (q (q (q (q (q (w 0x108443689930f36 0x23fc05d82f1173e 0xd2c2cc8d7511da 0x42fc27e8d6a8843) (w 0x317451545999462 0x135c1788bb317e2 0x16645cf88ff12c2 0x1ea43c98afb10aa)) (q (w 0xd2c0e584210f4e 0x25406f82c307a2 0x37e02481d50392 0x19c0e5c8530d15) (w 0x2e842628b0d121e 0x25448884450ca2 0xb0e05c892d0cd2 0x2a6c0c480cf2149))) (q (q (w 0x9ec14a8e151756 0x33e43b8917121e 0xe0c06281552191 0x33c84c8993166a) (w 0x21b454c87910f36 0x44c1618921173e 0x7540e4844b01c6 0x24441a58049125a)) (q (w 0x23a2067c09501be 0x12449680cf15ca 0x25406f89110696 0x38bc3534049935e) (w 0x2bec7f48834819f 0x178c5b240df8f26 0x54476641c9835e 0xeb41e18e1f0902)))) (q (q (q (w 0x7563288ba108ce 0x162434388091de5 0x1244e742c38b72 0x18bc3b585f08093) (w 0x16047748841109a 0x16341f343d18696 0x31dc35284d90b36 0x1a2c5de84b30cc6)) (q (w 0x213442f886d16a6 0xd2c75a827b18e2 0x146c0c344218cd2 0x16e480641878696) (w 0x1aa22ccc2530a37 0x39422f8c411081e 0x2dc568462f85da 0x385a39fc3330c97))) (q (q (w 0x2b6c03347998166 0x4bc0c247ff84f6 0x7a4396808d01a6 0x62404e80f70dd6) (w 0x2a6c06280930032 0x1e4c5408e15185a 0x314c3d387a9035e 0x38c08981611aea)) (q (w 0x2c0c47f408d8696 0xbe42438fc4825f 0x22a0c2c86b0092 0x22e2098069039a) (w 0x29620c2c1851141 0x2dc43a41cd893a 0x24247fd896a83d3 0x12744c444139686))))) (q (q (q (q (w 0x2a6485d8c6a90d7 0x29de429885f15f6 0x144428f8d5718d5 0x377a53bca770d16) (w 0x2b3e38c86f51df6 0x1cb4423905301a5 0x23437580290086 0x1114236804901c6)) (q (w 0x1e4c70a80c5030a 0x2361a58d750f4e 0x2d3c4ee8b4713b1 0x138c04689c51492) (w 0x27405080ad08ca 0x21146168a9b0312 0x943c98afb1502 0x314c3d387a90f56))) (q (q (w 0x129c43a81611aea 0x2e942228f630696 0x279c77f89e7030a 0xf641d5808a811b) (w 0x22e17c8043185e 0x1cb64bf848f12f1 0x2b6e17c8afd1745 0x28a23f5c7eb103d)) (q (w 0x3ce412b8b4b159e 0x15ec354860d09fe 0x27d40dc85e7084a 0x1b244e88a2b145a) (w 0x20043d48a81004a 0x1e9c57d85f10f5a 0x27f20dcc34b1aea 0x6e424789fb178a)))) (q (q (q (w 0x35d462987a715f6 0xd2c56d87eb02c2 0x1054581808b0e5a 0x23417c905b0d92) (w 0x2360c28049012a 0xbb475841b992b2 0x18ac0b4472d8172 0x2ec222846716fe)) (q (w 0x28bc5ba899282d3 0xd2c396887514de 0x3b5c0b4809512ee 0x61405d804905da) (w 0x2cd44d5472d8372 0x1e9c3c98afb056a 0x3fc06281550706 0xd2c3968043166e))) (q (q (w 0x3b5c0b4809512ee 0x61405d804905da 0x3af451641698372 0x35d45ba87a71456) (w 0x18c458041b98cea 0x22c30280bb156a 0x416c36484151606 0x254046816905f2)) (q (w 0x260a045c1850092 0x19a453b408d969e 0x22c4bb834b001a 0x1e44652408b812a) (w 0x22e04589ae812b 0x273a0b4c0b11981 0x4c40b4408b8116 0x1e443d08383052e)))))) (q (q (q (q (q (w 0x21b412b82431532 0x61633a8d591a42 0x179c5598afb1cc5 0x1cb60ab8ace8c0b) (w 0xe041c182af00fe 0x87c6b18cc08fd7 0x38524d5c38300fe 0x42a40998d6315d6)) (q (w 0x32d2537c34b0706 0x214c54d8a7788aa 0x15645d54adb8f0e 0xd2c3c98afb15b2) (w 0x1e6c5d5455984f6 0x1d5c20c81890c4a 0x6405184cb09b2 0x2a6c5378bbd196a))) (q (q (w 0x1e1c3d38853185a 0x32fc1a58ff50ab2 0x2eaa20cc66904f6 0xd2c3c98afb1112) (w 0x29be11c8bca9113 0x156441a847318d5 0x19a41a5879315f6 0x2bae2e38e6a88e7)) (q (w 0x2a8a045c08b13dd 0xe0c417807f0436 0x2a443484aa38702 0x24c5514af990aa) (w 0x3e02049c019106a 0x3ab2551cacb0b8e 0x2dc7904affa02a 0x2bfe7138afe9603)))) (q (q (q (w 0x2c362558ca711ad 0x2c7e33984fb0d4d 0x1a625a1c08b11a1 0x41fa278c4f10bc2) (w 0xa3c0ff8f09021a 0x43633d84f10ca6 0x7fe4e7849f1685 0x1ee41d444f19142)) (q (w 0x150c2dd88108bc3 0x204630d86730a8a 0x32d46d48e891d8d 0x1e24547816310b2) (w 0x2d0e33480ab17ba 0x3f0414b84cb1af5 0x216465a4b479502 0x3a645958a8f0996))) (q (q (w 0x16bc5a387a91b62 0x3a625d2c0ab0b7e 0x217c54c87911b62 0x64c0d08ba5177a) (w 0x132c3fe4bb19686 0x56438c83fb0b36 0x36f46d88bbd196a 0x1eac42c86a50706)) (q (w 0x19a43c38a8f15f6 0x2af626d8abc985f 0x31b642a8ee5168d 0x15435185130109) (w 0x3adc26a8ee50b36 0x2f8457d8855196a 0xd43d387a90f5a 0x35040548db104a2))))) (q (q (q (q (w 0x59c74e829d0e26 0xac7cd40558cd2 0x2f86112855c810b 0x264c14582d9161d) (w 0xa2c16a8b0e994b 0x329e5638940961f 0x33ee14582d51639 0x32ca686c00f1cb9)) (q (w 0x94c48c4d119c02 0x344430f8f2c9a63 0x1412688c5f11966 0x32944c04d439396) (w 0xaa26abc34b068a 0x87c7654d679f1a 0x384c49c4d6b8436 0x1a6c1bd81fe9af7))) (q (q (w 0x360e6bd899283ff 0x30c26c2c0231f55 0x121c8554c31851a 0x168425d83049ba3) (w 0x31ac3528db10132 0xd441a98bb70606 0x1e7457d8a99166a 0x19a4429885f0f26)) (q (w 0x25bc59a43058506 0xd4e3d387930f3a 0xc143c981b11f85 0x2bec696430590a6) (w 0x58c38c496f8f26 0x2edc10386889a5b 0x38be334879f10aa 0x262a724c4331059)))) (q (q (q (w 0x39461a58d451f7a 0x304a37ec31d0df9 0xc6c4744c138cba 0x16f47da4e5b9226) (w 0x179c7a64e5f833e 0x13e42628d889cc7 0x132c3454d898c1a 0xa947c680c09d0f)) (q (w 0x156a758c28b0896 0xa922adc391072a 0x17146644eb383d2 0x104e19784129d7b) (w 0x3b2e1e28b451459 0xe12766caef0735 0x3b3460243858496 0x122c5184ecd8cbe))) (q (q (w 0xe160af83849daf 0x293a76dc3991d99 0x41645264efb98ba 0x8dc044882c9e07) (w 0x2bbc164814f0ace 0xa2c781865d038a 0x53e02e816a8113 0x15d211bc24d1c89)) (q (w 0x2dec2e38859100e 0x84421982749e07 0x29ac1168a7507b2 0x153431584390086) (w 0x1b5433283b11796 0x10c21c83b48423 0x36407e427594f2 0x7bc116826315ba))))))))) (q (q (q (q (q (q (q (q (w 0xf1406cc04303d6 0xed61e28b4483d7 0x30d413180411059 0x94c68f404184c6) (w 0x54c42f8ade8873 0x116414e462b8cd2 0x30d682a81ba9797 0x3d540cd8acd10bd)) (q (w 0xd3c6604acd84a6 0x94c6de8d8b0712 0x9f41a281849a3f 0x2bcc55d8ade830b) (w 0x6840c98ba49e43 0x15f472f4ba59686 0x3d162948dec9cbf 0x27f27a3cfd31486))) (q (q (w 0x57455e4f4d8946 0x340455d8f549eb3 0xcbc4c98947068a 0x3d8e4828d2b0636) (w 0x3df642a8e89168d 0x346a7c0c57b208d 0x217c57d87911d42 0x66412b824310a6)) (q (w 0x24bc6f98bbd0356 0x1a6c7e9883d124a 0x19a448e891710ee 0x249c49485e7125a) (w 0x1aac7a8492f921e 0x15f42f390471266 0x3aaa750c819030e 0x3d466de8383026e)))) (q (q (q (w 0x241c4a48ef915bd 0x3d4277cd0991c26 0x2f543c984db0f4e 0x3be44c990d51f86) (w 0x19a40ff850f11c2 0x6dc1a58a111166 0x2ef409887469df3 0x1e7c6e387a70cd2)) (q (w 0x1e543c984d90996 0x3f0c5ea8283060a 0x14a46d78b491326 0x22cc3348a431e8e) (w 0x3d640db89e11422 0xc161a58a4b1df2 0x19a4180859d1779 0x1e7c42a87a71a02))) (q (q (w 0x1e543c984d90996 0x264c7e18bd50506 0x241c18285351862 0xd2c0db8ef91eb2) (w 0x28444f08a4b130e 0x28c7be43059d42 0x78c2cec1a11f32 0x20a4818876b0f96)) (q (w 0x20403c860d1062 0x7fc28783891a3e 0x37cc2df85af0c56 0x3624345407984a6) (w 0x2bec42a88011aa6 0x1e43d387a90f5a 0x19a40ff88c902f2 0x23bc2f3857d04a6))))) (q (q (q (q (w 0x25ec44189750c56 0xd341a78ba5030e 0x25d44a88b131be6 0x15f42f3888312f6) (w 0x1f2a5a4c253030e 0x132c6168297212a 0x17942df868b1502 0x2c4c806885f0f52)) (q (w 0xd2c13d8eb51b16 0x22bc50789dd12ce 0x19a41298b49130a 0x2d245088fe49693) (w 0x24a182cb0b060a 0xc1448c4bd58266 0x293c0c3898a860b 0x2c2c182892d14aa))) (q (q (w 0x20640c38976860b 0x16745524c3185b2 0x3a343e5808100fa 0x2004345860d0996) (w 0x1e43d487ad10aa 0x231c43788cf11aa 0x16fc2d786690872 0x94c2be85e71be6)) (q (w 0x37cc5d2895880f3 0xd34129857d0bce 0x2063348439069e 0x84012876303c1) (w 0x36c43f7459d804e 0x20344098a990946 0x2041c883950ab6 0xd342ce81ff0a1e)))) (q (q (q (w 0x16fc3348439069e 0x94c2be85e71be6 0x358458a8d6c8103 0x1d8c04080788ec7) (w 0x1e633482530afa 0x78c30680350fdd 0x2063b288291a2a 0x85c10a81fd04ed)) (q (w 0x2d2417280788fdf 0x2ec203cc3051862 0x2036129834d069e 0x68442a8da9168d) (w 0x362c5ee85e50f52 0x2ac4068c2f1626 0x283c4ee896711be 0x2d241728079115e))) (q (q (w 0x278c33483051862 0x95c0ac8ec680f3 0xabc1c1868b1d12 0x19a46d4834b17ae) (w 0x2a6c228868a962b 0x21b4432879110aa 0x2d1e1a584191a36 0x10fc5a4c01d107d)) (q (w 0x21643c8870319da 0x2ac265868b10be 0x2004215860a887f 0x3a246f9885b0af6) (w 0x1f6c21f8e8d0b5e 0x179c3348d410df6 0x182e1a7834d1686 0x1bcc24680d501dd)))))) (q (q (q (q (q (w 0x3a2400080130996 0x21547be8fc10e6e 0x58c1c487a90f56 0xd345a180ab0c16) (w 0x350c6a94001869e 0x1a3424688650846 0xf7c26c85bf1f82 0x2ac2f386690002)) (q (w 0x337a000c34f069a 0x35605584cb087e 0x1e440fb827f19d9 0x214c42f852f0b46) (w 0x1db41268e8b0ffa 0x7de4f582570e32 0x2bec24685051aa5 0x3544f58bbd10a6))) (q (q (w 0x95c6a086fb0ff2 0x19a41a6834f0002 0x90c0ac81f68003 0x246206acda90996) (w 0x2a04040407980f2 0x14bc8314081853a 0x1e1c3c68ad91002 0x3e6441f8e990882)) (q (w 0x66c6a087190f6e 0x2040c981a10346 0x179c055834d069e 0x7fc28782530afa) (w 0x1d9c6a380ee8103 0x36c401a87ab0e6e 0x33c467641f782c6 0xfcc729808087bf)))) (q (q (q (w 0x1e3440086090c1a 0xd3c0fb8d4107be 0x15f4129833d069a 0x38f2040c0ab0bce) (w 0x94c04083811666 0x34844c9828f0bce 0x194c17288e504a6 0x25b445d89e9142a)) (q (w 0x293c0c3898b05b2 0x1e41828a55125a 0x27642c48a9e80f3 0x428c62e4081871e) (w 0xf7e0d781da860b 0xd2c4bb830500f1 0x16e42a68816860b 0x1ea442a8bbd0b56))) (q (q (w 0xc14211c2530702 0x4dc12b8cc0860b 0x31ac1c083830bd6 0x217c57d8a990d4a) (w 0x246221fc66910a6 0x31c44bd4305860a 0x7840128d548883 0xd2c2c4852d01da)) (q (w 0x2164403876b069a 0x217c54c83891b62 0x16e412986690d12 0x3b461485668a5f) (w 0x217c3b58df30bc6 0x2582076c6690d12 0x256c7d185a3891a 0x2a641c480ed0b2a))))) (q (q (q (q (w 0x94c327868910be 0x14bc40b8c5d05b2 0x2a4434d86690aaa 0x182e2aa852f102e) (w 0x25e4692848d12fd 0x2a641c480ed0b2a 0x94c334868910be 0x182c4c18a910696)) (q (w 0xd2c32785550a5e 0x182e16c895881db 0x3b618280ed00f1 0x1a361c783950a81) (w 0x2032076c0ed0845 0x9a2211c0811156 0x2f7413f82810342 0x2a643c88db119da))) (q (q (w 0x3d82134c34f069a 0x108c134880d90be 0x40d2134c5550a5e 0x16ac2a680811156) (w 0x2ef426582810346 0x3f046768bdd1b52 0x17943d48a8110aa 0x2ac1348b131b16)) (q (w 0xc14334807901da 0x200472c8a0c80f3 0x35843b188690b12 0x94c03c840b0822) (w 0x6340de40798cd2 0x2462134c30101db 0x12ec298407980f2 0xd4418186a518d6)))) (q (q (q (w 0x19a43c9879d15f6 0x3d4463543058506 0x214c42f8afb1532 0x104616c8c5c86a3) (w 0x253203cc07913c5 0x348c2b344239602 0x1e4006452f8a9a 0x27ae2518a0080f3)) (q (w 0x94c0cf8cc7046d 0x1eb440087ab0ece 0x5646d042378b12 0x2c4e09b8cc0953f) (w 0x1e60ff86d500f1 0x27e4599c4971451 0x1e6c062901c9687 0x2ec636a81fe974b))) (q (q (w 0x1512614cac71265 0x2acc5ae856103a6 0x15dc29487a70f52 0x30be113853083a7) (w 0x2dc415882850379 0x214c37a87930eba 0x40145bd8d6b0496 0x30c6065834b0cd2)) (q (w 0x1e1a220c40f0881 0x2b1c4a34cc781be 0x36f428186f499bf 0x2bec54c8c6b1b62) (w 0x3672678c85310be 0x5040fa4d158336 0x270c35386a504a2 0x1e4c5d581b30696))))))) (q (q (q (q (q (q (w 0x270a0face430f0e 0x1aac48249c38696 0x3a9c4b34d1f920e 0x3a9c40c4d2392d2) (w 0x1b2c03c4d4392ee 0x1944240407983fe 0x293c80689849a8f 0x367662e8a409b13)) (q (w 0xbbc00690471af5 0x26126d0c5e70ae2 0x2ed45278f250a36 0xbbc1bd8da118ba) (w 0x3228dc8171c3a 0x356443288550e76 0x26126d0c9930cea 0x79c82c81af1f86))) (q (q (w 0x2a641c0823918ba 0x1cec429885f0f26 0xd1433a807905de 0xbbc6d08efb1326) (w 0x1e428d881700f2 0xd2c61a451b93c6 0x33cc35280250312 0x90c2058ab315f6)) (q (w 0x398c6f4885304ae 0x16e43348bbd1dc2 0x73c61ac5710bce 0x36a682c898499e7) (w 0x36a26e3ccbf04f6 0x259c6e3843f0696 0x1e40ff850f115e 0x2ef44298afb1ac2)))) (q (q (q (w 0x33cc62e86690b72 0x90c3964da980f2 0x1e441c0838304ae 0x36a4006472d9532) (w 0x2ef465f843e9b53 0x19a42dc834b04f6 0x21bc46a88c71192 0x36a417c82e311ca)) (q (w 0x36a603c81ff0a1e 0x413a679ccf300f1 0x66441f8e99153e 0x33b65ee8ced0356) (w 0x371e45789dd12ce 0xd341a78e3d98ba 0x17ac09b8e3c9cb3 0x39643528c6b0706))) (q (q (w 0x2bec54c87911ac2 0x19a45de885310be 0x36a46798e3d8b72 0x220c4ba8cec9cb3) (w 0xd2c1a6834f12a2 0x256c80f85a299db 0x220c74c45a392a2 0x2f7454d81ab0332)) (q (w 0x128c6e385a30156 0x13e412b81590d1a 0xe041c185eb0c02 0x358467686a518d6) (w 0x2bec54c8791100e 0x2ef4429885f10b2 0x168e67985b90cd2 0x168a676c1591a59))))) (q (q (q (q (w 0x36a403c8e5905c6 0xd2c82c898a99e7 0xedc6a34d2d80f2 0x10ec61080c51462) (w 0x1f3c3f082b516e2 0x21b443288690f36 0x351e13d85291a36 0x1e4c3028e4f0569)) (q (w 0xe9412b87d29b8f 0x1f4e2a086090c0e 0x14fc37484e108b5 0xa643e987eb0b76) (w 0x1e9c3f18803104e 0x27ac1e38dc70f0e 0x143c27c848d1462 0x28544f488bb03fe))) (q (q (w 0x14a42b885e70156 0x19cc338861d04f6 0x6640638e1a89c3 0xa6470b82b51842) (w 0x128c3c8879b0fc2 0x1234354886d10d2 0x262c13d8d4709c2 0x22ec03c85e720b2)) (q (w 0x138669680ab13d2 0x178c5e8848d1461 0x28c230ec6a50a7f 0x21b43cd8b710de2) (w 0x193c2518a010c3a 0x31471d461d84f6 0x13e42468a311962 0x21b43cd86f08fa7)))) (q (q (q (w 0x1f4c24686a91462 0x262c2518a010a7e 0x1384527864f1ee2 0x36a4679896d1a5a) (w 0x41647d444e180f2 0x260a29fc0790d36 0x33040998e1520b2 0xe0c56f82570486)) (q (w 0x2a643cd88550702 0x14fc68d886d10ca 0x237417c8c5d1482 0x22ac03c81ff0a1e) (w 0x3dca29fc669141a 0x1a6c1a58fa90002 0x28344ec88ab0a1e 0xe0406a83828de3))) (q (q (w 0x219454c88551f82 0x19a42f38d1b10da 0x216458a40d58156 0x260c54d8a8f0f56) (w 0x1bc406a8a411ee2 0x28344b2853f0156 0x138452388ab13b2 0x146c03c81ff05fe)) (q (w 0x231c82d896689c3 0x41c39e874e8a7f 0x2c4181816b0976 0x14fc55f827d0146) (w 0xe041c1813704ae 0x2bec54c879118d6 0x1a24429885f0f3a 0x7fc28785b9186a)))))) (q (q (q (q (q (w 0xd1433a8079039e 0xbe40c28efa8de3 0x22ec50a88e512da 0x1e40ff850f0de2) (w 0x168c1718e3c8de3 0x168e03c81cf186a 0x293c7b8861d1315 0x36043c38afb1ab2)) (q (w 0x1e437885a312da 0x36722d1c3450cea 0x143c46e818505f2 0x398230eca0d1156) (w 0xc0c3528c6b0976 0x2a3c3ce8afb10b2 0x36040ac81630f0e 0x259413e861d1aba))) (q (q (w 0x168c52388ab13b2 0x13844c98675068a 0x138628d807903fe 0x32d22d1d05900f1) (w 0x1e1c4298a9b08a2 0x10f451686510ffe 0x1e40e7850f0832 0x19a44f08a111166)) (q (w 0x168c4c3445183fe 0x3174525852908a2 0x290c03c88e105f2 0x1e1c32887fe88a3) (w 0xd2c8268a9b145a 0x19a429485a3130e 0x2a04095461d8156 0x3dc44c3834b1536)))) (q (q (q (w 0x2ac30e8a4b0c9e 0x290c4b4866908a2 0x1e428d84e114aa 0x1146396843e8257) (w 0x22bc4ee89850696 0x214c57d8d6110be 0x138633485b9177a 0x35468d88611b01)) (q (w 0xd2c00040d58cd2 0x2ec4095400181aa 0x30c40ac8e6a81ab 0x178c2b6412b8b8e) (w 0x2bec15886a5035e 0xc7c4a0451b8f26 0x15b64fa88ff1e06 0x2a6a30ec34b2099))) (q (q (w 0x231a378c34b198e 0x250239ec2f905de 0x1b2c06a47d38352 0xf1c7b580d583fe) (w 0x2a6442a8b148fc3 0xd2c68d886d10ca 0x28244e8897f0cd2 0x1f8e51888a3145a)) (q (w 0x2542023c2ef008d 0x1fae39e88c90422 0x153443285ab1cf1 0x21a633487ff9a36) (w 0xdec10888e511c2 0x1fac1a589590896 0x4164225837b0e7a 0x1fac24687e28fd7))))) (q (q (q (q (w 0x7fc03c80d520b2 0x1fae17789588fc7 0x1e43f186510cca 0x7fc36a81ff0d96) (w 0x27ae58589868fc7 0x19a468d8afb15b5 0x106621e84189763 0x228c50489d10001)) (q (w 0x25d40004bd19462 0x64c5897b1106 0x19a468d88611535 0x2c2c7d648618696) (w 0x2a6453783809863 0x262c3348d1b10da 0x30c458588c912f2 0x29bc5d8800c94df))) (q (q (w 0x29be03c87e31862 0x29544f584191459 0x29bc4598a1113c2 0x73c0ff850f1606) (w 0x10663f087e300f2 0x23544648669168d 0x2384472886f119e 0x143c20c82f905c6)) (q (w 0x1f8c03c81cf03fe 0x143c2468bd08833 0x416430e89868fc3 0x1e40ff87e1145a) (w 0x3230ec4190fc6 0x2ac287800110c2 0x1e40ff90590fc6 0x10ec2ac87868003)))) (q (q (q (w 0x261c33486f11536 0x194482c800114aa 0x1e420c80ab0c3a 0x1b540ff86cb0fc6) (w 0x416c464400183fe 0x233220cd059130a 0x84629f873d0422 0x292c21dc43f1ec1)) (q (w 0x10fe2878a0f115e 0x238443788d50875 0x32fc21f8c5d05f2 0x9ec1a5850f0cd2) (w 0x420c837b0422 0x112c0ff807901aa 0x239482d8a4e8423 0x84600080790422))) (q (q (w 0x206220ccf711031 0x12c4282443b98ba 0x43f5843a887f 0x70c65044b180f2) (w 0x25e44bf8b551926 0x26142a684a3091a 0x178c685448d8d36 0x35843528b15035e)) (q (w 0x1d043d588591756 0x8c615879315f6 0x218c8268787151e 0x12341a5827b1536) (w 0x35403c86690b46 0x84425880ab0002 0x60ff86cb001a 0x203cc8531ec1)))))))) (q (q (q (q (q (q (w 0x30d2000c1ff0daa 0x2ae2f38f4b04a6 0x356490818712fd 0x61e26c85c50d0d) (w 0x1a6c000837b0dbd 0x123600089e68423 0x1a9a251c021202d 0x213457d8a991ea2)) (q (w 0x128450044b19082 0x237c63a8ce28a7f 0x71451545a38942 0xb845fc82c90c3b) (w 0x112c1478be90b46 0xb546b346df8916 0x256239ec8c71182 0x1cf639e82e115ee))) (q (q (w 0x1f8647787e712a1 0xbb434d837b0111 0x2424209896a8113 0x9345f68f548827) (w 0x1a9430083808fc7 0x217c57d8a990fd7 0x95c1c3486390a6 0x122c28248cd82c6)) (q (w 0x2bde5e988de94df 0x2c2e46783cf13b9 0x276a58ac5e317a5 0x143c2458381043e) (w 0x1a944268a9903fe 0x276e334884115f6 0x19cc15a84750a09 0x11d635486050c3e)))) (q (q (q (w 0xe0c15787c11d7d 0x21343028a990776 0x2d1e2bc86631082 0x95c1218169052d) (w 0xe041c1861f026e 0x2a643c886a50d52 0x198c420884d15f6 0x7fc28785e70af2)) (q (w 0x70c65e8e4882d3 0x10c5aa83bf07b2 0x2a6c5ea8c2c9763 0x2a643c88e150706) (w 0x2f46420884d0f26 0x33b40728e010569 0xa5a5f6c383055e 0x39ca5a4cddf1692))) (q (q (w 0x57c1c44c31898a 0x2562650c25718eb 0x8444688cc79622 0xb5c5fd848299e7) (w 0xd1419e88cb0516 0x12341a28cf312a6 0x2c3e58788c68907 0x1452679c2e11f79)) (q (w 0x342e2c9851582a6 0x13342d185050bb9 0x9fc245845b0376 0x1f9414b8b490c46) (w 0x210442688430f22 0x230c46780b10cc6 0x235438e87f50eba 0x15e42d144cd90de))))) (q (q (q (q (w 0x143c6a084cd0b47 0xd3c1a6834b03fe 0x233c46a8d0b1186 0x168c33144cd90de) (w 0x57c1c487ab108a 0x342c46184cd04ae 0x133643788cf11aa 0x142411a810f0b51)) (q (w 0x1da41df8c930892 0x2fa448d8bfb178e 0x15e42c88921124e 0x112c331848b0b26) (w 0x84433d81ff0d36 0x30c422d410f851e 0xf841f189371b4e 0x66c0d1838f07ba))) (q (q (w 0xf8e33d80b102a6 0x249422d8c311219 0x2b4c5678b49034e 0xd346a083e3122e) (w 0x188c14e867b069e 0x1e4414b828104fe 0x164c0f043e38162 0x9443b82530b53)) (q (w 0x32841f147698042 0xa5c30f8d610ed2 0x2a643c8876b0fca 0x2104426884315f6) (w 0x44c19e8211021e 0x15e451543e38162 0x30c63318bc78916 0x18842458eef1455)))) (q (q (q (w 0x6ec5e380b1052e 0xd341a58d410eba 0x358413f8ab3039e 0x21343c882970c3e) (w 0x30c44208afb0162 0xcf426682e11826 0x34b624588a2978f 0x2a646968ca1178d)) (q (w 0x2fe46098c31109a 0xcf414783e305c2 0x264c2468483099a 0x2ec44bc43e3868a) (w 0x122c2c88a6912fe 0x120e44281ff0cc6 0x183a1f1c3e31f59 0x2a6440083891c72))) (q (q (w 0x198c2d5884d1092 0x13ac12985930d32 0x235446088c3063a 0x133633d850f118e) (w 0x43c2c99039121d 0x183a087c2110cc6 0xc8c33d8e391892 0x13ac2c9895d11da)) (q (w 0x3f84476890f0712 0x212454c88011622 0x143c266810f109a 0xd3419e821103fe) (w 0x43e1f1848d069e 0x28e0518281052d 0x1bac3db83dd0ba1 0x17940df81a10eb6)))))) (q (q (q (w 0x313c0f081e30bce 0x128c306860f1b32 0x35b41c490511c72 0x1a14287891904a6) (w 0x17462c98918899b 0xd2c08780a30999 0x1e4454c834f069a 0x1dac3b488491002)) (q (w 0xf8c2e88663109a 0x43e24681ff0422 0x21d2266c5d71271 0x43c4c945d789d6) (w 0xc8c39e410f868a 0x1cf65878cf311da 0xc8c3adc48b11fd 0x2414275869894d3))) (q (q (w 0x183430785e70b56 0x19ec6b683891c72 0x143c46882e11826 0x122c79c4b0f851e) (w 0x271a5e3c37b1763 0x10cc40c88171846 0xf402b8091103e 0x5e433d8d650f92)) (q (w 0x8e42eb875b178e 0x3f646098a69161e 0x7fc46882e117f2 0xcf4147834f069a) (w 0x213454c88411566 0x24633188491002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121466134123159617),(5,14942159955973048942596),(6,2064508),(27,974901),(29,9740205143287027277828),(32,72845197051661987108601990),(34,905332389907333272),(35,9187379368149975875736),(36,76775054551657472173531254),(41,1144052859253260407),(42,1888129550448538295785748846166393662984109738498493456390),(45,66498742336053757865033852),(49,14942214005766452543494),(51,68626385287536470433849115501398515765),(56,4989935807690343668851409366941830),(60,226514764292221),(64,8412278309691880546345),(66,5071211536932491250450796930990215),(67,7932928714643803938964),(68,453140764507475360067093315649),(69,1144037463540572278),(70,959377233763139638),(72,1551025434086853697452675012563966930965249619646470094854),(73,29233489522750069109102477161628479718023365828614),(74,1072182112397092943203785941042),(81,169330495365139),(85,314474553264290112320951853121),(97,64079857652130375701569671),(103,63474998036789785775437818688744964119),(105,10256777031044749778962),(106,4340886316135327777440807969800257),(108,596755108945911891779076169862),(110,74356870875548934120857753),(111,68626385287536470433849115501197189173),(112,117658147291287),(117,13134617770966043172905),(118,10847144907794861588519),(121,2398355981899217051668),(122,6789090952340601839637),(125,828746454143238279),(128,8117414157133614899221),(134,626472922521282957321277120669),(135,39880551970491185391402885884752158744),(149,11602063203519176969556101886276051163003436081158),(150,8117414157133011845148),(151,1121497472754696220),(152,96725650673923516201844767),(157,25942680003083386629978382538154258800297690316804),(162,596756921153905560773511413894),(163,74355727132375418508853392),(164,8377244297794979300996522988462121),(165,1040442027123482777),(166,122610177753243),(167,87046200998802779254521880),(169,8782597818727640525625098340900870),(178,129661463554701342867070988),(180,1416262036380689408857896792152219172043161606),(182,269896318663066720822047588356),(193,1008911880453062808),(194,172882219830603100732315565182195807223814),(195,14020088513049668526157),(206,89464347790447414392070149),(218,8634107672321068671133),(220,4868347821976689435936079122751517),(221,10846928735012546469922),(222,10847144907794660253730),(223,10847144912193109418018),(224,9076640358562769789097),(227,8523238035801391882390),(228,136904700715047),(229,226507784929372),(230,1135043453861503061),(233,794793172333376949279894347785),(234,5152348602988772652610966437642388),(236,107598567396306946577735716),(244,99516071190556),(245,4888630234907617687855755733180550),(246,1026915284315185189),(249,7727912519337753663579841274028038),(250,2341748230270809861281870312537131236761884337360148291590),(251,334869421927225035356652964996017215930385),(255,1008876143438897217),(264,9298239946887090839617),(279,126455314186407),(280,628949106676212739968446455986),(281,980545229865414659284123492358),(282,9372054006909886062790),(283,794831862682025160520887541801),(286,111225344864159682825412653),(288,911213333594110427042786172969),(291,90673421170501635002310673),(302,58337570702943275355152518),(303,1085464828586475654),(304,869292046204256390),(305,1085464828318040198),(308,52178162165069621084274032736100220967),(310,8892235962171398496401),(313,38386531012021222826549270),(314,75264044941181911750221977),(329,609136322099972517501237387317),(336,103366375415961),(343,1441214007528054831),(344,1396149973036613654),(348,21104029974469940051260169932947824646),(349,16175194341),(352,74357461270452779420688567),(353,309521886228262389717431394345),(354,472948712347018595385086255249),(355,855785096552431766),(359,9372054006909684719814),(386,37726427281084830116001511231140194130130421342249),(387,855787295844155546),(390,93700274384280244179132471),(404,139101174423733),(424,4248464844534060541382599131103572648217739270),(425,29322792862347254105501460070180543680139024023580),(427,14093884494345543311407),(428,14093884494341919203351),(431,2555776747748960717202868393869318),(433,106115691405438),(434,869299743725060230),(446,37726371512884956802973384372658518878577282498566),(447,26296534919090384597680153),(450,11806208975237772714001),(454,67),(457,1860053724232704050),(459,1613958),(460,199),(461,1728646),(463,2150185509078721673959301611405318),(468,11953868503918762827780),(471,1053968221517553861),(472,15369666760),(473,125357748953229),(474,8892366595151720161416),(477,179226167279687),(478,6653437523477205392514944128811016),(480,14362935495),(481,15436677319),(482,15436792007),(487,8523251546600273944729),(488,172883549362852358747450614486743531061254),(495,10921224619164856254472),(497,4868092777313860413971090381185048),(499,2271899778577775274351287710793772),(500,1679494),(501,1794182),(502,1925254),(503,128657491853447),(506,16980418781),(511,3318039),(512,121509793833158),(513,1026937827123331220),(514,7859141737799411245110),(515,238048629997600),(518,8523220012605446946950),(520,136904701305013),(521,74959784150748970055270428),(522,16711737528),(523,1144037465621479582),(524,136901479964774),(528,172884214037734620333583549762830609063977),(529,76169115852778617606996012),(533,12396644407632368042000),(534,12396716465226405969936),(538,72845197015620544632070284),(539,1080987069898653896),(540,38387896287281848531796009),(541,16711614566),(543,12913707192698014449694),(544,450648562306868671158067568681),(545,14647120165776485146642),(552,2654567386429180120091721538304612203134235757844942225414),(558,532369833900643925107808567430),(564,990909030103941254),(569,8376949640861404130157191059922997),(570,2531968511820489226327498490515249954850453636733892747294),(571,119997251088368065889673222),(574,122060220711062),(577,4192866798639366261711532996486965484734390326),(582,572023131293261889),(593,237708063293524588113074257929),(600,4203863353638538796680184242219348277600649222),(607,1108007019066613958),(608,1144052858179518583),(614,9335178522162772082732),(615,208915598630941),(617,10256772556582583205911),(624,2564833444498170130952010068564267919219269656),(632,1144037464883069046),(642,12913153249393756520478),(646,8523364146486898270342),(650,172883549362854834627529185246193817722886),(651,943348697831747054072993980513),(653,68626446174375735868533712252198903830),(658,8892402629996791455920),(662,13134568226422339739683),(663,911198226375373359655529807920),(664,277332120402588647808542720046),(665,14905446649199623692322),(671,1135017065582633045),(679,132506520682669),(681,1144037465016688736),(684,8376949639954709765443470399823925),(685,13208400242012188368963),(687,1144046261109710960),(694,291314940618056390674336624196139776385052),(698,13134568225872584286281),(705,89464311009554755215458312),(716,38388006967745191277420585),(718,35667370430758766072111111),(721,453137137102683094787780419608),(722,1076490617700843655),(723,8744815141316982169778),(724,89464975272481545563455496),(726,119687825596956837415600194),(730,13134563722822712401961),(742,963880282963583020),(744,92367097831529),(745,16980467941),(748,53175367128014906097874914103143931910),(750,1022576860198437436877838204966),(752,14647093138680357363716),(756,1144052856032034935),(760,210015244378174),(761,13503521126143666995246),(762,13503584176538450182190),(764,1108018014987870374),(765,120960709206150),(770,1022576860198437436877838008382),(773,136901614297140),(776,869290396399902854),(780,139652339499127),(782,7896030715199437455446),(786,15938536383717355175986),(789,21104029944759379108411043335368843270),(791,6936791021115223023769),(802,37783433354957087979618340),(805,846776247090651289),(806,16712130686),(828,16980598910),(830,1148553160681996466),(838,1603340847951945795),(839,940942028867007175288410570788),(846,886403456061535565374166917158),(847,1080980466318254105),(852,1720444884026638398),(853,4685981958109330366505),(854,107598567364772951415431204),(855,1076465876877131927),(856,77078208586985036366405785),(865,1728679),(879,470473738962780994217605505048),(882,1072120151775430226237511245853),(883,207996898847158477818741964804),(884,14352044320389790793794),(885,14499438098204019703812),(886,1825580282690812405835944039596036),(887,14647012050793696116740),(888,40878122108424152597102710175555821588),(889,14794766178158820032578),(890,14610172612439680614406),(891,1876102),(892,15089733908562725355524),(893,15089787958356128956422),(894,851283146057941036),(895,37782510914150816641482772),(896,3481897),(897,3449173),(898,3547417),(899,309521886228262392466546106409),(902,3252489),(904,3219725),(906,3350797),(907,14351918195407746891782),(908,14462598659850004201478),(909,14462679751585358856222),(910,14794640053176776130566),(911,14499546213186808733714),(912,32702415028987189600061777988242621852080230498310),(913,309054892253195809515466024032834398810279675540062212),(914,128452869835063674763231274),(915,1703885825068828578298268649308164),(916,3350805),(917,3186967),(918,71946757434231248684068749769456197638),(919,3252503),(921,34155881083312061513310249),(922,115459278534016736942604353),(923,3449113),(924,16644038775),(925,1711436586065731685),(926,76471457997160506703708184),(927,1139510222869733529),(928,15238145581817094758450),(930,3318043),(931,28683330126454147512456834814838538996538088325138),(932,3416349),(933,3514653),(934,3547421),(938,3318049),(939,11419197076555677939049360733958707010131013451780),(941,963856090285121564),(942,3252519),(944,3350823),(945,38387896309805346844172336),(947,3449129),(948,10921229162901490114567),(949,3547433),(950,3219755),(951,314473646385228250089387319337),(953,3350827),(954,3416365),(956,3481901),(957,3547437),(958,1582186420220897410657437207363590),(960,2498849),(962,3350833),(964,2398315446753187594260),(965,4686035995256739479588),(968,3547445),(969,3383607),(971,3449143),(972,11363649259700249575429),(973,3547447),(974,3383611),(975,3416379),(976,3547451),(977,9224241334949502181530),(978,7),(984,4464643547772708323360),(985,3219781),(987,3219821),(988,3252549),(989,3318085),(990,1148553159004086455),(991,519972560543231193803855317375378369150982),(992,3252551),(994,3514697),(995,2292174757820739162940198795452420),(997,14610298737421724516418),(998,2150173130585465956269840052797468),(999,15385134061506068627506),(1000,15053020595190753755202),(1001,7895981138214704816165),(1004,3285329),(1006,15532708014095745040434),(1007,1144031967324332116),(1008,6899902022815817564188),(1009,4686036006802416975917),(1010,3416405),(1011,102816485187737),(1012,1139528917520392349),(1013,7748672788607977055129132341927998),(1015,4868362670610319760779257222135948),(1019,79),(1021,3514721),(1022,14499618272979467206722),(1023,69215689208949273692790846),(1024,3481969),(1026,3088741),(1027,3449189),(1028,3121509),(1030,237509880569981),(1031,314467903545007346266996662313),(1032,32519827695370398645336601050457457119171851878404),(1034,16040960191),(1035,1867876),(1036,1884262),(1039,1753174),(1040,17613609697087759711067297850243203076),(1046,95668115996806),(1047,11437512784544503603238),(1049,37783433399989785114329138),(1050,11437512784544503603222),(1051,38386863053418397889232928),(1052,138003005079700),(1053,119697676230353639839383581),(1054,8855464068462991482920),(1055,14647012061241271173124),(1058,3449209),(1059,8191322758109069492358),(1063,109961364316257),(1064,7859258839086237188248),(1066,3416445),(1067,2548021),(1072,314474553079777614143884271636),(1073,943348697831769574820043825214),(1076,8449180811638711574590),(1077,1116992769656266806),(1082,1277980),(1086,135255433724015),(1092,8377244302627620397429052303401013),(1096,123159664853113),(1098,10201538657),(1102,15033630841),(1104,1736788),(1126,11806425149670294757393),(1128,1245208),(1133,594280739987388841112851931177),(1147,12986944727088527310875),(1164,1376296),(1175,41875550215051059881949171151882485785),(1180,1409068),(1191,1022612829910773836180053999678),(1196,1474612),(1207,8377244302627620397429052102107191),(1211,1490998),(1222,4868308181600336446917668801781801),(1225,1523770),(1228,837765198806908986),(1231,1008922876843556889),(1235,107598567378293647781240873),(1237,285875567684737331922430078477902516278066720272482310),(1239,1572928),(1241,5111731767930927968618614777880617),(1243,1139536612960370788),(1244,314470925933356867184874709021),(1245,128658230165717),(1246,4685765761137155350569),(1249,38387121307831581532356649),(1251,1638472),(1252,14362542201),(1253,12949965645805820968966),(1255,1835104),(1257,58337681405925716353351833),(1259,88521223381088),(1261,62642445476905408453938610523037220870),(1263,619042866131027395395489865862),(1265,1966192),(1267,2031736),(1269,1121528260959535158),(1271,2080894),(1281,1139547607002906676),(1283,954858789118541908),(1305,628949711139082009940329152548),(1316,63476924917700150610175988407841833015),(1320,139653413257335),(1323,4538385488073688784932),(1325,1116961984874414176),(1327,135802304004277),(1328,1441214007528112173),(1329,1080990369707925609),(1330,1135024762164027489),(1331,9335160505017161965751),(1333,905323042246541465),(1334,117657945710689),(1335,105785473760743687568662558),(1336,963880279541030998),(1337,108203030288100962167349295),(1338,846776247694729369),(1339,1711437685778456597),(1340,136905707921577),(1341,9187586566164601798696),(1342,1121502422235496621),(1343,2271823009066154195719340926566406),(1344,3416373),(1345,3088693),(1346,37783433354926297895436300),(1347,3121529),(1348,209465086230632),(1349,4612235524110300315752),(1350,208915598770235),(1351,3449141),(1352,1876077),(1353,2150158270771006118228631549427716),(1354,16980517093),(1355,11437661434119002185778),(1356,3547457),(1357,169328482099220),(1358,3481957),(1359,119686534126683053747281926),(1360,37783285735956404582653988),(1361,4612140932570844381229),(1362,31434469602905265302405128),(1363,3088705),(1364,207262304419872),(1365,172879394713975057553417917618655452135430),(1366,1135017065582633057),(1367,11843341154166113714214),(1368,1117010363385913429),(1369,3383655),(1370,959367887847833753),(1371,117110270763161),(1372,828761849185149081),(1373,3121473),(1374,38388006841624610300231709),(1375,169328750534676),(1376,3121461),(1377,1387164214124494889),(1378,6789194545579406074001),(1379,16175112365),(1380,13134644787066249257001),(1381,1387164214124494893),(1382,2576175538829575108553747324018696),(1383,51177326554227825285614408649511403526),(1384,846776247090618516),(1385,415961757322706005379592093700),(1386,886458763938104537794700689430),(1387,959370086871089309),(1388,15237560108916392214578),(1389,15200689142614528024629),(1390,1013405584475758726),(1391,1711436586065502237),(1392,963880279540932680),(1393,1108007568553976006),(1394,4686035998006323953693),(1395,1085491218744918212),(1396,103915459944506),(1397,38388006913682203868504096),(1398,1108007568553975958),(1399,9372053980518251159687),(1400,945856013413159092984067604598),(1401,11806425149668885504025),(1402,1139545959749345461),(1403,8781474430736489299992),(1404,229263543345244),(1405,3383679),(1406,16711835832),(1407,435579043897361967706576557386363226660870),(1408,828761848849604761),(1409,16711868600),(1410,116010826244244),(1411,990909028359381140),(1412,9335011874132884627609),(1413,57430728741759512744583192),(1414,1008922874965074017),(1416,1139513522344337561),(1417,1947346554133775314525399619338246),(1418,127005875314799),(1419,15839568006),(1420,9372067517708566831302),(1421,1108003720128938134),(1422,1139511872942653613),(1423,14093884494344469831742),(1424,2398315445104255696916),(1425,1139534415213011092),(1426,1013427028241064093),(1427,15772459181),(1428,136901480063124),(1429,2150158270771006118235229424582662),(1430,115457101795695840444506167),(1431,210565000568940),(1432,10957897434779428896790),(1433,1026938369496129561),(1434,1396185707433091094),(1435,7859141737247776358536),(1436,833265447134036008),(1437,1013416031379726471),(1438,959370087072440473),(1439,129757741752521),(1440,8449568162993812086937),(1441,1026938376207237145),(1442,1085491218744918152),(1443,11602018602030607637366366401647818150708076847110),(1444,983017481026650213602686042118),(1445,16980418733),(1446,1139536611886137388),(1447,15369674953),(1448,2629941),(1449,2398355981899552628777),(1450,127008023060646),(1451,8855446072211323093128),(1452,85838345315523856779345932),(1453,1582191373794443236556237485244420),(1454,3416421),(1455,2292184664666116057855129167724617),(1456,2576128492272046993798200480104454),(1457,206716307046455),(1458,136905171460262),(1459,544758000333562740810340278308),(1460,567044548003116822672824500376),(1461,13489995910),(1462,107598862521694126921556004),(1463,1387138925356941332),(1464,11437373172956055093273),(1465,9224218816401341014189),(1466,38386973832963681820303389),(1467,1720444882952634419),(1468,208915598639163),(1469,1711437685778587693),(1470,1040449725517078678),(1471,959366238378991769),(1472,4464643549974282149924),(1473,1040432130579177608),(1474,1085468676877262984),(1475,125908377215085),(1476,176475173322772),(1477,4464643547771903033364),(1478,8301863581822666064008),(1479,8892159402078050238600),(1480,7859141724053636825224),(1481,110512261243014),(1482,36574359943374920862957604),(1483,1031445275242733716),(1484,6085460710890110692861538700902412),(1485,7859033637662579933320),(1486,9408947465916891193494),(1487,14093884498192760496190),(1488,120960709206164),(1489,1139527817807241369),(1490,15975560468005214674985),(1491,1139509673381888052),(1492,93696104699460626340290579),(1493,11437553318590417379366),(1494,111225861386506744800010320),(1495,75564800543959785789448349),(1496,64684615673792629259804721),(1497,208915598639155),(1498,16711606453),(1499,11585127269531094761514),(1500,13134581738870691110980),(1501,999917328065290393),(1502,208915733127276),(1503,111225344855152483302383633),(1504,107599010140683813456879657),(1505,169328750534692),(1506,115457101755155197662519358),(1508,206716709838952),(1509,11363613230904304377892),(1510,905329639786094745),(1511,1085478024068276377),(1512,62642445459561250032830964955716427782),(1513,130857387352233),(1514,239480746170368566141767492908060505850049062269788166),(1515,1441221704109449264),(1516,69822587350213885338714246),(1517,4612235524109629186089),(1518,1387155418031357977),(1519,544992733207896100),(1520,886400735498763035597200678959),(1521,89464311135655545251635236),(1522,208915598770275),(1523,114861087508179586827198500),(1524,1112505668474970214),(1525,1396180759362289671),(1526,29233489522755884724975428199423677850434301640708),(1527,4612172442925231693872),(1528,11437445230550093021225),(1529,1121523315238314150),(1530,9187446923244502040729),(1531,1387141124380270633),(1532,7932955738440927092889),(1533,7932955736791659724953),(1534,1441214007527940128),(1535,111225344855152482161369129),(1536,136905707823257),(1537,954868680628895769),(1538,968389381894627481),(1539,1130521717259034777),(1540,11363649243207575085076),(1541,107900798693564821878898713),(1542,1441187619047448601),(1543,257511175503540295367609548808),(1544,846779546430840985),(1545,8523251547150365376681),(1546,500914421643819637894367853433639535886352),(1547,11843273600171703156777),(1548,4685765761137155244052),(1549,7859159753297432559773),(1550,9335011869184880951453),(1551,7859182273494592667801),(1552,13208440776058035019846),(1554,37783101313563760603562032),(1555,900825486711332928),(1556,1085493416491925548),(1557,136905774383190),(1558,169328482099236),(1559,277332120402588647808542720039),(1561,14056905430107817787428),(1562,314474553264290111771061526568),(1563,869295895300251801),(1564,959374485118951572),(1565,1013427026764669085),(1566,959374485387387028),(1567,7859258841836291260553),(1568,1013427027301343380),(1569,38387564200851425974460461),(1570,135804451725508),(1571,11437512780696078565398),(1572,1139548159443697773),(1573,4169428086949006385193),(1574,435610616084571177475839600679008529055752),(1576,102816485318804),(1577,35665710034614559919357984),(1578,26296534932601183614009369),(1579,869298094323605652),(1580,1711436586065600541),(1581,1711436584387567645),(1582,16711999672),(1583,139652339515511),(1584,9187293795359009251476),(1585,1703893262381393306301675551760390),(1586,140203907670214),(1587,69822882502625414641688729),(1588,66497856833785376866992273),(1589,14093884498194169839678),(1590,567611758935757454295969254151111464501252),(1591,61151708841611082080338183589055463433),(1592,314474553264204522484333453353),(1593,9335083949321189236937),(1594,1441187618107924497),(1595,1693419988264558633),(1596,100615582834774),(1597,900825486711234624),(1598,900803496478679064),(1599,62870636635070971071570060),(1600,169334790332466),(1601,7932928714642595979400),(1602,963875881494421568),(1603,266418961505873197272572776792109831186956507337129990),(1604,900812293511520361),(1605,8486533715330325225577),(1606,900812292571701288),(1607,1387138925357015081),(1608,1035945575461994521),(1609,130857387614409),(1610,945856013413118532549874761846),(1611,7416419872882147139734),(1612,1139545958205792390),(1613,13422764117),(1614,7748452461880267167281655739007094),(1615,117659958976631),(1616,1441214007527841809),(1617,11437445230550093045801),(1618,1139547607204798522),(1619,1085493418639671340),(1620,7464535870465914864165530463174736),(1621,520002969230075388305086268052658513698869),(1622,20771337609745775615846075549136060422),(1623,1693419988264460329),(1624,1040453574143320214),(1625,421969742677092898114105378711087295365124),(1626,208915733127260),(1627,4685765761137155276832),(1628,208922041376893),(1629,1387155418434150429),(1630,1013428126947205273),(1631,4612235504314728464413),(1632,1947304454500553425822304321011718),(1633,38387564029691549584793636),(1634,828755249295925287),(1635,1139513522344108084),(1636,2576128491667288936085706539925510),(1637,900822188176351290),(1638,8892235968219786322073),(1639,8855464075062946955301),(1640,1148550411634393254),(1641,519972560624373217060128007931353023217730),(1642,4686036011203349512284),(1643,7416419872882147139732),(1644,1693423287000768553),(1645,855784546460819582),(1646,209460522156052),(1647,1085493969402249260),(1648,7932955736791659724959),(1649,117657945710677),(1650,1108003719927611487),(1651,8892344075504718520480),(1652,13134568226422339821604),(1653,767597181486164828235871248439),(1654,118477608307068424572575750),(1655,3137851),(1656,4416066160740280918708532627948238704124043270),(1658,562182197415578294541845075530536886657074),(1659,1926992330709070757955680296026116),(1660,11400556238304780255240),(1661,1139511323186798761),(1662,16980582464),(1663,15237582629114894729278),(1664,1441187619047579689),(1665,954873078675570713),(1666,118203875909655),(1667,138004683088038),(1668,135254830145686),(1669,172883549362877117548236322091142001958918),(1670,1582216129874555527191914881294342),(1671,89464347758918368374235141),(1672,285874654246208552100099184605023467126382968501747716),(1673,1071983719337238694),(1674,76171218997757653956239397),(1675,1582191373794258791636246970105860),(1676,13208332683067693391913),(1677,14093884496544566927422),(1678,137455463710854),(1679,594280737847566517017269051420),(1680,4685981958109330366512),(1681,594280738733010232555059183657),(1682,1040449724912943272),(1683,13134969046789176180772),(1684,1008906377793814553),(1685,136901815623861),(1686,117655865040903),(1687,4685909891718796730393),(1688,92366560567345),(1689,75264155531563916032540824),(1690,1008892082800304153),(1691,14093884491596093177915),(1692,107598382910851810972770345),(1693,14093884482798926438459),(1694,16980582496),(1695,13134568225872584024105),(1696,119688341966159519812812806),(1697,8486321998865147371561),(1698,837769594772398143),(1700,11806488200064876650521),(1701,954873080286290004),(1702,38388006967746293205024816),(1703,111225861386506195044180016),(1704,13134590746069945851940),(1705,14093884496544566927454),(1706,172880391634971897449285331096375063085062),(1707,626472923775629996144946847807),(1708,14093884491596093202491),(1709,11806488226453558517792),(1711,65305546110558776927524043133746167844),(1712,1720444884832141391),(1713,14093884496544901898271),(1714,9335178527112722612397),(1716,1441187618846138393),(1717,314473646569695690826415726614),(1719,16980123774),(1720,11806488200064876781609),(1721,18611443550928946813727391438361403431),(1722,1441205211435089949),(1723,1139547607137124406),(1724,1396215947962236935),(1725,102816686710828),(1726,118479416146543790589607942),(1727,819754096349077556),(1728,1387155418434150425),(1729,101167216934956),(1730,212949262803023434589264822288),(1731,206716307046499),(1732,623991299749646359090130591792),(1733,1441214007528112169),(1734,11806488226453558616105),(1735,1441205211435089945),(1736,127008023060591),(1737,65969308269519315966682973870110064644),(1738,973055027054580654505458253890),(1739,10994759392781251469346),(1740,10920940892388331905032),(1741,1441187619047464985),(1743,89464348029139843910148101),(1744,76169189396536339955753025),(1745,1139536611080765480),(1746,207262304419888),(1749,169337273360404),(1750,959372835784401053),(1751,8855288435223476666396),(1752,1441187617638129681),(1753,554629177676250378731163729936),(1754,16174817376),(1755,11437445230550361497641),(1756,107598235323386772274356229),(1757,4462657531784137419789451054416006),(1758,1441221704109383721),(1759,900819987542229017),(1760,277332120402588647808542720049),(1761,1711436583582261277),(1762,10920972448372451778596),(1764,14093884494345342009395),(1765,17114734688),(1766,309521886043776919736875819033),(1767,3456776133506369915429661558438447164485140484),(1768,9187307294608186843160),(1769,11474446833129336848443),(1770,226503757905952),(1771,1121496924677316765),(1772,101167352160404),(1773,1139540462862295213),(1774,37783433377475084706750505),(1776,107599010100150317097525289),(1777,169882935853115),(1778,209460522270756),(1779,37783433377473433627410473),(1780,37783433377478385121165392),(1781,4612235519711247114276),(1782,37783433336941040000933929),(1783,89464348038150891925479432),(1784,37783433377478385121165360),(1785,38388006967750141965828144),(1786,7121294495048188510236),(1787,4612172457769041264672),(1788,9408947486809692741830),(1789,1148541614467752134),(1790,959369537115234457),(1791,4464548956787638927369),(1792,14499438109751106387972),(1793,968391031162069145),(1794,9076622342513851834518),(1795,8412706207741372891336),(1796,2941239),(1797,93998336402091954315771942),(1798,1112512817314111641),(1799,1013427026160492697),(1800,38387305919409498479984711),(1801,102816686710957),(1802,11437553318590417379350),(1803,11363649242107861958661),(1804,128654404575399),(1806,1121499123700572329),(1807,1121518367436087494),(1808,176480005865580),(1809,2292179711696774707174586888618009),(1810,1441221706257014815),(1811,1441205211435032607),(1812,1135009372893569078),(1813,120960574709908),(1814,1950111969327955993),(1815,1032480380770745187785400262701),(1816,959367887847587974),(1817,89464679944441726964629529),(1818,1126035161202991282),(1819,2576175535806301333335538858893353),(1820,1947311891812675323878802223988742),(1823,107598235323386771133603881),(1824,11806353092076257017881),(1825,1387164214258737193),(1826,111225344864159682825420845),(1827,1008906376988508185),(1829,111225344864155832655675433),(1830,14093884494345342271579),(1832,55617303132337132177727551),(1833,2576170576490284032236265043787782),(1834,4259615215139179625607818890244983145778774022),(1835,120960709206212),(1837,6973684503757633945628),(1838,1582216129874555527191914881269764),(1839,38387564200851424833544233),(1841,4686036006804967432240),(1842,29318849481636657039089684),(1843,9076766473646994014360),(1844,959374485118951577),(1845,4686036004053637849120),(1846,1711437685778554975),(1847,136905707937945),(1848,16711606425),(1850,4103794509202188410445798591619170311634026521),(1851,959367887847628934),(1852,229256698241132),(1853,1031445275377049801),(1854,37783433377473435439538224),(1855,108205022599515166275854406),(1856,1139547609284477014),(1857,15237582630764162039870),(1858,119997251088368065889599494),(1859,1711436586065551445),(1860,208915598811243),(1861,517249969199395741771411336494911381028870),(1862,21103644591356310488466182758950109190),(1863,89464680070535919931039782),(1864,1947304455407727419391091312623622),(1865,63144577091456966753701091441725644806),(1866,940942028867007175288410570820),(1867,107605761626497342771732516),(1868,419240837358325359305714266051415610802180),(1869,567611759686263561220191520715571594469382),(1870,119997251088368065554096134),(1871,940927525004258135419468030002),(1873,309519165960714326864380141609),(1874,13134635782615975370820),(1875,4685981958109330333737),(1876,1441205211434917905),(1877,435577381976939552253579224846621923803142),(1878,435579043897361967706576557386363226685446),(1879,1393950400484699764411160911033982307113762822),(1880,6789226077372927352856),(1881,828761849185116188),(1882,130870573697653067947089961),(1883,980563363679120083354257047618),(1884,8523233522849740816442),(1885,208915598680155),(1886,172884213794315999365151217882030164541446),(1887,119686534126683053747314694),(1888,842274297536028825),(1889,7971754532725210308949869229817860),(1890,1013427026294841501),(1892,8191322758109069361175),(1893,69521536626555177147433046),(1894,76774722537298939386192025),(1895,9187446938089251324056),(1896,9187446939738518765720),(1897,9076766475296261456024),(1898,562187348275498763073344709732034985476134),(1899,1135024762164027477),(1900,15973802119),(1901,9371914368929802674329),(1902,1724931987959431193),(1903,172884213530597627657624640681799020093465),(1904,4686036006804967432228),(1905,1441205211434975257),(1906,208915598762029),(1907,1855536377153175577),(1908,206716307038249),(1909,8523364153085176242329),(1910,13577312604388730216457),(1912,127008023036070),(1913,107598382910851808959569961),(1914,982954919004746136508650536964),(1915,107605761608481292780216356),(1918,544991086893244457),(1919,14362288225),(1920,1148541614467727558),(1922,10883930309550351187974),(1923,135254830145749),(1924,76473782318448895560229018),(1925,8892371098751414640776),(1926,572025880273846376),(1927,208915598762085),(1928,11363649242107258019859),(1929,959366238379024541),(1930,6715389554328785559589),(1931,1711437685778554909),(1932,123159665344664),(1933,126039814538455210204176408),(1934,963886875000078361),(1935,103915996815404),(1936,309521886228190317278174355481),(1937,136905708019895),(1938,8486367059600433004593),(1939,13208440776058035019814),(1940,107598382897339361682628644),(1941,13134590746619634556964),(1942,65139919988403118505392991128179048454),(1943,13134644792563942072356),(1944,101166882300039),(1945,120960574963846),(1946,66498742336049359281422377),(1947,7822284272946888998961),(1949,1121512863770214484),(1950,945862360236444737239870349374),(1951,1121519460839981152),(1952,9187487458390128197686),(1953,17114800224),(1954,37783433336942139713888297),(1955,39881505392307753482104458617035268137),(1956,75263454514756167123238956),(1958,1080973869248585753),(1959,16711688318),(1961,14093884496543895527471),(1962,1711437685778685997),(1963,74357461130824696754151574),(1964,38388006841624610300207129),(1965,1107986675685277831),(1966,196271215050844),(1967,527425930801901020290755633250),(1968,208922578247805),(1969,338959456470262656091351056442625699946524),(1970,1121527164602605737),(1971,103366240927802),(1972,103366442524730),(1974,13134590743870720876589),(1975,609133602644387476056846033062),(1976,136904701305001),(1978,1876135),(1979,16711614583),(1980,1121502422638190758),(1981,170428463505415),(1983,107598235323386771469148165),(1984,314474553079809160233204850733),(1986,1031441426750709908),(1987,1121532109049372820),(1988,123616244075262640916799494),(1990,99516339626008),(1991,99516339626068),(1992,15503646889),(1993,12148170806),(1994,1387155418165714973),(1995,1441187617906696224),(1996,119988322805682997972582406),(1997,5071211536932491250450796930990230),(1998,517250301749810843667535316035428029693958),(1999,1711436585126076493),(2000,1711436584656314445),(2001,76775977105068579482165449),(2002,123158724780057),(2003,314474553264218049226805329945),(2004,9371972910221762240575),(2006,100064081485887),(2007,117110539198621),(2008,14228070497),(2009,120960709206037),(2011,127243907135471696648413220),(2015,846779546632364180),(2016,1878069770264682516),(2017,1396185707433091110),(2019,2398315446753187569689),(2020,11806208975237504278545),(2021,1085493419310841900),(2022,34714232178724922839074593154772590066843644985350),(2023,107599010140684363212816420),(2024,1080989268317118505),(2025,1080990369708310633),(2026,905319193217540233),(2027,945858734049520399439909863476),(2028,104465954168967),(2029,8412616109903590531145),(2030,8855446054062535483441),(2031,4990044755783639737406203638505525),(2032,8855247895676850700337),(2033,326701314757180570288255003461004795748393),(2035,1108015815964745894),(2038,1116985073074872360),(2039,314470926117851349310339678249),(2040,14056905430107817402404),(2041,1441187617906622481),(2043,9150611997834485768276),(2044,37782916828106973113630756),(2045,846777897163399321),(2046,2398355982999265476628),(2047,93696104951668803683893295),(2048,5152286703870671640895210871251078),(2050,38388006913682204338290733),(2051,37782916796572980434305056),(2052,4464621029227231617069),(2053,176480140107884),(2054,4686036004053637849136),(2055,11806641322452408672273),(2056,26296534919090384597655577),(2057,1031441426616492230),(2060,139100905971740),(2061,89464348029142592689324040),(2062,11437445230550092947478),(2063,8377207161709605724634184489091127),(2065,1582206226354241226135316910358532),(2066,93699942342874822175342647),(2067,11806353092076055748637),(2068,846777347407552660),(2069,117108257234972),(2070,100617461899412),(2071,314474553264218049226805272601),(2073,135254360342663),(2075,1139540462862303419),(2076,1139511323186667673),(2077,119857371897885),(2078,1711436585461456925),(2079,107598382910851810973098061),(2080,824258249222234265),(2081,111225344855152481960067089),(2082,1711436585461579853),(2083,38388006967750141697073197),(2084,1693419987928916023),(2085,324047161981408834964442985315477113953394280393752582),(2086,35666521794940442994188313),(2091,1441187618846335024),(2092,16711606441),(2093,136904701190297),(2094,9076640358562769715350),(2095,1441221704109482016),(2096,16711950448),(2098,139103053717532),(2099,623997043623015540376983994440),(2101,5071211536932491250450796998221992),(2102,8154280603887161753628),(2103,1139545959749345463),(2104,1139545959749312570),(2105,1121520016635592790),(2106,7221164292125854213384987365621828),(2107,170159296342097312103119500359980041125916),(2108,9371954913972778917942),(2109,16980582526),(2110,1080989268317249641),(2111,9224480051020600803506),(2113,38386863053418397889306665),(2114,1135017065582436377),(2115,1121505171081592934),(2116,16845856894),(2117,15033081881),(2118,6862760788310314188820),(2119,1724948480633823264),(2120,99516071190612),(2121,945879886451055143739527192614),(2123,1139511323186634780),(2125,9335047913924751196309),(2126,120960574455942),(2127,9408947465916823945366),(2128,945879886451055117350778314799),(2131,1144040759390822424),(2132,53171067135856878937199985573459329030),(2134,8412679115214369923109),(2135,136904701288601),(2136,229256698241116),(2137,1139510772893515830),(2138,102263104741439),(2139,277332120513269112250800029745),(2140,118209782374553),(2142,136904701304985),(2145,13422567509),(2146,14362091605),(2154,38387748627738325544263718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ce4378bf91a59 0x1532048c33d0122 0x2bdc46e83230462 0x175e147867b1182) (w 0x175c1708c131031 0xa3c04885790b0a 0x123419e82110d36 0x25dc85a810f07c6)) (q (w 0x2c407940918696 0x2114331892b12d6 0x412683810f56 0x24dc43d8d0a821f) (w 0x252c4868931127a 0x418e8321021e 0x43e588810e87c7 0x175e6b284c508b5))) (q (q (w 0x2d2414b89250c46 0x2c447f080b10e5a 0x90c48b890d1d7e 0xe041c1876904a6) (w 0x1e443b587e50be2 0x21344218afb1532 0x43c4f386631082 0x8441f1867b0002)) (q (w 0xf8e5e98f24821f 0x27e23e4c68d0e59 0x29045a4814b077a 0x742eb43bd93b2) (w 0x1f240d68013077a 0x1bec75f87590f86 0x95c12681cf00c6 0xe0c0ab83810486)))) (q (q (q (w 0x9fc311829d1532 0x4e3c880b1052e 0xdc40e28ac51059 0x2dcc0098433115e) (w 0x17fc30183e30642 0x187c68d86a50bc6 0xa4405880c3052e 0xe0c11c8155198e)) (q (w 0x2d743e285f10702 0x2bec54c87910fca 0x210442688431096 0x112c1bd89e70cc6) (w 0xb84089867b0002 0x84404888d1021e 0x238c2c988c28027 0x36c30f8c948187))) (q (q (w 0x2bec5408921052e 0x29843d387a90916 0x2c4448780b11b46 0x164449389251236) (w 0x279c2c985790b0a 0x238a061c0010186 0x3f2087c0010b46 0x20b456e803d18f2)) (q (w 0x2fa41b8836f1eb6 0x7fc225848b0dbe 0x24ea0d6c2e1051e 0x8e41708f2518ce) (w 0x298c633907c877b 0x177c58b43e385c2 0x8e479883bd07c6 0x10ce2c8857905c2))))) (q (q (q (q (w 0x279c0d6c5790359 0x84400080c3021e 0x1f2a009c0130122 0x6643778541074a) (w 0x28c14a87990bfe 0x186c33886730d52 0x4dc48789250c3e 0x40e41918d651ac6)) (q (w 0x23a44868cc109d6 0x93412b8243122e 0x143c1c0838304a6 0x2d743c88a990cf6) (w 0x210457d85f11086 0x198c426876b0ed2 0x7fc00088d113ce 0x43e84b89588187))) (q (q (w 0x4c10880910185 0x4de1e38fda8187 0x315a2d1c2e9186d 0x19645ce45d7864a) (w 0x1b7e32c909e8c07 0x273a0e3c28f038d 0x143c586475989ce 0x1f1601b882e8f33)) (q (w 0x1ef23e4c0371069 0xb7406e47bd8cb2 0x1f9633d8f0881bb 0x2e02417c28f175d) (w 0x192482648358c72 0x1a7630a869c9097 0x432531c34516e9 0x193c7f3410d8646)))) (q (q (q (w 0x1c67ad807094d3 0x3432239c64108e5 0xd5486a407580ea 0x181631f860486ab) (w 0x3b6a2eec63f0bb9 0x102c71c464185ae 0x1dbe1ad876e8817 0x314a562c0371d69)) (q (w 0x15ec5af4af7806e 0x6e61a281b8961b 0x156251fcd57147d 0x190c80f4559806e) (w 0x19263248dce961f 0x19a444c0371111 0xdc06f4067806e 0x146e321851a81bf))) (q (q (w 0x3b7a588cee31ce9 0x197c06e484b9096 0x1c6147807081bb 0xd5203ac02100e9) (w 0x16e47db43558c86 0x2a8601b8aa0962f 0x397a5a4c64318e1 0x19741604b5f8492)) (q (w 0xe0403f8b128583 0xa2c58e4b138706 0x32ec7f04b1d85ae 0x934489890d163a) (w 0x198a58ec5fd04a6 0x2bec42186a50c02 0x244c3c38a810cea 0x17f41088253163a)))))) (q (q (q (q (q (w 0x246c64e8926963b 0x164c2bc89210cea 0x198c24589930942 0x1e9c3d58afb108a) (w 0x2442468b1d0702 0x2c762fe88d10026 0x1e1c32e81c5129d 0x2c40c28297149a)) (q (w 0x19d467d896b04fa 0x264c45b8a131296 0x2c740ff850f0002 0x4c0488381049a) (w 0x3f5a0c2c5fd0422 0x254c33a86a5162a 0x17f4108893919f6 0x2f244208afb049a))) (q (q (w 0x253c0588daa929f 0x253e5e4884d0f22 0x16441f18b4b0779 0x6144a783bd8af2) (w 0xdec1c08239049a 0x17f410880130122 0x29aa0c2c8d1163a 0x190440c89f5038a)) (q (w 0x32c24a7c69b06f6 0x259c4ad8a4d81b6 0x253c65d8b1592c2 0x164433a86a709f2) (w 0x2f2424589930af2 0x22465d896a8b23 0x21142c889931ab2 0x1ea43d58afb1502)))) (q (q (q (w 0x4c58e81850f4e 0x23442fe80910002 0x30c2e889e68027 0x33da044c5fd0002) (w 0x1a9c05180c3827a 0x1e7457d8a810606 0x1e9c3d481930342 0x25ac6c68aab04fa)) (q (w 0x284c48486752072 0x264c49588b713ca 0x17f404882110002 0x4c46881ff0a1e) (w 0x43c10841858112 0x43e00988d10bfa 0x1a9c2c8ccef0261 0x3304589867504fa))) (q (q (w 0x247443b89130ba3 0xe0c6c582570486 0x17f4048810f0702 0x22400981ff0a1e) (w 0x246c6c88920821f 0x12842c986a5124e 0x122c5e486751ab2 0x1eac57d88451326)) (q (w 0x2240c2810f0f4e 0x1cf2044c5fd0122 0x2242fe82110026 0xc8c19088ea821f) (w 0x1aa4012869c830b 0x2acc2f38d1b02d2 0x198c4208afb0be2 0x2ec20b4c5fd0122))))) (q (q (q (q (w 0x19740e282cd01b6 0xe04170837b128e 0x2ddc6408c688d3b 0x22bc4588b13105a) (w 0x122440f473d8be2 0x52c16680db138e 0x2dcc39e865d038a 0x21d4275882f0d3a)) (q (w 0x213457d879102d2 0x90c21986631082 0xb84287837b0702 0x2244f3867b051e) (w 0x6140ff800111a2 0x4c048810f14c2 0x2f22087c5fd0422 0x43c3d58845035a))) (q (q (w 0x2344044800113ce 0x616209894a821f 0x6b633a8b130d4d 0x24e467d895310fe) (w 0xe0412682430be2 0x40e45a683e28827 0x219c42288751792 0x8e412681850826)) (q (w 0x24410880010702 0x23440ff850f0bfa 0x61608780890026 0x17421f1c585174d) (w 0xe0c4c988b71426 0x24d443d81ac8827 0x6b447844338be2 0x268a244c5f110e6)))) (q (q (q (w 0x6b62f888af035a 0x7fc2878ccb0825 0x40418145d18002 0x19d413e8101957e) (w 0xcd40d6814b0ba2 0x1e44219848909d6 0x2104426879d15f6 0x22410881690cc6)) (q (w 0xe0c0aa8a6111a2 0xe0412b82430826 0x143c009810f030a 0x42fe809103fe) (w 0x95c1218413077a 0x41bd83810472 0x4c0ff850f0422 0x298408788d10112))) (q (q (w 0x2262fe8091030a 0x52e484903912d5 0x128435384f91629 0x122c81c86751ab2) (w 0x40a588751326 0x30a0b4c5fd0422 0xc0418180b30316 0x9f455f8bc30d4e)) (q (w 0x264c45b89e50cea 0x14ca061c0a30002 0x4f425d81070e8a 0xc0c3ee85e50316) (w 0x161435386a50602 0x2f0c6ac8abf089e 0x264c331867504fa 0x5a442280a30186))))))) (q (q (q (q (q (q (w 0x1eac3ce8afb1502 0x43c04487a70f52 0x17f404888d10026 0x179c23a8d1a8027) (w 0xbb46bd40898f26 0x1bec3fc8a6e820f 0x12844ad410f8be2 0x14044b08b0f02d3)) (q (w 0x1fe40448967021e 0x17c43c98f7b0df6 0x13e42878bc91082 0x186c2ff903e821f) (w 0x43c35386a90f7e 0x2d747bd8b4b12ca 0x2f2442088430f26 0x41c49883e312ae))) (q (q (w 0x95c0ff8d3112ee 0x17f4108824d0486 0x6161f18930821f 0x21143318919020e) (w 0x279c468810f10ce 0xe0c129824d02ae 0x24410880010702 0x1892083c0130bfa)) (q (w 0x63c5228d5f0ce6 0x2240de8b4b0312 0x43e57d8a1313ca 0x1a9433984710a09) (w 0x2eac08786010d52 0x1e4c57d8a9d09a6 0x1e44397875d0ff2 0x1c6437d87870f1a)))) (q (q (q (w 0x9ec1398a9b1d7e 0x262445b8a131296 0x17f404882110002 0x2c400981ff0a1e) (w 0x43e0ab824304ae 0x25d4441872d2165 0x21343c88a9b1266 0x17f404882111792)) (q (w 0x272a0c5c0b10026 0x122c3c985051af2 0x187c33982970f0e 0x62c30086a90d4a) (w 0x143c2fe80910be2 0x95c058801303fe 0x120c488418b8486 0x211454d818f9192))) (q (q (w 0x62c43688670f22 0xe0c6c58157021e 0x41c0588a610702 0x41e00985fd0122) (w 0x1e4c2f581b32125 0x17f40c7410f95f6 0x62e33185930026 0x324a0c7ca751231)) (q (w 0x237c46e854d0462 0xc740c78ce311a6 0x128433d85fd051a 0x63e2c285790b26) (w 0x256c4b3839b1491 0x3e54118c88112c2 0x12842bc818b031e 0x2114246848b0cc6))))) (q (q (q (q (w 0x1eac3c98afb1502 0x1a6c08387a70f52 0x41e2fe80910422 0x2f22139c01312ed) (w 0x24412985931b4a 0x3f0a1dec48d0bfa 0x9a6141867504d2 0x17c475f875d1ab2)) (q (w 0x1e4c3ce8afb1ef6 0x1d7c1ff80d287c7 0x2cd418182690132 0x1a94436879b0f42) (w 0x122c33185790c02 0xa0c33a83e31082 0x9cc24685fd0122 0xabc4c98157077a))) (q (q (w 0x17f404883810706 0x29221f1c273020e 0x26544d18a6b0d86 0x104e4658913133a) (w 0xffc181809901a5 0xd5c13483590ebe 0xffe1418675166a 0xefc4a984f91955)) (q (w 0x268c209865b161e 0x2d1c1ff899d132a 0x3dec2f8848b0942 0x1e9c3c9879d15f6) (w 0x123413983bd07c6 0x41e2fe8091020e 0x4cc6b1861f0569 0xf8c205860e87c7)))) (q (q (q (w 0x210442487931002 0x21f430644139792 0x3652227c86f0816 0x122c06944758ce6) (w 0x1cc404481bd000e 0x1bec38e875f0ff2 0x2354437800780c6 0x21d2044cafb0b0a)) (q (w 0x2bec0034483820e 0xc8c608890e800f 0x104c2f5860889a7 0x2bec12683871892) (w 0x1e4c7bd88491002 0x104a299cbc91082 0xc8c275867b1892 0x2bec13987931ef6))) (q (q (w 0x8444f38bc91082 0x7fc28781070002 0x10aa2e8c5fd0122 0x1d4c1f987d90942) (w 0x17ac0b586090c1a 0xe1c1f185d100ba 0x2bec42488010f26 0x9cc2418bc91082)) (q (w 0x143c083800113ce 0xfce2fe809103fe 0x2564269828d0c5d 0x344c4e344d38646) (w 0x17fc2a088190742 0x207c30d85e30bce 0x50406886a70d52 0x24e46b28817000e)))))) (q (q (q (q (q (w 0x134c3e48bab035e 0x14cc1f982570486 0x2bec5ae8f7b0be2 0x2f2442088430f26) (w 0xef44f3867b0a1e 0x9cc0008091020e 0xc8c0ff84eb11a2 0x3462fe82110906)) (q (w 0x3442c28a610999 0x19ec24184eb0646 0x17f4108809113ce 0x271a068c1ff0002) (w 0x3e407b82fd0086 0x9ec1bd8297013a 0x15e411887c9018a 0x198c0bc84a1031e))) (q (q (w 0x2a0442288750916 0x1ea43d5879315f6 0x9cc46880d10f4e 0x40ff869b13ce) (w 0x4c2fe80910422 0x164421940d1820e 0x90c14186751982 0x24d443d893304ae)) (q (w 0xcd41c08383127a 0x1a64313844e831f 0x95c1c384130b56 0x237c5a588dd0112) (w 0xd5c6ac81af06b2 0x2bec4008fc3166a 0x2f2442088490f26 0x2314437818f09d6)))) (q (q (q (w 0x143c083887514c2 0x84404883bd03fe 0x232400088e30bfa 0x22606888cb0026) (w 0x2242c28b4b11b9 0x453088e3118a 0x2262fe82110122 0xe8648d8d25124d)) (q (w 0x24c21f9c3bd1231 0x1e4c7bd893717a2 0x10ce4208afb0be2 0x104c2d58d070d31) (w 0x178c0038257070e 0x1a947eb81af06b2 0x19d47e18b3506ae 0x1e4c7bd84eb12a6))) (q (q (w 0x2f244208afb0be2 0x63c04483f30c96 0x21d453089e704e6 0x7fc2878013020e) (w 0x34410883bd0002 0x2f42003c5fd0122 0x17c47bd86670726 0x21043c9827b15f6)) (q (w 0x104e1f18cc086b3 0x3dec1c0838304ae 0x113e57d85f10f26 0x41c4f38bc91082) (w 0x24413980010a1e 0x11d2241c1ff0bfa 0x1a9430487511a9e 0x17ac0b589911342))))) (q (q (q (q (w 0x18412183571ab6 0xd646b2848300ba 0x20042f88433000e 0x2f24420884915f6) (w 0x192c13989e709d6 0x29840c7808907e6 0x4c08380d110ea 0x404881ff0a1e)) (q (w 0x1faa003c5fd0422 0x1e84080405d8cea 0xabc227886d0f0e 0x9ec4c9867500ba) (w 0x9cc3258007030a 0x2240bc89e707e6 0x21d42758a61031e 0x17f404882110002))) (q (q (w 0x41c00981ff0a1e 0x30c4b5400781a2 0x238c484892b0e7e 0xe84490405d8002) (w 0x234c18688de8113 0x30e25088cb19c6 0xffc080ceb91345 0x1cfc1188bab035e)) (q (w 0x12842bc80890186 0x21d424586630316 0x2bec540884500ba 0x1ea43d587930f3a) (w 0xef406880070f4e 0x8440488013020e 0x317447140078bfa 0x18744904013a14e)))) (q (q (q (w 0x1761478bfb0592 0x4a044d059121d 0x18dc47182d90d36 0xdc46386431192) (w 0x31745284013800e 0x4c16b8f768123 0x1c31b89e7000e 0x30e003864312ee)) (q (w 0x25ac068ce6f12a1 0x190c31b80130186 0x1e0038635006e 0x1a6c0298f211ec5) (w 0x17f4108863f0c2a 0x249a009c411000e 0x17f4108863f0832 0x4e16c8c5d0026))) (q (q (w 0x4c2fe87390421 0x17f4108864312ee 0x14e01b89588027 0x4e2fe82110026) (w 0x4c365908b000d 0xd14652401393ce 0x2bec6e48b708187 0x1aa2083c6430f26)) (q (w 0x61658784f91b22 0x1e4c3ce875d04d1 0x19747ab418b953e 0xb54609418f85aa) (w 0x1c25280128463 0x4e0298000800f 0x14e09c80991b09 0x4e651880db11c9)))))))) (q (q (q (q (q (q (q (w 0x9ce31a86651311 0x472150c3190541 0x424057845b002e 0x10f441982871c02) (w 0x17cc1f2859f0a0a 0x1c643fa87431046 0x2f5c10f871d00c6 0x1d3438186a50d4e)) (q (w 0x217c42c8afb1532 0x2b7c0ab815f10a6 0x143c0038abd09b6 0x35c2057c66903fe) (w 0x2092084c283182e 0x9a42f9811d8ec2 0x2edc35282270b42 0x1e4c3ce8afb1f86))) (q (q (w 0x2ed413942278506 0x2322134c48d0c86 0x190c13482f105b2 0x3444634269891a) (w 0x1234321863504d2 0x942b040d193ce 0x3b044814027804e 0x242c76089a884d3)) (q (w 0x32139c6750cd2 0x3ba4421885515be 0xcf45fd8ed68593 0x26a4709894d1a02) (w 0xa2c16486750cd2 0xb26774884d1532 0x340419e8bfb0eb5 0xa2c7098ec111d6)))) (q (q (q (w 0xd1455c88f0861b 0x340443d43578516 0xd5c25884892082 0x7fc2878d61061a) (w 0x2a646de884115f6 0xb241398637109a 0x10c76542739dd2 0x1284320892113ea)) (q (w 0x1c34d837b0916 0xb262aa863703fe 0xbfc72d8ffb11d1 0xd5e1458eb2861b) (w 0x34475882730591 0x28a428689f884e7 0xcf468042c99482 0xd66515894717f6))) (q (q (w 0x207c06d8c95138d 0xb24563828b06b2 0x211457786630b1a 0x12845f48afb1532) (w 0x214c42f88590916 0x1a6c225837b15be 0xa8a164c6690c6e 0x2dec14588eb0632)) (q (w 0x1634331884310aa 0xb240f48ec10c6e 0xd5a134c2c904d2 0x234431b82110592) (w 0x3b3440f42a3801a 0xdec245869b0732 0x248402089f48593 0x5e407c808701ae))))) (q (q (q (q (w 0x21d424584a1016e 0xf403840418516 0xc3432e81c5028a 0x1a6c0f4865d15de) (w 0x2f46ec403d86f6 0x34484882a480e3 0x516468828b0522 0x1d1a0e2c5771e89)) (q (w 0x18fc61a430d87f6 0x34606888a086b3 0x35344c143a18522 0x10121decea704a6) (w 0x22d473b43f39d4e 0x23441d0814507e6 0xa94318840287e7 0x1016122900487ff))) (q (q (w 0xfcc62e88b11c61 0x23441d080bb0daa 0xfcc048804887e7 0x23440a2869b06f6) (w 0xf2c3074049839e 0x1d9c400854903c6 0x1ea43d587ad16ba 0x2612048c5bd033e)) (q (w 0x3ea4488835920b6 0x100a0a2c69b0696 0x21e473b43f38086 0x10647c386648833) (w 0x23441d080490176 0xbc4468404993ce 0x3aa47138fcc8743 0x21b44328a9910aa)))) (q (q (q (w 0x1241d089e68833 0x18846198bbc8093 0x19a42c48de70b72 0x18b4042839a8743) (w 0x54c4064433863e 0x2a1420e8074889f 0x17040cd8ddd159a 0x10762ca82530cd2)) (q (w 0x11145d0809d0de1 0x72a23ac669006e 0x111423a8067098a 0x287a033c6510cd2) (w 0xe8223ac6d506b2 0x38dc23a44838346 0x281434d837b0116 0x11d601b8001139a))) (q (q (w 0x1e4c78781f50f91 0x2b143c3885f10da 0xd2c01b8e430b32 0x416c48f41f58cd2) (w 0x227c23a8a1d03ea 0x4738897d140a 0x1b2c51141f5806e 0x22c50d81f508eb)) (q (w 0xdc000837b0d36 0x362c5a8847683eb 0x12cc50f87cb0f9a 0x1a9436a859b07f6) (w 0x217c4368bbd196a 0x227c2878b49158a 0xdc00089cd140a 0x3d82244c6690696)))))) (q (q (q (q (q (w 0x1ffc50e448d90aa 0xbe436a8c5d143e 0x22c3348489123e 0xdc000869b06f6) (w 0x25f40fa84750696 0xdc04580011ce2 0xdec34d88d101a2 0x38dc738898681a3)) (q (w 0x2ac50889e11252 0x15544ac80371fa6 0x1a2c0f988ee83eb 0x110433484c509d2) (w 0x7ce4418975006e 0xdec04586d503e9 0x23444ac80370d36 0xe844f141f58092))) (q (q (w 0x114223ac9590346 0x2ef442f90bd028a 0x245c494883d124e 0x143c23a891d10ee) (w 0xdc34d837b0116 0x22c0fa86d512b2 0x256401b869b06f6 0x7d640b804911a2)) (q (w 0x1e1c4298afd1d3d 0x9ec0338a2d08e6 0x19a461a9059130e 0x22c36a82f9039e) (w 0x114601b869b06f6 0x1144525905909c1 0x7d436a905b0a1e 0xdc34d837b0116)))) (q (q (q (w 0x12446880d112b2 0x30b45ea87c888a3 0x2a643c8879b0706 0x5144308d1b10da) (w 0x290452190591306 0x114445589d9141a 0x7d40e7905b0daa 0x1a6c1bd808b0cd2)) (q (w 0x1244688959006e 0x270c365898a828b 0x2d4461641f584a6 0x22c365800c88a3) (w 0x256401b869b06f6 0x5160a2804911a2 0x118a23aca912019 0x18b43408683075e))) (q (q (w 0x133675389768913 0xdc22089e11fc5 0x133626686d509a7 0x1332270c47300f1) (w 0x1a6c1bd808b1ce2 0x1244688959006e 0x19c2708920899b 0x25642668e711222)) (q (w 0x12446880d1028a 0x2a0468a8294899b 0x328c753879514aa 0x39c44c5834b04f6) (w 0x5144ac84cd125a 0x22c365804911a2 0x256401b869b06f6 0x25fa266c04911a2))))) (q (q (q (q (w 0x23ba275c25308ea 0x25d444180b9089e 0x110427580671742 0x11dc26f444f806e) (w 0x217c54087f10d16 0x14043d487cb0de6 0x2f5c2d785bf158a 0x26146c4834b1692)) (q (w 0x19a412988af13ba 0x2c6426fc0370882 0x112c227846d0782 0x1a6c1bd808b0a1e) (w 0x17ec518444f806e 0xf041674533917a 0x293c327853308da 0x32d2167c69b089e))) (q (q (w 0x13140f98bd71576 0xf04222884683e7 0x1f240d780c50ad6 0x148c3d387930f8a) (w 0x262c327834b17ae 0xb3c0f988bd149e 0xdc34d837b0116 0x7ce4ac8b4f04a6)) (q (w 0x217c1e08b871779 0xd2c0338ac50526 0x29544c3864f0cd2 0x1b2c4ac81f31496) (w 0x256401b869b0116 0x1a6c04586d506f6 0x7ce1bd8959006e 0x2bec3e281c90d49)))) (q (q (q (w 0x24b433480790f26 0x2444493834b0d96 0x22c2668e7103e6 0x1244688959006e) (w 0x514068837b0d36 0xee4302807883e7 0x25b44ad834b0af6 0xa4e4b0895112d2)) (q (w 0x8e45598e7f03cd 0x16ac5de8df310a6 0x25fc2bd83b90a9a 0x1ffa167c5e712f2) (w 0x2c0c33482cf0696 0xb3e332863520b2 0x79c0d78e0b0f89 0x18143d38bd70472))) (q (q (w 0x28c41a5857b0772 0x179c167898b1402 0x199431a90591606 0x28b42708a54859f) (w 0x2c0c14982cf13d6 0x16ac8064293a0b2 0x6bc0f3854d0472 0xd2c03c87930f8a)) (q (w 0xa4c4b38985149e 0x22c36a86cb1682 0x199420a90590c6a 0x5140f982f920b6) (w 0x1a6c1bd88d101a2 0x2d12024c9e70092 0x3552068c0430732 0x304c1da4145869a))))))) (q (q (q (q (q (q (w 0x79e170804317f2 0x2d141708b8303d5 0x34041f341eb8086 0x11dc54787ab1b16) (w 0x1a941fd859b0f96 0x21b45de868b099e 0x19a401b815310be 0x2b74162882c83e7)) (q (w 0xb841b8836f04c6 0xa4e1288c7484c7 0x1a6c3ef80070abd 0x38cc73c8764858b) (w 0x247c50f82cf8b72 0x44f98a231436 0x16e460581d885f3 0x27cc5118a1b123e))) (q (q (w 0xbe430b89e3000e 0x23f47108af285f3 0x16644be436f9bae 0x67c2dc893f06de) (w 0x286c48f8a1f0cd2 0x3d321b7c95f1446 0x1b5417c836f000e 0x90c0c542f98092)) (q (w 0x1cec8068e6b10a6 0x24fc70e89931b42 0x41644be834b0fc6 0x286c50f86690b72) (w 0x257c44f8a051446 0x62e0e780490002 0x29e44af800712d1 0x1b5417c818b0c6a)))) (q (q (q (w 0xbe668180488317 0xaa21b7c5c71b99 0x12a450c43719f1e 0xee67d28048876b) (w 0x62c1dc82f91431 0x16cc25a87cc8317 0xbe63118ff90f16 0xee65de88091a7d)) (q (w 0xdc20ac0011141 0x39ac1218a9e889f 0x62a266c5b9201a 0x2fc5d0418b889e) (w 0x182c332444f898a 0x125c51344e18ca6 0x3e9a2afc4a90a67 0x124c4fa459189fa))) (q (q (w 0x17462af859f93ee 0x113e42f844f0d15 0x207a2f5c49712fd 0x31aa300c049092e) (w 0x182e6d88dbd1d7a 0x1e9c43386891e1e 0x1e543c9879710aa 0x27d41a580cb203a)) (q (w 0x18044e2889712f2 0x18fc1e184e11da2 0x19a40c580e30aaa 0x402c57946018092) (w 0x1b542af461d8b72 0x189624b861d145a 0x2f443a462f8092 0x18bc4ac8b290c83))))) (q (q (q (q (w 0x12a44b1462f8316 0x2ed44b486d50c97 0x13a42fd46678c3a 0x1b0e22290330d3b) (w 0x199c5da88ed0c96 0x1240c586530c5e 0x199e24b8a2c8c5f 0x23bc0cf8ec51265)) (q (w 0x199c2cc82cf12a2 0x2602167c6250daa 0x189633487070b32 0x1be2167c2cf0abd) (w 0x133c6e087d11b3e 0x1d9c3528285050e 0x1eac57d8cf510aa 0x16cc378c7a70f52))) (q (q (w 0x190c73583830b8a 0x278450888b30696 0x19a40ae861d130e 0x25a459289068e0f) (w 0x254459288ee8e5f 0x1b54383872f0b32 0x1c1e32884452066 0x229c4ea8a0b0de1)) (q (w 0x2b941c185c50b66 0x391c1a586431cd6 0x18942c7866902ba 0x240405e84028c4b) (w 0x317417d86250952 0x3b4481983c30e0e 0x18bc16784450ca2 0x62c071837b0b1e)))) (q (q (q (w 0xb3e3008049039e 0x2f41828c511325 0x23e43d385c50b66 0x59c5728d8f1cd6) (w 0x27f449d86d513ee 0xd2c3218599080a 0x256c4e28bb512f2 0x62c0248601059e)) (q (w 0xc160ae88e8859f 0x2261678bb50111 0x199a201c4971241 0x27f2300c3590daa) (w 0x18061ac86010daa 0x289c312c34b15c9 0x31844a0462f92fe 0x25fc47f8aeb017a))) (q (q (w 0xa3418d8c1a8de3 0x1c1e1a58d4511de 0x317c3788591139d 0x1bc617787070d36) (w 0x1c1e4b0849312c5 0x167c398c55f0091 0x23a22cfc0490c02 0x39ac0ae86019d8a)) (q (w 0x1b54095883d121a 0x247443b89211222 0x1ce634d8c5f121e 0x251c0ae8ec51209) (w 0x26142dc812b1cd6 0x292c4578a0f1456 0x317c17786d518ba 0x214c39d412b8d36)))))) (q (q (q (q (q (w 0x32c36a851b12d2 0x25844a889670696 0x4ae33487390256 0x248448884fd205d) (w 0x1cf634d8c5f1246 0x1c1c1778c5d1921 0xf042cf812b0e7a 0x224167818b0092)) (q (w 0x2c941828e6a8257 0xc164878911107a 0x188470083a30a81 0x90c67a880719da) (w 0xd2c321885310b2 0x2ef48068e6b0b0e 0x255c4ae895b12a2 0x29ec17785b910fe))) (q (q (w 0x40cc36a830518ba 0x3b441e18651088a 0x409456b430581c6 0x23a427c8793065e) (w 0x2b947d387a7121a 0xd2c321838315d6 0x243c491891102ce 0x1a9461782b08747)) (q (w 0x211c3c98afb018a 0x13ec3d385c50b66 0x3e9c6c78e6b09f2 0xd2c32181670bfa) (w 0x255c4a889630dc6 0xc1462e83a305de 0x3b4481983c30aaa 0x22409584450ca2)))) (q (q (q (w 0x38c34d837b059e 0x226334818b0092 0xe6c095c4e91e65 0x2204182c8ed059f) (w 0x22604488168747 0x322cfc2451549 0x33c59a40898112 0x33e57d87930cea)) (q (w 0x418239fc2ef18b9 0xe0a1d0c1a30742 0x1d0e0ae80a71712 0x3a323a2c3a10111) (w 0x54c128885f099e 0x2b047ce47479f8e 0x2744451875180aa 0xd3c0d180371412))) (q (q (w 0x38943a8475b869a 0x1ea47d38db11b7a 0x27dc74d84fd0572 0x27c44e2889713ea) (w 0xdc0d187450e62 0x1cc604486690092 0x2d0a3a2c2cf1205 0x17aa398c0490e62)) (q (w 0xdc2c847518696 0x1d8682c89208ebf 0x1efe43c82cf11d1 0x161c5de8ff11ff1) (w 0x332435147c58b72 0x2ef478785c50be6 0x1e1c5478afb10b2 0x35040318e9d1046))))) (q (q (q (q (w 0xd341a78669006e 0x1f7682c89288fb3 0x109c73e47df8daa 0x3dc443b47eb84ae) (w 0x1a343f58e99115e 0x2bec3c888071ac2 0x2ef4429885f10b2 0xdc2dc83590b0e)) (q (w 0x1fc61a6834f0cd2 0x3c3c26782810ead 0x2a0442a8297177a 0x57405383830f52) (w 0x1fe60cc81ab0352 0x1d863b084970091 0x1d843ffd0591235 0x1ea46c747618e62))) (q (q (w 0x228c51388099d36 0x1f14839482f8cd2 0x21f61c987869067 0x146a419c4971065) (w 0x28ac3778853018e 0x16e41ac84cd177a 0x274445186d5145a 0xf04334897f1412)) (q (w 0x20cc0d581990ea2 0xd2c42544cd892e 0x27144fa89790a37 0x133628784cd13e2) (w 0x25e44fb834b0ebd 0x1d84266855f13ea 0x133639880890092 0x13344fc8b330091)))) (q (q (q (w 0x19c34d9078899b 0xd144c983a10abf 0x12425489ce8e63 0x20244fb47518742) (w 0x1d444f889c5112e 0x1240d187310742 0x1f143ef43a18cd2 0x6ac3f887de8e63)) (q (w 0x1d463ff87310332 0x217c37a87911d39 0x157a125cb7b0496 0x1241a289930ea2) (w 0x16e4830455f8742 0x1d464328855177a 0x1b0c47485f10ff1 0x1d4482c8877122e))) (q (q (w 0x157c1d086510092 0x157e0c58089099a 0xe842af87310ffd 0x157e0c58089099a) (w 0x1cc648d84a91245 0x1241d0855f20b2 0xe860c584cd0112 0xa441bd81cf1a65)) (q (w 0xd3c1a68e988abf 0x1fe409588ee8ea3 0x66442f87910ea2 0x1f143f58bbd0356) (w 0x19a436a89870b72 0x391c441897512f6 0x3b444bc83c30abe 0x12403380e30742))))))))) (q (q (q (q (q (q (q (q (w 0x194422290330112 0x113a1d0c18b099a 0x38c167890302a6 0x111481986690522) (w 0x28344ec88ab0ca2 0x62c26683a10092 0x12a451a444f8112 0xe844fc844f0abf)) (q (w 0x4164492444f8092 0x19c1d08983089e 0x226044818b099a 0x62e48588bd059d) (w 0x3ff2044c0890019 0x363a1d0c15d014e 0x261a227c34b08a2 0x114600380010c86))) (q (q (w 0x287c266c25308e9 0x3a123a8c45112fa 0x1d8674e8f99013e 0x2a643c88db11a82) (w 0x362c24687a88f8b 0x2a643cd8bec891b 0x346c430886d0152 0x292a3efc0370cd2)) (q (w 0x44b4863f0822 0x1b542284411800e 0x1fc61d880888fd7 0x387a3ffc03709e1) (w 0xf0458c480989f2 0x5240ae8dd49067 0x1114328872f10c3 0x261c1a58497145a)))) (q (q (q (w 0x24646a189fd1496 0x235618d8c3a918b 0x78430784270289 0x1eb40c887671002) (w 0x5745798aa50f56 0xe42ca88d511de 0xd2c4bc897b1106 0x15542e087e304a6)) (q (w 0x11842448632828b 0xa34628855108be 0x51423a89328323 0x516327819104a6) (w 0x6bc2228ec90561 0x15942b38ed90782 0x31ac35284f90bc6 0xe043d3879315f6))) (q (q (w 0x25241a58643048a 0x6443348145130e 0x170480641458c9e 0x24344948911049a) (w 0x23143278191028a 0x6462f58978828b 0x109e49d84971281 0x512201c4031235)) (q (w 0x317469141458daa 0x243c4a882fb0daa 0x1384071837b028a 0x5163f880890092) (w 0x117e0f081af0a5d 0x1eac3d687671002 0x1aac2ca838112ce 0x243c4b48fe10072))))) (q (q (q (q (w 0x194c36a8bb512b6 0x264c1a280890092 0x202446d4461828a 0x27f40db849706aa) (w 0xd5635583c3130e 0x3142758c2b1635 0x1e9c3c98b3516e2 0x292c141825317ae)) (q (w 0xf0c36a8355130a 0x165422f44e1868a 0x117e129864f0072 0x200422f847512f1) (w 0xe043d587ad0ece 0x190c4b7452f84a6 0x252476289068bd7 0x17ac3d38d011a92))) (q (q (w 0x193c36a852f130e 0x13861a2866909c2 0x2a644868d490c01 0x346c690886d049a) (w 0x3b14486452f868a 0x2f5c6a4824d11d2 0x249c32785eb0f4e 0x244436a89290a5e)) (q (w 0x13861a2866909c2 0x1b5462e835512cd 0x1184270890f05f6 0x38c1bd81451326) (w 0x5163f880890092 0x179c4bc8f811265 0xd2c5978d1a86ab 0xd56648866906aa)))) (q (q (q (w 0x16ac1aa866713f9 0x387462e8b030a9a 0xd5682c86d505de 0xd2c1c1815d0745) (w 0xd561aa89588747 0x11e0718f75008d 0x2584230c6511635 0xa0c59a8b71018a)) (q (w 0x219c36a8fd689c3 0x19a41e184e10f2e 0xebc223812a89c3 0x24c42a8854d0baa) (w 0x2f5c6a4824d11da 0x1b5453d85eb0f4e 0x22044a884e10c9e 0xd544c98d45008e))) (q (q (w 0x1240a281cf20b2 0x11e3f886690112 0x21b465a84b31aa5 0x16bc3e28e8d10be) (w 0x1d8c6f988f50b7e 0x94c5798db10b3a 0x5162f380370cd2 0x3f0426784dd1d15)) (q (w 0x13e46a9886510aa 0xe2424b89211c3e 0x246c474815d014e 0x51448e8877122e) (w 0x6ea0a2c34f0cd2 0x9fc2ae802708ee 0x1d7405382970c42 0x16fc25987cb0f9a)))))) (q (q (q (q (q (w 0x354c5de8cb51d12 0x2a0442a855b1ac2 0x1e9c3d48ab315f6 0x112c33485e7028a) (w 0x11da0a2c34d006e 0x7dc3d48d411502 0x241412980a715e6 0x249c50789dd115e)) (q (w 0xf0c32982ab028a 0x411c21341bb867a 0x15f448d41f78bce 0x16544fd43558af6) (w 0x2121aac355124e 0x21619e82cf063e 0x27ec507841d128d 0x21471a81f7124e))) (q (q (w 0x6ec08984e90912 0x143c024834f069a 0x2161aa828f0ca6 0x23a4436815d080d) (w 0x6ee33484391a36 0x277445781f31209 0x6ee0dd8927141e 0x7de33484390805)) (q (w 0x38d40fb88b1059d 0x2140dd84e90912 0xa3c32980490a6a 0x3c1a042c6d513c6) (w 0x18cc24483af8a46 0x1b540428833088a 0x21634d8653051e 0x22144c282cf0289)))) (q (q (q (w 0xd541e1850f0696 0xa4404282fb18ba 0xdec02480e3008e 0x24420a2c7f10112) (w 0x19a421c81f700ce 0x137c03384ea86ab 0x5141aa8927130a 0xbec62e850f0896)) (q (w 0x38c0238291010a 0x1fc4044837b0092 0x24a42698a4a828b 0x1b5462e814506ab) (w 0x38c1bd808505f6 0xa443f880890092 0x111404a4085808e 0x35640fb886d10ca))) (q (q (w 0x25613e83450cd2 0x4f425d809f0dd9 0x2a041818c6b157e 0x64c0d0879d15f6) (w 0x362c66187a70f52 0x25449389dd115e 0xdc33481bb0226 0xc3204ac27d068a)) (q (w 0x2de409e84bb013e 0xc0c6358abf177a 0x1e7457d8a8110aa 0xdc33487a70f52) (w 0x236a09ec27d068a 0x7cc68f84970d86 0x27f450889e11166 0xd1429a80951252))))) (q (q (q (q (w 0xd1424641458daa 0x5740538c188377 0x1b54593823483ef 0x1a741e042358ca6) (w 0x243447482350807 0x1a6c3f181bb10f2 0xbc20141bb868a 0x241c4de8949046a)) (q (w 0x1b540a281bb1252 0x5160fb869b0ca6 0x1b5462e809506a9 0x2144c9814505f6) (w 0x14d402480e306f6 0x11c14887f10112 0x1241a58190810b 0x27744258a2a812b))) (q (q (w 0x2544348985141e 0x261a04ac50f0092 0x41641a581458daa 0x23ec42588fe8323) (w 0x5120ddc8ef11ea 0x1c7c3f94235a0b2 0x28ac2ac84b90a0a 0x2dc463580c9018e)) (q (w 0x1e43c98afb0f92 0x19a40c8823504f6 0x25401b850f0896 0x12407183c31da2) (w 0x1fc40429059008e 0x222403c40958112 0x193c82c866912ee 0x2240238085012a)))) (q (q (q (w 0x1d842f68eb6808f 0x2bec54088550d4a 0x2a7a03cc7a70f52 0x14cc4fb40858ec2) (w 0x25fc6db8a2a812b 0x3e9c3d384fd0f26 0x317c1a280951b1e 0x1a0c4dd40958d36)) (q (w 0x1114063c6330d02 0x326329828f0ba2 0x193c2b282bb0dc5 0xbec14680c68323) (w 0x194476883c318ba 0xdec06485d1088a 0x400470f40c781c6 0x32632984452066))) (q (q (w 0x19a43d383930279 0x4f60fb827d006e 0x3f2a0fbc64b12b5 0x4f211ac923137a) (w 0x8d46c78fa7081e 0x2ed437181f7006e 0x7de1a2869b06f6 0xf0439e81910129)) (q (w 0x35c204ac69b06f6 0x248c4a185eb0f4e 0x36fa0c8c3451302 0x6446c787a70bd6) (w 0x3b441e186e3158e 0xd140fb80950ca2 0x1a6c1bd80c71326 0x19a4044804901c6))))))) (q (q (q (q (q (q (w 0x3ada044c0470fe2 0x1a9404f86ef0b36 0x215473280190312 0x113c7358af715f6) (w 0x228c3d387a904f6 0x1d7c6c7897f13a2 0x59c34d8c5f0cd2 0x258a063cfad012b)) (q (w 0x3b420c4c98100ce 0x41642e881f78732 0x1fc4023808901c6 0x1b5452a40478092) (w 0x200422f4089800e 0x8d63d587ad0ece 0x11e4f380470019 0x167a042cdbd0109))) (q (q (w 0x2a043b042bb833e 0xe2474e8a9e86ab 0x217c1258a990f22 0xd341a78b7b0352) (w 0x101e3fc87428807 0x8ec1258a991b35 0x2dec0d4900510be 0xe0c2e283528497)) (q (w 0xa0c1a286691cd6 0x31ac25d907686a7 0x3c3c5de8cb51a92 0x21543d388670606) (w 0x1e543c987970f3e 0x1c8a20ec3450cd2 0x6ac2e285b3013e 0x39ac7d38e650f4e)))) (q (q (q (w 0x19a413d8383089e 0x109e321834b02ce 0x10e62e585b70fa1 0x2a442a86f9177a) (w 0x1ea413f82810a02 0x34045a9908301e6 0x12361458f128913 0x42da25cc4c70871)) (q (w 0x2ef465a83fb0966 0xd2c061897687f7 0x169c70c82d08977 0x1f9434c830901c2) (w 0xa3c33d84ef0646 0x137e7e388f889a7 0x436329810d09a5 0x134e25484971d01))) (q (q (w 0x23e44fe82531f8d 0x25e40d1810d0d92 0x246c4ad89f313f2 0x12ec30c800109a6) (w 0xd2c19e80e30d36 0x257c0038a0289a7 0xdc36584f089c3 0x13ae34d837b09c2)) (q (w 0x3cca291d06f12a1 0x68c2af452f89de 0x94c01c8d35154a 0x41bc4884137826e) (w 0x3cfa299c4450ca2 0x4dc2a6c6850952 0x14ba299c6cb0a66 0x148a297c4452066))))) (q (q (q (q (w 0x13ac29784450a66 0x134c25d834b0ca2 0x14bc12984de8a47 0x44f986c913fa) (w 0x256c4fc80370346 0x194425d85231236 0x30c72844d389a6 0x250a061c68505de)) (q (w 0x38418583210b9a 0x19ec171828f0596 0x1b2c2e844df8d96 0x9340d48fc68a47) (w 0x15661cc8ed28a67 0x19442758b0305c6 0x38c26980c30a46 0x15760538b2089a7))) (q (q (w 0x11a2afc6cb008d 0x41ba291c0490a46 0x3b422bdc4450ca2 0x167617d8c5d0786) (w 0x148c25d84eb0af6 0xd144c980e306f6 0x80225dc049008e 0x384101830f0ba6)) (q (w 0xa3c0e082cb09be 0x19ec071865305c6 0x15ec0fb41c192ee 0x12ec06181c109d6) (w 0xd141a5899309a6 0x11c02480e3067a 0x23e40d187428187 0x287a0e0c95b13f2)))) (q (q (q (w 0x2862100c2c50002 0x2cd2162c5530002 0x352406587a70f26 0xb2e49088e91222) (w 0xa9a187c49711fd 0xccc27782a79c56 0xa0c5b84497817a 0xb641458c1c8977)) (q (w 0x28a44c6896089a7 0x154e0b38cb689bf 0x167e4b48a39199e 0x33e42d3c1a31785) (w 0x13c22d7c1a30b1e 0x3b7469d45cd8d36 0x241c26989868ba3 0x28b451c8a631a5e))) (q (q (w 0x2604122901089a7 0x174e51389011286 0x17564f9800713f9 0x367c6cc8d4f1041) (w 0x200459a8bb70606 0x2443c9879d0ece 0x2f5c3d387ab0f5a 0x19d43b782530072)) (q (w 0x1c1da46018506 0x3262319c5d50d3e 0x1944325c4452066 0x194432586328ccf) (w 0x12a409b89628c97 0x18cc29781c10a9a 0x3d0209bc6510c96 0x2444a186010662)))))) (q (q (q (q (q (w 0x7840128a3513aa 0x34d41c387ab0ece 0x1fa425482530072 0x14be2548a388383) (w 0x190c06741c18382 0x35d43d38bb512f2 0x40cc0e089f711f2 0x194431984450fd2)) (q (w 0x16bc51a40cf9fa2 0x94c01c84a912c6 0x27dc0d185528073 0x167c01c895b13f2) (w 0x157c09b8993019e 0x12429180c3008e 0x33e01b8a028073 0x4de4af80370b99))) (q (q (w 0xe602386c90071 0x70600386c91251 0x11c254c6cb0e61 0x25f201cc0390092) (w 0x153650e8a1f1d4e 0x18ca2a9c00713c5 0x2a5402480470d96 0x22d7c039008e)) (q (w 0xf0a067c007019e 0x173616c80c918ba 0x20044bc845f130d 0x1eac3d685eb0ece) (w 0x2d2c0c88d8f0f4e 0x19d42e68ed10786 0x1a6c36586671326 0x1b2402480c301c6)))) (q (q (q (w 0x194401c80470b5e 0x8d46c641918a46 0xf0c4e386c90a5e 0x16742bd80c91326) (w 0xdec2d781910d96 0x11c02480e30d36 0x12425480390a46 0x3e445254039808e)) (q (w 0x1c00084510c7e 0x3cdc2de8e228323 0x286450f893f0b0e 0xdec70e81911436) (w 0x8c4357818e8323 0x18fc1458a4b1eca 0xdec003800108a2 0x1b242ea8191076a))) (q (q (w 0x30c02380490abe 0x11c27583b10072 0x25841d088fe808f 0x2c0c17181f68187) (w 0x38c01c80470a46 0x303a01cc9e70092 0x1742023c245033e 0x44be418f868a)) (q (w 0x287a0c8c6350ca6 0x288c48f8a1b0c3a 0xed62088450846b 0xcec53c86d5046a) (w 0x8d6024837b0226 0x1b5447e841111dd 0x1b544b444118636 0x12a64af800708bf))))) (q (q (q (q (w 0x6460c882350822 0xc6c575815d11f9 0x4511895f1436 0x80c02481910c86) (w 0x247c39f8a1c8323 0x19a450f87511a36 0x2bec36a897d0696 0x25f41a583830f4e)) (q (w 0xcec5da87eb1446 0x1241bd811302ba 0x23f20c8c1910406 0x12a45da831b0fd6) (w 0xc6447541918322 0xc7c49842358636 0x24fa208c23511da 0x12a45da83190fd6))) (q (q (w 0xc7427041918322 0x3d6404441918322 0x138642a873a8113 0x288c50d8a1f0f52) (w 0x19d41a280891a92 0xed636a83b48113 0x287c19787e3127d 0x2241da8a2311fa)) (q (w 0x264c1a280490daa 0x374c5b840898322 0x2c0c62e8a17143a 0xa0c266891f05de) (w 0x288c50f8bb512fa 0x264c1a283b50112 0x12425486d50322 0x31bc15d40898d96)))) (q (q (q (w 0x24b42de8589033e 0x21545ae8f55148e 0xe243d688010f52 0x29020c8c039049a) (w 0x19a45bd8fa91a36 0x179c08344cd8d36 0x39444c58a31149e 0x41645818c5d099a)) (q (w 0x2bec42a819105de 0x9341c487a70f52 0x3d1c52541918092 0xb6482c8c5d1252) (w 0x290c3348aeb130e 0x64636a819114aa 0x39ac48690591265 0x25144a485b90c3a))) (q (q (w 0x1b540ae81910dfa 0x23ba0c8c3190092 0x171c126900d176a 0x8d4481890b120e) (w 0x64636a831b0322 0x16f42c4819f0a91 0x21547aa8a47125a 0x9341c087a916ba)) (q (w 0x290c2028928846b 0xe7453c823514aa 0x2f45928c410c52 0x1b541bd82030672) (w 0x8d60c88993068a 0x40440d78bf31451 0x94c5da89831f86 0x356439d89251482)))))))) (q (q (q (q (q (w 0x1ea43c98afb10aa 0xe40248d490f4e 0xcbc48644cd8cea 0xcbc48144eb91d2) (w 0x1ea442a873b128a 0x133427582530702 0x2902266c675068a 0x2bec42a8d590e76)) (q (w 0x148e33a87a70f52 0x352448183591209 0x31743148b250a46 0x13340e782ef14f2) (w 0x13e483344cd8092 0x262c12986a72022 0x29e45da892d0bd2 0x2bec6ac8a4f0c9e))) (q (q (w 0xcbc4858d490f4e 0xf1c34d84cd129a 0xd1402480390896 0x8d40c889930cea) (w 0x6540fc8d92899b 0x12ba0fcc3a90a8a 0xcc05280ef08e2 0x3d4c29486a703f2)) (q (w 0xf1c5258fd30c7e 0x278433a83450072 0x1e740ae8a431166 0x1ea45ae87a715f6) (w 0x1246a487ab0e6e 0x17ac4c340339252 0x29633a864f176a 0x2c0c4c384bb1459)))) (q (q (q (w 0x29401982ef20b2 0x1f2c3f687730f6a 0x17143fe87d10dd2 0x21547878689099e) (w 0x35243d387a90f26 0x27845088daf1486 0x19d411a84cd14aa 0x143c0c88993068a)) (q (w 0x2d3c02486d50896 0x2bcc18240338072 0x2a644408049121e 0x19a44b2873b10be) (w 0x41641d18950814b 0x1cec42f8a99014a 0x25b44b286690092 0x2d3c01c40a588be))) (q (q (w 0x22401980a50323 0x1f146c540338d96 0x39454d40899532 0x25f41a587c91cd6) (w 0x247c1ac8a1d1ee2 0x217c3c987910112 0x227c39d85b910a6 0xdc00089cd140a)) (q (w 0xd543e540e58cd2 0x3a2457984cf0f52 0xc7c259873483f3 0x24fc0fc88fd0f9a) (w 0x3d5465a8e890b7e 0x22442f886d177a 0x281444f80370092 0x287211ac669139a))))) (q (q (q (w 0x285c61583059fbe 0x25f41a5851b0fbe 0xe411a891f20b2 0x281444f80490a1e) (w 0xcc01b8001139a 0x17143a342358cd2 0x8d436a8a1e86ab 0xcc01b80011446)) (q (w 0x7e418f8902846b 0x2ef47aa85bf128a 0x22ac506808910be 0x2b3a1d1c0810906) (w 0xe246ad834f04ae 0x1e4454c815d080e 0x117e334873b10be 0xc7c48684030fc5))) (w 0x245c492845f11d2 0xe8e1d1891d10ee 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121466134123159617),(3,69826572361793),(5,14942159955973048942596),(6,2064508),(9,1121495271785275457),(19,13208400238713586335751),(25,75263934157093992038670388),(27,974901),(28,109959686586433),(29,9740205143287027277828),(30,328070586963429181356877266056922957938716),(32,328069589981582637373442993122103760584732),(34,905332389907333272),(35,257522055946660344066581200904),(36,69827041959960),(41,25994783057009696403808272),(42,1888129550448538295785748846166393662984109738498493456390),(45,66498742336053757865033852),(46,4989943236237310661841375810207784),(49,14942214005766452543494),(51,616559127185808664494688624693),(56,959367887982076061),(58,23576857594766550171230217),(60,240212319161817522765948881891728108672458993000718342),(64,8412278309691880546345),(66,435612607512698110753791296332955358797830),(67,7932928714643803938964),(68,71947041417676260750303806679945519110),(69,1144037463540572278),(70,959377233763139638),(72,794791661212995920788770365481),(73,29233489522750069109102477161628479718023365828614),(74,35560540600268916693563211057197391897),(81,169330495365139),(82,41875732751784827113015906669716578356),(85,314474553264290112320951853121),(87,11602063203519176645015261680364760223356930990086),(97,529892744231796912273310015513),(99,4340886303743764244819727912181785),(100,76775977033002188277334199),(103,9335173996568818393153),(104,1085491218744680601),(105,10256777031044749778962),(106,4340886316135327777440807969800257),(108,596755108945911891779076169862),(110,968380035307593881),(111,8377244297794979301006968348926005),(112,117658147291287),(114,5050844916273929904544614076293145),(117,13134617770966043172905),(118,10847144907794861588519),(121,2398355981899217051668),(122,6789090952340601839637),(125,828746454143238279),(128,6862936449038961672250),(131,124826276843648976442286105),(132,314467902216697651724049293353),(134,5132066188548827254780361274794136),(135,1022576860198437413784872411177),(142,3006759),(149,1013427028240867462),(150,8117414157133011845148),(151,1121497472754696220),(152,96725650673923516201844767),(155,8265096213708078571604),(156,9297983254902872915992),(157,25942680003083386629978382538154258800297690316804),(158,794795893228024235897945235481),(162,1121520014488109110),(163,74355727132375418508853392),(164,8377244297794979300996522988462121),(165,76473708499928707739582492),(166,122610177753243),(167,87046200998802779254521880),(169,8782597818727640525625098340900870),(178,129661463554701342867070988),(180,900818889641467956),(182,269896318663066720822047588356),(193,1008911880453062808),(194,1022653933388861450636000477239),(195,14020088513049668526157),(196,41376765160935323426339516736271548481),(197,1135030815450693660),(199,4685909891719199416345),(200,1031441421180010561),(206,89464347790447414392070149),(214,34896920023597756766139211120558494572941641220120),(218,8634107672321068671133),(220,594280739987388847160165883933),(221,35560540672070044468123805587089883161),(222,10847144907794660253730),(223,10847144912193109418018),(224,76473745325848564748263464),(226,4612235514213554298921),(227,1040434330542137494),(228,136904700715047),(229,226507784929372),(230,1135043453861503061),(233,794793172333376949279894347785),(234,5152348602988772652610966437642388),(236,107598567396306946577735716),(243,4888617848253264033951865403416729),(244,99516071190556),(245,72846082571938718832337030),(246,1026915284315185189),(249,172884213611704977710878363901544854953990),(250,41376785361614890439929059989904597033),(251,1121514519010918552),(252,4237311747681206522721375339883133252778795014),(255,1008876143438897217),(256,75264487672052923723808833),(264,9298239946887090839617),(275,68623971450508982730644373185677942824),(279,126455314186407),(280,8523251546600475345065),(281,980545229865414659284123492358),(282,623997043734092369417957474369),(283,794831862682025160520887541801),(286,111225344864159682825412653),(288,911213333594110427042786172969),(291,90673421170501635002310673),(293,172884213631987387314530034325492374642694),(302,58337570702943275355152518),(303,1085464828586475654),(304,869292046204256390),(305,596755108060405125296478691462),(308,180358438517236892544002454396344076949566122516553769),(310,8892235962171398496401),(313,41874414283732684861551583493754355736),(314,75264044941181911750221977),(329,1441187617638162449),(336,842273747780346009),(337,343035201812338154386494731339678880178200),(339,990909028627816596),(343,1441214007528054831),(344,1396149973036613654),(348,21104029974469940051260169932947824646),(349,31435797845041965414219784),(352,8523364153085176258743),(353,309521886228262389717431394345),(354,628948803854349422213773131841),(355,855785096552431766),(356,55617339899724489829294145),(357,4340886316136397729103088537894937),(359,123709353599110),(380,11602063184463198167064600670985880220897066123292),(386,334873576352958693919887994006738743779381),(387,855787295844155546),(390,28683330126454646216349121162268064532652305383442),(391,963856087063429145),(404,139101174423733),(424,4248464844534060541382599131103572648217739270),(425,172884213632017101502287249298222984986652),(426,778601280822322699132141126728782480958405295446031540230),(427,828762948898070556),(428,38388006967746293205049384),(431,2555776747748960717202868393869318),(433,106115691405438),(434,869299743725060230),(439,309521885785522502704942096409),(440,846777897163399252),(446,37726371512884956802973384372658518878577282498566),(447,26296534919090384597680153),(450,11806208975237772714001),(454,67),(457,1860053724232704050),(459,1613958),(460,199),(461,1728646),(463,2150185509078721673959301611405318),(464,2398355982999265452057),(465,37886831718325546806660671288509898777),(468,11953868503918762827780),(471,1108009218224087253),(472,15369666760),(473,125357748953229),(474,9187491928448208216116),(476,38388006945228295068098601),(477,179226167279687),(478,4624840038194887702826327363534889),(480,14362935495),(481,15436677319),(482,15436792007),(487,8523251546600273944729),(488,172883549362852358747450614486743531061254),(495,10921224619164856254472),(497,945879886451055117350778183711),(499,2271899778577775274351287710793772),(500,1679494),(501,1794182),(502,1925254),(503,128657491853447),(505,68916630976858103976460425),(506,16980418781),(509,7707630123940677681275092622393393),(511,8412674674295697744020),(512,121509793833158),(513,172884213631987387314530038829092002013190),(514,38388006913682204338266153),(515,1416267478073240676880630041194430784562470918),(517,237708969987889299084955287558),(518,8523220012605446946950),(520,851283137400242204),(521,285874654246208551934189074047152803022467305767567366),(522,1121512863971590209),(523,1144037465621479582),(524,521333690152862105229095811335056286621702),(526,28409354343100323789321750541527406323018924179481),(528,172884214037734620333583549762830609063977),(529,76169115852778617606996012),(531,21104029984379203427269169374581432326),(533,12396644407632368042000),(534,12396716465226405969936),(537,4990042278694229788910923252301981),(538,72845197015620544632070284),(539,1080987069898653896),(540,123315045777652445849600045),(541,16711614566),(543,12913707192698014449694),(544,450648562306868671158067568681),(545,14647120165776485146642),(551,38386973733878991855845401),(552,9187559512682007273537),(558,532369833900643925107808567430),(559,1416267480067549195689751123954386858892533766),(560,1121514519011049622),(564,990909030103941254),(569,1022576860456646808565098930229),(570,8449180811635489955888),(571,119997251088368065889673222),(574,122060220711062),(577,4686036006804832821289),(580,1416267475747091684257027263612771178656243718),(582,959367338091978909),(587,139102516584605),(593,237708063293524588113074257929),(596,75263934260705920996089908),(600,4203863353638538796680184242219348277600649222),(604,1010196855010560369844457848877),(607,1108007019066613958),(608,1144052858179518583),(615,208915598630941),(617,2821383228732960745315290836218805837269262361),(623,4868342870218487784406326633259049),(624,1878069772278440037),(629,6973684503756694421532),(632,1144037464883069046),(642,12913153249393756520478),(646,8523364146486898270342),(650,172883549362854834627529185246193817722886),(651,943348697831747054072993980513),(653,21104029971996780498509910265458761753),(658,8892402629996791455920),(662,13134568226422339739683),(664,277332120402588647808542720046),(665,34155880939179279372230681),(671,1135017065582633045),(678,594280739913849585338782588969),(679,132506520682669),(681,131949918855233),(684,1108003720128807064),(685,13208400242012188368963),(686,19647000126294062669209625),(694,291314940618056390674336624196139776385052),(698,13134568225872584286281),(705,89464311009554755215458312),(712,314474553264218045378514632729),(716,38388006967745191277420585),(719,39881464817588654228381920745472090137),(721,106115020071065),(722,1076490617700843655),(723,1387164214527172649),(724,89464975272481545563455496),(726,119687825596956837415600194),(730,13134563722822712401961),(745,37222724768294989764715703817113772057),(746,8855392028461273514049),(747,869294245496037524),(748,53175367128014906097874914103143931910),(750,124826276857169123925016614),(752,14647093138680357363716),(756,1144052856032034935),(757,1022612829910598193041780465719),(760,210015244378174),(761,13503521126143666995246),(762,13503584176538450182190),(764,1108018014987870374),(765,120960709206150),(769,1148520721666203798),(770,124826276857169123924820030),(773,2341892650473401674226012894707791415522591234704250445830),(776,869290396399902854),(780,139652339499127),(786,4686035998006323896349),(789,21104029944759379108411043335368843270),(791,554661821846386614523855904797),(800,117110136283164),(802,37783433354957087979618340),(804,421964591918609231565097876458729044574212),(806,16712130686),(828,16980598910),(830,1148553160681996466),(838,1603340847951945795),(839,940942028867007175288410570788),(852,1720444884026638398),(854,107598567364772951415431204),(856,77078208586985036366405785),(879,1148520721598955670),(882,1072120151775430226237511245853),(883,207996898847158477818741964804),(884,14352044320389790793794),(885,14499438098204019703812),(887,14647012050793696116740),(888,186344384149434470939807977963402514191637450840047641),(889,14794766178158820032578),(890,14610172612439680614406),(891,1876102),(893,15089787958356128956422),(895,37782510914150816641482772),(896,3481897),(897,3449173),(898,3547417),(899,1008923976355184665),(902,3252489),(904,3219725),(906,3350797),(907,14351918195407746891782),(908,14462598659850004201478),(909,14462679751585358856222),(910,14794640053176776130566),(912,32702415028987189600061777988242621852080230498310),(914,128452869835063674763231274),(915,1703885825068828578298268649308164),(916,3350805),(917,3186967),(918,71946757434231248684068749769456197638),(919,72543851171093096648048668),(921,34155881083312061513310249),(924,1526536189112314007860858089612767869885048662177823916057),(925,1711436586065731685),(926,4543789644567111788222111486902297),(928,15238145581817094758450),(929,2398355981898612973593),(930,8412728724634695663644),(931,95044101629391955281931988094082271491133219872645126),(932,3416349),(933,3514653),(934,3547421),(938,3318049),(939,11419197076555677939049360733958707010131013451780),(940,139103053717600),(941,19549000666778900157066465338611526573373507444752),(942,3252519),(943,314474552489409746191610454041),(944,119997251088368065889640454),(947,3449129),(948,10921229162901490114567),(949,3547433),(950,3219755),(951,38387896287255459245973545),(954,3416365),(956,3481901),(957,3547437),(958,1582186420220897410657437207363590),(960,2498849),(962,3350833),(964,2398315446753187594260),(965,4686035995256739479588),(968,3547445),(969,3383607),(971,3449143),(972,116558434082913),(973,3547447),(974,3383611),(976,3547451),(977,9224241334949502181530),(978,7),(984,4464643547772708323360),(985,3219781),(987,3219821),(988,3252549),(989,3318085),(990,140201826934967),(991,1013427025421336604),(992,3252551),(994,71947041331016831185965848202808860678),(995,2292174757820739162940198795452420),(996,1396149973036736534),(997,14610298737421724516418),(998,2150173130585465956269840052797468),(999,15385134061506068627506),(1000,15053020595190753755202),(1001,7895981138214704816165),(1004,778601281096309654642783987532340074743694427752174321670),(1006,1121528260892426280),(1007,1416267480067589760508958427335775397989261318),(1008,6899902022815817564188),(1009,4686036006802416975917),(1011,102816485187737),(1012,1139528917520392349),(1015,4868362670610319760779257222135948),(1019,79),(1020,11602063180375987625006121297464776991534076862470),(1021,3514721),(1022,14499618272979467206722),(1023,1144037464883068981),(1024,3481969),(1026,3088741),(1027,3449189),(1030,237509880569981),(1031,314467903545007346266996662313),(1032,32519827695370398645336601050457457119171851878404),(1034,16040960191),(1035,1867876),(1036,1884262),(1039,1753174),(1046,95668115996806),(1047,20463409275253097263534929961856101907537120755737),(1050,544994935452770340),(1051,38386863053418397889232928),(1052,138003005079700),(1053,119697676230353639839383581),(1054,8855464068462991482920),(1055,14647012061241271173124),(1058,3449209),(1059,8191322758109069492358),(1063,109961364316257),(1064,7859258839086237188248),(1066,3416445),(1067,2548021),(1072,334873576312210652331112390206051810779161),(1073,943348697831769574820043825214),(1077,1116992769656266806),(1082,1277980),(1086,1391679362986172466),(1096,123159664853113),(1098,10201538657),(1102,15033630841),(1104,1736788),(1126,11806425149670294757393),(1128,1245208),(1147,12986944727088527310875),(1164,1376296),(1175,41875550215051059881949171151882485785),(1180,1409068),(1196,1474612),(1211,1490998),(1225,1523770),(1228,837765198806908986),(1231,1008922876843556889),(1235,107598567378293647781240873),(1237,285875567684737331922430078477902516278066720272482310),(1239,1572928),(1241,5111731767930927968618614777880617),(1243,1139536612960370788),(1244,314470925933356867184874709021),(1246,4685765761137155350569),(1251,1638472),(1252,14362542201),(1255,1835104),(1257,58337681405925716353351833),(1259,88521223381088),(1261,62642445476905408453938610523037220870),(1263,619042866131027395395489865862),(1265,1966192),(1267,2031736),(1271,2080894),(1283,954858789118541908),(1305,628949711139082009940329152548),(1311,628950013702551259480188264511),(1316,63476924917700150610175988407841833015),(1318,8523395679382079463577),(1320,139653413257335),(1323,4538385488073688784932),(1325,1116961984874414176),(1327,135802304004277),(1330,1135024762164027489),(1331,9335160505017161965751),(1332,1121526614846857382),(1334,117657945710689),(1335,105785473760743687568662558),(1336,963880279541030998),(1337,108203030288100962167349295),(1339,1711437685778456597),(1340,136905707921577),(1342,1121502422235496621),(1343,2271823009066154195719340926566406),(1344,3416373),(1345,3088693),(1347,3121529),(1348,209465086230632),(1349,4612235524110300315752),(1350,208915598770235),(1351,3449141),(1353,2150158270771006118228631549427716),(1355,11437661434119002185778),(1356,3547457),(1357,169328482099220),(1358,3481957),(1360,4612127416274806808612),(1361,4612140932570844381229),(1362,31434469602905265302405128),(1363,3088705),(1364,207262304419872),(1366,1135017065582633057),(1367,11843341154166113714214),(1368,1117010363385913429),(1369,3383655),(1370,959367887847833753),(1371,117110270763161),(1373,3121473),(1374,38388006841624610300231709),(1375,169328750534676),(1376,3121461),(1377,1387164214124494889),(1379,16175112365),(1380,13134644787066249257001),(1381,1387164214124494893),(1383,51177326554227825285614408649511403526),(1384,846776247090618516),(1385,415961757322706005379592093700),(1386,886458763938104537794700689430),(1387,959370086871089309),(1388,15237560108916392214578),(1389,15200689142614528024629),(1391,1711436586065502237),(1392,963880279540932680),(1393,1108007568553976006),(1394,4686035998006323953693),(1395,1085491218744918212),(1396,103915459944506),(1397,38388006913682203868504096),(1398,1108007568553975958),(1399,9372053980518251159687),(1400,945856013413159092984067604598),(1401,11806425149668885504025),(1402,1139545959749345461),(1404,229263543345244),(1405,3383679),(1407,435579043897361967706576557386363226660870),(1408,828761848849604761),(1409,16711868600),(1410,116010826244244),(1411,990909028359381140),(1412,9335011874132884627609),(1413,57430728741759512744583192),(1414,279807698323495990643430916169),(1415,1022608296107129605057883390007),(1416,500951478174095264946996808316819960365081),(1417,53171067177950769392573696896862978054),(1418,549700692440473184699245199412),(1419,127244054745455832122859556),(1421,1108003720128938134),(1423,14093884494344469831742),(1424,2398315445104255696916),(1425,1139534415213011092),(1426,1013427028241064093),(1428,136901480063124),(1429,2150158270771006118235229424582662),(1430,115457101795695840444506167),(1432,10957897434779428896790),(1434,1396185707433091094),(1435,7859141737247776358536),(1436,833265447134036008),(1437,1013416031379726471),(1438,959370087072440473),(1439,129757741752521),(1440,8449568162993812086937),(1442,1085491218744918152),(1447,15369674953),(1448,2629941),(1450,127008023060646),(1451,8855446072211323093128),(1452,85838345315523856779345932),(1453,1582191373794443236556237485244420),(1454,3416421),(1455,4685981958111746170921),(1456,2576128492272046993798200480104454),(1457,206716307046455),(1458,136905171460262),(1459,544758000333562740810340278308),(1460,567044548003116822672824500376),(1461,13489995910),(1462,107598862521694126921556004),(1463,1387138925356941332),(1464,11437373172956055093273),(1467,1720444882952634419),(1468,208915598639163),(1469,1711437685778587693),(1470,1040449725517078678),(1471,959366238378991769),(1474,1085468676877262984),(1477,4464643547771903033364),(1478,8301863581822666064008),(1479,8892159402078050238600),(1480,7859141724053636825224),(1481,110512261243014),(1482,36574359943374920862957604),(1483,1031445275242733716),(1484,6085460710890110692861538700902412),(1485,7859033637662579933320),(1487,14093884498192760496190),(1488,120960709206164),(1489,1139527817807241369),(1490,15975560468005214674985),(1492,93696104699460626340290579),(1493,11437553318590417379366),(1494,111225861386506744800010320),(1497,208915598639155),(1498,16711606453),(1499,11585127269531094761514),(1500,13134581738870691110980),(1501,999917328065290393),(1502,208915733127276),(1503,111225344855152483302383633),(1504,107599010140683813456879657),(1505,169328750534692),(1506,115457101755155197662519358),(1508,206716709838952),(1509,11363613230904304377892),(1510,905329639786094745),(1511,1085478024068276377),(1512,62642445459561250032830964955716427782),(1515,1441221704109449264),(1516,69822587350213885338714246),(1517,4612235524109629186089),(1518,1387155418031357977),(1519,544992733207896100),(1520,886400735498763035597200678959),(1521,89464311135655545251635236),(1522,208915598770275),(1523,114861087508179586827198500),(1524,1112505668474970214),(1525,1396180759362289671),(1527,4612172442925231693872),(1528,11437445230550093021225),(1530,9187446923244502040729),(1531,1387141124380270633),(1532,7932955738440927092889),(1533,7932955736791659724953),(1534,1441214007527940128),(1535,111225344855152482161369129),(1536,136905707823257),(1537,954868680628895769),(1538,968389381894627481),(1539,1130521717259034777),(1540,11363649243207575085076),(1542,1441187619047448601),(1546,500914421643819637894367853433639535886352),(1547,11843273600171703156777),(1548,4685765761137155244052),(1551,7859182273494592667801),(1552,13208440776058035019846),(1554,37783101313563760603562032),(1555,900825486711332928),(1556,1085493416491925548),(1557,136905774383190),(1558,169328482099236),(1564,959374485118951572),(1565,1013427026764669085),(1566,959374485387387028),(1567,7859258841836291260553),(1569,38387564200851425974460461),(1570,135804451725508),(1571,11437512780696078565398),(1573,4169428086949006385193),(1574,435610616084571177475839600679008529055752),(1576,102816485318804),(1578,26296534932601183614009369),(1579,869298094323605652),(1580,1711436586065600541),(1581,1711436584387567645),(1582,16711999672),(1583,139652339515511),(1585,1703893262381393306301675551760390),(1586,140203907670214),(1589,14093884498194169839678),(1590,567611758935757454295969254151111464501252),(1593,9335083949321189236937),(1594,1441187618107924497),(1595,1693419988264558633),(1597,900825486711234624),(1598,900803496478679064),(1599,62870636635070971071570060),(1601,7932928714642595979400),(1602,963875881494421568),(1603,266418961505873197272572776792109831186956507337129990),(1604,900812293511520361),(1605,8486533715330325225577),(1606,900812292571701288),(1607,1387138925357015081),(1609,130857387614409),(1610,945856013413118532549874761846),(1611,7416419872882147139734),(1613,13422764117),(1615,117659958976631),(1616,1441214007527841809),(1617,11437445230550093045801),(1619,1085493418639671340),(1620,7464535870465914864165530463174736),(1622,20771337609745775615846075549136060422),(1623,1693419988264460329),(1625,421969742677092898114105378711087295365124),(1626,208915733127260),(1627,4685765761137155276832),(1628,208922041376893),(1630,1013428126947205273),(1631,4612235504314728464413),(1632,1947304454500553425822304321011718),(1633,38387564029691549584793636),(1634,828755249295925287),(1637,900822188176351290),(1638,8892235968219786322073),(1640,1148550411634393254),(1641,519972560624373217060128007931353023217730),(1642,4686036011203349512284),(1643,7416419872882147139732),(1644,1693423287000768553),(1645,855784546460819582),(1646,209460522156052),(1647,1085493969402249260),(1648,7932955736791659724959),(1650,1108003719927611487),(1651,8892344075504718520480),(1652,13134568226422339821604),(1653,767597181486164828235871248439),(1656,4416066160740280918708532627948238704124043270),(1662,16980582464),(1663,15237582629114894729278),(1664,1441187619047579689),(1666,118203875909655),(1668,135254830145686),(1671,89464347758918368374235141),(1672,285874654246208552100099184605023467126382968501747716),(1675,1582191373794258791636246970105860),(1676,13208332683067693391913),(1677,14093884496544566927422),(1678,137455463710854),(1682,1040449724912943272),(1683,13134969046789176180772),(1684,1008906377793814553),(1685,136901815623861),(1690,1008892082800304153),(1691,14093884491596093177915),(1692,107598382910851810972770345),(1693,14093884482798926438459),(1694,16980582496),(1695,13134568225872584024105),(1698,837769594772398143),(1701,954873080286290004),(1703,111225861386506195044180016),(1704,13134590746069945851940),(1705,14093884496544566927454),(1708,14093884491596093202491),(1712,1720444884832141391),(1713,14093884496544901898271),(1716,1441187618846138393),(1717,314473646569695690826415726614),(1719,16980123774),(1721,18611443550928946813727391438361403431),(1722,1441205211435089949),(1723,1139547607137124406),(1724,1396215947962236935),(1725,102816686710828),(1726,118479416146543790589607942),(1727,819754096349077556),(1728,1387155418434150425),(1729,101167216934956),(1731,206716307046499),(1733,1441214007528112169),(1734,11806488226453558616105),(1735,1441205211435089945),(1739,10994759392781251469346),(1743,89464348029139843910148101),(1750,959372835784401053),(1752,1441187617638129681),(1753,554629177676250378731163729936),(1754,16174817376),(1755,11437445230550361497641),(1756,107598235323386772274356229),(1757,4462657531784137419789451054416006),(1758,1441221704109383721),(1760,277332120402588647808542720049),(1761,1711436583582261277),(1762,10920972448372451778596),(1765,17114734688),(1768,9187307294608186843160),(1773,1139540462862295213),(1776,107599010100150317097525289),(1777,169882935853115),(1778,209460522270756),(1780,37783433377478385121165392),(1781,4612235519711247114276),(1782,37783433336941040000933929),(1783,89464348038150891925479432),(1784,37783433377478385121165360),(1785,38388006967750141965828144),(1786,7121294495048188510236),(1787,4612172457769041264672),(1788,9408947486809692741830),(1789,1148541614467752134),(1790,959369537115234457),(1791,4464548956787638927369),(1792,14499438109751106387972),(1793,968391031162069145),(1794,9076622342513851834518),(1795,8412706207741372891336),(1796,2941239),(1798,1112512817314111641),(1799,1013427026160492697),(1800,38387305919409498479984711),(1802,11437553318590417379350),(1803,11363649242107861958661),(1806,1121499123700572329),(1811,1441205211435032607),(1812,1135009372893569078),(1814,1950111969327955993),(1815,1032480380770745187785400262701),(1823,107598235323386771133603881),(1824,11806353092076257017881),(1825,1387164214258737193),(1826,111225344864159682825420845),(1829,111225344864155832655675433),(1830,14093884494345342271579),(1833,2576170576490284032236265043787782),(1834,4259615215139179625607818890244983145778774022),(1835,120960709206212),(1838,1582216129874555527191914881269764),(1841,4686036006804967432240),(1843,9076766473646994014360),(1844,959374485118951577),(1845,4686036004053637849120),(1846,1711437685778554975),(1847,136905707937945),(1853,1031445275377049801),(1857,15237582630764162039870),(1859,1711436586065551445),(1860,208915598811243),(1861,517249969199395741771411336494911381028870),(1862,21103644591356310488466182758950109190),(1863,89464680070535919931039782),(1864,1947304455407727419391091312623622),(1865,63144577091456966753701091441725644806),(1866,940942028867007175288410570820),(1867,107605761626497342771732516),(1868,419240837358325359305714266051415610802180),(1869,567611759686263561220191520715571594469382),(1873,309519165960714326864380141609),(1874,13134635782615975370820),(1875,4685981958109330333737),(1876,1441205211434917905),(1877,435577381976939552253579224846621923803142),(1878,435579043897361967706576557386363226685446),(1879,1393950400484699764411160911033982307113762822),(1885,208915598680155),(1887,119686534126683053747314694),(1889,7971754532725210308949869229817860),(1895,9187446938089251324056),(1896,9187446939738518765720),(1898,562187348275498763073344709732034985476134),(1899,1135024762164027477),(1904,4686036006804967432228),(1905,1441205211434975257),(1906,208915598762029),(1907,1855536377153175577),(1908,206716307038249),(1909,8523364153085176242329),(1910,13577312604388730216457),(1912,127008023036070),(1913,107598382910851808959569961),(1914,982954919004746136508650536964),(1915,107605761608481292780216356),(1918,544991086893244457),(1919,14362288225),(1920,1148541614467727558),(1922,10883930309550351187974),(1925,8892371098751414640776),(1926,572025880273846376),(1927,208915598762085),(1928,11363649242107258019859),(1929,959366238379024541),(1930,6715389554328785559589),(1931,1711437685778554909),(1932,123159665344664),(1933,126039814538455210204176408),(1934,963886875000078361),(1935,103915996815404),(1937,136905708019895),(1939,13208440776058035019814),(1940,107598382897339361682628644),(1941,13134590746619634556964),(1942,65139919988403118505392991128179048454),(1943,13134644792563942072356),(1945,120960574963846),(1946,66498742336049359281422377),(1949,1121512863770214484),(1950,945862360236444737239870349374),(1951,1121519460839981152),(1953,17114800224),(1956,75263454514756167123238956),(1959,16711688318),(1961,14093884496543895527471),(1965,1107986675685277831),(1966,196271215050844),(1967,527425930801901020290755633250),(1971,103366240927802),(1972,103366442524730),(1974,13134590743870720876589),(1975,609133602644387476056846033062),(1980,1121502422638190758),(1981,170428463505415),(1983,107598235323386771469148165),(1986,1031441426750709908),(1988,123616244075262640916799494),(1990,99516339626008),(1991,99516339626068),(1993,12148170806),(1995,1441187617906696224),(1997,5071211536932491250450796930990230),(1998,517250301749810843667535316035428029693958),(1999,1711436585126076493),(2000,1711436584656314445),(2001,76775977105068579482165449),(2003,314474553264218049226805329945),(2004,9371972910221762240575),(2006,100064081485887),(2007,117110539198621),(2008,14228070497),(2009,120960709206037),(2015,846779546632364180),(2016,1878069770264682516),(2017,1396185707433091110),(2019,2398315446753187569689),(2020,11806208975237504278545),(2023,107599010140684363212816420),(2025,1080990369708310633),(2026,905319193217540233),(2027,945858734049520399439909863476),(2028,104465954168967),(2030,8855446054062535483441),(2038,1116985073074872360),(2039,314470926117851349310339678249),(2041,1441187617906622481),(2043,9150611997834485768276),(2044,37782916828106973113630756),(2047,93696104951668803683893295),(2051,37782916796572980434305056),(2052,4464621029227231617069),(2055,11806641322452408672273),(2057,1031441426616492230),(2060,139100905971740),(2061,89464348029142592689324040),(2062,11437445230550092947478),(2065,1582206226354241226135316910358532),(2067,11806353092076055748637),(2068,846777347407552660),(2069,117108257234972),(2070,100617461899412),(2073,135254360342663),(2075,1139540462862303419),(2077,119857371897885),(2078,1711436585461456925),(2081,111225344855152481960067089),(2082,1711436585461579853),(2084,1693419987928916023),(2085,324047161981408834964442985315477113953394280393752582),(2091,1441187618846335024),(2092,16711606441),(2094,9076640358562769715350),(2095,1441221704109482016),(2098,139103053717532),(2101,5071211536932491250450796998221992),(2102,8154280603887161753628),(2104,1139545959749312570),(2106,7221164292125854213384987365621828),(2109,16980582526),(2111,9224480051020600803506),(2114,1135017065582436377),(2115,1121505171081592934),(2116,16845856894),(2117,15033081881),(2118,6862760788310314188820),(2119,1724948480633823264),(2125,9335047913924751196309),(2126,120960574455942),(2128,945879886451055117350778314799),(2132,53171067135856878937199985573459329030),(2134,8412679115214369923109),(2135,136904701288601),(2136,229256698241116),(2140,118209782374553),(2145,13422567509),(2146,14362091605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120c6c68a0d0279 0x1a940cc8d96895f 0x3fe43b684bb976e 0x90c38c879d15f6) (w 0xe04466885310c6 0x20f409e873b1ad2 0x12bc48e8877124a 0xcdc1a2827d0406)) (q (w 0xdec33483a31326 0xe8e02480370522 0xa540ce827f0dd5 0x68c3c8876b1e22) (w 0x183c1f88b10833b 0x67440588311de6 0xd3c38c86fb0fb6 0x8dc6c58db11b7a))) (q (q (w 0x2d7c0fa8a4f0ca6 0x242c18f894d0b7a 0x94c6618fc71326 0x291c49681a30b12) (w 0xe8c50a89e91176 0x12436a8033078e 0x2d3c36a89e30072 0x33c20cec039046a)) (q (w 0xc7c49941f58ec2 0x117c201823791de 0x3ea44bd888312ea 0x25021d1c69b0696) (w 0x24cc49b851b00ce 0x23bc03381ba895f 0x25d444187f88377 0x6ec1d087431306)))) (q (q (q (w 0x21920ddc4af063e 0x19a46b08a0d09c2 0xe8c3f181ba8743 0x3fe20ddc0370742) (w 0x218c3ce8afb0976 0xdc2dc873b10a6 0x146a1d1c27d0cd2 0x260c0338a2913b2)) (q (w 0x1e4c6bc8062895f 0x1cec1d188530ee2 0xe044668243095e 0x9f409e8d690406) (w 0x6ec4c983371a8a 0xa44287837b0742 0x73c0248033006e 0x19a411a819d20b2))) (q (q (w 0x90e36a8a108377 0x261c28d80671459 0x12428786d513c2 0x416401981bb0486) (w 0x2d3c0068235033a 0xce3658039046a 0x3ea44c580ab1309 0x67634d8a510696)) (q (w 0x24b45278ea71315 0xdec2fe86e28377 0x211ac0330d36 0x90e34d8a230982) (w 0xcde00086431a51 0x24fc572832f11f9 0x247c4be836f0696 0x19a419b8a1b1432))))) (q (q (q (q (w 0x288c2f480008747 0x267c34d8bb50746 0xdec3ff80490066 0x2cd21d1c0330d36) (w 0x10764c98283083a 0xd2c20289430632 0x282c51a89810196 0x12ee0248a2713aa)) (q (w 0xdbc499862511d5 0x164451444c18cd2 0x1302266c69b1f52 0xd4a260c31b0632) (w 0x28244e8897f09f6 0x35140c78fa715ca 0x59c26684c11326 0x12ee024873d0976))) (q (q (w 0x28dc1a581490395 0x72e33489231302 0x1a2c6a28e2d10bd 0x1e9a260c6690982) (w 0x29044c18d8f0292 0x130634d84c11f52 0xd2c5758ae509d5 0x59c26089251222)) (q (w 0xefc23284c50396 0x2c0c7688445053e 0xcc1d180e30ca2 0x12ea0e5c0490072) (w 0x112c5da81cb18be 0x72e34d80330746 0x3ca225dc4930091 0x158421681d10b8a)))) (q (q (q (w 0x1a843ed83bb0a42 0x8cc39086fb0f82 0x201c3fd8ee31b62 0x216442e8ab31532) (w 0x3c5c26b885310be 0xd3c1a689930822 0x59c01c83c7068a 0x124334836f0976)) (q (w 0x8ce2bb85290c7e 0x3e9c3d488551cd9 0x18fc119842d9b1e 0x194c33282c112ce) (w 0x258443f895d0072 0xcc4b180490976 0x130617d8b028467 0x258c25d89610466))) (q (q (w 0x38c0e58965121e 0xdec02483a3046a 0x292452741cb8066 0x28c432884450292) (w 0x1e9c3c98afb0926 0x17a44c5834b1b1e 0x25b451e892d176a 0xe401983a30396)) (q (w 0x28c20a4c69b0092 0xd5448041cb8926 0x217c18f8bbd1e1e 0x100c3e289931286) (w 0x27544538049068a 0x36ca119c1a31416 0x2ef478784b70b8a 0x35a43ce88590606)))))) (q (q (q (q (q (w 0x1e1c5478db11b7a 0x9f42d3813d0f16 0x250c480831f1326 0x68c11984890e86) (w 0x229c4ea8a0b146a 0x19a40248923144e 0xae418f88fe86ab 0x28244e888a31282)) (q (w 0x12ee3d48ea88913 0x138647a831f126d 0x32dc4c984930911 0x59c334836f0346) (w 0x2d447cb44898092 0xc7c0f6894500aa 0xae40c7875f1326 0x27645068a291366))) (q (q (w 0x59c01b84891156 0x248202ac04906aa 0xd5402a81ed8926 0x2a844c940558092) (w 0x250c48082f9063e 0x15dc0e287430b8a 0x8cc0d185290772 0x27545058a35146e)) (q (w 0x8ce33480491246 0xd5678b80a719b9 0x1f145b3885f1971 0x241443985290aee) (w 0x36c47ce44898346 0x3a6c3e287a910be 0x1384244831f10f6 0x19a41b781a306aa)))) (q (q (q (w 0x23ea244c34d069e 0x10b2275c93d063e 0x264c1aa84eb0912 0xdc1b781a3196e) (w 0xdbe02481670cd2 0x25142628fb31641 0x264c42f831f196a 0x22ac02483450f8a)) (q (w 0x363a216ca0d13b2 0x26cc520842d00f2 0xdbc45589d9141a 0x59c2228669006e) (w 0x1dc5ac40798092 0x1e443a68e991dc6 0x217c0d581991532 0xdbe78b80a706aa))) (q (q (w 0x264c486831f11d2 0xd141a7834d0806 0x21dc48e804902ce 0x2ba4486442d922e) (w 0x101c125813d11d2 0x245c492842d1b1e 0x8cc03c891d10ee 0xe8c0a480550896)) (q (w 0xbea03cc0330092 0x15403c8b030582 0xcc1d180e306f6 0x52414880490072) (w 0x2d7469383d680ab 0x3e5c15d87a90062 0x72c02440798346 0x119c1ce81d28467))))) (q (q (q (q (w 0x1e415d809d076e 0x14a401b8b211f2e 0x17b42e740798aee 0x151439087b707ee) (w 0x204c12887191a7e 0x3f1c1a7834d1016 0xc7c485874302a6 0x14a42bb8079129a)) (q (w 0x11b422282c1149e 0x264c32986650466 0x68c2278cb71316 0x28f4523892d02ce) (w 0x15450a89e91176 0x1241d18149006e 0x8d40198039078e 0xdc5da899e80ab))) (q (q (w 0x1244508001066e 0x28b20a4c03300f3 0x64402a41d38926 0x1f140fa40558292) (w 0x248c51388a713aa 0x2bec6b0885f0f22 0x64601b866910a6 0x496092854f0675)) (q (w 0xc6c4a18d3515d5 0x2604065841d1c3a 0x289c4ea8a0b146a 0x1a6c62f80490066) (w 0x1bc4249862e83eb 0xcc0fa8167099a 0x1a6c62f844b0092 0x7d602a814920b2)))) (q (q (q (w 0x2754505851b1301 0x109c4bf4233944e 0x8cc26684931146 0x12401981f50e0e) (w 0x416434d8c5f0896 0x5245a780550292 0xd4c4c941f58072 0x3e9c57284fb0822)) (q (w 0x25744ab834b15d6 0x1240b3895112ca 0xc7c1b788ee846b 0xd3c1a684031266) (w 0x25d4441897b02ce 0x101c12582368577 0x25d4441897b0576 0x264c09e905e846f))) (q (q (w 0x19c4c1897b046e 0xefc52881cf046a 0x6240b3869b1da2 0x4164071865114f2) (w 0x19e02480330072 0xeb473d812503a9 0x29e437183bf00ce 0x7d432884451da2)) (q (w 0x1a6c1bd814920b2 0x154019804901c6 0x39c54d40678072 0x2a0453c896d1c2a) (w 0x1e9c3d486510f26 0xd2c2498d8f1462 0x19c51e90591316 0x156019804900aa))))))) (q (q (q (q (q (q (w 0xb12033c1c1123d 0x186427840e78d36 0x3cd2092c69b06f6 0xc7419981830d2e) (w 0x38c1bd8067024a 0x15434280330092 0x264c1918900827b 0x3cfc7ee8cc31f8e)) (q (w 0x28d44b181a30d92 0x1a1401980491246 0x124c4b0414980aa 0x2ed40a480490313) (w 0x25042ae88fe8383 0x264c0c784de83eb 0xc8c24981f4846b 0x8d40fac1670642))) (q (q (w 0x14cc47442358092 0x264c1908323121a 0x24844928929031e 0x5240e086c9046a) (w 0x70602a8049176a 0x17aa11ac5d31245 0x1e9c0848a2b1856 0x363c165894112fe)) (q (w 0x351433a8235031e 0xc7419883331326 0x42602a80330092 0x1ea45148a810b4d) (w 0x7d44c9905f031e 0x5240f6804902ce 0x1240e081090e0e 0x2cfa084c0550066)))) (q (q (q (w 0x2d3c08441c18d2a 0x4164084c039027a 0x1b2412684d2827b 0x28644c0894306fe) (w 0x4f462f8001144e 0xc744c983310d36 0xcc02a83331a6a 0x31740dc41f58092)) (q (w 0x7d40c7812f0d92 0xc7419982ef1326 0x426024810900aa 0x29c4a183351201) (w 0x4be6168a9b0352 0x32c09788570f91 0x289c4c08a350696 0x113c19a87d2831f))) (q (q (w 0x28a44bf834b0186 0x1c1c5a7818f0926 0x12409e8109024a 0x30e02a80330072) (w 0x1a5c14f8ba11e69 0x194434289230cca 0xccc0c1831d0186 0xcc02480e300aa)) (q (w 0x11442a6410986f6 0x1a1434b805a827b 0x1541998183063a 0xdec019804901c6) (w 0x26142f38d7680b7 0x13e423f80c5166a 0xefc52886a70d4a 0x2bec02d84451da2))))) (q (q (q (q (w 0x2ed46c787a70f26 0x264c1a286750212 0x124071869b063a 0xe4061865100aa) (w 0x5240e08a1880b7 0x15402d80cf0066 0xb0462e41098072 0x249a0c1c9670293)) (q (w 0x2b8c1df8a410b4e 0x60c01b86a709f2 0x1ea457d8a811ab2 0x19d42cf8d8f0f4e) (w 0x1245338993068a 0x33c09b86c90212 0x194402d837b0066 0x130401c80550186))) (q (q (w 0x16c06781370382 0xcc02480e306f6 0x16e01c80c300aa 0x4bc2b886050f0d) (w 0x3cfc51a8a370696 0x42634289631302 0xd2c2b886051dcd 0x25944a8896712d2)) (q (w 0x423419180be825f 0xefc0848167025e 0x2e84768809d076e 0x1a5434b8137167e) (w 0x416453c80cf0d92 0x154061865100b6 0x124071837b0066 0x15669580338072)))) (q (q (q (w 0x448f85991435 0x1b54100825308ea 0x317c000897d123e 0x90c02a8f190d36) (w 0x290202dc04901c6 0x6741de89850b32 0x2952084c9e30187 0xd64494412f8376)) (q (w 0x4240c1c925124e 0x112084cfd3025e 0xf14084818f875a 0xcc69586d500b6) (w 0x42602480e30072 0x1e4c08381c90561 0x28a40cec7a70196 0x25dc1a5859917ae))) (q (q (w 0x35ca0dcc2530092 0x41c42a82b1099e 0x1ea42e285b30f26 0x5741c18e6b0f4e) (w 0x241a0ddc34b0196 0x261c52181bb1876 0xcc0dc8a2d13c2 0x6e62aa80490daa)) (q (w 0x1bd43e585bb2085 0xa1c37785010a06 0x17946cf828516ee 0x43c3b3880116e2) (w 0x1eb43c98afb020e 0x2f5c083c7a70f56 0x262c12985890696 0x22ec5188a55148e)))))) (q (q (q (q (q (w 0x1b540dc8a1513d2 0x6e634d8c5f0092 0x6e449687391249 0xcc695805b0522) (w 0x42608485550092 0x422083c589020d 0x42601c805b169e 0x25fa0dcc39b1e65)) (q (w 0x7264c081c18926 0x384468c41f58092 0x1e9c2f685c51566 0x3e9c6c78f3d1cd6) (w 0x289c515841902ce 0x12450489d11146 0x8d61a58039078e 0x219c787860b1779))) (q (q (w 0x1e4c3cb88550f4e 0x275451b901d0f2a 0x8d40658493114e 0x317c02481f50696) (w 0x133451a42358d36 0x317c024873d046a 0x72c51e42358d36 0x63c0248235046f)) (q (w 0x2ed402480e3078a 0x8d601c805b0212 0x6ec4808faf0839 0x27545058a350196) (w 0x317c2258049144e 0x3ebc4c941bb8d36 0x13ec572835311fe 0x13347d38a0913a2)))) (q (q (q (w 0xd2c0dd81670926 0x1a6c62f804903ea 0x8dc024873d0aaa 0x1b8c2fe8b4f0092) (w 0x16c0848bb5046a 0x16e01c869b06f6 0x394044880d1435 0x227c48f86d50402)) (q (w 0x40248a05139a 0x16c30c84a90486 0x42b451941098d36 0x7d60fc87cc8377) (w 0x3a2465a85bf0a02 0x217c4368df30d46 0x22ac52080890bce 0x20424183a104a6))) (q (q (w 0x6ec4f182018cd2 0x40528fd3125e 0x143c34d805b0c32 0x6ee02481090daa) (w 0x8d651684831451 0x2ef42df81f90e89 0x22ac456808910be 0x12404084830742)) (q (w 0x117c3df41f993c6 0x21dc48b89250fba 0x186405281f9123a 0x42436a869b00b6) (w 0xe40848b4f0092 0x68c7e3818a846f 0x291a0c5c2530092 0x16c4b6818b169e))))) (q (q (q (q (w 0xe408486d514aa 0x6ea0c5c237125a 0x31741e2812f031e 0x42436a818b05f6) (w 0x16c01c80e306f6 0x2ac4b241098092 0x354a055c96912ce 0x290427e808910da)) (q (w 0xe8404082011156 0x28e2040c6690906 0x2ac11a80810926 0x20634d86191fa6) (w 0x1d6a055c7070091 0x289c15c8e9b0976 0x19a450489d11146 0x10cc480412f8346))) (q (q (w 0x1714262874716ce 0x14a47878cb51286 0x64420183b90aee 0x229c4ea8a0b146e) (w 0x4bc249833d0346 0x62e02483451326 0x2d9c4c9862d13bd 0x171417c84c51542)) (q (w 0x15dc2948cb50b56 0x6444a189010772 0x275450588a9146e 0x20ba0ddc1a30092) (w 0x8063af8a0913a2 0x62c20287430376 0x28a20c5c0490346 0x8d651a81bb8926)))) (q (q (q (w 0x12404080ab0316 0x49434d86190002 0x206329805b0212 0x2040c5c1ed1245) (w 0x2402040c1090092 0x1e247e3809d1b76 0x9440b18943098a 0x1f642018cb500e6)) (q (w 0x275450588a90322 0x124c09781a3114e 0x1241a2812f1326 0x2a643c88084825f) (w 0x12cc635883710da 0x3c3c65a85c50f9a 0x27545058191177a 0x8040d18743114e))) (q (q (w 0x8d402481a3025e 0x186400080490156 0x20437185fd0aaa 0x4241bd805b024a) (w 0x31a040c9190d36 0x1c1c39e82330882 0x1a6c30c80490102 0x4945a7805b0212)) (q (w 0x3401c805b0212 0x3a9c5da897c80b7 0x28745da8d248103 0x16c48f8a1f0102) (w 0xa441da80390daa 0x1cbc1a588608103 0x11140618a4b130e 0x39ea042cfd30306)))))))) (q (q (q (q (q (q (q (w 0x212055c651075e 0x2ac148865100aa 0xe436a805b0102 0x2ed476840858092) (w 0x38c0408085077e 0x20601c805b0092 0x354c2df84b303e9 0x21b46f98cb51d12)) (q (w 0x94c2be85e710be 0x12436a8a1f0112 0x227c502850f0cd2 0x21601b8001139a) (w 0x287c0728fa31435 0x247c0428a1d0daa 0x1a6c25480370002 0x124040803900b6))) (q (q (w 0x24bc01b81f8810b 0x21436a8081014a 0x11145b440898092 0xefc1cb80448157) (w 0x22432884452066 0x38c04080850156 0x11601c805b0092 0x28745f885111765)) (q (w 0x13e43c98855161e 0xe0c7d387a70f52 0x25f40b3834b0c86 0x2ed419b891f1432) (w 0x12401c805b008a 0x204c5d2847e8103 0x2164078d1909f2 0x38c5da81f70101)))) (q (q (q (w 0x4da040c05b0092 0x322009c37b0026 0x4c58182fb0732 0x20402d80450d36) (w 0x341bd804901c6 0x3c72022c6cb0027 0x4946958c5f0002 0x114019869b01ce)) (q (w 0x2bec0c2405b8092 0xd2c1298e410f4e 0x4f450c897d1e76 0x124033868508a2) (w 0xe4009805b0d92 0x33c09b405b808a 0x4c1bd805b00aa 0x3a9c4c0405b808a))) (q (q (w 0x2f1406a4067946e 0x28aa040c69b18be 0x2060e980810926 0x3f7451a81071301) (w 0x289c45389d51472 0x1e9c57d85f10102 0x20634d8c5f0706 0x2041a581c1147d)) (q (w 0x207a040cd350d36 0x1b2400940898926 0x2ac24b80808157 0xcc69580450026) (w 0xe402d83c5031e 0x34d2040c04901c6 0x26040ce8387092e 0x4c3648a271fba))))) (q (q (q (q (w 0x1140c580811f5a 0x124019805b1a56 0x2ae0e080488103 0x85410b822b04ed) (w 0x11c02585ab1282 0x1cc01a8165177e 0xdec2c48d9f1a22 0x228c4e8825302ce)) (q (w 0x2bec3c987af1452 0x1eac3b387a7021e 0x94c72087ad1002 0x124c5168b4f0926) (w 0x1b247d680810156 0x1a6c6958c5f0316 0x11400980330092 0x3e6a040c03900b6))) (q (q (w 0x19ec147830b01c2 0x38c19e83451326 0x13bc6ed40ab8092 0x330c7e389931202) (w 0x3fbc0d189430b56 0x28dc4b18a351886 0x30e0248a391fba 0x68c6cf8d4f1021)) (q (w 0x28ac4b08a291a36 0x200424985f113a2 0x1eb457d8b5d0ece 0x39043d387a90f56) (w 0xe41e3804904a6 0x3f4c22580c313c6 0x63c0558919018f 0x20401980e3078a)))) (q (q (q (w 0x16c32986c90092 0x2ae02280390026 0x3f1c0d18b4f1469 0x3267ee89631202) (w 0x23fc0d180a70f11 0x124c053c9611452 0x32469a81d304a6 0xcf41a28993021a)) (q (w 0x20400986c901c6 0x12401c804500b6 0x35601c805b169e 0x40dc40a82bd16c9) (w 0x13bc6618993021a 0x258c0648a350346 0xcc02480e31472 0x11400986c90102))) (q (q (w 0x194c01c80ab0cca 0x6bc53440c980b6 0x3a3c277810d206e 0x137c4b080a71326) (w 0x2ac040803301c6 0x39043d5876702ce 0x1b2406a804904a6 0x124c064801300b6)) (q (w 0x3240dd80c90092 0x4c36489e30092 0x25640798938814f 0x1a4c2ef846b013a) (w 0x35405383ad0a96 0x16c01c80130102 0x3eb406340a79232 0x1140c583c5031e)))))) (q (q (q (q (q (w 0x38c04080a70d92 0xe4009805b0092 0x20405382fb18ba 0x20602480e306f6) (w 0x2902053c34520e1 0x2a046ac8fd70b4e 0x39043d387a915f6 0x264c33a859f04a6)) (q (w 0x29c02a80c314ce 0x1b2402d84450ca2 0x12402280130102 0x7545da909a80ab) (w 0x38c34d80551cf6 0xe402280130092 0x15602d8081088a 0x299c4c9908f1a6d))) (q (q (w 0x24a40b38445014e 0x52402a8923124e 0x1b2432880450092 0x16c04080390026) (w 0x19e0338a3880ab 0x12c2d587ef128d 0xd40b28bbf008e 0x367c0878d1100e6)) (q (w 0x277445789851482 0x2bec30287671002 0x1eac3d687af0f26 0xdec1298e410f4e) (w 0x11e7e9869b14a2 0x290c4c380851495 0x261427c8cea8097 0x1e4c57d86050d4e)))) (q (q (q (w 0x39044c987a70cea 0x3eb40258253008e 0x111432880331fa6 0xefc0338a51076e) (w 0x154071869b1da2 0x2043f48d350d92 0x114009805b0072 0xfd473d40478092)) (q (w 0x20402d8013008e 0x1541bd84c10072 0x11e040804901c6 0x23a44dc8af51325) (w 0x2c0c17d84450fd2 0x244449389290696 0x3b441df80471246 0x20432886c900aa))) (q (q (w 0xdec009804500b6 0x4e01c804901c6 0x297c53c4045a0b2 0x317c20a404785de) (w 0x11a025c69b008a 0xd62019c0130066 0x11e009800d039e 0x283452384af12c9)) (q (w 0x143c019804700ab 0x259a023c049008a 0x28ac4ee89850a36 0xcc0238a0f149e) (w 0x124022850f0096 0x2784508851a808f 0x16e52a8a2d12d2 0x12402381450daa))))) (q (q (q (q (w 0x2d3c02280330a1e 0x258a023c0390096 0x3e9a033ca3d0466 0x317c0c48095081e) (w 0x2061a581cb0d36 0x11c01980670392 0xce69e80450092 0xce01980890091)) (q (w 0x117c4778885059d 0x220c4bd8049039e 0x254436a898712ea 0x193c0258a79008a) (w 0x11404680130066 0x262c0e480390096 0x19a023c0450092 0x29e40238081014a))) (q (q (w 0x4c019864f0096 0x2a6a042c049008a 0x1e447fc8f7b0126 0x5643c987411532) (w 0x39ac429885f10c6 0x19a42dc873b0742 0x214006827b0696 0x16c34d8c5f00aa)) (q (w 0x11c04080670daa 0xcc327804b14f2 0x2d3c0248013008a 0x273a019c0390096) (w 0x1b2c02480458112 0x1f7c18240338066 0x416450f897d0696 0x273451186690daa)))) (q (q (q (w 0xdc0008a05113e 0x29e402480790952 0x4c01986510072 0x33c36581368003) (w 0x194453c837b0002 0x7da000c0130066 0x482c804901c6 0x64f380130066)) (q (w 0x4e26584d907cd 0xf9a019c62d1a39 0xc7434c40398b36 0xccc56b40478cf6) (w 0x18842a340498516 0xb5c78d88428097 0x18dc2b982730cc6 0x2fea02ac2910002))) (q (q (w 0x2a2a02dc28b05ae 0x19e33485c70b16 0x1e631b8a2313e6 0x206465805b1339) (w 0xb5c134865d00b9 0x84446c8a311456 0x234a042c0010c6e 0x22631b88e500ce)) (q (w 0xd1419e80850101 0x293c118892c8103 0x2362458080810b 0x419e805500b6) (w 0x25e4033898a80ab 0x18dc03c808900aa 0x202ac34b0002 0x9cc040406798fa))))))) (q (q (q (q (q (q (w 0xcf403382d700b6 0x8c448940678522 0x122c03340819346 0xa8449f40678002) (w 0x19c46b899b012b 0xd2c4bb8055068a 0x9cc151808480ab 0x288c4c582d70516)) (q (w 0xd2c19e800111ca 0xf3c48d40678522 0x15cc2c6858b13f6 0x21545bd853e810b) (w 0x431b86631086 0x2161478084814b 0x2942c5899512f2 0xcf400080790112))) (q (q (w 0x20b203cc34b068a 0x178c0168525045a 0x36c5dd86a305a2 0x15b4282865f197a) (w 0xd3c19e80010c6e 0xf0c334828f0a1e 0x3a34039848b0aaa 0xcf40428529004e)) (q (w 0x13843fe87f31566 0x18dc57d86691ac2 0x29bc66940898002 0x13843fe87f30112) (w 0x35840c385ab0996 0x3c3c5de8cb515be 0x1c287834f0cd2 0x210c42a884115f6)))) (q (q (q (w 0x18dc19e80850cc6 0x18dc108800d0002 0x2fe44e840898002 0x68c0cc8757122e) (w 0x2962948b6d1efe 0x2fe406d8c071f35 0xf0c05289f50cbe 0x2142aa8529004e)) (q (w 0x68c77e8544814b 0x1ff438d8cd2814f 0xe3c71f40ab9ac2 0x2ac1ca8b0b122e) (w 0xa3c042850f014a 0x122c31b86691ac2 0x61c26589590146 0x19a47878bbd196a))) (q (q (w 0x2bec5598007069e 0x2d7442687911082 0x214331884310aa 0x340008637067a) (w 0xd144688ccb0112 0x1e6000805500f2 0x176477e8c870529 0x21343c88a990346)) (q (w 0x18dc331884316ba 0x125450b40898002 0x214044891f17f2 0x27344cd89f312be) (w 0x1e446b8a05113e 0x1540008345067a 0x15640b834b12ee 0xa7431084570a8d))))) (q (q (q (q (w 0x21643c888071596 0x171c5bd81a910be 0x116c29e866280f3 0x1e443818845053a) (w 0x32fc42f88590c46 0x16c139808c810b 0xa4419e800105ae 0x2872044c34b12ee)) (q (w 0x19842b98ff70462 0x2a2c2e38094811b 0x266c4be828d011a 0xd1419e86370112) (w 0x19a400088d10696 0x2c4042406780ce 0x431b8adf09b6 0x2f2c05340858cd2))) (q (q (w 0x32d448c80898346 0x210c3c88b5d10aa 0x431b8663109a 0x23619e828f03ce) (w 0x23404ac58d1231 0x414781e712b2 0x341a28993067a 0x25dc00086370422)) (q (w 0x79c50f408d8696 0xa3c33085851fee 0xa746318294814b 0x247c0d186e5014e) (w 0x1e445ae8a1f03ce 0x2a2c42688430b72 0xa3c33480a50cc6 0x266c4be8a2312be)))) (q (q (q (w 0x18dc046889f139a 0x23441a58345067a 0x156033800100aa 0xa4416b82730545) (w 0x3f541ec40678002 0x36c28483bf038e 0x15602a8816811b 0xdec04581ff11ad)) (q (w 0x29600086370d36 0xf440c405580aa 0x19c1398080807b 0xcf4148828b05ae) (w 0x2345264081868a 0x30e36785528157 0x202ac0a500aa 0x15445040c78942))) (q (q (w 0x431b89da80ab 0x416b82c88193 0x13e42b98b14819f 0x2bec42286a70cc6) (w 0x122c250885310b2 0x25b43348adf01ab 0x3860008637019e 0x431b858d0a29)) (q (w 0x24b413181e681cb 0x28544f488bb01ca 0x12840428a01117a 0x18dc108828f01c2) (w 0x3546e140e18002 0x33c4b689530cd2 0x325a06ac0010c6e 0x4e449680e785c2)))))) (q (q (q (q (q (w 0x28040aa848b01ca 0x306450a89e91176 0x264c05880850942 0x21600080e101aa) (w 0x184c224840909ed 0x13e411c8ce708fe 0x1a9435383810bc6 0x2a6432f80db0862)) (q (w 0x217c51489f915f6 0x55424584a110a6 0x291c3348abd15be 0x1540528113010a) (w 0x234400086370422 0x84416b803c810b 0x9cc03380010c6e 0xf604288d105ae))) (q (q (w 0x256202ec26300b9 0x2345dd403d807a 0x246c49083bf0862 0x2bbc02e408d924e) (w 0x122c5f4808d05c2 0x198c2b9858d0b16 0x16340448cb480bb 0x23600680898002)) (q (w 0x35612d878102d5 0xe0c10f807f1ac6 0x19a403c86a50702 0x3860008637000e) (w 0x2d7442a808d001a 0x210c57d8a990f22 0xf402e8841109a 0x294287869b06f6)))) (q (q (q (w 0x431b821100aa 0x10201ec08511a2 0x176487887905ae 0x10c5a284791719) (w 0x1044ad8b1512c2 0x2fa402e82e115de 0x15cc2c6858b0916 0x322020c66310ea)) (q (w 0x2bec2f8896d10fe 0xb5c1ab408d9082 0x1a6c1bd8041011a 0x431b8211014a) (w 0x2d5465e840c8083 0x246c490826d077e 0x39643c8927121a 0x2bbc0f5858b138d))) (q (q (w 0x1e4072410785c2 0x122c5f48107125a 0x21d42b9858d0b16 0x1e631b869b0cc6) (w 0x2262d380891351 0x1a92072c21f1625 0x22ec4d486751356 0x17c41c0808901c2)) (q (w 0x2a643c88b5d10aa 0x2104426884315f6 0xdec01e804100f2 0x84402a80a50a1e) (w 0x21446880010c6e 0x3ba40738924807b 0x27e406d850d1482 0x32424584a11452))))) (q (q (q (q (w 0x291c456890302f2 0x21401e88ab141a 0x402a80a511a2 0x15d41048b6c807b) (w 0x1e664d80008083 0x292042c0b10539 0xf601e80898186 0x198c2b98227015d)) (q (w 0x18dc56f89db10a6 0x2be3348001000e 0x34061c66915bd 0x1634331884310aa) (w 0x3aaa070c0010c6e 0x18dc6de838307c6 0x39e7bd80010be2 0x18dc1e883911a31))) (q (q (w 0x53c1c341078002 0x1bcc6e085310ea6 0x2a6400385010a06 0x210457d85f1109a) (w 0x339c80787188213 0x36e43e784c51c02 0x16cc29585ef0d0e 0x2d7421e85030212)) (q (w 0x1a944218855030e 0x271c63584f90cd2 0x17c47bd8107018e 0x2bec4268a991566) (w 0x163433188410f26 0x207c28780010c6e 0x31ac27c8819161e 0x3dec08380c7138e)))) (q (q (q (w 0x1e4c57d8ab30be2 0x18dc2c686631082 0x122c4e841098002 0x271c08489dd161e) (w 0x41c63584f9018e 0x2bec2f887931ef6 0x163433188411566 0x25dc00680010c6e)) (q (w 0x431b821101c2 0x426245800081c3 0x292c2ea8b0f1459 0x1a9c27c86cf0212) (w 0x21040638afb000e 0x431b858d0cc6 0x7441c78544818f 0x55c06683870016))) (q (q (w 0x17cc41288230df6 0xacc6dc81b30362 0x187c30d8671056a 0x17c44218b5d000e) (w 0x213454c8fc915f6 0x198c42087931ef6 0x31c00086370b1a 0xf742e7868c8017)) (q (w 0x1fd440d85050c92 0x5040d9871d00c6 0x19cc15a82b31b72 0x1aa430f861b0ce2) (w 0x3dec083800b0d4a 0x143c6808fc912ee 0x2a645598793000e 0x17c44218b5d109a))))))))) (q (q (q (q (q (q (q (q (w 0x1634331884115f6 0x38434280010c6e 0x39c4bb400b814a 0x1e4c57d8a990016) (w 0x16343318841109a 0x431b80a50a1e 0x31e01e89768017 0x10450080d91dad)) (q (w 0x2b62020c2ed117a 0x14141d3843d1c02 0x17cc1f2852b1772 0x143c31b86a70082) (w 0x1502020c9e915f6 0x186c72983a50b92 0x33402086a4819b 0x18c38c87f51046))) (q (q (w 0x25b411d81570e3a 0xe145e883810706 0x2d744268a99000e 0x2bec2f887931ef6) (w 0x215406189e91082 0x431b86631086 0x55c8508a7e8083 0x18dc1c0838302be)) (q (w 0x10400085f11ef6 0x2a6442a80c3125a 0x2134421879315f6 0x1c31b86631082) (w 0xf8428240418002 0x31ac38e80af0fea 0x1e4c57d8f7b0be2 0x18dc061848b10a6)))) (q (q (q (w 0x3c2c51840638002 0x293c500848b0086 0x30c066c92d015f 0x36600087a910aa) (w 0x18c429821f19fd 0x431b86690186 0xe0c0af8157019a 0x364000850f0702)) (q (w 0x402085730b16 0x1a9407283808083 0x2a647bd85f118d6 0x2104426879315f6) (w 0x18e33480010c6e 0x2bec7bd85f10825 0x2dec11d88530f26 0xe041c1807f0c6e))) (q (q (w 0x87c06a40cd8002 0x35603f86a51ac6 0x6f40b581330561 0x1dfc3c1875d0eaa) (w 0x1d3a06cc07f04b6 0x35ac0b580d30e56 0xa1414380d900c2 0x2ef422685370f9e)) (q (w 0x21943cd8855196a 0x1fc06680d510da 0x19a400383810706 0x18c24586630ae6) (w 0x271a030c0010c6e 0x32d427c84c519ce 0x1ea457d885518d6 0x162c0bc80610f4e))))) (q (q (q (q (w 0x143c031866310ea 0x108a030c0010c6e 0x25b41f182ed2152 0x21045e8879315f6) (w 0x242c45d89e9142a 0x33600086370706 0x198c2b9858b015d 0x213454c80cc815f)) (q (w 0x143c030892d015e 0x10400086370422 0x431b80a50422 0x15401e800b11a2) (w 0x1b3c052400b818e 0x2e40b85530016 0x133c2e281571655 0x2a2c78783831b7a))) (q (q (w 0x3f2442188550cd2 0x1634331884d1532 0x228201ec0010c6e 0x14ec5de400b8016) (w 0xa740d38c6c8083 0x2ef465a85cb08aa 0x65c14a405590aa 0x152030c6ef107e)) (q (w 0x2be42688430f22 0x18405981a70539 0x2ce4328d6280c3 0x42a202aca8100a9) (w 0x2c4a063c3831ac6 0x1a947a98557155e 0x19a4000863718d6 0x13dc3fa843e819b)))) (q (q (q (w 0x234406880a481a7 0xec400086370422 0x17e441640d18016 0x76c01580d7035e) (w 0x33042518073189a 0x1d945f48a2b1f2e 0x2bc02a8ee90f52 0x29428788a313a2)) (q (w 0x122c1a6834f11a2 0x3560cd82450002 0x1d947cb84a31899 0x35e0cd82450f52) (w 0x2a0442a8a770539 0x35406d865f01ae 0x143c14789190336 0x84406888d1014a))) (q (q (w 0x41a6834f0c6e 0x128c1ef8b5481ab 0x1d947748f97130a 0x15405782450f52) (w 0x220c4ba891112fe 0x29428780d51e2a 0xd3c1a5820301a2 0x356000848b069a)) (q (w 0x69c569815f1fe5 0x2a643c8829d0336 0x2c442f827f0502 0xd3c33480c3197e) (w 0x211477440d9869a 0x28242868867141e 0x226c6b0891d12f6 0x36406a40e18c6e)))))) (q (q (q (q (q (w 0x19a41a5848b01c2 0x35600088d101a2 0x34448c806712b1 0xd2c46887e111a2) (w 0x3ba4286896681b3 0x243c440896101cb 0x21144bb8001019e 0x35406c80c310b2)) (q (w 0x446880d10916 0x42e406b40cf8696 0x3ba44ce8be901b6 0x18ac057848b00aa) (w 0x221c4c8899712a6 0x33c6a280811226 0x143c1a2834f069a 0x2344052800101a2))) (q (q (w 0x1ea443280c68103 0x18dc43b891700aa 0x42c202ac6690002 0x340407987a908aa) (w 0x17602e8000815f 0x2584440884501c9 0x17468080670f56 0x424586370422)) (q (w 0x23a43f3890e80bb 0x13140bc8ce6818f 0x31ac65a887509f2 0x1e9c3d48afb10aa) (w 0x18dc06380cf9a02 0x102406940c78002 0x21dc67386130e3a 0x13e42f1821f0472)))) (q (q (q (w 0x31ac35283811a02 0x57c57d8a990be2 0x55c429885f02aa 0x18dc08980c3157a) (w 0x10c4334850f0002 0x2bc48e805481a7 0x42a471780b280ab 0x431b83810706)) (q (w 0x33411340af8cd2 0x198c05787a715f6 0x244448980c90506 0x18dc003891d10ee) (w 0x17406786690002 0x122c0698055018e 0x2344052850f0102 0x431b821101a2))) (q (q (w 0x1a8c27c8d0880ab 0x16042b0405d8b36 0xf9c1c8839513ba 0x325416881af00ba) (w 0x14d414780db0cbe 0x207c4bb86371ac2 0xcf433480070002 0x2065598afb0696)) (q (w 0x202057cee91031 0x2ef465a84cb09b2 0x206420884310aa 0x2d54016850d12ed) (w 0x440f8081015e 0x4c65a40818696 0x210c57d885500ba 0x268c7748bdb1082))))) (q (q (q (q (w 0x197c168802d0a1a 0x26444ce90b901b6 0x38448c80811a8a 0x34400385350916) (w 0x2c00086370cd2 0xd1419e805511a2 0x2b1c48640138696 0x13e4741878680bb)) (q (w 0x131422a8ce7157e 0x2ef2040c0010c6e 0x215444786a50072 0x210442184b115f6) (w 0x2c29a80a50a1e 0x19a40008637000e 0x349201cc4d90996 0x42c2055c0af0156))) (q (q (w 0x38405588430072 0x154218866901a2 0x234410880130916 0x2ae00080a50c6e) (w 0x2b6c22083930841 0x431b82ab04f6 0x2ac40f40b38cd2 0x34448c80b30916)) (q (w 0xb428640c78002 0x26744b881011346 0x21d477481790102 0x234424583c70072) (w 0x6b201cc001014a 0x220c4518ee90a1a 0x2a64422801f00be 0x217c42c835115f6)))) (q (q (q (w 0x31c01c8cb510a6 0x143c48c80b301c2 0x122c02a866901a2 0x18dc46882110026) (w 0x2ba01cc001014a 0x2ac15580631a4a 0x4c245850f194e 0x34402a805d014a)) (q (w 0x2c00086370422 0x25fc033896080bf 0x220404680e48103 0x204614800100ce) (w 0x18dc108800b11a2 0x34944d140678002 0x1e6c1c081d71f86 0x206155886d1532))) (q (q (w 0x1a942f18c9319bd 0x198c7748ca70102 0x17402f806700c6 0x19a4068850f0072) (w 0x4c24580550016 0x405286370422 0x3ba464989468073 0x184c2ed890d1282)) (q (w 0x1a941c085e30472 0x216457d8a99108a 0xe4061885310be 0x10c402a80130916) (w 0x18dc108800b014a 0x1e433480d10002 0xe60448013801a 0x2caa02ac4a50001))))))) (q (q (q (q (q (q (w 0x19b4743405d92ae 0x18e26c904480bf 0x19e26c85cb0d21 0x206203cc31b10e9) (w 0x172040c28b0462 0x2a4a02ecd7912ba 0x1afc4f3408980be 0x1544f7908b094a)) (q (w 0x16240cf81dc80ab 0x29619f898a811b 0x21e2055c27b12ed 0x2be1458f5b05aa) (w 0x25c2059c57d134d 0x37da061c27b04fa 0x1e4c54b40c78b72 0x3360d58ef48193))) (q (q (w 0x1992067c0551141 0x3464f382e30cb2 0x2afa069c64d0cc9 0x35d206acb791582) (w 0x35e19f8c5b1576 0x156206cc4931475 0x38c067869b0c9a 0x6d423240e193ce)) (q (w 0x1945ab40e588ce 0x112073c3990052 0x3844f380458d7e 0x38648c80d181a2) (w 0x22a079c1a303c5 0x2702080c17f0c22 0xdcc1b08a5d0002 0x8641038a7e820f)))) (q (q (q (w 0x2a6418081310702 0x2a2c420884d0f3a 0x210a084c66f0cc6 0x198c420884d2096) (w 0x364471410d8cde 0x20e206cc891145e 0x19f483f83ef072e 0xa2c32c84e509da)) (q (w 0x31944f14125817a 0x205c2b98818825f 0x347416c8f5a826f 0x18b432c828b13ce) (w 0xb5c06c413d824a 0x111409e866100e2 0xca038c4e9024a 0x2f423486590516))) (q (q (w 0x4bc40c403380e2 0x21143448ee90b82 0x19bc3d487ab10aa 0x24e44c9833d1a02) (w 0x22f40578cdb111a 0xa2c34d8033005e 0x36b42468faf0cb2 0xa9402482d913ce)) (q (w 0x36da019c0bd0516 0xac07d4049867e 0x2be2e38be680e3 0x2b5206cc58f1bc1) (w 0x1e4c2f3857d036e 0x34142b140fb9566 0x15f455980fb0bba 0x3dba07dc5e7036e))))) (q (q (q (q (w 0x6bc1db833d09f2 0x3c9c6108d1b1aa6 0x232092cab315f6 0x139c231408d8492) (w 0x21140758662825f 0x762075c589100e 0x4f614d88070c42 0x239a0a0c5850cc5)) (q (w 0x5160008a2500aa 0x1e44403804b0529 0x171c5bd885f10b2 0x5262b98b948097) (w 0xe220a7c5851f9d 0x55c745415982c2 0x58e26783810706 0x1e1c42980410529))) (q (q (w 0x2ef42ff83fa8083 0x215463586a50702 0x21344218afb1532 0x19a400086371082) (w 0x5ae3dc87d682cb 0x60e33585b30d0d 0x2ad20c2c5c10d21 0x11147af418785e2)) (q (w 0x62e18d88f28313 0x64617280db0c05 0x30120cbc25503c1 0x19120cecbf50c62) (w 0x69e7fc8a570c42 0x172410783f90a91 0x6c61f781b8835b 0x27ba0dac3311271)))) (q (q (q (w 0x18ec4b041b98d72 0x3a2c63a41bb806e 0x3a24267903d1656 0x6f41a48162837b) (w 0x3c5a0b1c2af207a 0x6f65cf886510aa 0x16a0e0c4d70309 0x130c0a641c786d2)) (q (w 0x19c02f87ca829b 0x2847e0405f9dca 0x66433187571086 0x133c01b853b0356) (w 0x1a442e3868b0cd6 0x226051808880cf 0x1a3a0e4ca870d21 0x2f420e8cb5d10aa))) (q (q (w 0x12d43e741d38696 0x2d740cf80ae83ab 0x89425141e190aa 0xe040ee81e3026a) (w 0x1a2209ac76b1532 0xe20f3c68b0972 0x16e40d341eb80aa 0x75c78280ec83db)) (q (w 0xc04098821b00fe 0x1e8482b83830566 0xa0c31e8a990f36 0x45c18640ed867e) (w 0x2a2c3458099096e 0xad418181310706 0x1e7454c80ed10aa 0x210442688430f26)))))) (q (q (q (q (q (w 0x19bc19f82830c7a 0x45e2e38a8a8133 0x404a081c1030605 0x19d459641318862) (w 0x43e1ad810e83af 0x1a1a0fac5c117fd 0x58a0fbc66d098e 0x210c42a884d1532)) (q (w 0x2104020866282c7 0x17047514041806e 0x7fe129815883f3 0xd0c1a08cad16f1) (w 0x81e2688b788403 0x82621482550c1d 0x8461b0828f0611 0x2b2c0d485bd19d1))) (q (q (w 0x210c3c8821596ba 0x13745494217909a 0x2b405080670332 0x3c3c2678a9b185a) (w 0x12e0d4804a80cf 0x17d210cc5b91515 0xdc5c5411d823a 0x22fc27c8c6a8437)) (q (w 0x194c24888b8843f 0x221432f88a5139e 0x383401c88a0844f 0x198c426815310ea) (w 0x26bc44088790b02 0x21c416e82d705c2 0x22fc449889b003e 0x18d4015802d0dbe)))) (q (q (q (w 0x194c45c865d1032 0x266411384991fb2 0x22e4035806500da 0x221432f88a50ca6) (w 0x7ae0f588a08073 0x226409b8b411915 0x1eac42284950cc6 0xac07e81550706)) (q (w 0x89e45c802f0052 0x22e445281eb1392 0x8c624889ce845b 0x18d445f822d135d) (w 0xe419e8361057e 0x1b7c32e86530cbe 0x1ac032806d1332 0xe6442802b005a))) (q (q (w 0x3224116cb451169 0xbc014866319b2 0x2e6a119c8790c6e 0x21340a9887502f2) (w 0x7ac44088790466 0x7c0458e0505c2 0x417401488931136 0xd844d780010c6e)) (q (w 0x1b7c45f828f05a2 0x44e4802b005a 0xa3c1688361135e 0xac01686df117e) (w 0xbc0158b1a846b 0x8d44d781eb046f 0x22fc01c82d106c2 0xac4cc828f0dbe))))) (q (q (q (q (w 0x1b40358065005a 0x37e444e4039910a 0x26bc1bc8055140e 0x234416c82d31172) (w 0x3e4c70282d11eb6 0x194017802d0056 0xbfc442806d00d6 0x87c24242358072)) (q (w 0xb1c318833d06d2 0x129445c82df059a 0xac6c0878715f6 0xdc442802f005a) (w 0x228401c82351102 0x42e4166421f846e 0xac10f887105ba 0x2eea10fc885005a))) (q (q (w 0x22e424e88a90a0e 0x21c4009819d13de 0x228410f89af00aa 0x2214017802d046e) (w 0xb8443c4013917a 0x22c466888b4833b 0xbc0168ee918ee 0x13145cb421f806e)) (q (w 0x169c345809d115a 0x210c3c88855157e 0x125444c821f109a 0x15ac113421f8cde) (w 0x21e417082c7067a 0x198401b802f043e 0x3814440848b140e 0xe401688850056)))) (q (q (q (w 0x1ac45e8013114a 0x7ca10fc06500da 0x383c43c8875007a 0x2bbc1a282d105c2) (w 0x281c10f88bf06f2 0x224c44d801f0916 0xbfc036806b00ca 0xe41bd8013114a)) (q (w 0xac7028881117a 0x2294118802d110a 0x3d455f403d8026 0xac54c87910706) (w 0x2e4450340f58052 0xac62d820710ea 0x1b403580650052 0x7cc07a885e83e7))) (q (q (w 0xb1c19e86bf139e 0x445c89ef05ca 0xac7028881007a 0x22f401c8885005a) (w 0x435f89ee807b 0x234424988a90cc2 0x3d601e8013114a 0x3d40f9c9c91171)) (q (w 0x7ca01ec013007a 0x3d644282dd05be 0x124407e81811151 0x27240f9c0290056) (w 0x2342113c8a5043f 0x6f443a8b910926 0xcf401486d9139e 0xb41638369117e)))))))) (q (q (q (w 0x6f644688850056 0x228424386d91151 0x3d411388b9037a 0xf44468013114a) (w 0x41ec45c4013917a 0x143c44e803d8026 0x380c24888a481eb 0xf4442802f01ea)) (q (w 0x22a201ec03d1f62 0xf6009803d0372 0x21e443a81531099 0x22c1708ba30466) (w 0x7c0158b1b1392 0x18dc01788931136 0x26bc000869b15de 0x18c4145888103d6))) (q (q (w 0xf434d837905a2 0x1ac016802b135e 0xe417f888500da 0x129445c403d8026) (w 0x3d616e82df11a2 0x21d20a9c17710e9 0x1b3445c4177865a 0x18c481988a50916)) (w 0xac45080f5059a 0xf40098885005a 0x1eb 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523808833),(3,69826572361793),(5,1026937271796375576),(6,2064508),(9,138554974986294),(19,13208400238713586335751),(25,1148535015250239645),(27,974901),(28,9060171830),(29,9740205143287027277828),(30,135252816224310),(32,124524045456318007874068530),(34,140204444401689),(35,1139540462862295221),(36,11437445232199628939305),(37,4686036000205548462125),(41,25994783057009696403808272),(42,5704785945),(45,968378385771700377),(46,3456863261245388522103767670001652303042691088),(47,119697676230340995455664173),(48,983017481616946023962465419270),(49,1711436585461522509),(51,4237560836368506848867590139910073206297567238),(56,101165338624135),(58,23576857594766550171230217),(60,103916399665180),(64,855784546662424678),(66,1387155418031357981),(67,7932928714643803938964),(68,4237560836368202573109454476705966270445568004),(69,1144037463540572278),(70,10920981453922304860198),(72,794791661212995920788770365481),(73,29233489522750069109102477161628479718023365828614),(74,92367097765989),(76,62642404902176936962846449503849340934),(81,169330495365139),(82,9297978736455878959163),(83,107598862526197725407911977),(85,12214247475),(87,114861087508177387602157604),(89,13134590743870720811049),(97,102266795630643),(99,37783101282031964330000416),(100,15237690713303169818674),(102,119989614136321549866778630),(103,14227611673),(104,1148510821765619737),(105,16711614590),(106,563000534916046868),(107,4612122903329330618397),(108,107599010086637867270250537),(110,968380035307593881),(111,8377244297794979301006968348926005),(112,1148483880039546905),(114,8634107667922820505748),(115,131956429365383),(117,15532703507747539623977),(118,71946940025443444698024296789525848070),(121,89464348029142593159110664),(122,135254158401590),(125,1022603456898532874992392527913),(128,76773209737630265895862390),(129,94905178124557991190716445),(131,9298019303495060914296),(132,11419330897364078639354031316719398479702565978118),(134,11419330897364244792853507755897116376601117212678),(135,124826276879692066642583593),(139,37783433413511579918180397),(142,10884146518071693852718),(146,68626385287528614482079476867614433381),(149,1013427028240867462),(150,8117414157133011845148),(151,1139534415078768836),(152,8892362091552025682118),(154,589386341418315082868417090421604925800472),(155,126459139006569),(156,9297983254902872915992),(157,25942680003083386629978382538154258800297690316804),(158,8539657048357692398457028274847764),(160,1693419988264558693),(162,1144030863786180673),(163,74355727132375418508853392),(164,4464643547225368592420),(165,76473708499928707739582492),(166,14966800539),(167,107599010176718108034105380),(169,106113677860892),(172,1441205211434975261),(177,7646777939741533488358924616966150),(178,113945944534679554886213694),(180,900818889641467956),(181,2761029),(182,269896318663066720822047588356),(187,139101174472732),(193,1711436585059000412),(194,1711436585461579821),(195,1121513417351774361),(196,532378597653407252362233159778),(197,7084401007450525270044),(199,8449568162993812078744),(200,9408960992109137420441),(203,89464680084040121072099336),(206,833266546646245416),(211,4612172464368526991396),(214,881503981245039526144649830436),(216,1053963273715228876),(218,139100905971756),(220,16980385918),(221,117659824758903),(223,10847144912193109418018),(224,14020088508101597437981),(226,4612235514213554298921),(227,9408807857626910466201),(228,207266331328604),(229,1135024762163830809),(230,1135043453861503061),(232,126035128867289459990429732),(233,7646782893012847904398310682042374),(234,126035018231857714935062578),(235,14093884494344268242999),(236,107598567396306946577735716),(240,15385147564608570368041),(243,1010273924621969205002758537261),(244,99516071190556),(245,14228119617),(246,4612194982366663843876),(249,7121271958905023307863),(250,111225787599528249327460393),(251,1711436585126076507),(252,37783101295542764218720297),(255,11806425167262682259485),(256,517249969057436205706030699464956550709254),(259,1711436584387780667),(260,111225344855152483302187025),(264,9224241334949502181546),(266,126041880398138435822854189),(267,13909353995516277858349),(268,37783433413511580522184805),(269,544992733073653780),(271,7896075759439901040727),(278,8301940165555178758256),(279,126455314186407),(286,111225344864159682825412653),(288,911213333594110427042786172969),(291,90673421170501635002310673),(302,58337570702943275355152518),(303,1085464828586475654),(304,869292046204256390),(314,75264044941181911750221977),(329,1441187617638162449),(339,990909028627816596),(343,1441214007528054831),(353,309521886228262389717431394345),(355,855785096552431766),(387,855787295844155546),(391,963856087063429145),(404,139101174423733),(426,38388006895661207014055961),(431,2555776747748960717202868393869318),(433,106115691405438),(434,869299743725060230),(440,846777897163399252),(446,37726371512884956802973384372658518878577282498566),(454,67),(459,1613958),(460,199),(461,1728646),(463,2150185509078721673959301611405318),(468,11953868503918762827780),(473,125357748953229),(477,179226167279687),(480,14362935495),(481,15436677319),(482,15436792007),(500,1679494),(501,1794182),(502,1925254),(505,68916630976858103976460425),(511,8412674674295697744020),(512,121509793833158),(517,237708969987889299084955287558),(523,1144037465621479582),(533,12396644407632368042000),(538,72845197015620544632070284),(539,1080987069898653896),(540,123315045777652445849600045),(541,16711614566),(545,14647120165776485146642),(558,532369833900643925107808567430),(560,1121514519011049622),(569,1022576860456646808565098930229),(571,119997251088368065889673222),(574,122060220711062),(607,1108007019066613958),(615,208915598630941),(651,943348697831747054072993980513),(662,13134568226422339739683),(685,13208400242012188368963),(705,89464311009554755215458312),(721,106115020071065),(722,1076490617700843655),(723,1387164214527172649),(724,89464975272481545563455496),(726,119687825596956837415600194),(730,13134563722822712401961),(747,869294245496037524),(752,14647093138680357363716),(762,13503584176538450182190),(765,120960709206150),(776,869290396399902854),(786,4686035998006323896349),(800,117110136283164),(806,16712130686),(828,16980598910),(838,1603340847951945795),(854,107598567364772951415431204),(856,77078208586985036366405785),(883,207996898847158477818741964804),(884,14352044320389790793794),(885,14499438098204019703812),(890,14610172612439680614406),(891,1876102),(893,15089787958356128956422),(895,37782510914150816641482772),(896,3481897),(898,3547417),(902,3252489),(904,3219725),(906,3350797),(907,14351918195407746891782),(908,14462598659850004201478),(914,128452869835063674763231274),(915,1703885825068828578298268649308164),(916,3350805),(918,71946757434231248684068749769456197638),(921,34155881083312061513310249),(925,1711436586065731685),(932,3416349),(933,3514653),(934,3547421),(940,139103053717600),(947,3449129),(948,10921229162901490114567),(949,3547433),(950,3219755),(951,38387896287255459245973545),(954,3416365),(956,3481901),(957,3547437),(958,1582186420220897410657437207363590),(962,3350833),(964,2398315446753187594260),(968,3547445),(969,3383607),(972,116558434082913),(974,3383611),(977,9224241334949502181530),(978,7),(984,4464643547772708323360),(985,3219781),(988,3252549),(989,3318085),(990,140201826934967),(992,3252551),(995,2292174757820739162940198795452420),(997,14610298737421724516418),(999,15385134061506068627506),(1000,15053020595190753755202),(1019,79),(1021,3514721),(1022,14499618272979467206722),(1024,3481969),(1026,3088741),(1027,3449189),(1035,1867876),(1036,1884262),(1039,1753174),(1046,95668115996806),(1050,544994935452770340),(1053,119697676230353639839383581),(1054,8855464068462991482920),(1055,14647012061241271173124),(1058,3449209),(1059,8191322758109069492358),(1063,109961364316257),(1064,7859258839086237188248),(1066,3416445),(1077,1116992769656266806),(1082,1277980),(1086,1391679362986172466),(1098,10201538657),(1102,15033630841),(1104,1736788),(1128,1245208),(1147,12986944727088527310875),(1164,1376296),(1180,1409068),(1196,1474612),(1211,1490998),(1225,1523770),(1228,837765198806908986),(1239,1572928),(1243,1139536612960370788),(1246,4685765761137155350569),(1251,1638472),(1252,14362542201),(1255,1835104),(1257,58337681405925716353351833),(1259,88521223381088),(1265,1966192),(1267,2031736),(1271,2080894),(1283,954858789118541908),(1325,1116961984874414176),(1330,1135024762164027489),(1334,117657945710689),(1336,963880279541030998),(1337,108203030288100962167349295),(1342,1121502422235496621),(1344,3416373),(1345,3088693),(1348,209465086230632),(1349,4612235524110300315752),(1350,208915598770235),(1351,3449141),(1353,2150158270771006118228631549427716),(1356,3547457),(1357,169328482099220),(1358,3481957),(1361,4612140932570844381229),(1362,31434469602905265302405128),(1363,3088705),(1364,207262304419872),(1366,1135017065582633057),(1368,1117010363385913429),(1369,3383655),(1371,117110270763161),(1373,3121473),(1375,169328750534676),(1376,3121461),(1377,1387164214124494889),(1380,13134644787066249257001),(1381,1387164214124494893),(1383,51177326554227825285614408649511403526),(1384,846776247090618516),(1388,15237560108916392214578),(1392,963880279540932680),(1395,1085491218744918212),(1397,38388006913682203868504096),(1398,1108007568553975958),(1400,945856013413159092984067604598),(1401,11806425149668885504025),(1404,229263543345244),(1405,3383679),(1407,435579043897361967706576557386363226660870),(1408,828761848849604761),(1409,16711868600),(1410,116010826244244),(1411,990909028359381140),(1412,9335011874132884627609),(1414,279807698323495990643430916169),(1418,549700692440473184699245199412),(1419,127244054745455832122859556),(1421,1108003720128938134),(1423,14093884494344469831742),(1424,2398315445104255696916),(1425,1139534415213011092),(1426,1013427028241064093),(1428,136901480063124),(1429,2150158270771006118235229424582662),(1432,10957897434779428896790),(1434,1396185707433091094),(1435,7859141737247776358536),(1436,833265447134036008),(1437,1013416031379726471),(1438,959370087072440473),(1440,8449568162993812086937),(1442,1085491218744918152),(1448,2629941),(1450,127008023060646),(1451,8855446072211323093128),(1453,1582191373794443236556237485244420),(1454,3416421),(1455,4685981958111746170921),(1456,2576128492272046993798200480104454),(1457,206716307046455),(1461,13489995910),(1463,1387138925356941332),(1469,1711437685778587693),(1470,1040449725517078678),(1471,959366238378991769),(1474,1085468676877262984),(1479,8892159402078050238600),(1481,110512261243014),(1483,1031445275242733716),(1484,6085460710890110692861538700902412),(1488,120960709206164),(1492,93696104699460626340290579),(1493,11437553318590417379366),(1494,111225861386506744800010320),(1497,208915598639155),(1498,16711606453),(1504,107599010140683813456879657),(1505,169328750534692),(1508,206716709838952),(1510,905329639786094745),(1511,1085478024068276377),(1516,69822587350213885338714246),(1518,1387155418031357977),(1519,544992733207896100),(1520,886400735498763035597200678959),(1521,89464311135655545251635236),(1522,208915598770275),(1525,1396180759362289671),(1527,4612172442925231693872),(1528,11437445230550093021225),(1531,1387141124380270633),(1533,7932955736791659724953),(1534,1441214007527940128),(1535,111225344855152482161369129),(1536,136905707823257),(1537,954868680628895769),(1538,968389381894627481),(1540,11363649243207575085076),(1542,1441187619047448601),(1546,500914421643819637894367853433639535886352),(1547,11843273600171703156777),(1551,7859182273494592667801),(1552,13208440776058035019846),(1554,37783101313563760603562032),(1555,900825486711332928),(1558,169328482099236),(1564,959374485118951572),(1566,959374485387387028),(1567,7859258841836291260553),(1570,135804451725508),(1571,11437512780696078565398),(1573,4169428086949006385193),(1576,102816485318804),(1578,26296534932601183614009369),(1579,869298094323605652),(1580,1711436586065600541),(1581,1711436584387567645),(1589,14093884498194169839678),(1593,9335083949321189236937),(1595,1693419988264558633),(1597,900825486711234624),(1599,62870636635070971071570060),(1601,7932928714642595979400),(1602,963875881494421568),(1604,900812293511520361),(1606,900812292571701288),(1607,1387138925357015081),(1615,117659958976631),(1616,1441214007527841809),(1617,11437445230550093045801),(1620,7464535870465914864165530463174736),(1623,1693419988264460329),(1625,421969742677092898114105378711087295365124),(1626,208915733127260),(1628,208922041376893),(1634,828755249295925287),(1638,8892235968219786322073),(1642,4686036011203349512284),(1643,7416419872882147139732),(1648,7932955736791659724959),(1650,1108003719927611487),(1662,16980582464),(1664,1441187619047579689),(1671,89464347758918368374235141),(1675,1582191373794258791636246970105860),(1676,13208332683067693391913),(1677,14093884496544566927422),(1678,137455463710854),(1692,107598382910851810972770345),(1693,14093884482798926438459),(1698,837769594772398143),(1701,954873080286290004),(1704,13134590746069945851940),(1705,14093884496544566927454),(1719,16980123774),(1722,1441205211435089949),(1724,1396215947962236935),(1725,102816686710828),(1726,118479416146543790589607942),(1727,819754096349077556),(1729,101167216934956),(1731,206716307046499),(1733,1441214007528112169),(1754,16174817376),(1761,1711436583582261277),(1762,10920972448372451778596),(1765,17114734688),(1768,9187307294608186843160),(1777,169882935853115),(1778,209460522270756),(1780,37783433377478385121165392),(1781,4612235519711247114276),(1782,37783433336941040000933929),(1783,89464348038150891925479432),(1784,37783433377478385121165360),(1786,7121294495048188510236),(1787,4612172457769041264672),(1789,1148541614467752134),(1790,959369537115234457),(1791,4464548956787638927369),(1793,968391031162069145),(1795,8412706207741372891336),(1796,2941239),(1800,38387305919409498479984711),(1803,11363649242107861958661),(1811,1441205211435032607),(1812,1135009372893569078),(1825,1387164214258737193),(1826,111225344864159682825420845),(1829,111225344864155832655675433),(1830,14093884494345342271579),(1834,4259615215139179625607818890244983145778774022),(1835,120960709206212),(1838,1582216129874555527191914881269764),(1841,4686036006804967432240),(1843,9076766473646994014360),(1844,959374485118951577),(1845,4686036004053637849120),(1847,136905707937945),(1853,1031445275377049801),(1863,89464680070535919931039782),(1864,1947304455407727419391091312623622),(1865,63144577091456966753701091441725644806),(1866,940942028867007175288410570820),(1867,107605761626497342771732516),(1874,13134635782615975370820),(1876,1441205211434917905),(1878,435579043897361967706576557386363226685446),(1879,1393950400484699764411160911033982307113762822),(1885,208915598680155),(1887,119686534126683053747314694),(1889,7971754532725210308949869229817860),(1895,9187446938089251324056),(1898,562187348275498763073344709732034985476134),(1904,4686036006804967432228),(1905,1441205211434975257),(1906,208915598762029),(1908,206716307038249),(1909,8523364153085176242329),(1910,13577312604388730216457),(1912,127008023036070),(1913,107598382910851808959569961),(1915,107605761608481292780216356),(1918,544991086893244457),(1919,14362288225),(1920,1148541614467727558),(1926,572025880273846376),(1927,208915598762085),(1928,11363649242107258019859),(1929,959366238379024541),(1931,1711437685778554909),(1935,103915996815404),(1937,136905708019895),(1941,13134590746619634556964),(1942,65139919988403118505392991128179048454),(1943,13134644792563942072356),(1945,120960574963846),(1953,17114800224),(1956,75263454514756167123238956),(1959,16711688318),(1961,14093884496543895527471),(1966,196271215050844),(1967,527425930801901020290755633250),(1971,103366240927802),(1972,103366442524730),(1974,13134590743870720876589),(1980,1121502422638190758),(1986,1031441426750709908),(1988,123616244075262640916799494),(1990,99516339626008),(1991,99516339626068),(1993,12148170806),(1995,1441187617906696224),(1999,1711436585126076493),(2000,1711436584656314445),(2008,14228070497),(2015,846779546632364180),(2016,1878069770264682516),(2017,1396185707433091110),(2025,1080990369708310633),(2026,905319193217540233),(2028,104465954168967),(2038,1116985073074872360),(2043,9150611997834485768276),(2047,93696104951668803683893295),(2051,37782916796572980434305056),(2052,4464621029227231617069),(2060,139100905971740),(2061,89464348029142592689324040),(2065,1582206226354241226135316910358532),(2067,11806353092076055748637),(2068,846777347407552660),(2069,117108257234972),(2070,100617461899412),(2077,119857371897885),(2078,1711436585461456925),(2084,1693419987928916023),(2091,1441187618846335024),(2095,1441221704109482016),(2098,139103053717532),(2101,5071211536932491250450796998221992),(2102,8154280603887161753628),(2106,7221164292125854213384987365621828),(2109,16980582526),(2114,1135017065582436377),(2115,1121505171081592934),(2116,16845856894),(2126,120960574455942),(2135,136904701288601),(2145,13422567509),(2146,14362091605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2320383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e00986cd0079 0x38c0decb1b1391 0x2292113c02f0056 0x89c4388e0303e6) (w 0xb740de41f3805e 0x3d400988b903e6 0xf4442802f0056 0x197c16e89c88027)) (q (w 0x221400986531172 0x194c10f88b8807b 0x2214009865f114a 0x454748403d807a) (w 0x417c18183810932 0x226c00f827d157e 0x21343c88a990f3a 0x197440c8f531a76))) (q (q (w 0x210457d86a70a06 0x194c45c86350cea 0xe401e89af068a 0x196445f865f114a) (w 0x272207ac8850026 0x197c07a888105ae 0xde47ec86531172 0x4c32c806b007a)) (q (w 0x2214036803905fe 0x3ba40ce89c881eb 0x197440c865f01ea 0xde47ec86531172) (w 0x4c32c806b007a 0x2214036803905fe 0x2ec17680708027 0x20642bc88b48073)))) (q (q (q (w 0x22641ec8b550862 0x127425088a51152 0xbc01680290916 0x22b42c288b4807b) (w 0xa41eb83ad168a 0x3bc445240f5805e 0x22642bf84951162 0x456017802d01ea)) (q (w 0x18f4331803d140e 0x194036806b0026 0xf5c1d68136833b 0x129c452889916aa) (w 0x281c0ce89cf0922 0xb40148663007a 0x1b40358065005e 0x41d20cec0130c7a))) (q (q (w 0x22b409b83170a52 0x395c73d8999073a 0x22fc04584e303ae 0x195c27c84171032) (w 0x2c6c23e8b7d0c4e 0x129c4528899088a 0xac4e7889d0922 0x1b40358065005e)) (q (w 0x210457d80130c7a 0x22020dec84316ba 0x16ac02381f39536 0x75c29489990a82) (w 0x13e404e839d1032 0x11f45918e5716fa 0x194017802b088a 0x139c009806d00d6))))) (q (q (q (q (w 0x74c4d7421f8372 0x7c02383171102 0x11e00988931136 0x19d40eb846f0f9d) (w 0x210457d88430506 0x19ec0238698844f 0x106c5d688b4808f 0x15041ce83d50d9e)) (q (w 0x89c4cc80470b56 0x19401780290a52 0x2004009806d00d6 0x22940dc84e71092) (w 0x1e444218b5d043e 0x89e4208afb109a 0xf5445a841b1951 0xb40148c4515ce))) (q (q (w 0x16942b74231805e 0xbc0168629088e 0x7ce05d81f28467 0x8cc2328235813a) (w 0x4c2d582310756 0x11c459a423189ce 0x8c4023899303ae 0x22944e482271162)) (q (w 0x1e4c009863d043e 0x21343c8884115f6 0x2124400884316ba 0x6740de81b909ce) (w 0x2740f989c8808f 0x139c0098b9718e6 0x22b407a80468373 0x6f442687910372)))) (q (q (q (w 0x8d45914047833a 0x125425688a510e2 0x4c0de80471132 0x11e0ce884d0f22) (w 0x22fc0f586d31119 0x2294454847d0a0e 0x11c450848b093a 0x2062023c02f0056)) (q (w 0x1b6c45a8b5501f6 0x223459d82f310f2 0x2bec45f8c6b0696 0x11f442084f90a0e) (w 0x22a444c88710cc6 0x1284252803d114a 0xac450848b093a 0x4c31e802f005a))) (q (q (w 0x8b2016c047117a 0xf610d8c890b26 0x3f404e82f310f2 0xa4015818101ee) (w 0x3ee009827b005e 0xbf4038809d0079 0xaac017802910f2 0x3ec009827b0cc2)) (q (w 0x2d04456403d9102 0x21d424a80671132 0x3dc6fd8179114a 0x2743c8885513de) (w 0x86c426884303a6 0xf40e781150cc6 0x220413d80fb135e 0x224c44d801f0056)))))) (q (q (q (q (q (w 0x4c31e802f0052 0x7e0168047117a 0x24e419f8c511331 0x213454c8f970706) (w 0x4c036806b00ca 0x26bc0aa803910f2 0x2ec07b807105d2 0xa4015802d003e)) (q (w 0x22d409888ac807b 0x198c63b858d1912 0x7c01c8879007a 0xb4009863d005e) (w 0x2bec6a9822c803f 0x19a407a86631082 0x195c27c8819117e 0x2c6c23e889916fa))) (q (q (w 0x23444e484ad088a 0xbc014802b003e 0x11c45e80130c7a 0x9ec10d401f805a) (w 0x27405d81371102 0x105c25e8ba11cf6 0x2c6c23e8b7d0cae 0x129c4528899088a)) (q (w 0x7c4e7889d0922 0x1ac017802b005a 0xcac49c40138026 0xb62eb8938803f) (w 0x183201cc0a91c2d 0xba4154403d8b0a 0x314449c40478176 0x1c6099838280cf)))) (q (q (q (w 0x24e207ac05511a1 0x15541e140f794fa 0x3f62aa83c481f7 0x206208ac5f71031) (w 0x159c40c41318aca 0x4de2b488188267 0x20620bcc64f1031 0x195440c41818cb6)) (q (w 0x6e61df8818833b 0x20620dec1c31031 0x2f6440c41c396fa 0x7ae578881883a7) (w 0x8ba0f9c5551fa5 0x3bac40c421f8aaa 0x8b62aa906a844f 0x2117d0af1031))) (q (q (w 0x4c45c42318c6e 0x44f786bf0467 0x8cc36c8013135e 0x27bc35e80e6846b) (w 0x8cc0098001046f 0x8d40734239846a 0x8cc11c89af0dae 0x1ac0328a072186)) (q (w 0x1ae11a89cf00da 0xac2478461103d 0x8d44e78233005e 0x1b62f181368057) (w 0x27ba015c02b00d5 0x8d411b406b8002 0x39e119802b138e 0xbc01486d716ad))))) (q (q (q (q (w 0x8cc01589c700ca 0x39c00089af046a 0x4bc45040138026 0xe5c1cd84a5113a) (w 0x2142014c01311a2 0x4c1cb839b0256 0xbe07180288057 0xbe01786b513cd)) (q (w 0x19628787590361 0xe6444e8f011391 0x264a073c0130736 0x207c06a8e670f7a) (w 0x131427489cf0926 0x119c0d8809d017e 0xe5c1f583ed0732 0xa44071839b07d2))) (q (q (w 0x15445089e70c9a 0x2fe009800113de 0x2284071802b1139 0xae05f829100aa) (w 0x14c5b5803101dd 0x47c10e834b00ee 0x1d341c483830232 0x1a2c42f8a990e0a)) (q (w 0x27443a866902ba 0x271c59289ef098a 0x22740738f3308ce 0x1fdc1cb84ad0932) (w 0xac4ac80e30736 0xc600980551142 0xcc35f84f50361 0x1a141f483eb07da)))) (q (q (q (w 0x154450802b12b2 0xc400089ef13ce 0x399c022402b8026 0x38c1cd83990056) (w 0x44f789e70c9a 0x32015c0130062 0x44f7802b005e 0xa44f3402f8cc2)) (q (w 0x38c015800d005e 0x1c29a89b68053 0xfb403288a10016 0x22c1f4839707d6) (w 0xa446882310d36 0x20b2003c01306f6 0x4c12f402b8026 0xc600983ea805f))) (q (q (w 0x972019c01306c9 0x4c42340458026 0x19600983e880a7 0xfb203bc0130735) (w 0x4c1cb40bf8026 0x39e0098d1c81ab 0x3cca077c01303a5 0x4c13041198026)) (q (w 0x4ae009845c823f 0x2e4a097c0130c21 0x4c84e41378026 0x8ce00986f683a7) (w 0x40211ac0130bf5 0x9bc63f40138026 0x87403d90228203 0x328c09f8be32036))))))) (q (q (q (q (q (q (w 0x6dc13d8037056e 0x4fe05d8ba080f7 0x1c2a038c0710125 0x24e01d80510e22) (w 0x1ab210ecaa72091 0xbbc21d4237833e 0x8ee1788b3c8473 0x2dfa121cefd1bd9)) (q (w 0x136c2f0424b851a 0x1a4481e883b003a 0x2d7442a85410a86 0x198c54588430c36) (w 0x5ac215424d8b0a 0x119a0b5c3f10752 0x19a4545425581aa 0x18e42b9811684b7))) (q (q (w 0x1c415a425d8cd2 0x210442687931532 0xdc3318bdf0436 0x1934600407184f6) (w 0x9860dc908684bf 0x16e42c481a3034d 0x9a60d18e9284c7 0x5242c183c91a31)) (q (w 0x1e44134426d8c72 0x9a64218855109a 0x2344137c029135d 0x22e01b808b04e7) (w 0x131413bc0770231 0x26a42d3892c850b 0x1b3c045429b948e 0x1b4c4e7408b8d6e)))) (q (q (q (w 0xa8636389ce853f 0x273a151c6d9139d 0x1b3c4e742a58d72 0xae627489ce8563) (w 0x273a15dc42f139d 0x10c44e742bd8a0e 0x5ce0b989ce857f 0x273a0bfc17f139d)) (q (w 0x143c20b42c18a4e 0xb262878436858b 0x13d2165c50f09e5 0x143c37042cd8a1e) (w 0xb4628786dc859f 0x22a169c50f0dc5 0x1a4009408b8da2 0x75e32181d68027))) (q (q (w 0x43a080c17d0201 0x161c048410f8c86 0x45e33481168123 0x11ea0bec5b90499) (w 0x3541e9424d8372 0x3d216ac2bf0372 0x354a05bc9af016e 0x1c4d740f589fa)) (q (w 0xb8e00089ae85b3 0x2d6a177c7f706bd 0x1fdc37a42f98fee 0xbf63fb87ca85f7) (w 0x1c6217fc7f70e2d 0x1fdc37d43018fee 0xc363fb87d0860b 0x1ba218bc7f70ff9))))) (q (q (q (q (w 0x1fdc595431b8fee 0xc863fb8d7c863b 0x4ea191c7f71965 0x1fdc756413b8fee) (w 0xcb63fb8e5c8657 0x3952198c7f71a2d 0x1fdc75743338fee 0xcee3fb8f2c866f)) (q (w 0xe7a1a0c7f71d25 0x1fdc3be43458fee 0xd463fb8ebe869f 0x1d21a9c7f71f11) (w 0x1fdc57f40758fee 0xd663fb8ace86af 0x2a4a1adc7f70e59 0x1fdc21c435f8fee))) (q (q (w 0x4363fb810c86cb 0x16b2084c7f70211 0x1fdc02f436f8fee 0x2263fb808880bf) (w 0x262100c7f70401 0x1fdc09a40998fee 0x58e3fb8162826b 0x79a076c7f701d9)) (q (w 0x1fdc03d41e78fee 0x5f63fb817c80f7 0x9a2038c7f700e1 0x361c2a242698fee) (w 0x1eac42287a916ba 0xea43dc82fc86f3 0x604222824c86ff 0xfc0198bfa849b)))) (q (q (q (w 0x2b6404b8296870b 0xdc06685390502 0x21645f28546812f 0x30b43c68a8f153a) (w 0xe1e5448c5a852f 0x415c1c1807f0211 0x2643c98a9917e2 0x198c19f8841109a)) (q (w 0x406a03fc2830c7a 0x42613d80371662 0x412215fc2bf07b1 0x20140ec416382c6) (w 0x1a1c30a861b0282 0xe0e2dc8b1710b2 0x198a1c9c23118d5 0x6e425f43979552))) (q (q (w 0x197c092439b8302 0xe7e7c780c0824b 0xa0c19f8c171b15 0x541e5816a8743) (w 0x78c2a4860f1dda 0x2d742de819f0492 0x2134421882b0ed6 0x16145e4816b81d6)) (q (w 0x16140b586628747 0xea43d9833a82d7 0x107c21480150c36 0x78c69c8549084a) (w 0x43c3b58b5d0c1e 0x2134421882b10ce 0xe8c5e480eb1082 0x9240cf85850b7a)))))) (q (q (q (q (q (w 0xea43dd8822821f 0x109420f80150bea 0x78c6e285b50a92 0x1dac5ae860f0c12) (w 0x5ac42688431056 0x16142de8b6301d6 0x312c124819f0c7a 0x45e31b811682d7)) (q (w 0x4ca1b2c3651f3d 0x28c0304133835e 0x7400d829c80c3 0xe8e0de8b8e803b) (w 0x320c06d8013028d 0xcfc1418c548027 0xea62e38690828f 0xd020f6c58503d9))) (q (q (w 0x2134421879110aa 0xd601a81968683 0x69a0cbc037188d 0x69468743ab8352) (w 0xeb609780fe834b 0xebe0d080a916dd 0x37ba1d5c5c70755 0x155c03843b184a2)) (q (w 0xd2c5d586a502ca 0x1e4c00086690462 0x1b20b2c84115f6 0x2ec468406d835e) (w 0x7f60fe89388463 0x263a098c3990261 0xc440c543b59bea 0x18402f418b876a)))) (q (q (q (w 0x5cc015405f90aa 0x1b344f3406182fe 0x5fe15189e682e7 0xc403282cd0361) (w 0x1dc60241b1817e 0xc0a188c81f0732 0xafa181c6210c36 0x7dc1a242bf8086)) (q (w 0x3c442968ef31aa2 0x16545408b5d10aa 0x188401c43458b72 0x7642a4852d0dce) (w 0x3c442c48b5d068a 0xa0400e816c8073 0xa5477b8e9704fe 0xe62dc8038803b))) (q (q (w 0x18243038083069d 0x1e4c024809882db 0xa1c5d440999082 0x4400c81de84ff) (w 0x19ac33682fc8033 0x18f404c8662850f 0x2e02a800a8133 0xd1605d82ed19ad)) (q (w 0x43204cc58d0131 0x18f403f8a8b0b7e 0x1fe337833f0506 0x3284157834906b1) (w 0x4363c88a9906b6 0x16a21acc3471ffd 0x55c18e43b58ed6 0x2a2c5ae8ea4876f))))) (q (q (q (q (w 0x5042dc85851086 0x11140c080de8773 0x14e40ea82fc81bf 0x215414a8cb5012e) (w 0x210c2d985c50f22 0x19a45e4825b109a 0xfc1d640978082 0x2e8201fc2e90176)) (q (w 0x144c30341d5897e 0x6f60de81e484b7 0x170c7088e4d05f9 0xd7419941e58b62) (w 0x1824041841f060a 0x1f0c3e081e5175a 0x5aa041c5e70776 0x8e44b6410f821e))) (q (q (w 0x2f820f2ca59125a 0x1adc47342398452 0x3932199c8e111ca 0x171c54643ad89f6) (w 0xefe17a80d2877b 0xf0e26b81611bed 0xab401a81a505f1 0xc4e1898938878b)) (q (w 0x3b0a135c26b1271 0x190c1ae83210662 0xcc626886868643 0x11941ce84c51d29) (w 0xc4165435d88ce 0xdc40d842cb80ca 0xbac15182cb0896 0x8ec13941b1864a)))) (q (q (q (w 0x19401882cc8597 0x23fc06b8a308063 0x262c032c167028e 0x19fc07340d791ca) (w 0xdc607088c281cf 0xcbc05e80d51879 0x191c76a40318062 0x65407481de817b)) (q (w 0x274401a81a505f2 0x24a01ac5890196 0x82c106800f07fa 0x2e6477282008127) (w 0x1e34547877910b2 0xc008800f053a 0x802001c021000a 0x2f0c337827d10fa))) (q (q (w 0xcb45cc4005806e 0xc043b6800907ba 0x19b41b2832a8013 0x14177800903ce) (w 0xc1a981591dca 0x56c01083010eda 0xbba002c3810712 0x30b45e184a70002)) (q (w 0x1db4001803b0f1a 0x1c340cd83810602 0xe240ad802105f6 0x4675482451dc6) (w 0x216400284a70001 0x2441f8295151e 0x1db438680030076 0x4418082fb0ef2)))))))) (q (q (q (q (q (q (q (w 0x3aa41c081590336 0x9141c4815b1dc6 0x19b40f340038042 0x1af44f640098636) (w 0x22065c9e513c2 0x1c54065883f1bca 0x16dc02887130e1e 0x392c2cb800f07fa)) (q (w 0x774105820d0126 0x66c38087791002 0x147c5d940098042 0x2442d878d052a) (w 0x894110834d0452 0x3aa41c081590336 0x2612283891dc6 0x2f0c4de8ac10009))) (q (q (w 0x2400880030ef2 0xe754819b048a 0x323c0ed802505dd 0x1e445fb819b0006) (w 0x56c75483810ed6 0xe1228a990712 0x2f0a002c0311271 0x62c7df40099bc6)) (q (w 0x3efc4c940119326 0x14611988168063 0x2e8415d80f10581 0x16f45ff40939c0e) (w 0x3a61248e448197 0x181c304842904b1 0x1f0c3e0878506de 0x29cc1d683bb0106)))) (q (q (q (w 0x2acc57d88011842 0x179c32188411092 0xc143ed40838a52 0x9fc39340f18856) (w 0x2c6c7c280fa8317 0x27ba07dc4450cae 0x6403d41958cae 0x12544e340198346)) (q (w 0x66e15e89ee80f7 0x1e4c0db8fc313dd 0x1244d741a59082 0xa840edc8410f26) (w 0x64c0c541e7834a 0x1e4455f8bc30342 0x21043c98d79109a 0x15820c5c2830556))) (q (q (w 0x79a0c9c391072a 0x320d0c8d10956 0x80631e8581070e 0x79c10086bb03b5) (w 0x62c4b04201834a 0x14a40c589648417 0x2e422280fb017a 0xa0c3c982b7018a)) (q (w 0x6dc4208ab30326 0x257a05ec65701c6 0x168c10580bd0316 0x6dc4208ab30326) (w 0x30fc59b40bd81c6 0x2c6c47682e90176 0x23fc0c58657088a 0x124405e88fd11f2))))) (q (q (q (q (w 0xadc062849d094e 0x2acc0c982830f26 0x18f42c081b71082 0x69410081db01c6) (w 0x18f433181e70342 0x84c49c40bd8b02 0x6dc00c8c08818b 0x2fac426876b0f22)) (q (w 0x9ec01b88410f26 0x2d639480b48033 0xbcc03781710255 0x3ee1b0822c80df) (w 0x24e2095c3251271 0x99c49c4171863e 0x64e18c89388317 0x24e20d0c2030671))) (q (q (w 0x99449c405980b2 0x6de19a8938834b 0x24e202bc0571271 0xbc49c41db970a) (w 0x1160228938805f 0x24e20f3c9d31271 0x3c4c49c42019bfa 0x82e58089388407)) (q (w 0x24e2109cccd1271 0x198417141b18362 0x1aa116c9ef0546 0x8ce4d7806b8cc2) (w 0x26ba12ccf430459 0x2aec579426580aa 0x23bc4c389830e76 0x33c4d742679192)))) (q (q (q (w 0x984842427d91a2 0x23940b381471462 0x73c12c86b51316 0x6d40028b06828f) (w 0x96405d823b05e2 0x9840a3892c84c3 0x98435a88e501a2 0xdec16541478cc2)) (q (w 0x11920c9c9930326 0x51c0c94261800a 0xa411881d2828f 0x9fe01488d08327) (w 0x12063c253018d 0x9640c981470d0a 0xa2c0c3827e828f 0x1941334147828e))) (q (q (w 0x19606b866f01c2 0x99c03283a111c1 0x264c06b89930cde 0x23e418788c080cb) (w 0x262c7148c5881af 0x1ea43c988550092 0x124c46440498f4e 0x12406b902712fe)) (q (w 0x19844c9837101ae 0x3f4032818f04b2 0x1af435a814704b2 0x1411a866106e2) (w 0x193407382590d6a 0x165da86610002 0x80c00280d111a1 0x982002c1870cc2)))))) (q (q (q (q (q (w 0x96405d823b036a 0x27bc002863104fe 0x164d786610002 0x6c407b86310231) (w 0x1600286cd000a 0x406940499142 0x26bc178866100cb 0x26bc024805511a2)) (q (w 0x33e06788d08093 0x1963308065135d 0x124175812b0551 0x30424f8f8e8093) (w 0x38c024800504b2 0x194467281d681a7 0x121c429881f15f6 0xe6403b88751b86))) (q (q (w 0x3e3445089ef001a 0x1412c86c10d9a 0x360c03280d30092 0x1947c980f680cb) (w 0xe6435890c481a7 0x193400282591142 0x1ac4bb86610002 0x1ae03280d3135e)) (q (w 0x25cc4be80551191 0x23440688c0281af 0x34600282590cc2 0x31c3d48af91435) (w 0x3d2447e84d715e6 0x1540b38a23123e 0x235a070c00504b2 0x3444d780e11ba2)))) (q (q (q (w 0x1ad435e89e301ae 0x19400282590d82 0x34c4d7406580d6 0x19840358065028a) (w 0x2dc0604065800a 0x19417882eb0092 0xbc41cf406b800a 0x14024806500d6)) (q (w 0x279c05d8fb0800b 0x119c7d84049800a 0x1dc06a89e70092 0xba40184049800a) (w 0xbd448c4031935e 0x239402a8a2280cb 0x2de22182fc80d7 0x27ba060c13b1ae9))) (q (q (w 0x1b5c4d740d18d7a 0x34633080d10002 0x34e1038ac10b4d 0x35e0cf85c703a1) (w 0x199201cc1a30071 0x279a070c17905ee 0x2a0410a40e781a2 0x3f610e905681ef)) (q (w 0x9fa09dc4450385 0x39a20a2c0670176 0x1a401f414785da 0x1a633480f4807f) (w 0xdec1798b39121d 0x59e2d3899281eb 0x16d4296811d037d 0x1dac5ae808d1b8a))))) (q (q (q (q (w 0x16f40cf884d1086 0x61e2d18874823b 0x21d20c7c1611641 0xb6c33241938572) (w 0x7e00f88748363 0x131426b902b08d5 0x6d428b8686836b 0x6d62dc8669073a)) (q (w 0x20ac351825b0d0d 0x200c4038afb10b2 0x14a42b881b50a82 0x179c31f86690b72) (w 0x2fc0728816836b 0x10ea05cc0b900ee 0x27bc4298afb00d2 0x3c5c05c887480d3))) (q (q (w 0x1a617b89ef00d2 0x278a05cc0d113c5 0x344169881f00d2 0xb4c17b8b030d0a) (w 0x10ea034c68501a2 0xb4c17b89ef036a 0x278c034868501a2 0x1a615188a101a2)) (q (w 0x8ca05fc14302d9 0x26bc366800d00d2 0x1a64f786610002 0x9d41178b5f1259) (w 0x2c32072c0050a6a 0x109439981e50bce 0x112c33080e51402 0x39600285bd0522)))) (q (q (q (w 0x126c1788b0313e9 0x13fc1be4143890e 0x8e41d68609040a 0x354c68d80270ab6) (w 0x14a42f38f2b175a 0x9d411781f30c7e 0x2bec40388010286 0x214c42c885b1566)) (q (w 0x34407286690662 0x142de85350896 0x198400089af0546 0x50e4eb887481cb) (w 0xb4a009c3850025 0x38611680e101a2 0x13fc11c8429069d 0x354c68d8bad0c12))) (q (q (w 0x179c7b68bc1004e 0x200407085290ae2 0x216c5598afb100e 0x16e4198885310b2) (w 0xdc116800d0cd2 0x198400080e512b2 0x33f4028806913de 0x278c4f786610002)) (q (w 0x1a6360805181a2 0x4a070cf4300a1 0x4e14581c70cbe 0xfe145803f01dd) (w 0x35fa072c001137d 0x190c4a840ef806e 0xc44ac416d806e 0x17e540805e8063))))))) (q (q (q (q (q (q (w 0x24640dac399057d 0xb7404341bf84fe 0x2e00588a0810f 0x862035c06b1381) (w 0x12b44e341c38b0a 0x75e2728874838f 0x79605884db1f81 0x7ce195823f0639)) (q (w 0x562101c20b10e9 0xe02048c2450122 0x81e12281e10f52 0x82e4df8bef1311) (w 0x77e010802503bd 0x198a10acdcb13dd 0x85e2c28037042e 0xaca0b8c17110e9))) (q (q (w 0x65c4414219867e 0xd7a0cbc023004a 0x7ca050c0ad0142 0x27ba056cfa11d76) (w 0x3444f041f3854a 0x344470421d93ca 0x389c056422d91c6 0x39c52940ad9e1e)) (q (w 0x22dc06888b281cf 0x40e1a181028467 0x8e64ff80d113f9 0x278a078c3a501e1) (w 0x1fc48942598562 0x24ac4968877122e 0x98600289e684b7 0x522028c19100a1)))) (q (q (q (w 0x19a435241498c72 0x11e09580468323 0x32a074c58901d1 0xb5c00940cb8b12) (w 0x99e1c7837e8027 0x29a10cc2830431 0x18dc04b40a78b1a 0xe624f8038812f)) (q (w 0x27ba13ac65913dd 0x1adc4f7419d833a 0xa2e36289ee8507 0x27ba152c37313dd) (w 0xda44f74115822a 0xade28589ee8567 0x27ba15cc36b13dd 0xddc4f742bb86da))) (q (q (w 0xb2e1ba89ee857b 0x27ba169cf4313dd 0x1acc4f742a18542 0xb1634d82c485b7) (w 0xb42167c69b059d 0x48443a42d18d36 0x42e08588748243 0x21d2177c4ed10e9)) (q (w 0xc9c43a405980b2 0xbe618a887485e3 0x21d20bac17510e9 0x48c43a417b82f6) (w 0x15e02b88748247 0x21d20b7c16f10e9 0x3c7c43a41b7836e 0x4a6094887485fb))))) (q (q (q (q (w 0xb32093c12710e9 0x44c0d042cd8226 0x5460a882c48227 0x11140f541a18902) (w 0x354c05f8d1a83d7 0x2acc57d880114e6 0x2fe2f3885310b6 0x1a1c2b8851d0c0d)) (q (w 0x64c23542c58b72 0x2e82182d02b0603 0x64c232430fa056 0x2d7400e4315a056) (w 0xc6642688430f22 0xc6e0ca819b15d9 0x93218ec4a7138d 0x4c209dc13b02a2))) (q (q (w 0x26ba08ac115033a 0x2ec1ff41318016 0xaec15c802a82a3 0x2ec03b82548573) (w 0xac6158800c84ab 0x265215dc26112b1 0x724331431f80ce 0xd141d180608393)) (q (w 0x25fa030c04305da 0x5760ae84991cd6 0xc9654788071d2d 0xa9a193c3b30259) (w 0xa9e32082fd0326 0xcae11a839b0275 0x278a003c0070019 0xb64006432d8b0a)))) (q (q (q (w 0xcc681581d2865f 0xc22193c3270609 0x20ac074433583fa 0x4760a080eb023a) (w 0x2784459807f14a5 0x2944d44339930e 0xce619c89a4814b 0x18ec31e83111315)) (q (w 0x5c4085830a8687 0x422416583348617 0x422415e830a8597 0xcd603c82a8857b) (w 0x16617780590259 0xdc0ff8aa718ed 0x64c815832685df 0x5360a682c0864f))) (q (q (w 0x7f418381210189 0x3160bd816f0056 0x4b409381d70221 0x48613a8e6e8223) (w 0x246206dc0db0635 0x6cc03a412784c6 0xe22096c1e303ba 0x279a09aca99026a)) (q (w 0x98c0b4416f81c2 0x2fbc18f4169902e 0xaa416b84a112f2 0x94c0b481e905fa) (w 0x2c520b4c8170b72 0x5ee31d81bb0336 0x278c40b826312b1 0x19e0f480668367)))))) (q (q (q (q (q (w 0x10ac2fa8eed0761 0xd6418b87d5103a 0x1a1c1d2861f0cda 0x18243468e950306) (w 0x7f612985b90c1e 0x7f4262814d0251 0x2004307841b00ce 0x1e4c3b58b5d10aa)) (q (w 0x210442688431092 0x94c2c690490c7a 0x7a417e83c70b72 0xb5c4bb414d8286) (w 0x5340f482fd0552 0x26bc4f181690366 0x25620a6c16f102e 0x11645d941698346))) (q (q (w 0x215414a829d014e 0x2134421879116ba 0x29e2c680370cc6 0x5ba0a6c2150299) (w 0x2220d9c14d191a 0x1364335879110aa 0x724545884d1086 0x7b40cc81ab0282)) (q (w 0x21dc48b890f006e 0x19c12d40898b0a 0xbf415482d71222 0x1a142c2808903d2) (w 0x6fc4f1883d0cc2 0x5bc40b814d0366 0x36c0774067935e 0xee44f140898376)))) (q (q (q (w 0xa9c1ce8089042a 0x205c03388a1060a 0x217c057406782de 0x67c12281351016) (w 0x5bc03380951232 0x19e40b80e3135e 0x32057c1f314b1 0x4ca033c06703e6)) (q (w 0x98c11640db833a 0x19c13941338052 0x29e0d180a680cf 0x3ba042c1a30109) (w 0x296a09ac63902f6 0x536169895904c6 0x12844ab813502f9 0x22840a680a713c6))) (q (q (w 0x2a0c63b40a7842a 0x296452a8037010a 0x7cc10a80a712da 0x205c450806705a6) (w 0x6b411b8c14814f 0x20a43bd880703ba 0x55c42f88590eca 0x31c0c280d702be)) (q (w 0x9140cf84db0b12 0x8a407840d78b8e 0x201c6c587690a82 0x21646f88a990ed6) (w 0x55c30a861710be 0x7243488c2502be 0x128412985b9018e 0x32078c4db0b1a))))) (q (q (q (q (w 0x35c52c413584b2 0x3206bc0e104c2 0x8544f180d701e2 0x22844d7806703e6) (w 0x15446880a7102e 0xeda053c9af1142 0x1da481e89570482 0x98c1dc8d8b17fa)) (q (w 0xa4c42488010ed6 0x3c3c267884d1532 0x1634331884310aa 0x3c6721895881af) (w 0x2544441897504d1 0x57e10a89e2829b 0x19c40b808901ae 0x35e4d7816f014e))) (q (q (w 0x5ee30d80771ebd 0x5f630b8189193d 0x16340be817b0385 0x17140e4417b8b72) (w 0xd241cb418589ba 0x210a0abc63d02ae 0x40b40bd418983c2 0x784100417b8176)) (q (w 0xaac5b183391086 0x261a0cec58d0cc2 0x8540bd819d205a 0x205c0b780d70176) (w 0x2ba06bc0a7135e 0xd42057c0d705a6 0x11dc74787b1044a 0x16344b689e906b6)))) (q (q (q (w 0x21343b5879104a6 0x1dac3b481f318ee 0x22409a8c77109a 0x26bc06b80a700ce) (w 0x29c12a8817015e 0x29e099895880cf 0x19e4d7806704fd 0x21bc46480991195)) (q (w 0xa0410d4099919e 0x133c787835f0142 0xd0442a81990356 0x28633181851086) (w 0xaa2033c0671231 0x282057c1e91672 0x33414340a1806e 0x28c74b81c300c6))) (q (q (w 0x1e444208793032e 0x2d743468855109a 0x16e42c281411086 0x35e64f806392b2) (w 0xaa0a0c2ed0405 0x5be0b882bd0596 0x5ee2c285b90391 0x8620ccc4db193e)) (q (w 0x3f64d480fd198a 0x5ea06bc14101ad 0x3464f80d709b6 0x122c18840d793ce) (w 0x234406b89e7033b 0x154169821513c6 0x3bc03140d79142 0xc444bb40638282))))))))) (q (q (q (q (q (q (q (q (w 0x412409b89788357 0x136c3488859108a 0x16e4236831100c6 0x228410a89e30942) (w 0x18e06b80e113ce 0xe242f1840b0079 0xbec844825705b6 0x33419e8349014a)) (q (w 0x28c6168071055e 0x22ec02a814112da 0x1e4454c858513d2 0x41244248801109a) (w 0x35ec07e403d9316 0xbb42508a010086 0x1e4c01e810d12da 0x278c8248841109a))) (q (q (w 0x22ec4f4898b042a 0x3844f380630686 0x65423688a10622 0x19c4d780d70336) (w 0x279a01ec27d102e 0x156033804384be 0x2b82031c0b913cd 0x50c0f48cd70942)) (q (w 0x85c4ac82ed0332 0x7a419a899480e3 0x674038815e8147 0x3402a8067102e) (w 0xa5c2298aa280e3 0x128409b897904f6 0x11b418889590352 0x58c05140a58b8e)))) (q (q (q (w 0x25e444b89c500fe 0x11b418881370b0a 0x19c03880a505da 0x19e40b89af0942) (w 0x19bc42f857301d9 0x27144ca83bd00fe 0x57a038c979112e 0x228402a800d00ce)) (q (w 0xf64d780cf007a 0xf2033c137138d 0x154139403d83e6 0x1fe0b8832680ab) (w 0x86a051c2550079 0x187c262846b013a 0xee40e1817b073a 0x15440b815f0b0a))) (q (q (w 0xf4044800d007a 0x2344051895900aa 0xf60f989af0052 0xc1a02acf4f13cd) (w 0xcb440b4089a076 0xf6150803c8147 0x2e440b81270019 0x216475480ac814b)) (q (w 0x3367218a8f0f56 0x24ac4c489e5116e 0x2944d78fb114b2 0x2964ac8817007a) (w 0x1dec1128075041d 0x56c20f808d03c6 0xf0c0fc876510be 0x78410383a9018e))))) (q (q (q (q (w 0x67c2de858909a2 0x33e24e8260818f 0x8ba063c253018e 0x31c035898b1896) (w 0x34448c800513c6 0x1e418440059142 0x264c06bd089051a 0xe04106833d03e2)) (q (w 0xf0c42f8a990ef6 0x67c2e383a917de 0x21ac26880cf048a 0x205c450803d001a) (w 0x228401e80051fda 0x29605289af102e 0x5bc01780570869 0x302017d0890616))) (q (q (w 0xe9c11f82510e96 0x1e243c787a9074a 0x2c404281e50dfe 0x294c0178161010b) (w 0xa3c15281330172 0x68c26880091326 0x98c119849b0472 0xe04110820c8013)) (q (w 0x217c3d4877b0006 0x9142e383a900be 0x98c10e82330012 0x28c2001c1a309a2) (w 0x2652c8051090e 0xcf416384870271 0x1eac0ee8d8b035e 0xa6c3c68a8f0e02)))) (q (q (q (w 0x29542c482530012 0x1ac52c80d105ca 0xf440b81a30006 0xe05289af1142) (w 0xe0419e805b1561 0x8b442f80d11532 0x134406383a913c6 0x2ca2017c261048a)) (q (w 0x202c54c815903d2 0x3444f1822f0166 0x914017806b14b2 0x205c001895904c2) (w 0x2944d788a1007a 0xe48c803d1f62 0x3344c480d1130d 0x146131821d0466))) (q (q (w 0x17e12285c7200d 0x17c7d880510575 0x55440b88a1007a 0x2ff2052c9af0006) (w 0x3445478a550f56 0x3ec44ac8a591c86 0x30400281cc8183 0xf44d780a51316)) (q (w 0xc0aa88171142 0x2140ba816e800b 0x34c1198993051e 0x256405381a304c6) (w 0x55402f84d11f62 0x17c24e802e80bf 0x2d4414d402f9142 0x295412980090712)))))) (q (q (q (q (q (w 0x3ec44ac8a5901a2 0x2a641c44009807a 0x278c11780b31016 0x98452c824501a2) (w 0xbc0358009093a 0x554450803d102e 0x246400289af0006 0x1602889588007)) (q (w 0x1e941c680ad12ed 0x213454c816f00e6 0x198c42181e110aa 0x26002858d01de) (w 0x2b0c4ab80ad12a1 0x1e4c13c8d791d52 0x21343c88a991082 0x3bc331884310aa))) (q (q (w 0x172017c0050b1a 0x2ecc5618157068e 0x60c0c28ea9099e 0x1e4c26b814d1aea) (w 0x21343c88a991082 0x3bc331884310aa 0xbc00480050b1a 0x25442d389708013)) (q (w 0x24426879101e2 0x142c680ef0cc6 0x2609089e6800b 0xe3c18684d70169) (w 0x3aec1408bb30036 0x2154561829d1dee 0x16cc2e2879116ba 0x198c0d3884d1086)))) (q (q (q (w 0xbe2c680370346 0x2562028c22712b5 0x205c2258009005e 0xbc0534009807a) (w 0x205c0028009118e 0x26bc001844b007a 0x151c00b8266800b 0x1dd45ae820f01b2)) (q (w 0x3e8430d83570f52 0x914772868903ee 0x35a004c5c7033e 0x3404106833d03e2) (w 0x2442f8a990ef6 0x8ec4c489e5116e 0xf0c0cf844b00f2 0x8ba00bc2450b8e))) (q (q (w 0x264c337820b038a 0x98412285c7002e 0x210c0be8662802f 0xbe2c685c703c2) (w 0x205c01e80bb0092 0xc01e8817002e 0x83a00bc005135e 0x1dec3b58349025a)) (q (w 0xf0c42f8207083e 0x171c0048589066e 0x9841168245033e 0x512004c86f119e) (w 0x163404c8b630312 0x112c00b88c90012 0x26bc01e88170006 0x2adc0014009800a))))) (q (q (q (q (w 0x3446880050012 0x294a001c26f1232 0x279a002d07b0506 0x112c7d88009a0f6) (w 0x77200bc003007a 0x5a42c6883501b6 0x1dac40086090bc6 0x6ec63b884d1092)) (q (w 0x94c2c69065061e 0xa0c2d5800913c6 0x205c0db90650d32 0x72004c67904fe) (w 0x2a045ae8ef7079a 0x7fc55287a90042 0x68c0b0858904a6 0x205c4ac8063003b))) (q (q (w 0xbbc4ac405d807a 0x6ec02880ee80bf 0x5843d884a70c72 0x17e02f803c80a3) (w 0x17c035c28313c5 0x22844d7800900ba 0xf2004c003002e 0x2600488d10092)) (q (w 0x1d407980f70ec9 0x83c0ad841f0452 0x34041c480cb01d2 0xc943d5882b0eee) (w 0x67c12285890b7a 0xf44d7800900c6 0x47200bc959102e 0x231c41a830f0376)))) (q (q (q (w 0x67c10b85bd02d6 0x1ac7d8844b0b1a 0xf400b8fb120ca 0x5e40b80090006) (w 0x1202ec0b1031d 0x205c4ac805d003a 0x1444634005807a 0x16347d887b1006e)) (q (w 0x205c00b8161000a 0x241228003007a 0x4143e34005935e 0x32c007812d0606) (w 0x6b40ec8d5103c6 0x2d743b38801041e 0x1eac3d6879d0eea 0xcfc1c087a70f52))) (q (q (w 0x16f42c4819f048a 0x52c4c481e91ece 0x205c83d89e511c6 0x1480c82910012) (w 0x18c4d7803d0006 0x41b411a897e801f 0x190481488d0802f 0x1244450816b002e)) (q (w 0x5e80c8685093a 0xa0c00ec4911459 0x3ec48328333027e 0x1a1401e800f002e) (w 0xc00288170012 0xa2433b81028007 0x1bac18b82ff03f6 0xec38587090eda))))))) (q (q (q (q (q (q (w 0x1684027838f031a 0x6b404686090446 0x91c106820f0a92 0x1dd45ae87671002) (w 0x1eac3d680210f3a 0x24455287a70f52 0x5840cf82450712 0x26bc00185bd0b12)) (q (w 0x18c01e8009102e 0x132447b811a800b 0x37fc133804d00fa 0x1fec00a81ad0b6a) (w 0xde43a4877516ba 0x3e5c55287a90f5e 0x142c684a7093a 0x9140cf800302c2))) (q (q (w 0xf440b89af0012 0x6aa001c91904de 0x48c23240058922 0x12441884009868a) (w 0x23440218002801f 0x92c08940158052 0x234409b8002802f 0xc7401e80150956)) (q (w 0xc62001c03d002a 0x26ba00ac663093a 0xbc405740038006 0xee8158cd68053) (w 0xa021cbcf0005 0x40244ac404d80aa 0x205c02189e3009a 0x1347d8803c8087)))) (q (q (q (w 0x13c06a8146809f 0xa2c00140438086 0x1a44f3404f93c6 0x1560cf883480a3) (w 0x16f40289009121e 0x10c0018817009e 0x1760218918809f 0x17e001806901cd)) (q (w 0x1ae02a85c70019 0x171c26b8f5d1591 0x1746b7806a80e7 0x17e001881700be) (w 0x42035cd6f0005 0x21640e08a8d03d2 0x1ac52c8f2f100e 0xdec01e892b033e))) (q (q (w 0x13c03482e90086 0x205c02f85bd0006 0x4402a805c8023 0x4640b805f0b7a) (w 0x7ba021c0510005 0x1a452c404f87e6 0x10c008831c80ab 0xdec0144011807a)) (q (w 0xc1df89e68053 0x24ac7a7800280bb 0xeac52c405d80ba 0x1740358f4f0aee) (w 0x2254001881712b2 0x239202ec03d0022 0x8c47af405f8956 0x171c3cc8a6d088a))))) (q (q (q (q (w 0x12ac2b9852911ca 0x235c3208c5680eb 0x12ac17888c3093a 0x4403a803c80fb) (w 0x13440b806b00ba 0xbcc17b892a8023 0x1d6008811480bb 0x1b4440b821713c5)) (q (w 0x278a042c04d0006 0xeac006407580ea 0x205c02680750b0a 0x7d2042c959010a) (w 0x3ac1c1882b0a3a 0x212046c58d033e 0xf403e80030052 0x1f60018085009a))) (q (q (w 0x3fc08f81bd025d 0x29c4037c3f300de 0x4dc6a580bb160a 0x13401e8491093a) (w 0xc008808505ce 0x46420082cc810b 0x9340dc8445056e 0x1244255879911b2)) (q (w 0x4401e8085109e 0x46035804d00fa 0x246202dc2b300b5 0x34452a40118022) (w 0x1ac006407d94b2 0xf403a808d00d7 0x46008804d102e 0x17446182f511c5)))) (q (q (q (w 0xf424e804c80bb 0xae402b8c7e80eb 0xec1c580590592 0x28840d281532056) (w 0x3d3c145892b11c6 0x246202ec01f00ba 0x312042c00305e6 0xd72046c363003e)) (q (w 0x2342048ca6d088a 0xdc0e14085810a 0x15c08040998cde 0xec15c80590592) (w 0x257c01dc1e72056 0x1660a9801f121e 0x247c4cd836303cd 0x54c00f803a814b))) (q (q (w 0x54c00f80a51232 0xee4f180590132 0x7c1b1808d0715 0x16404c88ca80b3) (w 0xec46388c3034a 0x174042828b13c6 0xc01e881700ea 0x238a01dc06b0022)) (q (w 0xdc0bd40599e9e 0x1d614589e280bb 0x205c4ac84d700ba 0x1340358003007a) (w 0x10c02c403b8076 0x9b400c40438006 0x1dac4208ab30b1a 0x99a00cc1a3109a)))))) (q (q (q (q (q (w 0x188414c801b094e 0x35440fb854309aa 0x12742dc8383029e 0x210c42a8b5d00ea) (w 0xdc331884d0f22 0x10c4ac81a30b1a 0xc01e88170076 0xb7c4f3401b80d6)) (q (w 0x65c26a80388077 0x20a43c9879103a2 0x16240d188271062 0x12ac02640438b72) (w 0x6e00d803d009b 0x230c46b86410059 0xba410140298052 0x4400d800311a2))) (q (q (w 0x44024801a80b3 0x8c40164049807a 0xf402488c30f32 0xc00d801104c2) (w 0x285c02d897c805b 0x3da2024cf93183e 0x1244024863d070e 0xba42c6812b093a)) (q (w 0x16401688d104c2 0x6c40b806b007a 0xf402680030022 0x75c26181288007) (w 0x6e0bc8f228023 0x1c48a8137184d 0x1114027402d8006 0x28c424e8a232056)))) (q (q (q (w 0x24b4248827105e6 0x18c4f1802d0da2 0xa01ec9e30562 0x1b4402f4049865e) (w 0xf444a8062809b 0x299201ec9e30562 0x13e36889a901ba 0x27f47ea808f07b5)) (q (w 0x42c24a822b0056 0x8443d18a2d0716 0x5dc33d80dd06c2 0xb740278a55134a) (w 0x64024815312ee 0x21343c88bf701c6 0x5241ce8637195e 0xae40b81a90006))) (q (q (w 0x12402684ab11c1 0x44126402b8056 0x12745118aad0276 0x124417c809d1462) (w 0x1b4405589a90532 0x1e445fb81a9009e 0xc31b8caf109a 0x1240a9802b102e)) (q (w 0x21343c88c8e8023 0x205c0018637195e 0x25dc06e801c8057 0x12400889a50056) (w 0x32bc426879117ee 0x460018637102e 0x278c008804d0091 0x46031803d026a))))) (q (q (q (q (w 0x217c3c88c2d0009 0xc40b8b7b0352 0x18c00884ab11a2 0xae2c68242803b) (w 0xe7422b83051141 0x1e440d4804b053a 0x205c0018b7b10be 0xe7404e8300807b)) (q (w 0x2f74025829d1142 0x217c3c881a911a2 0xf440b800316f6 0x464ac8011003a) (w 0x7640b858d0059 0x222c00e84a70029 0x205c0d480630c6e 0x24b200ec003000e))) (q (q (w 0x16343688a01179e 0x52016c8170b16 0x129c4bb80871146 0x1e4414e809d0922) (w 0x9e413d8663109a 0x198c42687911596 0x205c0d48637005a 0x278c031801d0006)) (q (w 0x234200ac063112a 0x30b42558977001e 0xc78b885f0f22 0x4400a88170352) (w 0x4d4007c95900c6 0x271c0df89ae8023 0x171c0d481a70b16 0xc40b86690056)))) (q (q (q (w 0x18c00889e31b6a 0x122007c959001e 0x46468800f030e 0x4200ac6d10019) (w 0x18a008c0630956 0x974001401d893a 0x2c14004402b902e 0xc42004c64105da)) (q (w 0x26c403889951a76 0x214c57d80790012 0xc40b8b7b094e 0xb665789188013) (w 0x211401680091129 0x18dc40b8b7b10b2 0x14641c940098006 0x244457d8aeb0696))) (q (q (w 0x26bc5bd802f10a6 0xc40b902915a2 0x228444a80090c82 0x740088063001e) (w 0x7a432088d68013 0xbc1788c56805f 0x240c388d6807b 0x242025c00f003a)) (q (w 0x32bc4218b5d10aa 0x12c0c388c30b1a 0x18c31b802f007a 0x205c00885c70006) (w 0x12ac0078009003a 0x2c2448f400980c6 0x122008c2e9125a 0x5c5684015802a)))))))) (q (q (q (q (q (q (w 0x2d8a00bc6850176 0x5c016402f8b1a 0x18dc45084ab11a2 0xc78b8859108a) (w 0x2f344f94017902e 0x30e2016c27111ae 0x15cc2a0839d0462 0x216440385c70a52)) (q (w 0xb9c40b80031e2e 0x4ec0dc81d4807b 0x12e09b88d90302 0x12c469806f13e9) (w 0x12441738b050006 0x129c016803d0462 0x25f2016c4ab002e 0x12445b18a170026))) (q (q (w 0x198446b8ff713e6 0x2462009c0030c6e 0xcac490403d80e6 0x205c248802f1236) (w 0x11144bf404b8006 0xfe05d8467007e 0x271c01f81eb11b1 0x16342a48491073a)) (q (w 0xf40258919033e 0x19a425385c70026 0x201c4298afb0c6e 0xc78b8859108a) (w 0x12ac0168017102e 0x3c004801d002a 0xac4004c9e300c6 0x2ec58283f28027)))) (q (q (q (w 0x5e0048db4802b 0x31ea009c01313c5 0x76001844b0016 0xc072802b0025) (w 0x6e4642402b81a2 0x18415f88a10016 0x34400180e50012 0xc52016c00f0056)) (q (w 0x2c14568828d0226 0x7445080bb16fe 0x2400782ed005a 0xc06880e50d0a) (w 0x25408b401d8026 0x3940098817005b 0x234400e80d10006 0xf6132801d802e))) (q (q (w 0x3c0c9864103a5 0xf6004803d1142 0x303419e808102b9 0xfc24c89b4807f) (w 0x2a6401680d101ca 0xb5401e8b7b10be 0x171c004800f0056 0x344072801d102e)) (q (w 0x3940e380130006 0x5c00e80d10006 0x1444d7400993c6 0x127c46880030002) (w 0x279c03488d0801f 0x5e0008cfc8027 0x764f3800d0006 0xae4ac82eb0875))))) (q (q (q (q (w 0xbd461682631221 0x217c21d879105be 0xb60d4873b1bd6 0xfc43928b610545) (w 0x8f42a0824f040a 0x354c0138de90ab6 0x15c431f8deb1cc6 0x26bc2de85e70a52)) (q (w 0x2bec55989e70002 0x200442c880710a6 0x2440b873b10b6 0xaa01ec0030cd2) (w 0x74334803d005a 0x26bc004881713ce 0x26ba000c0030002 0x1274000401d82fe))) (q (q (w 0x2410b88168057 0x2016c9590002 0xac087403d8922 0xfe40b80090002) (w 0x42025c4ad11a1 0x1240008067093a 0x22540004011805a 0xcac45040118022)) (q (w 0x26c44da802b8056 0x240018b5f000e 0x136008803d102e 0x213401080250769) (w 0x440b802f007e 0xca44bb80090492 0x28040158a30805f 0x2d7c01e804d005e)))) (q (q (q (w 0x2400188170022 0x34024829f005a 0xae14f800c8023 0xa7c00084a70021) (w 0x544511402f8092 0x4174802f0942 0x12400883c7005a 0x440258000805b)) (q (w 0x16f47864011805a 0x17f400080a3102e 0x600180110012 0x2625f81a108f5) (w 0x9cc008cdb513c5 0x39403d8310805b 0xb405c80030022 0x44f182e10426))) (q (q (w 0x50c193402f805a 0x255413d8096807b 0x25cc44589ad0006 0xfe40b89b10b16) (w 0xfc59c801503dd 0x44f1818b026a 0x2e4001801101ca 0x14a01fc02f005a)) (q (w 0x1fa025c4450126 0x25d44a880a10286 0x13e4635834b1a8a 0x21540138cb90096) (w 0x21044218ab315f6 0x429485730cc6 0x12e0018637102e 0x25c01e81710185)))))) (q (q (q (q (q (w 0x25d4441858b0142 0xc000881712f2 0x9ec06f8040807b 0x12c4ac803d0696) (w 0x12e0018669102e 0xf423989d102c9 0x2104559802712b2 0x205c29485730cc6)) (q (w 0x642026c0030c6e 0x1e4c57d8bab00da 0xf41a5827b0082 0x12c1e0804d12b2) (w 0xf60018637102e 0xf4176801503b5 0x44f18135007e 0x2e4001801101ca))) (q (q (w 0xb40da802f005a 0xa00ac91913c6 0x205c2dc85851e1a 0x279c00a802d8056) (w 0xf6024802f8546 0x161401fc28519a9 0xf400188170b72 0xc01782e3002a)) (q (w 0x163401f8002802b 0xac00a88170b72 0x982015c17f0022 0x11c4ac402f8002) (w 0xac024403d8002 0x215465c8276807f 0x18dc40b8caf1086 0xb8c00a803f0006)))) (q (q (q (w 0x4c400ac0030056 0xb4008402b8006 0x54005801d0056 0x1e4409e400b8006) (w 0x16e4343885f10b2 0x460018669102e 0x2a00ac02f12b1 0x1274005400f801e)) (q (w 0x154472400f801e 0x13141ce82c2803b 0xae2228ba108ce 0x2a016c00f1141) (w 0xcac4e3402f8922 0xfe001800b103e 0x207c22281810011 0x74c001800b0732))) (q (q (w 0x4c017802d2056 0x41940e9401391a2 0x15c0884041a056 0x9ac1c5803306ce) (w 0x104016403385a2 0x25da023c8d10083 0x18fc40b8caf0032 0x2f401840498006)) (q (w 0x7c1bd804912ee 0xb4009902b0002 0x26c05b403180a2 0x79c19e82b5163e) (w 0x33540c185c51232 0x54c00f800f098a 0x210457d87930922 0xc331884310aa))))) (q (q (q (q (w 0xcc400088170016 0x9ec331884115b2 0x205c2b9863f0a52 0x3fa024c0030cd2) (w 0x3d44b0844507e6 0x12e8158153121e 0x210419e80c901f1 0x24b433182f303ce)) (q (w 0x1244025804904f6 0x15cc018802912ee 0x205c0a9902b00a2 0x400f800f0016) (w 0x4c01680030c7e 0x4e468804111a2 0xb4034902b0065 0xc0a982dd008a))) (q (q (w 0x4c000801f0016 0xf12009c04711a2 0x201c19183210a5a 0x2a442c87950eca) (w 0x4434381d1013e 0x16240d185b90c86 0x19a413d876f102e 0x354418b40118006)) (q (w 0x1e3457d8a9d0676 0x2c00188170f0e 0x7443b281de803f 0x16242dc81a30022) (w 0x1e4c0cb4011902e 0xc3348787003e 0xc841568034803f 0xe43ca87650646)))) (q (q (q (w 0x19a413d876f006e 0x2c00884d50006 0xa640b8f11075e 0x8c01080250211) (w 0x302404e802b0052 0x4426384d5003e 0x68c334827b0ede 0x16e42c480430412)) (q (w 0x25dc0058003102e 0xb44f380b90026 0x1992008c00d002a 0x2a00ac17900ca) (w 0x544f3401f8926 0x14446a940158022 0x1a1c162882715f6 0x2c3348001017e))) (w 0x205c2b885b90a52 0x10c0030bce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1867821),(1,1867902),(2,84120760492086),(3,8523841601),(4,74357092335569655760412769),(5,1867872),(6,2064508),(7,1867861),(8,623990695692812625971312402460),(9,1026926822341967896),(10,623990695692812625973728526364),(11,139104932061304),(12,933443363427704242793133449240),(13,136902151168102),(14,1135013217291927576),(15,15301533721),(16,564538441015424429123751444486),(19,13208400238713586335751),(23,15301812311),(29,106115288719480),(30,1026937825982095412),(31,1026937819874639944),(49,983152),(52,16711688345),(59,211),(62,138546787582064),(65,282116493973540197222739830083279210787101091624714246),(68,65893467778524845343752221),(69,16980516917),(106,197),(125,5071211525749853627533933331939431),(131,9298019303495060914296),(146,8377167536142372381236571606409317),(155,13490266265),(179,1387210946589925417),(182,100067638763639),(185,16980123768),(192,16577650790),(203,170436516552711),(216,1121531560098980009),(229,1135024762163830809),(271,94019519832167),(278,83570937692184),(282,14765711573),(304,12147687468),(359,1135043458425151585),(364,16980115583),(369,12885942392),(392,12282175574),(393,106115557187628),(398,13422764129),(405,7933059328925179363425),(426,38388006895661207014055961),(454,67),(460,199),(786,4686035998006323896349),(969,3383607),(1035,1867876),(1039,1753174),(1066,3416445),(1098,10201538657),(1104,1736788),(1128,1245208),(1164,1376296),(1196,1474612),(1211,1490998),(1225,1523770),(1239,1572928),(1251,1638472),(1265,1966192),(1267,2031736),(1623,1693419988264460329),(1648,7932955736791659724959),(1796,2941239),(1895,9187446938089251324056),(1904,4686036006804967432228),(1919,14362288225),(1931,1711437685778554909),(1980,1121502422638190758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2320383 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x840cb8e09004d 0x18c40b85290ae2 0x25640b6837b002a 0xc000801104c2) (w 0x2a008c00d12ee 0x44009c0130956 0x194c01d86648023 0x46009801113ce)) (q (w 0x5ca00ac6530361 0x461c680110026 0x198400182cf0015 0x4400182d90022) (w 0x8644a800a8027 0x1615580050015 0x44001801305c5 0x2c19580028023))) (q (q (w 0x26bc01e80208027 0x2c09b831c8047 0x129c00989c6804b 0x2c24880251242) (w 0x215478b800c8027 0x4c2b986631086 0xc31b88170022 0x2411a400d8016)) (q (w 0xc22281810732 0x260058eff0016 0x22c4f184a70105 0x198c4208793032e) (w 0x205c24880090ae6 0x3400580030c6e 0x264bb80210046 0x6401f84a70015)))) (q (q (q (w 0x32bc01080e30922 0xc31b800b102e 0x264bb80230012 0x228400480050041) (w 0x18940054005801e 0x25dc00180070022 0x12ac468802f0622 0xe3400240078016)) (q (w 0x1e4f38005800e 0x7c03b8ecf103d 0xb8c03488d10732 0x260038003000a) (w 0xb8c4f380151231 0x5a006c003000a 0x1a007c003000a 0x1400182e30036))) (q (q (w 0xd5400140138012 0x205c0d180110016 0x87c3418088802b 0xa3c7bc80fb19c2) (w 0x440008313020e 0xc00282e305be 0x4943c340118ca6 0x444c981670cea)) (q (w 0xb8c16f81cf102e 0x1400a807d0006 0x256400580150396 0x4c006800104c2) (w 0x2e0048007000a 0x205c1168ee10039 0x2c001800505c6 0x9844ac800d0346))))) (q (w 0x4c40b80010012 0x14171800700d2 0x1544003800f0006 0x1aa) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h64 h66 h73 h81 h82 h113 h116 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1072 u69 69) u81 81),Z4112,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u101 Z1933 101),Z2866⟩,⟨⟨(R u7 Z343 7),Z3904,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1245 57),(R Z2220 u108 108),(R u121 Z3149 121)⟩,⟨⟨Z599,Z3973,Z599,Z599⟩,(R Z1469 u30 30),Z2394,Z3335⟩,⟨⟨Z803,Z4043,Z803,Z803⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2656,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),Z4137,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2026,(R u57 Z2927 57)⟩,⟨⟨Z446,Z3922,Z446,Z446⟩,(R (R Z1336 u82 82) u122 122),(R u44 Z2237 44),Z3231⟩,⟨⟨Z680,Z3991,Z680,Z680⟩,Z1535,(R Z2459 u64 64),Z3390⟩,⟨⟨Z878,Z4059,Z878,Z878⟩,Z1726,(R u37 Z2716 37),Z3596⟩⟩,⟨⟨⟨Z186,Z3858,Z186,Z186⟩,⟨Z1189,Z4153,Z1189,Z1189⟩,(R u57 Z2074 57),(R u57 Z3011 57)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3939,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1375,(R u101 Z2313 101),(R u128 Z3297 128)⟩,⟨⟨(R u7 Z723 7),Z4009,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1555,(R Z2562 u58 58),Z3445⟩,⟨⟨Z948,Z4077,Z948,Z948⟩,Z1813,Z2768,Z3645⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3880,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1213,Z2161,Z3052⟩,⟨⟨(R Z541 u73 73),Z3956,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1428,Z2353,(R u128 Z3313 128)⟩,⟨⟨Z774,Z4026,Z774,Z774⟩,Z1580,Z2618,Z3506⟩,⟨⟨(R Z995 u28 28),Z4095,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 Z1882 37),Z2799,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1089,Z4116,Z1089,Z1089⟩,(R u101 Z1939 101),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z366 71),Z3908,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1254 57),(R u44 Z2225 44),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z625 u5 5),Z3977,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1495,Z2415,Z3351⟩,⟨⟨(R u1 Z814 1),Z4047,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2660,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),Z4141,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2031,(R u121 Z2937 121)⟩,⟨⟨Z454,Z3926,Z454,Z454⟩,(R (R Z1340 u82 82) u122 122),(R u44 Z2241 44),(R Z3235 u64 64)⟩,⟨⟨Z701,Z3995,Z701,Z701⟩,Z1539,(R u57 Z2490 57),Z3420⟩,⟨⟨Z882,Z4063,Z882,Z882⟩,Z1734,(R u101 Z2742 101),Z3615⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3862,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1195,Z4157,Z1195,Z1195⟩,(R u121 Z2102 121),(R u57 Z3015 57)⟩,⟨⟨Z499,Z3943,Z499,Z499⟩,Z1389,Z2333,(R u128 Z3301 128)⟩,⟨⟨(R u71 Z740 71),Z4013,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1559,(R Z2567 u58 58),Z3452⟩,⟨⟨(R Z964 u81 81),Z4083,(R Z964 u81 81),(R Z964 u81 81)⟩,Z1822,Z2772,Z3663⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3884,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1222,(R Z2168 u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u44 Z555 44),Z3960,(R u44 Z555 44),(R u44 Z555 44)⟩,Z1432,Z2368,Z3318⟩,⟨⟨Z778,Z4030,Z778,Z778⟩,Z1586,(R (R Z2643 u113 113) u116 116),Z3512⟩,⟨⟨(R (R Z1019 u82 82) u116 116),Z4099,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u101 Z1890 101),Z2813,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1117,Z4124,Z1117,Z1117⟩,(R u37 (R u7 Z1974 7) 37),(R u128 Z2887 128)⟩,⟨⟨Z386,Z3912,Z386,Z386⟩,Z1288,(R u44 Z2229 44),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3982,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1527,(R u44 Z2436 44),Z3373⟩,⟨⟨Z865,Z4051,Z865,Z865⟩,(R u37 (R u1 Z1672 1) 37),Z2664,Z3570⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨(R u71 Z1171 71),Z4145,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2054,(R u121 Z2944 121)⟩,⟨⟨Z459,Z3930,Z459,Z459⟩,(R Z1362 u28 28),Z2276,(R u128 Z3247 128)⟩,⟨⟨(R u7 Z707 7),Z3999,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1544,(R u57 Z2503 57),Z3427⟩,⟨⟨Z919,Z4067,Z919,Z919⟩,(R Z1760 u66 66),Z2757,Z3619⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3868,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1199,Z4161,Z1199,Z1199⟩,Z2124,(R u121 Z3028 121)⟩,⟨⟨Z512,Z3947,Z512,Z512⟩,Z1393,Z2341,(R u128 Z3305 128)⟩,⟨⟨(R u71 Z749 71),Z4017,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1564,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3470⟩,⟨⟨Z971,Z4087,Z971,Z971⟩,Z1848,Z2778,Z3670⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3896,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1226,(R u44 Z2177 44),(R u57 Z3116 57)⟩,⟨⟨Z573,Z3964,Z573,Z573⟩,Z1436,Z2375,Z3323⟩,⟨⟨Z790,Z4034,Z790,Z790⟩,Z1591,Z2648,Z3524⟩,⟨⟨Z1023,Z4103,Z1023,Z1023⟩,(R u37 Z1906 37),Z2824,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3811,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),Z4133,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z398 1),Z3916,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1312 u28 28) u58 58),(R u44 Z2233 44),(R Z3209 u122 122)⟩,⟨⟨(R Z675 u30 30),Z3986,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1531,(R u44 Z2442 44),Z3384⟩,⟨⟨Z873,Z4055,Z873,Z873⟩,(R u101 (R u65 Z1698 65) 101),Z2700,Z3577⟩⟩,⟨⟨⟨Z161,Z3841,Z161,Z161⟩,⟨Z1182,Z4149,Z1182,Z1182⟩,Z2061,(R u57 Z3001 57)⟩,⟨⟨Z479,Z3934,Z479,Z479⟩,(R Z1366 u28 28),(R u37 Z2287 37),(R u128 Z3293 128)⟩,⟨⟨(R u7 Z716 7),Z4004,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1550,Z2548,Z3437⟩,⟨⟨Z935,Z4073,Z935,Z935⟩,Z1773,Z2764,Z3635⟩⟩,⟨⟨⟨Z293,Z3876,Z293,Z293⟩,⟨Z1203,Z4165,Z1203,Z1203⟩,Z2135,(R u121 Z3038 121)⟩,⟨⟨Z526,Z3952,Z526,Z526⟩,Z1424,Z2346,(R u128 Z3309 128)⟩,⟨⟨Z764,Z4021,Z764,Z764⟩,Z1569,Z2607,Z3495⟩,⟨⟨Z982,Z4091,Z982,Z982⟩,(R (R Z1869 u108 108) u116 116),Z2790,Z3692⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3900,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1235,Z2214,(R u121 Z3132 121)⟩,⟨⟨(R Z595 u108 108),Z3968,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1440,Z2382,Z3327⟩,⟨⟨Z797,Z4038,Z797,Z797⟩,Z1603,Z2652,Z3531⟩,⟨⟨(R Z1046 u5 5),Z4108,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1912 37),Z2839,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z4113,Z1076,Z1076⟩,(R u101 Z1936 101),Z2869⟩,⟨⟨(R u7 Z344 7),Z3905,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1248 57),(R Z2221 u108 108),(R u121 Z3150 121)⟩,⟨⟨Z602,Z3974,Z602,Z602⟩,(R Z1470 u30 30),Z2401,Z3337⟩,⟨⟨Z807,Z4044,Z807,Z807⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2657,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z4138,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2027,(R u57 Z2928 57)⟩,⟨⟨Z450,Z3923,Z450,Z450⟩,(R Z1337 u122 122),(R u44 Z2238 44),(R Z3232 u64 64)⟩,⟨⟨Z694,Z3992,Z694,Z694⟩,Z1536,(R u128 Z2464 128),Z3395⟩,⟨⟨Z879,Z4060,Z879,Z879⟩,Z1728,Z2722,Z3610⟩⟩,⟨⟨⟨Z187,Z3859,Z187,Z187⟩,⟨Z1191,Z4154,Z1191,Z1191⟩,Z2086,(R u57 Z3012 57)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3940,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1377,(R u101 Z2317 101),(R u128 Z3298 128)⟩,⟨⟨(R u7 Z725 7),Z4010,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1556,(R Z2563 u58 58),Z3446⟩,⟨⟨Z950,Z4078,Z950,Z950⟩,Z1814,Z2769,Z3651⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3881,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1215,(R (R Z2164 u108 108) u122 122),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z546,Z3957,Z546,Z546⟩,Z1429,Z2361,(R u128 Z3314 128)⟩,⟨⟨Z775,Z4027,Z775,Z775⟩,Z1583,Z2619,Z3508⟩,⟨⟨(R Z996 u28 28),Z4096,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 Z1883 37),Z2806,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1097 u30 30),Z4118,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u37 (R u7 Z1962 7) 37),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z367 71),Z3909,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1265 121),(R u44 Z2226 44),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z628,Z3978,Z628,Z628⟩,Z1496,Z2420,Z3352⟩,⟨⟨(R u1 Z817 1),Z4048,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1653,Z2661,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),Z4142,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2033,(R u121 Z2938 121)⟩,⟨⟨Z456,Z3927,Z456,Z456⟩,Z1341,(R u44 Z2242 44),(R Z3236 u64 64)⟩,⟨⟨Z702,Z3996,Z702,Z702⟩,Z1540,(R u57 Z2493 57),Z3422⟩,⟨⟨Z884,Z4064,Z884,Z884⟩,Z1749,Z2753,Z3616⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z1196,Z4158,Z1196,Z1196⟩,Z2117,Z3024⟩,⟨⟨Z503,Z3944,Z503,Z503⟩,Z1390,Z2335,(R u128 Z3302 128)⟩,⟨⟨(R u71 Z742 71),Z4014,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1560,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3456⟩,⟨⟨(R Z966 u81 81),Z4084,(R Z966 u81 81),(R Z966 u81 81)⟩,Z1831,Z2773,Z3665⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3885,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1223,(R (R Z2169 u108 108) u122 122),(R u57 Z3110 57)⟩,⟨⟨(R u44 Z559 44),Z3961,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1433,Z2371,Z3319⟩,⟨⟨Z780,Z4031,Z780,Z780⟩,Z1588,(R (R Z2644 u113 113) u116 116),Z3515⟩,⟨⟨(R (R Z1020 u82 82) u116 116),Z4100,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,(R u101 Z1898 101),Z2815,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3792,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1123 u82 82),Z4126,(R Z1123 u82 82),(R Z1123 u82 82)⟩,(R u101 (R u71 Z1988 71) 101),(R Z2908 u116 116)⟩,⟨⟨(R u1 Z389 1),Z3913,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1309 u28 28) u30 30),(R u44 Z2230 44),(R u128 Z3198 128)⟩,⟨⟨Z652,Z3983,Z652,Z652⟩,Z1528,Z2437,Z3375⟩,⟨⟨Z866,Z4052,Z866,Z866⟩,(R u37 (R u1 Z1677 1) 37),Z2665,Z3572⟩⟩,⟨⟨⟨Z155,Z3833,Z155,Z155⟩,⟨(R u71 Z1172 71),Z4146,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2055,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z460,Z3931,Z460,Z460⟩,(R Z1363 u28 28),(R u37 Z2278 37),Z3263⟩,⟨⟨(R u7 Z710 7),Z4000,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1545,Z2511,Z3428⟩,⟨⟨Z922,Z4070,Z922,Z922⟩,(R Z1761 u66 66),Z2758,Z3620⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3873,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1200,Z4162,Z1200,Z1200⟩,(R u44 Z2128 44),(R u121 Z3029 121)⟩,⟨⟨Z515,Z3948,Z515,Z515⟩,Z1421,Z2342,(R u128 Z3306 128)⟩,⟨⟨(R u71 Z751 71),Z4018,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1565,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3472⟩,⟨⟨Z973,Z4088,Z973,Z973⟩,(R (R Z1865 u108 108) u116 116),Z2784,Z3689⟩⟩,⟨⟨⟨Z334,Z3897,Z334,Z334⟩,Z1227,Z2183,(R u57 Z3117 57)⟩,⟨⟨Z575,Z3965,Z575,Z575⟩,Z1437,Z2376,Z3324⟩,⟨⟨Z791,Z4035,Z791,Z791⟩,Z1592,Z2649,Z3525⟩,⟨⟨Z1028,Z4105,Z1028,Z1028⟩,(R u37 Z1908 37),Z2829,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),Z4134,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2011,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z402 1),Z3919,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1313 u30 30) u58 58),(R u44 Z2234 44),Z3211⟩,⟨⟨(R Z676 u30 30),Z3987,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1532,Z2444,Z3385⟩,⟨⟨Z875,Z4056,Z875,Z875⟩,(R u101 (R u65 Z1703 65) 101),(R u37 Z2703 37),Z3579⟩⟩,⟨⟨⟨Z163,Z3853,Z163,Z163⟩,⟨Z1184,Z4150,Z1184,Z1184⟩,Z2064,(R u57 Z3002 57)⟩,⟨⟨Z482,Z3935,Z482,Z482⟩,Z1369,(R u37 Z2291 37),(R u128 Z3294 128)⟩,⟨⟨(R u7 Z719 7),Z4005,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1552,Z2554,Z3439⟩,⟨⟨Z938,Z4074,Z938,Z938⟩,Z1787,Z2765,Z3639⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3877,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1205,Z4166,Z1205,Z1205⟩,(R Z2142 u58 58),(R u121 Z3039 121)⟩,⟨⟨Z529,Z3953,Z529,Z529⟩,Z1425,Z2348,(R u128 Z3310 128)⟩,⟨⟨Z768,Z4022,Z768,Z768⟩,Z1571,Z2615,Z3500⟩,⟨⟨(R Z991 u28 28),Z4092,(R Z991 u28 28),(R Z991 u28 28)⟩,(R (R Z1870 u108 108) u116 116),Z2792,Z3696⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3901,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1239 57),(R Z2217 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R Z596 u108 108),Z3969,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1441,Z2385,Z3328⟩,⟨⟨Z798,Z4039,Z798,Z798⟩,Z1606,Z2653,Z3534⟩,⟨⟨(R Z1049 u5 5),Z4109,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u37 Z1913 37),Z2856,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z4114,Z1077,Z1077⟩,(R u101 Z1937 101),Z2875⟩,⟨⟨Z360,Z3906,Z360,Z360⟩,(R u57 Z1250 57),Z2222,Z3158⟩,⟨⟨Z615,Z3975,Z615,Z615⟩,Z1473,Z2404,Z3339⟩,⟨⟨Z808,Z4045,Z808,Z808⟩,(R (R Z1630 u30 30) u64 64),Z2658,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z4139,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2028,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z451,Z3924,Z451,Z451⟩,(R (R Z1338 u82 82) u122 122),(R u44 Z2239 44),(R Z3233 u64 64)⟩,⟨⟨Z697,Z3993,Z697,Z697⟩,Z1537,(R u128 Z2469 128),Z3397⟩,⟨⟨Z880,Z4061,Z880,Z880⟩,Z1729,(R u101 Z2729 101),Z3613⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3860,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1193,Z4155,Z1193,Z1193⟩,(R u121 Z2093 121),(R u57 Z3013 57)⟩,⟨⟨Z493,Z3941,Z493,Z493⟩,Z1384,Z2329,(R u128 Z3299 128)⟩,⟨⟨(R u71 Z736 71),Z4011,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1557,(R Z2565 u58 58),Z3447⟩,⟨⟨Z952,Z4079,Z952,Z952⟩,Z1817,Z2770,Z3658⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3882,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1219,(R (R Z2166 u108 108) u122 122),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨Z547,Z3958,Z547,Z547⟩,Z1430,Z2362,(R u128 Z3315 128)⟩,⟨⟨Z776,Z4028,Z776,Z776⟩,Z1584,(R (R Z2641 u113 113) u116 116),Z3509⟩,⟨⟨(R Z1017 u82 82),Z4097,(R Z1017 u82 82),(R Z1017 u82 82)⟩,(R u37 Z1885 37),Z2808,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3784,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R Z1098 u30 30),Z4120,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u37 (R u7 Z1971 7) 37),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z368 71),Z3910,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1268 121),(R u44 Z2227 44),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z635,Z3980,Z635,Z635⟩,Z1497,Z2432,Z3353⟩,⟨⟨(R u1 Z823 1),Z4049,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1659,Z2662,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),Z4143,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2034,(R u121 Z2940 121)⟩,⟨⟨Z457,Z3928,Z457,Z457⟩,Z1358,(R u44 Z2243 44),(R u128 Z3245 128)⟩,⟨⟨Z704,Z3997,Z704,Z704⟩,Z1542,(R u57 Z2497 57),Z3424⟩,⟨⟨Z887,Z4065,Z887,Z887⟩,Z1752,Z2754,Z3617⟩⟩,⟨⟨⟨Z261,Z3864,Z261,Z261⟩,⟨Z1197,Z4159,Z1197,Z1197⟩,(R u44 Z2118 44),(R u121 Z3026 121)⟩,⟨⟨Z505,Z3945,Z505,Z505⟩,Z1391,Z2336,(R u128 Z3303 128)⟩,⟨⟨(R u71 Z746 71),Z4015,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1562,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3458⟩,⟨⟨(R Z969 u81 81),Z4085,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u44 Z1833 44),Z2776,Z3666⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3886,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1224,Z2170,(R u57 Z3111 57)⟩,⟨⟨(R u44 Z564 44),Z3962,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1434,Z2373,Z3321⟩,⟨⟨Z785,Z4032,Z785,Z785⟩,Z1589,(R Z2645 u116 116),Z3519⟩,⟨⟨(R Z1021 u116 116),Z4101,(R Z1021 u116 116),(R Z1021 u116 116)⟩,(R u101 Z1899 101),Z2817,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1127 u82 82),Z4128,(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z392 1),Z3914,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u44 Z2231 44),(R u128 Z3199 128)⟩,⟨⟨Z653,Z3984,Z653,Z653⟩,Z1529,Z2439,Z3380⟩,⟨⟨Z868,Z4053,Z868,Z868⟩,(R u37 (R u1 Z1678 1) 37),Z2666,Z3574⟩⟩,⟨⟨⟨Z158,Z3835,Z158,Z158⟩,⟨(R u71 Z1174 71),Z4147,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2056,Z2999⟩,⟨⟨Z462,Z3932,Z462,Z462⟩,(R Z1364 u28 28),(R u37 Z2281 37),(R u128 Z3291 128)⟩,⟨⟨(R u7 Z713 7),Z4001,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1546,Z2541,Z3433⟩,⟨⟨Z924,Z4071,Z924,Z924⟩,(R Z1763 u66 66),Z2760,Z3632⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3874,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1201,Z4163,Z1201,Z1201⟩,(R u44 Z2130 44),(R u121 Z3036 121)⟩,⟨⟨Z519,Z3949,Z519,Z519⟩,Z1422,Z2343,(R u128 Z3307 128)⟩,⟨⟨Z758,Z4019,Z758,Z758⟩,Z1566,Z2594,Z3473⟩,⟨⟨Z974,Z4089,Z974,Z974⟩,(R Z1866 u108 108),Z2786,Z3690⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3898,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1232,Z2188,(R u57 Z3118 57)⟩,⟨⟨Z593,Z3966,Z593,Z593⟩,Z1438,Z2379,Z3325⟩,⟨⟨Z795,Z4036,Z795,Z795⟩,Z1594,Z2650,Z3528⟩,⟨⟨Z1032,Z4106,Z1032,Z1032⟩,(R u37 Z1909 37),Z2832,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),Z4135,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2023,(R u57 Z2924 57)⟩,⟨⟨Z440,Z3920,Z440,Z440⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u44 Z2235 44),Z3225⟩,⟨⟨(R Z677 u30 30),Z3988,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1533,(R u44 Z2446 44),Z3386⟩,⟨⟨Z876,Z4057,Z876,Z876⟩,Z1712,(R u37 Z2710 37),Z3589⟩⟩,⟨⟨⟨Z184,Z3854,Z184,Z184⟩,⟨Z1186,Z4151,Z1186,Z1186⟩,(R u57 Z2067 57),(R u57 Z3003 57)⟩,⟨⟨Z485,Z3936,Z485,Z485⟩,Z1372,(R u101 Z2304 101),(R u128 Z3295 128)⟩,⟨⟨(R u7 Z720 7),Z4006,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1553,Z2557,Z3441⟩,⟨⟨Z940,Z4075,Z940,Z940⟩,Z1791,Z2766,Z3641⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3878,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1210,Z4167,Z1210,Z1210⟩,Z2148,(R u121 Z3040 121)⟩,⟨⟨Z538,Z3954,Z538,Z538⟩,Z1426,Z2349,(R u128 Z3311 128)⟩,⟨⟨Z770,Z4023,Z770,Z770⟩,Z1572,Z2616,Z3501⟩,⟨⟨(R Z992 u28 28),Z4093,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 Z1874 37),Z2794,Z3699⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3902,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1242 57),(R Z2218 u108 108),(R u121 Z3142 121)⟩,⟨⟨(R Z597 u108 108),Z3971,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1442,Z2388,Z3331⟩,⟨⟨Z801,Z4041,Z801,Z801⟩,Z1614,Z2654,Z3545⟩,⟨⟨Z1051,Z4110,Z1051,Z1051⟩,(R u37 Z1915 37),Z2859,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1080,Z4115,Z1080,Z1080⟩,(R u101 Z1938 101),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z365 71),Z3907,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1251 57),(R u44 Z2224 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),Z3976,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1494,Z2414,Z3341⟩,⟨⟨Z810,Z4046,Z810,Z810⟩,(R (R Z1631 u28 28) u64 64),Z2659,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z4140,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2030,(R u121 Z2935 121)⟩,⟨⟨Z452,Z3925,Z452,Z452⟩,(R (R Z1339 u82 82) u122 122),(R u44 Z2240 44),(R Z3234 u64 64)⟩,⟨⟨Z699,Z3994,Z699,Z699⟩,Z1538,(R Z2483 u108 108),Z3412⟩,⟨⟨Z881,Z4062,Z881,Z881⟩,Z1732,(R u101 Z2736 101),Z3614⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3861,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1194,Z4156,Z1194,Z1194⟩,(R u121 Z2096 121),(R u57 Z3014 57)⟩,⟨⟨Z496,Z3942,Z496,Z496⟩,Z1388,Z2332,(R u128 Z3300 128)⟩,⟨⟨(R u71 Z739 71),Z4012,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1558,(R Z2566 u58 58),Z3449⟩,⟨⟨Z961,Z4080,Z961,Z961⟩,Z1818,Z2771,Z3661⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3883,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1221,(R (R Z2167 u108 108) u122 122),Z3105⟩,⟨⟨(R u44 Z550 44),Z3959,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1431,Z2367,Z3317⟩,⟨⟨Z777,Z4029,Z777,Z777⟩,Z1585,(R (R Z2642 u113 113) u116 116),Z3510⟩,⟨⟨(R (R Z1018 u82 82) u116 116),Z4098,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,(R u37 (R Z1888 u5 5) 37),Z2811,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3787,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1102 u30 30),Z4122,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u37 (R u7 Z1973 7) 37),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z370 71),Z3911,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1274 121),(R u44 Z2228 44),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3981,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1499,Z2435,Z3372⟩,⟨⟨(R u1 Z827 1),Z4050,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u37 (R u1 Z1666 1) 37),Z2663,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z4144,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2051,(R u121 Z2941 121)⟩,⟨⟨Z458,Z3929,Z458,Z458⟩,Z1359,(R u44 Z2244 44),(R u128 Z3246 128)⟩,⟨⟨Z705,Z3998,Z705,Z705⟩,Z1543,(R u57 Z2499 57),Z3425⟩,⟨⟨Z917,Z4066,Z917,Z917⟩,Z1755,Z2755,Z3618⟩⟩,⟨⟨⟨Z264,Z3866,Z264,Z264⟩,⟨Z1198,Z4160,Z1198,Z1198⟩,(R u44 Z2121 44),(R u121 Z3027 121)⟩,⟨⟨Z509,Z3946,Z509,Z509⟩,Z1392,Z2339,(R u128 Z3304 128)⟩,⟨⟨(R u71 Z748 71),Z4016,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1563,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3469⟩,⟨⟨Z970,Z4086,Z970,Z970⟩,Z1841,Z2777,Z3668⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3895,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1225,(R u44 Z2171 44),(R u57 Z3112 57)⟩,⟨⟨(R Z567 u28 28),Z3963,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1435,Z2374,Z3322⟩,⟨⟨Z787,Z4033,Z787,Z787⟩,Z1590,(R Z2646 u113 113),Z3522⟩,⟨⟨(R (R Z1022 u82 82) u116 116),Z4102,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,(R u101 (R Z1904 u69 69) 101),Z2821,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u82 82),Z4132,(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z396 1),Z3915,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u44 Z2232 44),(R u128 Z3200 128)⟩,⟨⟨Z656,Z3985,Z656,Z656⟩,Z1530,(R u44 Z2440 44),Z3382⟩,⟨⟨Z869,Z4054,Z869,Z869⟩,(R u101 (R u65 Z1692 65) 101),Z2667,Z3575⟩⟩,⟨⟨⟨Z160,Z3837,Z160,Z160⟩,⟨(R u71 Z1175 71),Z4148,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2058,(R u57 Z3000 57)⟩,⟨⟨Z478,Z3933,Z478,Z478⟩,(R Z1365 u28 28),(R u37 Z2285 37),(R u128 Z3292 128)⟩,⟨⟨(R u7 Z714 7),Z4003,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1548,Z2542,Z3434⟩,⟨⟨Z926,Z4072,Z926,Z926⟩,Z1765,Z2762,Z3633⟩⟩,⟨⟨⟨Z287,Z3875,Z287,Z287⟩,⟨Z1202,Z4164,Z1202,Z1202⟩,(R u44 Z2132 44),(R u121 Z3037 121)⟩,⟨⟨Z525,Z3951,Z525,Z525⟩,Z1423,Z2345,(R u128 Z3308 128)⟩,⟨⟨Z761,Z4020,Z761,Z761⟩,Z1568,Z2601,Z3488⟩,⟨⟨Z977,Z4090,Z977,Z977⟩,(R (R Z1868 u108 108) u116 116),Z2788,Z3691⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3899,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1233,Z2196,(R u57 Z3124 57)⟩,⟨⟨(R Z594 u108 108),Z3967,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1439,Z2380,Z3326⟩,⟨⟨Z796,Z4037,Z796,Z796⟩,Z1595,Z2651,Z3530⟩,⟨⟨(R Z1044 u5 5),Z4107,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u37 Z1911 37),Z2837,Z3756⟩⟩⟩,⟨⟨⟨⟨Z88,Z3822,Z88,Z88⟩,⟨(R u7 Z1139 7),Z4136,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2025,(R u57 Z2925 57)⟩,⟨⟨Z443,Z3921,Z443,Z443⟩,Z1326,(R u44 Z2236 44),Z3230⟩,⟨⟨(R Z678 u30 30),Z3990,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1534,(R u44 Z2448 44),Z3388⟩,⟨⟨Z877,Z4058,Z877,Z877⟩,Z1724,(R u37 Z2712 37),Z3591⟩⟩,⟨⟨⟨Z185,Z3855,Z185,Z185⟩,⟨Z1187,Z4152,Z1187,Z1187⟩,(R u57 Z2070 57),(R u57 Z3010 57)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3938,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1374,(R u101 Z2307 101),(R u128 Z3296 128)⟩,⟨⟨(R u7 Z722 7),Z4008,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1554,Z2560,Z3443⟩,⟨⟨Z943,Z4076,Z943,Z943⟩,Z1799,Z2767,Z3644⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3879,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1212,Z2152,(R u121 Z3041 121)⟩,⟨⟨(R Z540 u73 73),Z3955,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1427,Z2351,(R u128 Z3312 128)⟩,⟨⟨Z772,Z4025,Z772,Z772⟩,Z1579,Z2617,Z3505⟩,⟨⟨(R Z994 u28 28),Z4094,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1875 37),Z2797,Z3701⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3903,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1244 57),(R Z2219 u108 108),(R u121 Z3144 121)⟩,⟨⟨(R Z598 u108 108),Z3972,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1447,Z2392,Z3333⟩,⟨⟨Z802,Z4042,Z802,Z802⟩,(R (R Z1627 u28 28) u30 30),Z2655,Z3547⟩,⟨⟨Z1058,Z4111,Z1058,Z1058⟩,(R u101 Z1932 101),Z2863,Z3764⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
