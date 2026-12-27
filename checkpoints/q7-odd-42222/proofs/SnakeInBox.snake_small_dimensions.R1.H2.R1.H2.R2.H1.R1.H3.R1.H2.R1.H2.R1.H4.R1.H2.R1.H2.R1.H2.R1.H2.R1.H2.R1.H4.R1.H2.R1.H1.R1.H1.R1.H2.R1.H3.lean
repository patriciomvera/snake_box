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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 7449468967) (lf 123159664394326) (lf 7449468967) (lf 7449468967)) (lf 15906611405) (lf 140203907735727)) (node (node (lf 11879587985) (lf 1695879) (lf 11879587985) (lf 11879587985)) (lf 12349513876) (lf 6510272585) (lf 140754200477880)) (node (node (lf 88521223397517) (lf 13892911144) (lf 88521223397517) (lf 88521223397517)) (lf 8389140525) (lf 69825364418591) (lf 141303419248833)) (node (node (lf 55528894308389) (lf 126456320278586) (lf 55528894308389) (lf 55528894308389)) (lf 811075) (lf 66528037642343) (lf 3326257))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (node (lf 62125695688745) (lf 138553766936676) (lf 62125695688745) (lf 62125695688745)) (lf 101553310987325458780586000) (lf 132507192107185)) (node (node (lf 46732801122309) (lf 17046757502) (lf 46732801122309) (lf 46732801122309)) (lf 9076653869361651925142) (lf 1794139) (lf 17114816747)) (node (node (lf 12819112095) (lf 116559775957036) (lf 12819112095) (lf 12819112095)) (lf 69823350956063) (lf 53332689952801) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 13423370312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1026937276964839618) (lf 7449960491) (lf 3244349))) (node (node (node (lf 900812294115631238) (lf 3375485) (lf 900812294115631238) (lf 900812294115631238)) (lf 132504104607919) (lf 14430150867) (lf 13651140118577370775602)) (node (node (lf 84023517438318590189256710) (lf 125354526933016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136902151184565) (lf 68725987057741) (lf 14093884496544902529086)) (node (node (lf 35736342700049) (lf 123157382692916) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117047) (lf 6778806307) (lf 3490065)) (node (node (lf 97318121824393) (lf 16644595832) (lf 97318121824393) (lf 97318121824393)) (lf 114912455598217) (lf 68726792429645) (lf 3211591))) (node (node (node (lf 1433735) (lf 11275395112) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 1761367) (lf 7986798679)) (node (node (lf 101715094462601) (lf 117658213859356) (lf 101715094462601) (lf 101715094462601)) (lf 1126004372998078618) (lf 123709890863261) (lf 141304359002305)) (node (node (lf 123705863938193) (lf 125356540198966) (lf 123705863938193) (lf 123705863938193)) (lf 141300197744825) (lf 15839568068) (lf 3227941)) (node (node (lf 7315234853) (lf 15033172047) (lf 7315234853) (lf 7315234853)) (lf 1794243) (lf 9298240007368016167116) (lf 3490133)))) (node (node (node (node (lf 1589382) (lf 3424615) (lf 1589382) (lf 1589382)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 647239) (lf 9372026984762365821102)) (node (node (lf 1543675923) (lf 14362402902) (lf 1543675923) (lf 1543675923)) (lf 11437512784544503578662) (lf 5839069209) (lf 2056315)) (node (node (lf 990879889489084564) (lf 125355600674856) (lf 990879889489084564) (lf 990879889489084564)) (lf 8389042205) (lf 123710025162911) (lf 9482770506746634698944)) (node (node (lf 88253503491431971867082756) (lf 12885450816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1613893) (lf 66527500754985) (lf 3473717))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 138553901154406) (lf 62125695672361) (lf 62125695672361)) (lf 132506252353737) (lf 9445818464107209818288)) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719541) (lf 14967087323) (lf 16846119099)) (node (node (lf 14966579355) (lf 126455380754476) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 141302345490653) (lf 3547567)) (node (node (lf 127005875364007) (lf 14228676692) (lf 127005875364007) (lf 127005875364007)) (lf 127008023060679) (lf 16040943787) (lf 3350935))) (node (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766673) (lf 46734814781461) (lf 2056403)) (node (node (lf 118209782210711) (lf 138548666662936) (lf 118209782210711) (lf 118209782210711)) (lf 106115288604825) (lf 68725718556701) (lf 141304358887615)) (node (node (lf 87046200935750735069642768) (lf 136351522422836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105015911309471) (lf 1876069) (lf 3277079)) (node (node (lf 828759099802173576) (lf 116561655005256) (lf 828759099802173576) (lf 828759099802173576)) (lf 114362699792520) (lf 132507057873125) (lf 3162443))) (node (node (node (lf 2214731785) (lf 12214255623) (lf 2214731785) (lf 2214731785)) (lf 12282405043) (lf 5839052823) (lf 16712130791)) (node (node (lf 828750302635278484) (lf 131951865233436) (lf 828750302635278484) (lf 828750302635278484)) (lf 4362559517) (lf 139103053652125) (lf 141304358904033)) (node (node (lf 123708011454617) (lf 138550679928886) (lf 123708011454617) (lf 123708011454617)) (lf 106115288670369) (lf 108203214755541699262988326) (lf 3375401)) (node (node (lf 130304007577741) (lf 16107044943) (lf 130304007577741) (lf 130304007577741)) (lf 5436448837) (lf 62129856929895) (lf 3244383)))) (node (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 126458870415456) (lf 16040452267) (lf 16040452267)) (lf 1695943) (lf 13577312605488510992464)) (node (node (lf 29138736029715) (lf 15301927012) (lf 29138736029715) (lf 29138736029715)) (lf 101717107957927) (lf 6510256153) (lf 8389615675)) (node (node (lf 2214846487) (lf 138549740404776) (lf 2214846487) (lf 2214846487)) (lf 11658900732827557789724) (lf 140202699579551) (lf 3195139)) (node (node (lf 30239321546787) (lf 117660629778496) (lf 30239321546787) (lf 30239321546787)) (lf 55531042086981) (lf 62129454227497) (lf 3408183))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 40134926016521) (lf 40134926016521)) (node (lf 62126769446953) (lf 139654083887216) (lf 62126769446953) (lf 62126769446953)) (lf 8855446076609906966728) (lf 974947)) (node (node (lf 116560313417877) (lf 10201096216) (lf 116560313417877) (lf 116560313417877)) (lf 106115288719529) (lf 14967070931) (lf 1153060609606910172)) (node (node (lf 8191210140627843104918) (lf 100067638165556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 96111964126363120197550110) (lf 1153045214564942032) (lf 3326217)) (node (node (lf 1384489) (lf 15033983072) (lf 1384489) (lf 1384489)) (lf 1646665) (lf 68726792478821) (lf 3473729))) (node (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (lf 132504104607913) (lf 12544200348022960848916) (lf 2023543)) (node (node (lf 1253401) (lf 98966515908636) (lf 1253401) (lf 1253401)) (lf 7084382990303170461848) (lf 123709890977949) (lf 9445881521099734106302)) (node (node (lf 123705863954589) (lf 105565330604086) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833775) (lf 13134568226422340206628) (lf 3195163)) (node (node (lf 10994736874783114616866) (lf 126457259802696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 745539) (lf 139104127639725) (lf 3342667))) (node (node (node (lf 5436088337) (lf 12885426183) (lf 5436088337) (lf 5436088337)) (lf 1482805) (lf 1108007568553951382) (lf 17114783959)) (node (node (lf 10404368998033204142098) (lf 94569274638376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389091381) (lf 9298167940976811278492) (lf 141304224751841)) (node (node (lf 87650737709102135901454371) (lf 13087752250) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1153027620231119008) (lf 130857387475110) (lf 3506473)) (node (node (lf 129753983303820) (lf 117661971955796) (lf 129753983303820) (lf 129753983303820)) (lf 7315628109) (lf 69826572574767) (lf 3440993)))) (node (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (node (lf 8781505959783715651750) (lf 139653010145376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 46732801155093) (lf 16107233392) (lf 46732801155093) (lf 46732801155093)) (lf 135802102669463) (lf 8120967241) (lf 17114833147)) (node (node (lf 6375596055) (lf 11543273516) (lf 6375596055) (lf 6375596055)) (lf 35738356211759) (lf 1843297) (lf 3285391)) (node (node (lf 56628540137507) (lf 131954281152576) (lf 56628540137507) (lf 56628540137507)) (lf 125908377215173) (lf 66528037642313) (lf 3359035))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (lf 97318524526761) (lf 5839167571) (lf 1007699)) (node (node (lf 47832447000599) (lf 13892780056) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297257) (lf 53332555816989) (lf 140754468831452)) (node (node (lf 53330676293663) (lf 13087703092) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405471) (lf 1153045214564843680) (lf 3244303)) (node (node (lf 89464347790445215167578120) (lf 15436636262) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 44535120437257) (lf 62129722662957) (lf 3178821))) (node (node (node (lf 1187975) (lf 10200743943) (lf 1187975) (lf 1187975)) (lf 1466419) (lf 120960574963860) (lf 8121147447)) (node (node (lf 2214797321) (lf 10469531676) (lf 2214797321) (lf 2214797321)) (lf 94905178124557991190806554) (lf 123709890928845) (lf 9408965512754617893054)) (node (node (lf 88521223381137) (lf 13893025846) (lf 88521223381137) (lf 88521223381137)) (lf 1581121) (lf 15839568068) (lf 3277089)) (node (node (lf 128654538801323) (lf 139651399532616) (lf 128654538801323) (lf 128654538801323)) (lf 1679555) (lf 139104396091565) (lf 3260753))) (node (node (node (lf 14026940557) (lf 1597575) (lf 14026940557) (lf 14026940557)) (lf 12349513906) (lf 6510272597) (lf 16577650871)) (node (node (lf 119859250970779) (lf 105564391079976) (lf 119859250970779) (lf 119859250970779)) (lf 4362510381) (lf 69825498701915) (lf 141304224555201)) (node (node (lf 29140078370853) (lf 116560715481146) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 62129454243941) (lf 3309867)) (node (node (lf 4228259887) (lf 131955623329876) (lf 4228259887) (lf 4228259887)) (lf 14027432077) (lf 110621361574202983892762670) (lf 3342691))))) (node (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 7449600047) (lf 125358687682646) (lf 7449600047) (lf 7449600047)) (lf 14832738445) (lf 140203773485287)) (node (node (lf 14027071633) (lf 14227767303) (lf 14027071633) (lf 14027071633)) (lf 1499191) (lf 8120967255) (lf 140754200477880)) (node (node (lf 121506572230805) (lf 116559507521576) (lf 121506572230805) (lf 121506572230805)) (lf 8389140509) (lf 105784551419033653416149022) (lf 9482770506747171700960)) (node (node (lf 55528088969221) (lf 131953878499386) (lf 55528088969221) (lf 55528088969221)) (lf 1614019) (lf 62129454243913) (lf 3375413))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 62126769446959) (lf 139653278580836) (lf 62126769446959) (lf 62126769446959)) (lf 123709085556937) (lf 132507057660081)) (node (node (lf 99516339658901) (lf 85772107743256) (lf 99516339658901) (lf 99516339658901)) (lf 9076626847213796245654) (lf 6376104027) (lf 17114816731)) (node (node (lf 14966595743) (lf 117659287601196) (lf 14966595743) (lf 14966595743)) (lf 34638576148527) (lf 6510321745) (lf 3482023)) (node (node (lf 100617059377319) (lf 1597519) (lf 100617059377319) (lf 100617059377319)) (lf 1630279) (lf 109412288176133265261609002) (lf 3277117))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (lf 106114751766697) (lf 14698586323) (lf 2056439)) (node (node (lf 100615985504407) (lf 126454038577176) (lf 100615985504407) (lf 100615985504407)) (lf 101716973658265) (lf 53332555702301) (lf 14093884496544902398014)) (node (node (lf 53328528744465) (lf 125356405981236) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117039) (lf 7181492323) (lf 3490067)) (node (node (lf 828759099802173576) (lf 16912449603) (lf 828759099802173576) (lf 828759099802173576)) (lf 114362699792580) (lf 68726792429613) (lf 3227975))) (node (node (node (lf 1433759) (lf 11543830572) (lf 1433759) (lf 1433759)) (lf 3691405347) (lf 6376054867) (lf 7986798647)) (node (node (lf 101715094446217) (lf 123155772080156) (lf 101715094446217) (lf 101715094446217)) (lf 1126004372998013082) (lf 139103322218653) (lf 141304358969585)) (node (node (lf 123708011454621) (lf 126456051843126) (lf 123708011454621) (lf 123708011454621)) (lf 106115691323553) (lf 1892455) (lf 3227943)) (node (node (lf 90673421184014633310388236) (lf 15301640271) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1925315) (lf 8855504637150434525356) (lf 3277149)))) (node (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 778319) (lf 9372022478413690945710)) (node (node (lf 5570224147) (lf 15033171975) (lf 5570224147) (lf 5570224147)) (lf 11437512784544503578646) (lf 8120885273) (lf 8523849851)) (node (node (lf 990879889489084556) (lf 126455112319016) (lf 990879889489084556) (lf 990879889489084556)) (lf 8388976669) (lf 140202833862815) (lf 9482770504547611443392)) (node (node (lf 88255274414894044026257412) (lf 13087801408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55530505183301) (lf 57731273269289) (lf 3506485))) (node (node (node (lf 22541129293829) (lf 3539315) (lf 22541129293829) (lf 22541129293829)) (node (lf 62126769446957) (lf 139653412798566) (lf 62126769446957) (lf 62126769446957)) (lf 123709085524113) (lf 1153054011731607728)) (node (node (lf 98966516727957) (lf 100065759117336) (lf 98966516727957) (lf 98966516727957)) (lf 101717107974313) (lf 14832853203) (lf 2072701)) (node (node (lf 12819095703) (lf 131952938975276) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 123710025212065) (lf 3178761)) (node (node (lf 819750800968704134) (lf 14362001475) (lf 819750800968704134) (lf 819750800968704134)) (lf 7896134315035445444742) (lf 1941613) (lf 3375425))) (node (node (node (lf 112160656195725) (lf 3539325) (lf 112160656195725) (lf 112160656195725)) (lf 132504104607917) (lf 6241820741) (lf 2056371)) (node (node (lf 819742003801809030) (lf 139648178307096) (lf 819742003801809030) (lf 819742003801809030)) (lf 136902151184553) (lf 105180088500219139439820828) (lf 140204578693311)) (node (node (lf 87046201075363972919820304) (lf 138550545711156) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551866551) (lf 59930162520133) (lf 3326231)) (node (node (lf 101166882300040) (lf 117661166649416) (lf 101166882300040) (lf 101166882300040)) (lf 114362699776136) (lf 139104396091627) (lf 3195211))) (node (node (node (lf 3288473609) (lf 12214919222) (lf 3288473609) (lf 3288473609)) (lf 12550840499) (lf 52232641372183) (lf 16712130775)) (node (node (lf 828746454143238280) (lf 136349911810076) (lf 828746454143238280) (lf 828746454143238280)) (lf 8389140539) (lf 9298167940976811344076) (lf 141304358904001)) (node (node (lf 123708011454609) (lf 139650191573046) (lf 123708011454609) (lf 123708011454609)) (lf 141300197695665) (lf 108203214782563847118569510) (lf 3408169)) (node (node (lf 96768634470540) (lf 16107823216) (lf 96768634470540) (lf 96768634470540)) (lf 6241787981) (lf 69826572574827) (lf 3277151)))) (node (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 131956428636256) (lf 12819226791) (lf 12819226791)) (lf 1827023) (lf 13577312605488510992432)) (node (node (lf 29139004465171) (lf 15435874311) (lf 29139004465171) (lf 29139004465171)) (lf 105015777091751) (lf 8120868937) (lf 8523833451)) (node (node (lf 4228128799) (lf 139649252048936) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 8265145767599913156766) (lf 3227907)) (node (node (lf 30239724216359) (lf 123158187999296) (lf 30239724216359) (lf 30239724216359)) (lf 55531042021381) (lf 66527500738633) (lf 3424567))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695639569) (lf 138555109113976) (lf 62125695639569) (lf 62125695639569)) (lf 8855378520966094717072) (lf 974931)) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (lf 106115288719513) (lf 14967070875) (lf 140754468946156)) (node (node (lf 1318945) (lf 102266661453876) (lf 1318945) (lf 1318945)) (lf 96114251527134608856825886) (lf 1013431976714698912) (lf 3326221)) (node (node (lf 26940786663461) (lf 15301640259) (lf 26940786663461) (lf 26940786663461)) (lf 40136939708425) (lf 59930565189677) (lf 3506497))) (node (node (node (lf 385031) (lf 3441023) (lf 385031) (lf 385031)) (lf 132504104607889) (lf 117112149942421) (lf 8523817079)) (node (node (lf 13745439023113) (lf 100066027552796) (lf 13745439023113) (lf 13745439023113)) (lf 9150418326558640242840) (lf 139103053766869) (lf 9445881521099733975230)) (node (node (lf 106113677910169) (lf 12214362166) (lf 106113677910169) (lf 106113677910169)) (lf 7084410014100092207262) (lf 13134550210374361710628) (lf 3178785)) (node (node (lf 10994736881380318609451) (lf 131954818023496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 876635) (lf 139104396091621) (lf 3178833))) (node (node (node (lf 5436219409) (lf 12886007872) (lf 5436219409) (lf 5436219409)) (lf 3557072917) (lf 1108003719927611542) (lf 17114783927)) (node (node (lf 102815008792731) (lf 98967321215016) (lf 102815008792731) (lf 102815008792731)) (lf 3959791645) (lf 9298154428528259072156) (lf 141304224751809)) (node (node (lf 24741763391523) (lf 109963645616186) (lf 24741763391523) (lf 24741763391523)) (lf 1153027620231053472) (lf 135255433986214) (lf 3522857)) (node (node (lf 129754184654988) (lf 123159530176596) (lf 129754184654988) (lf 129754184654988)) (lf 14027432133) (lf 69826438324271) (lf 3490145)))) (node (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (lf 62127843418129) (lf 13577312604388730732592)) (node (node (lf 29139004465157) (lf 16644104312) (lf 29139004465157) (lf 29139004465157)) (lf 105015642742935) (lf 6510157849) (lf 16980599019)) (node (node (lf 6375858207) (lf 13087637548) (lf 6375858207) (lf 6375858207)) (lf 35738356211743) (lf 6510338141) (lf 3293443)) (node (node (lf 56628540203047) (lf 136352327729216) (lf 56628540203047) (lf 56628540203047)) (lf 125908377247941) (lf 66528037642281) (lf 3391803))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783085) (lf 6107603027) (lf 1007667)) (node (node (lf 30238650327059) (lf 116558433779736) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297241) (lf 68725718605909) (lf 2089087)) (node (node (lf 35736342732825) (lf 109963242962996) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117051) (lf 1153045214430625952) (lf 3260687)) (node (node (lf 10920940888539839889416) (lf 16107044931) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 4899512329) (lf 68727060930637) (lf 3195205))) (node (node (node (lf 1302673) (lf 10201653272) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 117112082825364) (lf 8523800679)) (node (node (lf 10330320810210796666888) (lf 13087506460) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015911211163) (lf 139103322218709) (lf 141304359002361)) (node (node (lf 106113677893785) (lf 116560447045686) (lf 106113677893785) (lf 106113677893785)) (lf 4362592305) (lf 1933541) (lf 3326241)) (node (node (lf 1417261) (lf 14227767375) (lf 1417261) (lf 1417261)) (lf 1794253) (lf 139104127590573) (lf 3342673))) (node (node (node (lf 10805715081) (lf 13422362631) (lf 10805715081) (lf 10805715081)) (lf 101167217918100) (lf 5839167561) (lf 2039929)) (node (node (lf 1286173) (lf 11274838056) (lf 1286173) (lf 1286173)) (lf 4362510365) (lf 69825498701911) (lf 141303956250849)) (node (node (lf 24741763391493) (lf 117660227125306) (lf 24741763391493) (lf 24741763391493)) (lf 565315) (lf 66527500755045) (lf 3522861)) (node (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (lf 14832738501) (lf 132507192090855) (lf 3375461))))) (node (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 11879702699) (lf 126458199326806) (lf 11879702699) (lf 11879702699)) (lf 15906480269) (lf 140203773452463)) (node (node (lf 14027202705) (lf 14228185172) (lf 14027202705) (lf 14027202705)) (lf 34638307581975) (lf 6510272537) (lf 16712122552)) (node (node (lf 121506572181645) (lf 117659019165736) (lf 121506572181645) (lf 121506572181645)) (lf 3557138461) (lf 140202833862875) (lf 9482770506747171700928)) (node (node (lf 55528894341157) (lf 138550948364346) (lf 55528894341157) (lf 55528894341157)) (lf 1630403) (lf 62129454243881) (lf 3391797))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 131956831289446) (lf 35737416605737) (lf 35737416605737)) (lf 132506252353741) (lf 1153054011731837104)) (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (lf 9076653869361651826838) (lf 6241869851) (lf 17114816699)) (node (node (lf 10671579287) (lf 123156845821996) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 12986944728738600452128) (lf 3514795)) (node (node (lf 127005338443943) (lf 1695939) (lf 127005338443943) (lf 127005338443943)) (lf 56630687899719) (lf 16040960235) (lf 3326269))) (node (node (node (lf 9887797112474236461060) (lf 3416479) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318390276241) (lf 14698602707) (lf 2023635)) (node (node (lf 118208171548823) (lf 131951596797976) (lf 118208171548823) (lf 118208171548823)) (lf 136901614280873) (lf 68725987057693) (lf 14093884496544365527102)) (node (node (lf 53330676293657) (lf 126455917625396) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117023) (lf 6913024035) (lf 3211543)) (node (node (lf 101166882300070) (lf 16913031292) (lf 101166882300070) (lf 101166882300070)) (lf 936859236700815496) (lf 110016824881924623630434348) (lf 3293511))) (node (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405331) (lf 6376054855) (lf 7986667575)) (node (node (lf 6789122479188201341064) (lf 125354795368476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4362559541) (lf 121510330736797) (lf 141304358969569)) (node (node (lf 106113677861009) (lf 131953610063926) (lf 106113677861009) (lf 106113677861009)) (lf 141300197744817) (lf 108203214782563847118798918) (lf 3309863)) (node (node (lf 97318390292621) (lf 15435874383) (lf 97318390292621) (lf 97318390292621)) (lf 1925339) (lf 9298226494919463764140) (lf 3162463)))) (node (node (node (node (lf 2483101701) (lf 3539303) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (lf 909391) (lf 1974385)) (node (node (lf 82814444134824463330082835) (lf 15033491552) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437512780695877238806) (lf 6510256201) (lf 8389615723)) (node (node (lf 990879889489035404) (lf 131952670539816) (lf 990879889489035404) (lf 990879889489035404)) (lf 11658630516849915559964) (lf 140202699612375) (lf 3162371)) (node (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 66528037642341) (lf 3522869))) (node (node (node (lf 22541666164741) (lf 3252619) (lf 22541666164741) (lf 22541666164741)) (node (lf 62125695672337) (lf 136355548954736) (lf 62125695672337) (lf 62125695672337)) (lf 132505178546321) (lf 1153054011597390000)) (node (node (lf 116558702772373) (lf 102264782405656) (lf 116558702772373) (lf 116558702772373)) (lf 101717107974297) (lf 16846135515) (lf 1711436586065690716)) (node (node (lf 14966579351) (lf 136350985551916) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 141302345474257) (lf 3211529)) (node (node (lf 1035923583082487942) (lf 14362894422) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8486430125394151096454) (lf 62129722712165) (lf 3408193))) (node (node (node (lf 112161729937549) (lf 3359103) (lf 112161729937549) (lf 112161729937549)) (lf 132503030833297) (lf 5704818709) (lf 1728691)) (node (node (lf 963857191877664902) (lf 92369446043676) (lf 963857191877664902) (lf 963857191877664902)) (lf 136902151184537) (lf 123709890978005) (lf 140203773386943)) (node (node (lf 88521357631641) (lf 139650057355316) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866543) (lf 59930162520101) (lf 3408153)) (node (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (lf 630851) (lf 132507057873069) (lf 3244363))) (node (node (node (lf 5435957257) (lf 12482723847) (lf 5435957257) (lf 5435957257)) (lf 12550856883) (lf 1108007568553951430) (lf 16712130743)) (node (node (lf 828750302635278472) (lf 138548935098396) (lf 828750302635278472) (lf 828750302635278472)) (lf 3959857197) (lf 8265136760400524181660) (lf 141304358772929)) (node (node (lf 2617548835) (lf 105565599039546) (lf 2617548835) (lf 2617548835)) (lf 869299194036617376) (lf 135255904018630) (lf 3424553)) (node (node (lf 129754184655018) (lf 16912449615) (lf 129754184655018) (lf 129754184655018)) (lf 7315529805) (lf 69826572574823) (lf 3318163)))) (node (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (lf 1958095) (lf 111225344864161882050265136)) (node (node (lf 46732801122323) (lf 15436144742) (lf 46732801122323) (lf 46732801122323)) (lf 135802505339063) (lf 5704851481) (lf 8523833435)) (node (node (lf 6375612447) (lf 98967589650476) (lf 6375612447) (lf 6375612447)) (lf 35738356244535) (lf 9371954918371161129118) (lf 3252619)) (node (node (lf 56628003282983) (lf 125357211287616) (lf 56628003282983) (lf 56628003282983)) (lf 97926090784102505085681668) (lf 66527500738601) (lf 3473719))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62126769446929) (lf 139654889193596) (lf 62126769446929) (lf 62126769446929)) (lf 8855446076609906966672) (lf 974899)) (node (node (lf 30238247673875) (lf 109961363914776) (lf 30238247673875) (lf 30238247673875)) (lf 136902151184567) (lf 1810525) (lf 140754468946140)) (node (node (lf 35736342749213) (lf 105565196386356) (lf 35736342749213) (lf 35736342749213)) (lf 106115691405495) (lf 1153045214564941984) (lf 3162383)) (node (node (lf 10920688686960707141640) (lf 15302418532) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 44535120453641) (lf 68727060930661) (lf 3522881))) (node (node (node (lf 385055) (lf 3473791) (lf 385055) (lf 385055)) (lf 8855234388183685070992) (lf 121510330671253) (lf 8121147495)) (node (node (lf 18143619768329) (lf 102265050841116) (lf 18143619768329) (lf 18143619768329)) (lf 9150449853405433495704) (lf 121510733455517) (lf 9445881521099197104318)) (node (node (lf 123705863954585) (lf 13087719478) (lf 123705863954585) (lf 123705863954585)) (lf 9371810785588751483038) (lf 13134568224772871192612) (lf 3211553)) (node (node (lf 102816082665643) (lf 136352864600136) (lf 102816082665643) (lf 102816082665643)) (lf 12175328519692063703106) (lf 132507057823917) (lf 3211601))) (node (node (node (lf 82209907429036952849055752) (lf 1597447) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1387137825643986964) (lf 1108007568553853078) (lf 16577781975)) (node (node (lf 120409073885339) (lf 100066832859176) (lf 120409073885339) (lf 120409073885339)) (lf 8389091373) (lf 9298167940976408625308) (lf 141304224686305)) (node (node (lf 55528088969251) (lf 12482895930) (lf 55528088969251) (lf 55528088969251)) (lf 9445602264933327044768) (lf 1108016365720617126) (lf 3195179)) (node (node (lf 1433647) (lf 125358553464916) (lf 1433647) (lf 1433647)) (lf 14832771277) (lf 69826438291503) (lf 3514795)))) (node (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 62125695688749) (lf 131956697071716) (lf 62125695688749) (lf 62125695688749)) (lf 62128917192777) (lf 141303419363565)) (node (node (lf 46731190509573) (lf 16912449543) (lf 46731190509573) (lf 46731190509573)) (lf 7010591510958326464662) (lf 8120967193) (lf 16980599003)) (node (node (lf 10805829787) (lf 109962706092076) (lf 10805829787) (lf 10805829787)) (lf 69823350956087) (lf 53332690051153) (lf 3326211)) (node (node (lf 88858040197222780681601030) (lf 138551351017536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 954875284611965122) (lf 62129453998121) (lf 3178813))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849709) (lf 5704933395) (lf 811091)) (node (node (lf 47832446984211) (lf 117657945423896) (lf 47832446984211) (lf 47832446984211)) (lf 106115288703145) (lf 68725987057749) (lf 69827243663455)) (node (node (lf 35736342732817) (lf 116560312827956) (lf 35736342732817) (lf 35736342732817)) (lf 106115691372719) (lf 6913040483) (lf 3293455)) (node (node (lf 10920940892388331929608) (lf 16107724912) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 110514274869385) (lf 68727060930605) (lf 3227973))) (node (node (node (lf 1433745) (lf 10470088732) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 990909030104334484) (lf 8523800663)) (node (node (lf 84122774184073) (lf 109961632350236) (lf 84122774184073) (lf 84122774184073)) (lf 855786745484361882) (lf 123709890928797) (lf 141304359002353)) (node (node (lf 123705863938201) (lf 117659958689846) (lf 123705863938201) (lf 123705863938201)) (lf 1441187619047604256) (lf 1876164) (lf 3391779)) (node (node (lf 3288703013) (lf 14228774996) (lf 3288703013) (lf 3288703013)) (lf 1925325) (lf 130307497500845) (lf 3227987))) (node (node (node (lf 11879456905) (lf 13422878792) (lf 11879456905) (lf 11879456905)) (lf 101167217918100) (lf 8120885333) (lf 206716307161192)) (node (node (lf 2214830101) (lf 13087604776) (lf 2214830101) (lf 2214830101)) (lf 8389140533) (lf 69825498701855) (lf 141303956250817)) (node (node (lf 55528357437477) (lf 123157785346106) (lf 55528357437477) (lf 55528357437477)) (lf 581699) (lf 57731273498697) (lf 3178801)) (node (node (lf 7449468971) (lf 138552693194836) (lf 7449468971) (lf 7449468971)) (lf 15906480325) (lf 140203907735783) (lf 3391845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 663631) (lf 8855513644349823500462)) (node (node (lf 7674638256168252833928) (lf 14362001415) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11437260579116744491030) (lf 8120885321) (lf 17181909176)) (node (node (lf 720662262378037388) (lf 123156577386536) (lf 720662262378037388) (lf 720662262378037388)) (lf 8389042221) (lf 140202833862871) (lf 9482770506747171569856)) (node (node (lf 55528894275589) (lf 139650460008506) (lf 55528894275589) (lf 55528894275589)) (lf 1728707) (lf 66527500755017) (lf 3424565))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 26941055115281) (lf 136354877866086) (lf 26941055115281) (lf 26941055115281)) (lf 123709085556881) (lf 1085498367919390896)) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (lf 9076653868811560468630) (lf 6376087579) (lf 16846250171)) (node (node (lf 12819095707) (lf 125355869110316) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 123710025212113) (lf 3522821)) (node (node (lf 127005875314855) (lf 14227767363) (lf 127005875314855) (lf 127005875314855)) (lf 98530627489893313900199942) (lf 15906726059) (lf 3277119))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833321) (lf 1744981) (lf 2023603)) (node (node (lf 118209782161559) (lf 136349643374616) (lf 118209782161559) (lf 118209782161559)) (lf 136901614280857) (lf 68725718556749) (lf 14093884494345342271550)) (node (node (lf 53330676293649) (lf 131953475846196) (lf 53330676293649) (lf 53330676293649)) (lf 105015911309487) (lf 106993846205060452603936802) (lf 3227927)) (node (node (lf 101166412513416) (lf 17047249022) (lf 101166412513416) (lf 101166412513416)) (lf 110514207752328) (lf 110016824868412175078228012) (lf 3342663))) (node (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 6376054807) (lf 17114800375)) (node (node (lf 720660063086346376) (lf 126454307012636) (lf 720660063086346376) (lf 720660063086346376)) (lf 4362559533) (lf 139103053717661) (lf 141304358969537)) (node (node (lf 123705863905425) (lf 136351656640566) (lf 123705863905425) (lf 123705863905425)) (lf 141300197744801) (lf 108203214782563847118798886) (lf 3326247)) (node (node (lf 130303739125901) (lf 15436734566) (lf 130303739125901) (lf 130303739125901)) (lf 1053962173398220994) (lf 1957999) (lf 3211615)))) (node (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 125359358771296) (lf 12819226795) (lf 12819226795)) (lf 1712335) (lf 62129856946225)) (node (node (lf 1220629) (lf 15301640199) (lf 1220629) (lf 1220629)) (lf 11437512784544503480342) (lf 8120967253) (lf 8389615707)) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (lf 11658900736126495326236) (lf 140202699612319) (lf 3187075)) (node (node (lf 25841275035683) (lf 116561118134336) (lf 25841275035683) (lf 25841275035683)) (lf 55530236715013) (lf 62129454227529) (lf 3359031))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416572945) (lf 138554572243056) (lf 35737416572945) (lf 35737416572945)) (lf 132506252353681) (lf 1007735)) (node (node (lf 116560313385109) (lf 105563317338136) (lf 116560313385109) (lf 116560313385109)) (lf 136901614297269) (lf 14832853147) (lf 141304224653533)) (node (node (lf 14966841503) (lf 139649520484396) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 123709890896033) (lf 3227913)) (node (node (lf 1035927981531652230) (lf 15033172035) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8486466157489704943750) (lf 62129722712109) (lf 3440961))) (node (node (node (lf 112161730035853) (lf 3383707) (lf 112161730035853) (lf 112161730035853)) (lf 106114751733905) (lf 51132995510293) (lf 137455463973042)) (node (node (lf 963870386419851398) (lf 94568469331996) (lf 963870386419851398) (lf 963870386419851398)) (lf 136901614182553) (lf 139103322218715) (lf 9445881521099734106334)) (node (node (lf 106113677910173) (lf 102266795671606) (lf 106113677910173) (lf 106113677910173)) (lf 140200551866527) (lf 13134568226422340206660) (lf 3490073)) (node (node (lf 10994520702001000833058) (lf 125357748158536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 745549) (lf 139104127639781) (lf 3260747))) (node (node (node (lf 3288604689) (lf 12483354682) (lf 3288604689) (lf 3288604689)) (lf 102266796671155) (lf 999917328870719638) (lf 17114783975)) (node (node (lf 828750302635262088) (lf 139648446742556) (lf 828750302635262088) (lf 828750302635262088)) (lf 3959857181) (lf 9298167940976811344028) (lf 141304224751857)) (node (node (lf 2885984291) (lf 12482797626) (lf 2885984291) (lf 2885984291)) (lf 1153027620231119024) (lf 135255904018598) (lf 3457321)) (node (node (lf 1062946280693907596) (lf 17047347326) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6241755205) (lf 62129856897071) (lf 3342687)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3309935) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 16040583343) (lf 138553498501216) (lf 16040583343) (lf 16040583343)) (lf 1712209) (lf 13577312605488510795824)) (node (node (lf 29138736029701) (lf 16107044871) (lf 29138736029701) (lf 29138736029701)) (lf 101717107859607) (lf 8120868889) (lf 8523833403)) (node (node (lf 4228112407) (lf 102266124582956) (lf 4228112407) (lf 4228112407)) (lf 69823350956091) (lf 9371950412022486253726) (lf 3260675)) (node (node (lf 56628540153895) (lf 126456722931776) (lf 56628540153895) (lf 56628540153895)) (lf 117111747322053) (lf 57731139051561) (lf 3522871))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (lf 91880723694654925561987088) (lf 1728595) (lf 1007715)) (node (node (lf 30238650343447) (lf 10201194520) (lf 30238650343447) (lf 30238650343447)) (lf 101717107875993) (lf 68725987057755) (lf 139105000063196)) (node (node (lf 35736342749209) (lf 12080144436) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 9445746397716005126304) (lf 3211535)) (node (node (lf 10920940892388331929636) (lf 15435874371) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 4899528713) (lf 62129722662989) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3539327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855301943827497287824) (lf 120960574963908) (lf 8121147479)) (node (node (lf 1677910025) (lf 105563585773596) (lf 1677910025) (lf 1677910025)) (lf 1531963) (lf 139103053766813) (lf 9445881518900173848766)) (node (node (lf 123708011454623) (lf 109963377180726) (lf 123708011454623) (lf 123708011454623)) (lf 9371806279240076607646) (lf 13134568226422339960868) (lf 3244321)) (node (node (lf 129205167038635) (lf 138551887888456) (lf 129205167038635) (lf 129205167038635)) (lf 1695949) (lf 139104396091597) (lf 3244369))) (node (node (node (lf 11879456909) (lf 1105987) (lf 11879456909) (lf 11879456909)) (lf 101716973740181) (lf 9076798001593970114710) (lf 16577781943)) (node (node (lf 119857371906203) (lf 102265856147496) (lf 119857371906203) (lf 119857371906203)) (lf 8389091357) (lf 1826911) (lf 141304224686273)) (node (node (lf 55528894275619) (lf 13893058618) (lf 55528894275619) (lf 55528894275619)) (lf 1153027619828400288) (lf 1108016365720617126) (lf 3260715)) (node (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 15906513101) (lf 110620845065368920025317422) (lf 3228003)))) (node (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (node (lf 35737416622121) (lf 136354743648356) (lf 35737416622121) (lf 35737416622121)) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 46732801187861) (lf 16912539772) (lf 46732801187861) (lf 46732801187861)) (lf 9076653869361651925158) (lf 8120770585) (lf 16980598971)) (node (node (lf 10805829783) (lf 13892943916) (lf 10805829783) (lf 10805829783)) (lf 69823350956079) (lf 6510338129) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 139650862661696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1026932878649893058) (lf 66527500509225) (lf 3195197))) (node (node (node (lf 756688309946753158) (lf 3219847) (lf 756688309946753158) (lf 756688309946753158)) (lf 106114751783081) (lf 102157552558725185994768402) (lf 811059)) (node (node (lf 47832447049751) (lf 123155503644696) (lf 47832447049751) (lf 47832447049751)) (lf 106115288703129) (lf 53332555767837) (lf 14093884496544902529118)) (node (node (lf 53330676293661) (lf 117659824472116) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372703) (lf 7181475939) (lf 3326223)) (node (node (lf 10920940892388331913224) (lf 16643981379) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 114912455614601) (lf 62129722466349) (lf 3293509))) (node (node (node (lf 1302663) (lf 11274616839) (lf 1302663) (lf 1302663)) (lf 3557187603) (lf 120960574849172) (lf 8523800631)) (node (node (lf 88520954929289) (lf 116558702215196) (lf 88520954929289) (lf 88520954929289)) (lf 1126004372998078634) (lf 139103322218701) (lf 141304359002337)) (node (node (lf 106113677893777) (lf 123157516910646) (lf 106113677893777) (lf 106113677893777)) (lf 106115691389105) (lf 15839568068) (lf 3522851)) (node (node (lf 7315267629) (lf 14362992726) (lf 7315267629) (lf 7315267629)) (lf 1794255) (lf 139104127393965) (lf 3391829))) (node (node (node (lf 14026940553) (lf 1105999) (lf 14026940553) (lf 14026940553)) (lf 12148162708) (lf 5839167513) (lf 17181909238)) (node (node (lf 6241394717) (lf 109962437656616) (lf 6241394717) (lf 6241394717)) (lf 4362444829) (lf 69825364451415) (lf 141303956119745)) (node (node (lf 29139809902597) (lf 125356808634426) (lf 29139809902597) (lf 29139809902597)) (lf 680003) (lf 57731273498665) (lf 3211569)) (node (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (lf 13758931085) (lf 132507192058031) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x115a51bc64704f1 0x16044b24a398732 0x120c4f94a3b92c6 0x127445e4a3d93e2) (w 0x12644e54a3f8906 0x66c2f785669483 0x291616182789487 0x65c2b3863f0511)) (q (w 0x29261628684948f 0x192525c16306e5 0xf9a0b0c16102a2 0x1df2526c6a10d46) (w 0x1e123bec735107a 0x293e4188785908a 0x210c528c8451061 0x295605f828a94a7))) (q (q (w 0x295e003871f0e39 0x156a390c7210f0d 0xf9427947878b56 0x296e26d86b094b3) (w 0xf54389882d0f99 0x297e1c88a5d800e 0x298602d805d06a5 0x1f7a531c5d30ab5)) (q (w 0x2cc14547df908a 0x299e39487b494cb 0x1e24534c8231001 0x1c4a536c55114d7) (w 0x1cda38ac0070e2a 0x1c02b8711107e 0x29c641a87ae94df 0x22539c2ad04f9)))) (q (q (q (w 0x29de43e8a759342 0x201253cc84f0f1d 0x29f63fd8a7b909e 0x5f40cb85510ace) (w 0x1a0253fc6630a7a 0xaf41b74a81858a 0x2a1653c882e9507 0xab4543c0a704f9)) (q (w 0xaec3414a8984d2 0x2a3642288429517 0x1902392c7250fc1 0xdc0e447e18872) (w 0x2a463338680951f 0x1a02549c5d50ab5 0xb2c3404a958582 0x2a660c681c4952f))) (q (q (w 0x2a6e0ab816b00c9 0x1cfe02b871f0e7d 0x29c54ec2c30501 0x2a8602381f2953f) (w 0x198c2b3863f0519 0x2a96054827e9547 0x192553c8270c81 0x11042364aa982ce)) (q (w 0x1e36394878c9557 0x2ab627084d107cd 0x159a557c84f0f55 0x110c3274ab1832e) (w 0x2ad60d385729567 0x214c3c9c8350f25 0x2ae63948856956f 0x32a55dc4f70d7d))))) (q (q (q (q (w 0x20d44194abd824a 0x2b0634f864e957f 0x214a561c26904f1 0x2132562c809106a) (w 0x1ca43cb4ac7909e 0x1e5e33586848e53 0xa02564c64d04f9 0x20d44044acb814e)) (q (w 0x2b3633686849013 0x1ed63da8ab90d85 0xd74557caaf1099 0x2b3e563881a9573) (w 0x1a12568c44108e5 0x1fd43f94ad3858e 0x2b5633486808fe7 0x1aca56bc4db08b1))) (q (q (w 0x139c35a4ad98d32 0x2b7626e845895b7 0x19fa56fc6450cfd 0x191c13e4ae18cd2) (w 0x2b9641f87ca95c7 0x2b9e02b83d50e6e 0x1a0a574c3270d85 0x29c5714aeb8cd6)) (q (w 0x2bb653c876895c7 0xb043434aef851a 0x2bce163868695e3 0x2bd6157866d0d05) (w 0x3aa57bc2510c55 0x1bcc4a44af9814e 0x23e257dc9351296 0x3b257ec2bf0586)))) (q (q (q (w 0x20543bb4aff82d2 0x26540b48a0e8eef 0x2c0e1cc85589603 0x22582c6df1325) (w 0x1ffa583c97110de 0x10a429d47ff906a 0x192585c7011613 0x19f24eec88513ba)) (q (w 0x1bcc3434b0d8b02 0x1a1a588c2cd161f 0x2c561628b138de2 0x19f258bc4290791) (w 0x1bbc3434b198af6 0x9e258ec2c51637 0xb2449a4b1f84d6 0x21840044b218586))) (q (q (w 0x176c2ad4b2391fa 0x2c9e32586b6964b 0x1dd2594c3990ab9 0x176c3594775907e) (w 0x2cb616686869657 0x270644d89c10011 0x2cbe44c89bd0011 0x15ca3a8c83f0ea1)) (q (w 0x262c0044b318752 0xfcc21a498b90e6 0x18b2599c3c9078e 0x175412584290e02) (w 0x2cde05880e6966b 0xf241e383f30741 0x2cee2ec86b29673 0xf1a59ec3830ab9)))))) (q (q (q (q (q (w 0x1ff259fc383070a 0x2d0e40e8b41908a 0x2d16431891b0011 0x1ff25a3c23f00c9) (w 0x10441e44a5194a2 0x1c8c3c44b49881e 0x2d3605880e49697 0xa725a7c025038d)) (q (w 0x19a42b74b51867a 0x2d56090806496a7 0x191c1524b578412 0x68c5a8833d16b3) (w 0xce619c806496a3 0x2d6e13a8a6b0aa5 0x154a5aecb3f0011 0x9d25afc53d0af6))) (q (q (w 0x22cc0044b6184b6 0x1be41bb4b6390b6 0x2d9e411884896cb 0xa845b4c64305c1) (w 0x19a433583ae96d7 0x225b7c68516db 0x24e40044b3d967a 0xea433a84729273)) (q (w 0x2dce1618a8696e3 0x200433e8723106d 0x2dde2fe86d096eb 0x71a5bcc5db114d) (w 0xfec3584b7b834e 0x91c0e54b7d87fa 0x2e062ec86b896ff 0x19fa5c1c5d30ac1)))) (q (q (q (w 0x1a1a5c2c6670dc6 0x293c5b04b878dfa 0x11ca527c6590cfa 0x2dba5c4c4410ce2) (w 0x9c0044b6f804e 0x225c5cb3f1672 0x2940754885910a 0x199c36d867e971b)) (q (w 0x2e4619a82a0971f 0x2e4e1a1834500c9 0x2e5617c82e5122d 0x2d7a5cbc85d0011) (w 0x138c35a4b9996ea 0x24e643389389737 0x221246dc8db172d 0x1a741f348859352))) (q (q (w 0x225cbc69b1353 0x2e7e4468b9d9362 0x2940734ba182ba 0x2e9616786869747) (w 0xce25d3c4fb0d85 0x1c7c3e84339866e 0x2ea64b880088e3f 0x2eae34f86a51469)) (q (w 0x11625d6c15d01cd 0x2ec62738baf8882 0x25540044bb3814a 0x2ede5928942976b) (w 0x267a5dcc0f300c9 0x19c43694bbb864e 0x26940044bbd8a0e 0xd341a78064934b))))) (q (q (q (q (w 0x2f0636d86b4977f 0xf525e1c34705bd 0x1b8456c4bc58f96 0x2f1e2f6861095b3) (w 0x2f0a5dcc1d51771 0xd241704bc383aa 0x2f0c0328bc981e6 0x2f3628480649797)) (q (w 0x2d925e7c6f51675 0xc9c1454b6582d2 0x18ec3614bd18cbe 0x18bc3624bd38c6a) (w 0x12cc28a46c58d8e 0x1a41ae46c78252 0xe0c2af4bd580d6 0x17b42c28a468abf))) (q (q (w 0x26a25ebc65f063a 0x1ae435a85cb0bae 0x85c10882de9353 0x1b625ecc5a50c12) (w 0x186a5edc2e10966 0x2f7e11a8bdd883e 0x11ca5f0c53d0aa1 0xf525f1c0c70752)) (q (w 0x192387c70f0f92 0x19f2105c0810416 0x90403247c98ca6 0x1a645bb4be584a6) (w 0x2f9e01e81ca96ef 0x2fae1288be98592 0x15ba5f6c3a90ad9 0x173c2ad4bef834e)))) (q (q (q (w 0x2fce221845c97e3 0x1e9e39d88150f4d 0xf9a5fac4af01ed 0xb825fbc4010b4e) (w 0x2fca5fcc26d066a 0x1bf43404bf389a6 0x1acc1fd8b9697f7 0x162c0dd49a99352)) (q (w 0x65c0db4b97832e 0x11f45024bfd8afe 0x2ffe33b867913ee 0x300600d801d0519) (w 0x300e33181970511 0x2cc2602c6691661 0x5545544b318cea 0x1d3e3fa874e9553))) (q (q (w 0x22603c12501f1 0xa22604c9c71142 0x1f3a191c1930646 0x1f8c38cc3d50e32) (w 0x5ee0bd81be8f9f 0x70a3f1c5df0d71 0x1a6460440df81be 0x31c15b82a09817)) (q (w 0x303e37986b8981b 0x1542608c6430cfd 0x1a12609c53d0b72 0x163c2ab4c15859e) (w 0x31c2394c17871a 0x306e20181f29833 0x153a60ec6f30d01 0x2d043b54c1f8a7a))))))) (q (q (q (q (q (q (w 0x308e3e683d49843 0x1db2612c65912d5 0x29c60df835d14e2 0x9fa540c6ef1501) (w 0x20d43b64c278146 0xfdc1fa86b88edb 0x30a63218c1c87ef 0x1cd2615c1a7053d)) (q (w 0x1f4e02b87d3107a 0x1dba616c6f10cfd 0x4a407c47238e46 0x30c6054827a985f) (w 0x1592619c2cf0d05 0x30de1d28c358a7a 0x200261cc73700ad 0x1df402b480196ce))) (q (q (w 0x8ec032477d846e 0x19941454b678492 0x1bfc3414c3b8172 0x1dbe5a5876e987b) (w 0x2d825a5c38d183d 0x2d45374c1f8302 0xf41e34c3f816e 0x310e321829e9883)) (q (w 0x116a622c64d04fd 0x84c5aa4c47877a 0x11625aac2a30542 0x191422b4c4989ce) (w 0x3136335867e9897 0x1ada627c25b0519 0x30842a84c518b56 0x314e29e857f17fa)))) (q (q (q (w 0x31560c08591037d 0xf5262bc26b04fd 0xbf44cf47d18fa2 0x316e15e828098b3) (w 0xdba62ec6690d09 0x19944b54c5f8486 0xb141404c61941a 0x28ac331896a98c7)) (q (w 0x11d4222851498cb 0xac45a8444588e6 0x1cbe416872e96a3 0x1ef2633c03d0391) (w 0x1c3400347bd905a 0x564086470d907a 0x1a2c3614c69808e 0x31b642386ac98d7))) (q (q (w 0x762637c03b0391 0x21bc0324c718b52 0x31d60d38b3098e7 0x13be27a83db09dd) (w 0x186a27ac59b0cf9 0x26b40044c77883a 0x31ee01180c718f3 0x31f61ec83e109d5)) (q (w 0x22d263fc03d038d 0x103c3154c8198ea 0xf7452c4c83882a 0x2966164837687bb) (w 0x1b52642c4931169 0x21a36ac6d70c86 0x2e4c36946d7806e 0x32261278b46990f))))) (q (q (q (q (w 0x322e1c183850785 0x2422646c49311fd 0x321a647c18502f2 0x14e41fa842b149a) (w 0x293637686710a0e 0x321e19f833d00c9 0x2d225f6c67517d9 0x194c27a8901007a)) (q (w 0x4ac5a34c9193de 0x2aea5a3c37106ee 0xea42b684750bce 0xfd41e14abb8cea) (w 0xf40764c9387f6 0x12ac254846c992b 0x325e09580648957 0x29da64cc6531811))) (q (q (w 0x5a42774c9b8926 0x16941f34c9d82b6 0x327e315862d0802 0x22650c1a3053d) (w 0x31f400449b99372 0x328e4358bb498fb 0x112631e84490aa5 0x1dbe13a876f036d)) (q (w 0x2e4c032823b06e5 0x329e1258c82994b 0x216a654c0fb09e5 0x8c010885d175a) (w 0x25c455688d490bb 0x32b619d83729957 0x12a42848be5193d 0x248c4538c9d0a72)))) (q (q (q (w 0x218c48f847d092e 0x1c0422386ab1236 0xf84004491b8852 0x322c1d083ca87c3) (w 0xe861c183a0923f 0x18b42008447123d 0x1c041258b350852 0xbc41718caa923f)) (q (w 0x2a6c10b82110612 0x12b425784a90a72 0x1c043158c8b193e 0x173448f80210852) (w 0x329c12584290c5a 0x11c279491f8e02 0x327a201c0870806 0xce44c34b359916))) (q (q (w 0x327e1898c6b1142 0x257248dc91f1235 0xb8248fc6570cb2 0x31f2257c4ad095e) (w 0x280263ec6ab088e 0x300a653c48f08fa 0x23dc4c08caf84b6 0x213c3c782f1129e)) (q (w 0x123c4464cb1905e 0x246e48d8c7d98fa 0x22fa659c181124d 0x309265ac48f092e) (w 0x179c2ba4c258ca6 0x32de2d586ac8aeb 0x192c16e4cb983e6 0x16ac0f942dd85c6)))))) (q (q (q (q (q (w 0x32e63458cb885c7 0x15a265dc18d1661 0x205439d4cbd88d6 0x1e9e3d380568e77) (w 0xcce11082330666 0x3ba387c70f0f71 0x12a429c83610162 0xe40438403008e)) (q (w 0x3a265fcc9d0856 0xa2c1b08cc18166 0x103c4ac853904b6 0x15c2661c3130826) (w 0xf7c2794cc5877e 0x41417143d787ae 0x1e3c4238cc30d5a 0x20bc419884f106a))) (q (q (w 0x27bc4f5868b1922 0x327425a833b0672 0xb8e13886ab197e 0xf7e33a83a908e9) (w 0x2ea24f7c2f11305 0xbc44a74ba985e2 0x111c1718ba89923 0x169c0f542e39236)) (q (w 0x21741f3810503e6 0x134417188791102 0xb8e06880fb09c2 0x138617883091955) (w 0x1382655c30911b5 0x111c1eb83dd0672 0x8459b4cc38d56 0x32fc1718cc30046)))) (q (q (q (w 0x1aac2238c9d04e2 0x2cde645800885c7 0x11be237864508e9 0x11d6525852d166d) (w 0x11f44bd4b3785c6 0x6340cb89811662 0x2eb65d680b3051a 0x38423783bd0ab1)) (q (w 0x213c4bf878f175a 0x1ab441785ab0b6a 0x23dc4bd868b09ea 0x2eb612d82f1130e) (w 0x1a445e880b31575 0x241447b89131216 0x20c433e84f50b02 0x213c422878f109a))) (q (q (w 0x32e2421c8411086 0xbc45d68987020a 0x12d412d89ef1086 0x246c648847d0592) (w 0xdb452585290dda 0x1aac2238c9d05c6 0x40c0eb82dc820b 0x2204421c85d155a)) (q (w 0x3ec0828b3710f2 0x15aa082c2e301a2 0x25ea171c1970bda 0x21764378971149a) (w 0x2bfa082c1051955 0x14e2525c0230042 0x15c255dc413081e 0x1a2c360818d0bce))))) (q (q (q (q (w 0xbc465889870512 0x20bc427878f109a 0x166c4824b3784b6 0x11bc33e847d13de) (w 0x14e457f83bf166e 0x2e4c648812f0256 0x292c55d833900ca 0x3274189836506be)) (q (w 0x26d21dfc6ab088e 0x21e4421455f8abe 0x1424237484381f6 0x11f44d68b37818a) (w 0x210c0328009070a 0x8ec12483bf01a2 0xefe48d81050486 0x6340cb8b3113cd))) (q (q (w 0x104c23780b3051a 0x11f44ef48438822 0x20bc427878f1086 0x2564480825b09ea) (w 0xb8c4c0484393d6 0x213c1d183a9100a 0x314284882f08de 0x261c27a859b00ca)) (q (w 0xbc447b886f12f6 0x2172402c47d13de 0x324423e880505e2 0x210c124823b077e) (w 0x111c64e81050486 0x416655891b0d56 0x255443589591499 0xefe32c891f184a)))) (q (q (q (w 0x1aac2238c9d020a 0xec2014105968a 0xce423a44038856 0x100e26881630806) (w 0x22b223ac4971171 0x210e24b880585e2 0x111c35584750806 0xb6e16d81ea8807)) (q (w 0x7bc41a85ab18d9 0x2ab427a81d71066 0x232c45988a50d16 0xce40238497118a) (w 0x1bb423a8843096a 0x100c169837706da 0x100e0b1867b04e2 0x100c42ec49710b5))) (q (q (w 0x79405781068807 0x19419c80f305ba 0x22e6124823b02c6 0x11d422382711086) (w 0x228a201c40310ba 0x100e20184970612 0xefc184816311a5 0x125c45343bf8cb2)) (q (w 0x31f408283bf0806 0x416183898b1236 0x1d4a1dfc5e70c49 0x1582201c735107a) (w 0x123c4e64735873a 0x100c02b47538926 0xdc0c681c88807 0xf5438f875a90bb)))))))) (q (q (q (q (q (q (q (w 0x191c63886d08e3f 0x2f9407982dd05c2 0x1a9419d82410dd6 0x21143fe85568eb7) (w 0x4160828c9a8ffb 0x25ca480c4971169 0xcec604491b8926 0x1d6e3ad8cac92b3)) (q (w 0x1a2c3e48a530d59 0x1a9c0eb82de935b 0x19dc5f741d784da 0x27ae01e80ee93cf) (w 0x11c0f98bf703d5 0x25dc4378971190e 0x1346178833509a2 0x22b445981d71559))) (q (q (w 0x157e0c0855e949b 0x1f22526c4971499 0xbc45264a538b36 0x13441b682b308ea) (w 0x25dc63944d182c6 0x125c076885a92ef 0x321a556c0230042 0xd941af8aad1576)) (q (w 0x4c408180e886bf 0x9414e41318186 0x25dc032826d0046 0x22e424b88ac955b) (w 0x14a4556805f0262 0xd7c223827106e2 0x58c268823b0492 0x4c41598a4c8263)))) (q (q (q (w 0x58c268824906be 0x1346063846e8263 0x1044209847d13be 0x262c178813108ea) (w 0x306a098c10518fa 0xbc448d44758802 0x8c0108b4c8a53 0x321c65f85289173)) (q (w 0x22e41eb84ef066a 0x111c3558c9d0566 0x3274159836d04e2 0x13ba294c6ab088e) (w 0x111c1eb83dd09c2 0x138619a83dd8d56 0x944508673054d 0x125c46549df8046))) (q (q (w 0x12bc23a84f2949b 0x1384355844704da 0x1b4a23ac5291086 0x6b2256c4ad0952) (w 0x9b4150829d0cee 0xf7406182b31172 0xf5c15988b900ca 0x8ec64e824906be)) (q (w 0x1aac27784750486 0xd7a1eec271088e 0x216c5e6435f86c6 0x11f424b8539117a) (w 0x9b425784f307ea 0x8ec12483dd06be 0x111c27783d708ea 0x32415043638d56))))) (q (q (q (q (w 0x125c45e44af8cf2 0xda455644e188fa 0x12bc270452982ae 0x14a41b1836b155a) (w 0xd7c1eb82d704da 0x111c277823b0492 0x210c23a83dd0d56 0x414098898b07ba)) (q (w 0x42a082c307168a 0x20ba098c04705b6 0x10a429942db958e 0x1f2c41f881286bf) (w 0x14ca1b1c3d50bee 0x1a9c16f436b8856 0x42c5dc81ea87af 0x93411e806487bb))) (q (q (w 0x11d64278aa6847b 0xce2277c08116ad 0x213c3cc41318262 0x42c1f080f88a53) (w 0x4c402d8799808e 0x49c10783569087 0x7aa0f7c10b03de 0x42c0938357041e)) (q (w 0x22e610981c4841f 0x72c01e84330a65 0x12445c8065025e 0x123c5ce8701041e) (w 0x210c5c982c906ee 0x113c3fe48b98262 0x163433e89ad1062 0x261c4c1897f0b6a)))) (q (q (q (w 0x123c178897c889f 0x1ff6082898b0262 0x2a9e3808b091235 0x2841c9817f002d) (w 0x1904003806d0a8e 0x8cc21c80bd0c36 0x1cdc3f380570a06 0x20b441f87130fee)) (q (w 0x17ac1ea87cd0f96 0x1b040c981910232 0xa241458c03193e 0x209c426881f0e4e) (w 0x213c41a87b70f1e 0x20cc41d84bb098e 0x166c27a89ad105e 0x2a9c10789830086))) (q (q (w 0x25d447b825b0d16 0x253c4c3896f10da 0x4c418985ab05e2 0x22e44218b93184a) (w 0xbc455340178a32 0x2bfc6628532841f 0x25fc29a83610e6a 0x3021b0c9710302)) (q (w 0x1fe43a285470fc2 0x1c7438887a9107e 0x25422780070a92 0x17ac1b08a4f0142) (w 0x260427b81190bce 0x1b040c681910166 0xa241458c03193e 0x213c3c78827109a)))))) (q (q (q (q (q (w 0x1a2c2cd84f5105e 0x21b447b898304b6 0x111c4a7898712de 0x124612831301a2) (w 0x22e400b820f03de 0xbc409888431726 0x5e4c581050ffa 0x1b040c685e70431)) (q (w 0x7540f641318512 0x23c08480f300ca 0x2424789b083db 0x31a4071808683df) (w 0x8cc57340e3808e 0x83e308861b0bd6 0x38e071842b14e9 0x8662ca859b1439))) (q (q (w 0xcbc10784171915 0x3cc03281f50262 0x207c1ee81e705ba 0x213c41a878f109a) (w 0x20bc41984bb098e 0x1a2c2cd84f5135a 0x26f44e388fd1342 0x241bc88751346)) (q (w 0x124c2d58c2504b6 0x38e24980e3176a 0x2a842af81ed149d 0x26f44aa88fd0b36) (w 0x6ea071c0e30012 0x38c5d44131832e 0xb240f786ed0e02 0x41400b837306da)))) (q (q (q (w 0x1e6464340179316 0xacc1b68335067e 0x26944c58105002e 0x38e3888006802f) (w 0x1f9a0f3c0b912f5 0x22ca0f6c3d515ca 0x5e00b8009092e 0x46c11987a70661)) (q (w 0x184c11086bf0c26 0x1bac65641ef8d82 0x83e39d805683eb 0x14d200bc0171955) (w 0xd8637683318a0e 0x159a1eac9b50011 0x113e2f683dd8a7a 0x2af22a3c42b00c9))) (q (q (w 0x104c363455f8046 0x40e0818bf48d8f 0x182a1d6c3850759 0xe141d5460b882a) (w 0xebe1c283ae8757 0x145a289c4130a25 0x105430445178826 0xe7e1c1839e8c13)) (q (w 0x28f2209c4130a29 0x940d74515994e 0x6ae01281aa835f 0x6b2303c4150c0d) (w 0x8c06541ad804a 0x33e01180ce8197 0x10c2066c0230199 0x103c21a4431881e))))) (q (q (q (q (w 0x103e2078432886b 0x10201fc021007d 0xe0c1ce40418042 0x10ce1c28b6c873b) (w 0x1a1a105c4150415 0x6c06047118df6 0x108620384208183 0xd21d3c01f074d)) (q (w 0xdec1ca40358032 0x140e2058502872b 0x17da2fcc40d0bf1 0xdfc21f45f7881a) (w 0x67e00e819e887f 0x6820cec01d0339 0xb3457f41a1803a 0x1c761308bd08e27))) (q (q (w 0x2f82393c26d1785 0x5a458547358af6 0x7d612581f48e6f 0x2c6239dc6631485) (w 0x9b45b5478f8caa 0x1e9e1c28b6e8f33 0x2ce23e5c57f14fd 0x1aa45ed47cd967e)) (q (w 0x105620a8bd88fc3 0xd8a3fbc3831351 0x9b45e54363881a 0x1ff600d8c3e8ff3) (w 0xcca413cc831669 0x7d43ad43338462 0x1d6e0118b4683eb 0x1b242d2861d0c11)))) (q (q (q (w 0x1c5e38b80069067 0x15a003c71b000d 0x1cf402b471b8e72 0x1d63a0807480af) (w 0x5c2046c7430119 0x1d7c0b847398eba 0x10fe3ee843e82e3 0x19022d1c80f0b45)) (q (w 0x20ac320473d9052 0x168e42785a28c83 0x20823a0c8231015 0x1fd403a47439046) (w 0x2363fa808c80eb 0x1ce23aec8450f35 0x211439e4739908a 0x1d7e3db877a8e7b))) (q (q (w 0x5c23b9c7b70ee5 0x20f43f241718f6e 0x1e6e41f879e8ef7 0x38a3cfc83f0f75) (w 0x20fc5e240e3907e 0x1eee41687c28f6f 0x1d823a3c82d0e8d 0x20b43b14761905a)) (q (w 0x10fe416843e8ec7 0x1c5a3e1c8150fb1 0x1fb43e24717902a 0x1efe3f687be8f8b) (w 0x15a003c7ed000d 0x1ea439840578fda 0x1cce3d487328e63 0x1d9a3a5c7a90e95))))))) (q (q (q (q (q (q (w 0x1ea43c047678f52 0x1e963d487a48f03 0x221c1c3830011 0xe1c00443d987b2) (w 0xf8e1f18008870f 0x221bcc3790011 0x268c0044385870a 0x264e280088f53)) (q (w 0xe9a1f3c87907cd 0x26921d3c40906fa 0x10441d644099102 0xeae20883aa875b) (w 0x10ca1d7c411075d 0x85c41944338822 0xde643b83788fb3 0x1ea21c2c0270709))) (q (q (w 0x22041f347a990fe 0xf5644883d487cf 0x31e23eec8951371 0x227c00447e59112) (w 0x104620887a68013 0x1920fac6eb03e9 0xe0c22e47a78812 0x1fd612d82888fdb)) (q (w 0x1172405c25b0515 0x3cc16e480f8c9a 0x2da240ac33900ca 0x92440a48218c8e) (w 0x126445a48158476 0x127c4e64823893a 0x1e42414c823117e 0x122c45f482b8f0a)))) (q (q (q (w 0x2d8a416ca3f1402 0x20d65cf8833893a 0x2d8c41ec48b0fc9 0xa8433b81ac907f) (w 0xdb2421c26d053a 0x210a422c2430592 0xdb411d8b670186 0x210e19a82b3108a)) (q (w 0x8e612282391559 0x33a122c64908b1 0x197c144484d824a 0x1ad43218682909f) (w 0x95243ac2c10de6 0x1bbc33f425580b6 0x245a43cc66910ef 0xe7243fc2e905fe))) (q (q (w 0x22062ae855b07fa 0x22ce334866b1409 0x21fc46782e711a9 0x22fe3358c2c9173) (w 0x1ad247ec17d1825 0x1db440f49178c86 0x8a430d49558c36 0x245e48b867e92e3)) (q (w 0x1ff24bac17d18a5 0x1e5c50549a18322 0x26961608aea9347 0x26a637986f11325) (w 0x1b024d0c1931341 0x268414449b18aea 0xc9c32f82610e3a 0x24541738932936b))))) (q (q (q (q (w 0x26f624d89c89373 0xe1423949c593e6 0x12544e549c7870e 0x300c05988b3138e) (w 0xc54130871d1876 0x514118835c938f 0xb9c492892b147b 0x16742d5861a924b)) (q (w 0x28c435b8225083a 0x302c4978a1913b2 0x1eac53c89c5138e 0xc5449287b10e86) (w 0x248c6028928938b 0x197c144818d05ce 0xc541308c031876 0x27fc2488a18938f))) (q (q (w 0x29e44e289c71487 0x249618a89250f56 0x25e44bec49112f9 0x24f42488940938b) (w 0x1bbc49289c4938f 0x249648b86f10db6 0x271645382e71159 0x249443182e710dd)) (q (w 0x179c2b7486f938a 0x1a024e2c6c1124b 0x2e7a53ac9470dde 0xe8c2374a7f8a6e) (w 0x30144de4aa189ee 0x2a9e4f989f113ee 0x11bc2388027070d 0x301424a89cc955b)))) (q (q (q (w 0x300c61d8a011422 0xc5432f8289031a 0x634553849104c2 0x30ec378865f0512) (w 0x290c18a82611806 0x27e2521c6db0de2 0x6d2553c9f3147a 0x7440c8816f01b2)) (q (w 0x6d613084a705b2 0x1fac0da847f0a05 0x50402b820f0ef2 0x17c42f5835d026e) (w 0xc544458a130462 0x2cba0dac40d0d2e 0x6d40a2835d0462 0x197c34b86c10d86))) (q (q (w 0x28f451841b5862a 0x214c55381b51432 0x1e4c3ae87230f56 0xc543c8879514f2) (w 0x746059871c836b 0x1bc40ed81b51485 0x28920dac6ef0db6 0x6d448b44a78ade)) (q (w 0x6d64378b0716c6 0x223aec5b9182d 0x1bc434041b5836a 0x21be1728b068ef3) (w 0x270248bc6fb0cfd 0x2adc36041b5836a 0x197c0c985f10512 0x26a4248898e947b)))))) (q (q (q (q (q (w 0x192c13f4a438de6 0x262c43a8938954f 0x1bcc36d899e90eb 0xbc11981be957b) (w 0x155c1bd8393136a 0x102c2f384a70b22 0x1fd436186c1031a 0x2b1c3918a691806)) (q (w 0x9d43c1878914f2 0x176c32183d50302 0x303c35a85ab0bb2 0x26434b865f04c2) (w 0x26d61768b44894f 0x190c2b744a7894e 0x129e253888495cb 0x262c2538c0b0d69))) (q (q (w 0x199c33f44a79486 0x199c3358a0c9487 0x6ea585c47f0cfe 0x2af45854b19805a) (w 0x21d42538885064e 0x15da0dac1b516c6 0x6fa253c6750752 0x2b9a43ac0330b3a)) (q (w 0x9d255ec4f909fa 0x6d44e0482b9056 0x14f42b441b5960e 0x2c2e33181970afe) (w 0x1b020dac1b50011 0x2e9a59ac65b0bda 0xe1c3274b398cba 0x2d1e2b181ac967f)))) (q (q (q (w 0x154a29bc4170a6d 0xad43404b4d871a 0x2da65bc855a96af 0x2dae2b682150355) (w 0x154a5b6c3a91662 0x8543044b6f8712 0x257a5bcc56d0ae6 0x2e9e3788b9d8922)) (q (w 0x18225d4c2af1585 0x15b401281a907c6 0x29da0d4c3a91662 0x1bbc36d81a9092a) (w 0x2ed61578684975b 0x1bc41ae8145173d 0x15cc14b84729773 0x2abc5dc4bc38c92))) (q (q (w 0x17b434b83170d82 0x1b6c4a689450cb6 0x1a5c59a4aaf8462 0x2eb45da8aae978b) (w 0x13ec3da8bb8955f 0x24fc34b83170cba 0x1b6c3788941129a 0x1ed65578231176a)) (q (w 0x6b2557c6971671 0x1ed45d34b398426 0x2ae45e247b596c6 0x257c4b58145062e) (w 0x1ed4334866d12c6 0x1b6c3788b630462 0x324209846c8f6b 0x2ae65a186128193))))) (q (q (q (q (w 0x1ed44d4c4911351 0x2d8c4be81b516c6 0x1ed63778b2f0de2 0x2e9e0a2813b11c5) (w 0x24e25d6c17d0aa1 0x1ed40da8ca315ea 0x2ed657a8ca28f6b 0x15425dcca690aa5)) (q (w 0x1c6a5e5c53d0afe 0x25fa5e6c31f0642 0x1d043c44bd1964a 0x1eac56386c497b3) (w 0x1bc4172897c97b7 0x326064847292fb 0x272a4bec97d1351 0x19fa4d4c49508fe))) (q (q (w 0xb443434bef8cda 0x25f41ac827117de 0x304e0bc8cb297ef 0x254260dc5d9165d) (w 0x19b45ab4bef97de 0x2fdc5f78ca3184b 0xcfc5b3497d92fa 0x1ed25f7c37706e2)) (q (w 0x6d60da8b6312fa 0x2212387c70f0729 0x173c35b41b5836a 0x2b3c30945cf8d36) (w 0x25f615482788f6b 0x184a195c32b0d85 0x1b125fbc5eb0b5a 0x1542290c6190a42)))) (q (q (q (w 0x1afa61fc5ad0a7e 0x2702636c5ed0cb6 0xc4c1b641b5836a 0x6e661081b898e3) (w 0x22639c33f17c9 0x1bcc61241b5836a 0x31f618b8bc498f3 0xfa641c5b71845)) (q (w 0x322e1e383c300fe 0x1eda0dac1b51645 0x324661f85570722 0x1a5c19485f10d81) (w 0x8cc20f80748653 0xe0423a4075805e 0x102c35f4c9d86fe 0x100c0a54c9f881a))) (q (q (w 0x44c08a86c28297 0x1a5c08c832a8227 0x1d60a180748657 0x1ada0a1c7e70a05) (w 0x19d45b64ca78bb6 0x25f6134897c96db 0x186a658c9df167d 0x103430c4cb38842)) (q (w 0x2c144cf4cb9880e 0x1b8437c8a18960b 0x330e3708c08997f 0x331664e826112a5) (w 0x6f20dac4970369 0x2d8a006c1b7001a 0x5d42a841b5836a 0xcbc1968c38998f))))))))) (q (q (q (q (q (q (q (q (w 0x332e18986d09993 0x24e2666c6591261 0x174c5974ccf936a 0x174c3584cd187aa) (w 0x33562f38bec99a7 0x221266bc4f70d85 0x1f4c21041b5836a 0x33662db87b68fa7)) (q (w 0xa2a648cc3f1922 0x6840de4cdb864a 0x6f266fc02f19bb 0x6fa0b6c1bf02da) (w 0xa2a670c02d0306 0x6da4d0c2891342 0x5ea0b9c1730322 0x31cc1b8417b805a))) (q (q (w 0x1592639c2a906ee 0x125c4424ce38bd2 0x331e2a08cc699cb 0x339e26385bb0d59) (w 0x1b02265c7cf0995 0x127c4e447cf8bd6 0x33ae10d861299d3 0xb62380c701173d)) (q (w 0xc9c36042d9864e 0x33be1308c0299db 0x33c617582f11269 0xe9a679cce516c5) (w 0x308c3dd8ae70a02 0x33de125801699eb 0x33e661185410e29 0x336e13080b719b5)))) (q (q (q (w 0x153a191c2610645 0x7ec1b14cfb8a7e 0x8040fd81b699fb 0x99c21e873c99ff) (w 0xddc1248b9284cf 0x14fc5d64d0186e2 0x1ba63748b9e9a07 0xc9c6018ab71789)) (q (w 0x1b9c5484d0584c2 0x2abc55b8c3a9523 0x9f2557c32704c2 0x1b9433f4d0784d2) (w 0x30f45084d098cce 0xad43368c3c9a17 0x343e37f867e9a1b 0x15ca688c6fb1611))) (q (q (w 0x2eb25b5c66916d6 0x92c1bb4d138b86 0x197427d86be9a2b 0x346612583729a2f) (w 0xa2268dc1970379 0x65c2b385e71996 0x2b3c3084ccb8cc6 0x347e324846c9a3b)) (q (w 0x315a690c5071555 0x1e7c3964d23814e 0x12742478035072a 0x38a1ddc3bb001e) (w 0x314a692c26304ca 0x349e0be82290b72 0x34a633c80c715a1 0x34ae13482ad0545))))) (q (q (q (q (w 0x1b022d9c5b31a05 0x142c2a34d038c76 0x115a2a3c5350a76 0x1d043ca4d2d873e) (w 0x137405284589a5f 0xe9c3dd8c229a63 0x2e461368b909a67 0xa2a69acab90a9d)) (q (w 0x9d269bc25b063a 0x8340ec4d39830e 0x38c3e083a683b3 0x34f61628b1e9a77) (w 0x33c269fc66b1555 0x2c1a6a0c96d1752 0xbac4994d4385d6 0x193422c4d4585fa))) (q (q (w 0x35265be839e9a8f 0x352e22c83fb073d 0x1ad26a6c6db0d05 0x1a0a6a7c4db0de2) (w 0x1b6c3684d51858e 0x174c3fb85589aa7 0x199c34c864e8fef 0x200c3b988749aab)) (q (w 0x356634d86b29aaf 0xd726adc24f06ed 0x134c35a4d5d828a 0x16e43094d5f8d3a) (w 0x10742ce86189ac3 0x2f2e0c08bca9ac7 0x11626b2c6950d7d 0x2cc2374d6789a6)))) (q (q (q (w 0x35ae051827a9ad3 0x2af26b6c69515cd 0x17b459a86c50d26 0x35c622084569adf) (w 0x3b20e7ccc7039d 0x320a6b9c1bd0052 0x88c1ae45ad8b5a 0x156c4bf4c83863e)) (q (w 0x35b63498d6c9aeb 0x2de230bc7870c2d 0x4bc2574b7997e2 0x11bc23984450c9a) (w 0x2cd431b856497e3 0x35e609680ca9aef 0x11b26bdc3fb0741 0x1a126bcc4731af2))) (q (q (w 0x35fe3368d7d8576 0x30de32e85ed186d 0x30d2227c579089d 0x36062bc865b0bda) (w 0xa8c109812f06a9 0x110451c421388e2 0x361615a8acc9b07 0x1b26364821706a9)) (q (w 0x160e20e8583178d 0x361e2f885eb15cd 0x2b9a6c4c38908b9 0x38a573c31f0642) (w 0x6040db4d8b84be 0xe344b94d8d8b22 0x364631b86ac9b1f 0xae456a4d938a9e)))))) (q (q (q (q (q (w 0x16d40c08be09b2b 0x365e3368a8a97c3 0x1a0a6ccc6ff0d0d 0x117a6cdc6670dca) (w 0x17b43da4d9d814a 0x34941464d9f966a 0x8bc3fe8c391b43 0x6ec0de818302ea)) (q (w 0xc6c18c87290ee6 0x2a46228adc9b47 0x6f4576828e988b 0x34d62da8d349b4b) (w 0x2b723dac7b50d81 0x1bec6264da78152 0x2ade55b828e9b53 0x35e26d5c4a90825))) (q (q (w 0x36be2208dad8cd6 0x344429c84a9104d 0xf2401f807b00fa 0x2cd2688c6fb0852) (w 0x30e255bc197156e 0x4ac3694db19a4a 0x11b423786490196 0x11046bc4db38a0e)) (q (w 0x36de16082789b6b 0x15a405983a308e5 0x36e653c8a7b051a 0x29ba6ddc2c11521) (w 0x3662537c1930322 0x162433e4d998596 0x186a6dfc6551b7b 0x35626e0c06b00da)))) (q (q (q (w 0x53c0324d598b96 0x3716598897a9b87 0x370a6e3c6750ae5 0x6042ab4dc382be) (w 0x372e0bb87149b93 0x2dde36e866f16ed 0x7ee0fd81f70acd 0x3736283867108d9)) (q (w 0x373e15b80c301d9 0x2dea6e8c3a91a41 0xd0c3684b7b856e 0x1ee41ca4dd38c0a) (w 0x90c5b247b98e1a 0x19bc6e94b658592 0x37166e289729ba7 0x321c03280c30549))) (q (q (w 0xa96164824f047e 0x153a67cc53f19f1 0x24413a4dd58c7a 0x2cfa6ebc18104be) (w 0x1f92137c3e704de 0xf9c1c383851b9a 0x2b662ed8ad89b9b 0xa726ecc69f0011)) (q (w 0x9ac170429d96b2 0x2ad61c28ab496b3 0x376e18482fb1339 0x1afa6eec04101d9) (w 0x15e42f68bc70a3e 0x21243a18841158e 0x49609280cc9bbf 0x159a6f0c48513e1))))) (q (q (q (q (w 0x210453d853d0af2 0x16943054de38bda 0x1ab432d8de29bcb 0x264c37e8a129bc7) (w 0x379e37e8b2e9327 0x378a6f4c65b089d 0x15426f1c5b50d16 0x1b0a6f5c53d0af2)) (q (w 0x197c6648c3909fa 0x37be2da8dea9bdb 0x37c61a186010da1 0x115a6f9c33506dd) (w 0x1bfc4cc4df58706 0x1bbc4fc49998df6 0x1b945cf4df793fa 0x37ee33386811bf3))) (q (q (w 0x30226fecb1f1a85 0x199c6a64dff9522 0xc7c2fa86c09a9b 0x4ac3644e018cb6) (w 0x380e0d382a28d93 0xa8a702c55b1285 0x116a703c023004a 0x29f42b24d4b9a96)) (q (w 0x18b46f2862a9c13 0xa8c095829e9bcb 0xe2c1c78a5c9c17 0x69c336856e8717) (w 0x38361358b06871f 0x16e46f54e0f84f2 0x19342364e11830a 0xa7a70ac29f1c27)))) (q (q (q (w 0x385e13681a3068e 0x12be64384af00c9 0x2f1a1d5c0270755 0x2d0e2dc8e111686) (w 0x184270cc0251679 0x2a3435645758aea 0x13ec27c8d329c37 0x387633c81249a67)) (q (w 0x387e19a826d053d 0x231c5048d2913f5 0x388624d8481091a 0x388e09784b10825) (w 0x38964fd84411411 0x3022698c6451a61 0x17443594e278cce 0x38ae1cc845a9c53))) (q (q (w 0x6da716c07b0081 0x1bbc59d4e2f8ee6 0x38ce39486409c63 0x96c04c882b0519) (w 0xbc0168db09057 0x161411881b69b63 0x1f441d38ce29c6b 0x10ec21e8a570f8e)) (q (w 0xeb601383ac99c7 0x10ca1d7c027075d 0x1bdc5c04433804e 0x2c1665f8b049703) (w 0x221265fc0a316c5 0xb345484e378152 0x264e4cc89929523 0x35024cccc1b1689))))))) (q (q (q (q (q (q (w 0x19e460c4c1b9a86 0x2f9e1678be69833 0x2d2a6a0c6eb1be1 0x196433e4b4b8afa) (w 0x30de2bc8c369be3 0x2f0a5aace0716a9 0x19e40644bc38cf2 0x6d60d881b48193)) (q (w 0x1ee2685c8b31a15 0x16145f047b986f6 0x34ce2058d3297c3 0x2af2599cb491665) (w 0x2aec2a34abd8816 0x291e3318a468a8f 0x361a537c01d14dd 0xdec1c54abb881a))) (q (q (w 0x2d2600c8db08717 0x33d20d4c6770351 0x327c0f74cf58816 0x361e3528b0683df) (w 0x2b5a6d8c6771569 0x10cc48b4ad78882 0x2f8e33c8be2922f 0x377a699c37d1a65)) (q (w 0xdf467a4ddf8cb6 0x38e61348ca299eb 0x41a71dce270cfd 0x87c3fe4e3d8252) (w 0x6f41318183045e 0x1dcc601828f172e 0x65c33180330e52 0x307c5ec8568843f)))) (q (q (q (w 0x2f6629e8663032e 0x2f6269bc65f1a6d 0x368c10f4bd98afe 0x87e0cb86630066) (w 0x214c6d1cbd31805 0x15a440688090e52 0x14f432f81970afe 0x100e20181489c7f)) (q (w 0x1f1a720c2b30541 0x19fa721c0350e62 0x1aa45594df79bee 0x9b433c84410192) (w 0x288c18e89609567 0x391e18e8ca29c8b 0x325a724c26b1549 0xddc1b8820900fa))) (q (q (w 0x169c1eb4c978042 0x1c441668d1087af 0xdc41298b928b4f 0x11046964e4b86ee) (w 0x393e2f68ab89c9b 0x13d219bc33705b9 0x1ffc55f85510c62 0x11c6524e518b36)) (q (w 0x1040734ca58216 0x3956135827a9ca7 0x9fa72bc327109d 0x100435a4b27964e) (w 0xb1456a4e598d66 0x15cc0138b3c9cb7 0x155a70cce190cd2 0x165c4e94e5d8b6a))))) (q (q (q (q (w 0x16744e74e5f943a 0x242a72fce5f0b22 0x3986484890d0af2 0x398e2bf85911449) (w 0x398c50d85851439 0x2cd44a24e619cc2 0x8c45094e65928e 0x8c44794e67920e)) (q (w 0xbf44a34e69928e 0x2b843ec856e9cd7 0x39be34f8ada9cdb 0x287c51685b51465) (w 0x39ce17e89509ce3 0xd7273ac5b51359 0x14863d7881f0a42 0x39de31f86310511))) (q (q (w 0x39e62c88e4f1795 0xa1a73dc65d127d 0x3972143c28f0c6a 0xa3e2c881830726) (w 0x39f650d81811289 0x37aa73fc0a30501 0x10743084e4f9c9e 0x305c2c787ff103e)) (q (w 0x382c70b80649d03 0x38442bc8ab880cb 0x1bc45cd4ab98b72 0x19545ba8e109737) (w 0x2a1433e4e0b8b02 0xa32741c2611cae 0x236a742c265016a 0xe641e1410d821a)))) (q (q (q (w 0x96c18e884e9d0f 0x15ec5ba8734909f 0x2dd615e8b1e8e6b 0xdba744c1810375) (w 0x19c46d94e8b8582 0x395e1308e569b67 0x1cfa746c197050d 0x1cbc38d4147828e)) (q (w 0x9ac6134e8f806a 0x3a4627186b8984f 0x236a749c26914e5 0x2afc33e4e95814a) (w 0x15861ce85609d2f 0x148274cce7f11b5 0x331c0d0452190a6 0x3a7634f86b69d37))) (q (q (w 0x3a4a74fcc210375 0x3ec07b4ea18146 0xa7c70e829c9d47 0x107c39580349c3b) (w 0x186c0df870d083a 0x65c227417382e6 0x1c3615f8a86889f 0x37c220dc41b0c35)) (q (w 0x32c23b472b8b1a 0x2a1e121801688ef 0x3032752c06d0c31 0x1aca606c67904da) (w 0xae45664ea78de6 0x30563348c149d53 0xa8a755c2cf1625 0x74c0b84ead84da)))))) (q (q (q (q (q (w 0x74e27388da82e3 0x27c44e481a912b5 0x139c46941a993ee 0x2b02757c96912b6) (w 0x3ace5838eb184da 0xe145594eb585ca 0x3242548df49d6f 0xea40118aab1d73)) (q (w 0x38944fd89d516e2 0x289e5138a0912ce 0x16ac73186ef0d61 0x1e2453485550aa6) (w 0x39f45148a1b04ea 0x155613886310c6a 0x1ac61d48ab31b5d 0x281c3c485911771))) (q (q (w 0x282c0c0887904ea 0x37642aa86b11406 0xe2404782e5160e 0x18d451c845708b2) (w 0x197432d86bb0c62 0x197422087e48aab 0x255c75a89d68d63 0x289c06886b10aaa)) (q (w 0x146424d849105fa 0x194c32d865f0cba 0x3222aac6510d76 0x238446e86b18752) (w 0x275a559ceaf11ce 0x139c5058a290d62 0x22358ceaf1566 0x139c4704ab389a6)))) (q (q (q (w 0x2acc35884411416 0x196c35d855505f6 0x126c28c865d0cbe 0x6a22aac2fd0922) (w 0x15544fb89fd10f2 0x126c24882fd144e 0x194c35d86510a32 0x6a632e865f0cb6)) (q (w 0x27e22aac6af0ab5 0x194c4e046af892a 0x289e21483c28d63 0x2e7a559cc210aa5) (w 0x28025dcc1a9117e 0x19743288bb9185a 0x6a600486b10352 0x6a25dcc3a91a21))) (q (q (w 0x386450741a985fa 0x941488b3e9843 0x1a1460283a91786 0x2f0e1688c5c8523) (w 0x2212616cb2913e1 0x12544f84dd9892a 0x398e1c18d709c33 0x39f62dc85911759)) (q (w 0x39f2757c5910aa1 0x30944ae4e7d8c62 0x2fea75ac6f3189a 0x2fee4b18a25056a) (w 0x25744b286fd1899 0x386670c89ca9d77 0x3af624a84911399 0x1ac475d82b518b9))))) (q (q (q (q (w 0x19445fd865f0cba 0x2fee358865f0cb6 0x263c57084911325 0x6a432d8bfb132e) (w 0xa444c649938d62 0x25444c8898f092a 0x197c32d8651132e 0x2fee35881a90cba)) (q (w 0x273275dc2b50d09 0x197c24a89571a1a 0x25a275fcbfb0d62 0x9d2760ca0b0522) (w 0x6042c885b514da 0x2582536c6310c6a 0x3b045368a030522 0x19442488ebf1d6a))) (q (q (w 0x264c358865d0cbe 0x3082148c09917f6 0x2fec14885491a1e 0x221424886510d62) (w 0xad42488d0a8523 0x2fec148896313ee 0x197432f865b0d62 0x264e3798aea8523)) (q (w 0x36bc1d4849b12ad 0x258c4ae8d0f12be 0x197c32e829101a2 0x194475d86510cb6) (w 0x2b4414b85728523 0x6a4148898a852f 0x2aa0d4c6531382 0xea46d7429182c6)))) (q (q (q (w 0xa5e1d4829694db 0x1164047838916b5 0x18c6318863508ae 0x328a31ac3a91af1) (w 0x6a45914b5b8cbe 0x6a632f8ca31d52 0x7225fdcc510a9d 0x30720e4c07f010a)) (q (w 0x352422b4c21856a 0x194c0d489c09a17 0x343e36d8c088353 0xb945838bab167d) (w 0x2c1c13689df0d56 0x6a460449df85ca 0x19444ef834b1757 0x277e0d482e5160e))) (q (q (w 0x235c6a4c2ef160d 0x3aee5cd88da9d6b 0x277e15a89df1315 0x2daa75fc3e7167d) (w 0x198c760c7dd070a 0x28d24efc9df1946 0xbf446b4ec398b2 0x226edcddb11da)) (q (w 0xd2c6584ec585fa 0x194413686a51963 0x277c15a81a91d86 0x306c172899c9d87) (w 0x277c15a8ec3160e 0x370c5b38cac9837 0x1f743f28dd30a22 0x102465186630cca)))))))) (q (q (q (q (q (q (q (w 0x374e3288cad8da6 0xf9c33186030fb9 0xc2446d8dd310d6 0x180e32886d10012) (w 0x374e4b486651415 0x3b0e469866511c1 0x32962048dc31949 0x329443586650fc9)) (q (w 0x7546e983091d86 0x1434256850f05ba 0x1b9c36986030966 0x6a44ac86511756) (w 0x9c460d82d113be 0x31346e944ad81a2 0x1b9c656450f8dce 0x2dac3ee46038ca2))) (q (q (w 0x180c013886b0cc6 0x236c068827105a2 0x277c5d5850f0612 0x3441388c1b05a2) (w 0xcec45083d88a1f 0xb440d484ad0a1e 0x12b606882711836 0x3022287c6090add)) (q (w 0x6a425686038d4a 0x2c1c1788008895b 0x28d2256c9df095a 0x19fa304c92f060e) (w 0x1824373892f8ca2 0x306c16884ad0352 0x6a6068827113be 0x24ba256c491173d)))) (q (q (q (w 0x39cc4b446098db6 0x306e17e898a93bf 0x6a416586090012 0xbf44cb41a99756) (w 0x33c44ce46099452 0x582652cb0705ca 0x102419c41618812 0x1fe620487f88673)) (q (w 0x2aa254dc4091535 0x10245f24aa98812 0x1116204844497cb 0x8f25aac40916a9) (w 0x10240fa423d8812 0x1d6e204875a83eb 0x2efa5c9c4091725 0x10242774bbf8812))) (q (q (w 0x321e2048c8689df 0x2052421c4091085 0x102411c48158812 0x2d9e2048b668473) (w 0x31ca5f7c40917dd 0x10243fb4c738812 0x32b62048d008fef 0x2fc2680c4091b85)) (q (w 0x10242574bf18812 0xa9620482a4895f 0x32226e1c4091c95 0x102464b4c898812) (w 0x1962048064992f 0x10266478c1311e1 0x117a609ccd10ab1 0x136c6854dd3896a))))) (q (q (q (q (w 0x39ce32886849c97 0x198450641a98352 0x1e5c3f246619456 0x23c1c48dd29457) (w 0x275c59d891c9ba7 0x27cc27188de9677 0x3b1e2d283e69d87 0x3b2601180250539)) (q (w 0x151a765c49513f9 0x9c239416182c2 0x6a44e045478046 0x20b6068882d1d9b) (w 0x116c767c4e70155 0x11041cc8a391da3 0x17f414d85709da7 0x165410c896116ee))) (q (q (w 0x15c617d88e28537 0x283c0c0863109ce 0x3b4c14d898b093a 0x34413883a916e2) (w 0x19645d5882d0882 0x1274508429b9d9a 0x2c8c76686550536 0x18c624d89d48537)) (q (w 0x34441481a9142a 0x9b4327429b8536 0xbf450b48298d4a 0x262c766829b093a) (w 0x20b624e8ecc8537 0x3b34416849713e5 0x2ac22d429b8536 0x237c7618160905b)))) (q (q (q (w 0x2aac6d9802306a2 0x141c28c83a907be 0x58636f8699177a 0xd4634c84db0d69) (w 0x27f45148dd11415 0x285632b87e492c3 0x23821a8c6df06a1 0x2dde34c89f115b6)) (q (w 0x2ddc0b0835113ed 0x194417d89610dbe 0x125c32b865501a2 0x27241a889d682c3) (w 0xbf424f849702c2 0x5865d5829b1d9a 0x26444c78dd11319 0x125c24f8161132e))) (q (q (w 0x195414d8bab0ca2 0x209a0b0cecd0cae 0x2b6a14dc253085a 0x12745cf43518dc2) (w 0xf9c1c146579d9a 0xe1a1cdc39b12c3 0x15724cbcb31004a 0x1a640044b778736)) (q (w 0x167c2ca89ce9b67 0x2ef41a08ca28b3f 0x37463768659142a 0x195c7668bab1b66) (w 0xa441224db382c2 0x9c450a8bbd06c2 0xcc2148c6ed01a2 0xa4467943319536)))))) (q (q (q (q (q (w 0x58432b8bab1d9a 0xd84504429181a2 0x226c4b38a9b0cca 0x21ac19841a98352) (w 0xd0c0d48659123e 0x2eac37682910682 0x2aaa0d4c1610cae 0xbc44bc4291870a)) (q (w 0x2ef435282910663 0x1bb43288a150a0e 0x2a6e1ac8ecd020a 0x247c4ad85070521) (w 0x19640828a9b0682 0x36cc5d581a91d9a 0x5841ac86510cae 0x6a60e9800882c3))) (q (q (w 0x273a32bcab51945 0xa9a54dc5990b1a 0x195a55ac34b04da 0x3b3432c81610ca2) (w 0x28742c989d282c3 0x196465146579536 0x2eae32a87dc9537 0x25e2550c0b31541)) (q (w 0x27f26d9c98f05ca 0x3b564c78ed385fa 0x2352198c33113f9 0x3ad675a82fb05ca) (w 0x33a2652c2711949 0x1a646e84ce9892e 0x19540b087dc9ba3 0xaec5b141619d9a)))) (q (q (q (w 0x196c46142bb82c2 0x19745024ecd9196 0x2d8a330c6610cb6 0xaec7394ed782c2) (w 0x1e1c30d42bb9382 0x3b6e18b8b069db3 0x232e465865f1155 0x318432f865d12b9)) (q (w 0x3b765ad8c0898c3 0x319432d865f12c5 0xaee15d8edc98cb 0x1e9a76ec2311ac5) (w 0xe146944edf8072 0x1c7e38f81489dc3 0x2dea6cec4e71b39 0x1b2c2384ee3806e))) (q (q (w 0x1b2e32586490542 0x3b726a9c6991aa5 0x296c5cf4edd8bce 0x1f3607087cc94b7) (w 0xaec17e8b8f0011 0x3b9626a839a8577 0x1e9a15dc2bb1315 0x3a407780c5006e)) (q (w 0xaee15d89c09dcf 0x232e16682b51195 0x3ba651a865d1415 0x3bae50c865d1401) (w 0x1b9c0b088cb1ce5 0x2e460638b909197 0x281a15dc8cb0575 0x24ba465ca310cba))))) (q (q (q (q (w 0x54c3d342bb8576 0xaec4e0492f82ca 0x2fc2518cc990577 0xe145684c99870a) (w 0x265e4cb8be29ddb 0xaea50aca150575 0x5640734eef891e 0x3bbe7778b9e82b3)) (q (w 0x36ca778c4991319 0x2f8c694864d1962 0x2372658c6990752 0x32c424c89c91766) (w 0x194c5188ed705f6 0x238a658c2bb0ca2 0x328a779c9f31766 0x196417d8ef31962))) (q (q (w 0x32c650a8ed70576 0x3b12779c4991391 0xbec46d4cb19962 0x262c7778cb09deb) (w 0x2ab62838aac9963 0x285455680c71945 0x28c415d86590ca2 0xaea556ccb11dae)) (q (w 0x1d4c15d4a9b9536 0x19347708be3110a 0xd0450a80c71c82 0x3b5c5568a310ca2) (w 0x374451847539536 0x2a6e55687530576 0x285406386cb1779 0x19441a08b630566)))) (q (q (q (w 0x28c43a986ed02c2 0xa444ad46cb955a 0x141c0b48361020a 0x194448f88ab12d2) (w 0xd6415d865902c2 0x2a6c5568a310ea6 0xf45bd41618d96 0xaec0b08baa8523)) (q (w 0xaee01e8b8a82c3 0xd860b08e7b1299 0x272a365c6ef15e9 0x27c23a9c9d90cba) (w 0x2ec232ec9ff0cba 0x1a7c59f491f8152 0x28c634f86b2942b 0x24e254dc39d1705))) (q (q (w 0x32944a54aad9d8a 0x21bc49c4b7b9a8a 0x26e65ca89b89717 0x2e5647982fd1221) (w 0x22125d5c60d1331 0x17643854bbd814a 0xe7a652c6b717c7 0x329435a439f87fe)) (q (w 0x2a6e1fd8a9a87ff 0x2c1c652c2e903a5 0x1f163e287649963 0x351609a813d0e35) (w 0xa9c16f820d0359 0x390624788849ba3 0x39ee1748eb51265 0x2d1259ccb390541))))))) (q (q (q (q (q (q (w 0x8476f4ed785f2 0x3b8676b89389dbf 0x3b825f1cbe30d69 0x1adc35a870b0bb2) (w 0x2382777c4e70d3e 0x3be649f8ef785f6 0xe9647383a511b9 0x1c2a034c0690805)) (q (w 0x1c2e35b86b50ba6 0x3ab26e8c26d1ba1 0x2b0a59cc26d1672 0x3a8446d4efb855a) (w 0x18dc35e85669dfb 0x1fb61c387ec8d7b 0x111402d814d1ca5 0x5360638679075a))) (q (q (w 0x3062729c3850889 0x56277fc64d070a 0xd241a387a71dbe 0x18c209847082b3) (w 0x6b60d686490d52 0x3bba780c48f1381 0x1112777c885055a 0x19e41a48159004e)) (q (w 0xa9c0d68dd082b3 0x9b433c814d02b2 0x53624187e50ac6 0x237c22081d308b1) (w 0x74c46f415985f6 0x11162418ef6835b 0x376c0a68f0102b2 0x120c3f2414d829a)))) (q (q (q (w 0x3bbe7778ec482b3 0x376c011826d1429 0x3c040a682991dde 0x5345de8ef4829b) (w 0x53615689391e02 0xef4209812301cd 0x11c422c845b0952 0x19e45688441075a)) (q (w 0xb94241897a8533 0x158c6d98299077b 0xef26edc14d1e02 0x376e0a68ddb018e) (w 0x24fc14cc0c70531 0x158c6ed893d0906 0x23426edcf01055a 0x21bc49e80a51cf6))) (q (q (w 0x3c04156814d1bb6 0x1ada0a6c98b1382 0x2d526edc4e7048a 0x31c07580e900f6) (w 0x3c04442407b8cf2 0x27ec23c8a0896ab 0x32660638c989ddf 0x14547774ef78cf2)) (q (w 0x2ce2777c14d1dee 0x237a59cc679018e 0x16ac6e44ef7977a 0x1c2c35b83891406) (w 0x3be434f8d9d09ce 0x24fc6df88311682 0x1ec77785890906 0x2c8c0a6826d04f6))))) (q (q (q (q (w 0x282c17e893e8e17 0x3c0e136807b0906 0x3c0a782c4831df1 0x534385826d04f6) (w 0x15fc689470b9382 0x2ce47824d138a7a 0x294053814d0ac6 0x1c2e4e08eef0e16)) (q (w 0xef61de8483127d 0x5342b182991a0e 0xa8259cc70b1dde 0x31c2208eff0426) (w 0xb9449f42138cf2 0x29c10983bc9e07 0x1c2c777814d1672 0x2ce617289488427))) (q (q (w 0x23aa683cd07160e 0x2c1c68380a505d2 0x534777870b0426 0x394a0a6cb9f1316) (w 0x1a7c5e48679018e 0x84e76287e504da 0x27da385ce2305c1 0xa66502848f0532)) (q (w 0x120c49c821311b5 0x9b42208ac08427 0xea424c893a9a0f 0x31c247893d15a2) (w 0xbec4a2893f0cee 0xbec181894a9c47 0x388e2418e229ca7 0x84a4cbc9971391)))) (q (q (q (w 0x9b4539814d1c46 0x29ce6d9893c8427 0x236a6d9c0fb1cf5 0x123c4cb8bb11cf6) (w 0x118414c8b7b0932 0x84c1de8213029a 0x265c4fb42139d26 0x3bb40a6848f0932)) (q (w 0x145414cc679018e 0x24e40528444877b 0xa6614c8213077a 0x32621dec48f13ed) (w 0x29c1de85150cee 0x84c0a68299055a 0x2f8a0a6c98b1382 0x2942738ddb048a))) (q (q (w 0x5360a68b9e8427 0x91649184811239 0x53214cc0c717e1 0x120446e414d9afe) (w 0x3b247568354877b 0x8c012805f00c2 0x145601e8b5c888b 0xeb42418e2113a9)) (q (w 0xadc1d682990fca 0xadc2228515029a 0x2946244299829a 0x2d7633c87e4932f) (w 0xa625d8c02101d5 0x36c44e0848316ba 0xadc5668b9f029a 0x120453b414d829a)))))) (q (q (q (q (q (w 0x18dc63642998fca 0x2d7653d8ac70ace 0x325f1c72d0069 0x34945f8c20f045e) (w 0x13f406087450e92 0x6c20685f506fa 0x39dc2b4826517a6 0x65c6018e8d148e)) (q (w 0x20bc5638a7b14f2 0x2d7a624c83b0ee6 0xc746244b5f871a 0x2b1c6d14c498b12) (w 0xe4c01a4c9994f2 0x368e1c985529aff 0x36c65a282e7160d 0x29ba4e2c18d1389))) (q (q (w 0x376e144828b017a 0x38a710c5db1461 0x3043a2874917e2 0x98c13281190bea) (w 0x300c64c8e8d148e 0x29ec53c831d032e 0x2b061358ac097e3 0x32647468e771979)) (q (w 0x29ec53c81970b12 0x27164e28e56997b 0x155a201c0710805 0x1a7c58343f187e2) (w 0x1a2c6738aba9c47 0x39ee72a8d429cef 0x328a756c69f07fd 0x741434eed829a)))) (q (q (q (w 0x4e40a34eef8036 0x248471889f88273 0x2c1c11282310d3e 0x51e09f82e906ba) (w 0x9e2782c2c71ca9 0xd72783c26b058e 0x2852784c22f027a 0x191c7094a1584d6)) (q (w 0x1b1c326870a9c27 0x26c2363c3df16e2 0xa1c145818d0c76 0x31246df470b8cea) (w 0x113622685529363 0x1e443c28b41183e 0x31262bf8caf0a7a 0xd72785c2010511))) (q (q (w 0x1c2a786c133045e 0xea41ef870b8166 0x3c4600680349e1f 0x3c3e5638a791e1d) (w 0x395a6d1c1831b45 0x340c1444cbb9976 0xf760cb83dc9e27 0x2a8c78ac3a31ad1)) (q (w 0x3c5e0cb85890ad6 0xa023fbc6ef0fed 0x3c6e0518f19858e 0x2f4c31b844d04e9) (w 0x11365a087850d86 0x17b43c988530d89 0x2db43ee8f1d995e 0x1fdc2468b2f14ee))))) (q (q (q (q (w 0x1f343634f1f863a 0x1f361c287dd18ba 0x1e443c988530899 0x24ac05985911016) (w 0x312449488790d8e 0x1a7c2048927123a 0x11362468a768813 0xc7478e869f0f9a)) (q (w 0x12342048e31165e 0xc7417c869f1e3e 0x102423c87e48813 0x3c12204cb55029a) (w 0x1d045eb47cd8146 0x1b1442b88550e52 0x24e25ebc31d0bda 0x3bb45aa84090f9a))) (q (q (w 0x28c16380e88813 0x3126246893a8f9b 0x24fa602c945180a 0x4cc3e68c0508f2) (w 0x299c11882e506ba 0x1c7405982611806 0x215c3948e57031a 0x1f3618e86970d86)) (q (w 0x3c764a28879128d 0x300c3e682e51e36 0x1a5c36188570e52 0xc742048b0704c2) (w 0x1482204cb551dda 0x32bc2f685850f26 0x3b02290c231063a 0x14862908b55029a)))) (q (q (q (w 0x249a3e6c7f7165d 0x2cea3fbca1d1c62 0x1aac24689d30dde 0x112439e492785f2) (w 0x2d043a08c1f0d7a 0x14f43c887950f0a 0x96c0cb8caf0afe 0x38c451244498302)) (q (w 0xea45b54ec19252 0x1fdc49384491d82 0x1a7c18e82f90f9a 0x1f3671889228893) (w 0x1a7c2908449140e 0xbe427d8b55029a 0x10262048eed10de 0x65c2c286bd1669))) (q (q (w 0x1e4c42987950e82 0x28c163827a8893 0x1e4e78d89388a43 0x15b2204cb550812) (w 0x102444247f7870a 0x249e57089448813 0x1024762879316a9 0x316062846e8813)) (q (w 0x2cd42248ac5148d 0x24f2562c5ed0b0a 0x18ec6014b6b95a6 0x236a224c449158a) (w 0x2f6c1ae44098812 0x1e5a562c2310bda 0x11e4498895d058e 0x2c1a5edc14d05f6)))))))))) (q (q (q (q (q (q (w 0x256a760ca1505d2 0x10245aa814d17b6 0xbfc23c87cc97b7 0x1bbc33f86430cd6) (w 0x3bb65eb8b2e8f9b 0x2c1c7838c05127d 0x11e41448697031a 0x29e45638bd30d86)) (q (w 0x4fc118835d0f56 0x3172602c2fb063a 0x30144a38a25058e 0x1f3617d87cd1dda) (w 0x27dc33482fb16d5 0x1f340a387ab1932 0x313449f47cd863a 0x1bbc5794c0589f6))) (q (q (w 0xbec3e686ef180a 0x19ac0118ec095e7 0x11bc0138ec0980b 0x251c503866b180a) (w 0x13ec27b831d0892 0x1eac7878c48980b 0x251449f8e6906ba 0x30144598ad3063a)) (q (w 0x13dc09f82fb15e6 0x15ba09fc7cd09f6 0x21e44e489f91dba 0x2cc4fb818d07be) (w 0x19ac69b8caf109e 0x1ec43a187ab14f2 0x19ac5b5831d028e 0x13dc27d813f13e2)))) (q (q (q (w 0x11e44d1413f8f9a 0xc0c4a582c70606 0xc0c4fe414785f6 0x10245ed813f028e) (w 0x10f4060413f96aa 0x4fc59141478872 0x1b0c34a8aba827f 0x35b436043df8d8a)) (q (w 0x4fc4c544099576 0x10f62f68b5c827f 0x3bd23e6c66916f1 0x275a4d1c13f1766) (w 0x165433e4ad38932 0x268e4d18ec495e7 0x26c46df8cbd105d 0x84c49649b1863a))) (q (q (w 0xbec17c815911d6 0x1a7c0e983fe96bb 0x4fc4d18b5c87ff 0x2dae2418a0a96bb) (w 0xbf45194b7985fa 0x268e4d18b5d16f2 0x29c22c8d231961 0x4fc4d184411272)) (q (w 0x19d42a383e296bb 0xbac613898096f3 0x2de406889b11452 0x116426a845b0736) (w 0x1c2a5bcc0a70882 0x2602385cb710752 0x352a5edca2905d6 0x2b1c7248bdb0e16))))) (q (q (q (q (w 0x26c418e882f14f2 0x26c6053844101a2 0x19f45edc59507a9 0x24e446d8b791362) (w 0x2de618180089363 0x11c24d8cca31362 0x26c44e04c0583a2 0x2d7409f89a3029a)) (q (w 0x268e4e081591646 0x265a4d8c0a71e31 0x17441f34b5d870e 0xff44cb844316ba) (w 0x367434f84e70d6e 0xf525aeced707fb 0x2d7477a4c49994e 0x3c125aec13f10de))) (q (q (w 0x24e2658c939014e 0x14864cb864d0a42 0x148417489b111a1 0x4fc5ae8cb1160e) (w 0x227c1c345219346 0x270c3458c9c96bb 0x32c62908ec4993b 0x2c1a69bc9a30f26)) (q (w 0x29c1638d9d9caa 0x39564a588ed05d2 0x234405382c71cf5 0x32c469b8e550606) (w 0x262c29089a3027e 0x6342f38b52827f 0x11cc0968daa8a43 0x116c1cc83ad1a7e)))) (q (q (q (w 0x37224d1c66b175e 0x16d42c886ad1002 0x4fe09f8b9e9003 0x20ec65e877317e1) (w 0xc742c48dbf105e 0xc742248bd697e3 0x2ae62f68ab88893 0x102e206840b0d89)) (q (w 0x2a725ebc2c31ad5 0x28469c4a9d8146 0x30d62bd8c349963 0x4fc16784791455) (w 0x6bc0e44a2b96aa 0x22120d7c43500ba 0x28c46d41c99456 0x25ec2738eac886b))) (q (q (w 0x3ad2515cef91246 0x24b21ffc8cf07fe 0x2ecc1098a2b0906 0xbec17c82e507fe) (w 0x6ba109c2710392 0xf462083c9072e 0xef477c41af859e 0xb941228b0707fa)) (q (w 0x6bc13882fb05f2 0x305458d84110f2e 0x4fc0a68213059e 0x2a7c49c414d8392) (w 0x3b140e4813f029a 0x72409f8a9f1272 0x110c6b3413f9316 0x4fe09f8b9e829b)))))) (q (q (q (q (q (w 0x17b453d8ac71aed 0x4fe09f8c08835f 0x22ea0e4c1971c69 0xfc2109c49d196a) (w 0x13e4361424587de 0x4fc5b143bd8d2a 0xfc604c8b6287df 0xff627485df0d6d)) (q (w 0x75c17080f51d7d 0x1a7c1fe866d04da 0x2e7c24883ee87fb 0x334c54d8b8287df) (w 0x10461f7888487ff 0x154c2a885b70e1d 0x1ad2274c6370d2a 0x1cc43ed470f8d3e))) (q (q (w 0x7fe0ff8566925b 0x2d122b3ccbf1145 0x1e943e84a2b9526 0x1a5c34986950622) (w 0x2e0e71186b49537 0x268260ac26b05bd 0x2b462b4c419a4a 0x310431d8dec996b)) (q (w 0x1f7265ec40b1342 0x2ea44af4cd3834e 0x32fc13f4d37863a 0x32fc1404d679146) (w 0x2c1c65f8c569ad7 0x1aec1ac83ee9aef 0x36ae1628b2287df 0x271271ac6ef1899)))) (q (q (q (w 0x30e24e2ca79158e 0x10ac3d34e558282 0x30ae33b8c2a9cd3 0x393e0be85b91c9d) (w 0x2bd273dc6fb15e9 0x3b061f78eb58de2 0x15961be83810ac9 0x282a76ec43504f9)) (q (w 0x1440a44eed88fa 0x3c6601b80ee9e0b 0x3ba6eacdd508a1 0xe8278dc15d0146) (w 0xbf449c4b7d96fa 0x393e2c28e4e9e3f 0x24c2790c49513a5 0x277e1ac844913be))) (q (q (w 0xd644ef86091289 0x2c8c5668dfd1cd6 0x28a422489688c13 0x2b343048911145e) (w 0x277e2248ca28c13 0x32e2735c2af0fba 0x1f4a567cc9f159e 0x95a3e9c02f0066)) (q (w 0x3c8e0f981f103aa 0x2cbc3048e6b1e3d 0x3b144a54e6b9646 0x28a42248969055e) (w 0x39ac3048a2f1222 0x39ae01981bc8c13 0x20742d18b41039d 0x2aec5fb853f1036))))) (q (q (q (w 0x1dd418b823115ce 0x73e18f83211872 0xc0c4548d771145 0x1dd617e832185d6) (w 0x2c1c3c98f0711a1 0x1dd417e82eb0606 0x1e4e5d489388eeb 0x2aee62e82af1271)) (q (w 0x2b9e18e87931945 0x30e255dcabb0c11 0x338409b81411882 0x29e4533877306ba) (w 0xa2a620c8411096 0x331c38a80b504ca 0x1eb453c8b41051e 0x153a6bbc5910f56))) (q (q (w 0x3104792c37b0702 0x15c3b281a11883 0x50406c81bd003a 0x1ffc1ae8cc7026e) (w 0x212c4238a670ee6 0x108206cc5910462 0x1d9c3ea8d7719be 0x12543e887b71846)) (q (w 0x339c2f583ef0a32 0x17c406c86ad0976 0x1ebc3b6868b0f6a 0x186c3d68b41198e) (w 0x8c42c887b10e86 0x19bf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(4,2064508),(6,10920940892388331929605),(11,3570132465858263811203232050970677),(26,9740205143287027277828),(31,92369178460297),(32,109962438246537),(43,14942214005766452543494),(50,4989935807690343668851409366941830),(52,1947304454500553425822304320954374),(58,129661463554701342867070988),(61,7932928714643803938964),(70,129660319644891343849947155),(96,10256777031044749778962),(98,999917328065093785),(100,76775054668776904834203831),(101,100066162573463),(102,117658348617879),(103,117659959279767),(108,4248452592374806584686736398073970719583445017),(111,55617081717386495095152791),(113,14499438098204019703812),(129,121506639339669),(130,8154023897059201384501),(134,990879888884989980),(137,14093884496544901898271),(146,117658147291287),(152,89464348038150891455676424),(156,123616244075262640916799494),(159,1144037463540572278),(161,14462679751585358856222),(163,10256772556582583205911),(165,1947304459941199242945950717706246),(166,139102919499924),(172,14362288225),(176,974901),(182,10920940892388331905032),(184,589418575400086478600876752366375503429667),(185,18481602068265278406380354024298124542616476828670558900109316),(189,89464347790447414392070149),(206,10846928735012546469922),(207,10847144907794660253730),(208,10847144912193109418018),(212,121510330073116),(213,100067236446375),(214,1139532212229275676),(215,1022576860198437436877838008382),(218,8117522257817988202537),(220,107900466539568310081847304),(228,89464680079549716725309476),(231,6378283305543315235064983112844134199216304113801658659635206),(232,1396198906136059959),(233,139103053717532),(235,1058450378587562157),(236,128654404575399),(243,7896044164967907401751),(246,12950091770787864870978),(247,285879952189649324631225289022997450960780896705519622),(250,77077913200373681049804934),(253,108203214755541699262816303),(255,886400735498763035597200678959),(261,1076457628526428294),(263,14794640053176776130566),(265,1008922874965074017),(268,1080989263015518249),(271,4828252910062378182784755912204668266573144070),(284,470472832268452340634542653498),(286,1085464828586475654),(290,13134550210374026240036),(298,8855234388183685071007),(307,126035018231857714397929491),(311,619044377214654560521313239220),(323,1396149973036613654),(327,107599010140682712871411717),(328,1040442027123482777),(331,74357461270452779420688567),(332,14362935393),(333,77380144781395173091844241),(334,855785096552431766),(338,609124836751509062139663032454),(349,1026937276763283609),(364,777464732567262873716017938458),(365,3137913),(366,104466155389082),(369,7261417110544757609586150143877161),(400,684615867199553560),(401,11437512782895236112425),(404,14093884494345543311407),(405,14093884494341919203351),(408,1135023666812846133),(409,2555863408085367002833756348465158),(411,869297544165146778),(412,869299743993495686),(424,9408979025750845300893),(431,8892344075504718520480),(432,139652339499127),(433,277332120402588647808542720046),(437,8302034753246343725201),(444,67),(449,1613958),(450,199),(451,1728646),(453,2150185509078721673959301611405318),(455,1121527164602605737),(458,11953868503918762827780),(461,1053968221517553861),(462,116561924391109),(463,125357748953229),(464,125358554316997),(466,8486403079599613861916),(467,179226167279687),(469,14362935495),(470,15436677319),(471,15436792007),(477,4464548956787638927369),(478,14093884494344469831742),(479,1153054011597127791),(490,1867876),(491,1067482317055287474),(492,1679494),(494,886400735498763035597401940009),(495,519972560543231193803855317375378369150982),(496,1794182),(497,1925254),(499,128657491853447),(503,1008876143438897217),(504,83568588398613),(507,140754468610253),(510,76473745424960748476801181),(511,77380587633869977577750728),(513,1947311891812675323878802223988742),(516,34894767849227468224415885537433830870050612051974),(517,210015244378174),(519,1080978823225868432),(520,1144037464883069046),(521,1144037465621479582),(522,76776013998561125484421298),(525,111225344855152481960067089),(528,12396644407632368042000),(536,1080987069898653896),(537,16712130759),(538,99516071190556),(542,1022576860198437436877838204966),(543,14647120165776485146642),(546,9372053980518251159687),(548,38387748713329258855325737),(550,13422567509),(551,886403455877045606089044189225),(567,122060220711062),(570,15237560108916392214578),(571,609133602644441523650286567576),(595,1071983719337238694),(597,1108007019066613958),(598,15033081881),(599,532372554352735999789439778950),(613,2150173130585465956269840052797468),(616,999917328065290393),(624,117657945710677),(628,32519827695370398645336601050457457119171851878404),(631,105015240040582),(634,1693419988264558633),(641,12913153249393756520478),(647,76775866424605786626179238),(649,1008928926708973726),(650,110512261243014),(651,1144036915530088606),(656,136904700715047),(660,3383611),(667,9445746397716004733009),(675,135254360342663),(682,141304224587997),(687,100065961246871),(688,1062975420369567944),(690,13208400242012188368963),(691,815235105437220888),(696,1008892084880941109),(698,7464535870465914864165530463174736),(705,111225861386506744732852297),(719,1026930674324283433),(721,124826092376219787239112746),(723,75264524615074624495427752),(726,119687825596956837415600194),(729,13134563722822712401961),(743,139103993372892),(763,13503521126143666995246),(764,13503584176538450182190),(769,16845856894),(771,1080995317913796782),(772,623997044287575744877664583745),(773,1144045712696983726),(779,13577835024694687432752),(792,1117002666804518937),(794,74357461270451130153222296),(800,15938536383717355175986),(811,1080989268317249641),(814,1144031967324332116),(816,139653413519479),(855,1080980466318254105),(856,16644038775),(862,886403456061535565374166917158),(866,1720444884026638398),(867,628949106344103780553508479126),(868,9482702919763586662551),(869,1139547611097129141),(874,1153061708313116862),(875,62870636635070971071570060),(884,141304358903904),(896,141303418986592),(901,63476924917700150610175988407841833015),(902,959372835650158745),(903,140754468700347),(904,136905372737720),(905,9187491964736656031880),(906,14647012050793696116740),(907,14794586003383372529668),(908,14794766178158820032578),(909,14610172612439680614406),(910,1396185707433091094),(911,144295676136037333445750228244896202031120),(912,3449141),(913,3481897),(914,3514709),(915,1126002723462176941),(916,3547447),(917,1693419987928916023),(919,3252489),(920,3350793),(921,3350797),(922,4464643549974282149924),(923,8892344074403931758745),(924,126034132481866612198375459),(925,108203030288100962167349295),(926,15385134061506068627506),(927,15089787958356128956422),(928,3481959),(929,3481969),(931,3252503),(933,3350807),(935,3514649),(936,3219739),(937,1144031966519025736),(941,77378373727303969975492752),(942,107598567364772951415431204),(943,3547437),(944,3252517),(945,3252519),(947,3350823),(950,3449129),(951,257507548283359593711190442004),(953,3547433),(954,136897586798616),(955,3285291),(956,1139547611433017528),(957,3187039),(958,1582186420220897410657437207363590),(960,3350833),(962,3416373),(963,1876077),(966,3547445),(967,206716307038309),(969,16711606324),(971,16711868600),(972,7010605022307299836054),(973,3219773),(975,3219781),(978,3350845),(979,95668115996806),(980,79),(986,2576168112700828914875934930616368),(987,14499618272979467206722),(988,207996898847158477818741964804),(989,3252551),(990,3252549),(991,3318085),(993,3285329),(994,2679079),(996,206716709838952),(997,33249445000048514215288873),(998,76776124719558513741570246),(999,115457101795695841719967806),(1000,15053020595190753755202),(1001,15952379017738503676527144149654249478),(1004,141303285129407),(1006,1884262),(1007,3416405),(1008,77078097870493995576549554),(1009,1153060607593390253),(1010,1753174),(1014,120960574455942),(1017,3514721),(1018,11437512784544503603238),(1019,16510730471),(1020,75564763632451740893315206),(1022,1582191373794443236556237485244420),(1023,3449189),(1024,309521886228262389717431394345),(1026,837753101963665432),(1028,3449191),(1029,11437512784544503603222),(1031,990909029164671124),(1034,58337570675921678262050950),(1040,135802438246554),(1041,109961364316257),(1043,77380144781395173561671856),(1044,1148553159004086455),(1045,292179540974397115527594188822),(1046,7859258839086237188248),(1049,10201538657),(1050,15033630841),(1054,14362288153),(1055,14362542201),(1057,58337570702943275355152518),(1058,7121298991500185829529),(1062,117659959255191),(1063,11437553318590417379366),(1070,6789194545578533593127),(1079,12482781237),(1082,89464679944432381115793433),(1083,139104933036273),(1084,139104932995303),(1087,102266124640285),(1088,15369666760),(1090,1736788),(1113,136905774383190),(1116,102266125385793),(1119,139104932864215),(1125,1144046261109710960),(1133,1277980),(1150,107598567378293647781240873),(1152,900803496478679112),(1163,136905372737735),(1165,900822188176351290),(1167,1139528917520392349),(1170,135255433724015),(1171,1153058405884936244),(1174,2760969),(1175,869290396399902854),(1180,1474612),(1194,10957874945921974403120),(1196,106115691405438),(1200,128657491853509),(1208,111225344855152482161369129),(1210,32644797613767974040477737),(1211,837765198806908986),(1214,12953510069),(1221,1572928),(1225,1139547609352380600),(1227,1139527817807241369),(1228,139104126631980),(1232,421969742677092898114105378711087295365124),(1233,5152348602988772652610966437642388),(1234,1153058408234492085),(1236,117661166641177),(1238,4686036011203349512284),(1240,136903493329049),(1242,11543207989),(1244,102266662387777),(1246,954873078675570713),(1248,2031736),(1250,8377244302627620397429052102107191),(1251,1008922876843556889),(1262,954858789118541908),(1263,55010810796947235024674857),(1267,130857387352233),(1269,7416419872882147139732),(1271,1080966173539827765),(1290,1139545958205792390),(1299,1085491218744918212),(1301,16175112236),(1304,140754468831419),(1307,16577396917),(1308,1031445275242807497),(1309,8855473083358559150134),(1310,314473646385228250089387319337),(1311,117657945710689),(1312,963880279541030998),(1313,17181958393),(1314,99517749076121),(1315,886458763938104537795170590761),(1316,136905707921577),(1317,1013416031379726471),(1318,1143997876692525141),(1319,4464580470439084851220),(1320,3088741),(1321,1693423287000768553),(1322,93696104843582412627001375),(1323,15089733908562725355524),(1324,9445602257235738886297),(1325,9445872513899808071776),(1326,2150158270771006118228631549427716),(1327,144296506903552030783294527340900364894212),(1328,864796144299327633),(1329,16980517093),(1330,11437661434119002185778),(1331,3547457),(1332,3481957),(1333,2924853),(1334,75264155635163751301693592),(1335,1582191373794258791636246970105860),(1336,257511175503540295367609548808),(1337,954868686602534996),(1338,76473745677160678140280884),(1339,1638472),(1340,3383607),(1341,3383655),(1342,2941285),(1343,9445732885816805687392),(1344,9335174032860353306793),(1345,9445602264933125718185),(1346,3088695),(1347,32071134673644622428321234520367431733),(1348,117110270763161),(1349,1153058410314784921),(1350,3416445),(1351,6789194545579406074001),(1352,140204444229785),(1353,16175112365),(1354,1153058410314866869),(1355,1153058410314866857),(1356,101166882299943),(1357,2576173065970851905684680762294300),(1358,99517144998041),(1359,117110136447129),(1360,118203875909655),(1361,886458763938104537794700689430),(1362,117110136520861),(1363,16845807764),(1364,1013405584475758726),(1365,1108007568553976006),(1366,16912908353),(1367,4685909891718796730393),(1368,886400735498763035597200613417),(1369,10957834409676634619940),(1370,9408947465916823945366),(1371,2576168112700828883325445483077654),(1372,38387564200851425169113133),(1373,5111783786802086508094899572187188),(1374,2576128492272046993798200480104454),(1375,3449209),(1376,1139545959749345461),(1377,12349530293),(1378,314470925933343356385992450080),(1379,3383679),(1380,116010826244244),(1381,117110337872025),(1382,16711614647),(1383,38387896309805346844172336),(1384,1108003720128938134),(1385,1135017065582633057),(1386,140754200355000),(1387,1139534415213011092),(1388,1148557008569901229),(1389,1153060609606721693),(1390,1013427028240867476),(1391,17181909203),(1392,17181909223),(1393,1112506218298384537),(1394,138004683088038),(1395,1121466130566209588),(1396,115457101795695840444506167),(1397,140754200223928),(1398,2548009),(1399,10957897434779428896790),(1400,140754200043701),(1401,1693419988264460329),(1402,140754199961781),(1403,9445818464105330647209),(1404,7859141737247776358536),(1405,9482437169997410730036),(1406,833265447134036008),(1407,8301904129062719373448),(1408,8412440461270913384512),(1409,129757741752521),(1410,1157564200911634496),(1411,1523770),(1412,9445818456959310438560),(1413,13208332683067693391913),(1414,1693419988264558695),(1415,139104932602040),(1416,139104932602009),(1417,139104932864184),(1418,1139547610023370921),(1419,1085491218744918152),(1420,89464347758918368374235141),(1421,139104932995256),(1422,1139547611097112745),(1423,12550865077),(1424,833258850064269364),(1425,1376296),(1426,16980418733),(1427,1139540462862246036),(1428,15369674953),(1429,1153060609606852781),(1430,140754200043673),(1431,1966192),(1432,127008023060646),(1433,8855446072211323093128),(1434,14093884496544566927422),(1435,1013428126947205273),(1436,1116991671687979067),(1437,77380476912850591638159404),(1438,1876102),(1439,137455463710854),(1440,3416421),(1441,314470925970277396722475245613),(1442,1409068),(1443,95668787273831),(1444,1582191373794627758048966672064521),(1445,13134568225872584286281),(1446,107598235323386772274618404),(1447,101166412267655),(1448,869295345141883030),(1449,136905171460262),(1450,16644735073),(1451,1153058410314866871),(1452,1126004372998103194),(1453,12214853751),(1454,16913162364),(1455,107598862521694126921556004),(1456,1387138925356941332),(1457,1245208),(1458,9335065917327674777753),(1459,869292046472691846),(1460,1139536610007023640),(1461,1135024762164027489),(1462,1040449724912943272),(1463,13134969046789176180772),(1464,1040449725517078678),(1465,959366238378991769),(1466,106115422920873),(1467,128658230165717),(1468,16911966237),(1469,1135012671697354817),(1470,9445872513899271192773),(1471,1085468676877262984),(1472,1139543211641413805),(1473,140754468700218),(1474,17114800369),(1475,136905372475576),(1476,1148536116775272598),(1477,12483723329),(1478,7859141724053636825224),(1479,17114833145),(1480,74356870875548934120857753),(1481,1148524020670529670),(1482,1135006073418686504),(1483,89464311009554755215458312),(1484,36574359943374920862957604),(1485,1139548161390157981),(1486,1008906377793814553),(1487,1835104),(1488,88521223381088),(1489,7859033637662579933320),(1490,140754199847065),(1491,1008892082800304153),(1492,16711606453),(1493,139104396091436),(1494,107598382910851810972770345),(1495,120960709206164),(1496,828746454143238279),(1497,1139528917520195737),(1498,140754199945270),(1499,1139509673381888052),(1500,616566985868160348488501362840),(1501,9371810715761507786807),(1502,86321931657300),(1503,1148522920890466438),(1504,1148557009979646172),(1505,75264155531563916032540824),(1506,14093884491596093177915),(1507,111225861386506744800010320),(1508,9224214310602354712733),(1509,13134568225872584024105),(1510,119688341966159519812812806),(1511,1139548160853287085),(1512,1139512971916771386),(1513,1720444882952634419),(1514,1441187619047350281),(1515,815249400431616153),(1516,31133566412661804620914708),(1517,125352446599209),(1518,111225344855152483302244369),(1519,111225344855152483302383633),(1520,107599010140683813456879657),(1521,14462571626156672491524),(1522,1085473624947933318),(1523,1121506819946389657),(1524,905329639786094745),(1525,1085478024068276377),(1526,130857387614409),(1527,77378373727311667429376134),(1528,172883549362852358747450614486743531061254),(1529,1139531116543770772),(1530,121506639347867),(1531,111225861386506195044180016),(1532,1126006022265561242),(1533,881489781753644266977657372740),(1534,89464311135655545251635236),(1535,1112505668474970214),(1536,1396180759362289671),(1537,11437445230550093021225),(1538,767597181486164828235871248439),(1539,119859250946199),(1540,2080894),(1541,16980598910),(1542,7932955738440927092889),(1543,1139547610761887937),(1544,17181925625),(1545,1139536612960370788),(1546,1126004372998103210),(1547,107598567396306945705582628),(1548,968389381894627481),(1549,12885925941),(1550,1139547611432755384),(1551,11363649243207575085076),(1552,1139547611432755383),(1553,14610298737421724516418),(1554,140754200043703),(1555,102816485187737),(1556,1139548711145709752),(1557,8523251547150365376681),(1558,1031441975901601876),(1559,122610177753243),(1560,959367887847833757),(1561,1153058410314670233),(1562,108203325499060384929980486),(1563,108203546837467422882717769),(1564,14462598659850004201478),(1565,11437373172956055093273),(1566,1121531562246545592),(1567,13134590746069945851940),(1568,2335789605885833155605205091566804022219029262136101773318),(1569,9261121310098747441318),(1570,123709353795741),(1571,7859258841836291260553),(1572,1139548159443574884),(1573,135804451725508),(1574,17181909207),(1575,11437512780696078565398),(1576,139104999932013),(1577,32644797613767974040444964),(1578,89464680070535919931039752),(1579,12550840468),(1580,1144019866925113397),(1581,106115020169364),(1582,16711999672),(1583,9445602264933327020201),(1584,139652339515511),(1585,136901345747092),(1586,139653413257335),(1587,7416419876731041923225),(1588,8117346601489669456017),(1589,14093884498194169839678),(1590,14093884496544566927454),(1591,7416419876731041923217),(1592,869295894964731967),(1593,77380144655275140729536646),(1594,1040449724912951465),(1595,111225344855152483302449200),(1596,139104932602039),(1597,100615582834774),(1598,14093884491596093202491),(1599,905324691513983129),(1600,69823399006948180688961560),(1601,11806488226453558517792),(1602,900803496478679064),(1603,869299743725060230),(1604,869292046204256390),(1605,905332389907333272),(1606,900812292571701288),(1607,1026913077574344741),(1608,65305546110558776927524043133746167844),(1609,121509793833158),(1610,7416419872882147139734),(1611,9445602261633181343881),(1612,124826276812127627341389865),(1613,13422764117),(1614,15238145581817094758450),(1615,1720444884832141391),(1616,74355948497810652570968233),(1617,1490998),(1618,1139532216054325307),(1619,1139548160047939757),(1620,9298154428528259072029),(1621,10470006837),(1622,77380661164109753815924870),(1623,11437445230550093045801),(1624,11363649259700249575429),(1625,61151302975540050827818262846335483920),(1626,954865937487724696),(1627,1711498158918287452),(1628,1657386792259280944),(1629,93700274384280244179132471),(1630,285874654246208552100099184605023467126382968501747716),(1631,99516339626008),(1632,828750302635261975),(1633,141304224292990),(1634,15237830327094399754299),(1635,13134568226422339739683),(1636,118479416146543790589607942),(1637,3992255383212432004640199682180333696975257641),(1638,819754096349077556),(1639,12081004603),(1640,139104126632036),(1641,100616656707686),(1642,127008023060591),(1643,14094316844858177667134),(1644,973055027054580654505458253890),(1645,11437512782895235981337),(1646,49187399129987718660769329979488223240),(1647,16120375857754640696962578102340394197113148677626789871427590),(1648,89464348029139843910148101),(1649,17978342792608882045847998855509549887244278937122912692387844),(1650,14228070425),(1651,14020088513050473832525),(1652,116561655308313),(1653,13577600837514064396392),(1654,115457101795695841518247991),(1655,11437445230550361497641),(1656,105565196886075),(1657,14228324473),(1658,21103644603739337658805854290623725574),(1659,40046908306449711013435598026268213301),(1660,2048768509300306193827614299308036),(1661,13134568228071808999492),(1662,277332120402588647808542720049),(1663,10920972448372451778596),(1664,869290396399935622),(1665,14093884494345342009395),(1666,4685981958108927680553),(1667,9335160505017161965751),(1668,17114800353),(1669,633901773896604304574043013320),(1670,136904298733751),(1671,141304224751742),(1672,75264524615074624495222936),(1673,13134644787066249257001),(1674,9445818439364708245664),(1675,14093884496544365551703),(1676,9445818439365110898848),(1677,89464348038150891925479432),(1678,14130714927699797540944),(1679,1130538761300140230),(1680,9408947486809692741830),(1681,117110539198617),(1682,14499438109751106387972),(1683,4169428086949006385193),(1684,968391031162069145),(1685,9076622342513851834518),(1686,8412706206641659936968),(1687,2941239),(1688,1112512817314111641),(1689,38387305919409498479984711),(1690,309519166034501308108228821040),(1691,75263897227577045989990463),(1692,11363649242107861958661),(1693,212947450041573385342862540804),(1694,136901748498601),(1695,1121518367436087494),(1696,9408965512754818982063),(1697,12483272769),(1698,119686534126683053747314694),(1699,120960574709908),(1700,12482682909),(1701,1026937827123331220),(1702,140204713124024),(1703,1139548161390158037),(1704,1153058410314768537),(1705,9408979025203304448190),(1706,1148557009912217778),(1707,107900798693555476030062617),(1708,140754468872427),(1709,9445602261633785397393),(1710,11806353092076257017881),(1711,140754468692181),(1712,111225344864159682825420845),(1713,111225344864155832655675433),(1714,14093884494345342271579),(1715,815249399289708568),(1716,122060220710935),(1717,101167217745944),(1718,2576170576490284032236265043787782),(1719,4259615215139179625607818890244983145778774022),(1720,120960709206212),(1721,6004048852978029629298393301196838),(1722,129754855145530),(1724,9076766473646994014360),(1725,125359158362309),(1726,136905707937945),(1727,653662869255896844171955273737),(1728,13208440776058035019846),(1729,1031445275377049801),(1730,16711688375),(1731,17114816570),(1732,990909030103941189),(1733,118779396986073866154590212),(1734,89464680070535919931039782),(1735,7379535354545553580090),(1736,1711436585126092892),(1737,940942028867007175288410570820),(1738,1153058409308151977),(1739,140754199961753),(1740,136904298733737),(1741,140204444491960),(1742,101167217672250),(1743,314473646385435442613838135344),(1744,7971754532725210308949869229817860),(1745,107598235323386772274356229),(1746,2393581843499448031193139580682248),(1747,1013427028241064093),(1748,136905372737751),(1749,136901614280744),(1750,9187446938089251324056),(1751,9187446939738518765720),(1752,12483657793),(1753,864793395116646429),(1754,9076766475296261456024),(1755,136902151151794),(1756,562187348275498763073344709732034985476134),(1757,140204444229813),(1758,1693419988264476713),(1759,206716307038249),(1760,13577312604388730216457),(1761,77380661380287484470231174),(1762,8523233522849740816442),(1763,127008023036070),(1764,107598382910851808959569961),(1765,982954919004746136508650536964),(1766,9408893443614365548630),(1767,6752269527286323290248),(1768,619044377066954497796020174998),(1769,117104230047765),(1770,7221379650771543236788617770205204),(1771,11363649242107258019859),(1772,14227677209),(1773,3456776133506369915429661558438447164485140484),(1774,60453080139243292447654032),(1775,943348697831747054072993980513),(1776,963886875000078361),(1777,38388006967746293205270566),(1778,77380624486819679626985646),(1779,141303955857520),(1780,13208440776058035019814),(1781,13134590746619634556964),(1782,65139919988403118505392991128179048454),(1783,13134644792563942072356),(1784,206716307046455),(1785,9445602263284059660464),(1786,120960574963846),(1787,9187586550772244807764),(1788,141304358969440),(1789,140204444156000),(1790,101167217483841),(1791,136902151176318),(1792,14093884496543895527471),(1793,74357461130824696754151574),(1794,129754452492340),(1795,1107986675685277831),(1796,107900983327660189825122374),(1797,4464621029227231617069),(1798,12148170810),(1799,12349513786),(1800,13134590743870720876589),(1801,122060220711091),(1802,609133602644387476056846033062),(1803,9076640358562769789097),(1804,963886881912307737),(1805,1878069772278399068),(1806,57430765657770610398552216),(1807,9076667381809868628134),(1808,1153060608197222573),(1809,16980598842),(1810,1117008714118381652),(1811,16712130686),(1812,1153060609606901933),(1813,1031441426750709908),(1814,109962438385801),(1815,15975348768584749072420),(1816,1139548161390289069),(1817,11474424317879643684914),(1818,139104932995287),(1819,99516339626068),(1820,12148170806),(1821,17181909118),(1822,8227968520236551012492),(1823,314467903545007346266996662313),(1824,14228070497),(1825,12064494896574430781444),(1826,9371972910221762240575),(1827,100064081485887),(1828,117110539198621),(1829,633901773896604307322822082760),(1830,8412706207741372891336),(1831,38387564200851424833544233),(1832,127243907135471696648413220),(1833,138550545227805),(1834,970568567251504534098876243974),(1835,1396185707433091110),(1836,140754468946125),(1837,1153058409308135593),(1838,107599010140684363212816420),(1839,1080989268317118505),(1840,1080990369708310633),(1841,120960709206150),(1842,945858734049520399439909863476),(1843,8855446054062535483441),(1844,8301976196004015489158),(1845,89464347903039054343880729),(1846,9187586564523321450662),(1847,1153060607123480733),(1848,9298276037813899034733),(1849,16711614583),(1850,38388007003780587983773788),(1851,517250301749840558460161341250384785702918),(1852,314470926117851349310339678249),(1853,1121528813467394229),(1854,13134617770966043172905),(1855,101167217746073),(1856,279807698323486981245152862244),(1857,38387859416312248602648614),(1858,11437512780695071825939),(1859,1031441426616492230),(1860,89464348029142592689324040),(1861,9445854468162129928368),(1862,11437445230550092947478),(1863,1582206226354241226135316910358532),(1864,1153060608667295901),(1865,100617461899412),(1866,117108257234972),(1867,231455318786152),(1868,101167217713180),(1869,59156609108278714255866858700120858663),(1870,139104060407995),(1871,13171443665532405186568),(1872,100617461932185),(1873,119857371897885),(1874,111225344864159679268397065),(1875,1139548161390248129),(1876,16711606441),(1877,1139547610023272601),(1878,628950013665657792779689353389),(1879,107598567396306946577735716),(1880,1139545959749345463),(1881,1139545959749312570),(1882,1139547610023387317),(1883,9371954913972778918071),(1884,5152286703870671640895210871251078),(1885,1139548161390157852),(1886,123158724780057),(1887,9224480051020600803506),(1888,626472922262996982102240174145),(1889,9335047913369357680668),(1890,16911966261),(1891,1076490617700843655),(1892,104465954168967),(1893,1135023662652006425),(1894,1144040759390822424),(1895,9335047913924751196309),(1896,76472712510888057427624088),(1897,1135023659967586357),(1898,1135023667215499317),(1899,11543257141),(1900,13577835024694284779568),(1901,102263104741439),(1902,828761849185116188),(1903,905319193217540233),(1904,12081004609),(1905,1040432130579177617),(1906,8634107672321068671133),(1907,532369833900643925107808567430),(1908,1144052858179518583),(1909,1144037465016688736),(1910,1135024762164027477),(1911,170428463505415),(1912,900825486711332928),(1913,954873080286290004),(1914,10469515317),(1915,954847243641978908),(1916,963869286773473345),(1917,12282405017),(1918,100617461899292),(1919,118209782374553),(1920,16643792981),(1921,963869282075680827),(1922,87046200998802779254521880),(1923,136901748498585),(1924,11806208975237504278545),(1925,93696104951668803683893295),(1926,11806641322452408672273),(1927,8377207161709605724634184489091127),(1928,49186790657690541945617043362045624329),(1929,945879886451055143739527192614),(1930,122060219670551),(1931,59489240908062479000433469042589098025),(1932,6789163015433339699345),(1933,8301863595017074057352),(1934,9335173996567811899444),(1935,12080619585),(1936,1080973869248585753),(1937,594282552564731787626704666764),(1938,1603340847951945795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c9466f8eef10d1 0x1eac3d68a791682 0x36944344cdf8b22 0x39dc00d8019003a) (w 0xd7409b814106f2 0x36435684bb19be 0x8c42c887b50be2 0x3661ea85b50d16)) (q (w 0x8c43da85e70fed 0x2db43f241418d16 0x15742ee847f073a 0x11fc491439d8ab6) (w 0xe742ce891d16da 0x1e1c22386690282 0x2b9c1808abb01b2 0xbf43ba86090ac6))) (q (q (w 0x1d0c30b89e281b3 0x327c56788550b22 0x8c406c8407081a 0x245978b230d16) (w 0x5060b68cdc81b3 0x25721cec2c70e21 0x11ec45e440d88f6 0xebc1ce8d11116a)) (q (w 0x36449c83ef1b52 0xfbc06c86fb15c2 0x1ca40598e8c873b 0xfbc6d489a88bbb) (w 0x24fa304c39d01b2 0x344230bc93b0912 0x3643048775922e 0xbf41ce80d107de)))) (q (q (q (w 0x3b0445440d98012 0xfbc06c86f11b2e 0x24c42248944873b 0x182658982c7128e) (w 0x24e23fbc4e30e1d 0x182433489a99aa2 0xfbc06c86f116c6 0xbfc5a2439d873a)) (q (w 0x2e6c595860991b6 0x388c17d8eba93c7 0x3641ce8abb85ca 0x2acc5fe439d87de) (w 0x2ace29e822502fa 0x255c1638aeb0819 0x10363788d971262 0xb1c575847b1245))) (q (q (w 0x26a2573c6f1122a 0x2acc5738bcf0c86 0x1bc42c583d5071a 0x16ac35949a987de) (w 0x190c59d822512ea 0x26a449d89cf1aa2 0xfbc37886ab081a 0x354423d88b2881b)) (q (w 0x1bc4206894513a2 0x298c06c83ef10f2 0x2aec1ce80d916c6 0x1f8a1cec3ef01b2) (w 0x12541ce440d89be 0x266435c439d94ee 0x176c206856088f7 0x15863fb8608881b))))) (q (q (q (q (w 0x1036378840d1b62 0x3c1c5b14609888e 0x24b421047e39272 0x30445cd48b3806a) (w 0x2aec3f149758de2 0xba44ba88da8fc7 0x3641f787e3160e 0x1fdc65a89388fc7)) (q (w 0x367c3ee49758de2 0x1ae42d589990462 0xba417388db09c6 0x25d45838697062e) (w 0x3443ba8e61088e 0x1bc41ce8ae10fc6 0x36455d80d907de 0x30444f1439d87de))) (q (q (w 0xfbc06c86f1073a 0x1b2c47a40d99646 0x34f46a18008873b 0x4dc72a46cb81b2) (w 0x6bc78a828a8fc7 0x11fc505497594f2 0x1b2e3658aac9353 0x36524f1c2c50e21)) (q (w 0x1bec57a89450df6 0xfbc58a89389567 0xfba06cc6cb01b2 0x36636580d91576) (w 0x37f2365c5d91461 0x31743ee4ae7858a 0x131c2e086ac9627 0x2b0c1568d66962b)))) (q (q (q (w 0x2cee49c8b2b84d2 0xb6c59a4c118606 0x23d42c0831d1be2 0x36460889df121e) (w 0x3a8447449df8d16 0x23145f889650606 0x27a44dd8a2d128e 0x3644ef890d112e)) (q (w 0x112477d8968912f 0x244451788c91296 0x125c4e04897912e 0x225e44b89df81b2) (w 0x73a4f4c0d91381 0x6840de801900da 0x186c25d87d10ece 0x16d44d68f25198e))) (q (q (w 0xc7c18e82310d16 0x230477d8e44839f 0x30445fb81ce9823 0x14da608c2310d76) (w 0x14de4d6861b096a 0x4cc29b85b507a9 0x3044361835d09ee 0x3641ac870507de)) (q (w 0x8c410c8acf0d76 0x1dcc533882f158e 0x20dc3a18b411076 0x20c45468ce70602) (w 0x14da608c68b09ea 0x2fdc0ae81cf19ae 0x250c45488d10b6a 0xc0c1808ce71822)))))) (q (q (q (q (q (w 0x1dcc5a08a8d0e86 0x20ec4188837158e 0x86427a8acf105e 0xd6438283ef13d2) (w 0x1a2c44b86bb01b2 0x6403441cf8462 0x24e45958ca280d3 0x14da10cc303063a)) (q (w 0xd7427b81330f0e 0x299c3a182190d86 0x20bc41d8837158e 0x73c4f484f50b36) (w 0xd6438283ef0462 0x2c8c34586bb01b2 0x3bb20e7cb2f13be 0xab433b82a1018e))) (q (q (w 0xc744c2896904d6 0x28cc5148313062e 0xfd427940c781b2 0x140c29a85390942) (w 0x3c2423e873f0fde 0x227428c844701f6 0x86627b813313da 0x275a1facf0f1dd9)) (q (w 0xab44b483f50926 0x86447680a30502 0x1b0c08985f109ee 0x20bc56383ef0d82) (w 0x299c118835d1192 0x28cc2cd867d1076 0x50c1ef43f581b2 0x114423e83910f6e)))) (q (q (q (w 0x3f407f8f09026a 0x20bc56383ef0a32 0x299c1ae88310fbe 0x1d0c1188bf71076) (w 0x50e2cd867d106e 0x186c2a783e91535 0x2a6a29bc637175a 0x50c29b85b70b72)) (q (w 0x22741fa86390d2a 0x2d044a589ed1386 0x8c441b87431062 0x364519859b0cfa) (w 0x8642018ed88287 0x1b0436181130be2 0x27b444e83ef0a32 0x20dc3a1882f158e))) (q (q (w 0x20ec533823106ba 0x364519859b0cfa 0x275c1568b6c8433 0x11f424982791416) (w 0x86434b898504d6 0x232406381431442 0x28a435d83590e0a 0x2444517894b112e)) (q (w 0x125c06c81cf1466 0xbf406c81cf1466 0x63c38a8756818f 0x220a1c0690292) (w 0x320427040c7818e 0x28120c7c4931186 0xadc606829f034e 0x111c1368bff031e))))) (q (q (q (q (w 0x19dc3ee418f88fa 0x228c1558d6a839f 0x2b0c49c42199152 0x3c6a10cc219056e) (w 0xb0c58f43f5807a 0x2352382c9390a6f 0xd641758b7b153a 0x31c18183210e0a)) (q (w 0x279c46140c793be 0x31e17e80c68643 0x1a54145846b0a05 0x1d5e36281af0c76) (w 0x39a2063c0c70011 0xea41e481a5166e 0xdaa44bc03d1662 0x3dc3d38bf50966))) (q (q (w 0x1c9c1708aa91b9e 0x3de01e826d0d3e 0xdae5b18efb1271 0x184c30c83ed0841) (w 0x279e2cd81bc93bf 0x6400e885f0462 0x2b0e17d836a9537 0x28ec4ae889712ad)) (q (w 0xfbc33e847d0b32 0x2b0c723489790d6 0x2cae628861a9477 0x3a6a59bc59b1645) (w 0xc746c68c511cf2 0x20ec3b9869f063e 0x19f41ad88311682 0x239465388ce96f7)))) (q (q (q (w 0x30466248b4497eb 0x2dee17c869f16f6 0x2dea640c4e311b5 0xd6c65c8bcd0ec6) (w 0x320433e88370e86 0x1b45954b7b87de 0x30441ad869f18aa 0xbe4640869f16f6)) (q (w 0x20dc3a18a9b06d6 0x2cdc33e883b0ee6 0x27a40638b2307de 0xdae18b8b071476) (w 0x1f741ea8c3714ed 0x11c04387e50856 0x1a7c65387f9006e 0x3dc1d247f982ba))) (q (q (w 0x239c4708bf51b02 0x3034640869f119e 0x9b415b8c2b1d92 0x2d1411c87f881ef) (w 0x3b2461580f71792 0x32045b182b7181a 0x19f44178a7b05f2 0x864136869f07de)) (q (w 0x156a07bc313062e 0x1a7c19088c1082a 0x30ac3ee423984da 0x16042c68239056e) (w 0x31c35d826d01ee 0xdac51d89e90626 0x3de18e8ca31db6 0x114211cc47d0fc9))))))) (q (q (q (q (q (q (w 0x31ec07643218c7a 0x381c3d38aa9006e 0x63c5ff8349068e 0x9b41f7844708fa) (w 0x2edc48a418f856e 0x63e2c0818e868f 0x50a1a4cefd1271 0x18fc12f81131b46)) (q (w 0xe345f1425f8c76 0x18dc34a85531922 0x32c404a81430226 0x31545ea825f04ea) (w 0xfbc28c81811b1a 0x50e118835d0816 0x2b0c5b18ed70691 0xdec1c0855284bf))) (q (q (w 0x31220a1c1810286 0xdae34f88db09c6 0x97c1b581431645 0x1dcc5a08a9b0692) (w 0x20c45638a670f1a 0x270433e882f1076 0x3dc06c83ef16c6 0x6aa12fcac3018e)) (q (w 0x1a7c75341ab841a 0xd2615f8e7e841b 0x354a1d2c6731569 0x136c5cf46678cce) (w 0x84e28c82128ff3 0x1fd2473c16109e9 0x58440547f582c2 0x169e6cc85a69017)))) (q (q (q (w 0x2e42414c6731051 0x1a7c1704a3b8566 0x2ad63758dc29553 0x113a415c1611055) (w 0x604629444f8cb6 0x1cd632a87349657 0x1af21eec57f07b9 0x39bc44246bd8c5e)) (q (w 0x2d0e2bc8b4296f7 0x1925c8c6691cd9 0xbec49c40659c0e 0x2f361c08cf89793) (w 0x10f20d7c65b035d 0x38842b0443d8cb6 0x100e20384028ac3 0x33d251ec32d1479))) (q (q (w 0x197c7414bd5803e 0x286669b8a1897c7 0x2ada3e9c0190fa5 0x197c7874ab78cb6) (w 0x87e2cb821e97eb 0x10225ffc6651bb5 0x196c4ba44098816 0x18ce3198ce292eb)) (q (w 0x28ea1a8c69906a1 0xd646d94a3b8cf2 0xf7633183dc981b 0x192224c65b0891) (w 0x16d4728406584da 0x327e1148e4e9893 0xa5a203c4070fa5 0x198c78b42978cee))))) (q (q (q (q (w 0x18ce21c86328fa7 0x124c0ce87c5074d 0x18ec13a817708ca 0x2d7c2db8bd4833b) (w 0x1a540ce82730aa2 0x6bc6f486c50d26 0x29ec2f6853d166a 0x20ec3c6882f158e)) (q (w 0x6763e488311682 0x36412f8b371381 0x99c071425f8c1a 0x2cea071c1830a9a) (w 0x97e12f886f1586 0x86612f8ac30431 0xfb403881150e3d 0x159436286930d2a))) (q (q (w 0x17b459a86190c26 0x3b8c03240718816 0xadc4948677034e 0x11141f1850e84cf) (w 0x1c9c3ee8677034e 0x1d0c038826704e7 0x20bc41b8a7b158e 0x146430686bb0cfa)) (q (w 0x24a2038c69f056e 0x16641b5891d0522 0xd72133c5810b1a 0xbe4133835900e2) (w 0x36407b89c10432 0x31c5b18ac304be 0x2d12038c3ef0c1a 0x676141819d06d6)))) (q (q (q (w 0x19dc0d38a8f00c9 0x9cc10d82b71252 0x1c411a8223033a 0xd6410c82f904ce) (w 0x1a7c15b81b10d76 0x2d8c561825f1382 0x36430680c701ee 0x63c3e4406587de)) (q (w 0x270403287af157e 0x1965b1825f01b2 0x862038c58d176d 0x2cd2032c06510de) (w 0x63e53c85ed0eae 0x24520cec4931275 0x2c8c29b807180e2 0xe442db8dd4834f))) (q (q (w 0x5046bf84508433 0x102459a843b0926 0x20ec3b989531ada 0x2d043ef82190816) (w 0x5062cd87c91062 0x186c692854b0e79 0x124c22884210726 0x140c1e8843b0d2a)) (q (w 0x97e5a087df0432 0xf7c14580050181 0x8640a0825f17a6 0x1f7c4178a7908fa) (w 0x20dc3a188311682 0x1fbc61c859b0f92 0x16205873f0fb6 0xf4c24985c71965)))))) (q (q (q (q (q (w 0x6fa0a0c503079e 0x124c00080350316 0xa2414581910182 0x14651814117a6) (w 0x1d8c40887ef0fb6 0x1cfc39787470ec2 0xfbc28c8d4500ae 0x102c03280c70d56)) (q (w 0x11f409a860d01ee 0x20dc3a1882f14f2 0x1f2441d87731536 0x7b20a0c1b10b36) (w 0xfb4228850306f6 0x186431c86930d2a 0x102c36286c10c26 0x7b42f8814083db))) (q (q (w 0x20c441b87df0e86 0x14642cd87c908fa 0x4d430680f707de 0x1fbc3ed825e8283) (w 0x97e61c873f07be 0x102c47a885f11f6 0x99e5a087df0432 0x14dc777893704bd)) (q (w 0x102c10c82671946 0x1f7c4178a7908fa 0x20dc3a188311682 0x14dc59142198f92) (w 0x7b210cc219068e 0x20dc2f887df0e86 0x1f2423e82191062 0x3fc09a8141034e)))) (q (q (q (w 0x3dc063835d01fa 0x1941f785190c1a 0x5065b189e905fe 0x7b611887051645) (w 0x7b41ae813d0281 0x4f630680f716c6 0x16340d38b691181 0x214c55f867d0b36)) (q (w 0x31c17f89e9027a 0x225c47a413d8c1a 0xbec09e41419156 0x17c40c98f12827b) (w 0x5020d3cac714f2 0x19f42cd80650c1a 0x7b65228b228283 0x23042ad841517d9))) (q (q (w 0x7b427088b51186 0x124c34f860d04d6 0x7b62c685810b36 0x24ec4a283870e15) (w 0xbec10cc867127e 0x124c2c0814103da 0x2afc4f4847d0cfa 0x1eac3d78a79158e)) (q (w 0x3dc06386bb027a 0x194651413d8c1a 0x1d8c0028bd084bf 0x4d46a2872f0e8e) (w 0xba443f80fd01fe 0x3bbc2058f0906ba 0x29e456381a714ce 0x166c3e4882f1076))))) (q (q (q (q (w 0xfbc28c80f70462 0x4f4032860d018e 0x383a002c25f13d2 0x303445688f70586) (w 0x4f400280fd85d2 0x44c31d828a800b 0x320435b40ff8222 0x100c30d85ab0d3e)) (q (w 0x1d0c777835d01fe 0x29e456381a714ce 0x1f24417883b106e 0x36412f89c10b36) (w 0x146430680f7018e 0x446118800507de 0x28c30d85ab164d 0xd7408a89310806))) (q (q (w 0x1d0c361832905ca 0x20dc34b8ac714ce 0x138c2cd882f1076 0x21a44558141129e) (w 0x31c06c88d312ce 0xfbc28c860d01ee 0x444118800500ca 0x138c0518b268227)) (q (w 0x1d140a3411591b6 0x38142a680e30e7a 0x24dc13086970e3a 0x35d2071c5ab1266) (w 0x45407182e50286 0x6fc0b685ab19e6 0x3fc20180690c36 0x1d0c777840b06ba)))) (q (q (q (w 0x299c3c687731682 0x20dc53c8ac7034e 0x1f24417883b1062 0x44408989e90b36) (w 0x3dc06384470462 0x141f785190c1a 0x3fc201861a81c7 0x20bc41b8a790e86)) (q (w 0x249430c41118f92 0x3362089c8590806 0x11f406041158d2a 0x1d240c7819f0006) (w 0x1cfc10787650fde 0x22dc42c800380ae 0x236a09ecac70b1a 0x2b1c0014143800a))) (q (q (w 0x51e61388f28007 0x314408885f10c25 0x1d0c563822b06ba 0x20bc53c8eef106e) (w 0x3144088416d8f92 0x3bbc271869f031f 0x20bc563825f14f2 0x36406389c10f92)) (q (w 0x3dc1f78519000a 0x124c210422b8c1a 0x18643ac83ed0f86 0x1442f881490c26) (w 0x29e41ae80ff0456 0x20bc56388370e86 0x270412f81430f92 0xfbc28c800501b2)))))))) (q (q (q (q (q (q (q (w 0x2f5a115c60d01ee 0x99e49c814704d6 0x1f741c684a714ed 0x179c2f6860f0a9e) (w 0x1b0c36287e50c6e 0xf540018119017e 0x213c0c68b45194e 0x8d411182671016)) (q (w 0x3bbc205816d0456 0x20c453c8ac71682 0x1a7c28c87c9105e 0x3dc00280e31382) (w 0x138c5b1825f01b2 0x1834063814307de 0x304417c826682db 0x50c271816d0b1a))) (q (q (w 0x31c07189c10d3e 0x2d8c1f780d90c1a 0x86417c8c108287 0x138c24981ed0b02) (w 0x236c23e867d0e56 0x1ebc53c8ac7157e 0x270412f81430f56 0x3641f786bb0d3e)) (q (w 0x1430680f7018e 0x22b454e88f68287 0x5b60ed82e71372 0x16ac35b86430225) (w 0x4f411a835d0222 0xcac4618b251182 0x1c741948c7d031a 0x29e456387431cae)))) (q (q (q (w 0x138c3e4882f106e 0x236c0b688a710b2 0x38c1f78519000a 0x231c30680c701ee) (w 0x22b403288ab01b2 0x2c9446041138286 0x231c45381130b1a 0x36400288db02da)) (q (w 0x183406380e30286 0x23fc5b6890a8227 0x7b60718b22827b 0x4442d58ae50d6d) (w 0x179c001823506ba 0x1b04732818d0656 0x1a5c72b871d0652 0x29e477784e31266))) (q (q (w 0x1f244178ac70816 0x97c08981ed153a 0x146400288db1382 0x31c07180d907de) (w 0x44630680f70286 0x179c1728ae51301 0x2b1c3448b350d82 0x20bc53c884f031a)) (q (w 0x13dc4ba897a8457 0x2f140d786c508d6 0xd72133cac70bda 0x3bbc46d84e3031e) (w 0x44453c822b158e 0x144e087c9105e 0x97c06c80c70a32 0xfbc30680f70286))))) (q (q (q (q (w 0x129c6c7854e831f 0x25ec31b85e70c1e 0x46405f86c30d8a 0x25fc0c782350006) (w 0x20c45a082e51302 0x634563840b1dde 0x138c1158ca7109e 0x236c0f68a9d1372)) (q (w 0x96c53c880b04ce 0x27043e4882f0222 0x31c28c800501c6 0x50c089825f01b2) (w 0xe1f7860d01ee 0x184c3aa8bf70229 0x5244b7897f0d82 0x88c1948c830be2))) (q (q (w 0x329c001805100aa 0x102c4dc81110456 0x20bc41b8ac70e86 0x97c4e084e30f92) (w 0x236c08981ed153a 0xfbc28c80050286 0x183406380d901ee 0xc43780708007)) (q (w 0x44c4e081ed153a 0x31c06c88db02da 0x50c07180050c1a 0x243c54e8b388007) (w 0x36458388c711d6 0x2fe09e890480e3 0x138445a8cbb1185 0x2602088c493115a)))) (q (q (q (w 0x213c0c682e51b8a 0x2fc0888a9d0432 0x19f40a084930b02 0x2afc03888db08fa) (w 0x1eac3d78a79158e 0x1407181430006 0xe30680f700ca 0x167668c5d118d)) (q (w 0x12032cedf0789 0x194c46382af0d76 0x584454865f1156 0xab473940058006) (w 0x194c4e08003000a 0xc32f8ca30006 0x2fe6be893080e3 0x194c00280711292))) (q (q (w 0xc32881610cbe 0x183435880c68007 0x31c32f8ca31752 0x58449c40058c1a) (w 0x1834063800500e3 0x1de42568002800b 0x270433682af000a 0x38e5ad80d8800b)) (q (w 0x29e45638d031875 0x38c4e040f78cbe 0x33543624005800a 0x380a071cbf509ee) (w 0x30aa088c2ab0cee 0x125c00141138556 0x26cc2c68552822b 0x331209ec37b0702)))))) (q (q (q (q (q (w 0x120a0c96f0d2e 0x362001c003092e 0x1c44f4414380e2 0x259a001c1150006) (w 0x2062038c6510d0a 0x2ea403841158ece 0x22aa038c9e90cbe 0x197c03882c7055e)) (q (w 0x2fc454407193d2 0x27a432f865100e2 0x742b440719382 0x9a476e40bf803e) (w 0x5260048b630606 0x2a42738ac908b1 0x1c6038888482db 0x19346a5418f84e2))) (q (q (w 0x63a10cc27d03db 0x352a0c7cb631362 0x63c4e0422b807a 0x14f47198c02831f) (w 0xbf455d89fc846b 0x3641ac86bb027e 0x1c65b1807102c2 0x2b7212fc18f1e3d)) (q (w 0x2aec47680a516ba 0x58435d813f05f6 0x2d8c038893906b2 0x115a038c25f031e) (w 0x1a9c354818f8736 0x1c44e0425f8c92 0x99e2ec8e9080e3 0x1aec32e80031195)))) (q (q (q (w 0x237c71b8c5684e7 0xbac181897904fb 0xaae49e89fd0523 0xaae15580031e41) (w 0x326474684f71ad1 0x12243b489f114f2 0xcc57089f7172e 0x245c73d895b063a)) (q (w 0x36449e89c91206 0xca603882ab0df6 0x1bec73d8ae118c9 0xd1e32d89270657) (w 0xaac37d86bb0652 0x43c61c432980e2 0x8d4065822f1a4a 0x11b405984371b4a))) (q (q (w 0x380433584f708de 0x65c42b89f118d6 0x2b844fb821f0912 0x60c2cb895b063a) (w 0x245c0198e7b0d16 0x27244fe89f51206 0x24f444189db134e 0xaac37d80d101b2)) (q (w 0x1bec1a3832900e2 0x87e03886bb0556 0x36449e8ae713f9 0x24f40018946846b) (w 0x87c11a86511492 0xaae24489f0846b 0x24c2194c9c91b52 0x196c32f832b1566))))) (q (q (q (q (w 0x87c11a832901b2 0x1c210fc0710d76 0x38dc1404235937a 0xcae24d89f28653) (w 0x27ca1a3cebd00e1 0x87e10f8347046a 0x58411ac0d91109 0x1224500421f843e)) (q (w 0xabc61843478936 0x2504471836b84d2 0xf6c2548e4c8737 0x3262208d3f0192) (w 0xd1c4e684851395 0xf3e24487e4868f 0xf4649f836b11c1 0x25021e9c0a911b5))) (q (q (w 0x369c47443df8936 0x12244824403928e 0x105626e8df48813 0xc0c1578c3111b5) (w 0xe1c20a443b84da 0x219c228c8d1088b 0x10ee181843b08cb 0xf4421d84850735)) (q (w 0x2c1c0388303043e 0x105475b439b85d6 0x234433684410a8e 0x87c35d839b1752) (w 0xe6e1758b070606 0xf461358aa511c1 0x10ee1358aa511b9 0x129e18183d10912)))) (q (q (q (w 0xf44724848511c5 0x129e25386168a1f 0x152e2208da711b5 0x2a9446e849b11c5) (w 0xeb45e1826b0a96 0x6c41cd84a71b5e 0x87c03880d106b2 0x87e1758b070606)) (q (w 0x24e41358dab04f1 0x87e1758b07043e 0x117a1cdc2c50f2d 0x87c00444a7873e) (w 0x126c483421f85fa 0x87e10f80088a97 0xc06c865f12c9 0x156e440821e8a9b))) (q (q (w 0x193a2ccc1610821 0x1574229845504be 0x23fa12fc26b18ae 0x36a420144098812) (w 0x112424483d10882 0x97e334825e8807 0x97c3ee84031645 0x251212fcca30876)) (q (w 0x1c4462e89470892 0x97c5ca893105a2 0x3441ac87930606 0x350c2ad821f00e2) (w 0x100e32f89c484bf 0x24e221dc30308c9 0x19ac568445395ce 0xbf4229825e88cb))))))) (q (q (q (q (q (q (w 0x248c5498a0684bf 0x1a9c3548b7688a7 0xd1c220859b8c9e 0x166a2e3c66d04da) (w 0xeb462e82d104d6 0xd1c220866b1b5e 0x166e06883590b8e 0x11042a38eb91a7d)) (q (w 0xf7c49d45c78cda 0x1c42cd8d4287bf 0x87e12f855b043e 0xd1c2cdc3851b5d) (w 0x97c10f80d11d52 0x270400480710ab6 0x97e1348aa4843f 0x4941eb81d9054d))) (q (q (w 0x139c55486b705be 0xaaa0ecc26d0d3e 0xff40ec42ab81b2 0x139c6fa41d98cda) (w 0x156e3788e4a87fb 0xff6220854707f9 0xf7e1fe8ef507bd 0x156a1fec6f1068d)) (q (w 0xff41a3869f15be 0xae40018a7487fb 0x256a2adc931127a 0x104406c87790572) (w 0x1aec1ac855b02c2 0xe146da455b8cd6 0x388417c89208c2f 0xd6449e84110de2)))) (q (q (q (w 0xffa31cc0d90d76 0x24f400189470dde 0xffe34f863902c2 0x18e6220866b1d61) (w 0x317432ec3ad1b5d 0x12244e4467785a2 0x1ac606c89f10d4f 0x1c2e35d8ba918c2)) (q (w 0x1aec38583610d61 0x3644fc43fd87fa 0x3644e4427384e6 0x27ca358c6bb0ea6) (w 0x369a38fceeb01b2 0x2382393cb9b0c92 0x351c13f47458912 0x2a605484e704ff))) (q (q (w 0x23723a3c2611875 0x1d56393875385d2 0xba44ab836b11b9 0x272c3aa89cd155e) (w 0x251a1b5c70b079e 0x1aec208470b85ca 0xdac17289388eab 0x1d5e172893a86d7)) (q (w 0x1c41fe836b160d 0x353c206436b843e 0x1d121fec69f068e 0x11244e9476385d2) (w 0x1f343b1895713a2 0x1aec2068eb50e4e 0xeae1a38a630756 0xd8406c835914e5))))) (q (q (q (q (w 0x1a740c7440d8d76 0x136c6a786490d36 0xeac1fe840d031f 0x122447f43ab868e) (w 0x2c1c1d58408881b 0x87c038836b07fa 0x272400189d28757 0xeac45f821e87fb)) (q (w 0x1abc001832a8813 0x151c50a46af87fa 0x1d8e33587278882 0x1c9e33587270d5d) (w 0x1aba2b8c5711281 0xf7e335872707be 0x247c24d82e911c5 0x1c9e357891f0ea6))) (q (q (w 0x1d5c24d82e51281 0xf7c58387270ea7 0x1c41d5821f0812 0x58432d8f1c87bf) (w 0x1bbc32f8bb48e4f 0x248417f81ac8eaf 0x1d5c06c41ad96f6 0x1d5e1ef821f110a)) (q (w 0x2bac43c82af0cb9 0xeac03880d10eae 0x1d5e10f83df0dde 0x38c435a81430359) (w 0x1d520d6c69f0dde 0x2e2a3b3c93d02c2 0x1d5c1ef821f035a 0xb441d680c8835b)))) (q (q (q (w 0x1d5c0d68aeb10f2 0xd641ef86ef0812 0x87c03880d10d76 0x197c1ce40c98756) (w 0x6b600180d9121a 0x27dc4fc844912b5 0x2b8430482af073b 0x19ac37887791b52)) (q (w 0x87c1d580c90d5e 0x32410f8a6300e2 0xc39380d887bf 0xffc1ac8a730813) (w 0xf7e064821f07be 0x247c3b18b251171 0xeac064821f07be 0x18e43a98b068193))) (q (q (w 0xf7c06488bf0cee 0x87c03880d106b2 0x58447940c98756 0x152a0d6c0d9035a) (w 0xeac06488ff117e 0xaaa064c21f00e2 0x2bac72d86b10cc2 0x87c03886bb0de2)) (q (w 0x27ca155c0c9058a 0x9cc00289f10902 0x32410f86b1163a 0x396c3648110800b) (w 0x9a4512838f0226 0xc06c854d0cb6 0xff469e832b06b2 0xaac002866b1502)))))) (q (q (q (q (q (w 0x16064821f00e2 0x3643aa8abb1279 0x87c1ac86bb06c2 0x22fc3aa4111800a) (w 0x14088855b0cbe 0x16064821f06b2 0x87a088cd2f186d 0xd1c1b58005031e)) (q (w 0xae42cd418f80e2 0x324002818f0f2e 0x164e0807101a2 0x326112817d14e1) (w 0x194433680d912b5 0x87e4f18774831f 0x251449882b91771 0x196c32f83610e22))) (q (q (w 0x24f400180d9128e 0x1403880d10d76 0x28a422489688557 0x3ba406c432b9222) (w 0x2e721a3c6bb13fa 0x1e5a1b5c0d90cbe 0x1214505438f85a2 0xf7e24289048757)) (q (w 0xffe5a08b6f078d 0xdac0b08ba9138d 0xdae038888501b2 0x240a2a5c485140d) (w 0x1aec38f41ad835a 0xd641b084108ab7 0x121449f43618d76 0xe762a6839c8823)))) (q (q (q (w 0xa4214bc29718b9 0x1aec630829181b2 0x28ba1a3c3471752 0x2adc591432b8656) (w 0xf4418e80b9165e 0xc0c5838ca30fba 0xcac345807105d6 0x18261cc8c8a8657)) (q (w 0x2ea410f832b068d 0xcae03880d1000a 0x29e407b8521050d 0x106a290c7ab0172) (w 0x140438d8c230b6e 0x2f4c132871509fe 0x30ec2f58ce104c6 0x3dc0d3876d0e86))) (q (q (w 0x1ebc3d88a79158e 0x4dc20340f78f56 0x1eac30d835d07d6 0x36943ca8a790e86) (w 0x8c45a9818d050e 0x1ffc7778c40826f 0x1ab4420884714f2 0x1ed42f385f1026e)) (q (w 0x16442da8acf0172 0xf5411883d1063a 0xc0c5978b071946 0x87c28c868b05d6) (w 0x318403880d1000a 0x164407b41378d76 0x4ec62288ec81ef 0x8c418e80f706ba))))) (q (q (q (q (w 0x282c5178a2112d2 0x4dc4f689c3113a 0x2ea4630821f068e 0xcac35d807101a2) (w 0xd1c5948b23000a 0xe1c6fa4137800a 0xcae242895c8277 0x2c1a1e8c3ab142d)) (q (w 0x1c417583030a1e 0xd1c09b807107a2 0xd1e17e843a826f 0x241a1e8c4851405) (w 0x4dc78f43df87be 0x197c14841378012 0x2cbc0018ba912b6 0x1c40688005043e))) (q (q (w 0x112453687dc8523 0x369c4668ba91946 0xc0c59782910882 0x4dc03880d1043e) (w 0xbf4155421f800a 0xc0c2284291843e 0xa44220854705fa 0x87e09b866b043e)) (q (w 0x2ea463280d904f9 0xbac58383030d76 0x6ac09582de84fb 0x19242b986c70196) (w 0x9ac13e83a90c6a 0x1c406882eb160e 0x4dc10f8ba90cd6 0x11c2065c6bb000a)))) (q (q (q (w 0x2c2c27b880d0bba 0x166c065427d9c7e 0x4dc03880d11752 0xd640a187668197) (w 0xb441c285c68287 0x87c35d81430f2e 0x1c406880cb026e 0x19fa065c00906b2)) (q (w 0x9cc4fb8449031e 0x1c40688775035a 0x2b8435d866101b2 0x4de06580050de2) (w 0x50e22b839712c1 0x353c324869b0d3a 0x313409b418f89b6 0x32c00286f1031e))) (q (q (w 0x318406c8de0826f 0x1aec2ad83611752 0x38a10fc071026e 0x8c46ae87ab158e) (w 0x27cc4ad8df7063a 0x6b4355854d073a 0x87c71a866b00e2 0x38e09b80050196)) (q (w 0x38c5d484090ecd 0x38e09b80cb06b2 0x6b6508844912bd 0xd7210fc4850fc9) (w 0x399c507895f01ee 0x26bc4f08a191426 0x1aec6308a011116 0x258c27d8ac484e7))))))))) (q (q (q (q (q (q (q (q (w 0x286a148c95d12ca 0x28144db889301ee 0x8c42248d5d13ca 0x9cc72382910a96) (w 0x2ea46308137174e 0x38c1d786090d76 0x2a403880d1000a 0x266207bc0e30196)) (q (w 0x1ad435981d305fe 0x183437788770c86 0x3de07180cb01ee 0x14841ae80a9174d) (w 0x21e45008e6712be 0xf7c07b8e470196 0x1c40718ba9026e 0xa46195807084e7))) (q (q (w 0x7c40f9820504ad 0x32402185ab1246 0x19c017807517be 0xd642c88ce1197a) (w 0x221c4d58231028a 0x2b1c53c87b31406 0x1ebc3b687ab034e 0x8c46ae87b10e86)) (q (w 0x12145038b29090a 0x21e472382730522 0x2ea463083df01ee 0x4dc06580710d76) (w 0x374207bc00501c6 0x1a7c13682e1024a 0x3441898317160e 0x139c74e412580e2)))) (q (q (q (w 0xb9417d8b0711c6 0x25045078e790b56 0x5165098e671422 0x6046708bf709d1) (w 0x281449f8a03166a 0x1d0c242840b1356 0x1ec45638b410eda 0x35743d587ad0f5e)) (q (w 0x141d880710462 0x39842238145165e 0x18240928b2303e3 0x1c407b80d1075e) (w 0x32c071866d10ee 0x3be2092c137000a 0x2c1c0ec8571090a 0x32c0688313062e))) (q (q (w 0x1c409b80e301ee 0x1f641498b5284af 0xb9458381d91d3a 0x3444a0857109ce) (w 0x4dc06580f700e2 0x19b4092868515c2 0x6345c8427381c6 0x363427381d91d3a)) (q (w 0x3c0c49f8ef9160e 0x1db409280f701a2 0x1c41188d5d0f5e 0x9cc06580e304ae) (w 0xf441398071090a 0x21dc597807104e6 0x3b82092c0cb0cda 0x4941cc85590bb6))))) (q (q (q (q (w 0x38c00280cb01ee 0x391c0f841259646 0x4dc1ef83af0c12 0x3dc09282d11636) (w 0x38c1ac807101a2 0xb4462e80050196 0x3441ac80f7024a 0xc5c75940f780e2)) (q (w 0x2b1c1728e64824b 0x1c2c1188d5d0f56 0x5146838b070d2e 0x110433581251752) (w 0x32c07b8e3501c6 0x3b3a092c071026e 0x4946c189a31752 0x32c03880d10d76))) (q (q (w 0x3dc2208005026e 0x341c437412581c6 0xa5c0928ba911e6 0x3dc00280cb0cd6) (w 0x6b4509412581c6 0x16ac7918928828b 0x1d45ef80c90086 0x69c65e8067005e)) (q (w 0x224c4b18a1b19c2 0x6bc3b68743136e 0x1ec43d98a79158e 0x8c46ae87ab0f5e) (w 0x398435d8c6506b2 0x259413e8a248087 0x13dc6024075943a 0x2b1c0d786c312c6)))) (q (q (q (w 0x2c1c3d5869714f2 0x1d411880431aba 0x11043358e611c8e 0xea40a28c650746) (w 0x49406886bb1b5e 0x3dc48f8ba71c6a 0x4dc06580e3000a 0x15546c1404380e2)) (q (w 0x38c0658043189a 0xd641c7800501ee 0x3dc03880d1024a 0xba45608b068087) (w 0xb44220891f119a 0x19ac09280430f2e 0xd6406580e301ee 0x3aa4021c07101a2))) (q (q (w 0xb1451b8a4880eb 0x1d463082348193 0x32402140758d76 0x3241a380088193) (w 0xbf44a040cb80ea 0xbf420840e3942e 0x32c06480e30756 0x63c5cf40c980e2)) (q (w 0x1fe435a4005800a 0x1d400280c88197 0x1410f8070800b 0x1d610f8b9e800b) (w 0xaac0b080d91da5 0x143358a4906d6 0x22fc3b340c98086 0x29241ac80c90812)))))) (q (q (q (q (q (w 0x32602180050cd6 0x3aa403880d10b35 0x270402180050192 0x66c0cc87fc800b) (w 0x391a021c2890516 0x2c8a038cb631df6 0x1c455640c98b2a 0x366156814880e3)) (q (w 0xd6409f83ef1175 0x38e00286530d76 0x320459786f508f5 0x38c5e4893905f2) (w 0x2d8c07bcefb0006 0x124c002407180e2 0x1bd46688e90824b 0x22140388e46826f))) (q (q (w 0x24e406c8b6280e3 0x164c53b40d99d8a 0x5264cc8628828b 0x3665b180f701b1) (w 0x194c5f8837d1615 0x3c141ae40f7800a 0x1c6467e83630eb2 0x299c00184ff0a02)) (q (w 0x20bc563840b1076 0xd7c7868c38831f 0x368c39e84b51a4a 0x16c429f85f30d5a) (w 0x2d0421c8501031e 0x1b044188a8d162a 0x29dc63584f70d16 0x102c77780f7024a)))) (q (q (q (w 0x2b1c41d8a6714f6 0x165433e882f14f2 0x1f9428c80050ca6 0x31ac27b87dd17ea) (w 0x3bbc07b812514ee 0x29e45638a7b0816 0x194c2ca867d105e 0x11f44d5418f800a)) (q (w 0x29dc0c789b717ea 0x3dc63584f7024a 0x2b1c2058a791dde 0x165433e882f14f6) (w 0x328c00480050ca6 0x1432980c716f2 0x66623e8004831f 0x28941fe8bf5140d))) (q (q (w 0xd7410d81488337 0x29dc21485390266 0x6640cd41338dea 0xc36184f70266) (w 0x20ec53382ff158e 0x165433e882f024a 0x5262f380050ca6 0x1c0d9837b0aa5)) (q (w 0x1cfc09a80bb06ba 0x6442fb8819102e 0xa2c1448da30326 0xc31d86370d26) (w 0x2b1c20588311682 0x3bbc41d8a671e12 0x165433e882f14f2 0x2ee0a480050ca6))))) (q (q (q (q (w 0x2ffc1e685c51e49 0x15c3f588110a06 0x368c08c8193041e 0x1a4c34a828b0512) (w 0x1b04362863b0c6e 0x328c77780f70176 0xc28c82ff1e12 0x20ec5338a7b14f2)) (q (w 0x2b1c20588311682 0x194c2ca867d105e 0x38c0c786ab000a 0x64c07f806880af) (w 0x8940db835d037e 0x102c2ca865302fa 0x11f40cd4069800a 0x3dc00181250266))) (q (q (w 0x1a453d840b1dde 0x1dcc02b818f1946 0x146453c883b14ce 0x1b0c27b85e701c6) (w 0x165433e882f158e 0x99a05dc0050ca6 0x26ec46c89190dea 0x1e6c0c0831081ff)) (q (w 0x17dc1c888130aa6 0x1a5c144819306c6 0x18ec31b86930d2a 0x1aac4188b410176) (w 0x29ec2058eef01ee 0x1dcc651806901fe 0x29e4563883b14ce 0x20bc0c780570a32)))) (q (q (q (w 0x38c00185950cfa 0x140a05dc0050ca6 0x1e7438a877b017a 0x297a05ec1190f42) (w 0x60460f8553012a 0x368c0c880bd0622 0x1a5434b828b0512 0x1b1431d86370d26)) (q (w 0x1a407f80bb0d82 0x1aac02b8ca31dde 0x1dcc5a0840b031e 0x29e45638a670f1a) (w 0x19f4417883b1062 0xc07185190b2a 0x252a02bc0050ca6 0xba44c2853705f6))) (q (q (w 0x233a034c3031222 0xf416183f516fe 0x49453b8b231272 0xc040028653018e) (w 0x38c034800905fa 0x1c406c805716c6 0x25141d4893e80d3 0x243429b89468177)) (q (w 0x1c145e788f0817b 0xbfc07e869f017a 0x2d8c00180e305f6 0x1a403880d900ae) (w 0x23c413388cc817b 0x51c47b40c78dea 0x2c7c46a40f7919a 0x24e416180fd9cfe))))))) (q (q (q (q (q (q (w 0x3de17c82e701ee 0x236a063c0c71219 0x99c48a40ff953a 0x236a08cc6f511a2) (w 0x138c5c14125817a 0x3fc08c82e5024a 0x3dc0638b2f0dea 0x2d8c02b8069017a)) (q (w 0x364001807101c6 0x1202bc88507aa 0x389c59f4069892e 0x2f618188da80e3) (w 0x31e13481130fb9 0x344c0be8e2f1005 0x11fc6e640d98afe 0x3de68489c081c7))) (q (q (w 0x3da089c03b0791 0x144a08cc4ad092e 0x3022092c1290966 0x6da034c0690232) (w 0x181a08cc59102fa 0x3afa099c5a90422 0x4d672c86b30b4a 0x328a0a3c6710fc9)) (q (w 0x34bc585414984b6 0x12244eb418f9806 0x66e2c288fc8333 0x1f920d6ca93139d) (w 0x4841a941af989a 0x96c12e894e8367 0x76605c87e4836f 0x145a0f8c4170c21)))) (q (q (q (w 0x389c34042118962 0x95e6c88550846b 0x372a133ca7914c9 0x1a44424273830e) (w 0xa463728e3a84fb 0x270415c86730d09 0xa5e71386848527 0x3622155cae10cb9)) (q (w 0x389c30b42b9811e 0x2704068827d0d76 0x116c772845885a3 0x8402c8b3285cf) (w 0x342403a4311870a 0x2c8c14982d11382 0xa4e0c081be80eb 0xa7e13482a9053d))) (q (q (w 0xb4636c86e50a25 0x1f7218bc44301f1 0x33ba195c3d50af6 0x845a74347862a) (w 0xd860118bb086bf 0x1afc36281f91ad9 0x16140cb8aa286d7 0xe3e53d8a790bda)) (q (w 0xe3c21e8aa10ad5 0x17b40cb858514f6 0xc4c27b8e14873b 0x2cd4636818d0746) (w 0x29ec5638de91b02 0x46611481188757 0x17921e6c4db08ad 0x19f21e8c3db07ca))))) (q (q (q (q (w 0x16443ff8abf1cfa 0xf6c1f285e287bf 0xfd631f8eae87d7 0x2ff21fec58d0cf9) (w 0x19fa204c3dd0c1e 0x2e62205c6090866 0x163472e44118af6 0x34040ea83368837)) (q (w 0x14c40918210866f 0x136c21486f51612 0x10ce3de87d68423 0x10e634685b10d59) (w 0x154a03dc26900f5 0x14f45ec8b970766 0x29a439185970302 0x2d2221dcc1f0f12))) (q (q (w 0x3a341ee828d0406 0x10b46f24449832e 0x2f2a03ec07d00ba 0x58429e857f1c12) (w 0x1904394828c885b 0x12c62c58e6a88a3 0x13a637886db0b31 0x114629e819708a1)) (q (w 0x6f227fc69719d9 0x191475f45018466 0x4ee1f3813a8a1f 0x1f94290c48b1381) (w 0x1ad22a5cb630a6f 0x136c6058c090dbe 0x219c17e889e8a9b 0x45c060455390e6)))) (q (q (q (w 0x2f02060c28d0512 0x1bf459642898d32 0xdbc0b283388aab 0x8cc107455986ee) (w 0x12cc617420f8442 0x1ee156807a8ab7 0x42a2b8c5fb0c49 0xcfc6444337866e)) (q (w 0x1b422b9c37706e2 0x132473a45998ce2 0x166e3238db68993 0x2ba22d4c55b0215) (w 0xcb40d345b78d2e 0x5ee114817a834f 0x1ab2196c5bd12e1 0x1a1a2e2c68f096e))) (q (q (w 0xb242ac45c78596 0x177612983388bb7 0xdda2f8c0f31551 0x1ad22eec3710bba) (w 0xce22f9c69f0de6 0x17de1bb83710492 0x5845c78b11027d 0x107c119861a8bf7)) (q (w 0xcd413682de8c2f 0x45608a85f88c6b 0x15641b8824f0671 0x13744ee46398592) (w 0x120c44d4641820a 0x19e44448b9f0cda 0x4dc2a9465d90d6 0x15c00185491132)))))) (q (q (q (q (q (w 0xbec46d8d31110a 0xacc156898b10ce 0x941d288a110b6 0x1fda09bcec90046) (w 0x122c09b46618df2 0x16403089770cba 0x2224336889b00be 0x158209bc86b0cf2)) (q (w 0xc02b88990dea 0x219a2b0c88500d2 0x20fc1b080a705f6 0x2e7a32ec89b0ac2) (w 0x262c444865d0906 0x218a32ec89b1142 0x139c4338ead05f2 0x1641f789dd1862))) (q (q (w 0x22844c5806100be 0x1584698883e87df 0x194432e88db07de 0xfbe44d88a11316) (w 0x9ec5b180691c6d 0x2f417e88671cfe 0xa544c583ef113e 0x19b433c8137066a)) (q (w 0x1844bb83a504da 0x8c012805f00b2 0x20fc002413790d6 0x9b415383351316) (w 0x8c01283a51142 0xa5658b889884f7 0x1aac13d8d2b0aa5 0x9413682a7066a)))) (q (q (q (w 0x5745d1427b8046 0x158443382fb11b6 0x194c010813f1a56 0xa9c19a898b000a) (w 0x941d288a104da 0x227c41f83ef8046 0xcd44c5800504f6 0xe94450826d054e)) (q (w 0x277213dc023004a 0xe965b1806915a2 0x17c02c802707de 0xa9c19a898b00c2) (w 0x9ec011802504da 0x154c69583a487df 0xcd44c5827b07de 0x25dc1368137054e))) (q (q (w 0x16401380250046 0x4de435806100be 0x1a44ee8d211069 0xaa444d898b06aa) (w 0xa9c7038b63055e 0x940118e391a56 0x18402f8059004e 0x9ee09b82d710d6)) (q (w 0x219a1d2c50709a1 0x4dc44f827b05e2 0x227c175813684f7 0x134641f889a87df) (w 0x21ac71c82a91c0d 0xacc15a84d08ca3 0x5a444644d190d6 0x84011848301da))))) (q (q (q (q (w 0x222433bc83f0cbb 0x1abe2428b628d1b 0x2e7c18488db171a 0x21ac01180211a1a) (w 0x30f444646b190e6 0x226c358888508f2 0x9ec44484d10d1a 0xfbc439865110ce)) (q (w 0x1b6c71d427b913e 0xfbe13d889b1812 0x2222268c519106a 0x9c2688d290906) (w 0xfbc72083ef10d6 0x13442a6888c89a3 0xe94444465184f6 0x2214034885b08fa))) (q (q (w 0x9c268888d0ca2 0xfbc604898b10d6 0xa9c1348b8a874b 0x262c1d286bb06aa) (w 0x18402f80250046 0xa9e09b82d710d6 0xad45b184971135 0x56c46d43a58566)) (q (w 0x11f463c889a82b7 0xa8c32685471112 0x940118885074a 0xa8e153827b10d6) (w 0x9ec1538c2110d5 0xe96568883e84f7 0xfbe013802301a2 0x216c694865d1111)))) (q (q (q (w 0xe921f7c02707de 0x9ec44d83ef0566 0x21ac01380230546 0xacc41f427b854e) (w 0x9ec336889b0cf2 0x19dc44d42a390d6 0x9ec33c88890cda 0x2212151c2a310d6)) (q (w 0xb944c542a788fa 0x20fa1d2c1370546 0x19e41d28867055a 0xd54764866d1136) (w 0x9ec339805f0546 0x21ac030813705ae 0x3d607a88da826f 0x10a43ee85811131))) (q (q (w 0x223443e83c91662 0x11f424784931112 0x9ee01380250042 0x2c5c448858d1131) (w 0x9c01083c70732 0x22546e388888547 0xa8c43e8587090e 0x9ec4ee8027004a)) (q (w 0x17c09b86590cfa 0xcaa1aac05900c2 0x21f459883c70732 0x2e7c24184991112) (w 0x19f413d89dd06aa 0x16401380250042 0x4dc32c806100be 0xe9629e8bfa86ab)))))))) (q (q (q (q (q (q (w 0x360c1c488910656 0x104c3ee84d31ae2 0x11bc5b886430ce2 0x222443e844115a2) (w 0x8c5cf84830932 0x20c45a0805f004e 0xe241d287dc8657 0x2b446b88b710c86)) (q (w 0x136c01380230882 0x16dc231873c874b 0x2b1c41882610d2e 0x2f1c44c43ef905e) (w 0x115c1e28211082e 0x3a742d5854f0712 0x8429e83ef12ee 0x18402f8059004e))) (q (q (w 0x136c41b8743026e 0xe94444854d0d76 0x15d2108c8311682 0x289c1e28899082e) (w 0x9c01280211896 0x110c763857687df 0x115e01380250c8a 0x21845a28b6510e5)) (q (w 0x219c60f818505f6 0x265c04780a711b6 0xe5c2ab845708b2 0x4dc2d583ef0712) (w 0x119c38e439789b6 0xe5c74e8b070b6e 0x222441f8211112a 0x29e409b8659074a)))) (q (q (q (w 0x20ec3c6882f158e 0x20dc3a188311682 0xd54195854d09b6 0x108c2e783e68423) (w 0xe6451c83c50886 0xe5e26d80270042 0xe5c44882a30421 0x21ca108c3550656)) (q (w 0x219c17d86b50df2 0x2ecc053864311b6 0x222442d8ad115ae 0x84443e8487093e) (w 0x9c011832b09b6 0x1984058421186aa 0x2bfc0b482bf01ce 0x16dc4bb856110e6))) (q (q (w 0x11bc27b85071142 0x125c444888d10b6 0x844442847d091e 0x8c1aa882f158e) (w 0x17c02c80270042 0x84609b865900c2 0x2264598839d0fb9 0x218405886410e6e)) (q (w 0xafc16480e710ce 0xc744398a4b02d2 0x141c56388a118d6 0x19f4237882f09ee) (w 0x2224446887d10b6 0x123c249849704f6 0x84011888508fa 0x17c02c8027004a))))) (q (q (q (q (w 0x227c09b865900c2 0x2ef4655427b8422 0x84011816901ce 0x9ec2238211113e) (w 0xcae10888670aa6 0xd8415f83031315 0x29c073815d11b6 0x84011827b0656)) (q (w 0xa520aec211113e 0x19f44178ac718da 0x1f74450868b0546 0x21f45b8867109ee) (w 0x127c2208ad108de 0x8c0ae8b63107e 0x4dc32c80270042 0x57613d8211113e))) (q (q (w 0x29c46d830910cd 0x104c2548baf177a 0x2224568846f0ce2 0x5745cf88350906) (w 0x84444f827b088e 0x57602f80270046 0x34e2108c6e10d69 0x163430c427b812e)) (q (w 0xce0198130852b 0x4c605382bf0501 0xb4a151c3f9081d 0xcae1b983710486) (w 0x36da1aac06916c5 0x227c5f088671c1a 0x16472b8977041a 0x57444d806100be)))) (q (q (q (w 0x201c5a0880d0e52 0x83609b81971bd2 0x9c0118ad11bb1 0x226c24488890cd6) (w 0x1a942cc436182ba 0xb2c0e343978676 0x94010815d1136 0x1403a8c08804b)) (q (w 0xb3c1af407582ba 0x1d442d815d1136 0x2b543ee41c79316 0xe662b183ac86bf) (w 0xeba1cec5630c15 0x17f43ee43a58ac6 0xebe2b687dc875b 0x181a1f3c56f0fb9))) (q (q (w 0x19a43ee43ef8ac6 0x115e33a87dc87f3 0x1f72231c66f0fb9 0x17fc3ee44678c0a) (w 0xea61d487dc89a3 0x1f720d2c1a50fb9 0x2dc43ee44db95c2 0x15365f687dc8a8f)) (q (w 0x1f722a9ce5b0fb9 0x100c3ee456198ea 0x15b62b887dc8807 0x1f2099c5630265) (w 0x194c002407d8ac6 0x15be0ae889a8ac7 0x262c0028c090522 0x57407b429182ba)))))) (q (q (q (q (w 0x15c61358db681ef 0x395c5e58b071272 0x203440387291682 0x15bc106844f0b56) (w 0x2772106c137032e 0x313430487e508fe 0x18402f8059004e 0xa443898b630dfe)) (q (w 0x113e2b780230042 0x113c1ea820d09b5 0x1bfc59180f71812 0x29da07bc56f0522) (w 0x1c4c5b180f706c2 0x15bc01180210522 0x2d8c6d483ce81ef 0x29dc01180210e26))) (q (q (w 0x2cbc013856f0b4e 0x15ba07bc29101ee 0x30ca106c0f71b32 0x2d8c6048e270dca) (w 0x8344c58075000a 0x15bc0ae80f70362 0x17c4ee84ad00eb 0x15ba07bc05900c2)) (q (w 0x1411a420d8d0e 0xd860028e3a8523 0x83416683cf9316 0x15bc0ae80f716c6) (w 0x3024371831081ef 0x15bc0ae8005041b 0x1d4188444f80ea 0x15bc227898b0dfa)))) (w 0x1644ee80f7089a 0x1d45cf806100be 0xbf 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69826572361793),(2,8523808833),(3,14942159955973048942596),(4,2064508),(6,10920940892388331929605),(11,3570132465858263811203232050970677),(18,12953395335),(25,732891939128613175295111102489),(26,9740205143287027277828),(31,92369178460297),(32,109962438246537),(33,421969743184182849975524084990973204103172),(43,1026937271796375576),(47,1736839),(50,62871559102898838361587865),(52,5704785945),(56,1126036807986757758),(58,1843335),(61,968374537346556052),(62,77380624486803732480204903),(70,129660319644891343849947155),(84,139102516584605),(93,7416487432919978786868),(94,10470006849),(95,13208400238713586335751),(96,6288235307460345269194200354848786),(98,999917328065093785),(99,855784546662424678),(100,92367097765989),(101,1153060609606721632),(102,117658348617879),(103,117659959279767),(108,37782732347126299540922406),(111,55617081717386495095152791),(113,77077655090088882574368793),(122,120409073868828),(126,828761847506616348),(127,99517144965148),(129,121506639339669),(130,8154023897059201384501),(134,990879888884989980),(136,93998668456995530079920201),(137,936859236700594321),(138,10884146518071693852718),(140,10920981453922304860198),(146,123160269340827),(152,117110941851801),(153,131957435752551),(154,77380587633872727027957938),(155,1105974),(156,123616244075262640916799494),(157,1053963273715228876),(158,13135108667724278554660),(159,1144037463540572278),(160,15237848374478862467139),(161,8634067138275155001545),(162,109959283810405),(163,17114783830),(164,12214247475),(165,1947304459941199242945950717706246),(166,139102919499924),(172,14362288225),(173,106113677860892),(174,1106041),(176,974901),(182,1139527816062607517),(184,589418575400086478600876752366375503429667),(185,18481602068265278406380354024298124542616476828670558900109316),(189,89464680084042320296747013),(199,31133566412665653045903401),(204,1135017065582354457),(205,13134590743870720811049),(206,900818889641467956),(207,10847144907794660253730),(208,10847144912193109418018),(210,96218610196582),(211,124826276879692066642583593),(212,121510330073116),(213,100067035119783),(214,1085477472969719880),(215,17181909078),(217,7084410014100092207265),(218,8117522257817988202537),(219,102266795630643),(220,107900466539568310081847304),(227,105564458770472),(228,89464680079549716725309476),(231,16577388646),(232,1396198906136059959),(233,139103053717532),(235,1058450378587562157),(236,117651435364375),(243,7896044164967907401751),(246,1026937826452070548),(247,285879952189649324631225289022997450960780896705519622),(248,13577744952702140252264),(250,77077913200373681049804934),(253,108203214755541699262816303),(255,886400735498763035597200678959),(261,1076457628526428294),(262,9482747973352717082750),(263,121198982731834944844447750),(264,1148557009979408577),(265,116558434082913),(268,8412674674295697744020),(271,14362091545),(277,68916630976858103976460425),(282,140754199969918),(284,14362288213),(286,1085464828586475654),(290,13134550210374026240036),(298,8855234388183685071007),(299,940942028867007175288410570788),(303,117110270763165),(307,15237690713303169818674),(311,619044377214654560521313239220),(313,119989614136321549866778630),(317,11363649242107861999621),(318,14227611673),(319,120960574726292),(323,1396149973036613654),(324,140204713124060),(327,107599010140682712871411717),(328,1153058406153519169),(329,89464348029142593159110664),(330,111225640025578959595503664),(331,16711614590),(332,14362935393),(333,77380144781395173091844241),(334,855785096552431766),(335,9076667383459068944550),(337,1080978822956974221),(338,609124836751509062139663032454),(339,14228070487),(341,77380439902276005834178712),(348,990909030103293973),(349,1026937276763283609),(360,42706621998084637944824117313815429278),(364,777464732567262873716017938458),(365,3137913),(366,104466155389082),(369,7261417110544757609586150143877161),(371,8634107667922820505748),(395,959382731590189211),(400,12544231877068844466196),(401,11437512782895236112425),(404,101167217746004),(405,5192910935131994556054813443096728),(406,111225787599528249327460393),(408,1135023666812846133),(409,2555863408085367002833756348465158),(411,544751954856225219438200324230),(412,869299743993495686),(419,11437445232199628939305),(420,106115020071065),(424,1148557007496159389),(426,10201243713),(431,140754199969894),(432,140754199445569),(433,277332120402588647808542720046),(437,4259615215970089092412976636790541391918923782),(444,67),(449,1613958),(450,199),(451,1728646),(453,2150185509078721673959301611405318),(455,124826276857168570947543062),(458,11953868503918762827780),(459,9445881514500583596219),(460,13423403111),(461,136903627546793),(462,1144045712696524903),(463,125357748953229),(464,125358554316997),(466,14362927207),(467,179226167279687),(468,118210990497894),(469,68626385287528614482079476867614433381),(470,140203907735654),(471,135255903748198),(477,4464548956787638927369),(478,14093884494344469831742),(479,1153054011597127791),(486,1139534415078768836),(487,140754200035448),(488,1135037413527871660),(489,117110136283164),(490,1867876),(491,1067482317055287474),(492,1679494),(494,13208364209366676987945),(495,15532703507747539623977),(496,1794182),(497,1925254),(499,135255903486054),(501,1080994217999425708),(503,1080995317913337959),(504,83568588398613),(506,107598567396306943423619108),(507,140754468610253),(508,16712130662),(510,1693419988264558693),(511,1032502748591965984301586858020),(513,1022612826073652896716940599351),(515,237708971094752496350132379657),(516,7261835532766731215143489757323300),(517,77380439965326400684359832),(518,900812290289631257),(519,1080978823225868432),(520,4464643547225368592420),(521,1144037465621479582),(522,1013427028240867462),(525,107599010176718108034105380),(528,12396644407632368042000),(534,33249445000048515221987369),(536,1080987069898653896),(537,2761029),(538,99516071190556),(540,1711436585059000412),(541,31133566426172603503026196),(542,124826276857169123925016614),(543,14647120165776485146642),(546,123709353599110),(548,32704555911415118087239580279188126579655773962249),(552,2474746156628341608171440798244886),(553,1031441969928912940),(555,16577650790),(561,17114783846),(562,1121514519011049622),(563,140203772993638),(567,122060220711062),(570,15237560108916392214578),(571,609133602644441523650286567576),(573,1153060607592628268),(595,8412706206640988389517),(597,1108007019066613958),(599,532372554352735999789439778950),(600,89464311009550906924777497),(612,314474553374970576763074813981),(613,2150173130585465956269840052797468),(616,132507191599206),(621,17181909094),(624,117657945710677),(628,9482766001495860576309),(631,105015240040582),(634,1693419988264558633),(639,14093884494345341984823),(640,89464680084040121072099336),(641,12913153249393756520478),(647,9224425999028509573298),(649,1008928926708973726),(650,110512261243014),(651,1144036915530088606),(656,16643711001),(660,3383611),(667,16644751385),(675,968389382095683686),(677,16644751512),(678,130856313757798),(681,1153058405952594022),(682,136905372475545),(684,77378373740823016268570758),(685,14966800539),(687,100065961246871),(688,968384433085554790),(689,8523800641),(690,13208400242012188368963),(691,815235105437220888),(694,9445818463007630819430),(695,2031751),(696,136902151200949),(697,77378373727311667160940678),(705,111225861386506744732852297),(716,9445881521099197046974),(717,136905775128757),(719,1026930674324283433),(721,124826092376219787239112746),(724,8228238751057801617548),(726,119687825596956837415600194),(729,13134563722822712401961),(731,14093884494344268242999),(738,1711436585126076507),(739,140754200043689),(749,77378373740818617752297606),(750,77380144655277339954118790),(760,9334908288042517389469),(761,1139547609687924923),(763,77378373740823016067301510),(764,13503584176538450182190),(765,1139547609956032565),(769,16845856894),(772,8449568162993812078744),(779,111225344855152483302187025),(792,1117002666804518937),(793,267897727131297793740453417331652345778334388377927684),(794,1126006022265561258),(796,77378373740814768857620614),(811,1080989268317249641),(819,1148557009912447166),(851,954873078004482073),(855,10201342039),(862,108203546882503969046519846),(866,1720444884026638398),(869,1153060609002528941),(874,1153061708313116862),(875,62870636635070971071570060),(884,141304358903904),(896,141303418986592),(898,102815679848500),(902,959372835650158745),(903,140754468700347),(906,14647012050793696116740),(907,14794586003383372529668),(908,14794766178158820032578),(909,14610172612439680614406),(910,1396185707433091094),(912,3449141),(913,3481897),(914,3514709),(916,3547447),(917,1693419987928916023),(919,3252489),(920,3350793),(921,3350797),(922,544994935452770340),(924,126034132481866612198375459),(925,108203030288100962167349295),(927,15089787958356128956422),(928,3481959),(929,3481969),(930,963856087063429145),(931,11437373172956323569689),(933,3350807),(935,3514649),(936,3219739),(941,77378373727303969975492752),(942,107598567364772951415431204),(943,3547437),(944,3252517),(950,3449129),(951,257507548283359593711190442004),(953,3547433),(955,3285291),(958,1582186420220897410657437207363590),(960,3350833),(962,3416373),(963,1876077),(966,3547445),(967,206716307038309),(971,16711868600),(972,7010605022307299836054),(975,3219781),(978,3350845),(979,95668115996806),(980,79),(987,14499618272979467206722),(988,207996898847158477818741964804),(989,3252551),(990,3252549),(991,3318085),(996,206716709838952),(997,33249445000048514215288873),(999,115457101795695841719967806),(1000,15053020595190753755202),(1001,7261870228034970581103202684821545),(1008,77078097870493995576549554),(1009,118477608307068424572575750),(1010,1753174),(1014,120960574455942),(1017,3514721),(1018,1396149973036736550),(1020,139103053717600),(1022,1582191373794443236556237485244420),(1023,3449189),(1024,309521886228262389717431394345),(1026,837753101963665432),(1028,3449191),(1029,1396149973036736534),(1031,990909029164671124),(1034,58337570675921678262050950),(1040,135802438246554),(1041,109961364316257),(1043,77380144781395173561671856),(1044,140201826934967),(1045,25691703047370651400871958),(1046,7859258839086237188248),(1049,10201538657),(1050,15033630841),(1054,14362288153),(1055,14362542201),(1057,58337570702943275355152518),(1058,7121298991500185829529),(1062,117659959255191),(1063,11437553318590417379366),(1070,6789194545578533593127),(1082,89464679944432381115793433),(1088,15369666760),(1090,1736788),(1113,237708971094869580593655521284),(1133,1277980),(1139,1693419987928522793),(1152,900803496478679112),(1165,900822188176351290),(1174,2760969),(1175,869290396399902854),(1180,1474612),(1194,10957874945921974403120),(1196,106115691405438),(1208,111225344855152482161369129),(1214,12953510069),(1221,1572928),(1225,1139547609352380600),(1228,139104126631980),(1232,421969742677092898114105378711087295365124),(1234,1153058408234492085),(1236,1135024762163732505),(1238,4686036011203349512284),(1240,136903493329049),(1242,11543207989),(1248,2031736),(1263,7464758664006427647793953608433680),(1267,89464975272481545563455496),(1269,7416419872882147139732),(1271,1080966173539827765),(1301,16175112236),(1304,140754468831419),(1308,1031445275242807497),(1309,968380035307593881),(1310,38387896287255459245973545),(1311,117657945710689),(1312,963880279541030998),(1313,17181958393),(1315,886458763938104537795170590761),(1318,1143997876692525141),(1319,4464580470439084851220),(1320,3088741),(1321,1693423287000768553),(1322,93696104843582412627001375),(1323,15089733908562725355524),(1324,9445602257235738886297),(1325,9445872513899808071776),(1326,2150158270771006118228631549427716),(1328,864796144299327633),(1329,16980517093),(1332,3481957),(1333,2924853),(1335,1582191373794258791636246970105860),(1339,1638472),(1340,3383607),(1341,3383655),(1342,2941285),(1343,9445732885816805687392),(1345,9445602264933125718185),(1346,3088695),(1347,32071134673644622428321234520367431733),(1348,117110270763161),(1349,1153058410314784921),(1350,3416445),(1352,140204444229785),(1354,1153058410314866869),(1355,1153058410314866857),(1356,101166882299943),(1359,117110136447129),(1361,886458763938104537794700689430),(1363,16845807764),(1365,1108007568553976006),(1367,4685909891718796730393),(1368,886400735498763035597200613417),(1370,9408924951217289035910),(1372,38387564200851425169113133),(1374,2576128492272046993798200480104454),(1375,3449209),(1379,3383679),(1380,116010826244244),(1381,117110337872025),(1382,16711614647),(1384,1108003720128938134),(1385,1135017065582633057),(1388,1148557008569901229),(1389,1153060609606721693),(1393,1112506218298384537),(1397,140754200223928),(1398,2548009),(1399,10957897434779428896790),(1400,140754200043701),(1401,1693419988264460329),(1402,140754199961781),(1403,9445818464105330647209),(1404,7859141737247776358536),(1405,9482437169997410730036),(1406,833265447134036008),(1408,8412440461270913384512),(1409,129757741752521),(1410,1157564200911634496),(1411,1523770),(1413,13208332683067693391913),(1414,1693419988264558695),(1415,139104932602040),(1417,16711614566),(1420,89464347758918368374235141),(1423,12550865077),(1424,833258850064269364),(1425,1376296),(1428,15369674953),(1429,32644797613767974376046633),(1430,140754200043673),(1431,1966192),(1433,8855446072211323093128),(1434,14093884496544566927422),(1438,1876102),(1439,137455463710854),(1440,3416421),(1441,38387564200851426981093421),(1442,1409068),(1443,95668787273831),(1445,13134568225872584286281),(1446,107598235323386772274618404),(1448,869295345141883030),(1450,16644735073),(1451,1153058410314866871),(1452,1126004372998103194),(1456,1387138925356941332),(1457,1245208),(1459,869292046472691846),(1461,1135024762164027489),(1465,959366238378991769),(1466,106115422920873),(1467,128658230165717),(1468,16911966237),(1470,9445872513899271192773),(1472,1139543211641413805),(1474,17114800369),(1475,136905372475576),(1476,1148536116775272598),(1481,1148524020670529670),(1482,1135006073418686504),(1483,89464311009554755215458312),(1487,1835104),(1488,88521223381088),(1490,140754199847065),(1493,139104396091436),(1494,107598382910851810972770345),(1495,120960709206164),(1497,1139528917520195737),(1501,9371810715761507786807),(1502,86321931657300),(1503,1148522920890466438),(1506,14093884491596093177915),(1507,111225861386506744800010320),(1508,12080128029),(1509,13134568225872584024105),(1510,250093812170447533423001124868),(1516,31133566412661804620914708),(1517,125352446599209),(1518,111225344855152483302244369),(1520,107599010140683813456879657),(1521,4686017987455702458406),(1522,1085473624947933318),(1523,1121506819946389657),(1524,905329639786094745),(1525,1085478024068276377),(1527,77378373727311667429376134),(1529,1139531116543770772),(1532,1126006022265561242),(1534,89464311135655545251635236),(1535,421964591918609231565097876458729044574212),(1536,1396180759362289671),(1537,11437445230550093021225),(1539,119859250946199),(1540,2080894),(1541,16980598910),(1543,1139547610761887937),(1545,1139536612960370788),(1546,1126004372998103210),(1547,107598567396306945705582628),(1548,968389381894627481),(1549,12885925941),(1550,1139547611432755384),(1551,11363649243207575085076),(1553,14610298737421724516418),(1554,140754200043703),(1556,1139548711145709752),(1558,1031441975901601876),(1562,108203325499060384929980486),(1564,14462598659850004201478),(1567,13134590746069945851940),(1569,9261121310098747441318),(1571,7859258841836291260553),(1572,127244054745455832122859556),(1573,135804451725508),(1574,17181909207),(1575,11437512780696078565398),(1577,32644797613767974040444964),(1578,89464680070535919931039752),(1579,12550840468),(1580,1144019866925113397),(1581,106115020169364),(1583,9445602264933327020201),(1585,136901345747092),(1587,7416419876731041923225),(1588,8117346601489669456017),(1589,14093884498194169839678),(1590,14093884496544566927454),(1591,7416419876731041923217),(1592,869295894964731967),(1593,77380144655275140729536646),(1595,111225344855152483302449200),(1597,100615582834774),(1599,905324691513983129),(1602,900803496478679064),(1603,869299743725060230),(1604,869292046204256390),(1606,900812292571701288),(1607,1026913077574344741),(1608,65305546110558776927524043133746167844),(1609,121509793833158),(1610,7416419872882147139734),(1611,9445602261633181343881),(1612,124826276812127627341389865),(1613,13422764117),(1614,15238145581817094758450),(1615,4685981958111746170921),(1616,74355948497810652570968233),(1617,1490998),(1618,1139532216054325307),(1620,9298154428528259072029),(1622,77380661164109753815924870),(1623,11437445230550093045801),(1624,11363649259700249575429),(1627,1711498158918287452),(1631,99516339626008),(1632,828750302635261975),(1633,141304224292990),(1635,13134568226422339739683),(1636,118479416146543790589607942),(1637,3992255383212432004640199682180333696975257641),(1638,819754096349077556),(1639,12081004603),(1640,139104126632036),(1641,100616656707686),(1645,11437512782895235981337),(1650,14228070425),(1652,116561655308313),(1653,13577600837514064396392),(1656,105565196886075),(1657,14228324473),(1659,40046908306449711013435598026268213301),(1661,13134568228071808999492),(1662,277332120402588647808542720049),(1663,10920972448372451778596),(1664,869290396399935622),(1666,4685981958108927680553),(1669,633901773896604304574043013320),(1671,141304224751742),(1673,13134644787066249257001),(1674,9445818439364708245664),(1675,14093884496544365551703),(1676,9445818439365110898848),(1677,89464348038150891925479432),(1678,14130714927699797540944),(1679,1130538761300140230),(1680,9408947486809692741830),(1681,117110539198617),(1682,14499438109751106387972),(1683,4169428086949006385193),(1686,8412706206641659936968),(1687,2941239),(1689,38387305919409498479984711),(1690,309519166034501308108228821040),(1693,212947450041573385342862540804),(1696,9408965512754818982063),(1700,12482682909),(1702,140204713124024),(1706,1148557009912217778),(1707,107900798693555476030062617),(1708,140754468872427),(1709,9445602261633785397393),(1711,140754468692181),(1712,111225344864159682825420845),(1713,111225344864155832655675433),(1714,14093884494345342271579),(1719,4259615215139179625607818890244983145778774022),(1720,120960709206212),(1721,6004048852978029629298393301196838),(1724,9076766473646994014360),(1725,125359158362309),(1728,13208440776058035019846),(1730,16711688375),(1731,17114816570),(1733,118779396986073866154590212),(1734,89464680070535919931039782),(1737,940942028867007175288410570820),(1739,140754199961753),(1741,140204444491960),(1742,101167217672250),(1744,7971754532725210308949869229817860),(1745,107598235323386772274356229),(1747,1013427028241064093),(1750,9187446938089251324056),(1751,9187446939738518765720),(1755,136902151151794),(1756,562187348275498763073344709732034985476134),(1757,140204444229813),(1758,1693419988264476713),(1759,206716307038249),(1760,13577312604388730216457),(1764,107598382910851808959569961),(1769,117104230047765),(1771,11363649242107258019859),(1772,14227677209),(1774,60453080139243292447654032),(1775,943348697831747054072993980513),(1777,38388006967746293205270566),(1779,141303955857520),(1780,13208440776058035019814),(1781,13134590746619634556964),(1782,65139919988403118505392991128179048454),(1783,13134644792563942072356),(1784,206716307046455),(1785,9445602263284059660464),(1786,120960574963846),(1788,141304358969440),(1789,140204444156000),(1790,101167217483841),(1791,136902151176318),(1792,14093884496543895527471),(1797,4464621029227231617069),(1798,12148170810),(1799,12349513786),(1800,13134590743870720876589),(1801,122060220711091),(1803,9076640358562769789097),(1804,963886881912307737),(1805,1878069772278399068),(1806,57430765657770610398552216),(1807,9076667381809868628134),(1810,1117008714118381652),(1811,16712130686),(1812,1153060609606901933),(1813,1031441426750709908),(1814,109962438385801),(1819,99516339626068),(1821,17181909118),(1822,8227968520236551012492),(1824,14228070497),(1825,12064494896574430781444),(1826,9371972910221762240575),(1830,8412706207741372891336),(1833,138550545227805),(1835,1396185707433091110),(1836,140754468946125),(1838,107599010140684363212816420),(1839,1080989268317118505),(1841,120960709206150),(1848,9298276037813899034733),(1856,279807698323486981245152862244),(1858,11437512780695071825939),(1859,1031441426616492230),(1860,89464348029142592689324040),(1861,9445854468162129928368),(1862,11437445230550092947478),(1863,1582206226354241226135316910358532),(1865,100617461899412),(1866,117108257234972),(1867,231455318786152),(1868,101167217713180),(1871,13171443665532405186568),(1873,119857371897885),(1874,111225344864159679268397065),(1877,1139547610023272601),(1879,107598567396306946577735716),(1889,9335047913369357680668),(1890,16911966261),(1893,1135023662652006425),(1896,76472712510888057427624088),(1898,1135023667215499317),(1903,905319193217540233),(1907,532369833900643925107808567430),(1911,170428463505415),(1912,900825486711332928),(1913,954873080286290004),(1915,954847243641978908),(1919,118209782374553),(1920,16643792981),(1925,93696104951668803683893295),(1928,49186790657690541945617043362045624329),(1932,6789163015433339699345),(1938,1603340847951945795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c24084650fc9 0x1d45cf856f004e 0x9c011846480c3 0x18402f40238ade) (w 0x3de0028c0880c3 0x18453b80750419 0x15bc6048a430ade 0x6041ff8790841b)) (q (w 0xf54146853d0afe 0x845b186090172 0x8c3f28665004e 0x65c02f806114ee) (w 0x2cb409b825b1646 0x834002898b0ade 0x2bc449c402382ba 0x262c2b7802300bf))) (q (q (w 0x8e0ae820d000a 0x8c09bc6fd1665 0x29dc02c80270042 0x262c03a856f00c2) (w 0x8e0ae820d000a 0x262c011813709b5 0x18453b820d000a 0x57402c80270042)) (q (w 0x71a010c0750ade 0x8401280210362 0x18041a186d48043 0x20d41e688848047) (w 0x2d8c1c18387092e 0x105441640258042 0x9e0108383070e 0x221202cc13b1109)))) (q (q (q (w 0x8444c580691bea 0x1860108699070e 0x146403ac7f90275 0xf8c0718884826f) (w 0x30245b183d907c2 0x8422240e38042 0x9dc6cd852082bb 0x34843f2815d0156)) (q (w 0x2d8c604838501c6 0x8403840e38c8e 0x2cfc338883e80e3 0x30246c380711382) (w 0x2c1a038c02101c6 0x1f941788d791052 0x2ac26e8b9f090a 0xf8c1c2845b0276))) (q (q (w 0xe1c1ec838307c2 0x2704713827101a2 0x146048069110a 0x9c41a40e38042) (w 0x9c4034888501a2 0x369c05e402781c6 0x24e40688387106a 0x840348885004e)) (q (w 0x366c278813a81c7 0xf841f182af04be 0x9c49c86ab07b2 0x30244e08069110a) (w 0x9e01080e3000a 0x2e7c22d82eb00e1 0x9c6bc87e5090a 0x3441c38383070a))))) (q (q (q (q (w 0x27047138069110a 0x9e01080e3000a 0x22147068ca500c1 0x9c0048d5500d2) (w 0x19ec0028c09070e 0x3b4403040718042 0x19ec0028c0900e2 0x2406883870706)) (q (w 0x840348885004e 0x18401289c080c3 0x9e06880270012 0x15c00185491825) (w 0xf841f18137110a 0x1aec09f83d90706 0xd640138b630ac6 0x843d340038042))) (q (q (w 0x1c6010833880c3 0x82a071c02117c9 0x8411e41378042 0x71e01083e082bb) (w 0x2e4a0fac02103e9 0x845df420b8042 0x8f601084ee841b 0x5a12fc021190d)) (q (w 0x8442140178042 0xc4601083d884ef 0xe1a19cc0211029 0x841f143878042) (w 0xe0e0108382879b 0x2fba1ecc02116cd 0x8463943e18042 0xffe0108b3e87c7)))) (q (q (q (w 0x340220ac0211959 0x8425744458042 0x113e0108df4889b 0x2ad2152c0210549) (w 0x8464444658042 0x12be0108ee6895b 0x1452277c021125d 0x843f645158042)) (q (w 0x15be0108b3c8a43 0x15622bac021150d 0x8473145598042 0xcde01083368aef) (w 0x17722c0c0210bb5 0x842fb45a78042 0x176e01086388b9f 0x33da2b9c0210ae5))) (q (q (w 0x115c32740218042 0x93c36b45dd8882 0x15640a983d88bef 0xbc39f45598b9e) (w 0x1c8c3e381fb1d12 0x1e0c3c483a714f6 0x2f643b780b9016e 0x58404c882b16c2)) (q (w 0x7ee0cb853d04b6 0x3a240fc806b1d1d 0xa34657811717fa 0x1ae0cb825b02c2) (w 0x81c08f808100c1 0xb2c1af408186e2 0xd7e0618060840f 0x17f615b8cd318fd)))))) (q (q (q (q (q (w 0xa7216dc2db1619 0xd94256829d8186 0x77430943658592 0x94c12f41dd83c2) (w 0x786159837106ee 0x7841b7833d09dd 0x2d440d180de84a7 0xb8206fc2c909de)) (q (w 0x1fe45c045ff80e2 0x181e01b80ec8c0b 0x1bdc12885cb0ad9 0x18263fc870e8adb) (w 0x35e2305c7f90285 0x19061d4863988ae 0xc641ae46518882 0x54c07142238446))) (q (q (w 0x355c60b425384a6 0x1976097837086bb 0x2c4a330c17d0eb9 0x30c6ee42c5858a) (w 0x79407983368ccb 0x319a19bc33907b2 0x59478c43398592 0xe5421984208cd3)) (q (w 0xe0c22d443387d2 0x19d60e78e1e8cdf 0x47608f811d0f31 0x32da08fc2431505) (w 0x3ec0554677896a 0x2e5c1d98b0a8157 0x262a1d9c6550822 0x1ac65b1868d804e)))) (q (q (q (w 0x100a09fc161027e 0x3dc4c54403864e 0x1b1e1c3844e8d87 0x94419c46c9896a) (w 0x17ee75585fa8673 0x307434086f1027d 0x1a7430546819a9a 0xa52371c6490d36)) (q (w 0x1bd409f42958462 0xe5c092413f8dba 0x191c0af85ff0c02 0x111401186a51a82) (w 0x4960fa81630dd6 0x2e7a0fac6f9173d 0x58c5cf43978de2 0x11163768b9e82c7))) (q (q (w 0x2e7a36ec6ff173d 0x1bd45cf46df8dbe 0x1bb637d8b9e8dcb 0x2e7a271c4e3173d) (w 0x108c5cf44dd89ba 0x137e26f8b9e8847 0x2e7a26cc4d9173d 0x141c5cf4425884a)) (q (w 0x14162828b9e8a0f 0x2e7a285c50b173d 0x149c5cf45098a12 0x14ae2958b9e8a4f) (w 0x2e7a214c429173d 0x10bc5cf442b8856 0x109e2138b9e885f 0x2e7a297c52f173d))))) (q (q (q (q (w 0x5a45cf452d8a5a 0x13362668b9e82d3 0x2e7a267c4cf173d 0x5545cf415782ae) (w 0x5460a88b9e82ab 0x2e7a0b5c16b173d 0x14ec5cf416782ce 0x14c62988b9e8a77)) (q (w 0x2e7a29ac535173d 0x14e45cf45338a66 0x144e28c85128a73 0x10c2209c5190825) (w 0x146427544318a32 0x13b628c84ec89d7 0x1c1a278c51909e1 0x146438146ef8a32))) (q (q (w 0x146628c87088de3 0x3b0a09fc6f7027d 0x1bac01146f58ff2 0x15ce15885728047) (w 0x13fa2dbc65f0b6d 0x5942fb44ff8cbe 0x19a616486688bef 0x94a08ec1210239)) (q (w 0x197c0d341218566 0xce2c58032834f 0x82129c3590ae9 0x198c228402186b2) (w 0x10e331804288a3 0x11220fdc57f03f5 0x5a429d44498cc6 0x38c268862a8aeb)))) (q (q (q (w 0x1b8c065458b80c2 0x1be613483fe8dc7 0x145a37dc4290c59 0x1976267852b0cba) (w 0x187c68586450d9d 0x1fe429884290ba6 0x1c0e26f86b88dff 0x20e29a80830a61)) (q (w 0x1842383c3a908d9 0x38c41347098f0e 0x3a429d812d099a 0x10a405382bf02d2) (w 0x82e01c820a8e17 0xea4388c3830785 0x142c07147138852 0x10a41e1471f8a72))) (q (q (w 0xea41e147278752 0x10ac0b585388e6f 0x1d4e0ab80608e7b 0xd523aac50708d9) (w 0x7821aac98b0146 0xc4c541218242 0x956031825483c3 0x395c14681e71159)) (q (w 0x1d5e002898a83cf 0x2a2c34182cd12a1 0x13a637984e88eb3 0x97a3b1caed0065) (w 0x7d4381476782d6 0x1dd63d487fc8e07 0x1c6a199c7a90665 0x1ea4611471b8f52))))))) (q (q (q (q (q (q (w 0x1dee3d48c388ef3 0x1f4239fc7a90e7d 0x1ea43db47878f52 0x1c663d487188f27) (w 0x132a3ccc7a91921 0x1ea466444cb8f52 0x1e763d489a08f37 0x29ba0a5c7a90295)) (q (w 0x1ea46b747a78f52 0x1ebe3d48dec8f5b 0x1df21c5c7a90715 0x1ea4319477d8f52) (w 0x4e63d481388c67 0x2f323d8c7a917fd 0x1ea43f147b38f52 0x10e3d480428f6b))) (q (q (w 0xdaa3dbc7a914b9 0x1ea4224436b8f52 0x16b63d485ac8893 0x7ea107c7a9041d) (w 0x1ea403541fb8f52 0x84634c821080d7 0x1ea61ca87bd0ef1 0x1c1e22b84410e0d)) (q (w 0x162a3e1c56f1445 0x162e380816b02ae 0xafc07447c58852 0x16c33247cd814e) (w 0x1f462f3854c8ccb 0x27c237ac6f50d69 0xb6c59a47d78916 0x5ac03842db8d16)))) (q (q (q (w 0x237a3ecc5cf06de 0x27f41988309024a 0x1d8e3b18cae824b 0x96c0b08aef1d11) (w 0x1f760b183728fb7 0x1f61e4807d007d 0x10a41e447df8852 0x1fae2e187348fc7)) (q (w 0x18dc1fe8a511d5d 0x312442386ad0c5e 0x5ac030462f8b6a 0x57431447ed82ae) (w 0x158e2b18c6a8fdf 0x12aa3fbc4cf0d69 0x17823fec4570752 0xeaa1edc3db07ca))) (q (q (w 0x38dc05643ab8cf2 0xfee1fd84f287cb 0x370400783b90865 0x8a40df85570c36) (w 0x12b21dcc5b902fa 0xaf41b7837102ae 0x1dcc5a083b88867 0xf7c41d8831103e)) (q (w 0x13ce2c687c90773 0xee62c683b90cf9 0x178612f816b0ae5 0x18dc1ca879f0f5d) (w 0x107420c841f001e 0x186c0df8bad0aae 0x214c0d387731682 0x20bc41d8831103e))))) (q (q (q (q (w 0x16e427987c907be 0x13ce114817d0b1a 0x17e41ca87bf102d 0x155c20e8419001e) (w 0x184c0df8cff0b66 0x207c3b98b410c36 0xf7c1dc883b1062 0x19642c685b91be2)) (q (w 0x1e7e693822902fa 0x2f1237ac69f0de9 0x14e23dfc5ed1a3a 0x141c39e80230ea6) (w 0x142429c40238852 0x474071475382ae 0x47615483e31be6 0xae119802b037d))) (q (q (w 0xf2a092c1251da9 0x1c0468a48118852 0x97c650844c902b 0xbc280444d8cf2) (w 0x14062b8894c805f 0x58462746798302 0x267c4c38501102f 0x2dc143831b064a)) (q (w 0xc960c18b18850f 0x1ce2280c4ef01dd 0x1ecc0ba82630322 0xc846d147398e2a) (w 0x1f6204ec09d0726 0x17e430a43218dba 0x5fc04b8b608727 0xac4669867482ff)))) (q (q (q (w 0x19d638085e08c2b 0x94433a870106dd 0x12b41b746758562 0x7d42b985e102ae) (w 0x8bc68d45e18562 0x4fe09f86ca845f 0x1b2e62d80a716c5 0xeba3d9c1d51689)) (q (w 0xaf44524819870a 0x13ba414cafd115e 0x9441b6482b847e 0xcdc4c1482d8592) (w 0x1fd241ac8e91256 0x20fe189807110ba 0x14e2421c4290a75 0x18242dc1670856))) (q (q (w 0x27020b3c16702aa 0x217624086dd090e 0x29dc42e8eff0fc9 0x97c06f8375007a) (w 0xa9242ec2b7006e 0x706323885d0382 0x90c49c89b5160d 0x7040e5826d04d2)) (q (w 0x12a428941c1856e 0x28346f48a02854b 0x12b40e54513940e 0x217e3808a2c90bb) (w 0xd9615b83650389 0xadc334835f01d1 0x11343f2435f89de 0xadc63d80ed006e)))))) (q (q (q (q (q (w 0xd940d184ef0382 0x3b401e8a77090e 0xd940d184ef056e 0x30c06e885c806f) (w 0x68c1af82b7006e 0x2b34378403786ca 0x2702061c2b70c1a 0x30e01b80c31bce)) (q (w 0xdc06186f31381 0x30c36e89c08187 0x1b9c4e040c3806e 0x37a01bc0370186) (w 0x13ec21e40c39056 0xdc061857281bb 0xc44278813a806f 0x2d32061c3cd038e))) (q (q (w 0x3ba06fc53d0afa 0xcfc14e41c182d2 0xe141c38c18853b 0xf43f142b78fca) (w 0xd9626e852086bf 0x15fc0cd817d0371 0x6e636f86b48337 0x31ba27dc4dd089d)) (q (w 0xac419f825f095a 0x15f670e88208ae7 0x229c46483071151 0x342a334c2b30552) (w 0x110c68547e38ff2 0xa92221c4d30d3a 0x38ea269c6cf025e 0x65c40b485d9bf2)))) (q (q (q (w 0x30fc2e2838a90c3 0x2a346eb8cc71b92 0x16d42ce87851682 0x1ee431f827a8717) (w 0xe2c7578557198e 0xe2e6eb85911682 0x65c5f08a7d1bd1 0xb8e2c282e28b3b)) (q (w 0xc7c70086bd0d89 0x1be20cac5f5032a 0x16d41c5431f8c8a 0x17d60fa80ca8717) (w 0x7e435ec0730ef9 0x1bea362c6130c22 0x334c2b946f98e02 0x218e0ab80e28ae7))) (q (q (w 0xdba040c08106dd 0x218e380837110c6 0x219e32c85891561 0x1af630986bd0c21) (w 0x2e00580110375 0x65c6df8a85102d 0x21ae0fa86b88023 0x6e2437c3890821)) (q (w 0x1a402b41b989c6 0x21de214853890e7 0xae660f82b91b91 0x33aa43ccf1113cd) (w 0xc64785487d8bce 0x221e3b989e690ff 0x1fe43e2c7c51085 0xa9436a48898dee))))) (q (q (q (q (w 0xa9603183430b32 0xafc05380390a01 0x1b8e0fa86e28a03 0x1842445c69b0d69) (w 0x10ac089451d8a3a 0x20bc53d82e28227 0x176a171c65914a6 0x16a453f45db9056)) (q (w 0x139c35c83f7080a 0x1bd434d869d0276 0x3ec0fa81630bea 0x100a2d4c98b09ce) (w 0x139c29044038d2e 0x20ae0c285568deb 0x2942d4849b16c5 0x6960d281c28b53))) (q (q (w 0x21d20e1c5a90de9 0x22122d4c5b912aa 0x35943bc41c38386 0x16be2d785bf1a66) (w 0x106439f832f0f59 0x16bc5e3861300e6 0x17b41d387c70f76 0x16be43e837280e7)) (q (w 0x16fe0b68c1d1269 0x16fc57d864315b5 0x24e20b6c6ab02da 0x27040b6898b0582) (w 0xbb4583416d910a 0x139c5a2898b0be6 0x5b64e0816d110a 0x22a2054c0a91109)))) (q (q (q (w 0x23022dfce0b093a 0x2ecc32885bf093a 0x19141ff45bf8506 0xe2434f845d101e) (w 0x2d04176882b160e 0x19f45278831011e 0x280c0c2858d0b72 0x196427385bf1272)) (q (w 0x22140b680a90906 0x21bc32843ff968a 0x281c0c28bb31ae2 0x120c1ff8947143a) (w 0x221405484e7168a 0x5b432c82830dee 0x20ca054c8851652 0x163441543ff814a))) (q (q (w 0x8b61168bdc8b7f 0x28fc37ac2b712b9 0xffc2738baf0906 0x262c0b688850152) (w 0x2a4371898a8153 0x1a7409d40a9910a 0xc440548adb0d36 0x23fa054c88509ce)) (q (w 0x29da1ffc957006e 0x1e7a054c1c30152 0x38b407541c389e6 0x80c0ff44e781d2) (w 0x23345d9890283ff 0x13ce4888905114a 0x2227cc4f91ac9 0x74c35a47ad8fc6)))))))) (q (q (q (q (q (q (q (w 0xe341c886328fc7 0xb2c14b438d8a7a 0x5a40fa83708c67 0x1f2c5a2482b857e) (w 0x28e433b8b0290df 0x21f63dd871a8cef 0x28c2446c34d05bd 0x5740f548918b56)) (q (w 0x89611280d89127 0x1dd20b7c16f0311 0x626142802f064a 0x3682125c24b1689) (w 0x197c197879b0f4e 0x225625e86ac8f37 0x2d120d5c1ab07cd 0x12d46c943e187c2))) (q (q (w 0x225e22d84590712 0x14e244cc82f1be1 0x11141ba489b82ce 0x10a438f489d82d2) (w 0x16f4309471f888a 0x227e27188da8b7b 0x71c27548a18012 0x166c34144eb8622)) (q (w 0x111c19480c2914f 0xb0457886dd09d6 0xca64d886b08187 0x16a2457c4850db9) (w 0x5f42cb8229083a 0x22be4578a0a8b53 0x65c1c787690231 0x1f42428428871f)))) (q (q (q (w 0x28841d2838f145e 0x2e4457840b09b6 0x1aec50580d11222 0x36144b4407d93ae) (w 0x198c6dc407d80fa 0x199c26980ca871f 0x389c60486db0512 0x2cac17883328817)) (q (w 0x198c2c8853d017e 0x134e2da81971bd2 0x8c44c886e71d15 0x37e433f48af8436) (w 0xe9c40f8c77116f 0x295c0c487c70eda 0x22bc629818302ea 0x29e474284d31272))) (q (q (w 0x15a41be873b017e 0x389c2c8853d0cc6 0x16d40cb8a7b1bd2 0x193a269c0b9016e) (w 0x9641308b070d4a 0x389c53c84d31806 0x134e0cb8a7b1bd2 0x8c43ba818318a5)) (q (w 0xcec106899100ce 0x300c1308263160e 0x29e405c84d30626 0x29ec2b4837d0e76) (w 0x164429e8663032e 0x4a416842638b6a 0x2d6436c86d10fc2 0x9841898b070d4a))))) (q (q (q (q (w 0xa34746893904b2 0x29e43318263102e 0x179c0cb8de91c4e 0x36a094ca7b07ba) (w 0x267c3a7808f0f6a 0x19e43b88c571a4a 0xccc62981bd0306 0x3a3449c8261160e)) (q (w 0x2e42248817051a 0x29e40948a0d050e 0xdf439d8de9017e 0x198c0cb8a7b0ad2) (w 0x4a62da85910a7a 0xcec205827d1321 0x199c6658261160e 0x14f453c86990db6))) (q (q (w 0x18342a485130b22 0x179c0cb8de91c4e 0x4a20c1ca7b07ba 0x2e40c18a0b070e) (w 0x8842f786128253 0xbc2da8cc70eea 0x60e0cb8591064a 0x2c1c2b882231321)) (q (w 0x24fc06a87290646 0x1cec6c681bd101a 0x14f433185910442 0x4a43b481970f56) (w 0xc4c74540d58172 0x1bcc60f818f127e 0x86c4c880d3074e 0x2ff40e481bb0066)))) (q (q (q (w 0x1dd469287bb02ea 0x282c06a877b0e36 0x206c01783250306 0x4a43b487830ff6) (w 0x26ac05b801b032e 0x6ea06ac5910172 0xc943ba817501ae 0x164405c89ab005e)) (q (w 0x389c002899081af 0x15d2094c67b0cd6 0x144ca41758852 0x1b7433f41839446) (w 0x72661689ca831f 0xf52111c56f1405 0x10a444d42598ade 0x9f632a8c3484c7))) (q (q (w 0x191c1fc85dd1411 0x19ec1b042878c86 0xc8e2ea8b4485a3 0x97c1b743258c5a) (w 0xcee2dc89708667 0x8da205c2291ac1 0x16b43088613083e 0x1cc3e387bb0f02)) (q (w 0x360439d84f9074e 0x20dc53d8ac70e86 0x14f42f6865f105e 0x29ec1ee83d480e7) (w 0x162432c867d105e 0x273c0118a028893 0x34ea011c49f0916 0x2652258c4b1001a)))))) (q (q (q (q (q (w 0x14f450e8a230046 0x134e53d88988047 0x1f4a289c58907ba 0x1c0401186bf09ee) (w 0x280c31b8ac7143a 0x65c4338aa30172 0x20bc53c858914f6 0x12744ca86591b7a)) (q (w 0x151405c84b106b6 0x219c5238aa30ad6 0x29e453d87731d0a 0x223c6de882f1076) (w 0x162432c85131366 0xe9a011cb63032e 0x88438d87bb093e 0x223c05c80b70962))) (q (q (w 0x2a8c2b5802f0a8a 0x3a142b2886707ba 0x20ec53c8a7b0ee6 0x196401184f5105e) (w 0x8e5b181970b12 0xbe39188371be1 0x19f21adca791131 0x15bc01144b1905e)) (q (w 0x2b4471583988047 0xa922a4c4410ce2 0xdbc2778153026e 0x1b8410882bf06e2) (w 0x1cc443c42118d32 0x18641d3841f0f8e 0x107438442a59ac6 0x8cc39f87c7074e)))) (q (q (q (w 0xa962c482a503f2 0x280c5108bb311c9 0x12e42b4c56f13ea 0x13042b444b9896e) (w 0xdf425c87930986 0x280a1bec3a70f82 0x13dc3e981c98392 0x20bc53c837d0a4a)) (q (w 0x219c1ee8df10a86 0x120c2c4848f0046 0x29ec258437d8932 0x4e432c837d0973) (w 0x1cfc2c4822f00da 0x1f1c18d801f0632 0x4e624c8483074e 0x162432c8e970fe1))) (q (q (w 0xd6e2c4835a8637 0xc6c41d87730271 0x4e62c486590cfa 0x15aa18dc72f0e35) (w 0x162432c81390972 0x134c5234139832e 0x16241ad813906fb 0xd6c2c4837c8273)) (q (w 0x263415f84e686fb 0x221422080a71c56 0x134e2c488988987 0x12641ee848f0391) (w 0x7262698a7b0906 0x2b44273c6711811 0x49415289f88a87 0x2d840bc8b4515b2))))) (q (q (q (q (w 0x123c2a1893d13fe 0x45c05983a3003e 0x20ec3b9878d06fa 0x2246f888370e86) (w 0xe9c3e3874b0182 0x8c06884990ad6 0x162455184830c7e 0x1f4c27b86bf032e)) (q (w 0x1964563835b0392 0x134c53d88670c6e 0x263c5c4899e8113 0x6c42618088824b) (w 0x1afc09284990046 0x18dc56387d309ee 0x2a8c05981c910ce 0x29ec2b583a306b6))) (q (q (w 0x19642c4819709a6 0x288a044c48f0272 0x1afc04489f51712 0x2cc0e487d309ee) (w 0x15ac55186370746 0x29ec563886707ba 0x162432c835b09a6 0x1aa044c48f032e)) (q (w 0x4960c0800b8016 0x174c2ec886f1405 0x296c15341398b56 0x72604486e51816) (w 0x2d142d587cb19a1 0x7263f281c90bb2 0x14c40a681550a2d 0x1b943fc80a71086)))) (q (q (q (w 0xafc32e414d8852 0x2c044ca853b0a72 0x273c214814d00ae 0x3445018943090e) (w 0x24ea02bc6bb0dca 0x15a0a6c93f090e 0x15e04480230ade 0x4e609c8a3112f5)) (q (w 0x196402b84b907b9 0xa9a02bc1c90b12 0x8c37281750ff2 0xf744ca41558112) (w 0x19f2152c7410ade 0x19640aa82a5106e 0x213a0aac7e50b12 0x273a152c19706b6))) (q (q (w 0xf7411184870ade 0x272225cc7950e82 0x25cc34f85f508fa 0x395c09c8487131a) (w 0x15c15281550972 0x2240cb86e50392 0x2c60f4057965e 0x20343c687290ee6)) (q (w 0x2e0cb83dd0302 0xc9202bc0570011 0x6ec0de81790436 0x272421483c90052) (w 0x65c243808908fa 0x1afc62c41398b12 0x219c2b5863708d6 0x37c44178a7b158e))))))) (q (q (q (q (q (q (w 0x196438086e90022 0x55604481970b12 0x55409c847d13e9 0x205c234856a8273) (w 0x4e43b48a7914f6 0x34423e88830016 0x16240cb84870046 0x112209ccb2f0cb2)) (q (w 0x55604484291d0e 0x34443d800b0359 0x121c0aa80230b12 0x2d12005c139165e) (w 0x280a005c00b060e 0xc1c53d83dd08a6 0x12c402b83a50016 0x2d12005c5890cb2))) (q (q (w 0x55615f8139902a 0x82c0e0417982d2 0x1c7c4428375014e 0x1f2460489cf08fa) (w 0x29ec5a0882f1a26 0x1c042c48487100e 0x5a415f8815168a 0x218a0d6c0890046)) (q (w 0x14e42328517025e 0x2a8a0e4c7010852 0x12a40e4420b88d2 0x273c21481750a72) (w 0x121c15f81ad07ba 0x8c0b480570fca 0x2c49c80890e02 0x7262898a1c835b)))) (q (q (q (w 0x11f44fc41ad835a 0x8c4a382bf1596 0x1340518e3c854b 0x324c01c83fb01c6) (w 0xf241e184a9104e 0x10a40ba8b290a72 0x5a415f88150e02 0x11f45658884809b)) (q (w 0xc9601182bf0fca 0x10a4743847d1279 0x6b41528325029a 0x1f9400583a50112) (w 0x1f9459482a6829b 0xa962438a76835b 0x39a0d6c7e5035a 0x14ec28581031dbe))) (q (q (w 0xb7c0ea816704c6 0x1a945a280b316b2 0x1ba41808aa304d6 0xbac7228a7b12fe) (w 0x273c4ca882f0852 0x144c6f883131286 0x6b40e4835b06fa 0x2c3f28487029a)) (q (w 0x65c2c4828300ae 0x21e2005c0890046 0x6f403683b50636 0x7c18c82310c32) (w 0x2a8c08b898b00af 0x20bc53d856b06b6 0x20ec3b988370e86 0x2c1be865909ea))))) (q (q (q (q (w 0x16240cb802301a2 0x15ac1ad820a8207 0x2c27a882f14f6 0x53632c8589032e) (w 0x27c447084dd0d8d 0x40c580170612 0x1d243b0814d0182 0x83c1108b450e36)) (q (w 0x6f410d82290466 0x151431f85130376 0x45c02b801f10ce 0x29ec2b5835b1546) (w 0x1dcc41b8743105e 0xdf432c84f51076 0x16240cb80d10016 0x8c044810302d2))) (q (q (w 0x15e1198ea48003 0xed4210892d10f1 0x15c30986190b76 0x1f1c23483a68207) (w 0x1dcc08182210e7e 0x8c06880891076 0x1d0c02b856b003e 0x29ec5518117106e)) (q (w 0x162432c84f5105e 0xedc1be835b032e 0x20bc53d856b0002 0x65c2c4865909ea) (w 0x11ac21e40018016 0xb8c5298011105e 0x111415f8a351296 0x16241b9836d03ea)))) (q (q (q (w 0x86c1be8313032e 0x4289800b0446 0x262c011808902d2 0x4600580018462) (w 0x37c2017c589005d 0x24b44ef41038b12 0x15c30c83b510f2 0x20dc53d87430ad6)) (q (w 0x19640088103105e 0x8c06881970b12 0x46017800b0112 0x65c00880010379) (w 0x6005802f0b12 0x3022005c2bf0829 0x1afc3e140118a0e 0x1f4c31b84f70a0e))) (q (q (w 0x20bc53d8ac710ce 0x19641ad85131be2 0x604480010b12 0x3022011c3151775) (w 0x20bc53c81971cae 0x15e1ec8372805f 0x111436a850b199e 0x262a044ccf102d2)) (q (w 0x40e4178a79068e 0x111400582f51689 0xbc044810302d2 0x300c18980010bce) (w 0x2e417826114f2 0x1f7445180b911c1 0x1b54283850b07b2 0xd541404089888a)))))) (q (q (q (q (q (w 0x22416a88d7126a 0xbc417a8b45149a 0x6c433d82f70016 0x395c1a380010bce) (w 0x300c1898197051a 0xa0c417826114f2 0x141c238400b8cb2 0x263c4c884410ce2)) (q (w 0x45c17b8088822f 0xbd45a280b30172 0xc4c1a385e716c6 0x98453c828d1806) (w 0x4604882f032e 0x20bc53c81971cae 0x2532044c00b0cb2 0xbdc477834905e2))) (q (q (w 0x102011ce570046 0x117c07383c100fe 0x10626e80a50a76 0x5a402087cd11a1) (w 0xd92020c445110a 0x24d44c788d70146 0x2cc0d882f10082 0x9844178a79051a)) (q (w 0x2c044802305ee 0x29e40cb8c03068e 0x2e1308659105e 0x8e58284451339) (w 0x300c189882b1271 0x1064178a7904c2 0xafc44e821b1ae5 0x16240b480411296)))) (q (q (q (w 0xa34059883b0ee6 0xc4c0cb800b0cb2 0x9844178a791806 0x15e02b8b448083) (w 0x10436a82ed0a16 0x262c0b483130046 0x395c1308c030016 0x20bc53c8347032e)) (q (w 0x395c60480010bce 0x1060cb882f14f2 0x196414681d916c5 0x8c36a850704c2) (w 0x2c0208c091cae 0x395c1a380010bce 0x29e46018313032e 0x1274005c261105e))) (q (q (w 0xbdc004402396c6 0x40c10889388083 0x300c18982ef0082 0x2c130882f14f2) (w 0x27c2020c02f0046 0x1b842cc88e106a2 0xbc4505407f8d32 0xbc44a14089927e)) (q (w 0x15241c7853d1442 0xa3405980a50882 0x65c417826114f2 0xbc449e40a38ce2) (w 0xd2404480a313fa 0x29c6238af88113 0x110456888d1057e 0x237447082f10ce2))))) (q (q (q (q (w 0x1fc04488ed11be 0x179c24784990906 0x2cc60183130002 0x20bc1308a79051a) (w 0x40c32c8589032e 0x2c011802f0082 0x2e2c486590cfa 0x8e5058d131405)) (q (w 0x1492017c6930f9d 0x10620f861900de 0x2d12037c2b712a1 0x49460f407f83d6) (w 0x20ec3b9878d032e 0x5844178a791802 0x80c3fa408984b6 0x176c2c040a38402))) (q (q (w 0x283400289910de6 0x54c25741039412 0x1a1a031c2c900c6 0x49616681178dba) (w 0xfba0a6c2531689 0x103c29c4153842e 0x6b618987dc8317 0x2d120dec2491689)) (q (w 0x17345a241c9848e 0x7660f98b4483ab 0x2d120f5c5df1689 0x90c5a240498092) (w 0x80e0ed85e283e7 0x2d12105c1db0bc9 0x76c027420f8ba2 0x84611d8b44809f)))) (q (q (q (w 0x2d12110c24d1689 0x7a45a241e583ca 0x11e0238b4483d3 0x2d12111cc691689) (w 0x5745a241d783ae 0x5e00b8b4482bb 0x2d12119c2771689 0xf645a2423b9702)) (q (w 0x91e4228b448487 0x2d12124cd151689 0x76c1e8424d98be 0x98e2e78b4484a7) (w 0x2d1213bc32b1689 0x38a45a240218042 0x47e08f8b44851b 0x2d12153c6051689))) (q (q (w 0xcdc5a242d58ab2 0x9560ed825485c7 0x2d1209fc13f1689 0xc845a243158fb2) (w 0xc6e3f78b448633 0x5b2190c1db0cd1 0x76c054416d83b6 0x76e0ed83ea8153)) (q (w 0x2d12192c8931689 0x19ec3ab432b9a32 0x3da19bcc090dba 0xd1e4c580f78cf6) (w 0x19ec1b082c11315 0x19ec1484351866e 0xd4419b88a68523 0xd8617b8b0686b7))))))))) (q (q (q (q (q (q (q (q (w 0x262a146c69b0519 0xcdc1a8829106b6 0xa4435d885c8523 0xcde034898a8523) (w 0x2d8a0ccc1991415 0x1d144514351804e 0x664464435b91ba 0x36dc326844e8333)) (q (w 0x2d8a061c3290186 0xb043798aeb043e 0xca406189b10522 0xa5a10fc8850187) (w 0xb1c33d8297800a 0x87c0348b631316 0xa5c4c5421f9316 0xb0414042978cf6))) (q (q (w 0x124471b4329843e 0xca40618291015a 0x1bcc4eb429181a2 0xbdc46d4365931a) (w 0xca43798cbf0012 0xa4670782970522 0xb0419483550159 0xa5e0618291058e)) (q (w 0xa4414b82c707c9 0x87a061c0c30652 0x87c2cd80c3152a 0x27040538e408187) (w 0x116c720421f8186 0xe1c1c189c1043e 0xafc6ce421f8186 0x11546bd42919316)))) (q (q (q (w 0x37c5358b60852f 0x7c0c081fa81bf 0x2c8a0fdc09917b2 0x122446043298596) (w 0x12445b143559406 0x10fc3bc437d910a 0xede0618938876b 0x262a1e8cb851811)) (q (w 0x19ec1e880050aaa 0x19ec5c286c287a3 0x3de5c280f687b3 0x262a1f2c2f1076d) (w 0x2d8a07bc0f7170e 0x5ac2d343eb87a2 0x2e143ef43ef80e2 0xb421fdc6ed07a2))) (q (q (w 0xc1c49c42d18dda 0x298c1608199081f 0xb2c26d83a507f6 0xf4462682d11316) (w 0xf3a168c6ed01ee 0x1bb407b867b0596 0x244c0cb8224879f 0x262c0c1800512d6)) (q (w 0xc1c49c82af0582 0xf3c07b8b850cf6 0x1bb426d418385a2 0xfaa0c1c183044b) (w 0x5b41ad42af8912 0x273c4ab830503f6 0xd641f5867b055e 0x66416882c11272))))) (q (q (q (q (w 0xad4112818308c2 0xfac20683d101ee 0x26406f416d879e 0x23fc48282ab110a) (w 0x1bb41e8890911ea 0x24e464782b507d6 0xf3c16880f70582 0x9d206fc16d044a)) (q (w 0xf446d788850132 0x96c1cc82b507d6 0x60e07b82c11272 0x3864506860903cd) (w 0x1e145a081830046 0xcc3b4876b14f2 0xf445c2825b032e 0x323c0b083eb0dda))) (q (q (w 0xb4407b82c11272 0x37c0b68225079e 0x25741558dd88047 0xfac37683d10046) (w 0x8e0b680f7056a 0x272c0fd8daf1109 0x37c01189cf12ae 0xfac1e8839902da)) (q (w 0xb0449c82b505a2 0xe92011c22501ee 0x8c019c3fb189a 0x1b0c1e786ed044a) (w 0x1d8a011cb850cf6 0xc24651835b035a 0x24e41f583550302 0xaac0cc824b0186)))) (q (q (q (w 0x89401182a70dda 0xf4407b83d9056a 0xd6c21b84fa81bf 0x96c05c830908a2) (w 0x27644ab89cb0d16 0xfac5c280df139e 0xaac0cc80c31272 0x89401182a70dda)) (q (w 0xf4407b83d9056a 0x136a06fc3cf1646 0x1bb424a895703f6 0x37c44280f7056a) (w 0xfac061893907b2 0x3dc24a89ce81ef 0x3de1f580df110a 0x37c442849507d5))) (q (q (w 0x37e1e780f711fe 0x8e06f80231455 0x1bb401183cf0065 0x6ba011c485044a) (w 0x8c5b140338dfa 0x8e1ec83d10066 0xce59182bd04f1 0x1a1206fc1810715)) (q (w 0x23fa07bc3f9059a 0x8c4e0416d8b1e 0x6660f983188307 0x9d46e48dd30d59) (w 0x6b63c28b41151a 0x59a0d7c6dd09b5 0x8441b741e7842e 0xacc1f084ef067a)))))) (q (q (q (q (q (w 0x5d2155cb63044b 0x1e943c342af8e02 0x228435a42d1861a 0x7cc5f443198d56) (w 0xd562208546867b 0x14021adc6df14b5 0xfbc431438b80ba 0xb2430343998e02)) (q (w 0x1c043f6832a879f 0x7dc0fc87f487a3 0x1af2051c0a30c26 0x2cc1e741f7865e) (w 0xc4c03883671016 0xb2457e88f283f3 0x1d1c4c2436786b2 0x6821e7c8c91416))) (q (q (w 0x33fc2d98cc7022a 0x20c43b98b410232 0x4562dc817d1076 0x236a08cc6dd1349) (w 0xb0411a41a18692 0x58e0b188da8693 0x236a1ecce271839 0x2a446d43eb89ba)) (q (w 0x662054c2f9060a 0x3a5422f41998596 0xe241f7c4b5098a 0xfbc6ef86ac87f7) (w 0xfbe2da868b0712 0x207c35f851d0d59 0x1fec3ff8ac7108e 0x14f42bc83ef0a9e)))) (q (q (q (w 0x17b432d868b0b6a 0xf3417383d487df 0xc2446d80a5070e 0x2cba173c0c31272) (w 0xfbc589440d8046 0x8c28c82cd1812 0x8c59782e70d56 0x2cb44c742e7910a)) (q (w 0xb9c604867b000a 0x26342408128882b 0x210221bc67b000a 0x4a421b867701ba) (w 0x16140cb867f0c8a 0xb344a8899511f2 0x19ec00283ef0d0e 0x2e946cb8c090d16))) (q (q (w 0xb9c20a8b2f09b6 0x1af206ec1250046 0x4a60ff811b8236 0x2c3c00480dd068d) (w 0x19ec002898b059a 0x7cc1bb40dd9812 0x14166898a85cf 0x325c07443ef8cf6)) (q (w 0x307c047841581de 0x10f65d088da886f 0x30241f78117068d 0x8c28c84da822f) (w 0x1df207bc11701ee 0x184c27e81ff083e 0x2fc6368b35178e 0x15e42f68e1117c2))))) (q (q (q (q (w 0x1ffc3a180f70a7a 0x211c4248a7b158e 0x1a2c2da88951082 0x24e40b081170012) (w 0x302433d80050186 0x1f0207bc25901ba 0xe341d384751b16 0x14f432d8a7b1b02)) (q (w 0x206c36241178af2 0x153c0c38177022e 0x2d2c7088deb1e4a 0x45e2f685790a7a) (w 0x2f1c1d3841f10f9 0x207c6c081ff0b06 0x196c3fd87ff14f6 0x45a0bbc5790a7a))) (q (q (w 0x1b0468b81771796 0x17b432d86bf09fa 0xc9c596806e822f 0x13a408b8891160e) (w 0x345c33d8005088e 0x1be2f6865b0d82 0x13a40378b2d10e1 0x1be33d8005088e)) (q (w 0x1d6416783dd11f1 0x45e3358b2d0d0e 0x25741ee85fb1209 0x13a408b8991044a) (w 0x1d047088479088e 0x1bc42888551682 0xedc2f6867b000a 0x1f0423c83a680df)))) (q (q (q (w 0x36042b281778f26 0x3a043fd841914f6 0x196c0c28e111686 0x5da0c3c5ed0af2) (w 0x36042b28bc70832 0x1fec3ff8a7b103e 0x15e432d8deb1d02 0x40c48241778bda)) (q (w 0x6042f6811708f2 0x1a54274889102ee 0x2c1c06189390d26 0x111c07b806f0d2e) (w 0x302433d800501ba 0x147c1b5410384b2 0x1dfc11b805300aa 0x184c1c8841f0f26))) (q (q (w 0x214c792854f178e 0x29ec4048b411036 0x5dc0c08103100e 0x24e42748891030e) (w 0x1a5c34a8b070186 0x19ec002806f0d26 0x196c07b80dd088e 0x17b412c85790a7a)) (q (w 0xb3416a40539812 0x262c1cb8b2c80ab 0x3dc029867b000a 0x262a029c4db1812) (w 0x1407b80530de6 0x8c5978c090cf6 0x111c439898a80a7 0x3de1cb84da81bb))))))) (q (q (q (q (q (q (w 0x14a081cdbb00a5 0x2df41e141179bf6 0x61e220866e82ef 0x22920ffc1cf075d) (w 0x8de47f849f0262 0x1e4c07885a105b1 0x98428187e70ea2 0x966002899a81e3)) (q (w 0x333216ccb2b1221 0xe3c3b4434782c2 0xb6616c896886d7 0xe360b0865f1261) (w 0x116a1cbc1f50e1d 0x123c1f7c885177a 0x5a21fc3830c9a 0xe0c1f742e385c6))) (q (q (w 0x11cc07083c687df 0x29dc23c86850fca 0x191c1c18385091a 0x193421f89c107de) (w 0x191c45b805281c3 0x141c70943c781c2 0x27041c2847d0fca 0x193427d8885078e)) (q (w 0xe5c0f043ef81c2 0xe5e07d80091142 0xc1c1ac810505c5 0x193427d88851742) (w 0x3841cb826b1272 0xf1c4e083ef1812 0xfbc60483971836 0x386135893901c2)))) (q (q (q (w 0xe1423e87550fc9 0xa4449c42e3870e 0x1b942e586b28523 0x124c44243978d32) (w 0x1bfc1f7ca77078f 0x1f9221fc6990dca 0xa9621f8507054a 0xe1c23e860b1109)) (q (w 0x10fe28385050fca 0x221423e814705c5 0x1b94152843f0dfe 0xd7a0a3c3970d32) (w 0xd4459182a5870a 0x51e0a38182872f 0x51c1ad82e31109 0xb8e34c80231382))) (q (q (w 0x221417186710471 0x270434c814706b6 0x11f44e041478046 0x2c8a171c8850fca) (w 0x65c74f435b806e 0x2c8c0148bad02fa 0xd7c1e28ca30a7a 0x29dc60c87270852)) (q (w 0x221423e84930fca 0x33445d585ab00ea 0xe0c1c283870c1a 0x10521e2c0250bae) (w 0x1fe427186e50162 0x2c6012827902d2 0x1aca20ac49716c5 0xf1437280b10c96))))) (q (q (q (q (w 0x1d40ba83ee8163 0x1c0c37280b1004a 0x1fe44424025878a 0xc1445086b88163) (w 0x5d61e286e50d56 0x17402d80651935 0x7645b1804b00f2 0x2c41d08385092e)) (q (w 0xa9c12584e309be 0xf140ba823b0ade 0x1acc0568aa68097 0x138c3fc8939057e) (w 0x9402586b90dca 0x8c4e086e5078a 0x12e12886fa804b 0x356202ec16914b1))) (q (q (w 0x124c4ab40658dca 0x960328024815b 0x15ec668804b14ed 0x94372860d0b0e) (w 0x2c60a283d480cb 0x94372804b0ade 0x1f9423f8b6282eb 0x164c53b872706be)) (q (w 0x33444428383070a 0x94306806502ea 0x18340a28cd080cb 0x18b4212813a828b) (w 0x942b68889028a 0x1b9403287f904a2 0x334402589ce80cb 0x15bc03285870af6)))) (q (q (q (w 0x12e01286e50c1a 0x1962bd85891211 0xf5402580c90049 0x78401189c10ade) (w 0x3022012c1471812 0x71c012404b83c2 0x3264398884804b 0x1f5a09dc3270e8d)) (q (w 0x1fb413b4145892e 0x108c02c41478f66 0x127c53b40598a62 0xa9e184893882eb) (w 0x236a1afc2b10899 0x137405e43a189aa 0xf1601289d6817b 0x132212c4d711b5))) (q (q (w 0x165c50f404d870a 0x10fe72f802313aa 0xf2407683a9019d 0xe602d842b0072) (w 0x218a02dc7010f89 0xaa438083e30ece 0x23042c888c4819f 0xf8e247802481db)) (q (w 0x172224c64b1885 0x6ea226c2510e02 0x3a1a228c019003a 0x3022229c429070a) (w 0xfb42ab44558dd2 0x1ecc44643e987d2 0x18410685f087db 0x83607083ed0446)))))) (q (q (q (q (q (w 0x6c00e881710d1 0x7d434e86b48447 0xa7c04082a087db 0x3022040c2a904d2) (w 0x39040dc429f8dbe 0x2c1c34f82891382 0xb9417d88db1d8a 0xe1c6aa89c08373)) (q (w 0x3840dc84e31c82 0xbec46d8ec5160e 0x29410640e185ca 0x1a7c17e80e10352) (w 0xb9417d88db160e 0xd640258ec505f2 0x2312025c3511d8a 0x3022052c8c70046))) (q (q (w 0x60c51640e18a0a 0xc6018822e8353 0x2cba0dcc0cb05c5 0xb341ec420d804a) (w 0xa861678dfa8513 0xb3e49882f912a1 0xb9648882eb11ed 0xa8a17cca9100a5)) (q (w 0x167c21f407980f2 0xbee06189c08547 0xa7218fc649063d 0x133c1f6429d8566) (w 0x14e150805287b3 0x1042150c2510df1 0x1a2c36043ed8caa 0x10fe12588348823)))) (q (q (q (w 0x102a232c5b90b7d 0x164419d440b8b22 0x7ee24a81fa8677 0x66a1bdc37b0f51) (w 0x124406f419b8452 0x1ae0c0806a81bf 0x30220d6c1810359 0x1a8460444698ce6)) (q (w 0x11c63518c0888d7 0x3022231c4631811 0x1bac60444818dce 0xd2e1a58c088913) (w 0x3022257c6cd1811 0x180460443ad875a 0xd061a08c088963 0x3022233c4671811))) (q (q (w 0x143460444b98a22 0xd0e1a18c088987 0x30221a2c3451811 0xd34604434f869e) (w 0x11162228c08869b 0x3022262c50b1811 0x1b4460444d38daa 0x135e3698c0889ab)) (q (w 0x145a26ec6cf1811 0x1aec1ce44e38d76 0x104e35d8412873b 0x1bba1abc6bb06ad) (w 0x1aec37844fb8d76 0x40608088da8a03 0x236a079c0f311b5 0x12446d44e589ca))))) (q (q (q (q (w 0x57e0af88da8093 0x236a023c04711b5 0x54446d414f829e 0x42608488da82a3) (w 0x236a085c10b11b5 0x3ec0274107820e 0x13c607d84f0809f 0x135207dc0fb09d9)) (q (w 0x54403044ed8962 0x135a0a8c5350106 0x21a0a9c4dd02a6 0x13a426d4505808e) (w 0x141e2f384d289d3 0x11cc096c12d0825 0x31b408d8b348827 0x29ec56387430e76))) (q (q (w 0x46e2f688411092 0x1ab42bc85230c21 0xfac22f44738b6a 0x2eba285ce9508bf) (w 0x79416e450d9d2a 0x11c08545118216 0x14662f9898a8a2f 0x9401184991381)) (q (w 0x126453b451d94ee 0xb240ad83768a3f 0x3d607a8bf88a4b 0x1c1a298c2510a49) (w 0x564096c355025a 0x9437b81831abe 0x8c5aa451d8a3a 0x24e228ec51d004a)))) (q (q (q (w 0x20622a1cb0705da 0x14742a2c3ad08c6 0x1556011854a8a93 0x3a642aa4557857e) (w 0xd0426b45558aae 0x12c4269455988d2 0x15ae064898a8ad3 0xf44f582971021)) (q (w 0x10a43808af6852f 0x86605382188adb 0x15c61a2834300c1 0x82a2bac16306ed) (w 0x1fb409c420b8ade 0x244400089688adf 0x246fe898a8b03 0x16022c1c179004a))) (q (q (w 0x962032c065135a 0x1344258806510c6 0x179c0128023042e 0x9662b786b080cb) (w 0xc8c2d584b500ca 0x85412c40658b06 0x18842c18065038a 0x12a44138a7680cb)) (q (w 0x7160b384930a72 0x187444280c90962 0xc8c358861f0c42 0x1943588a891316) (w 0x8c03280cf1382 0x10042d280250416 0x187426881c480cb 0x2c8a067c61f0c42)))))))) (q (q (q (q (q (q (q (w 0x179c0678ca30002 0x19435882c3055a 0x33e01189c1110a 0x71605383870cdd) (w 0x22067c6b1019e 0x1cdc0ba420b804a 0x2c8c1c180010a96 0xafc65189c116c6)) (q (w 0x19406782a9057a 0x19601185e70c3e 0x71401186390a95 0xe140ff8387070a) (w 0x1c2c01f40cf80ca 0x10a414d85390792 0x94a01fc4cd0e02 0x15d41248ca91102))) (q (q (w 0x100401286230a5e 0x14e20ffc701019e 0x162c0718863025e 0x1c0403281ff0c56) (w 0x7fe22b8818825f 0x321210ac46309a9 0x7fc2ab424999d2 0x152a097c065025e)) (q (w 0x94011854d009a 0x32a42aa404d80ca 0x92c026871304a6 0x100401284290c56) (w 0x4bc067870100ca 0x1d4c1d2803e809b 0x18ac12080e30fda 0x1342b684290e02)))) (q (q (q (w 0x15a43f6403f80ca 0x24e2026c7010a56 0x25641eb406585f6 0x139c55540cf84d6) (w 0x121c3f2412f8022 0x60c1c28a77025e 0x7fe0be87ea825f 0x94e00884e709b9)) (q (w 0x29dc0c1812f078d 0x96662b8972825f 0xa6e21483850e21 0xd0c026412f825e) (w 0x1314071404d8fda 0xa6c53b42a989a6 0xa6e0c188850926 0xa6c1f5803f054d))) (q (q (w 0x2f6c1cb88f8807f 0x6c41cb432388a6 0x2afc3e483231316 0x16ac34586ad108e) (w 0x4bc0c184b5007e 0x17245bb403f8536 0x1f2401f829b0162 0x1a2c3568847157e)) (q (w 0x71c09785ab096a 0x94004803f8306 0x189429686268163 0x138c257412f8162) (w 0x2c429c86290952 0xc8e058862c8537 0x9fa1cbc39f0219 0x4b21cfc3d307d6))))) (q (q (q (q (w 0x221e3c5770ffa 0x163459740038006 0xf5e28a86508793 0x1482229c1e10011) (w 0xe5c28544af9d2a 0x58c253810c872f 0x7e41b644a787d6 0xce428044cd82d2)) (q (w 0x205c4c2818d05aa 0x56c05982ef060a 0xf40e080ef01d6 0x2d8404782c90cf6) (w 0x133201ec03712d2 0x26140f982d50932 0x25a416482ef060a 0x1e3401e89d7006e))) (q (q (w 0x19f44178a791076 0x330414540eb82c2 0x23c12d82c90626 0x1e3401b896916c2) (w 0x19f44178a791076 0xfac4fe41c182c2 0x2614079875d0212 0xbb42568a2f0a02)) (q (w 0x91c1b68371105a 0x275c075815b0382 0x25a45b0808f007a 0x29e433d80370592) (w 0x2d0441d878d105e 0xf60b0867d1062 0x9b40d1857d1c2d 0x7063d982de81d7)))) (q (q (q (w 0xf7c08a881f0815 0x163c4ea411587fa 0xce632b8b2f143e 0x135a266c64b0d69) (w 0xbd44a744d18022 0x1314062452d92d2 0xd0423484d4818b 0xb8607982e08a5f)) (q (w 0x706301834d0381 0xb86301834f05c1 0x42a2a5cd0f0d65 0x3ea2aaca7f0ab6) (w 0x1ad43598e5903b6 0x155e127857083b7 0x1fb22b4c16b1ab5 0x8461b783710422))) (q (q (w 0xcca2b7c15f00c1 0xf840a7815f0486 0xd0423480808667 0x17fc07980608103) (w 0x31e2b980c68afb 0x12627280490219 0x118a272c26b0381 0x134c16f84d70266)) (q (w 0x41d645818c06 0xfc31443ad8bce 0xa6c29d403f94fe 0x41c2128c068537) (w 0x3960ad810d01ca 0x10961f087670421 0xdca2c1c89f0d71 0x8a40b945858ae2)))))) (q (q (q (q (q (w 0x161e4ac84d482e7 0x15ce1898bc50ae5 0xdcc2c4c4c50485 0x162e713895909ae) (w 0x34b22cbc3eb095d 0x145c213842b062e 0x3a541cb431787d6 0x3cc288439787d6)) (q (w 0x14ce2ad8532884f 0x16660f982b106d9 0xdc42cdc3450485 0xb342d0c3770b3f) (w 0x1fa2d3c48102b6 0x1843d982dd0202 0x794275810a80ff 0xdb412180f305ba))) (q (q (w 0x13ac086410182b6 0x53c03f410b808e 0xe8407c407f82be 0xcca083c10d020e) (w 0x15c426a41e5856a 0x16b64ac82de89d7 0x58c222895906e1 0x63e713818e8b77)) (q (w 0x11242ac80110199 0x55c3f681a316a2 0xd0422282b1006e 0x68e36e85c6819b) (w 0x1fb214bc297055d 0xdc19a859901d6 0xd3427640eb8562 0xd3c03042af8c06)))) (q (q (q (w 0x179c129434d842e 0x1126025898a869f 0xf54151816d165d 0x45e163811682db) (w 0x112449c82c79382 0x1a3c34882d089db 0x364c35684390722 0x2132168ca8d1682)) (q (w 0x39e29a80e70022 0x1822dfc04b0339 0x9622e3c4e505c2 0x16fc21a849305d6) (w 0x1726025893884b3 0x10d462b45cb9316 0x17e46e0822e8b9b 0x1e4c3ea88130842))) (q (q (w 0xe4431d868f10fe 0x3c946c984390d5a 0x8c42da861b0c26 0x12d42998108845f) (w 0x186c20b85cd045e 0x1dcc5a08a8d0e86 0x20ec418883714f2 0x16543958659105e)) (q (w 0x10d41d885b50462 0xab4651422f887a 0x172c11784350502 0xf544c58b2f04b2) (w 0x884315422f89da 0x115413585c7085e 0x2b41d682eb1236 0x16fc21a8281055a))))) (q (q (q (q (w 0x3b7c2828060815b 0x13140ae831b0962 0x10a429d85390162 0x10f41178455015a) (w 0x2e52056c98b09da 0x1734172415d8d56 0x262c05686ab02ba 0x22141cf85ca815b)) (q (w 0x2b64c58301015a 0x576605829f0631 0x94c20b85e70529 0x22110c0110a72) (w 0x432056c0ad02ba 0x2b4358415d811e 0x14d40f384d6815b 0xa7c605801104a6))) (q (q (w 0x8be17b896c83cf 0xd4028806d0725 0x2b201ac72d1026 0x2b2028c98b1792) (w 0x142036c98b0606 0x2afc3954231858e 0xd2c1108969103e 0x180c272858102ce)) (q (w 0x44306898504d6 0x133c706813482cf 0x59c60581e709ba 0x4427382ff05d2) (w 0x2209ac3d50472 0x8c409a8167841a 0x22144c580ad00da 0xa7c5bc405180a2)))) (q (q (q (w 0x2d8c4c580ad00a2 0x1464c5888500d2 0x394c605829f0195 0x7144c58051015a) (w 0x2c8c4c5835100a2 0x10d457e828080a3 0x2b607084d680db 0x6cc1a9812b1929)) (q (w 0x4412984d7042e 0xd3426b40e189ce 0x44273860304a6 0x6cc530818a826b) (w 0x94c26b84df042e 0x302c273801103ce 0x1820c5c025053e 0x17220d9c2e10382))) (q (q (w 0x27020e0c30301fe 0x70400441e780a6 0x83623e82b68383 0x221403481c116c5) (w 0x88615b8ca28383 0x70602881c11315 0x262a118c40d1381 0x79c5b142598602)) (q (w 0x145453b41e780d2 0x221411c81e68503 0x62a14ac0511316 0x9f405d418b8e0a) (w 0x38406282c30746 0x62c42d813500c2 0x179c230882f14f6 0x94c27384d7042e))))))) (q (q (q (q (q (w 0x2ee14f80111816 0x12c05d872b1945 0x79c0348b63052a 0x2cbc4c583d5110a) (w 0x83402881c1004a 0x22140348b6303ce 0x172c0e280511316 0xf4c22c405196c6)) (q (w 0x9c028406987d6 0x169c4e040519316 0x31615983328177 0x180c4ac858b04ed) (w 0x11fc35340e1888a 0x90c2628534826b 0x31344d4418b86e6 0x3e41ed81d88383))) (q (q (w 0xc5c2c241c58a2e 0x14d429d84c50486 0xfac22285a701c2 0x3860288163073e) (w 0x14ec08483c101cd 0x111474a83970a16 0x39e1f5805102c6 0xb4c13b859b06ed)) (q (w 0xe7c22280e101ce 0x142070c05102c6 0x9fa073c9c1031e 0x3134482418f87a6) (w 0x16242c041e788fe 0x13943f683d106e6 0x836222895904d6 0x305213ec7ed06e5)))) (q (q (q (w 0x29543d842958c06 0xa3c499893f04c2 0x3c944178a79002e 0x196427a88311682) (w 0x24f2130c5b50b2a 0x440a8429f8662 0x5c1688261096a 0xd0c1218067053e)) (q (w 0xc4c4ac83450ae2 0x3c940b1844506b2 0x196427a88311682 0x141a033c5b50b2a) (w 0x86c1218613098a 0x1d0c033826186e6 0x111427a85b5106e 0x19e2ca81630cb2))) (q (q (w 0xa7e28b855b02a1 0x2cbc19283ad0355 0xa0c1a28571008e 0x92c59741ab88c6) (w 0x19c0d582ad86e6 0xa7a0d5c163088a 0x11144ac85710686 0xbc447b429f82c6)) (q (w 0x90c26284d70c06 0x23cc082829f06e6 0xd6423181ab1206 0x2cba0d5c163088a) (w 0xd14121829f025e 0x1624269412f80a2 0x42f3812f06e6 0x39c22283d500ce))))) (q (q (q (q (w 0x14414180e102c6 0x41414f818a80cf 0x6ac033890311e6 0x39c222835907aa) (w 0x14414180e102c6 0x41615f8b6280cf 0x11141a282430aea 0x84415f8cf2825f)) (q (w 0x3840338445025e 0xa9c14180e700a2 0x4be6a4893280cf 0x844169816904c1) (w 0x1d0c17b812f12b2 0x111427a85b5106e 0x165414186590cf6 0x5a415f85a0825f))) (q (q (w 0x1440338b63088a 0xbd449940678012 0x1444ac83070342 0x62c17a88ac8317) (w 0x103a0c5c05112b2 0xd20d5c0510342 0x1e640df85b3051e 0x12ec40f87731682)) (q (w 0x18bc624883b1062 0x5f42ca85c309ea 0x23141d682a8806b 0xdcc10d8c53006a) (w 0x196422288bb0926 0x22c40b1817d0b86 0xc1c0c788a8806b 0x62c0d5803507d6)))) (q (q (q (w 0xf5403380e700a2 0xd41858066806b 0x328a01ac0091646 0xacc65140678682) (w 0x14422280670422 0x62e0b1837280cf 0x19e01a806716c5 0x14b20c7cb470539)) (q (w 0xd402889590682 0x68449841ab80ce 0x6fc1908370837f 0x5a401a8445060e) (w 0xc2c0d5806700a2 0xd60048b6300ce 0x125c07085bb12f1 0x9c418482f105a6))) (q (q (w 0x19e068867b00a2 0x5d20d5c0e119e5 0xd840d541bf8e7a 0x6ae028895901a2) (w 0xd2070c0e119c9 0x25ea0d5c0e70356 0x83400882618916 0x86c233827c851f)) (q (w 0x134c2f386130a26 0x20dc3a182f7051e 0x111432c84f5025e 0x253a097c5b50b2a) (w 0x4bc498820d05ee 0x14403381ab01c2 0x19e1ea80e7006a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,544996034964021289),(1,8523841601),(2,8523808833),(3,14942159955973048942596),(4,2064508),(5,544992183720534057),(6,10920940892388331929605),(8,122609975935072),(11,435803255473469442647319289900),(16,596745435509870818425693446188),(17,2040049),(18,16980516960),(19,532505),(21,89464680084040120937881605),(23,14093884494345543704638),(24,732891939128613180793608806417),(25,106115020242984),(26,9298185926232087724056),(27,106115154387097),(28,497707513095760646344511635552),(30,343036696909810353323639146935248780435492),(31,5192893617573040740107650897780832),(32,7464798278087684779963301612978193),(33,6287802012729674287392267459231748),(35,79724055724060),(36,7859236301294742634524),(37,532533),(38,8892326045159330398304),(39,112159648751645),(40,125357211500640),(41,136900540309600),(42,9445854468161928372268),(43,9445602264931716284460),(44,633896030465907437060391436372),(45,8892321545959896825952),(46,9445602257235738828896),(47,140754200043572),(48,11678236816),(49,7932969239342593810580),(50,983092),(51,41875306707275436410771335517821042729),(52,959382181498322972),(53,3457018417376734261557510067379293882184417284),(54,815235649488879644),(55,42041886065537313664132107117016129621),(56,106115691405456),(57,282116493973540197222739830083279210787101091624714246),(58,9335106463470901100640),(60,131955422724237),(61,968374537346556052),(62,343046002418637852652688252447743703097369),(63,58337681401423765455601692),(64,1153027619761332350),(65,1153043565162668128),(68,7646725943238417530594296628322328),(70,129660319644891343849947155),(78,7221379649562506696173298448048133),(81,911217564834510622683205902383),(82,83570937692184),(84,139093858492461),(85,98966248267805),(86,77380476935379039565103200),(88,132507057758304),(93,7121132332472160583708),(94,995412624026632257),(95,13208400238713586335751),(96,6288235307460345269194200354848786),(97,2039989),(98,9445602261082954891292),(99,7416460412976784285798),(100,125358553686081),(101,1153060609606721632),(102,7121267464103233831008),(103,8744815142966182453374),(106,5050849863802034966606782434320407),(107,49185776559502045039701833689459793943),(108,37782732347126299540922406),(110,125357211508821),(111,567642165837544081752308896625941587107846),(113,132504104607902),(114,5131927530800876477076263620640796),(115,125352782266464),(117,7121285486198861332524),(118,8855464059665555726360),(120,1924909443155210017420305649110931793397810617236012105746),(121,102815008776220),(122,9224358431288592883740),(123,139104931856480),(125,8154442781860312129565),(126,828761847506616348),(127,99517144965148),(128,41874982215963110191099310230921904156),(129,136902151151769),(130,106115288703000),(131,64382162803937235237437468),(132,990879889287708700),(133,623985858771895949948428320796),(134,990879888884989980),(136,93998668456995530079920201),(137,905332388095205472),(138,20937795397362472113492306989739778089),(139,136901345615968),(140,1121514517668733024),(141,34803424002338805027910924560005847337188022616070),(142,9445818439364909654197),(143,9445602264933125660716),(144,1153054008711504025),(146,136902150922336),(148,2256101334338539321846096021321689429687438033921717370886),(150,65894390228326215200850017),(152,117110941851801),(153,131957435752551),(154,116561655029785),(155,131403519107230),(156,8892199939421894344748),(157,11437553330685313736729),(158,13135108667724278554660),(159,1139543209425674284),(160,15237848374478862467139),(161,8634067138275155001545),(162,117661972242457),(163,348490353709885846222253944923976071118892),(164,12214247475),(165,237703832053155936910962720774),(166,477895938183556624260329283628),(167,106113677910044),(168,9445732885814523461660),(169,633900867054719691905198702695),(170,72844901890233363415695404),(171,106113677910112),(172,14362288225),(173,106113677860892),(174,990879888347201557),(175,106113677795356),(176,974901),(177,106113677393948),(179,8322416736),(180,106113677860960),(181,106113677795424),(182,1080989268317634665),(183,88253503491433621335875588),(184,589418575400086478600876752366375503429667),(185,2256054939973788867966351809606703749239151705967657271300),(186,13422764057),(187,633901773896604300175660884166),(188,8892199937772157141036),(189,89464680084042320296747013),(191,11363442076524398977029),(193,1974392),(195,14430150804),(196,3300664114294393121133774712814990047507062807),(197,9445602264932789518364),(199,58337423088455540186226791),(202,945894393560827465046751043625),(204,9187347846251118592044),(205,34155954888280762480902152),(206,900818889641467956),(207,10847144907794660253730),(208,106115020038172),(209,136902151053408),(210,6789194548878142144614),(211,15237582624162864029737),(212,16643981424),(214,69290329743056203724719708507650539561),(215,136902150504544),(217,6899884003474337529884),(218,8117522257817988202537),(219,102266795630643),(220,9445872513900613386336),(222,106114751537196),(223,77379443678979445018591257),(224,9445868009742907645977),(225,299615645388086775297392058374),(226,2810220603974563087308224341122855658840227868),(227,219),(228,132503030800428),(231,16577388646),(232,1396198906136059959),(233,139103053717532),(234,132507057872940),(235,1058450378587562028),(236,129754184384556),(237,5192923331761425220956569072934941),(238,13577312605488242073637),(240,16980115583),(242,9445854468161659043868),(243,9445854454411186995225),(244,130304007315500),(245,139104127393836),(246,1026937826452070548),(247,285879952189649324631225289022997450960780896705519622),(248,13577744952702140252264),(249,106114751733804),(250,141304224292960),(251,33615953909756782737218214816971988723387746025478),(252,6288183336649928811793010095743029),(253,31133566480215799031472153),(255,4612231010613926928425),(257,8855504637150434525229),(259,1153058406757900390),(261,16174252128),(263,139104127639596),(264,9445602264933326389292),(265,116558434082913),(266,9445858996500768473190),(268,8412674674295697744025),(271,12147957857),(272,10268360758),(273,170436516552711),(274,1153027619761102892),(277,68916630976858103976460425),(278,111225344855152483302219793),(279,864793391425650717),(280,983152),(281,7121285486198257819692),(282,140754199969918),(283,64382679461402732533850152),(284,14362288213),(285,1139543211641413676),(286,12819243169),(289,106114751643692),(290,13134550210374026240036),(291,7121298989300558536748),(292,954873082366861397),(293,132504104607788),(294,9445602264933326987308),(297,9445858996502446194784),(298,1080961228623568941),(299,940942028867007175288410570788),(300,12885925933),(303,106115691372688),(304,963872582959317017),(305,9445602263284059471916),(307,15237690713303169818674),(311,619044377214654560521313239220),(313,119989614136321549866778630),(315,5192910935131994556054812570615852),(317,11363649242107861999621),(319,120960574726292),(320,11342651464),(323,1112506214002770006),(324,1139547607875657854),(326,140754468823084),(328,689132111143583796),(329,89464348029142593159110664),(330,855786745685688446),(331,4888625275893610413179460383875168),(332,14362935393),(333,5192893610318969237024618317070432),(336,8892393603553935302752),(337,125357748199465),(338,1085478022457532512),(339,12080619549),(341,1153027619760209944),(342,9445602264931715907628),(343,9445840983751325507710),(348,484613270235911629965645797738004246601769),(349,1026937276763283609),(354,136901345747046),(359,864791196093300781),(362,9445602263284059414572),(364,5111617881073980528044867295027248),(365,38388007003783337366839358),(366,104466155389082),(369,16644751572),(371,9445602261633785397292),(380,16711688345),(381,1482872),(392,205),(394,77378373740823016268103724),(396,1153060609605763100),(399,14161469621),(401,9445818454759481671776),(404,136902151184424),(405,9445818439365110792236),(406,111225787599528249327460393),(408,1135023666812846133),(411,12885598233),(412,1117024664285675625),(413,13577312600538829135913),(414,905329639316201516),(416,106115691372670),(417,106115691307134),(418,106115691176062),(419,100067638714487),(420,1153058406757998718),(423,9445858983852089663584),(424,1245249),(426,968391031363125350),(427,7047494005754975993983),(429,106115154255912),(430,2292179710789637620596498720129049),(431,7932969247040450404496),(432,12483272733),(433,277332120402588647808542720046),(434,9482747960153409650752),(435,869296443176157224),(437,49352579348655189428108106347986698278),(444,67),(445,32039855012065095822385156),(446,14228324449),(449,197),(450,199),(451,211),(453,7859218305040390496401),(454,100067638763639),(455,68626385287536469585213308722051694630),(458,11953868503918762827780),(459,68916630931817159900004380),(460,1085473625619234912),(461,136903627546793),(462,1076488965479981159),(463,117110135848988),(464,121510733455388),(466,14362927207),(467,179226167279687),(468,118210990497894),(469,8377167536142372381236571606409317),(471,135255903748198),(473,7261835535184361484421271174586404),(474,262470492332660276116620591122),(475,2039860),(476,299617156988159735089160626217),(477,4464548956787638927369),(478,14093884494344469831742),(479,1153054011597127791),(482,1085477469681352776),(483,7933059328925179363425),(484,131949516365925),(486,235),(487,767598994579615708725048229943),(489,117110136283164),(490,1867876),(491,7933059328928870899814),(492,139102919336032),(494,13208364209366676987945),(495,15532703507747539623977),(496,9445602261634724921388),(497,139104395141205),(498,16711131195),(499,135255903486054),(500,13134550210373220933668),(501,121510329843740),(502,544992186539212836),(503,14228717689),(504,83568588398613),(506,107598567396306943423619108),(507,140754468610253),(508,16712130662),(509,7859002094869243732037),(510,1693419988264558693),(511,7379566908329374957608),(513,15238118560218256728119),(515,237708971094752496350132379657),(516,7261835532766731215143489757323300),(517,13577312605488040747049),(518,2039920),(519,12080619565),(520,14093884498194169970750),(521,609133904986599416346117660769),(522,10201538645),(525,107599010176718108034105380),(529,114912724066400),(530,9445602261634724397100),(531,544751048161878524514430976028),(532,132505178546272),(533,114912455172192),(534,33249445000048515221987369),(535,132505178087520),(536,1080978823225868385),(537,9445602264933125660768),(538,99516071190556),(539,51180470612478267589931371229293748265),(540,1711436585059000412),(541,31133566426172603503026196),(542,88520954478620),(543,66498041319215767084171292),(545,9445872501804039315656),(546,141300197212256),(548,1572917),(550,1085473624411021408),(551,14765695186),(552,1333122667058069511),(553,12885942396),(555,16577650790),(559,959374482702336028),(561,16576921702),(562,107598862566730122054246445),(563,131403384602726),(564,16577388670),(565,16846250110),(567,122060220711062),(568,16846119038),(569,7708226811039982178460666029711457),(570,15237560108916392214578),(571,609133602644441523650286567576),(573,1153060607592628268),(576,141303955857534),(580,141303418986622),(595,68916630931835301506318364),(597,1108007019066613958),(598,106114751733918),(599,120960574496796),(600,132507191599230),(604,122609976205438),(609,122610245099646),(610,122606217838688),(612,314474553374970576763074813981),(613,262472305979671137239836409884),(614,140754468700339),(615,139103053766752),(616,77380476935376840541847648),(617,1153052361390276734),(618,9445859000902036734078),(619,9445859000900962992254),(620,121510330736736),(621,17181909094),(623,139103053652064),(624,117657945710677),(625,1004422578033639551),(627,16577650814),(628,1139547609150308405),(629,77380476935389485127041150),(631,106114550341785),(632,9298154428527721324573),(633,50779459603700455433273368),(636,14093884494345342296155),(637,9482761497345134682209),(639,1720444884026351671),(640,9482761497348355907681),(641,12913153249393756520478),(644,122609976205408),(646,990910129816936476),(647,9224425999028509573298),(648,544751048161878524514095431708),(650,13490266265),(651,8117288053044708474908),(652,1139547609687875648),(654,1139543209828933734),(655,13422764129),(656,14765695124),(658,9445602257235738828828),(659,122610379268192),(660,3383611),(661,122610378874976),(663,9445858996500970266750),(664,9445818439363701448732),(666,1153043565162791008),(667,16644751385),(668,1153043564357484640),(669,1153042464845856864),(673,12483723309),(674,16174268518),(675,968389382095683686),(676,139104395731046),(677,1139548161390248062),(678,130856313757798),(681,1153058405952594022),(682,633891798708876797517151076380),(683,869299743322611838),(684,9445858987704877244542),(685,14966800539),(687,100065961246871),(688,968384433085554790),(689,14093884498192558989374),(690,13208400242012188368963),(691,815235105437220888),(692,9445602261633785274464),(693,125358554218623),(694,8892402610753190043744),(695,869290396399943708),(696,106115691053182),(697,7748378178828449101712023232585787),(698,9445602261634254635036),(699,14765711573),(702,75564985011397773837336604),(705,1153060608666239004),(707,77380476935389485127393406),(715,117108256800796),(716,7121298996997743968300),(718,314474553079777633935093571625),(719,77378373727308368021798956),(721,124826092376219787239112746),(724,34155881083305462564462617),(726,9224241334399142281342),(727,7464560631684367851671779615277160),(731,1720444882952609847),(734,111225787599531549472981037),(738,1711436585126076507),(741,1573044),(752,1139516820879122528),(761,1139547609687924923),(762,1139548158973976672),(763,7674714822310257369228),(765,1139547606265045045),(766,905324141758062694),(769,16845856894),(772,1153060607123480672),(778,869297544702009446),(779,111225344855152483302187025),(791,37783396483985288825479204),(792,1117002666804518937),(793,136902151053438),(794,1126006022265561258),(800,7933045818129988649062),(808,7933059328928870760550),(816,107598567364772951415431209),(818,60453080206801685374558361),(826,1085473625350676576),(832,1139547611432681525),(838,1572889),(855,10201342039),(856,1573016),(867,1802453),(868,1744989),(869,959372835650084888),(875,62870636635070971071570060),(878,141303955857504),(881,1139527817203556448),(890,117658012532790),(896,141303418986592),(899,999917329072070758),(902,959372835650158745),(903,140754468700347),(906,14647012050793696116740),(907,14794586003383372529668),(908,1806001730732261442),(910,1396185707433091094),(912,3449141),(913,3481897),(914,3514709),(916,3547447),(921,3350797),(922,544994935452770340),(924,4650245759075634427125903921204969410217951236),(927,1841997538375368710),(928,3481959),(929,3481969),(939,12885942392),(941,77378373727303969975492752),(943,3547437),(944,3252517),(951,257507548283359593711190442004),(953,3547433),(955,3285291),(956,1783483732595408962),(962,3416373),(963,1837526928123854914),(966,3547445),(967,206716307038309),(969,1769972933713297474),(971,16711868600),(973,421971237815191811144269818851914223239172),(974,51509978324425546537373823031492870148),(975,311997464075378242211016974377),(979,163424709428498568361369796612),(982,633900866390515294866099896416),(983,7951650389209365051915210374381574),(987,262470491963644302907209203716),(988,207996898847158477818741964804),(990,3252549),(991,314470926117855854011290730555),(996,206716709838952),(1000,118210989776998),(1005,257522055577684927996519170056),(1009,1153060609606721564),(1010,1753174),(1013,4612231010613926928420),(1014,106114550341728),(1017,3514721),(1019,1153060609606770784),(1020,139103053717600),(1023,3449189),(1024,309521886228262389717431394345),(1026,837753101963665432),(1031,990909029164671124),(1035,1396146124611698710),(1040,135802438246554),(1041,109961364316257),(1044,833265441161150488),(1045,9334921800490868220000),(1049,10201538657),(1054,14362288153),(1055,51511499814668613925691139909277376565),(1057,9445818454209255964768),(1069,9445732875367754113120),(1071,9482743452705223475296),(1072,11437445226701668032534),(1077,1139540462862344288),(1082,89464679944432381115793433),(1083,9445818455308767592544),(1087,93696104951670452951334959),(1090,1736788),(1091,130870684594282594797142024),(1093,140754468823260),(1098,14020088513050138386517),(1099,7708197127078654145447116806094949),(1103,139103052759068),(1104,121504357154844),(1113,237708971094869580593655521284),(1139,1693419987928522793),(1152,900803496478679112),(1180,1474612),(1196,106115691405438),(1214,12953510069),(1221,1572928),(1225,1139547609352380600),(1228,139104126631980),(1238,4686036011203349512284),(1248,2031736),(1269,7416419872882147139732),(1271,1080966173539827765),(1304,140754468831419),(1309,968380035307593881),(1310,38387896287255459245973545),(1311,117657945710689),(1312,963880279541030998),(1319,4464580470439084851220),(1321,1693423287000768553),(1332,3481957),(1339,1638472),(1340,3383607),(1341,3383655),(1343,9445732885816805687392),(1350,3416445),(1355,1153058410314866857),(1356,101166882299943),(1359,117110136447129),(1367,4685909891718796730393),(1372,38387564200851425169113133),(1374,2576128492272046993798200480104454),(1379,3383679),(1380,116010826244244),(1381,117110337872025),(1385,1135017065582633057),(1393,1112506218298384537),(1397,140754200223928),(1400,140754200043701),(1401,1693419988264460329),(1402,140754199961781),(1406,833265447134036008),(1411,1523770),(1413,13208332683067693391913),(1417,16711614566),(1423,12550865077),(1424,833258850064269364),(1425,1376296),(1430,140754200043673),(1431,1966192),(1434,14093884496544566927422),(1440,3416421),(1441,38387564200851426981093421),(1451,1153058410314866871),(1457,1245208),(1461,1135024762164027489),(1465,959366238378991769),(1466,106115422920873),(1490,140754199847065),(1493,139104396091436),(1494,107598382910851810972770345),(1495,120960709206164),(1506,14093884491596093177915),(1516,31133566412661804620914708),(1520,107599010140683813456879657),(1521,4686017987455702458406),(1523,1121506819946389657),(1525,1085478024068276377),(1529,1139531116543770772),(1532,1126006022265561242),(1534,89464311135655545251635236),(1536,1396180759362289671),(1541,16980598910),(1543,1139547610761887937),(1549,12885925941),(1550,1139547611432755384),(1551,11363649243207575085076),(1554,140754200043703),(1556,1139548711145709752),(1567,13134590746069945851940),(1572,127244054745455832122859556),(1573,135804451725508),(1577,32644797613767974040444964),(1578,89464680070535919931039752),(1579,12550840468),(1581,106115020169364),(1585,136901345747092),(1589,14093884498194169839678),(1590,14093884496544566927454),(1592,869295894964731967),(1606,900812292571701288),(1609,121509793833158),(1610,7416419872882147139734),(1612,124826276812127627341389865),(1614,15238145581817094758450),(1615,4685981958111746170921),(1617,1490998),(1624,11363649259700249575429),(1633,141304224292990),(1635,13134568226422339739683),(1645,11437512782895235981337),(1650,14228070425),(1656,105565196886075),(1657,14228324473),(1661,13134568228071808999492),(1662,277332120402588647808542720049),(1666,4685981958108927680553),(1673,13134644787066249257001),(1675,14093884496544365551703),(1679,1130538761300140230),(1681,117110539198617),(1683,4169428086949006385193),(1687,2941239),(1689,38387305919409498479984711),(1690,309519166034501308108228821040),(1700,12482682909),(1720,120960709206212),(1728,13208440776058035019846),(1734,89464680070535919931039782),(1742,101167217672250),(1750,9187446938089251324056),(1760,13577312604388730216457),(1764,107598382910851808959569961),(1771,11363649242107258019859),(1777,38388006967746293205270566),(1783,13134644792563942072356),(1784,206716307046455),(1791,136902151176318),(1797,4464621029227231617069),(1799,12349513786),(1800,13134590743870720876589),(1805,1878069772278399068),(1810,1117008714118381652),(1811,16712130686),(1824,14228070497),(1825,12064494896574430781444),(1830,8412706207741372891336),(1836,140754468946125),(1838,107599010140684363212816420),(1848,9298276037813899034733),(1860,89464348029142592689324040),(1865,100617461899412),(1866,117108257234972),(1873,119857371897885),(1879,107598567396306946577735716),(1893,1135023662652006425),(1903,905319193217540233),(1911,170428463505415),(1912,900825486711332928),(1913,954873080286290004),(1915,954847243641978908),(1920,16643792981),(1938,1603340847951945795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184c0878201080d 0x363414982450c36 0x1dcc5a0821b0486 0x20ec418818b103e) (w 0x239c1848c490c5e 0x24e42da85950302 0x111403383410102 0xd407383d500a2)) (q (w 0x281c214829a80cf 0x44070c48b02ea 0xd141218445037e 0x4be028857102d6) (w 0x14ac00886c70289 0x1114262824306e6 0x119c00089648357 0xab2000c5e70962))) (q (q (w 0x6ac26980010fda 0x4be0288445025e 0xd40d5c0111079 0x10a4597420181ce) (w 0x14e40268b2e841b 0x125c0ba8059041a 0x15642358471088a 0x8040288445025e)) (q (w 0x2c8c01a80e700ce 0x253c24b81c2809b 0xbd44ac834110da 0x2043cf894e80b3) (w 0x13543018933092e 0xbd420585e700b2 0x312439a881f08c6 0x5f42e18445060e)))) (q (q (q (w 0x16422280e080b3 0x442b8816b068a 0x3862458a0680cf 0x164008806701c6) (w 0x11142b881bf068a 0x4be02c8b2e80cf 0x5d20dfc05107aa 0x43f681bf10ee)) (q (w 0x16422281ab09a6 0x61ea805100ce 0x144222811d081d 0x122c17a897a823b) (w 0x16400880e1023a 0x1341ea80510002 0x14e2000c0e7006a 0x12c43f68175041a))) (q (q (w 0x19c00084d3025e 0x39c028844500b2 0x2c8c1ea804d006a 0x68c4e040018012) (w 0xb7201ac0510002 0x13622281471d46 0xdc41b78157026d 0x19e1648b6280b3)) (q (w 0x25644bd82f1127d 0x145a070c2bd0022 0x122c07040e78ab6 0x144000803500ce) (w 0x386217829a80cf 0x111400080670ad1 0x982033c0510ae2 0x2014454411d8d22))))) (q (q (q (q (w 0x1ab425a81c4825f 0x20c4546812f023a 0xf5459785b507fa 0x3841a38047095a) (w 0xaf4256805d02d6 0x1a241a740e18ad2 0x12d420b86ad0c22 0x2a343a181510a72)) (q (w 0x16d41fe8831106e 0x5ac1ea8b2f0b1a 0x3842b482bd068e 0xd142b8834300ce) (w 0x401a89590682 0x762070c051088a 0x3842178a7f0162 0xd142568445008e))) (q (q (w 0x1442b8816b0002 0xaf4207406780ce 0x19c256857501c3 0x1440008345088a) (w 0x1444ac836080cf 0x3841b8406780ce 0x11140b1818b03e6 0x191c056804c81c3)) (q (w 0x51c13b82df02ae 0xb242078603088a 0x1365ba80e10cf6 0x13420781f30629) (w 0xdc2026c44516ea 0x2b60338051088a 0x144070804d06c1 0xd603380350002)))) (q (q (q (w 0xd415880cd0159 0x6004800100a2 0x2cba01ac4e709a1 0x111418c404d8a8a) (w 0xa244e040679816 0x9ba056c0510002 0x389c3fb828d1cb2 0x2564605844505a6)) (q (w 0x2c1c05682f305f6 0x144000806712b2 0x11f46a4893e80cf 0x3361e483d4815b) (w 0x2212070c28d04dd 0x4435a889f015a 0x302c22280cb12b2 0x19c02882bf0002))) (q (q (w 0x2b442d83ee815b 0x14422280cb0ae2 0x2b603380011816 0x139c008838708ed) (w 0x221423e83850fca 0xd140658067015a 0x46058051088a 0x28c472c820280cf)) (q (w 0x4762d28202815b 0xa2460584450371 0x15a097c00100a2 0x15e22284c50a56) (w 0x15c26b8e2705c5 0x19c01a80cb0d6a 0x402884451816 0x137c08e86b280af)))))) (q (q (q (q (q (w 0x19c26a80250d6a 0x402884451816 0x3234487413780ae 0x349c1ae8956828f) (w 0x2cbc10d814702fa 0x149c442817706e6 0x1ad406585ab0a56 0x389c23183a50d66)) (q (w 0x2d8c01283d5026e 0x302c0338035025e 0x15c0008051088a 0x1acc72c811c825f) (w 0x15c09784d3023b 0x302c028844500ce 0x14da02bc001004a 0x46058341006a))) (q (q (w 0x19e5b18051088a 0x514504847f13f5 0xad41598066825f 0x38202bc05100ae) (w 0xb2c0dc406789be 0x19a070cc0b088a 0x139c15882bd099e 0x302c070803512b2)) (q (w 0x2bc0864067888a 0x15c40338082815f 0x11140708011006a 0x402880571816) (w 0x4bc08e82528023 0xb245b182cb004a 0x302c22280cb0022 0x4602880570002)))) (q (q (q (w 0x2c1a01ac89f0aa9 0x1dc01a81bd05e6 0x5ac0088377010a 0x111400089590ae2) (w 0x14ac35a405780a2 0x11141b8805909a6 0xf3410140599816 0x14402b805880cf)) (q (w 0x852000c0110002 0x29c13f401188ce 0x2d8c10f800080a3 0x8d44e040578b96) (w 0x15e346805680b3 0x20e4e08be712ad 0x153a065c0ff1271 0x120c11040e187f6))) (q (q (w 0x4de605854a825f 0x2fcc407850f08b9 0xdc42ab8524828f 0x5460ad82c91986) (w 0x27aa0abc4811749 0x2fac02b41779d2a 0x15c0ab89c08357 0x55c705893882af)) (q (w 0x6ae1ea81ab165e 0x20dcc40100cd 0x2a7c0ab81bf9c82 0x9040c741578356) (w 0x2a2071c37501c6 0x24e4000818f891e 0x2ff40ef8bac8357 0x11041c787690ff6))))) (q (q (q (q (w 0x27f4505819709ce 0x120c65183071222 0x14f40c28149091e 0x7fc4a541c58af6) (w 0xf540d581c511e6 0xacc07141ab8002 0x56c24481ab0682 0x38e02b81570462)) (q (w 0x2cba0d5ccc306e1 0xbe448740e381c6 0x76617c89c0838b 0x23cc0efc17d0e69) (w 0x38c2dc81d91c16 0x38e0ab805707aa 0x2c8a0ffc3051271 0x7fc071420182ae))) (q (q (w 0x15c08181a881c7 0xe2c2b841ff81c6 0x123c10d888506de 0x1acc2d582bf18a6) (w 0x2046518cc31816 0x170c004420d9986 0x8040be820d03be 0x15c00083d503fe)) (q (w 0xa407241ff81c6 0xddc0cd857100ee 0xafc0ad843506e2 0x330c0408967032e) (w 0xe2c57184ea8053 0x80c067802903b6 0x302c3598e59023a 0xafc00083d51986)))) (q (q (q (w 0x40c48781ff0c1a 0xa60ab805701c6 0x1de18582f501f9 0x40c15f80291466) (w 0x802014c05701c6 0x7fc2dc802903be 0x76402b402987aa 0x38e11581ca819f)) (q (w 0x15a072c2f91465 0x123444240fd8512 0x33c014851e82af 0xd6403640298002) (w 0x135c091856e8337 0x180c4ac82af06e6 0x18cc4e041238912 0x161c2a141db80ae))) (q (q (w 0x8c605811d823a 0x243c71380570902 0xc1c48841df83b6 0x76e49c81db03be) (w 0x14bc13681330b59 0x349c1768967160e 0x302c66181a90c1a 0x8c713811c8267)) (q (w 0x76c49c83d50266 0x47660580571986 0x28ba099c3071465 0x102a0d4c023060e) (w 0x2c1c30185870bce 0x38443ff881f05da 0x4cc2408e270352 0xf5449c81db023a))))))) (q (q (q (q (q (q (w 0x4014883300ae 0x4ce24e88c8823b 0x3964359818300cd 0x15c6618c0b00cf) (w 0x76e6938ca28353 0x6a20afc15f0ae1 0x6a600080291066 0x57e1b7815f06ed)) (q (w 0x77e2b8814f06e1 0x1620ffc4811381 0x1660ff8b23057a 0x65c06c83491465) (w 0x2cbc11480811946 0x4740d4818300b2 0x112040c3d500ae 0x73439981e302f6))) (q (q (w 0x10644ac82950f0e 0x8b430d8b070bd2 0x207c17a85c50816 0x1ffc3af8773108e) (w 0x344c18582291006 0x231c5198e71145a 0x15fc0408481137e 0xf540c1805902fa)) (q (w 0x47401480570002 0xf4c62d40458352 0x229424780599176 0x47406cc49d0103) (w 0x402280570052 0x4741858132823b 0x1140d480290002 0x5f43f58132823b)))) (q (q (q (w 0xa40d48045023a 0x243a014c00107aa 0x2702022c2c9059a 0x6aa08ec0570596) (w 0x15120bdc571029e 0x120410341a98052 0x6ae01480571382 0x243c02b848109b5)) (q (w 0x231a0d5c0290356 0xa426d41cd8922 0x78e4e080570902 0x23dc4ac85af0b0d) (w 0xff441b874305da 0x80659785b902c2 0x15244fc848f0001 0x330c60587e30052))) (q (q (w 0x4f40b9420d80ae 0x2d041118cb1012a 0x207c53c878d0ee6 0xa0c12d8a4f0f3e) (w 0xf7c417883b1062 0x8342dc83fd022a 0x3440ad81510402 0x6140b084630002)) (q (w 0x3346058cc307aa 0x15c0f180290a92 0x330c00087e30426 0x4560f180571816) (w 0x546481803712b5 0x2cba08ac3050229 0xc1c00441738352 0x180c2c34115822a))))) (q (q (q (q (w 0x45608a89388353 0x18bc40f85230659 0x8062ca817d07be 0x2cc05c8355127d) (w 0x1ad42a481b88167 0x15c6618c0b0d66 0x66c08a40b98052 0x6ac00080d900ae)) (q (w 0x13ba06cc057022a 0x18c07784ad034a 0x29c5648a410456 0x120c24785151de6) (w 0x45415e81ab0002 0x13c2031c0570052 0x1104261844f1926 0x84c45e87070752))) (q (q (w 0x18c4118483093a 0x6ac06c80290002 0x22014cb230172 0x40b982010172) (w 0xa601481e307aa 0xdf401480bb00ad 0x43c3d340638002 0x86c12180411b1a)) (q (w 0x135c1b985e709ee 0x5ec121404189aa 0x2e6661815f037a 0x15c2031c1bf00c5) (w 0x330c173824d02ca 0x15c0228b230177 0x27403540d98052 0x29e4392872314d2)))) (q (q (q (w 0x1e0c3c58789003e 0x15fc60f843b17b2 0x3f44b3406b813e 0x15c6618029044a) (w 0x1ae25f806a813b 0x27403580fd13f5 0x364068800107aa 0x2764ac8d4880d7)) (q (w 0xb3412184b91411 0x135c277837106e6 0x302c23c809d0022 0x1ac44284631986) (w 0xa403180011272 0xb2405d406b80ae 0x1ae0df806a8177 0x36607d84a902a5))) (q (q (w 0x1ad207ec2cb0d01 0x4dc0f5820f01b2 0x73460580231c4e 0x401480571986) (w 0x12a404e84d681b3 0x4dc0f586b501f6 0x302c6618001039a 0x15c06c84630052)) (q (w 0x1ac0318939110a 0x18e000806b0426 0x2322035c48f01c9 0x1244000409d8382) (w 0x18c4fe806b1192 0x102031c0570002 0x24c231801109de 0x1dcc3f987430136)))))) (q (q (q (q (q (w 0x20dc527873512b2 0x6046a4883b1072 0x328c59180cd07fa 0xbe411280bb1382) (w 0x12d43f1800107aa 0x26645d585ab0d6a 0xde449c81610d66 0xa402b8cc31816)) (q (w 0x44055845a8023 0x302c3f183870706 0x3aba008c0571986 0x29ec53483dd0c1e) (w 0x307c3b787830f12 0x14f412d85910302 0x10247574041832e 0x1e545a087230e82))) (q (q (w 0xdaa035c53d0f22 0x34c06a8e890882 0x65c020806b10c2 0x96c2c881810a7a) (w 0x18c00880088083 0x18e0e380fa8023 0x18a049c1050171 0x330c60586b51cb2)) (q (w 0x4c45b140638126 0x15c000806300ae 0x417d849d0052 0x167a008c0110012) (w 0x231a031c15f02b6 0x24e02288a50596 0x18c0af81f31149 0x15c04981ff0137)))) (q (q (q (w 0x24e000848f0052 0x10c42b880470dad 0x3a540bb836d0092 0x6a2055c1f302b6) (w 0x184c0d985e70c8e 0x25641b9821b037a 0x15c1648b228173 0x1fe4ac807e8177)) (q (w 0x34e51f8441112d 0x17da05dc0bb16c5 0x15c40248431008e 0x24f41238e9502ee) (w 0x91a024c15b11e6 0x366481897912b2 0x56c06c80ab1645 0xdb2024c04905e2))) (q (q (w 0x7cc402895900fe 0x122402488a9114a 0x404980bb0136 0x126008802900ae) (w 0xd9a049cdff118d 0xa9c008409b8612 0xb344e040498092 0x24a055cb6300ae)) (q (w 0x24e02b80ab019e 0x29ec2ca83b30111 0x60441d8773105e 0x2a345a082568113) (w 0x328c044804c8157 0x15c15983470cfa 0xf5402480930b2a 0x2ee2448b2e809b))))) (q (q (q (q (w 0x1ef400984990729 0x130431f877904ea 0x30fc09e85510b8a 0x123c2da841b0c5e) (w 0x20ec3c68181009a 0x19f44188a8d1682 0x402b82b3068e 0x4402480930b2a)) (q (w 0x1365b1893907aa 0xdea031c0bb00c5 0x18fc13a80130932 0x30fc2e285510982) (w 0x123c2da862f0836 0x20c45468b4100c6 0x58433e883b0f1a 0xc245b181810b2a))) (q (q (w 0x124049804d1272 0xa402b800107aa 0xad44e040498022 0x18e08e8b22809b) (w 0xdb424081f3121d 0x7fc1b7409386e2 0x2564049814f0486 0x4403182f1160e)) (q (w 0x42031c02900ae 0x92c091409385e2 0x10341698a2d08d2 0x1240688093160e) (w 0x18c0d8802900ae 0x88c26080de8127 0x207453c878d0156 0x16440c0881b104a)))) (q (q (q (w 0xda403f40bb8b6a 0x120415a80bb0172 0x16d41788b071382 0x15c00080930b22) (w 0x18c1ea80110052 0x77c12140638092 0x18c0ff815f037a 0x424e802900ae)) (q (w 0x24e400883090092 0x66c02c88a48053 0x15c0d08b628093 0xbdc70740598052) (w 0x1645b182bf00c7 0x4602b80290022 0x4424e82fb0051 0x12cc08440018002))) (q (q (w 0x389432040118742 0x120c4c840299412 0xf8c44281d30a1a 0x4001899d004a) (w 0x13cc054803c80af 0x40c28483091e 0x1661ea857b01a2 0x9438085311221)) (q (w 0x96597805700b2 0xc47c85151de1 0x110407140578002 0x282c24789fd1d2a) (w 0x244424182510592 0x2cbc00080570a3a 0x2cbc1058231004a 0x15e2298000804b)))))))) (q (q (q (q (q (q (q (w 0x8c202cc51d0265 0x2cbc10580251066 0x1fe37b8120804b 0x1fc4c28a3b16d5) (w 0x3b7c04283ca80ff 0x121c102806113a6 0x2fe4503836d01e6 0x1a7c51d83350c6a)) (q (w 0xacc03f8a2f1306 0x22402b815b1946 0x194c57982ed01a2 0x61400083ed0712) (w 0x2a4099406187aa 0x1c1a030c061091e 0x27f4569812d0022 0x120c0478a0b091e))) (q (q (w 0x1fc28e814904ea 0x20ec3c682ed030a 0xf54000865315e6 0x4602b815b00c2) (w 0x46008818f145d 0x15c03080590001 0x80a008cb2f0022 0x59a02cc4231116)) (q (w 0xc1c11880250022 0x390a008c3051272 0x6ec1d38227001e 0x460088938804b) (w 0x2d8c00881a100ad 0x2030c231093a 0x123c118407f81ba 0x24e12c8060810b)))) (q (q (q (w 0x2e621a83d31175 0x68445d40cf98b6 0x36600880850126 0x20c45a08a8d01a5) (w 0x684452859515e6 0x194c05c80cf01b2 0x1842e180010462 0x44049808507aa)) (q (w 0x15a030c231093a 0x4404288850d96 0xafc56589028127 0x2c2c0128bfc8173) (w 0x20ec53d87730766 0x65c6f883ed105e 0x2292012c57b02fa 0xf5424180250172))) (q (q (w 0x1bdc0908ca2804b 0x25a4134870c819f 0x4404280cf13fa 0x282c0538186819f) (w 0x120c012851d13fa 0x2d8c0678b630002 0x214118809300ae 0x96118849d0022)) (q (w 0x92042c5951be1 0x9659780610616 0x2b2411540618416 0x1845974093814e) (w 0x2214185859680c3 0x2d8c030802500fe 0x1de15f807680ff 0x2d8c030801100fe))))) (q (q (q (q (w 0x42067c33700ff 0x940678885073e 0x15d2008c0610616 0x33e38082bd04a2) (w 0x1c040b183eb1085 0x4403f8ce501a7 0x1841858183004a 0x440ba81828023)) (q (w 0x262a008cb2f00fe 0x96000800503b2 0x1cfc34984fd18d9 0x1863e087c70f26) (w 0x2214248802516c5 0x1fe2b38c62804b 0xb043798c2900cd 0x2400080051316))) (q (q (w 0x1bcc48840679382 0x36658984db0596 0x13e403086af074d 0x2b1c05f8d810aca) (w 0x106410e87fb14f6 0x15e455c8e11083e 0x3645a185ed0a7a 0x58400883b107aa)) (q (w 0x262c4e082f91272 0x1f2030c001000a 0xad437988c90ca2 0x6c464f8b1309b6) (w 0xf544e082f900c2 0x441d880051316 0x9603380250002 0x14ea01ac4050069)))) (q (q (q (w 0x183444f858300b2 0x16636e81630022 0x1b742dc8c2505b1 0x8a400080051316) (w 0x6bc00883d51222 0x4002898b0346 0x2bd40ed81ae80c3 0x16448880611272)) (q (w 0xf544e086dd0346 0x144c580250022 0x7746f740258002 0x21545a0874300b3) (w 0x12444f88d1710a2 0x1a2c1ea85ed0af2 0x1fc16280110002 0xb040818b230f2e))) (q (q (w 0x94002898b081e 0x2c4a030c9c10002 0x327c18389390582 0x144c583d500c2) (w 0x27040088001004a 0xb0417a8d9c80c3 0x184183893907a6 0x94002898b1382)) (q (w 0x206c02c40258002 0x15e400085ed0ff6 0x6ba02cc3d50022 0x27040d18b23193e) (w 0x262c00883d5004a 0xd5a012c001000a 0x20ac1bb82550412 0x1860fa8169057e)))))) (q (q (q (q (q (w 0x19e34587d10d81 0x27040128305076d 0xafc58f8060804b 0xd61fb803480c3) (w 0x5b41fc80fd13ad 0x18341ea85790b1e 0x1a7c1e680ac80fb 0x2704008860d0de6)) (q (w 0x150c00080051316 0xd4101407f8012 0x160c2f986b50d36 0x443068163113e) (w 0x4002898b0dba 0x1fa01ac3051382 0xe6c14c407f881e 0x1fc59189c1004a))) (q (q (w 0x9409a89ca815b 0x2b408b8b630232 0x1fc00080051316 0x2d8c44284951382) (w 0x270403f80ad022e 0x191432187ac81bb 0x2b436e80dd0d06 0x262c4e082c1004a)) (q (w 0x37603f8001000a 0x2b1c59a83130865 0x2b436e855300b2 0x1fc59180dd0d16) (w 0x4002898b0022 0x9453b407f9382 0x442d483d4815b 0x262c17c80ad16c6)))) (q (q (q (w 0x403f89c1000a 0x9401a89d6815b 0x2b401a40dd815a 0x200c3c68436806b) (w 0x2d8c3308169059a 0x37401a8ecb13fa 0x1b7403f801107aa 0x144c589c1015a)) (q (w 0x57460f40e38002 0x1dac29d878500f2 0xc1443a816307d6 0x38c17c8b6301ba) (w 0x5f4012860d1272 0x4403f822907aa 0x262c4e080ad0dba 0x1b745788001000a))) (q (q (w 0x144c589c1015a 0xd44b440258002 0x270405686dd184a 0x9400080051316) (w 0x262c05686dd00be 0xc1c4e08001000a 0x270405686dd00be 0x1600080051316)) (q (w 0x2a449e4025891e 0xf4328403593fa 0x1cd405489111416 0x3341ea85b9030a) (w 0x120c14180110c1a 0x1cd201ec001000a 0xf449c405f8b72 0xd602b8025006a))))) (q (q (q (q (w 0x24ec4eb80250151 0x120c0024035806a 0x256c1eb895c807b 0x1584505407991ea) (w 0xf403c80a91222 0x16e40c28735004a 0x24e4008800507aa 0x24040544079806a)) (q (w 0x275c47f8957006e 0x1401a80791276 0xeec232403580ae 0x1dcc5a0841918aa) (w 0x20ec418822d0676 0x16e41ef8af3103e 0x8a430680cd0ca6 0xf5400280110002))) (q (q (w 0x1401281c280f3 0x24fa03fc3d50022 0x9449e803d078e 0xd464f80791276) (w 0xd6008800107aa 0x1d943a4819f0181 0x25423e80070e2e 0x96c6008e0b0132)) (q (w 0x20dc3a180a31e4a 0x1194009882f14f2 0x2d042a88541149e 0x4329867d1062) (w 0x1406681850b72 0x1e1ea80110c1a 0x1c054845f13f9 0x2d0418284650712)))) (q (q (q (w 0x293c047867d1062 0x1430680cd0ca6 0xf540c280110002 0x4402f8004800f) (w 0x3252009c3d5030a 0x5a416480390eb6 0x25a4009841503ea 0xe600282cf11ea)) (q (w 0x1420a85fd11f1 0xc01c801306b6 0x14000849716c6 0x4c1ff898c8027) (w 0xc002849716c6 0x4e01a80070002 0x261201cc0a912d1 0xbb405489110c2a))) (q (q (w 0x16e401c80570e6a 0xf540c28011000a 0x1e01a80070026 0x11946e0800f1165) (w 0x1dcc5a083e918aa 0x20ec41884970676 0xf7c57983b9103e 0x16e40c280070452)) (q (w 0x1834066865307aa 0xd40088001000a 0x126400240079272 0x267425389fc801f) (w 0x293c04783050152 0xec4001860d019a 0x400281850926 0x4e00783d50022))))))) (q (q (q (q (q (q (w 0xd66b883f31c99 0x14ec01a84870de9 0xec44b481f50ff2 0x124c02b815102d2) (w 0xe60078013000a 0x14d429d803509c5 0x19940fa87f90886 0xe401b82b31222)) (q (w 0xec402b815102d2 0x3c00080050926 0x127c5b1400f8026 0x3e002800f0027) (w 0xee440f841d0675 0xf54249800f07be 0x4400080050ca6 0xd62498004801f))) (q (q (w 0x1e003800f1271 0x14140848f0171 0x12007c00700ae 0x23d2007c00f1066) (w 0xf1c442403992fa 0xc4c68991004a 0xf540088001193e 0x221a012c00f007a)) (q (w 0x1fc41d8019003a 0x8a400283d5010a 0x25f4651803d8022 0x3e003800f004a) (w 0x5a43ad8c9514ed 0x105415e81f50ad2 0x15c0078007000a 0x940308414804b)))) (q (q (q (w 0x4430680050002 0x15c00780070506 0x22143718a76804b 0x2402b800f004a) (w 0x3c2f08ca2804b 0x1202fc057004a 0x13640274079892e 0x10ac01d844f010e)) (q (w 0x282c1af816b049e 0x27f418f848b00d2 0x9a401b8b6300f2 0x1402f89d712d2) (w 0x9402b800f000e 0x1c02b80250072 0x44be8060804b 0x1c00480110c1a))) (q (q (w 0x15c01281b1001e 0xee24b83b88073 0x3c012803916c6 0x4002865307aa) (w 0x1424c800f8022 0xd601a8884804b 0x3c18883cd00ea 0x9602b802507b2)) (q (w 0x94249821913f9 0xec40038005057e 0x12003c057001e 0x1e003800f0026) (w 0x103c003400f84b2 0x961408b228027 0x34d440e844b1c35 0xc4c1b6821b0b7a))))) (q (q (q (q (w 0x14f402c8ac7166a 0x3341ea85b90bda 0x1a2c00880050c1a 0x15f201cc001000e) (w 0x12b411f85091a3e 0x44c038404f849e 0xea4135804f06da 0x125c27088ad08ae)) (q (w 0x58c01c8163057a 0x1c002830b05ea 0x147208249057a 0x157c410804e8073) (w 0xc4c135846f06da 0x25e41d583a309ee 0x36046368b3502c6 0x2b1c18582f5028a))) (q (q (w 0x3904345805914f6 0x441ea8005000e 0xe445d82bd0002 0x19c0278c7080b3) (w 0x194c0a284570752 0x20bc1358ac702c6 0xc2c17a87c912f2 0xe44e488bb00b2)) (q (w 0x3340038e41057a 0x4008860d000a 0x3c01280131646 0x127418580808073) (w 0x940078007000a 0x2b2403440258026 0xe4003830b07a6 0x94009800f057a)))) (q (q (q (w 0xd601a80259646 0xe65b980a703d9 0xec4002849f16c6 0xd60098035004a) (w 0xec424982371205 0x3c0128013006a 0x6840074025800a 0x2d8c003830b0026)) (q (w 0xf54720800f8076 0x4400280010ca6 0x1ec4c84035804a 0xc04053807712a2) (w 0xf40098035000e 0x1e0028483004a 0x1c51f83c71169 0x9464f8499093a))) (q (q (w 0xf5400280110002 0x4329800f006a 0x14008802507aa 0x1e1b289d4800b) (w 0x2cb2007c07d13a9 0xaec4c589d5000e 0x2412008c0010192 0x4448789111326)) (q (w 0x3244c5804508f2 0x17ec48140118002 0x24e400889fb13fa 0x20a008c15705f6) (w 0x22546f1801d0236 0x434584bd091a 0x262c01b800503e6 0xf542bc853d0b6a)))))) (q (q (q (q (q (w 0x1c477b810a8027 0xc240ad8331048e 0x1aac17d89390026 0x4064898b000a) (w 0x2c4c00889c1081a 0x3244c580451382 0x3244c581c50002 0x123c008c37d0002)) (q (w 0x12ac209846c8027 0x4e0098884804b 0xa9a01ac17516c5 0x16c1ce8217023e) (w 0xa842b680b103aa 0x40b3803501a6 0x27045978701000a 0x5a414b403b881a))) (q (q (w 0x113401d403d8592 0x116358803b965e 0xc24027c43d072d 0x24c0e54059926a) (w 0x7240b3805915fa 0x11401d8005165e 0xec181804e8077 0x114152804502ce)) (q (w 0x2c1a01dcb23165e 0x4a4636404585e2 0x1429e85ed05b6 0x29ec2c685b50d16) (w 0x20dc3a1882f158e 0xf54000865307fa 0xaf403183d280b3 0x1b745ab405b98b6)))) (q (q (q (w 0x2704030c66d00bf 0x2c1c0cc89c080c7 0xbec002893905e2 0x9e2033c0351316) (w 0x7d43044069899a 0x1de0cc8a3300eb 0x2bac5058111079d 0xb2c36e8207064e)) (q (w 0xf5451989d712d2 0x1403b8b070002 0x190c54b89c080ef 0x18c03b81f50bea) (w 0xec03380351316 0x7e44b4406386a2 0x91c02e8b0703ea 0x1f244178a7905de))) (q (q (w 0xdc0b4800503e6 0x7d4173405d8002 0xa9c02e893880cf 0x14c19c804f0072) (w 0x270401d80630c1a 0x15a027c06300a6 0x13c01c89391836 0x1b8c004403980c6)) (q (w 0x912029c039009f 0x140c26587e904e6 0x122c05a80b70946 0x26b41458c6b005e) (w 0x20bc5638a790612 0xff44188b411e4a 0x16d42c680010ca6 0xeba017c25b07aa))))) (q (q (q (q (w 0x1761c183851896 0x1405181f7005d 0x20bc53c85b50b1a 0x194c1fe88370e86) (w 0x179c65183d50002 0x88c02c8b6300ba 0x26b441784b514f2 0x194c1ac844707fa)) (q (w 0x14c2da858d0002 0x3ac017c03b07aa 0x16c49c405d800a 0x2ca02ec05d00a6) (w 0x2194498871d00b2 0x16c53c88a91266 0x194c1ac83fd105e 0xec01783d50002))) (q (q (w 0xbe02e80530072 0xbc4be80451271 0x68c4e0805300ba 0x26b2029c057005f) (w 0x16d42c6805b8d92 0x8ba02ec00107aa 0x33c449940638606 0x14a031c063073e)) (q (w 0xbc3ab803b00ba 0x1419e402f8002 0x14e00084530077 0x24e202ec03b1836) (w 0x14c02e80631a46 0x2c8c01c802f0076 0x19243548142805f 0x14e1e289d28073)))) (q (q (q (w 0x22027c04f0069 0x1fe423d405d80ea 0x10a4191406383ea 0x1d612587010d8e) (w 0x16d42ca805b0001 0x13c017805b87aa 0x1403a8b2e809f 0x28ba01ac04f006a)) (q (w 0x19ac06a404f80c6 0x136c03588610082 0x2d8c01783d50302 0x13c0308ca30dba) (w 0x1401a89c10046 0x10601a89c1076e 0x18616983991459 0xf9a031c3090081))) (q (q (w 0x179c40b818d1896 0x128c63586bf0312 0x1ab41c482450996 0x211c61f8e5d198e) (w 0x2b1c64e872314d2 0x1e0c3c4872114f2 0xa8c3558447183e 0x16d41f5818102c2)) (q (w 0x1674345825b147a 0x1ae1ea8001005e 0x328a03ac3eb0a41 0x1d40478b6300d6) (w 0x2702035c04100c6 0x7ba02fc1cf00be 0x10b4563881f003e 0x2f842f687fb0ffe))))))))) (q (q (q (q (q (q (q (w 0xbc4035828300be 0xd41ac83d50b6a 0xa8c00080410d16 0x18200fc161005e) (w 0x9c401781b1081a 0x1040228035003e 0x17e36e885e808b 0x97c21780e714fd)) (q (w 0x28b41258373066a 0x7c022805f03ca 0x1403183eb02c6 0x7e01a8065006a) (w 0x11601a806300c9 0xac016814b01b5 0xcbc0c4808d0f72 0x132c25284a318d6))) (q (q (w 0x331c356863d048a 0x88c61f8e5d1d5e 0x214464e8a69108e 0x1c843c8874d0ed6) (w 0x28f43c1878b0f12 0x328c12d8c1f035a 0x58434586ab088e 0xf542da85910302)) (q (w 0x50a015c02f0002 0x75c01c80f5070e 0x23c5b1802b066a 0xd641788b070a42) (w 0xfac00f83b10082 0x1141cf8939000a 0x1c421f83728057 0xf94583402d85ae)))) (q (q (q (w 0x14ec215802d0073 0x58c015805f145a 0x7c02280d307d6 0x7e00280350082) (w 0xae184805d1a91 0x1c340fa87f90999 0xac02d89390012 0x24e2015c02f003e)) (q (w 0xbe00f802d8262 0xac002820b009d 0xac184802e8057 0xbe038832a8057) (w 0x7c17c802b1381 0x15c00fc01f0b2e 0x1b1c05e898a8057 0x15ac00fc01f0056))) (q (q (w 0x13241ea402b8002 0xb2403340358002 0x1060b488f512d2 0x23cc4a58b2100cd) (w 0x7d41f0404582d2 0x5a401b82b31222 0x7cc41f8246806f 0x29e45838b230592)) (q (w 0x194c33e882f05de 0xdc02081690002 0x244201bc0050056 0x3340298549007a) (w 0xdc2c6857b0b26 0x32400283d5008a 0xde0158001003e 0x2cbc38082d506c1))))) (q (q (q (q (w 0xac002809b006a 0x8449c403d806e 0x5a400280cd0083 0xde0158037007a) (w 0x352460f82331945 0xac0b48005013e 0x194c33e883b0f1a 0xf5401b85950002)) (q (w 0xec59140379272 0xee015849314ee 0x8e201ec1f500d1 0x328c005812b0a8e) (w 0xf841c38b070486 0x7d441582d506ee 0x29dc00482bf02d2 0x1401b803b0926))) (q (q (w 0x2cbc06680350056 0xac002803702f2 0x13340194035882a 0xd4442403383ea) (w 0x227c0194035803e 0x2f8a019c0350012 0x229445681f31532 0x16340008005092e)) (q (w 0x540b7403787aa 0x30fc67d85eb0b46 0x1e8c3b087190a7e 0x3c9400280010f42) (w 0xdc651401587aa 0x2d0400a830d05ae 0x20bc25d84c71062 0x142c685b50f92)))) (q (q (q (w 0x9c4000868b07aa 0x13fc05a80f0806f 0x4ec66d871d0b6e 0xdc15e882911ea) (w 0x3c94563852914f2 0x20c45a08015061a 0x20bc4d684bb098e 0xd42c685b50f92)) (q (w 0x1a2c32983d5000a 0x7c06482710066 0x16406340378002 0x125c4528859116a) (w 0x32401980370926 0x3240368001003e 0xce01a8001003e 0x5e406784971149))) (q (q (w 0xd40028033165e 0x19c00440338056 0x58c00284150592 0x325201bcb23006a) (w 0xb24186893b03a2 0x22a449880150926 0x7c0648005029a 0x1a2c01a81630066)) (q (w 0x131c25d882f14f2 0x1f244188b41135a 0xdc2da858d0002 0x144200ac49707aa) (w 0x90c47b80f300e2 0x23cc00b82f1037a 0x16d44d684b5002a 0x7c06483d50b1a)))))) (q (q (q (q (q (w 0xd40b180050066 0x2cba00ac001006e 0x1401980150082 0x5601b803502c6) (w 0x53449985730339 0x14019859901d6 0xdc000803502c6 0x1f244178ac71646)) (q (w 0x5400083d50b1a 0x8433a88f2802f 0xcc00a8017165e 0xdc01a8163000a) (w 0x400f80c91316 0x7d444f870e802b 0x22840da40178012 0x5c00a8035003e))) (q (q (w 0xafc01e4017806a 0xd4004889f1272 0x49c0c54017802e 0x42425081e901f2) (w 0x23c04a87b7021a 0x372465882750722 0x16ac11181b7198e 0x7d444f886b018a)) (q (w 0x29e40b180050012 0x165461f878d105e 0x60409e849716c6 0x20c441d80171682) (w 0xd400a83d514a6 0x6440b840338002 0x1e8c38a87770a82 0x254050830f0f42)))) (q (q (q (w 0x460f81a704b6 0xf540c0878d000a 0xb5c11982231946 0x30fc24b8b630066) (w 0x2d0400b8181027a 0x20bc41d883114f2 0x7c064800514a6 0xf5400a85950002)) (q (w 0x5e0b3803502c6 0x2d042ca844b1b91 0xd40d040339062 0x16d44d680331272) (w 0xf542ca80170f92 0x7c6798001002a 0xde00f8cf28067 0xee49981551305))) (q (q (w 0xf615f8139165d 0x13dc01f84290339 0x328c27f85b70bce 0x251c1258701018a) (w 0x1f244178ac70076 0x41ea80150b2a 0xcc01b803d002e 0xde002803502c6)) (q (w 0x1401b802113dd 0xcc00b803502c6 0x179c27b803e8043 0xc4c217841118d6) (w 0x92c3808373005e 0xd40b18653000a 0x20bc5638b2f0002 0x165400080170f92))))) (q (q (q (q (w 0x8401983d5002a 0x5600f88850056 0x19200bc047015d 0xbea010c01505de) (w 0x84583402b802a 0xbe00a89c08043 0x144e081991645 0x7c06480151316)) (q (w 0x8f413140338002 0xb4c0fa83150422 0xd603282711466 0x1b7401bc0f70139) (w 0x6c414181fb006a 0x262c03280210066 0x54000801f0192 0x861ea8b63000a))) (q (q (w 0x328c36e82b50849 0x262c00280211382 0x400f80c9002a 0x8401582a68043) (w 0x7cc16583768043 0x2c8c0fd80368057 0xf5401786dd0056 0x262c032802102c6)) (q (w 0x54000801f0192 0x328a00acb63000a 0x5401786dd03ca 0x7c064898b0042) (w 0x90a00ac0050002 0xfd413a4033884e 0x212c423878d0ffe 0x1a2c1ea85b50d5a)))) (q (q (q (w 0xe400a40358002 0xcc0c54037805e 0x5c038403382c6 0x229200bc1630066) (w 0xfc401a403383ce 0x30c49c83d50302 0x12d40198023165e 0xac0618037002e)) (q (w 0x1b74002802102c6 0x32400a802f1316 0xba00ac001003e 0x3244c58015024a) (w 0x7c4428001003e 0x5e2238013002b 0x2cba00fcf010029 0x1c4085808f006a))) (q (q (w 0x1aac1788b070202 0x6040118015097a 0x5c00280c31272 0x262c0ad82cd07aa) (w 0x422380c9003e 0x179c0f883c28043 0x11e445e854d0752 0x211c40e87ff17c2)) (q (w 0x22d444a80ab0712 0x3b424685b51002 0x1a2c1848021014a 0x19ec00a84bd0002) (w 0x30c49c81810046 0x12441ea8017003e 0xbe44644017802a 0x5c00080c91316))))))) (q (q (q (q (q (q (w 0x2d8a00bc9c1088e 0x7e3798b0700aa 0xf54455806f09b5 0x7c34b86f3002a) (w 0x3244c589c1002e 0x860008005088e 0x440108d0509d1 0x7c00a80c31272)) (q (w 0x3244c589c1002e 0x460028001088e 0x4400b86f30555 0x111c064898b000a) (w 0x5424889c10002 0x464e08023165e 0x46008848f0029 0x116c25a83891001))) (q (q (w 0x221200bc441175e 0x7645b1401f8022 0x8e24180148043 0x543f283c714ed) (w 0x115c012402b8002 0x541c287e50882 0x7c74a85210002 0x865b180210046)) (q (w 0x1482011c5910571 0x41a017ce9503a6 0xdb412f833f008e 0x7a019c5010496) (w 0xde5b1802f805e 0xf5457980891945 0xa4201cc0010cb6 0xd6401c8ca30016)))) (q (q (q (w 0x76400f80211d2a 0xef404583b48017 0x2c8c12383130516 0x12d44d684390b82) (w 0x29e4241815b0022 0x20c4546882f158e 0xf5400a80010cfa 0x20bc23a84af000a)) (q (w 0x196c29e825b0cfa 0x434583d50af6 0x110411580ee8073 0x56c4798367127e) (w 0x99c074403b9d2a 0xb24123882f0626 0xe412d89110cfa 0x12465184830076))) (q (q (w 0x3a540ec857b0016 0x4400a83d502b6 0x7c000865b000a 0x2d8c0178b630042) (w 0xbe474a80328017 0x56c1598233003e 0x1400a8001018a 0x2e01b8b630016)) (q (w 0x1e743cd8cc70311 0x211c3c8876b0ffe 0x1ab40558091012e 0x6042da865f006a) (w 0x96c51e83d50b22 0x1e4a010c0010d16 0x2b1c53487af187e 0x41ea87830f12))))) (q (q (q (q (w 0x1dac228402f802a 0x16d40c080210156 0x88a010c3d50b22 0x1a2c3c1802f14f2) (w 0xa1406b402f8002 0x1e443b5879d0f36 0x96c51e816101be 0x8426080010d16)) (q (w 0xf546eb817f002a 0x6400e87da8067 0x23c00b80330036 0x12dc260802f183e) (w 0x1a2c12d8a3d0042 0x164405d86170302 0x5400083d50b6a 0x2704206800b1946))) (q (q (w 0x5e0048065003e 0x661fc83290d09 0x270200dc4850029 0x31b200cc0170032) (w 0x11cc40d8ac70a36 0x1a2c002811b0d5a 0x15e42da853d002a 0x7600085ed07aa)) (q (w 0x741118d2f017d 0x8c41ea853d0af2 0x24e41c683590032 0x328c000801705f6) (w 0x127400a40178012 0x24e200ec00b0033 0x7400b402187a6 0x19b40268684802f)))) (q (q (q (w 0x5e00e80171382 0xbe59781d30475 0x4e00a80050026 0xd6458385191381) (w 0x303c4e0403383a6 0x5c00e801f03a6 0x2abc1eb8a08806b 0x3c06c8967121e)) (q (w 0x1aac1ea85790b1e 0x400a82fb1272 0xde1438402801f 0x2752014c0d90051) (w 0xd6400388ff040e 0x1c24d8014800f 0x1aac06880110052 0x40058015155e))) (q (q (w 0x5c00e801f0066 0x1ca413d8042800f 0x1efc42b841f0f1a 0x97400a83d5178a) (w 0x24e40038001064e 0x3c01a85ab05f6 0x7400f80330026 0x1e651800b002e)) (q (w 0x3e002802f003d 0x282434e812d0c61 0x2abc6828c0f0d6e 0x51a009c001002a) (w 0x372404786490712 0x1e0c3fd8c1f0046 0x7ac10780370b22 0xbec49c80130b56)))))) (q (q (q (q (q (w 0x2c1ea8d05155e 0x1400f803303a6 0x5c00e800f000e 0x1e6518001002a) (w 0x1c4e086f303c9 0x1e002801d002e 0x96c49b802118ad 0x21441784750282)) (q (w 0x444d3838106fe 0x254c000865307aa 0x1e1bc80068017 0x4e068800f8d62) (w 0x5e00080031339 0x2d8c22480cb1645 0x1ce200ec0070032 0x64c0fe8265001a))) (q (q (w 0x33f41b1877910fe 0xc747778411077a 0x20bc5638a791062 0x165433e883b0ee6) (w 0x16d40008653002a 0x328c1ea85c10b62 0x1c00e898b002e 0xc7428d8562801b)) (q (w 0x9c5b180511262 0x344d682fd096a 0x262c33e882f158e 0x44442801d0b2a) (w 0x5c00a865307aa 0x262a006c001000e 0xefc208401d800e 0x24c4417831d158e)))) (q (q (q (w 0x7407f81c90f1e 0x13ec32980051646 0x16ac006867b002a 0x5c1ea85b5165e) (w 0x4003801316c6 0x34ca009c0070892 0x2c2c64c8abd0062 0x65400a83d5063a)) (q (w 0x328c53d8001158e 0x20ec53d8773017e 0x4c4c58af3105e 0x432985b10b82) (w 0x15ec29e8007002e 0x382009c3d5001a 0x26b45b188311682 0x4444280190cfa))) (q (q (w 0x5c00a80010ca6 0x342bd853d000e 0x40f0801307aa 0x20cc00a400d800e) (w 0xa0c09780148027 0x740138b63002f 0x2c47d400d801a 0xc3458e9301fe)) (q (w 0x43ab800d1312 0x1c442800f1d2a 0x12c49b400b8022 0x1d5c00689890016) (w 0x4a003c001000e 0x22005c98b005a 0x15da004c0070612 0x110422b8385004a))))) (q (q (q (w 0x540ac80150002 0x3e1778006801b 0x4fc597849900e5 0x29e4111800f160e) (w 0x342bd867d105e 0x194c1ea80050906 0x2c00480150002 0x126400a40059946)) (q (w 0x34424180890056 0x541ea8af30026 0x2c00280010ca6 0x5c00940059946) (w 0x160088885000a 0x40018303000d 0xc1bc80048007 0x1f92002c9c10007))) (q (q (w 0xe1400d83871b5a 0xc3ab82f916c6 0x1d5a003c0050002 0x2e0008003183a) (w 0xc17d80091271 0x1415a866d0016 0x1c00080030eae 0x3830aba)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h64 h66 h73 h81 h82 h113 h116 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1148 7),Z4140,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 Z1939 101),Z2841⟩,⟨⟨(R u71 Z368 71),Z3920,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1340 u82 82) u94 94) u122 122),(R u44 Z2228 44),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨Z680,Z3989,Z680,Z680⟩,(R u30 Z1515 30),Z2401,Z3310⟩,⟨⟨Z879,Z4060,Z879,Z879⟩,(R u37 (R u1 Z1678 1) 37),Z2652,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1189,Z4156,Z1189,Z1189⟩,Z2033,Z2889⟩,⟨⟨Z460,Z3938,Z460,Z460⟩,Z1390,Z2276,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z739 71),Z4008,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1563,Z2444,Z3333⟩,⟨⟨Z943,Z4080,Z943,Z943⟩,(R Z1763 u66 66),(R u37 Z2716 37),Z3601⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3873,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1217,(R u121 Z2093 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z515,Z3954,Z515,Z515⟩,Z1433,Z2343,(R Z3233 u64 64)⟩,⟨⟨Z775,Z4027,Z775,Z775⟩,Z1586,(R u57 Z2497 57),Z3397⟩,⟨⟨Z1002,Z4098,Z1002,Z1002⟩,Z1857,Z2770,Z3644⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3900,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1248 57),Z2170,(R u57 Z3013 57)⟩,⟨⟨Z580,Z3972,Z580,Z580⟩,(R Z1496 u94 94),Z2370,Z3294⟩,⟨⟨Z799,Z4044,Z799,Z799⟩,Z1639,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3491⟩,⟨⟨(R u30 Z1094 30),Z4118,(R u30 Z1094 30),(R u30 Z1094 30)⟩,(R u101 Z1898 101),Z2800,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3787,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R u71 Z1163 71),Z4144,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u37 (R u7 Z1971 7) 37),Z2856⟩,⟨⟨(R u1 Z389 1),Z3924,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1363 u28 28),(R u44 Z2232 44),Z3105⟩,⟨⟨(R Z701 u94 94),Z3993,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1519 30),Z2415,Z3314⟩,⟨⟨Z885,Z4065,Z885,Z885⟩,Z1712,Z2656,Z3568⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z1195,Z4160,Z1195,Z1195⟩,Z2054,Z2909⟩,⟨⟨Z485,Z3942,Z485,Z485⟩,Z1421,(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z746 71),Z4012,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1568,Z2464,Z3339⟩,⟨⟨Z961,Z4086,Z961,Z961⟩,Z1799,(R u101 Z2742 101),Z3613⟩⟩,⟨⟨⟨Z293,Z3877,Z293,Z293⟩,Z1222,Z2126,(R u121 Z2940 121)⟩,⟨⟨Z538,Z3958,Z538,Z538⟩,Z1437,Z2348,Z3246⟩,⟨⟨Z780,Z4031,Z780,Z780⟩,Z1591,Z2541,Z3427⟩,⟨⟨(R Z1021 u116 116),Z4105,(R Z1021 u116 116),(R Z1021 u116 116)⟩,(R (R Z1869 u108 108) u116 116),Z2780,Z3661⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3905,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1265 121),(R u44 Z2179 44),(R u121 Z3027 121)⟩,⟨⟨(R Z595 u108 108),Z3976,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u30 Z1503 30),Z2375,Z3298⟩,⟨⟨Z803,Z4048,Z803,Z803⟩,Z1649,Z2618,Z3508⟩,⟨⟨Z1118,Z4124,Z1118,Z1118⟩,(R u37 Z1906 37),Z2807,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),Z4148,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u101 (R u71 Z1997 71) 101),(R Z2880 u64 64)⟩,⟨⟨Z443,Z3928,Z443,Z443⟩,Z1369,(R u44 Z2236 44),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z710 7),Z3997,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1525 30),Z2427,Z3319⟩,⟨⟨Z919,Z4071,Z919,Z919⟩,Z1729,Z2660,Z3574⟩⟩,⟨⟨⟨Z160,Z3859,Z160,Z160⟩,⟨Z1200,Z4164,Z1200,Z1200⟩,Z2058,(R u57 Z2920 57)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3946,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1425,(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨⟨Z754,Z4017,Z754,Z754⟩,Z1574,(R Z2482 u108 108),Z3359⟩,⟨⟨Z970,Z4090,Z970,Z970⟩,Z1818,Z2758,Z3617⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3882,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1226,(R Z2142 u58 58),Z2999⟩,⟨⟨Z546,Z3962,Z546,Z546⟩,Z1441,Z2359,Z3259⟩,⟨⟨Z788,Z4035,Z788,Z788⟩,Z1597,(R Z2563 u58 58),Z3443⟩,⟨⟨(R Z1046 u5 5),Z4109,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1882 37),Z2788,Z3670⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3909,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1288,(R Z2219 u108 108),(R u121 Z3037 121)⟩,⟨⟨(R Z621 u5 5),Z3980,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1507 30),Z2379,Z3302⟩,⟨⟨Z833,Z4052,Z833,Z833⟩,(R Z1655 u94 94),(R (R Z2643 u113 113) u116 116),Z3514⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z4132,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,(R u37 Z1913 37),Z2815,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1177,Z4152,Z1177,Z1177⟩,Z2025,(R Z2884 u64 64)⟩,⟨⟨Z456,Z3932,Z456,Z456⟩,Z1377,(R u44 Z2240 44),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z723 7),Z4003,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1558,Z2435,Z3324⟩,⟨⟨Z932,Z4075,Z932,Z932⟩,Z1752,Z2664,Z3589⟩⟩,⟨⟨⟨Z185,Z3863,Z185,Z185⟩,Z1209,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨Z503,Z3950,Z503,Z503⟩,Z1429,Z2333,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z768,Z4021,Z768,Z768⟩,Z1582,(R Z2486 u108 108),Z3385⟩,⟨⟨Z993,Z4094,Z993,Z993⟩,Z1831,Z2766,Z3632⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3895,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1235,(R (R Z2166 u108 108) u122 122),(R u57 Z3003 57)⟩,⟨⟨(R u44 Z564 44),Z3966,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1473,Z2366,Z3263⟩,⟨⟨Z795,Z4040,Z795,Z795⟩,Z1606,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3472⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z4113,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u101 Z1890 101),Z2794,Z3692⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3914,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1336 u82 82) u94 94) u122 122),(R u44 Z2224 44),(R u121 Z3041 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3984,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u30 Z1511 30),Z2385,Z3306⟩,⟨⟨Z875,Z4056,Z875,Z875⟩,Z1659,Z2648,Z3524⟩,⟨⟨(R u7 Z1137 7),Z4136,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u101 Z1935 101),Z2832,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1149 7),Z4141,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u101 Z1940 101),Z2843⟩,⟨⟨(R u71 Z369 71),Z3921,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1341,(R u44 Z2229 44),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z685,Z3990,Z685,Z685⟩,(R u30 Z1516 30),Z2404,Z3311⟩,⟨⟨Z880,Z4061,Z880,Z880⟩,(R u101 (R u65 Z1692 65) 101),Z2653,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1191,Z4157,Z1191,Z1191⟩,Z2048,Z2901⟩,⟨⟨Z478,Z3939,Z478,Z478⟩,Z1391,(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z740 71),Z4009,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1564,(R u44 Z2446 44),Z3335⟩,⟨⟨Z948,Z4083,Z948,Z948⟩,Z1765,Z2722,Z3602⟩⟩,⟨⟨⟨Z247,Z3874,Z247,Z247⟩,Z1219,(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨⟨Z525,Z3955,Z525,Z525⟩,Z1434,Z2344,(R Z3234 u64 64)⟩,⟨⟨Z776,Z4028,Z776,Z776⟩,Z1588,(R u57 Z2499 57),Z3408⟩,⟨⟨(R Z1017 u82 82),Z4099,(R Z1017 u82 82),(R Z1017 u82 82)⟩,(R (R Z1865 u108 108) u116 116),Z2771,Z3645⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3902,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1250 57),(R u44 Z2171 44),(R u57 Z3014 57)⟩,⟨⟨Z586,Z3973,Z586,Z586⟩,(R Z1497 u94 94),Z2371,Z3295⟩,⟨⟨Z800,Z4045,Z800,Z800⟩,Z1640,Z2594,Z3501⟩,⟨⟨Z1099,Z4120,Z1099,Z1099⟩,(R u101 Z1899 101),Z2802,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),Z4145,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u37 (R u7 Z1973 7) 37),Z2858⟩,⟨⟨(R u1 Z402 1),Z3925,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1364 u28 28),(R u44 Z2233 44),(R u57 Z3106 57)⟩,⟨⟨(R Z702 u94 94),Z3994,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1520 30),Z2418,Z3315⟩,⟨⟨Z889,Z4066,Z889,Z889⟩,Z1724,Z2657,Z3569⟩⟩,⟨⟨⟨Z153,Z3841,Z153,Z153⟩,⟨Z1197,Z4161,Z1197,Z1197⟩,Z2055,(R Z2910 u116 116)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3943,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1422,(R u101 Z2307 101),Z3158⟩,⟨⟨(R u71 Z748 71),Z4013,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,Z2465,Z3351⟩,⟨⟨(R Z964 u81 81),Z4087,(R Z964 u81 81),(R Z964 u81 81)⟩,Z1813,Z2753,Z3614⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3879,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1223,(R u44 Z2128 44),(R u121 Z2941 121)⟩,⟨⟨(R Z540 u73 73),Z3959,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1438,Z2351,Z3253⟩,⟨⟨Z782,Z4032,Z782,Z782⟩,Z1592,Z2547,Z3430⟩,⟨⟨(R (R Z1022 u82 82) u116 116),Z4106,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,(R (R Z1870 u108 108) u116 116),Z2781,Z3663⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3906,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1268 121),Z2188,(R u121 Z3028 121)⟩,⟨⟨(R Z596 u108 108),Z3977,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u30 Z1504 30),Z2376,Z3299⟩,⟨⟨Z804,Z4049,Z804,Z804⟩,Z1650,Z2619,Z3509⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z4125,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,(R u37 Z1907 37),Z2808,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),Z4149,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u101 (R u71 Z1999 71) 101),(R Z2881 u64 64)⟩,⟨⟨Z446,Z3929,Z446,Z446⟩,Z1372,(R u44 Z2237 44),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z713 7),Z3998,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1553,Z2430,Z3321⟩,⟨⟨Z922,Z4072,Z922,Z922⟩,Z1732,Z2661,Z3575⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨Z1201,Z4165,Z1201,Z1201⟩,Z2060,(R u57 Z2921 57)⟩,⟨⟨Z493,Z3947,Z493,Z493⟩,Z1426,(R u101 Z2317 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z758,Z4018,Z758,Z758⟩,Z1577,(R Z2483 u108 108),Z3380⟩,⟨⟨Z971,Z4091,Z971,Z971⟩,Z1822,Z2760,Z3618⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3883,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1228,Z2152,(R u57 Z3000 57)⟩,⟨⟨Z548,Z3963,Z548,Z548⟩,Z1444,Z2361,Z3260⟩,⟨⟨Z790,Z4036,Z790,Z790⟩,Z1600,(R Z2565 u58 58),Z3469⟩,⟨⟨(R Z1047 u5 5),Z4110,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u37 Z1885 37),Z2790,Z3689⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3910,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1305 30),(R Z2220 u108 108),(R u121 Z3038 121)⟩,⟨⟨Z628,Z3981,Z628,Z628⟩,(R u30 Z1508 30),Z2380,Z3303⟩,⟨⟨Z865,Z4053,Z865,Z865⟩,(R Z1656 u94 94),(R (R Z2644 u113 113) u116 116),Z3515⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z4133,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,(R u101 Z1932 101),Z2821,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,Z4153,Z1182,Z1182⟩,Z2027,(R Z2885 u64 64)⟩,⟨⟨Z457,Z3934,Z457,Z457⟩,Z1384,(R u44 Z2241 44),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z725 7),Z4004,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1559,(R u44 Z2436 44),Z3325⟩,⟨⟨Z935,Z4076,Z935,Z935⟩,Z1755,Z2665,Z3591⟩⟩,⟨⟨⟨Z186,Z3864,Z186,Z186⟩,Z1210,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨Z505,Z3951,Z505,Z505⟩,Z1430,Z2335,Z3211⟩,⟨⟨Z770,Z4022,Z770,Z770⟩,Z1583,(R Z2487 u108 108),Z3386⟩,⟨⟨(R Z994 u28 28),Z4095,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u44 Z1833 44),Z2767,Z3633⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3896,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1239 57),(R (R Z2167 u108 108) u122 122),(R u57 Z3010 57)⟩,⟨⟨(R Z567 u28 28),Z3967,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1487,Z2367,Z3291⟩,⟨⟨Z796,Z4041,Z796,Z796⟩,(R u30 Z1608 30),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3475⟩,⟨⟨Z1076,Z4114,Z1076,Z1076⟩,(R u101 Z1891 101),Z2797,Z3696⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3915,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1337 u94 94) u122 122),(R u44 Z2225 44),Z3052⟩,⟨⟨Z652,Z3985,Z652,Z652⟩,(R u30 Z1512 30),Z2388,Z3307⟩,⟨⟨Z876,Z4057,Z876,Z876⟩,(R u37 (R u1 Z1666 1) 37),Z2649,Z3534⟩,⟨⟨(R u7 Z1139 7),Z4137,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u101 Z1936 101),Z2833,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1158 71),Z4142,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u101 Z1941 101),Z2850⟩,⟨⟨(R u71 Z370 71),Z3922,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1358,(R u44 Z2230 44),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨Z696,Z3991,Z696,Z696⟩,(R u30 Z1517 30),Z2411,Z3312⟩,⟨⟨Z882,Z4063,Z882,Z882⟩,(R u101 (R u65 Z1698 65) 101),Z2654,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1193,Z4158,Z1193,Z1193⟩,Z2051,(R Z2907 u116 116)⟩,⟨⟨Z479,Z3940,Z479,Z479⟩,Z1392,(R u37 Z2285 37),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z742 71),Z4010,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1565,(R Z2459 u64 64),Z3337⟩,⟨⟨Z950,Z4084,Z950,Z950⟩,Z1773,(R u101 Z2729 101),Z3604⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3875,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1220,(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨⟨Z526,Z3956,Z526,Z526⟩,Z1435,Z2345,(R Z3235 u64 64)⟩,⟨⟨Z777,Z4029,Z777,Z777⟩,Z1589,(R u57 Z2503 57),Z3424⟩,⟨⟨(R (R Z1018 u82 82) u116 116),Z4100,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,(R Z1866 u108 108),Z2777,Z3649⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3903,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1251 57),(R u44 Z2175 44),(R u57 Z3015 57)⟩,⟨⟨Z593,Z3974,Z593,Z593⟩,(R u30 Z1501 30),Z2373,Z3296⟩,⟨⟨Z801,Z4046,Z801,Z801⟩,Z1641,Z2615,Z3505⟩,⟨⟨Z1105,Z4122,Z1105,Z1105⟩,(R u101 Z1901 101),Z2804,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3792,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),Z4146,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u37 (R u7 Z1974 7) 37),Z2859⟩,⟨⟨Z410,Z3926,Z410,Z410⟩,(R Z1365 u28 28),(R u44 Z2234 44),(R u57 Z3110 57)⟩,⟨⟨(R Z704 u94 94),Z3995,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1521 30),Z2420,Z3317⟩,⟨⟨Z917,Z4067,Z917,Z917⟩,Z1726,Z2658,Z3570⟩⟩,⟨⟨⟨Z155,Z3854,Z155,Z155⟩,⟨Z1198,Z4162,Z1198,Z1198⟩,Z2056,(R Z2911 u116 116)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3944,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1423,(R u101 Z2310 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4014,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1571,Z2475,Z3352⟩,⟨⟨(R Z966 u81 81),Z4088,(R Z966 u81 81),(R Z966 u81 81)⟩,Z1814,Z2754,Z3615⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3880,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1224,(R u44 Z2132 44),(R u121 Z2944 121)⟩,⟨⟨(R Z541 u73 73),Z3960,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1439,Z2356,Z3257⟩,⟨⟨Z785,Z4033,Z785,Z785⟩,Z1594,Z2548,Z3433⟩,⟨⟨Z1023,Z4107,Z1023,Z1023⟩,(R u37 Z1874 37),Z2783,Z3665⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3907,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1274 121),(R Z2217 u108 108),(R u121 Z3029 121)⟩,⟨⟨(R Z597 u108 108),Z3978,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u30 Z1505 30),Z2377,Z3300⟩,⟨⟨(R u1 Z814 1),Z4050,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1653 u94 94),(R (R Z2641 u113 113) u116 116),Z3510⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z4128,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,(R u37 Z1908 37),Z2811,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1174 71),Z4150,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u101 (R u71 Z2000 71) 101),Z2882⟩,⟨⟨Z450,Z3930,Z450,Z450⟩,Z1374,(R u44 Z2238 44),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z714 7),Z3999,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1554,Z2432,Z3322⟩,⟨⟨Z924,Z4073,Z924,Z924⟩,Z1734,Z2662,Z3577⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,⟨Z1202,Z4167,Z1202,Z1202⟩,Z2061,(R u57 Z2922 57)⟩,⟨⟨Z496,Z3948,Z496,Z496⟩,Z1427,Z2329,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z761,Z4019,Z761,Z761⟩,Z1580,(R Z2484 u108 108),Z3382⟩,⟨⟨(R Z991 u28 28),Z4092,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1825,Z2764,Z3619⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3884,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1231,Z2161,(R u57 Z3001 57)⟩,⟨⟨Z551,Z3964,Z551,Z551⟩,Z1445,Z2362,Z3261⟩,⟨⟨Z791,Z4037,Z791,Z791⟩,Z1603,(R Z2566 u58 58),Z3470⟩,⟨⟨Z1051,Z4111,Z1051,Z1051⟩,(R u37 (R Z1888 u5 5) 37),Z2792,Z3690⟩⟩,⟨⟨⟨Z360,Z3912,Z360,Z360⟩,(R (R Z1312 u28 28) u58 58),(R Z2221 u108 108),(R u121 Z3039 121)⟩,⟨⟨Z635,Z3982,Z635,Z635⟩,(R u30 Z1509 30),Z2381,Z3304⟩,⟨⟨Z868,Z4054,Z868,Z868⟩,Z1657,(R Z2645 u116 116),Z3519⟩,⟨⟨Z1129,Z4134,Z1129,Z1129⟩,(R u101 Z1933 101),Z2824,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1186,Z4154,Z1186,Z1186⟩,Z2028,Z2887⟩,⟨⟨Z458,Z3935,Z458,Z458⟩,Z1388,(R u44 Z2242 44),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z733 71),Z4005,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1560,Z2437,Z3327⟩,⟨⟨Z938,Z4077,Z938,Z938⟩,(R Z1760 u66 66),Z2666,Z3598⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,Z1212,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨Z509,Z3952,Z509,Z509⟩,Z1431,Z2341,Z3225⟩,⟨⟨Z772,Z4025,Z772,Z772⟩,Z1584,(R u57 Z2490 57),Z3388⟩,⟨⟨(R Z995 u28 28),Z4096,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1848,Z2768,Z3635⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3898,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1242 57),(R Z2168 u122 122),(R u57 Z3011 57)⟩,⟨⟨Z574,Z3968,Z574,Z574⟩,(R Z1494 u94 94),Z2368,Z3292⟩,⟨⟨Z797,Z4042,Z797,Z797⟩,(R (R Z1631 u28 28) u64 64),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3479⟩,⟨⟨(R u30 Z1087 30),Z4115,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u101 Z1892 101),Z2798,Z3701⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3916,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1338 u82 82) u122 122),(R u44 Z2226 44),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨(R u30 Z664 30),Z3986,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1513 30),Z2392,Z3308⟩,⟨⟨Z877,Z4058,Z877,Z877⟩,(R u37 (R u1 Z1672 1) 37),Z2650,Z3545⟩,⟨⟨(R u7 Z1145 7),Z4138,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 Z1937 101),Z2837,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u71 Z1161 71),Z4143,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u37 (R u7 Z1962 7) 37),Z2855⟩,⟨⟨Z386,Z3923,Z386,Z386⟩,(R Z1362 u28 28),(R u44 Z2231 44),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z699 u94 94),Z3992,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1518 30),Z2414,Z3313⟩,⟨⟨Z884,Z4064,Z884,Z884⟩,(R u101 (R u65 Z1703 65) 101),Z2655,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1194,Z4159,Z1194,Z1194⟩,Z2052,(R Z2908 u116 116)⟩,⟨⟨Z482,Z3941,Z482,Z482⟩,Z1393,(R u37 Z2291 37),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z745 71),Z4011,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1566,Z2463,Z3338⟩,⟨⟨Z952,Z4085,Z952,Z952⟩,Z1787,(R u101 Z2736 101),Z3610⟩⟩,⟨⟨⟨Z287,Z3876,Z287,Z287⟩,Z1221,Z2117,(R u121 Z2938 121)⟩,⟨⟨Z529,Z3957,Z529,Z529⟩,Z1436,Z2346,(R Z3236 u64 64)⟩,⟨⟨Z778,Z4030,Z778,Z778⟩,Z1590,Z2511,Z3425⟩,⟨⟨(R (R Z1020 u82 82) u116 116),Z4102,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,(R (R Z1868 u108 108) u116 116),Z2778,Z3651⟩⟩,⟨⟨⟨Z334,Z3904,Z334,Z334⟩,(R u57 Z1254 57),(R u44 Z2177 44),(R u121 Z3026 121)⟩,⟨⟨(R Z594 u108 108),Z3975,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u30 Z1502 30),Z2374,Z3297⟩,⟨⟨Z802,Z4047,Z802,Z802⟩,Z1642,Z2616,Z3506⟩,⟨⟨Z1112,Z4123,Z1112,Z1112⟩,(R u101 (R Z1904 u69 69) 101),Z2806,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),Z4147,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u101 (R u71 Z1988 71) 101),Z2863⟩,⟨⟨Z440,Z3927,Z440,Z440⟩,(R Z1366 u28 28),(R u44 Z2235 44),(R u57 Z3111 57)⟩,⟨⟨Z705,Z3996,Z705,Z705⟩,(R u30 Z1524 30),Z2424,Z3318⟩,⟨⟨Z918,Z4070,Z918,Z918⟩,Z1728,Z2659,Z3572⟩⟩,⟨⟨⟨Z158,Z3858,Z158,Z158⟩,⟨Z1199,Z4163,Z1199,Z1199⟩,Z2057,(R u57 Z2919 57)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3945,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1424,(R u101 Z2311 101),Z3198⟩,⟨⟨(R u71 Z751 71),Z4016,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1572,Z2476,Z3353⟩,⟨⟨(R Z969 u81 81),Z4089,(R Z969 u81 81),(R Z969 u81 81)⟩,Z1817,Z2757,Z3616⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3881,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1225,Z2135,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R Z545 u73 73),Z3961,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1440,Z2358,Z3258⟩,⟨⟨Z787,Z4034,Z787,Z787⟩,Z1595,(R Z2562 u58 58),Z3437⟩,⟨⟨(R Z1044 u5 5),Z4108,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u37 Z1875 37),Z2784,Z3666⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3908,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1282 u73 73) u81 81),(R Z2218 u108 108),(R u121 Z3036 121)⟩,⟨⟨(R Z598 u108 108),Z3979,(R Z598 u108 108),(R Z598 u108 108)⟩,(R u30 Z1506 30),Z2378,Z3301⟩,⟨⟨(R u1 Z817 1),Z4051,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1654 u94 94),(R (R Z2642 u113 113) u116 116),Z3512⟩,⟨⟨(R Z1126 u94 94),Z4131,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u37 Z1910 37),Z2813,Z3757⟩⟩⟩,⟨⟨⟨⟨Z61,Z3824,Z61,Z61⟩,⟨(R u71 Z1175 71),Z4151,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2011,(R Z2883 u64 64)⟩,⟨⟨Z454,Z3931,Z454,Z454⟩,Z1375,(R u44 Z2239 44),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z722 7),Z4001,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1557,Z2434,Z3323⟩,⟨⟨Z926,Z4074,Z926,Z926⟩,Z1749,Z2663,Z3579⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,Z1203,Z2064,(R u57 Z2923 57)⟩,⟨⟨Z499,Z3949,Z499,Z499⟩,Z1428,Z2332,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z764,Z4020,Z764,Z764⟩,Z1581,Z2485,Z3384⟩,⟨⟨(R Z992 u28 28),Z4093,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u44 Z1827 44),Z2765,Z3620⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3886,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1233,(R (R Z2164 u108 108) u122 122),(R u57 Z3002 57)⟩,⟨⟨(R u44 Z555 44),Z3965,(R u44 Z555 44),(R u44 Z555 44)⟩,Z1447,Z2365,Z3262⟩,⟨⟨Z794,Z4038,Z794,Z794⟩,Z1605,(R Z2567 u58 58),Z3471⟩,⟨⟨Z1058,Z4112,Z1058,Z1058⟩,(R u101 Z1889 101),Z2793,Z3691⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3913,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1317,Z2222,(R u121 Z3040 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3983,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u30 Z1510 30),Z2382,Z3305⟩,⟨⟨Z873,Z4055,Z873,Z873⟩,(R Z1658 u94 94),(R Z2646 u113 113),Z3522⟩,⟨⟨(R u7 Z1135 7),Z4135,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u101 Z1934 101),Z2829,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1187,Z4155,Z1187,Z1187⟩,Z2031,Z2888⟩,⟨⟨Z459,Z3936,Z459,Z459⟩,Z1389,(R u44 Z2243 44),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z736 71),Z4007,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1562,(R u44 Z2440 44),Z3328⟩,⟨⟨Z940,Z4078,Z940,Z940⟩,(R Z1761 u66 66),Z2667,Z3599⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3868,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1213,Z2086,(R u57 Z2927 57)⟩,⟨⟨Z512,Z3953,Z512,Z512⟩,Z1432,Z2342,(R Z3232 u64 64)⟩,⟨⟨Z774,Z4026,Z774,Z774⟩,Z1585,(R u57 Z2493 57),Z3390⟩,⟨⟨(R Z996 u28 28),Z4097,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1851,Z2769,Z3639⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3899,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1245 57),(R (R Z2169 u108 108) u122 122),(R u57 Z3012 57)⟩,⟨⟨Z577,Z3971,Z577,Z577⟩,(R Z1495 u94 94),Z2369,Z3293⟩,⟨⟨Z798,Z4043,Z798,Z798⟩,Z1637,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3486⟩,⟨⟨(R u30 Z1091 30),Z4117,(R u30 Z1091 30),(R u30 Z1091 30)⟩,(R u101 Z1895 101),Z2799,Z3708⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3919,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),(R u44 Z2227 44),(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨(R u30 Z668 30),Z3987,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u30 Z1514 30),Z2394,Z3309⟩,⟨⟨Z878,Z4059,Z878,Z878⟩,(R u37 (R u1 Z1677 1) 37),Z2651,Z3546⟩,⟨⟨(R u7 Z1146 7),Z4139,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u101 Z1938 101),Z2839,Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
