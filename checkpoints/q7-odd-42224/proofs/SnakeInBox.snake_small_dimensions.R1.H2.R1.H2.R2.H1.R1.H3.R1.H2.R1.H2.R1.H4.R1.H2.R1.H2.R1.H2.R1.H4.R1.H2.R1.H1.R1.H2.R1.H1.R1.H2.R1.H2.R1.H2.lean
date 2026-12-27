import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 117657945423896) (lf 286725) (lf 286725)) (lf 55528894341157) (lf 48933166964805) (lf 132507057627309)) (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (lf 1062946280693907620) (lf 5704933395) (lf 3318163)) (node (node (lf 7822230218758660702340) (lf 15301640271) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 34638307680279) (lf 6241869851) (lf 3375425)) (node (lf 85837127663780156267462668) (lf 35738356244535) (lf 123709890896033) (lf 3359091))) (node (node (node (lf 78582687194285503361908741) (lf 13892812828) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540203047) (lf 1695949) (lf 16175194349)) (node (node (lf 10805715081) (lf 125356808634426) (lf 10805715081) (lf 10805715081)) (lf 16040468655) (lf 120960776315028) (lf 3211535)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 3825655861) (lf 51132995575837) (lf 3342667)) (node (lf 2080595991) (lf 140200551833775) (lf 1603340847750594596) (lf 3441021))) (node (node (node (lf 1368199) (lf 11543371820) (lf 1368199) (lf 1368199)) (lf 1351817) (lf 14027432133) (lf 2089195)) (node (node (lf 29139004465171) (lf 138551351017536) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 53332287348821) (lf 3522841)) (node (node (lf 84122774184073) (lf 138553901154406) (lf 84122774184073) (lf 84122774184073)) (lf 12416622745) (lf 139103053717709) (lf 3539287)) (node (lf 35736342732825) (lf 106115624206496) (lf 1974501) (lf 12483354682))) (node (node (node (lf 9887797121270329483268) (lf 13893009460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064422562) (lf 1827023) (lf 140203773386943)) (node (node (lf 99516339626131) (lf 17047249022) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 6510288921) (lf 3391797)) (node (lf 32437539397651) (lf 33539064504349) (lf 140202833862815) (lf 3408231)) (node (lf 123705863905425) (lf 117111747322053) (lf 59930565189677) (lf 1966087)))) (node (node (node (node (lf 1335429) (lf 16107372568) (lf 1335429) (lf 1335429)) (lf 10773348923200854310916) (lf 12101460473106039095304) (lf 9298226494919463764140)) (node (node (lf 1433735) (lf 16107618358) (lf 1433735) (lf 1433735)) (lf 1062946280693858444) (lf 1744981) (lf 3449251)) (node (node (lf 30238247673875) (lf 1966287) (lf 30238247673875) (lf 30238247673875)) (lf 11437233557518980268054) (lf 1810651) (lf 3547567)) (node (lf 121506840682651) (lf 106115691405495) (lf 1013431976714764448) (lf 3252619))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 12282290339) (lf 1794255) (lf 132507191877809)) (node (node (lf 7674638256168252833928) (lf 139650460008506) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 47834326425623) (lf 3358995)) (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 35737953542169) (lf 123709890978005) (lf 3342673)) (node (lf 10805829787) (lf 1581121) (lf 129757741613220) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 123156845821996) (lf 40133852274697) (lf 40133852274697)) (lf 32438747504683) (lf 14832738501) (lf 1794235)) (node (node (lf 29139004497941) (lf 1695939) (lf 29139004497941) (lf 29139004497941)) (lf 16174817457) (lf 6510288983) (lf 3522845)) (node (node (lf 101715631349911) (lf 139654889193596) (lf 101715631349911) (lf 101715631349911)) (lf 11584834534455804051482) (lf 9298167940976811344076) (lf 3211615)) (node (lf 106113677910173) (lf 581699) (lf 1925227) (lf 13422878792))) (node (node (node (lf 112711552868493) (lf 125356405981236) (lf 112711552868493) (lf 112711552868493)) (lf 59927477723173) (lf 12396644407632502292496) (lf 1040481)) (node (node (lf 99516339658901) (lf 117661166649416) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 119311441764505) (lf 3522869)) (node (lf 87421711769747) (lf 68723570860061) (lf 9371950412022486253726) (lf 3539303)) (node (lf 1335331) (lf 125908377182341) (lf 13429720636300764741676) (lf 17046757502)))) (node (node (node (node (lf 1335443) (lf 98966515908636) (lf 1335443) (lf 1335443)) (lf 12148121765) (lf 14564335817) (lf 13503584176538449985582)) (node (node (lf 927837191354318982) (lf 12482797626) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 12544200349672429731860) (lf 3547567)) (node (node (lf 47832447000599) (lf 17047347326) (lf 47832447000599) (lf 47832447000599)) (lf 104465954168998) (lf 53332555816989) (lf 3408201)) (node (lf 121506572181645) (lf 106115691372719) (lf 6913040483) (lf 3449251))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 1053962173398220994) (lf 811059)) (node (node (lf 10134659219) (lf 12885549120) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 12617996333166656798742) (lf 3227927)) (node (node (lf 1253401) (lf 16107962464) (lf 1253401) (lf 1253401)) (lf 106115288719541) (lf 121510733455517) (lf 3424597)) (node (lf 12819095707) (lf 4362575905) (lf 1612345298024710182) (lf 10470088732))) (node (node (node (lf 10268778629) (lf 138550008840236) (lf 10268778629) (lf 10268778629)) (lf 58827831894059) (lf 14832738445) (lf 68726792364093)) (node (node (lf 46732801155093) (lf 14362894422) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 5973401625) (lf 3522851)) (node (lf 6789122479188201341064) (lf 105015911211163) (lf 1826911) (lf 3514795)) (node (lf 123708011454623) (lf 1630403) (lf 7449960491) (lf 14228185172))) (node (node (node (lf 918828891648401540) (lf 139650057355316) (lf 918828891648401540) (lf 918828891648401540)) (lf 90673421238059478307651596) (lf 132506252353737) (lf 794689)) (node (node (lf 117110136316053) (lf 16107765832) (lf 117110136316053) (lf 117110136316053)) (lf 101167217803412) (lf 123709622493385) (lf 3473719)) (node (lf 981886983952629915) (lf 35738221912093) (lf 106389051217826615441096736) (lf 3309933)) (node (lf 11476967587) (lf 1630279) (lf 132507057873069) (lf 100065759117336)))) (node (node (node (node (lf 872488965) (lf 10469531676) (lf 872488965) (lf 872488965)) (lf 15369281669) (lf 876623) (lf 140203773452463)) (node (node (lf 3288473609) (lf 13893058618) (lf 3288473609) (lf 3288473609)) (lf 7449600047) (lf 121510599237781) (lf 3293449)) (node (node (lf 100615582834835) (lf 126458065109076) (lf 100615582834835) (lf 100615582834835)) (lf 104465886920854) (lf 68725987057749) (lf 3195211)) (node (lf 990879889489084556) (lf 140200686117023) (lf 6913024035) (lf 3187075))) (node (node (node (lf 319495) (lf 105564659515436) (lf 319495) (lf 319495)) (lf 11879637129) (lf 7315497029) (lf 2089213)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 122060287959190) (lf 3375385)) (node (node (lf 84628054252196339615170568) (lf 16107995236) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719513) (lf 123709890928797) (lf 3359063)) (node (lf 14966841503) (lf 106115691389089) (lf 16175128777) (lf 12080701492))) (node (node (node (lf 7379382255801213173892) (lf 105565196386356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 778319) (lf 69826438225983)) (node (node (lf 83418980840616371454885892) (lf 15436636262) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3691405347) (lf 5973385289) (lf 3309863)) (node (lf 7969822190145161576584) (lf 35738222026797) (lf 123710025195735) (lf 3457381)) (node (lf 106113677893777) (lf 55530236715013) (lf 1958123) (lf 15033491552))) (node (node (node (lf 647199) (lf 13087719478) (lf 647199) (lf 647199)) (lf 97318390292621) (lf 8855378520966094717072) (lf 3227907)) (node (node (lf 117110136283269) (lf 14228774996) (lf 117110136283269) (lf 117110136283269)) (lf 12148048020) (lf 977398781112287384) (lf 3391803)) (node (lf 51131384569877) (lf 68723570810925) (lf 123710025179297) (lf 3285391)) (node (lf 29140078338083) (lf 7896134315035445444742) (lf 132507057823949) (lf 109961363914776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123155503644696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357404677) (lf 40136939708425) (lf 139104127590605)) (node (node (lf 1433745) (lf 123157516910646) (lf 1433745) (lf 1433745)) (lf 8707655931444491223180) (lf 6107619411) (lf 3326211)) (node (node (lf 7822230220957683957892) (lf 15302516836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307581975) (lf 6107586587) (lf 3408193)) (node (lf 85837127663781805736230924) (lf 34638576148527) (lf 123709622460577) (lf 3391859))) (node (node (node (lf 9463472261) (lf 116558702215196) (lf 9463472261) (lf 9463472261)) (lf 10846928735012479320070) (lf 1679555) (lf 132507192107217)) (node (node (lf 11879456905) (lf 126456320278586) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 118761551593620) (lf 3244303)) (node (node (lf 100615985488019) (lf 125358687682646) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558553) (lf 68725718556701) (lf 3440973)) (node (lf 4228112411) (lf 140200551833759) (lf 1603336999258325028) (lf 3539325))) (node (node (node (lf 1630343) (lf 13892943916) (lf 1630343) (lf 1630343)) (lf 1515657) (lf 14832771277) (lf 2089179)) (node (node (lf 46731190509587) (lf 139650862661696) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607917) (lf 48934106603593) (lf 3244315)) (node (node (lf 101715094462613) (lf 139653412798566) (lf 101715094462613) (lf 101715094462613)) (lf 12953526425) (lf 121510330736797) (lf 3359067)) (node (lf 53328528777241) (lf 869299194036617376) (lf 1876169) (lf 12885426183))) (node (node (node (lf 95117487743109) (lf 116560312827956) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 1958095) (lf 140203706269886)) (node (node (lf 117108525670547) (lf 13422420040) (lf 117108525670547) (lf 117108525670547)) (lf 31339638579221) (lf 5973286937) (lf 3424565)) (node (lf 50031738724379) (lf 68723570860085) (lf 140202699612375) (lf 3424615)) (node (lf 123708011454617) (lf 117111478853765) (lf 68726792429645) (lf 1966215)))) (node (node (node (node (lf 1597573) (lf 138548666662936) (lf 1597573) (lf 1597573)) (lf 11611185315) (lf 12101460473106039078920) (lf 1957999)) (node (node (lf 1433759) (lf 138550679928886) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 51132995625029) (lf 3482023)) (node (node (lf 47830433718291) (lf 16912449615) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835849238) (lf 14832853147) (lf 3178821)) (node (lf 86322065875085) (lf 106115691405487) (lf 1013431976714698912) (lf 3375481))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 12282355879) (lf 1925327) (lf 16175177905)) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 12617996333166656897094) (lf 3522835)) (node (node (lf 6715326495144419672198) (lf 139652339056726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362543157) (lf 139103322218715) (lf 3342675)) (node (lf 10805829783) (lf 4362592317) (lf 1892455) (lf 3441023))) (node (node (node (lf 9739988966106397196292) (lf 125355869110316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 58827026571307) (lf 15906480325) (lf 2072701)) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (lf 16174686353) (lf 53332287348761) (lf 3178785)) (node (lf 119307817394327) (lf 11584834534455803985946) (lf 9298167940976811344028) (lf 3244383)) (node (lf 123705863954589) (lf 680003) (lf 7449976939) (lf 1105999))) (node (node (node (lf 95118293049477) (lf 126455917625396) (lf 95118293049477) (lf 95118293049477)) (lf 59926403915789) (lf 123709085556937) (lf 1040449)) (node (node (lf 117108525703317) (lf 123158724870216) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 123709622509769) (lf 3359031)) (node (lf 102815008792731) (lf 35738221977645) (lf 1843297) (lf 3359083)) (node (lf 2617548835) (lf 8412670172896167502018) (lf 13429788191944845393964) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (lf 11611185285) (lf 7969930299079227113608) (lf 140203907735787)) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 12544182333624451366932) (lf 3383707)) (node (node (lf 47832446984211) (lf 117661971955796) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168982) (lf 68725718605909) (lf 3457353)) (node (lf 720662262378037388) (lf 106115691372703) (lf 7181475939) (lf 3473785))) (node (node (node (lf 7231862348606289805445) (lf 98967589650476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 1679437) (lf 679987)) (node (node (lf 10403094675) (lf 13893107776) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 12617996332616565440534) (lf 3277079)) (node (node (lf 48929945346069) (lf 138553498501216) (lf 48929945346069) (lf 48929945346069)) (lf 12416639157) (lf 139103053766813) (lf 3473749)) (node (lf 14966579355) (lf 4362543153) (lf 130857387475110) (lf 11543085063))) (node (node (node (lf 10268844169) (lf 139649520484396) (lf 10268844169) (lf 10268844169)) (lf 96218878664867) (lf 15906480269) (lf 1711436585126035516)) (node (node (lf 46731190509573) (lf 15033983072) (lf 46731190509573) (lf 46731190509573)) (lf 3557187619) (lf 53332287332425) (lf 3178789)) (node (lf 7969714099905612644488) (lf 12550758555) (lf 69825498701911) (lf 3375461)) (node (lf 88521223381137) (lf 1613893) (lf 13355938164705535475754) (lf 14362001415))) (node (node (node (lf 918828892453732493) (lf 102266795671606) (lf 918828892453732493) (lf 918828892453732493)) (lf 90673421238057828838834188) (lf 123709085524113) (lf 3162371)) (node (node (lf 99516339626117) (lf 138551887888456) (lf 99516339626117) (lf 99516339626117)) (lf 12349513892) (lf 123709622493337) (lf 3506487)) (node (lf 981886983952621714) (lf 68723839311917) (lf 123710025212121) (lf 3162479)) (node (lf 11476983971) (lf 56630687899719) (lf 139104127639781) (lf 102264782405656)))) (node (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 876611) (lf 9372026984762366017742)) (node (node (lf 5435957257) (lf 116560715481146) (lf 5435957257) (lf 5435957257)) (lf 11879702699) (lf 121510330671253) (lf 3326217)) (node (node (lf 118207768879251) (lf 16107864148) (lf 118207768879251) (lf 118207768879251)) (lf 1515577) (lf 53332555767837) (lf 3244363)) (node (lf 990878240020267148) (lf 105015911309487) (lf 1876069) (lf 3219847))) (node (node (node (lf 581639) (lf 11543273516) (lf 581639) (lf 581639)) (lf 1515687) (lf 5167947789) (lf 2072811)) (node (node (lf 15944596496403) (lf 125357211287616) (lf 15944596496403) (lf 15944596496403)) (lf 12953460909) (lf 118761685827734) (lf 3408153)) (node (node (lf 84628054252200188107210760) (lf 138553766936676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416639129) (lf 139103322218701) (lf 3408215)) (node (lf 8191210140627843104918) (lf 869299194036617376) (lf 1974503) (lf 12214255623))) (node (node (node (lf 24740957921293) (lf 13087703092) (lf 24740957921293) (lf 24740957921293)) (lf 129205167038635) (lf 909391) (lf 1720444884026638398)) (node (node (lf 86321931657363) (lf 1966275) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 48933972287513) (lf 3326247)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 140202833862875) (lf 3506533)) (node (lf 123705863938193) (lf 55531042086981) (lf 1925291) (lf 15301640199))) (node (node (node (lf 647215) (lf 109963377180726) (lf 647215) (lf 647215)) (lf 130304007577771) (lf 8855446076609906966672) (lf 3252619)) (node (node (lf 6641530511650192507012) (lf 14362001487) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499191) (lf 1008925627905540248) (lf 3440955)) (node (lf 85835946946058649289785356) (lf 68723570810909) (lf 123710025113761) (lf 3309935)) (node (lf 55528357404707) (lf 8486430125394151096454) (lf 132507057823917) (lf 10201194520))))) (node (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 55528894275589) (lf 12101460473106039095364) (lf 139104127393965)) (node (node (lf 1695889) (lf 125356540198966) (lf 1695889) (lf 1695889)) (lf 1062946280693907596) (lf 5839151123) (lf 3350935)) (node (node (lf 7822230220957885309060) (lf 15436734566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11437260579666835947558) (lf 12765570287955625000986) (lf 3440961)) (node (lf 88521223397525) (lf 34638576148511) (lf 1013431976714764496) (lf 3506547))) (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (lf 10847144907794593103878) (lf 1794253) (lf 16175194321)) (node (node (lf 11879587985) (lf 16107651130) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 120960574849172) (lf 3260687)) (node (node (lf 118208171532435) (lf 126458199326806) (lf 118208171532435) (lf 118208171532435)) (lf 4362543159) (lf 68725718491165) (lf 3457357)) (node (lf 4228112407) (lf 7084410014100092207262) (lf 1603340847750348836) (lf 3359103))) (node (node (node (lf 1122313) (lf 116559775957036) (lf 1122313) (lf 1122313)) (lf 828759099600830600) (lf 15906513101) (lf 2089147)) (node (node (lf 46732801122323) (lf 13423370312) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833297) (lf 5973401685) (lf 3277083)) (node (node (lf 119307280507029) (lf 16913399932) (lf 119307280507029) (lf 119307280507029)) (lf 1531963) (lf 139103053717661) (lf 3244381)) (node (lf 87046201075363972919820304) (lf 106115221553312) (lf 1974473) (lf 12886007872))) (node (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 24741897609229) (lf 53331750395977) (lf 1040509)) (node (node (lf 117110136283283) (lf 13893173320) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782372) (lf 123709622509781) (lf 3473717)) (node (lf 32437673615379) (lf 33539064438813) (lf 8265145767599913156766) (lf 3457383)) (node (lf 123708011454609) (lf 125908377247941) (lf 68726792429613) (lf 16912449543)))) (node (node (node (node (lf 1204359) (lf 139648178307096) (lf 1204359) (lf 1204359)) (lf 12148056227) (lf 14027399365) (lf 61030076833839)) (node (node (lf 1695903) (lf 139650191573046) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 46734814781461) (lf 3514795)) (node (node (lf 30238650343447) (lf 16913129596) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 14967070875) (lf 3211591)) (node (lf 88521223348365) (lf 106115691405471) (lf 1013431976446263456) (lf 3408249))) (node (node (node (lf 11074183301) (lf 16107405340) (lf 11074183301) (lf 11074183301)) (lf 15503581351) (lf 1794243) (lf 1085498367919390896)) (node (node (lf 1812127763) (lf 13087801408) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 12617996333166656897046) (lf 3277077)) (node (node (lf 7895918115861830975622) (lf 125359358771296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825639449) (lf 123709890977949) (lf 3375445)) (node (lf 12819112095) (lf 4362592289) (lf 1612349146651181126) (lf 10201653272))) (node (node (node (lf 9740205138888510980100) (lf 126455380754476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 32438613270563) (lf 13758931085) (lf 8389501021)) (node (node (lf 29138736029701) (lf 14228676692) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607889) (lf 5973401673) (lf 3359011)) (node (lf 88520954912905) (lf 11584825526706189451290) (lf 9298154428528259072156) (lf 3318163)) (node (lf 106113677910169) (lf 811075) (lf 7315742763) (lf 1695879))) (node (node (node (lf 112711552966797) (lf 16107601972) (lf 112711552966797) (lf 112711552966797)) (lf 90671650296583557193433100) (lf 132506252353741) (lf 1024097)) (node (node (lf 99516071190661) (lf 125357748158536) (lf 99516071190661) (lf 99516071190661)) (lf 11363464596172608667668) (lf 123709622509721) (lf 3408183)) (node (lf 102814874558611) (lf 35738221977629) (lf 53332690051105) (lf 3441003)) (node (lf 2886000675) (lf 8412634141899923931268) (lf 132507057873125) (lf 94568200896536)))) (node (node (node (node (lf 1597603) (lf 102265050841116) (lf 1597603) (lf 1597603)) (lf 12148056197) (lf 647245) (lf 140203907735783)) (node (node (lf 1140957193) (lf 109963645616186) (lf 1140957193) (lf 1140957193)) (lf 4228243495) (lf 12544200349672429617172) (lf 3178761)) (node (node (lf 84023517438318590189256710) (lf 123159530176596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167352037526) (lf 51133398294557) (lf 3490121)) (node (lf 8117288054694580748428) (lf 140200686117047) (lf 6778806307) (lf 3506553))) (node (node (node (lf 73735) (lf 100067101294636) (lf 73735) (lf 73735)) (lf 12416508069) (lf 7315529805) (lf 203416228479026)) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 122060287959238) (lf 3293463)) (node (node (lf 31337759301641) (lf 139653010145376) (lf 31337759301641) (lf 31337759301641)) (lf 101717107974297) (lf 123709890928845) (lf 3490133)) (node (lf 12819095703) (lf 96716463925156082222497824) (lf 16175128805) (lf 11543830572))) (node (node (node (lf 110511187435657) (lf 100067638165556) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 663631) (lf 16980476124)) (node (node (lf 46732801187861) (lf 15301640259) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 6510288981) (lf 3211559)) (node (lf 7969822190145161576596) (lf 104466155389082) (lf 105784551419033653416149022) (lf 3391845)) (node (lf 106113677893785) (lf 55530505183301) (lf 1941739) (lf 14362402902))) (node (node (node (lf 918828892453707908) (lf 105565330604086) (lf 918828892453707908) (lf 918828892453707908)) (lf 90673421238059478307602444) (lf 132506252353681) (lf 3187075)) (node (node (lf 117108525670533) (lf 139651399532616) (lf 117108525670533) (lf 117108525670533)) (lf 12349513876) (lf 119311307448473) (lf 3522871)) (node (lf 1286173) (lf 68723839311901) (lf 123710025212113) (lf 3211631)) (node (lf 93469629776035) (lf 98530627489893313900199942) (lf 139104127639725) (lf 105563317338136)))) (node (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (lf 56628003266595) (lf 876635) (lf 8855513644349823500462)) (node (node (lf 10805715085) (lf 117660227125306) (lf 10805715085) (lf 10805715085)) (lf 11879702695) (lf 120960776315076) (lf 3244301)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558581) (lf 53332555702301) (lf 3260747)) (node (lf 990879889489035404) (lf 105015911309471) (lf 59930162520101) (lf 3391869))) (node (node (node (lf 1122439) (lf 13087637548) (lf 1122439) (lf 1122439)) (lf 1450149) (lf 7315628109) (lf 2072795)) (node (node (lf 29138736029715) (lf 126456722931776) (lf 29138736029715) (lf 29138736029715)) (lf 11879686289) (lf 122060220711062) (lf 3424537)) (node (node (lf 84628054252200188107194376) (lf 139653278580836) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12953526453) (lf 123709890863261) (lf 3473751)) (node (lf 1318945) (lf 106115624272048) (lf 1892553) (lf 12214919222))) (node (node (node (lf 24740957888517) (lf 109963242962996) (lf 24740957888517) (lf 24740957888517)) (lf 1053937981860438178) (lf 1712335) (lf 17114718399)) (node (node (lf 99516071190675) (lf 16912449603) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 5973385241) (lf 3522861)) (node (lf 1269787) (lf 68723839311931) (lf 140202833862871) (lf 3539301)) (node (lf 123708011454621) (lf 55531042021381) (lf 1941613) (lf 15301927012))) (node (node (node (lf 9961593105864873607174) (lf 12214460470) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 95119232770189) (lf 5839167571) (lf 3260675)) (node (node (lf 7822122132367603810436) (lf 14362992726) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638441930791) (lf 1008925627771322520) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 68723570745373) (lf 123709890961617) (lf 3342703)) (node (lf 55528894275619) (lf 8486466157489704943750) (lf 139104396091597) (lf 13892780056))))) (node (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 10773132750418740527108) (lf 12101460469257547055112) (lf 8855504637150434525356)) (node (node (lf 1302663) (lf 126456051843126) (lf 1302663) (lf 1302663)) (lf 1062944631225090188) (lf 102157552558725185994768402) (lf 3416479)) (node (node (lf 1237015) (lf 1966159) (lf 1237015) (lf 1237015)) (lf 11437260579666835947542) (lf 14967087323) (lf 3522881)) (node (lf 88521223397517) (lf 69823216705591) (lf 8302034753247350751392) (lf 3539315))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (lf 11745419427) (lf 1925325) (lf 16175194289)) (node (node (lf 14027071633) (lf 138550948364346) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 1761367) (lf 3293455)) (node (node (lf 118209782145171) (lf 16107880534) (lf 118209782145171) (lf 118209782145171)) (lf 3825655833) (lf 105181121531399715726917660) (lf 3178833)) (node (lf 6375596055) (lf 9371806279240076607646) (lf 15369543845) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 117659287601196) (lf 40133852209157) (lf 40133852209157)) (lf 1400875) (lf 14027432077) (lf 1925307)) (node (node (lf 15944596496389) (lf 1597519) (lf 15944596496389) (lf 15944596496389)) (lf 12953460881) (lf 48934106603545) (lf 3391773)) (node (node (lf 88520954929289) (lf 17047617662) (lf 88520954929289) (lf 88520954929289)) (lf 11584834534455804051498) (lf 139103053652125) (lf 3277149)) (node (lf 88521357631641) (lf 565315) (lf 131956832239816) (lf 1597575))) (node (node (node (lf 112710479126669) (lf 123157382692916) (lf 112710479126669) (lf 112710479126669)) (lf 59926403964965) (lf 53331750363153) (lf 8523849793)) (node (node (lf 86321931657349) (lf 116561655005256) (lf 86321931657349) (lf 86321931657349)) (lf 11363464596172608782356) (lf 119311441764553) (lf 3506485)) (node (lf 10404368998033204142098) (lf 68723570860077) (lf 9371954918371161129118) (lf 3506535)) (node (lf 8264866511433774596240) (lf 117111747289221) (lf 59930162339885) (lf 16912539772)))) (node (node (node (node (lf 1335431) (lf 94568469331996) (lf 1335431) (lf 1335431)) (lf 15369281699) (lf 14564270277) (lf 13503516619794991923246)) (node (node (lf 1695919) (lf 105565599039546) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 12544200349672429731908) (lf 3522821)) (node (node (lf 47830836387863) (lf 17046683727) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 1810525) (lf 3375433)) (node (lf 121506840682645) (lf 140200686117051) (lf 1013430876934635680) (lf 3424633))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 15503646887) (lf 1925339) (lf 811091)) (node (node (lf 82814444134824463330082835) (lf 109964048269376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702701) (lf 12617969311018801217558) (lf 3211543)) (node (node (lf 7896026205551422750854) (lf 126458870415456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362543129) (lf 139103053766869) (lf 3391829)) (node (lf 10671579287) (lf 4362575929) (lf 1612349146651181094) (lf 10469212167))) (node (node (node (lf 9731907717) (lf 16107536428) (lf 9731907717) (lf 9731907717)) (lf 58827831877675) (lf 15906611405) (lf 8389500989)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 3691421747) (lf 48934106505241) (lf 3391779)) (node (lf 119309428007061) (lf 11584834533905444192282) (lf 9298167940976408625308) (lf 3490145)) (node (lf 123705863954585) (lf 1614019) (lf 7449960547) (lf 14227767303))) (node (node (node (lf 918820095555379332) (lf 138550545711156) (lf 918820095555379332) (lf 918820095555379332)) (lf 90673421238059478307651620) (lf 123709085556881) (lf 1024065)) (node (node (lf 117108257235077) (lf 126457259802696) (lf 117108257235077) (lf 117108257235077)) (lf 101716973625493) (lf 119311441666201) (lf 3424567)) (node (lf 120409073885339) (lf 68723839311925) (lf 6510338129) (lf 3244397)) (node (lf 87650737709102135901454371) (lf 8412670172895966150788) (lf 139104396091627) (lf 98966247473176)))) (node (node (node (node (lf 873787397950718084) (lf 105563585773596) (lf 873787397950718084) (lf 873787397950718084)) (lf 15369412773) (lf 745551) (lf 140203907735727)) (node (node (lf 2214731785) (lf 12482895930) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 121510599237829) (lf 3211529)) (node (node (lf 84023517546408279781031942) (lf 125358553464916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 855785096552431766) (lf 53332555767885) (lf 3162443)) (node (lf 990879889489084564) (lf 140200686117039) (lf 7181492323) (lf 3539321))) (node (node (node (lf 188423) (lf 102266124582956) (lf 188423) (lf 188423)) (lf 1368229) (lf 6241755205) (lf 25233653816)) (node (node (lf 84672462880915) (lf 117660629778496) (lf 84672462880915) (lf 84672462880915)) (lf 16174686383) (lf 999917878962077846) (lf 3326231)) (node (node (lf 84628054252200188107210772) (lf 126459138850916) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12953526455) (lf 139103322218709) (lf 3539285)) (node (lf 14966579351) (lf 106115691389105) (lf 1892581) (lf 12080021511))) (node (node (node (lf 13490135177) (lf 102266661453876) (lf 13490135177) (lf 13490135177)) (lf 129204361732267) (lf 647239) (lf 2089087)) (node (node (lf 46732801122309) (lf 15302418532) (lf 46732801122309) (lf 46732801122309)) (lf 3959873587) (lf 53332287332377) (lf 3227943)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 105785658223678075989245982) (lf 3424613)) (node (lf 123705863938201) (lf 55531042054213) (lf 15906726059) (lf 15033171975))) (node (node (node (lf 647185) (lf 12214362166) (lf 647185) (lf 647185)) (lf 97318390292645) (lf 8265082710607389065360) (lf 3195139)) (node (node (lf 117110136348821) (lf 14227767375) (lf 117110136348821) (lf 117110136348821)) (lf 101167217803412) (lf 123709622395033) (lf 3359035)) (node (lf 15944730714125) (lf 33538661785629) (lf 123710025212065) (lf 3244399)) (node (lf 1351717) (lf 127008023060679) (lf 139104396091621) (lf 13087473688)))) (node (node (node (node (lf 2483200005) (lf 10469629980) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 12175328519692063703106) (lf 9372022478413690945710)) (node (node (lf 14026940557) (lf 123157785346106) (lf 14026940557) (lf 14026940557)) (lf 12819243183) (lf 990910679573102740) (lf 3162383)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 31339772813337) (lf 68725718556749) (lf 3293515)) (node (lf 4228128799) (lf 140200551866551) (lf 1603340847750594628) (lf 3416479))) (node (node (node (lf 1237127) (lf 109962706092076) (lf 1237127) (lf 1237127)) (lf 1515685) (lf 100344827939109294114897932) (lf 2072763)) (node (node (lf 46730922074131) (lf 16107700288) (lf 46730922074131) (lf 46730922074131)) (lf 16174686381) (lf 1777753) (lf 3490073)) (node (node (lf 88520954929301) (lf 16108011622) (lf 88520954929301) (lf 88520954929301)) (lf 106115288703129) (lf 139103322218653) (lf 3490135)) (node (lf 18144022470681) (lf 106115624272032) (lf 16175112393) (lf 12482723847))) (node (node (node (lf 42334217805837) (lf 12080242740) (lf 42334217805837) (lf 42334217805837)) (lf 1053944579064430763) (lf 1695943) (lf 17114587327)) (node (node (lf 117108257235091) (lf 16913031292) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 6510288969) (lf 3375413)) (node (lf 32437673631771) (lf 33539064504365) (lf 123710025162911) (lf 3359079)) (node (lf 106113677861009) (lf 97926090784102505085681668) (lf 68726792478821) (lf 15436144742))) (node (node (node (lf 1187975) (lf 13893025846) (lf 1187975) (lf 1187975)) (lf 792728653582860428) (lf 6107603027) (lf 3285391)) (node (node (lf 7822230220957885309074) (lf 15034081376) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 31339772698647) (lf 6376104027) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 1564735) (lf 123709890961569) (lf 3482023)) (node (lf 29140078338053) (lf 1646665) (lf 139104396091565) (lf 116558433779736))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x254e31b89c90921252e19e82f285df18e4177873594b624f238dc9d314e11a1e093831485df0f5c26c82ee89171c6c20f42ef85de1cd417a823f05f10bbe31c87350fd2238405c848b03ee0bbc4a9823714e2252c0588687101a0c543c68755911a0c9c31b448b8e6a122c343878d14f5122e3aa878301721cbc249862f0c66125424585dd14f129ee179831b0c6d29e624a8a778a1e1952538c72f0eaa29c24e2c5910b3d1e062c8847d0926271439687a70f0129d609084ba8adb15b409b4a7381aa134e28d84d294e3168c317849289a7134c5364a6f8aa215c24efc3d713bd29b61eb849494d704841894a6985760a224a8c12106760c4a39ac63911c218ec488873512a2173e2e789469433137431b47358c7221c439a892b143218fc454883106c2035416882e70dc21a1c3c68a2514cf136431b4a198c7224443f488e10c7a0c6c190832d0656223440688c3024227d418a8313045e0e4c04881df00a6056427684ef0ace0fec25e47358c722384488863b0e6a0354418895114321952531c5c11279286631c88e11222298c50c4a6583aa1954229819c94c717f44a347358c72297c39a893c94bf18e452dc5c1128d1cd631c863f11520b4431d88e11222286452d8a5f0656230c196880d0642223418d847d098a298c249872d0e6a1a4c34687810dce18d4175859103ee08044a18853045e0aec18a83c5028f051c1224a638c7229861eb8a25944a23d252fc4c514bb26341734a5b922223841b0835f1062214c4a886050ca91c7611483108cff107c33f871c94b301b414444e787c2139c24e4a57854607cc13046e38ea21afa344c6e30d1229563d08652933f073c4cf4a5382420c52528c4df0c6d293e2e78449143125864b082e4949b1e9c39c4a4b86f20b92524c44f0bae10c2523c1df058e2902504c1d103ca2822522c11d01210ade15b80908e2f03bc25144c98c6e1324418866b0cd2199440b8827105a20bc38b85c510391c5e38b84bf1042206c26c84cd09c6208c41287eb0a6e15640f1849d0b1e110431d84308e2f12fc38b88230a6e16242c281e308e21fac271881c8e2f12fc26e84d90fd6291c40e44c98c6e12fc410881b0e2e209426484cd098a209c40e8a451045291e23881e30b1929164ac853507c21272521c2cd05720242520c34307851c5e38b8827147b19b451e47178aba20b438b8a3f902e19bc51ec639105d1c5e410881b0e2e256251dc4750b191c5e25f846d0b1a16140f185350fd6137441146758cea1c5c20f448b8c6a122c2cf4a3985a20d5c1724a178b2216822e7c6550bde17f450b45cb8b96173c2cf4a3788fa12b251ac4070136101226dc0d109b60b9c319849294671e84398c7910e6128c61c38306945f078c1e24a2984aa28a238cc719083d28b61ac88a6945717144984a2982d60242513c5c5111128962e28946944703ac2a284a0944318fc3228948943f0e7418949f7871627da50ec2af0121286e1cf8312943318ec50bc63d0861285623884f70b1d284e1b58357106d28461cb83990121283e1c48312941b08ac0484a0b86d60dbc42846c78f3e1b1a504c6170121281e1148016940b26042d84a0393e622ba500c8bd138622ea4ffc229062927f64d382e893f70b3c19082e893f309fc140845300dd27de1c680908eb31d643bf873293eb08ac4f649f38b8a22fa4f8c29f13df06b404849ed87220c3a364c6910d9127ae2e2884e92c7258c3aa49e9856a02424f3c79f0ea9279626a89db1399252e1a0894a93c7083417946b586fa0d9445346818d021ad20a9c1e302a5278626289df88fa124a4eec0dd05e9276e4e4863693b30aec10889d7867a09124eac9d505760afc45f49d590720b24427468b8dca1a2c3ac85a293a71a1c4e8c78d0c6d273e27a80df02ad273628d84d50929272e24989c992de1e323afc6930ebe16b24e3c34106862162466c8cd002d271623e8634938716442d149c18fa223e404847578f221d5a4dfc8930f82005a4dec5c5123526ee45d81e3125926e62e28938936f1bac3d386b8936b01f420f86a10f361c624d9c311062a06d409649b18a6e12823a7c7510e9d26be07282f48ec71e443b146f58d221bd23d2c7a70f491e3e3c8878e935b25fc3c546ef8f221bba4d5c53d0a5a10c24d4c4d111d1269e34886e8934b04e435dc6e10f3e1aea4d1c98b0dcd268606f84a0933f0784048499d8f0218d24cdc2c9039a0f0a4ccc07d009a1a7c3cc8694932f03dc17c41bb82ba06ea4cac37913270804172499183e608ca4c7c1d103ca02424c6c6e90c6e1a443cb498b8d1a1cd24c4c2d105cd261e144828503e209823cec79f0f39261623a858a93070cf41de49818ea625fe3d3875e92fb1e9c375469d800601f433b879b0d4101860c1817d00c2058434e867b800619e633d867892f716442d089798dca25de3bf875892eb0b3c17347078d221c1a4b9c52f0a8210c24b8c107060d25be3cf872e92db000c20f86790f121c6a4b5c31b07891a1634486e28d07000c342868292d30d0c1e249678cde22ba4b2c79d12c71e7c3c649618f1a257e3cf86e092bb19b4479495b84220a224acc6410c8610c24abc1db039602424aac1dd0781254e1068215002d254629985470861253e2568633060d25364a684c909be23a24a6c921099a23aa4a5c2f305ea0374076820d002d) (ReplayFast.packedGroup 6 0x1e7c3c68b05097e1314474855d15561632582c3210c6d2afe26c8abf160a2b9c3d84b058c9612242a68b0309b20b3c1908adf160a2c1a587c05302a12c1e1618b0307820dfc31b89610f161e5c0fb87a70e120a0437b86e9048e0b9c06a834710292c1626c850f16192c0e1bd836310292be6583864b091215345828af90f9223d456f8a2695f3191455fc4d9059e0c8458188309563143c0ee8af91562118c22e8085011e21fc44c890912222afc1908363058618b4586c5dd161718dc4b2c9650ca52ac65868ab10f9223144788b0b11e92c3643c87bd11122234585c9ab05862ba44aa847514212ac615d8ab10f8e2bf43f44ab183ba0f1426c8af906862ac44528b0b10112ac64aa8b0d161e2ac4508847515d12ac61678321101a22a4068836315620b9a587c9ab11c228441cb8065130d2c360ba85f11356224c3fb8b0b86c603445724af995f2118c230891116130e3c3314af995f22c1e1618b058c8a251a57cc955071e238457c4aff8cca063c2c08875115e230c19082cf09b22bfc40b8b0386f62c0606a8a5c95ff22cc4568afd8a7a256257dc5c110592be632389aa831f153c0c7866d10912bde4258af58b82213a0c7c58115e612243258af10cda19943ec8883126224d419082c315ea200c068818f113e15264c68988831f152c1c783c103b2063c2a44af58586192c56b89688d971b2c03e4af389b2135447546cb8d3e1e643654af18cda22e2514c08301020e9a2a6c42108521532352c7790d4915262a58aef0a9206240e4809104aa0d522a4c5091452113c2a44a2995de152c284854908a2064c514828495df1084214854895db02a422880650a992bae190832d0fe10fbe1e783ee944f0e3c1e04893912626ac40a4581944e27cc2e2858095d3184c2f8862c95cf0dec06a8ae5859e0c8452e4adf8aee07944c78a110c2e198a2c0c6650cda143c325894712622b7c5738ae50b02249a573c66d1262153c06a80d1105a20240ee89d512d12b9619089d28b03236c484866d126219944a382cf064213ac2c081e303ba202441680d115620dec1734adf91b6242424484bf098a1374493880915ae1602569c55d09d612e24b8c37f12e11236317848d0b452aa608d84b88a9f2aa42a78ad315be2b8e33288c295c311f42484a0d86260c4408e8a0c95bf19b43328935101a078c56ec34315b70b241e24ad984560c4256bc1d503c6152a56ac02d02052b4e2a78acf8cca251a563c1b50121281e28384b493d30e4c1c880908b0315742c6844312b115d62ba8561148618b22beca110ac2198a2a7c54f155216042be87f50f5a1ff41ca8337062208ac4c783be8e730b1c4f4457d867615f40f18395148e0f0c16482b50bb215d42b98ac68bb3198c23185d9062208bc30e457d959e1f14459833b117e15f42bb81e115a515f645688b30f8a281c19d850f0e7215f42b98ad305962924228895895a72b443318617012204741894a078676014c0288ad106260c4408c8a0695a30e841d180908e7322cc456815b02b202e40838121116e11f4248872d0f4e1ce425685510b1a11b44ac4acf897e131445b855d024212e2566c12102b116062c08aa9101216042a788bf03c60d0c56282c70fc6242450883be959729343c54ac991b610c2563c58d08c21584048803f007a056255fc4bf098a1634230855d0ac21f5404845818a9e2aa455f82c90b022b160f18968958717043044a4980a602a22c0c58106f21eb43fe87f106420b3c5628a49072e263c5614a498fe20b3c19087fd0f5a1fdc52481e51587163425f8ac2958b157440084c5158717044b08201100929261648ac30aee141c2b083c30122185c316823b14920aaa561c6630592185c4c783c08b030b2422e858108da25a43fb8958957f0de443a8321059e2afc40b80d505ce1b843cf878d0c6e1364560c5c5115d2afe1908aa90fea153c0eb8abf0dc21e7c3c68637097e136426288af116e11c42ae858c957f0b3c4ca85c111752af61648abb871e0f0a2a7c66d0a9d2ae623e84ae956f108c21685488a9f2aa445c854f10052ad626286368a9f192c244854b03aa23fc3ec83430a9e0e5c1cc809115670b1c1e2454f8686192c244854b03aa0f0c16489308a97153c212854a95530cb406884dd131a2aa2558c32d155f1b843cf8aad8f1a2862555c45d08da15f425a83d112b12aa61bc850f05ce18cc4a94aa78c8a224c4ac4aa591762a8e2e088be9543082c12c827e953f0b441b182ea953b01940e9819c8ce71e64339800295370c8443a4a99820e12ba4e4c9c9091d27d619b89f4952f0aec1de414d814200940a68058952b11440374a93867a0bc2548c36f11851c86390841e951f0b441ab82e6951b0b3c18449ef862a0c4c15489ee951711f426183d709261d642cf4a89821a042434e498986c62622543c21b062927161eb89c4950b18cc2484a338ca628cc24849b3845226ca541c111060d2a061f985b092e70b0415880908f2316b4305862c8d7b1e4435e46c185a22582348c6910d811a86350807c8b9f18e4488863b11c20bbc48f89730b9d29fe2c885ac92c3258431b4a7d8ce2230a53dc0f705e91bae1968a5c8d7f163c220849c836706cc0b9468d8d7e1a343ca86368d271bac3498a798f1618da538c5c511e92896117831085df18e41778a2494b708dc18a49d388fa)) (q (ReplayFast.packedGroup 6 0x236e00a801300161db2463c899118d236606882e691a3057457648c791a2231a46bc0e105e9234e083899091a3195431d863d0c0a002a466c013002a1caa464c01500261de2463c6550c7618f430288c5802a004c4df48ad802a004c3a64789802a1e2234ec2490d3904be0d780b5025d21e623a858e90b7191c00a483d85860f0240dc8ff09c21ff2400c77909a21d923fbc78309c21de23e8c2cf0f360b9c4af86ec8f9b203427188f48f971f2c4d487f88f97133427188008f8f1f1c40184e311d51f1e27084df0ff10b4e16982d50cf51ec6227844b09490ac615882c10f4f27dc048816b06a91e7e0ad815109d204ba3cdc2cf060d1e6616783048f13004c3c24787879e1292104c6730cf61b4c24585e30411005e3f180168f071f643c1477f8fce1dfa3bcc7ad0ef11dce3de87728edb1f143b6476b8f721daa3c2c7d111991d963ea87648ea31f7c3a8474d8f621d323a1c7dd0e851cfe3f4873e8e571ed439547258f921c92218c7cd08611bfe3e586fe87a3010c1e842a380820a8a1fec45f07f90fe622f83f887f7117c1fd47238f9a1c8a1fac45707920fd2218c7c70861005600a84308017002c2184013802610c200bc8db002d1e0e46980168eff237c00b47798fee005a3b9c879002d1db645680168ed7216c00b476591a2005a3a8c8d9002d1d3640d80168e87235c00b473f91c2005a395c83d002d1c9646280168e47232400b46ff918e005a216c42d002d0f461e880168847108c00b43cf879e005a36dc6ff0db51a6e37f869a883f1d3420f407d8e9a01f234cc74d0d31000e3bc80028daf1e2436b46b18f121ac238cc79b0e3119de3cd86768d1f1e6434747098f321dca0f7c70903dd02be38480ae80431c2401046dd8e121b72366c79f0d991a8e3cf86a28df31e7c37c471f8ea21cfa38ac7510e291aa63bf86a88e271dfc3b246d18efe1c4a355c7a70d5514163d385048d4f1e9c353469f8f4e1a7a31ac7850c691b3e3c386348d9b1e0c31a45d38eda174a355c76b0ba514163a18504890f1cac243443f8e4610fa354c725087d107e38f841e83df1b440f746a78d9a07ba351c6cf03dd02be35580ae8d3f1aa4057407d8d4e01f2347c69f00f919f6351807c80431a3c01040038cfa000a506c33b1419293e01b8a8893a713144e94999879e293a01ac03513312bbe2638aee8d7f14d435f4a658a8e29924cdc343133528e60f18a14912722644494a31865628e24c8c2d71461088e01c8222844b00e411244878796121a308c45b0c21183e22d860e8aaf11642ab455588b215521efc3c707bd013601a804c809700d402543f580760fd2234c45508d1045e01b8116822b00dc08a4059807a016223cc45d08f111de22e847688f7117423d412d807e04b2097c03f025d04ae01f812a85470a8c4c8461d88c61872119c0410465159e230856687d70f3c1f543ed879e0fb230dc4630c3515a623085688acb11842b243fd87a20ff21fcc3d107f1187e231861e87f70f441fd414d807a0532579c39507852bc62ae858895df11f408884ac8d4b1a9403e46b78d6e1bfc3be422d845a0aaa33bc6770005013e027824495db02e40cb4ae78c1616ba571c79312ee169237ec7090df92afe2e28af2943b170445049f18692267636f86f78f4e1bda4acc0a513e11bae15e8a1c8d87049c18946798aba18a623884eb0b0915d62b0858b0a9f18a433142c58f4e2672159c2c5056602422a6c167000619e4361439f8b7622f218cc35104fd063e2a7818f063220e44ea839e8a97014c524815b08a2009c03a439f873e203c06a837b0a1e122432586eb0fda1374196872e873f210c41e866d0cca212457e88528633063c2ba839f05760c622a4c12906250c6632584890a9a152c4ac8549157e0cdc18c8ad7862208ac4c74abf92b2152419b83c28e5f18dc374c7970f1a1c243cf86e90e5e2a1654282e69563113c2288284863300fc02083188a930e241ca8665101a22a426e80d1065a15224acc64b09121bae56b833907890e7e4ac839e8b03185c316439f831e15d41cf87c50c9612242a6854b0dd61fd419d858103c22832375c81706f603543758665133f223c32288c28b03063c2ba839f0f8a192c244854d06761604506439f92b215d440b80d506f6192c244854d0a96063c1cf888f0dd61fd455887c5133e0e8457146eb85a213743754ab18c9615d43e284890a9a063c2c08ad115c5160645f864b091215d42a5805308ea1424576439f831e0e7c5714575831e15d42c082bb15612ade09084b69563077419b83c492b3153c4ea46e180ae056a2c0c5750a7a22cc456866512b2230a2bacaf10aea0aec0c78af10cda19942c0839512691606325848915de2adc1e081d90392160404886e10c2e25644d5c443089e18b2370c66d1261160633689348aeb19b43ec418f8a9e16043708835107e13640c78ae7101d063e0c7854f0dc2210c41e89ab0b0220fc26c883506421ed441c850f109e2ac441b83630cca214c3098b0d0aea198c50882cd08ea18b2558c54f0dc21914555c66510a51b860c785810912192c3328aff15621534370887b0f7a2224446881315be0b0c1bd80d5144e21cc168896b11d3136452e46e186420b3c57c8b030dc223c441684d916011b8657c8b03059e0c8432584890a9a2afc3e4881d11ea2b7c06a82e70dc2) (q (ReplayFast.packedGroup 6 0xa46148828f0b5d2b5e2dd88a4954f0b9450ec6310b4528260fe867a93c308044b0498581aa224e1eb89e08afb07642be4627857e2962312c34105e115f60e48090896707544b4443391321f04336866f0cca227c452888f115212cc2ee857d08660c6c1648984886719bc336889f114a199445484b30afa177444788990f820b244c28a09143a2a9c3098433066e21cc2e28625112a162c31388928867199445488a50f822264336889f09661774337857d111e0b244c28a1d154e184c19b8873067a215c16783430fe61efc44888970ab61574462889d086613442e0863712c222843c5859d040a07f42ef8b5105892a9e316866308ea15840484a1d8bba226430b862d0cc611b42e0823b0ab6228415588c50bca095c41b4a09931e185c316857b0cc526161e18a09131e15ec2c04627867a0d0c42b87f3059e03242718a5c8afb177444788990f820e641cb8a111486263c23a862d0c2619844c2857d1136063c42b85c1067a22845a08b928afb226429a8529118912ce45284b30b76228a259cad711361994454866f111e2294336889f11321f04259831b0afa189c30b898f05920f0a313c57d0cc615f418d88990f82158452183c303c6263c3f9832715b221ca2bec31b11321f041ca8397142221cc4c7832706421fcc42b84f300a603c40ad44b38f822264336889f114a19bc447866511522b5c44d85ab16c222745c38895099a18dc3c6879d143a2e642a8855b0ca6143c259846d154d12ce3e088990b562d8444e84cd0c6e1e2c4bf83f3149a12ac31785ad0b620a5c24284b105921e344f3897d0f7e22442be862d1142189c2cf8a17106e0f4c1ec81eb040219dc42b86d50446129418184b301e21fca5ccc665115219bc44788a50cda227c44c87c10cc60e5c508898f130a2e362878652943b2b5c44d8b870f1625fc3e088990cda227c452866f111e199445485ab16c2227444a83f30c1616b42c88a1c8afb22643e08b8d168a15f43164b4591322d125c6c55b0a52198c5c6858a972f285c5cac9630c6d2e1e2e288a496c3157427284b507f611c42c68adf0b092b5e33288a90cde223c452866d113e22643e0857d15ae171444a462791322ba45c3457d859a290c313857c95af19b444f866f111e2b5c562cac50fe52b5e56b8b6115ae19bc19e888e96ef1e743294b618636215c5b088a109b70f5c26d878d16ed2b5e33288a90cde223c452866d15ae227a504c3c31412198a56bc8990f82170416485bb1142228c4e289e70f1a299c1938873072a2b5a5c9c5e5106d2e4616488a4934b131c08882cf01a2269446c4b8f87e612c25c6c397131d2e2e1e9849c89670444541863309652e2631984ae819f02fc0678676970f18044624b85840220da583c59f160e10125c1c7130e652e062e4896c96ff269c1724b7d842601ac144827f0bae09825bdc0b909412de607882f696ef0cb453341b7897612d40db80b102552dd610882f296e711f42554b71880a16b44bf870e96df03a417a4b6d8c5e16b25b5c2cf01a2135c46c4105918e20da07fc0ff000e04125b4c1d915651cee4b7873a96cf03443e847598b3e1d642474b6396ce231c2fa8b6296cf195431d8b628c3b12b430e813693670ccc4d94b63913214bc5b14b65838604da5b1c54111892d862e088a493470dbc1ae88568e1b268c17343f588fa12042d886770e1a0fd25afc20505d11bce54186f315dd0ade16582b695af2b5c1e144db92be25bc26d4b5d805a03f25adc1ab02552d6624e84a1005e0fb25abc53508da163a5aac4a308921282522c0c906c20b9a118c33913d20c44189823114892d4e19a831496a3120c242896c969f0b6416d8676969b157425a4b4b85860f125a4c59f0c5e123a379c71f0de52d1e0af81bf02f90e161c283830cf92d162fc85ed11892d0e240849296830efc1e282c114212cfe16e85950d992cf616f84810d992cee2c9859e96570b5c0868b2a8ee3122c2ca867a8bd30d741b18858869f0e1c1a7441f8bd2107c3b84b3988fe123a59bc4e311cd2cd61ca83129667209c07080f30f052cc61e583c7091d2cbe48088d50fb626d258ac331078a2c541df4575878215d45214b2d85ae0d22595c385060d2ca648680150016004c3bf478991f21e223a3c63d0c761ff40058746964f18ec31e88da964b18ec31e8a898c062a22591c8db0bfa22fa590c46d0b152c7e2ff86051591180e2fb8603159324245644a899272240c2fe801500162a2258dc4710b15232619882f28e8f1ff431d863d119113fe27f849116361d1a58ec33105e910e621c84949637124421b84928e8f19fc3a385268a0b11fc0b1851509fe14122aac4ff0aa92c661e583c7092513fe23f84ff09211b2e0688a8e838b1b2c0e24b1789260f7433b4b158726290a3c4c00b0f112c4e0b0834c96230f141df839312e5236e45988da915b002c4564b0d880e168c583c9e70e212c063ae85a295ff17f457ec63d0d71237e43088de8ee702c409646b990fe005400580130ee5187652686b88adb25bc24a42a18542187226bc11108fa135c36f86e7149a1b8c4c5856c95f316442d8456d95de15b424848c580162312353c5ff0ca9166612685990d4d1a7e24081090d3d2bb6421884f0bfa233600588cc9513004c3a149a989021242470c8610caa17bc2fe863d11bf0054009800b0ed5) (ReplayFast.packedGroup 6 0x16ec34448778caa2f42129c25304fd1eee03386450a0322340ee8bd2886f0fec25e416580ce1ef443f81c914860ef2033c1650c8a223454f80670d4e09220b2ca9f00ce1a9c44582c30f7a21fc0b287bb033905964398a9f00ce1a9c445816510aa0d8c16882c30f7a21fc05c84370636262428087bb80ca2b1c1e045018dbe1bdc0cc815d06920dfc41e44379696019a0b2c067067a2d2a033ca9f0f7a21fc41a8aff059a05940ce819700ce027c0ae8501111a2f6c32283c1063621cc1bf85cf11161eec35c8437110a2f841b3820113e11eee2808aff153e05940ce809f032e14342c585cf17aa222a344c88712ee285a280caff153e05940ce8067032e0b3432b866511162f741e086b902de28a20b2caff059a0f1419e831b10aa05944468afd04931994445416595fa222c41a837901722bfc1668093153e19141e0887306fe0b444c486df0dca1bdc4bb83470692093c124824d02ba0664033809f0a02221410081648a0310dc32186b8886f17b4309862c82cb222c41a887d0f7621dc2f286890a0216942d084370b2226d444381650b720f1c43d47c187ae13643e049fd93fa1e5a57fca9f17ca222c32a8bdd15fd2f9643f87bd17be2b1e5088ac697c705bc0cc45198a3212525f0c33d10a92f7e16483c097bb17bc32a4bdb970a2f640e48a428ef701f43bd4bd9878a0efc1668a1097af0cf41e24b938bca2e4a5e9c66911052a7e54f888b17ae2f4c29e8bd497a72f4c35c4bd7953e222c2968bd58cda220a5e9c88b0c822b1e332888c8d130de42f282010d112a7e2998547158d1a263448a9e97a319b44454bcf84aa09fa57ecbcf0bfa17bc57e4bcf8caa2ec42998ac78c761ae2359c5ef0d71028e01e83c5077e0a7c0518ac68d4b1a943598116978317e42f68b28976b15742768588936f26dc1834b198c0217c45944b0f86862c3a27fcb1909fd0fd61e583f496cf0c7c5b34b6b863e2daa008c00f002129161968a448d970ca4365469f817e1a7a5cec6450c82190c46244ff88b213fa1fac62f07e90f1e1e38b9c8f4f0cdc3d34b7d866e2ed21efc3c707bd26ce0048b7c802300444d94b5187962d424f7cb6313dd22561908894934b0c7c4d246278c02189a522c2d11489166616e85988d3f0b6c34f4bb9857a2ee258fc4c5146d2bb657686038bea2c7a2f9c5f30c05233642188cc918b226446249e18c8e27821fec04307f90fee02183fa970706740cb806b02da1cfa37ac91100162f02367ca830dea1b3a249c59108fa0fcc26183d70b622e0c2494bcd89860fcc23e859107ae168c3a9875b149a1c544c584af080e124c08380450172055a5e5c2c50ea52f260768bc7842a0bda5b2c5e10c21132e08884cb16c92f16294853500292f0e1ec82050b452f06488801500261cfa5dfc44108f12ef62fa865496db29344bf8b6d095d013e163804e97770f5c249438987120c425dcc213009d2ede07a80e30ed52ed65d68b6913d10fe602183f8976727a42a48090873708ac1cd83109763151c32a4baf865a0c9c42a4bad877a0efc15a857c9757032c26946ab849e1aaa5d4c12709792e9e0b6819a974b16445404ba388ce102a5d0c2ff0b612e761ea83d912d92e6e18a81b506212e4e1eb87308d470b5c2c8821f049a07ec2d886a30ec12e46257871f0c692e1e12785d2970b0f141de83970af904d609a84b097031c7c3ad47318ca61e8439887571691112625184a108920fb25b1c03f00820c525b0c22b07420c42588c0b109492b161178314835f06bc437835f10a106be1b18367106502d605a81ae8f4f0e24188822b04522b1415d82c70f4e191c12e4ad7841a085439f4ac58afa0eea4ccc389077916a62fb89990b5106be0d7812c84a3122c128867c94ef05540128158915b0dec1b688c0904320844564a1d89ca14dc5ac49f185a227c452549e18c7e192459449b191520da441843a7811a023c1d34985867e2772463c36506912276216876507a200fc25e4895859e25823f9c39507791f06249862f0b3d08e63188b9b0c6d040e081889f0cd208e45b047bf86420b3c1bb89e08ee3164c3b8467386860b1c15a89e901220c5e08e831688df04644e7430d824213a425d4239820619b444f410393622e1c4478673065a1fcc0f1832110e60c6c0ba82e10b3622643e08b11106e0c340f188990f8208e41e1810313d10c3610083770ce60cb43f984ed09ee13cc44e889511360f5c06a89850e6e1ccc4d38977143a0baa081c05302b6056418680b1048a00b408185370b1e11cc23783ed093908e644c87c1058e0ad44f48091023a2e6411c830e8ce72e1c4478b91170e223c56b88a30b222b144d887bf0c6e12fc26e889b0a6e19cc4638b8517251efe3df89b1973a229a3dfc797134e26c43f980c90f7e137444d85370ce6231c5c282ec93632e1c4478797134e224441b837704020bb405c80d5113613cc4d8489186860aec51747bf8f1a25bc0648a77040207f4102883716c6226c46388990f7e224444b850f0a7614ac2488495118a120423f83db170129de3c689e712de1e5c4d382ed05d219cc31886331136168424885dd14ed2e7e2ee8b9a973b0dec219470b87ae136438d467386ee2d8c41b43df8ce61c2c1ef4b9b92c616825ccc33b023a05625c9c5370942127405c83d30d160bb25c3c66f0cd62d8645386391151)))) (q (q (ReplayFast.packedGroup 6 0x14c0e98150838f05440e38b08953f1714493430f8dd62a7c1874a8592be25bc5424bd387e620725e2c36d101d2ece2998196975b0374076876c8aa7154c58f4ae18a3603545704b85820622825bfc0e70ed5282e505886f06e620ca509ca1310ae0d6441949a3934617a44374b7d81b6039c3bf4b6785ee08542244407880e28d40254b158016005458a4b5d8cde19c44994b418c82190c00a47178cde25121f4c3e90e2d19ce117867294ab148c52a4b3780a605620e6c1df039a0242591c4e914452c5600987789613074c04847438016004c00a874291332d8c472889895ff0dfc30585510cc529de0288a7702ae23e4016824495c7036c3b64adf89ca077429c8af09587137459b49578a52255a2f4c2e1158617a41b7888e95872b0c4604aa195422b461b6835710292b1e49785bb12612b0e1ab88a69543223c1b088168f4f170449f4389866e1e9c02083888d5b22f42dd88be8a831504508468989121a243564a9f845602424abc53509ca255c005801307a212d2548c013002d290e275858c94630d844174a2f8016004c00a87649423004c00580150f0528361f483e5140b10c44fcc013002a0f3a4fbc013002a002c3a849ef8192203a07dc0b101f527a600a8724931f22fc2f78b228dd700fc020830e8bb7190459441f58bb607d2011c0230dd5096601182588147008c051473980461ce23ddc0230f7525ce0118b8492b3008c5ec495780462f12339c0230ce524460118bac8b53008c2d447a780461e9a486c023176524260118b7c8afb008c2be490580462d02118c02304610ade01182b68aeb008c2ba490380462c52005c0230015004e011801291ff008c4b942b180460ac200ac023002923f601189e891f3008c4ac48e580462b42459c023142122b60118ade9133008c50642b380460aca43fc02313dd21de0118a4290c3008c4c74843804627da048c0230121206e01189568ffb25041b788bc8fe7214c1bc89488a17064c0ce850b02e51c8e036827f156200b40ce46fd941623041bc88388ddb22b4417836f102d1ac65488948805f127401784a080cf21d40338812822f1ac408b46ad923a20bc2a1853116511a262a2852f0a822082231c3271505118601883ec88bb04445b340d987e612aa001c0030d5a0362215c1d5077510a607682f0884303a41784335866a0bda200c1190629008e011840104be2432207c53f0ca910063378022874f129425085a70062103c1f640238046242422e846311660e96164862c84f70844549423b85ae1a220f9c8c916ba2c72047c4d907ae2b8c31b408d93ce2712042c59107e628144e24023921202342fd89030852180c58c81f30bba023c2dd8905074a21fc11d83a7004607dc1088a1710c21d741678b7e804721dc1d2887f074e206c43082bf04fe10a4042842b0842199448885c504f6239444c8401104227e4011824506861ff422fc4e3131a2912200c66d11fe0ea422e846103ba162c0c7853911f108ee484808d0852180c58c808f0cde1994459891104f622641b1823b10c10e9e190832510c222cc11dc2111035023e484808d0bf6240c2148603163207cc2ee808f10c208ec1d2c46108c619bc33288b312220e54331423b857e118c2e288e50b76241411d821b08c221fc19083a50f320dfc33189110cce0ef445943a58b221bb4378897d13ce1c4c3c5859f15f2100431b408f857e08ec047866f0cca22cc3f98910811f0afc11b85bb0476023c0428233001219bc4598a93169609fc0c689f8811b023410d88430bba242422f842b08c2108411d85c1120618242dd85c5046e241447285910c7e2264179886104020b441af8a170ea61d744bf89a70b620b941f98321065a23f443f87fd024212f212fc66b0b9d02364218909011a10ac2108ac2811b2424214842b151218fc12f83a5011a21fa1d2c89904be22cc2dd89050bba0e941d38860874b0ccc17a89e305e60c540168722811b22cc047808d08c2118c17d83a50df90e9e2c882010b421d744d38a3084bf16ec48285dd059222642c886390b9e0e9c43082d104020d7c2d0875d134e0b9418d832d0ffa28bc12f43a790b60cf44c182f305ea0e9c10a83150e4702c4391425f8cd223fa0f9c429011e10ac0f986030c7e097a37ec6630cd624420f9c90d121207cc37e88778cde22ca37ec27b0cca244213dc46108c62c220f9c90d048e023c215889904c2097c00481f103e609ec33788b30dfa218440dc33d152627642e2814d16951bf648685dd08ba11841b18a9f10ee0cdc1a1887f0dfa1e5c3d186370ca612fc40d850f0b091bf61b182d108c2118c37e834706fe0e1c3318910953f0c6c43bc90d010a09142e28059078a078c33688fe90b70cf44f146eb96d227dc5d6431d859e0c741724287834a04da12cc85b001e096443b8a9f1542256410586eb050e05ac5634a9f84b221dc54f835490b7192442d4afd831e22d235dc6bb026d2b1e2278198953f05ac375c00f0dd62a824f8c963138526a61678a8290ef1924036885a8f7718142fa80148d130e1c1824501817e26a2033c067111105961c5835480cf21fc03381d90f7a0594508850082cb019c0ee8883153e059441a86a717a105963dd887302ca0d9c57e888a82cb2a7c03381dd0f76059419e887310aa0b4418d888310ee17745ea888b0bee221410082e50dca) (q (ReplayFast.packedGroup 6 0x137406581c10d9618c431984910e5a1cdc4bf8707006e0a441da411789ba032c0e086cb022e09441da87030d8e25bc21d41178126137406581c10d96094408b83b484a313740e086cb0c6e1e2c1288796851b157426e867911e60fec53387970d222a6408384bc84a31bdc01b828d068d045e38087030e0a1bdc36386bd068e2d1c54c896f0922140423f811704a10c8e219866b06460bbc33784dd1252222c088868c864719ac177871708661914636855d09ba1b2c33788a705ae0c8c08384bd097213ac386c5bb07f510ce19784328a2f145c38646a5859e0b4443946938be62a242f78938886719ac17784330cde21bc26e8c6905a2316a32ec4710aba290a314c5511861131e12080a8819f033c58b443388660bec337882f0d4a235c57082f288671b2c3358433098e19bc4458a21114e0b5c2fcc69308c5176e58d84f90b1110ce21986cb0cde1f9c417888b1252137416b8b5d0e2e15742ed86430c821974594853d18de18a430085f911e6214449d86370f1a30f462945db8c86233c2ed4c6f964211b447c862c886719142198c5a964314f45904c6d8cde222a365c66b0cde1b2c635c2ef129100de0658691006e04f204ac63712c61f0201bc0cb03821a443648a9902fa060c04a803690372abc46c46cb90360ca433784dd18b626343654c69931a2362632c6271289206e197881a98bf0e04445481b98c2317c337886f0cde3194263881b105e31ac346481b8cde3194263837f16ba19043218b29128a1f9c40d855118d2041c6338a3698d30bec6344c6b85f619bc1bf810718d31a941894c67949a29e2632c66f111619bc1c08c5a98bf13746308c5e98c711fc2484c618cd60bba62fc66f125219bc321864116520dfc4a28b5d0aba233c331882f0c2a10dc083868d8d1a2a6262ec82f0a7a24ca2b6c56d0f19316e31c82878c8a229a0cfc19f050d1f4e47d87d295a7034462084c70d77044435d461d82221872548c6410c86002c5a08a90919f1574331881b0c2a00fc21b481b88da14f4331858b0c2e206a21bc55d15a610da093c12711a11f4e46787d313692bbe2a88aee98130b741268346949717144e2881c8ca3194424a419b833601b44f04a2d98120dcc51642d38cf60b4c0fc8a4a98b317144734c57868227744f18b6f185e0bca59cc513167131562e288f298a716ec4a04c51801a00143bc475f8ebe1e2a527c305060e088410f8a4e940b00bc24e83e11409313e31d852e8e4f0b5c541468f8d1e1c9c2344b89822225f45268b88989b03243e84c4b81ea0672624c02b093d311e4d780f90efd2e265c48a82986b03e4072801697b325fc5ec403180620f3a5cdc5ff081d1ace2fe86b29707150c298804695c3085461a403b807600e42d846db8db61df2562c5e30b3d00de0d080ad006d26de1998ac491a30ccc1894323864626dc54c443b892a10ec0c146818db21a0408a40c791a20d22010c0c7004113062608ae096c7110c222865480430f64010477196c62e6a1e6c3cd0ee129de0028a7685ab09645c140c585aa0312606c3411819071e00281c697df003c5f7489986762262622c34117912c3e0ef8b0e96ff03a45bf49a38752268a297c5370a5d108619f8420963317fc58c4bc18bee2f02015c44d0055310e16a82e6825300fc0948090969f2d3c1834a998382032c09b49df88fa277c3968a8787e6293454c8a8698830b3c46c47bb8026002c4f445f5907e1eec2fa4c3f8c7618f44104ba7974e01b40234b0183da08920b4c16d032e14b429e80478c8e004a010c05d0406011c0108b008247048c0b480b6987b0f5c2c886f913ce0d1c4e282670b4530ee192888a98730c943f84af980a6056a543c97f150e2be25bfc0db16fd30de47785c5127d30d6106877e983330644794c3389da2ada618c47d09860362617c2150e9930b623e84c5092130ae108820d042a1caa352c333111500de01b86a49563049c25c49ab956211444d582a7854e261a614c215041a005a5cdcb9b056e0912613c0e101e6005a612c33305e9041631f810498470ccc5ba4c21854e187a60fc5fd0ca9307633688c08e530a542d7469b8d361ca25f1c32d0fe91d1623f848102cd149e33d87450a4d2e862998be28e1b0f6c24a44298682278c4ee8ad708521cfa062c0c50e1a2d0a5c8c3f30b221b345c887611741037606e82f6983727743c144878d06121a60cc5c51289085e17b821716cd305e1008c1584722582609c9bd11cd30460f58224981f0d044f189dd0f0a2f6c2144c0d93c627745e4876c8c6b262c31a4b6f86822dba605c9d505112d0e0628b428b6f17042db893e97eb037c5fa4c0990a20d7441b4c07823e12da2a0c5ef0f1114be2978540980b03544ba4c03941a1292015c02b07d92b8e0738ae2976705bc5d945f58bea004c00587249803212c1eb883e93e3299c1eb89f097ff0f5c4e14bfd889200c42514bcd979a24f25fdc20105d92fe633488b897ef28ac47549cf939e03bc1e84bf581de1db25f9cb1f09620fcc4734bf18242055c0aa80a110fd29f65f38a7d12691dd63ba861097df082c12282af057a02425f6c35b06ae20425f5c00500a2071c1578213045609125f4c20d042a1e0a5f3c6690cd622e25f2c6770daa088a5f0c20d042a1db25edc20d042a1e125ecc21b1749071e02880e7038d2f562e0886c9613) (ReplayFast.packedGroup 6 0x52c4fa43198382122a0c5c4ef159903fe07f8185016605ac0c5810111fe00b418c83c0830b06140b242c1878a0efc16088428c0b1a7c435863f0caa2804451860506be21325a3c2d106c60b9259fc5fd14012cf61df83c5059a210a58dc343134504a610083b5025108e6196823907692c5e4cc88a296070b4410083b495ff291c44c4af386c2228a4d4c06d13512bb62be816504aa061c1424a9989d2128253dc2d1069927de31f89408bdf17bc4fb4a2d8cde22f22fbc5f7127d1a7e34f8a2c915b19bc3a8c25f12811a7e19e87508cf3020c04581e6837f058434f410d821a06fc09b465d8cba22b433c47518ea224bc4e7c66d15d91d4649f8751126e2a643ef8a7b1286273c2fbc5f7158a195253dc39710c22562500c63d14f51d46500875115db2504571c6690b9d28063a8892f12822b1432a863d0c7628044fb4ac58a7614ac53dc63b13ed1d463a88a7b123128c60ee83c48ea31d444158a990fbe19944a18b6911651d463a880cb0a4613745188887064e18dc3c6896f092a0f5c61b429b85360f123a8c807130a278c5e4875095330a6c1de4a7d856a0ef253dc9af13c61d4410a8a7181f20bc214dc2c9127d097613b829b04b928c651683310fbe28c44a08639128619a4497893f0572240c1c8886094870f141df83930e710ae61de83bf05722182518ca2d06621f7c332866d128624bc156893e945b22f43fe8a098cde25023fec6390ff917be2f7893e940317f449f47fd917a19ac4a1416992820de41bd83630ffa213441588a303ba14e412c8a010ea2038c0b44a0180d6312a4fcc537139f19944a049b382ca06624d6c6430c8227da4d4c6490c8e27da4abc0eb03391dee2ae864112ad1bf6106899685d30c9c1f9877a817b02f462141b38bd21bf412c8ae304b206740cb806b02da1db20cfc05709d20cec090830d13fe273c0ab40358a1a06ca00ec11101a20b3c396873712fa29344d3869113520c2455c82e9027204dc0cf8295003a025c01a807d07e61b64608411b823612ea4d1c3c5077a077c421469d86920d1c0af81610d39263e242848316a20f1c5624981974a260450b41a586120c140d28114842f039410b43e3827e02c45ad43e187c60f844fc496192c22c0c518496190de0da440848e5975e044462648cf886200540058013079e12721f6c63d0c7612943d8800b07d921ce2a88b8e8ef704445268b8916da2bfc258468b8d160baa383c2d104020d7c17241658afa09540b2470197ce173a265c0cb09951b2e2718636873f138431b42ed8e02230c176831b0d96216455188bb117e00b405c81f70f8622c45f180df01d61db440b832103d2082c43a88390b7619141bb89ff0b8a22f44478107024222bc16888b705d613341f986df0dca29344bb84af142e280424284830bc20f1a176c6cb10b22a8c45d88bf017207dc38088c30e0e20e42e786fd05da1b944bb839e8e0f1c0446188730fea1b2c42c88bf017207dc38382ed12be1e3446788b90cda1dea467c603116e134431b47018e1a1c045fc48738d96216455188bb117e00b405c81f701be03ac3b68817041620e41bb82ed0dca25dc1cf88c314fa1c04386439f8cae0e7c50b85e50ef7173c460470d8cca2302383c6cb10b200b4105876d01c61bb431f8aa08c0f109421786068e0b139424e4703884a10bc30447018a6e195431e898e8d9703945f046c7899a18da35dc53709390ed619684e312c10ec61148bee875b319c25843ab8b821f8a185c883064a22e216dca2d118220e41b3888e85b30ccc5e342ad85922bcc5b08860851f07840e68a7c850f0cc41884117899a045c5d2410f88b61dec308400380062d7200dc5c50f8d000e35d866f0e2e21444458603125213440018a0b10de225410085c11275000e33787170c0624a4268888b02221f9446e803705c218dc3c58797021e25f4348837107620eac09d81371506006c16d82d90005043e33787170c0624a4445878b12fa043c1d68a8305ae0a1a087c7970d221c1c3c5897d1252134444581110fca237409d813700361b1c0878a8306160ed45a782d9051e0ab434b86d5044a0fcc02646c787020a1a1e4c3c9079612ba35ec23f14f5180e2ae86030c82255c33c870c8d7700dc337891c8d4326bc615468d81060af44d9462996da1d4a18ec2010639180e2728b4c8beb1aec4ba41c1840a282201bc037038116fe07980e10e7d10ee6118836886f308c407435d86ba2f14419435d86e20dac40840378cd60bbc01b86450c8619044d18a2d06ba229c594803706b620bc1088c6486bb00dc3228a2d13460d745ce803706ba10dc1088627114910de1ba835d102910ce41585bb10590c8e33787e6852314f42968430851b180c57685ef109d094649e84db14e1070633581c0806f19ac01b81c18cde31aa094c5c511dd045e4d68636821f222c5c48928819f20fc30285f4806f0cbc01b866b05de2d7201bcc61086619bc19189450c86190462d8b29006e314c337892908da237448587e50196122409880cf127616fc47984f914ce1e2c4e9850f149a18a42c240cf88fa137406581c10d96164431b878b0f2e1e344bf87070d2225bc59f8b3d076a2a6409e80cf01320a4408786a0806f16ec3378c5b0fce0bec08b866f1282129c46e890b0fca00dc287828c822f157447284370cc6185c0944037822e))) (q (ReplayFast.packedGroup 6 0x19bc13087c48c0b19543f18bdd0bfa18f4218450b8a1618fc3f3450b8822003c002800d0cde19943e286050e7d10460078005001a07743b6866b0cde0c8e2e787e6848701fc0028243084e0c8c3f38bbd08210c8e121842f084e01fc0078005001a19bc33287c50e7e1f8c191841180e20672191c087001a20f40cb838f02e5090e0d0800f000a00341218323137e0b5c30187c5032e057401a8589097e10443f387e3107a0b0c1bf83c5063618dc3c586f7067a0d241b187b88823090c0cb8087001a0c8c01a858b0a1601fc5cd84108c0719bc3f186a70fcd090e002800d0486021c03f860300e2142a301c00d010e10940b98196881f080444a424380fe001430187c5033a01c42298605081e090c3f44605871e0982301c66f0fc61f9c5d9840f0a2717f4218447985760f020a9c51318c5022605c8089010e01fc01e803f01aa03244e087ad09e6054a208c589082211e22fbc03d007e13b40f1833f02b111e622384788bdf010c01f847d097a1f522bac1d5007a003c01f87b916fe14de19f8150864706740cb806d02de10c2130c3c105921f8a066c0cd16bd090e33287e68343003c002800d04c21e0c0d086710ed906860078005001a1ef4121800f001a00140d0826184c218f431d84310a7619542fe87e284c31ef43f383230f8a003c002800d0cca090e39f8395066e1baa0d0c6690f0504564be8a830faa2b7c33287e881ff005413040ad915a22f407f89cf125e02b4448884c815b1e9c34f886b015a045448c80d5105602e44e7892f01fe22b445e81e3034213b412189410a7e299432a85890ab217ba121c1a1022a194448c41a18d3e21ac49b8201022a246449281a112820de42f28243139e24bc07f88ad117a078c34f886b0fbe19940c784c5128624fc2fb887910ee22cc60a831b0785090e45688bd01fe273c497869f10d61f7c25f84f711de023c33288950636250c49f82ad110d068634f886b015a045448c80d5105602e407f88ad169e22f2056c69f10d61e9c49b8201139e24bc45688bd0fbe02b44928115123213140d0894106f217943328943127e225460a888706360ab20d0c7a7015a249408a89190d3e21ac49b8201115a22f407f89cf125e24fc1218a3911de224c39b83430aea0682121c9cf125e1e9c49b80ad127e249408a89190d3e21ac10088ad117a143c29f8c2d13a620ac39b831b06ee06864d382eb05922c5a08ac115127e273c49780ff09e622b445e81e316ae280208ac0ff139e24bc27988ad117a078c4a086650d7e250a056c7a7139e24bc07f88ad117a078c27680ad1232181407f89cf125e13b445688bd03c614dc2c787050882287450a893e815b03fc4e7892f09da1a7c43587a7126e080445688bd03c619444a0893f015a04542c4858d0a7e11c441583fb11de0ddc61984d90c0504564e7892f01fe22b445e81e30fbe157c43b8a40815b19444a087a7126e24fc17780ff139e24bc27684a704c622b445e81e30fbe090c2a8855f10ee02b423a858f0a7e0d0c2a540ad86fe1a7c43587a7126e080445688bd01fe04c43ef88fd1086024444386a511460a2c19089fb06be1b7c3e886f70f4a0d241a3865b015a0684127860f0d6e0452121c69f10d608044e7892f01fe22b445e81e30fbe1624121858d0a7e23f4238882b110e23bc1bb84d9112919464e7892f01fe22b445e81e30d3e21ac332818f176a250a302c9410cca250c3bd8af08c07225444345f78ac216222bac0ff115a22f41a189cf125e078c34f886b0fbe0f141df873905760e34426835f11450a6e1a189a3077e0b1c421424383c228ea0b4c98d180903fe07f88bd0ea228b407fc93f02d2250c07f866512822cfc32a40ff82d2250c07f8919139e27e44974169939e24bc07f89190d3e21ac5ad880702d20dfc1c783950d4a221c301892509a217e20b4c9cf125e1a7c4358b5b100e1f7c121816910c2077430b882b0cc6157449284d10c6e1e5c4d38a450c8a228a121c9cf125e03fc48c8535135905a64e7892f0fbe15d2094c243015103fe4038b5b14321e5c4d3812901fe2132094c29b1282201c01b88bd02522d6c34f886b06f2310430240ff900e00dc45e89cf125e1a7c4358b5b01a2137414d89410f1a05a441581dd0f2e269c4c488a3031e12243ef89a901fd0ae626e80d10d96136c1eb878d12de194404a429b8bee0ae414d8807006e22f434f886b01a204a449b893f0d4e213410089fb0c0b0cdc44342b9939e2b14497429b900e13745ad898c82d30dec2918a84825304a445e8a090ffa04a615c89cf125e1a7c435812902d214dc3024129927e17044fb88a30572201c34f886b139e24bc14d8941127e14dc353884d05a204a449b429b8d3e21ac40389cf125e0a6c0ee882b019206f415c8b5b0fbe199449f8943055a180c57949f7971e27dc332893f157a250a5c7c7df139e24bc43082b507160ef2579c887124a13442fa42b992321e9c15c4a318bca305a15cc807006e22f45c7893f139e24bc34f886b0fbe0b2415c83c514622184415838b15e52e3e49b880716b61a7c5c7886a962f1a7c43582cf05a22c5c4434b8f89b630da07fc19d01fe26ca35fc9cf125e1afc4d645f7939e17dc4974b5b900e1a7c196886a8937015c090818b13ea073224bc4970936056a5a7ca6514012b360ea834300ae13bc0ad414b839a) (q (ReplayFast.packedGroup 6 0xa643084423868610aa1f0c01b10922b1c3a883a586f217941214279856216f413c816b0c3507ce2918b92809f272c31b401b8e02006c433833d10b60c8c48a83a5166605d41f0880312620b245eb83bd0cf206b404885c1125a013c05882f303ee296c4988883064e003c4f88704809f006c433833d10b60e941f08b3302ea0c8c0f980fd17d2013c08a800e87c3006c43380ed18350e9600d838990ce0cf417a4323935e1e0c5f48a70803724cc31e801a833f30542d284bf1715006e3d688490ef616a4499819f003624c44418803065a0b8431d863f0b9e14bc508889f0bfa2ec41af8387104e2394522892112be139c3c687c70c6d006e42488b910060cb400d8797134e0c8c41385450712227c168835f0e0e0b9c49680b90c76300a191ca450ef1006e401832d1262006c31b42e58a5e28120cfc7ad0ef624cc2d488491172108c1e9863b142228341f0844b089a11044968201033e220c1908931176218fc0078827113e270c4bc82e4833f23ac1e983230b22270c0cf8753124225fc1f985ad0c160e944984323864608c40ef8a488a27302428944239172108c42447b5839a0562211c3430c7618fc2978a11113e1274252835f097e051405c80df01de108c4ff8ae511051eb62d489330f4e24c20cfc19f007a0c323d3cc4f0d4d0b96168836105c91dee49986390ef51e1e36587048ef719ac49a47798c7e227a2d4c5a90e031c044994751925a1afe2e089308b531afc1968915126624c416485a9110617bc19b88271332227c39ccaaf14891c162e288ea8b530cb426e80d1155e27ec0fb85a9125a080442486a70a1e28643c6896f092a17141eb88ea8d7f200c49886bf11060b361a182c9059a0ef41c881cc8dd716ec1e146bf86860b2425988270d7e24541908c05122a2afc4c646bf86c2186444f46bb872a2bfa35bc37717f50b3619c83bf078a0b342dd42eb823a024214ec36105d5035e5a180d7079906ae1f98ab917022712052c3bf053a06ac05280908d4b0b1c524469f8f36041c587469d959e2512002c00514850a6e002829a8937001424d414b800a052a0c2c00503090b0600282c08ce7001459e465d800a2c6a328c00515d9187e002865c8c3700144d9428f800a0a3a0b2c00502c90f8600283e0806300140184619800a268a156c0050559185600287868647001419141cd800a0732011c0050045183e00289728c0b00144ac4603800a24422fbc005121917be00289088afb00142be45db800a2412118c00504610ade00282b68b8f001448145bd800a23fa1e7c005079d10b6002842c856300141584423800a108a2ddc00511f916e600288f88b6b001445942b3800a0aca2d9c00510ed16ae0028842812300140484575800a1ce22a7c66d128914de55a89268a270d9434e450b8a8a2c9432a435386be2c0a0c4c00502d6062447f83530e45053e337877f0cd6053a218c37b12e910460028779079e12fc26e87f70d761e121fec617072e198a1fdc63314650a862d582a087ef16ac61040ad936e02b21d5ca2501590c8e33980ac846308c4056422d845a02b2151c3f701590a4630c80ac845f08bc05642618b7a02b2119c5b9015906862d582a2822b16ac11940898b6602b2043c5ab0c3501fe30a80ac808716ac1fe40418b56187a01fc5ab0b8d00f62d583fa801f16ec056400d8b6a02b2002c00f000a003408a87e70cde199433687c50e7e1f6414880410a1e00fc03f84310a6a1e140c7803d0f72274c3ea85f70aba010c2f7895280ff04543f3800f000a021a01fc00d0082143c14881150fce19b43ec800f000a14a42838785113a274c01ec1150fce0104337818f0f7219b43ec87c5000a0034007807f0e9a00f401f80b901961eb40f18536808300f4020800d001e001414882610e5604543f3866f0f8a0c8c31b8797134e104414881150fce19b43ec866f0f8a0014006800f00fe1d340d082cf06f60224173426186461f8c2dd8260864704543f387e30cda1f640078005001a199439f866f0f8a010c51c81e30f922ed41914261815a0eac08a87e70fba179431b896304c110464ec87b8864713343ea4043822a1f9c33687d9001e001400686650e7e010c25f8b4d10010a4608a87e70fc619b43ec866f0f8a068418d83270f5a078c56d426183420014006800f00fe1d3408a87e706fa090c3dc87e30cde1f14020803d142e07dc16489d684870b3c1908993040225ea08ac63b022a090c28484308487003c0068005022a14ec3c18669029f18e439f41158fc618f4289865480ff003c002800d00fe1e0c3368669064501fe03f8005052214fc3f3800f010f0034043407f8fc600341308005001e01fc285873f0ab6227425384110b1212fc30187c504860684353883d05861f9c1bf838f078a26fc18d814f05ae18dc62885db022a1e2a285c6650fc62e6c3f3426184c201fc0078005001a2ef43f380878cca190439f407f8822021c03f8005001a142c2a7817304c2066421380708a9f18143f387e3001e001400686650e7e19bc3e287b50a1626fc1b3841100fe10942ad80710b12162c44e8199097e05742ba837f0a9e0f022bac1a105ae0d2437d86ef0f1e118c31b87ad064215d2130c6050fce1f8c0078005001a199439f866f0f8a142c2088087086205cc2368b210332114c13086610749098620886050fce) (ReplayFast.packedGroup 6 0x3c09ac45908ae115419183e70e1e1e2c3b384090d961c7c09a40a78afe029c2bd4513920e2b8c31d85128c3f14e432a460581da2a4a2fac78b0d8d0c8e22c845706450fee1fd885e8bb714f455b45138c7a126c29c8c1e863f0d94289401d863e0072267c2e111c90ba626782e88b530c7c2fa403980722f9204fc343013d163e0ea89568b1b0c7c569458b86861c022c4c1df0d49001619b8004863b0dac18e4587863e3102172c4a905c90a3e041828e8ad70d144b044fd8ad613f20f3c56b03cd13ee2b584fa88f715ac23d45678ad6159a00dc58d003516162c3801a8b07162c00d457f8b12006a2bdc585003515e62c7801a83c3078400d41e583ca006a0e5c1cb0035073e0e7801a83a3074400d45598ab2006a296c52d003514ae295801a8a5314a400d45778afe006a0f1c1e3003515ce2bc801a89cb139400d44ed89da006a275c4eb003513de27b801a8acb160c00d447588ea006a2b0c57b003511ce239801a88e311c400d455f8aee006a2aec55f0035156e2b0801a8a7f156c00d453d8aba006a236c46d003514d629a801a8a7714f400d45398a76006a235c46b003513ce29c801a83af075c00d41db83b6006a278c53f0035139e2b9801a895713cc00d41dd83ba006a254c4f10035126e00a801300161bfa23bc233120d0b9631d863d05c91106007890687f7241c156800e87eb116c22b84550b220f5c5b843e78b2209da191ca4d12fe12ac317827686170a0c56586c6855b0ab42c882b112010ab615688b10cde19ac2e7890a855b241c13b87630f56116422d82ad06360cb419087fb10fa0b2435d890f0cd2006c0f183c306fe196a156c90704ee25fc3c58637055a0abc334801b061621043d388f709ba22443fd430b8562240413b8769134e1c1c31f8896855b0ac4480827712fe1e2c31b84bf120e1d844f38769134e243c18588f70b9e242c336801b055a21042f282010b410ab616183e7103e0c8c156887c87cf0b0c0ee853912aa21e42da432386f625d405c80c90ff60d0c0f187010b6a0f0a18cc37713250c2e26a8a67098a006c471861f11f50ac62e08906855f199448542ad866e0ab2141c4cd01b109de22b845b0b59094e07a89e10a860f9c25242358632107a116c32d06561fd2113c2b104fd06860e4857d0b7a2f3a0a3c277056104ce15e82af0121006e00d8440813f0734115814713e9006e04f813300361aec24d409f8266027c18d822706160aec00d89310cca16a449a4133813e200c0998327110504ce113809f10060cb4433832f11720844464409f9262006c116889f044e027c0fb820b0422084c4338783168e257c3c681330c6e12fc2e2894d023600f45634133845a227c04f82270422219c09988271006117c382409f89ce027c11385f10c02190c508409f89ce0c8c45c8227057608d404f8867067a0a2404e85da813f08d42e288eb0b8224b40078591064622e411382bb09ce08b444f8133104e117c40183430d76291c029888306fe091410d81a10f320a0c378809f0e262b9c31642358b8a23ac2738323117208b444f8133104e089c15d85b50776219c22f88031336024430b862d04a608d21ddc2bb1305094e2238476846b0c8c45c8a69044d08b619188b9044e0aec1168867067a006c3328935071e0ef2116c22d064622e4113833705762662116c3231172089c15d865d1106006c099882706f6200c064897512be1e343c38930826704cc44f801b0c8a126a099c93107ea200c099878b0f0d04ce3d68935064622e411382bb02660f042be83fd0c0607241168257046a190c2b24235844e158c508823f0c4d08b64bf897d044e0c8c45c82bb02660f042be85c1125a1eb449a861707fa17bc441860305ae08b41558591043608d416285b10612189c14084a90be224842b18a1082670eec1fa8803064622e42f7888305ae006c099825310ce07dc1b183b517ed0eee00d8133064622e411382bb07f504ce1bf83231172089c2f7888305ae006c1fa88030576091c152857d078a0cf44338363068e1bec34286ef0f1e262418381330c6d094e113832311720aec19e821104f605d459982530776006c1fdc27f00ca16d424d42538afa063412943f5844e0c8c45c82bb09650f8652b828287130ccc17b4227844e1102191c66f0035089e563838901720c8c48a89310036212435f892d0bca089c3c6896f13ce1f0438242278d7e089c44f83e110ce0cf449882c90ef2200c191891514320c9c4cc8882844f212400d836707120c8c48a83e110ce24b42f2822707ea07dc1068a1716661d5c52a43f587c2219c19e893105920e2412285c5029a0f12113c3e110ce006c424833d071202e43bc88030646245426e89310fae086c1fa882716661eb411389350afa18121fac5910bca0d9c29187b90e622e4c519865307f61d841ee87a307ea09340fd81ee8f731e741be85230ca50e261f083888f5b199400d432386460f8442d88668ef70834549432387c2219c19e83228ef30f8443384e7068211044988751859216a2380c1df15f1110600d864b088119e61e9859f0c33164400745a98c0a0ef40ef85b48a5f0b2430c44e78936006a1f0c01b07c2126e332893486730ce424d444196ba22e21f0c3e11106110400d866f0d7622e2220c44114561f1a220c93110060cb400d884906f21704518892c8857))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfa1fac4d907ae167c3e085a5167618bc2ca801f0186123c34185150a420fd20bfc26b03f6058c0bf470192de279c247849508fe1204069848d0dff07ec22c46fb92de279c5a446f1938a003a091c11901b62c2409180908d1f039c06d873e8ccf19bc2e3c5cf129113f615b862c897719ac37d44b78d8e0fcc3af444783b60242001c00312350976275825c87c7143c2c140038b82246c001800e850f14ac29c878884bb11c429e82af07fa049400d400392363164607800280df0f1417881b707c615cc25e40038ffe246c12e8003123a18ec31e85410c3e1e22001c28711020c9c48b86cb0f1a279c00188b5067a01bc42285e50663285c0fb82f284bb19b414388810ffe0c9c48b86cb0f1625f400188b512360cf4164859100de21144658bd70a260ef4411837f0d1e06b4010889b03ce0b5c0a4c09308a9000e143888100de0c940a487ff00060cc20a4c25d122619ac48f828707fe00f4223867109da14f408d84b70afe2f6c0a444478cd6247c33884ed0a7a046c5038641096e2f6c3c481490886006a198c25f1239000e32586670006247a143c287116a19bc48e85cf0de20a1e12e891307fe00f448d88c9163a0b3422384fd17b602c425d425d87fe245c2c8806f108a1f3c26683f304ba171c48f86ff116a0cc459a8395020e0a1c10d8a810ec21d9c3b189e70e3e2fcc25785510906121431c8663123a191430585e5113626042cf81fb170e0f1a37fc5c70df719bc2e7891c8b8f171c378c66b1169171e12e8669088f246c09ac5c7026a111a377c66512390976440825d123e1bbc1f984cd07fe0c9c08886cb0f1629345c48b6d0cb22fca12ec88104ba1b1c3c582e90ddf303c3ff46eb84060f642d146bf822612ba12ec88112360c6c1928327116a1d443ff41a9867a0ef41df85750352191c1aa82f313c60972352c38f07ed16361cc85b50aea07941e245678b760794002451385e6235c5ed416382c2058c22c43f7867a0fda223c33107ef0ef41df81d10ae90afe1cc8574854f14f425a406f8d7e247428982a70ace01bc48d418d85120a0404e82a480df0b0c108833d04f60a245a58027013a063403742a5835a0a92153c91b0ace0afc153862d088e256a153c4270d4a1afc48e8567054e01a41088281001e0fdc289866d0b190a9e1538284857f0afc48d46bf8ace195431d863d0f121a9448d82bf1355159e2b3891d0bfe246a2b3c567123517ae108894a8acf199448f866d0b5214fc2b3866f116a17ac2c646a58c8a247c332868f8c7e247233fc2b30c5919f60e881e5012115062fe85408ceb11d400d462783ba0f022f9c4750aca1baa2f5c1e50bd6208c2c1852b123a143c00d84bf0bba0b0c2f98665123e289c44d8369161517ce161896a8bd7077429685828b1b16d42c6883c8b5318042f887888b1b0b0c0e880910c2e0ff429f856115d218b43008788854b0a9404845678c4611d433185b50a2719bc45a44d786f616a2160c2c1077a07942d5449b8a5614e403c448b81e20cfc5b344778a1a159a21ac161017605f211ac4350bd5071616882e70dbe25f459584d7150616344d28383012f025c0e24045808a08d218fc045063d035e02280d688b701144c7401d808a007222cc04512d9115e022868e88ab011452743cd808a0f321e3c045078d11060228b50870b01141c241c5808a071220fc04513691066022841e882f011433a4415808a19fa1fdc0450e310fd6022872080fb011403e43e7808a122a191c0450cf908260228208856303444fe8a18855b11b42bc427783c615fa03bc0770c7a18ec2e08ac880ef01dc30f866914bd04d60f285ba81db208c46c87ea80f719ac45f40798cd6236a03bc63d0be501563f680371071011609a8441083201dc03d8415082e01e422b8459008a23dc02a88fb098a2dcc39e871301d904960e8809080ab144c02a853d0ddd03b61f380ec80ab0154471841900ee01ec20a841700f2011447b844109b20fd4076c2b1165d0156289890b04ee13ac289890b055e01542da86a480ab13ac1578441055a217c19e832301da243c3318055097204940488617120d0c8e275805703c605641e1811f0ae9015602a84eb01da243c32086430972126c095846b03a2006a02ac4eb08820ab442f804511ee2ac419980550ff600dc45882af0bee16ec1158286855f11cc0f2801a80ab1104156885f066604845f889ff00a905260a483e305ed04d6289866d121503b628982ae80ab03b437f40458a26242c33683fb026a144c48580450a7a1a92022c9070562240447d8045097e12ac25487fb0646238a022c8fb120e0ac4480805511c60114007440983c6055202ac5131216015413bc66f1161015648381350a260ac4480845b08ae11dc2c885ad0ece25fc38f878b055e243c2ad85b304ee1fec078833f03c6056c1e180550b6909de22c845709a212c431b810702220c6c59a887c826b0ac448086bf0c4e106420b841500f601e403b86f111c6011401e84b50fa501162c8827712fe1e2c3b3871f0e2a144c485845908ae115426686c70cde12c42048135063622c408380450ff6078c0ac46f18b8a241a35fc9070466189c48386850d7e2d62377c2af121d1afe48386270d0a144c485852909361904352c665121d1a1623685350af5189e48384bf09ca12ac25488fb0ff6238c2e089010647) (q (ReplayFast.packedGroup 6 0x24c336804b01630014552404b87ae29cc2c8872d0e6625fc36889770b5e270c2cf8bc30b9608040fe81c10cee1dbc34b82350096102a034c33b024227fc00280690eda1a1c3618bf1045608bc277803d016101a60028121067601440ab84ed00d2020c045830f074219a44614069800a0cec09081c7102e0014090833b00a2055c27488b5016e216406a84ef02a200a45298a6b10fe08bc2dc828f013a286c551888f05a222d445788bb0b220f5c34581f7040200cc41c806907d502de19d812113fe00140568b5311a22eb41158bf109de00f40588c450ed902c619d8bf109da048409180b7175206c42868477143605c2014c005016230340588121000a0cec42c8029111e254450d839b073a230c0488053051e17aa014c0b1067604844ff8005068a0d7c550883900522fac3b640b1867604844ff80b1068a0d5c1ad835902962fb4509802917d61daa0a5cb6f086d02c6090833b0296077c33580b1143610ea0efc33b024227fc0ef885714262b440148beb137d077e19d81211436077c1b6820b8cd621c20efc33b024225441ce839b0122014c50d828f02a2077c0f8c66b1061077e19d812113fe19ac347414b867604844ff826306d60dc462b8a1306ba0e6c50f8b7f16120242034c427089601a41f04087924e1714007814b000a021c45b414b800a22dc335892a813f17042564087807a021c33884ed0bb5021e33786391251010e14b803880530cec529822b0245002600288af0012001445786570cde173c47940098cd623d2002c241067608dc529809f02960b3408c8005001200a4016820a80530024002814b059a046404f80290432082a014c14b0676056c0ea8009005200141668119020e077c04f81f70086171435d8231042a0ce2021c30d00090026002814b03be010c11b833b047a15d40148489013e00240f8820f041a171418085670b160e445b082ab010e109c1f7847b08250c0611b833b047a15d410685c5000a052c166813f0601083611b833b047a15d404f820f03be1aec1068029000a052c1668119020e07dc18b815b03aa0ce619c866912550ce619c866917990ce642e88f5103a154c39d84c0862f083424484b315a900160f1800486030f0c1ca8542807f11d401f414b8296001211bc237013d08f61c98316841719a4216402980521714105823d06020c3635d85428603077c19c804309ea104c0f184730b7616f2166c33b0c3508f619d846f09ea171404f8031081a08f42a183950e3908f619d81e3092e15e2105c9bd0053027c11e81df06760b34186820b043200b4014803f0d76247c33481e3030a056c2dd85f31491082e04f8237047a077c19d87850416083c529803f0d76247c33481e3030a16ec2f7847506021622186c33b02322cd448f86690272246a166c605059a0c34328842d8d761cfa186c2cd0cae18140ef803d061a027c11e833b0cd2078c25586e1173203ac37a842d0ad2005c0f181850cea16ea37ac1e3013e08f40ef833b0416083c01f81850b7611d42a5c54b0af10b360ef809f04320b32374c3d50bce2c1a370c1e30956056a328c09f041e1942302c11901be1812328c1df059b0b3401f461b93ea1ed2302c33b13ea07340a8429d85a20a72120c241013d17ae0ac866909d90c0603a8451060116fe02b84f702b1027e0028227013d16f619d83c3173215d22b3c1cd0676162c1758154846319a439f41df8462077c00245438cd2251a153c4e5054d13e60f081cf012112b633585cf0e2d111653388f0885314e42958ac8884b136439743558b0615fc23884f886a312a42388578860310942368583037215a216ac0f709490ad627984ab01d626842bf8035032d09f619f89dd10b61d34617860484f313dc370425b801e2512113c2b5039906860cb80270331062631983010959061e007886c830b078c1e14165866e00142b381d10aea0ef209cc3370592159c1de4097826e025c09c41478402179411c40478c960d8c1bd87f3115220c4012c259004a109c217825b008e1cfc0358213044d00960a3827902ca06142a1825900da06640b6816b0e7e00b439180250512095422280a9012105960a3825905aa05940c3816d0342084c39f4147828e113c2a14147828e0aec2de414787520d440c4835504fa051a0c4c16f03121bd20a3c1470ca210a20c4c25902da062439f4429875210a22deca590502096c2a1c6490de914c60588870871b11c40eb84f70af10e2e3748a1886a3096446185ab00ca0e2c2be838d0b7a10a41a8816d02de1cfc39186f48853096446181930c3616fc43885310dea150c2a384288a632e8429884299292063c48f40b1816210a440680370e3102c638788c30bde230c38783330e3e25242f582f3163a283c0588ad68e3f230c39882ef123d17ae46188311362251c2f5871e8bef16ec56c85f68e3f1cd42e285c10e1e23d44298333127a07cc38f891e8e6b10a4390470f8e1e1c6648f87190e630cf438f47218b8a1f3238fc9af13c62b5c538873e8e33199c461470f8852203426e873514c21c3c3c684290eaa2032387c96f0852203438c870f10611c6606584950a4631aa387c429101a00dc461833d11ae278c56b85bf05e1043e1f9859107ae1e2c3c68795149a25fc4f3871518622ae45d285ad146a069c14b85cb021d1c160c58121051e21fa37fc5e70bc2) (ReplayFast.packedGroup 6 0x21441058853109e03bc0a280a513de1fb2077c20b10a603bc29a85290c822332106c62f08b503be077815782ae082e105866510a219a4172420b8cca214441f80e70cca21443348c4e83bf139425041cf89aa01520e3c66f0cd628820e0c471003506be31d88cc832319bc12f885083172e544e1418791a620da018c0f70dfa0cf454988d700610416174800e81cf039c0824153894a1ec423082f881cf018c41a81450fda0c9c57a86cb0f1625f41ff8153108e0564073415380c620d419381111322055a073c0e709ca054a0a2c14502e318f4146865482b319a40abc63910a505164288145106603c40ac414590a20514423815702b319b425584a082af018c41a8321017203ac407837b12ea257c3c686c6828b13a40a283e9093a26841f2872b00ee21443328b4110a5051627483ff16b204940a2885109d219b4058846d109d02c63368665016215ea0a2c4e900c620d45118a99101e02e40788833064218dc3cb89a712ea02ae1b080aa824b0ffc25f8145024a214424e807702a72d640a5c44b0ca9051626f8c4f10a204965558123108a133442384df097e0494427413f8a6a14a446641258a7a190434286431199048e26c805480d3192c1708068814b018c41a832114f219bc41c8645106e0154422866d0172018c41a82cf0dee0292090c97d06420b3c0888a8305d22a3414a8224814b0774279819702ba0d241bf8bde80d306bc052405580aa01a441980d5101e03443f680b90cca214c090878b12fa018c41a83210cde20e44ea842306fe1a7c2da412180c620d40348b05106502c629e885280d302c457a833d0752015403188350cda1994429884f13aa1a9441b82d70242032c03487ec8243183c407406990a6212c02a80b900c620d43d981e3030a09e42da883f0b1613b4423847d001e2e4408786c680ab19b44278aab00c620d4090884708fa02c402a81bd0cfa078c1fe87ed0aa20c9c30e405581620b244b58121108e1224031883500aa1fb431b89d30f16143c5268aef06a9015605882c906860f0c2da847500d213dc02a4121816214f40318835059209741fe867d00aa0c6c19383c30fda16d4276847500d1015631b883f00aa1e344b780950b82212a052c645106d0156052805480df11c427b801a80ab1994336883b10a601bc4ed815302420f9c20c80550fda048c41b866f107227541a181e31575048e2cd806f00aa1fb441d87b3024a20fc600812317761c6c419848103810496031883505ae213c11985910cde18dc41c878b04ba0b1423e88468247166c600871b092a19bc0fb852310721084407406f909e01543f68063106a0c6c1908325106620e44ea86a503c617141e188370b6a0b5c23a85c100d2212c600800f09da1e04423405580c620d419380a500aa048c0a940558cca214c4278125107610640078063106a0c9c0988055059218dc3c689e712de1e2c2cd85c5107e300401e82b905d22ffc28c8833108e07dc19e806e824b018c41a83270242048e4b78aac814b177c57b406380c60cdc05241218a3e10e208ec3bf023a0ef2052c063014a0e544298393072219a4427867d0b660f12052c06306220c4c05283bc823b07442d9411b8cca214208cc575007d03ee1fe867d0b0503be336885081cf139424e40df8b5a16c414b822281b7045c02184b6816f27ac41f40b18cde20e2031c83900c620e431c866b10a502ae31f8836811311c42bd40638cde2142030c9af01f21caa02bc4ab081100fe01f8125078501162ef85e3008900fe0f283c2805f00bc07d84a0805b01fc11983f90111009e19d867117aa01840558027005a012a013c061010202ac099867103c2014c5ea805710c621a419d84f710ba00b40a8886d001e11d401380a8805b014c19d8081076204cc0f08119005a1dac1178063007e02a2055c67100c20784029808117aa015c014886308fa21a419d886d001e0adc23a85910152171442e84c307e601a40138151020e12bc0d5873d0bba1c4c3c8402780520cec05c8145004e124c4ff876b04361002034c1e100a602a40ad854b032215e202bcbd50ce20cec02b80ef01be03ac3b580690156047409f83b100c2061c01f84ab0a960b2c436403f88e600fa055c0690ce212ac19d804b10fe0562034c05300c3226410540578ce212ac19d805700a60184048811d039e0552030c06910e219c403080878cca21ba034c33b16c101862558c4f0941015e19d86710956056c0f084a1189e21bc44c866510e100b608e81190676014c5dc83b10ed500a6014802d010e048419d84ed14a608ac117804b10fe02442df81b9007a2ada025c05303c20562016c951010d00a63388029000a1ab2014c0b1000a021c02b84ed00d20cec09089ff00521db407788b5016e216402588af01ce205c016802707ae29cc3998977138a270c2ee8201181620e202bc005010e0cec09089ff00521db4025895114ee08bc01e8a74809700144f94029810e01a405c8005016e216445587c30052048419d868701b6037c10d822f102e22d40258057031613bc38281bd10fe046c50d809303c20fc4447851b09aa170c45d85910b621da43b089a70d9225bc14e8517040208140fe80608097001404380b710b201a406f88b501b6205c19d8687045e08ac10d86c3015622ac3e18121026222bc01e8a75097a12fc27681b90122))) (q (ReplayFast.packedGroup 6 0xb5c16241cf9012073c32a85fd0e8d073e29c8746839b1a9c01641af8bf600b20d3c2f305da0bd20d2c2e90be90546238815083470cbc3f78325004f009c42a419f8c1a092c2e941918cda21ba0c4c52d02b1061e275801a830b1be43d4865a82d30054005801307a105660ac853918b9056659484f11041055e1a1818482a719bc42c415189f2006a0a5c2d7070e0d1a0a2c0bf0a3e0f3208cc55b023104fe161802c825f0d0c07381cd072e29f2092c3bf078a28a40da829f012103ee4f180fa820b0cb419087eb000a204a07dc9af185e29c43a640e7877e0afc1e240df864e0c843f5827d102103665228b8480fb18e44a3403b81921ada00cc483058900061f984cd0b2200ec00082030dd60494586818b0ea61d7400c832512fe1b7406f8ba50b5a1b5c14b866b075e1ddc13682750b9a184201dc3f3099a164401d81250b46062c3a9875d0eb60c94197897f0dba1c540738407174a16b40f68695043a19ac1d7826f0e122d9201dc3f3099a16440fd807d00761cf452686d10f161b1c192832f01cd01f61f984cd0ce216443b0876712fe279c38a878b0b3e101451a86c70bce0cbc234869b080d00ee0fd83f3099a16445d285ad052e00ec51a87110e2a279c3ca85cb0d8e19ac19286110db6037a01dcba507e616442d6829703f61334338803b064a03ec31b403b87e616b414b803b099a037c08286d907960f2403e81a701b103ee1f984cd0b221e2c3c68795149a25fc4f38715007616b42cf84050b96179c22080fb08ad049626683b30315043e2c8878b12fe00ec335810e8247139425a411b8bc2179c1fd410587e616b414b803b01be00e436c848500fa03ee25781a7050503be14c872881cf037c20386990db102de2f385e112de0f5c5988700814b11fc28a848e80c70f5c26c84950e6e1ccc364897717fe271410181fb0bce09ac0b1818080c3072c22340358d5e0692018c0610062018c45780b703ba18fc052863b0c7a03d4071803513d102de31c866911e9018e031806081632bac5d787ee80c72b8c1724061982600c60168031116a0184431833d0a25018603083430ffe01dc48b83530c7e226a030c60316d216d448f866903ba0f14164891a806301840318031063602c42f78aea81631514591858f03aa03ac0028197025e2c3c0a8805100e2113425240ab85a210741278a7b068e068c2a6406180c60184018c3ff01561514436803105a902ae2a288e101ee02962a2807707da1952030c061005a142c31c863f014a1c1c4af878d14a1029633488a880c700b40318859014a03ac3fa807711760d4c31f888e814b1514052814b164d02962a284a480c71af44cb4061805a01842a283ff0c7e01dc447806310b203dc0a9865480c722ec016835f0e0e1b944bb88bb005a080432a85dd033d01862a281dd00ee18fc15a863b0c7a00d446280150026002c30a80f70e862c541a98bb6806b151432a8b630f62114c2c180e3006a0662016c02d00c603bc03040698d961e344b784e301a20252016c851005a02940348aaa814b018c0308191107227ac41f8123108a20cc07b80b680c7018c41a8321064e02944194061901e27ac41f8061108a048c42880ab106602c43f680cb01ce03ec03b884a815727ac41f8061108a048c428880f015600b2030c80f020a21440168061015620ca030c19100c220e2082c02d032220e41bd883300c30cf44f18061016f0cf43508a9280ab089c14d402d80aa046c0318835016e20cc190802d108a049426284d9108e20fc09f810512e904fe36f897d032220e40168845024a135426e87ed03c6136441f805500c620d405b883306420d0c14d81870b7d04960c8884f016e20cc031883513aa0c8401688450b8a18dc41f8797027e269c092405580c620d405b8833064200b44228055108e13140a28191107200b44228055108e02dc4198063106a055c25987ed08ba2dac1bf862682af06444ea405590a600b4422805505de21420a2c169101d04fe0318835016e20cc190802d108a064441c80770966212c26d87ec824b30144074105816e20cc0168845032220e405c80d501a2203c56687ec80ab02dc419802d108a064441c818f00aa073c25f84dd0a7a09dc3f640b7805a21140828851024602da082c02d014a056407340fb8b3630044f240ef82e214cc2a381ae81cf211426e8063106a0c9c03b884b01ce1774077883f011e1b2c0fb878d12de025405c82f881df211403b884b01ce17741308063106a0c9c0c8883914321e3419e89e70661039e30f86550a5606ba052c191107202943f640b1832220e4052c9851856064441c833f05e500b601680a502b22142052c66d005b213c4f5883f014a2144016846d01622334332864310a500b64f5883f005a02c40c88839014a214409f80fb155502c64f5883f014a041442840a5989e039a016c063106a029441989eb01de1fb4193883f016213942738847022200b43c58063106a0c9c365402d908e15440928063106a25f4526894f096206241f983090436039c4288665005a214a058c0a5106627ac0588579189e14d42948851119a0416332864110a502c6031883501de1fb4193883f0d961e2c2af80e710a219940588853020a211a077c19110720cfc07884ab0946122c2d382f6814b213c2e28063106a0c8441f81250c6e1e5c4d3897502ae) (q (ReplayFast.packedGroup 6 0x17041968250804b298c2e288f5050a0cb42cd86cb0f161e5c37b89a70cce230c0a38257027e2524130883109e60774012816511520dfc16880c7131109860648260828f0d4c0a38a211151098649e832d12ea036435b888d066e0982142c1310e410a0e2d581e50ce50a064058037123909fe06484d684eb005413a427b864e17e213bc4810186124213ac0130016053a12cc64904b109be225844f093900b64d5802c804b0094016426d8cfe00b2131c5a900590986160802c84b32e9c016418d831a00b2099c1330059095e3d3802c84870eec016421388f200b2108c2630e05082e13182da838b308c016419b833600b20ddc263141506e612c802c836309ec01641a5963200b20d0ca97005905ce5ba802c82cb20f40164161856600b20a5ca9d005904964ec802c80cb0194016411984ae00b203ac26300e90406131860880d701ac01640b3857600b2039c26300e5028e4c3802c812f0a14016406d80da00b203ec281005901ee144802c80ef17c401640718c0200b202bc5ff00590156109802c80970af40164031842200b2011c6cb07ae15b200bc023128a025c00b402f86fe05242d540238c7e005e00b866d0cd201f44a2401d8b2212da00bc2770046222419b8017005e0074137886c803b229413b88f1000a202400e882d065a117a017c2770046222403883ff00aa005a011c01704ee008c436833d0061008e13b8017004602e400e882d019220240f183430dc2028c02b40238642229400e882d06c20b5c00b827705ce1b7c4be8023101212ac1a181e3025e251c4c88107009616fc34e8c4f0af22efc24e4023914a0b5c190801d105a0d8417382e100ee251c4c68131002e007425f84d1124e14f40118a910a6a00ba03bc8a505ae0c8400e882d06c2005c32b8a5d09c6015647882e50d39005e452801d105a246c00b886d00aa005c436891b114a02cc16b8321003a20b406a836105ce257c3c685371012005c436891b114a02cc16b8321003a20b406a836105ce1b7c37b897d00ee09dc253812f128e0e1c11d899102960d241498b0102be0584340401780ee16dc059801710120c9c48d893900f623c403b826080f7007441680cb09ba1b2c1eb878d12de025424a85dd0a1e148c32a894480ef01ec4a3866900f6251c059891b04ee040408c880910da0c9c19e8665128a01dc31d893908520bcc2c88a190caa07dc5cf41199236229400e882d020201544044101914a02cc03d8947070e0b5c48d8277003a20b40f18343002e21b41b080d50642049203dc91b00f6153c32b82ee80f7246c13b88a5003a20b4080880901ce01ea080c12f04ed039e19e820a816709dc44480b30c7225143368070816709dc4a3866902c901ee02a886c80e30cdc1ca8b610232176202ac32d0e7100c64f189af186a09d200bc3411792005a011c4e509710076018894700f60074059886c803b0ea400e80551012039c4a2810103ba13c4011860316d201dc1e288a512720aec2ba89d506a606c40dc88f1033206842c1846b00e10406018854281cf2b3c018c2770062007407340b3803a235c4f18c29184e0bc2018c4ad003a22fc2be83970c05007613b826d128a00740ee86390a85007613b826d128a0694452833d10da015440480311236034419b8889059e0ea418d81750fc200741e0857513aa0d7c2c381c50dbe249c4be86f70c72251c2a18387132215741a481070375007613b826d128a06944528055101200c448d84dd067a21b419b8889063605d43f0837f0166150c278865500ee177449c806911e2007449384eb0afe1564146835f0486098200ec0d1059e11f400e86f30d9e164c27f40b384ee09b44a281a5114a0cf44368055101200c448d84dd066e22242da8399020201dc059893900ca00b41af840e8203151c299863b159102ce32a807703320674059810102e61a34303426d834a229413b833d10da015440480311236034418d8aaf131100c601881a58c7e251404bc645159d00c624482770752025c01882630c7a0a341364097914a09dc19e886d066e222416783a90636015440481750fc225141b181a501720b9c36f86e712fa1b8c595866d159e13cc0ee8283124e044426884630706025a0d2c9450cda22944a2827f04ee0cf4436836300aa202427981dd0d3a0cdc444833d10da0a0c0d284a90941069649384d1005a251418d88f1028e24e40d285b68507139429e857e84ff09dc15d866d09e607740ce8065159e16d41e0405580aa0d0c13b4055895a22fc1478054832f0b3c19088e8824b0b9c3e8895f020e1e342df844480ab12b445f805504fe251202ac19701d221b425688bf000a222419081d501d6246c278812f00aa12cc03b8655024a275449c85dd0b7e080404788f0832f12b445f81d50506251414a84f109660efc0cb81b10ae90a5625688bf051f04bc2a14283895a22fc13fc12f159d09de25688be802f278c4ee801684eb30a417840af85be058405d8485015e1d04257426f90b626bc61a8c29152509b65d8863b0c7a2b2212ac2550059015602a865c84bf09fc016424b879e128a120c02910e9011e32580470d6108f6272853d097108de3f58111104908d60f1833f04632d2c016422f831e205c1c688ae844f000c43142258a6a2ca210ec685043314a446d42158cd61fd2107c4650dd1082e2c683f683db) (ReplayFast.packedGroup 6 0xe5c012425f8742009212cc3a3004909562b1802484a70e3c012423b872a009211cc65f004907ce30b802483e3184c012407f80fe00920eec6610049074e3218024839b1904012406386ca018a055c41b0155071e26e823a805b109c01641b986fa07ca0d9c2fb099d025626c80948217134413d40af821602ba0d5c4e30471067e0d986ec8337146c147419385ae0a320aac33b02a906362cb819e82a313dc0a84189898606aa0c1c32d057105be19684da81b7068c06d416d8062097a0b5c5b9031905862cd8258829703e416c40e3865e038a090c4e303e103d625d88b481db0c6c0d340e3864e21d206dc8590642090204fc4a108922d54294800a80c3018404b4055813e0152035c53f0049015601b84bb0cde12b4338805700d612fc27184d111e601540ee406b865226340358329015212b433880570cde1c1c0e388a681131914012406b815219c433781dd18b619bc0ee863900d6025c01b84bb0652012c1688717011223cc1da86cb040a07f43cb89a7017a003c3f288dd0cee1b5447986cb0f16164401e82a71252048406d408989e612a4238808906a2156c29f806102c206942c040a98cde19c449d8057127101ae33884ad00ae19ac012803709760ca403586370f2e269c32280d880d712fc27184d103e201563378929128a14f432080890d0a14a4594404b86da025c02580550ce213c202ac36b00960734256404b86da025c1b7836b075217a40dc80e316fa03b40258055033619c40c44055837205b40b5877f012201ac12a8054809706e45be806500a6052c0e9804b032602a40b78443165103b61d486470bd1038e1b6809706d60ea42f481b906de0a0407180ed04a61dfa071c0f501c61dfa0bec17d030601740b1428f8196070c0c1428d87020c120d1c32b0345026604c8ba28513015c00b42878a7a0092142c665025f04bc01242838cd2199402b893a84bf02cc12f424f8646107c33d824f05be2c4a13ec3d709861e020cec19d012d098619f852e84bb178435542598d262f044a2425780ae23ca126c1250166295c12f41f184ae23cc0f8825711e609344b3425789c2015c4784251866e17da126c4e309c212fc126853d04a22b0c153803d0c82095c29485350f75095e053857f0b6a19f4148866284a31384126853d09ba12fc12e86430c8212d412881690a6a246a128c57b08d6233c3c4424d82621f2c2688a9e847b095433e8212846f1b0408140578c7a015a0cbc24d049e116205bc4d912de279c05b407984061bfa02bc0570c72009431d80790bfa126c32a40578c76015a0acc0d5032d03f6065850480af015c0ac86550c3e13c4627800b00260b2419e8bd705ea078c07e415980ae187c46f8159065a0c840e780050d71056616480570b8a1eec009800b002a08cc0e784110d961e344b785c50f76192c32a85c10a1e056462782870e86032c536423383c625a202bc233039e08dc02b800e846f17f4196832711be04d435940578bfa002c00a80130466104454480570bba2e5c0fb82011296237a119c5fd047a150411984d9046d08ce0f185fd0466237c19f862b078908ce2fe823d0a822a2402b85dd040209440478b9704661eea128c321000a1aca11ecc4f0956233a11dc0cb065a0ddc1c542378b8a1eea0f8c6650049079e42c8afd118106260ba818883bb19ac0124133845e22fa02ac13300aa097a0a9c15310dd03de07b809681db2e0c12c404789a2179431b87970f1a1a444f3879d0ca6143c2928351037a08cc023859101d902de05b83f483af13144ef41c183ae025a075c0b30789031e0758096804b031c01241ad8b8a005a063c0c7002e199c46181a183c62b720adc00f002d055e279809682ab13e40ad815500a60baa012c80d004a005a0a7c1dd012d051e40589290e4e229a07dc103067a215a04bc82d01f620c4332882f012e208c31d8c3f0d12307a07dca3d01f613243c5897d028e025c41181a11026053c1bf838f072e16d440a867d05ae0c1c0838157047a08da0abc4ab06862cda0a7c1470592068440980fb09921e2c52681570fd6053c2a8853d104a08dc26884b10b8a2f4c007414f828e2bec41480fb09921e2c4bf809710460ff4331867d0c1601fc53f814f104a2f4c25481c08343051c0d08395066e2d8401f41a18592051a0a7c2a704ba00f2082c283023903ee04b8823028e0414408831b01f5051e40b8a3f03e103b62d0859f040607ec1ef40e781ca03e40a740df88da09b204bc433012e205c06f8c61105d037e04b866f102d025e04b882f0cca025c41788310cda037c073881081bf037c40a8097105e1994322883081bf025c24482d1020a13243cb89a705c215ac076882f0cca04bc418409795f618fc04b882d15c604e204bc82d012e19542fe8c3e812f204c06f84c90f1a279c414882d012e177452540978c7220a441680970fd6137440980df09921e344b7850f0a0220543c5897d16561e5c4d386f705ae0b242c8864b10321ebc418823b058a087c23f814710220cf45eb83bd145206b431e863b03ce05620a3c2d7019a0ac4383854d03ee0d3c123807c812f0b2440a8005068609f4409881101be051c3cb89a70e0e015c0e681a1025e0f1451482a5031a025c02a8a94828f0c842644047821602ec09b40258a62009402385c6804b0094063c5cf0cda2522012c025123e)))) (q (q (ReplayFast.packedGroup 6 0xae449d809706f2206c48b4165815222ec15c82851275025e04b815d857219b449d4097857224ec33788bb029e084c15c893b1176053c15e88a102ba245c0ab8665012d04960ab84ab018e04920aec8bb057224ec14b8869031e199404b81651271025e1bf82b912760a5c434836305a208ec160888500ca025c190819d02ba02e41a4899d05cd0af645d814f11760ae449d82130cca094a15dc21f0b310a0e1418938852f0a5c49d82b992720a0c2e742b785920b52080c1010af1075619f81d5077e0f1414085b2852f02a445d833d052d044e2c181130c590ad61e085610c590aae27282870d0a2d6214bc66d015222ec1fb864b015222ec14882b505810a460f28ab284cb097c18840db81b608b2058c8550fde02c408883ac846b08d44a2426389da0a34603423581e2247407480b911ba1f942e285c111e624ec26c806f07ae145438d8637009e1e34240896f00f20252112c287030200941f8860b14fe01fa0eec4650555071e0b188c6836b14a411241af98be229a0b4c147114e0e04460416184760f0a0a6c9e3188d04ae0ab84e5029e31240ce4125824a09ba079c4e501e50496015819c81cf278c0734101800e006c3168507051e0772046c60b14fd01be26c80b713a1001e2e2805700de044c0b0893b034a003409285dd0a1e23cc11a8157011a001c4378377040206ac0d0880a811b015c33588c080df044c080800d0cd6141c02b88c1011a078c03741138cca0032046c00d0cca14a400681250bba143c02b8235035e19ac4608007011904061488529001a04942ee850f00ae1714377814d0cca001c11a880b10de071c0d7400d8b8a113c08085ed0c42142408b8a2f0226003208bc01302d20a1c25a84bd09da00940da8275047604aa089c1010bda113c28487bb00ae2ca41318621035e049423e811706160dcc1b3855111b6044c5a242638202015c13181610a522472131c44f020217b413181af0a121e240b4815703020df45178117824a1774287811684c7239c29487ba811b23cc0b0886f05220ddc0464101889e040415b424b815222ea124cb97001d0406080844f03a607343dd410180ae143c2ee8125020208d412484bf0242133426c87ff122603d40f182870036188c23a82c10049092609285dd0c6e1e5c3c689a713ce1e7412583d7044e09242d082010a12098a124c1250bba143c31889950491092e3ce89e70bba143c37d85a5044e0804124c65304c60dec148423591e624ec48e84d907ae1bec4e8422388fa272431b410182ae14a4092844f0bba143c0808077034a05a4005801500261eec0c08765099a18dc3c6879d0ca60dec1ba836911be236c462833d020904060ab8057024a17742878101127623b41be800f007a0604491811792ca1b1a089c2530049040602b844f020217240ab81250bba143c089811706fa088c007803d030222dc0d089650469088e0ab8057089e04042e481170226129c1be81250a1e088c3638235034222ba111c5dd12c9045e09285dd00ae1f9446e88f3001e00f42c881811252133408b86c707e612dc5cb81eb0f160a5c3088203149a1ddc36b867b0446121435f411380ae113c08085c9024a177433787e511ba23cc007803d0b22060449484cd022e1b1c00083f3096e2e5c0f5878b07b20f5414b8611149a11043bb84af0dae19ec089822283030a1c091408d8a1e14a4148891d01aa1092003c1a10cca015c092800f05c20234113852902ae113c2ee880b0fca23740b0893b11e62ca40d281210b222e5c36580210b920cf40fd878b0f2e1e3408286f70d92279c45386b50b3e0f540b1800704920e1c596400780ae0cf408286b503ee143c1c4800701720dfc0c08265069502362e084890496003c09285dd00ae18dc332878d011a24ea154c80b127623cc31b80cb0f1a25bc04a424b958613643fc42358f9618da10ac529095603c400580150026092a0a6c215006e1c32046c08d11e5049615d81250162015c22785d503420532092c057089e175409282a9057208d2154c5d50576113c28482bc824b175415d831b089e015c07182d90cfa170409281010552090a16cc057057208c216ac14f07890b360788bfd16f10b2e161866f11762e4c45742c398762302160c28104f6024215fc1a31535038e0718c390fe90866445832110dd05360a681a304310af635c832511b50aee09c844f0baa142413a400785920f0c01f81e503a208ac4f685c5048a0164003825102590ae62e0810084eb09d446d42b783a607343a1414d8346079a092c5c50b8204040d8814d02490ad6332893a856721ec42a8881110a05bc3f842ab8bce147402f83d50d510a9e16482a5868607541e2429f917e015c460414197ea08a419d82ed13fe05043b888be853b22fc02b870c8537139414384b8812f019404b4299897e13142bf8287116d09be0638157093d03ce1378b5881c303cc070876c814f15fc05381cb01210a560cc85830526236a0ccc1db0522160a0bac07704d90076305801d00fd01d60ba807480e705d403940978332025a0cac195012d072e0e5809683b7076c04b42938a76025a148c52d012d07260e4809680cb019404b40f381e6025a0ecc1d9012d07560ea809681c3038404b40e981d2025a036c06d012d010632b8040851f195c2b440258cc60092146c55b00490a061cc802484f7) (q (ReplayFast.packedGroup 6 0x171406f802b03e601fc048803d04c500ae0f08674803b03d401b801d003f19bc0ac401d81ea007c19d80290cde005c2e288f3003a068c018800f03ae02e419a401d898a007200fc66f058624a426280170b8a23cc00ec637098a043c0074011851200ac00880ab002d0046015801d008a1fd445b84d10022216419981a68023007c00888c106fa025c2f28045040208b460a402b8022011400f809701ea0a7c3fa84dd117e06e456040118512014c0ab801d008a1fd400f809711821794008831b065a216407b84a50712077c25080e107a607dc45b84a900c222bc01581950b4a02d43a980ad17b20c52008c05302ae0074008828709ca029c12f802500df07cc00b4011812e007c46085e500a6007402287f5116e134445f808f10b200440fb824880a70a2400e88bf00a60c6c0378287039a03840308085012211d414a408584b21522037c053063603d445f8097003e23042f2801d116e17140424053917e230402287f5003e025c56080f50f86014a00ec06f008a038c43a87f5012e22fc055801c811f23042f282010b8a035a037c097003e01143fa80e301ea280c3e1829f00a71b2c3c689e712de0f5c26e85e51672023c04a86fb0b3e080c0a24045808a12ac0b389f310ea0114255801f012e22bc02984cd00de1efc42c89c7042e02fa037c1c10249014e04b8875008a12ac00f88b7050e2aa40378053013e02fe0228be116f1027e45b829b020e216406d82cf06321b7c4be897f0f360dfc112801680a701bc022829b023e12ac1438aa902ae0704063826f055616143cf8053177d01be022829b0956050c0e6809e808b0a7c04b801f0bca011418d80f500de00a44f98085898a11f404b88af07ae22fc30c859f018a1d4a037c9f301ea007c04b88af09b206e407a88af117e011443a8097003e179403788b7001e062417f808480df01140e080f5115e136400f864b050e13b42bf80890a1e082c165404581ea0a7c00f88ab0f86025c022852300de280a022c045115e05e40998858808b025c2f284d9117e18dc3c689e70de1007e14f801f008a03b40228031003e025c0a087f5117e02ac0088875003b0074560401182960e2400880e50ed9007645b801d09a218dc3c58a4d12fa04444cf82d7017e2a0a0a0c34116f1011600f8859008a05043fa822d117e02ac45b84d10c6e05463cb89a7011203620a0c859003e12ac0a8831b02820afa0a8c8bf1582025c3e18859008a22fc00f84ab07fe054445b815510ea059e19d8141828203a20aac4cd0c6e1e343ce89e70f2e269c1bd82cf112a07f41028431017205542ef859d041a1b320aacb8d0cf2127a0a8c287039a0874155404590b2007c022831b057e08b40a084ab01d30554070c22b04c9011600f815710b2025c3e180450fea22fc0a888af0d961e5c3c689a713ce0aac45b80890c32223c5e182d1168e262436681fd0172129410683d30bbe2cea06ac2cf1506044405fc37f004a21cc0074045803e00d605e8016803f025c07a8045003e0c6c0b9831b10b20afc06d80d5117e171445781d7001d007e07a8045012e22fc560852307ae136400f87f5019615b4365401f8a4613641eb822311561f0c09882410c6e1e2c3c6897d12de279c00f848f092a029413b85df0bc618cc069848d04120fec0f58034808b011418d80bf00620bc44f180e0817f011418d80f5012e216415f80db045a11f426288bf045e0f5c30c80bf0c9a123c39680c5950e003a05fc3d708fa2a2c2cf82e31795011604b88bf13aa011456080f5006203143fa84dd11561f0c1eb80e90d961e2c3c6897d0dee25bc00f8b390bba177c2f1841500fa1b141238089111e02fc0e28874817f137416b8b2b069a1d140b380bf009d03a607a8031018a1fd445587c30c9e1374556801f87ae25bc4f386fb1672147c00f40c581d21892022c8bf01ea192c42c81e7008a1fd40c18ac0808b22fc32588ab0f860704117819f05320f5c31b80c50f2e1e344d3896f13ce2ce4553804507ae25bc59c89e7003e147c5bb4179838203a41a0827882eb1744308416580ae07c40f9801d09f223cc0da83508117022411b800d80ae037c49484cd11e611c4045800c822f14d410a40df839a13b414381d30972069408b811f01bd0036136800d034a01ac2bd415d898a18dc3c6896f07ae224c0bc822281570a1c2728685039a074c13a408b811602aa0acc1cf101505460ab835108e212a40e581db0af6024403581f302ea09b403888da81af1fd445781ab011217a205ec15703820d44092401f89b20f5c3e085a50b3e2cec00f859501ae105c3698206812f05741418096815308ec19b8ad90cf9025e04b80a911760cdc11d893905920ef204bc885137202a445d829710d20c8415c893b012e0dec47689390592003c05e803d02b225d448b895f03021e343638922817b22ec04b829710d202e406480d5100a245c1a189bb09560f0c2c582c081570a340a840978506057404b824b029e08ec19b83c3059215d41468025039a0a841d540978506221414b8869064222140b2815d052e21a4402805511760b3c15c893b012e0de446a87db029e063c0ab893906a223b4090819d114218dc44a878b0f2e07fc0fc86f7134e02f416980ab001e1ddc01e82850302248a142c11102160fcc2158b6c833b053c1298bde831f0a5c4348805059e) (ReplayFast.packedGroup 6 0x23cc01080130a1e144400f89c303f609ac03c8163017605ea00fc7e507a6129405c80e501f204dc3bf810903d20f1a009c591004217842f384e1064e18dc3cb86c906ca070c0bf85910042138419386370f2a1d3c3cb86c90d221e2c0c582bb0025007627083270c6e1e543a7878d13ce1e5c36486910f1625f43c9866d11ba1f940e18591172e167c0fd820307a6171447981dd0026143c25280b9026e04f408480490059004e4be8365038610d400e867b0c16007c0498467058200a2008c32709c218dc3c5897d16561e543a7878d12de1e5c364869106ca146c065819b0026125402e8b9703f6004201ac66d101500ce19e801b058e15d416081c9077d00b633d801e8057094c0d4402994de009200fc2d7070a115200ec97f0dee0b5c2c8825d0b5e16b40e38403060604ea00dc3bd078a076416040198012000404b85cf032219b4405832d073e1e5c4d387070112229a009c1c30a362eac26580cb139a03f409e83dd0236004a008c3650f1a25bc3cb86c90f161bdc3c781c30a36066c06583db01fa05f402d818d049d002600b800b000a025c2e78009067e06b42c8800103aa098416486b512ba137c33687e511ba222c453801b05ae000c078877b003a24a41f9820f0d4600442f080190ea61e2c375863708822e4200cc5e107e616444bf8019150229fc08d82210ee9004607880970cda222c2c880110ea6285c2cf81f707a60374252877f00a200cc1228451022a020c039401191ba1f9426f859112fe007c5408b97043607dc12280dd00210076005833f09d20b32004c1ad0016000404b85cf002e0644002800909be0a9c3df8bd0801323cc1d2800880370b5c1b284df0b22146c1eb80b7003a1d84388801b0bce178403180c301a601e422c819717fe087c0f7875c804f16445d583d70e6e1ccc364897717fe167c13582690335007e4bf8ba5149a1bdc2c883f3041e0b5c00c82ff05fa12bc25884850ade0d1c58383d9032d007623f86350149006e1eb851b0b2227143ac87530eba1d6c3ab847f09021bdc36e898b09a6034c00e8197069a0d1c00d817702be03bc0fd82710132093a00ec05f08ca10fa00dc27302ee0d32009c6970e9201342ab809b0ae10026004887a8017173c005401180a21dfa005c00b0ce20002005cc1d00030a2400080130002002c4458011003600a4405801d12520a1c00f401d864e044400e801f804a00ac013401d89a215441468575078606f42af85730c6e1e2c3cb8a4d0d2228dc09b8b7b1239006e008800105220b0200ac80b123a032c46e87e5012e23cc15480790e15004604b80010016222c18d833d0686202c00a801110de022406c86df12be25fc3c686cb11e618dc50c84d1123a24a40c0828707e20a8c04680248023007c0084015801600041a1880b067a21bc18d809706fe094c16083b9114e006c00a80d906c2257c0d9878d12521b2c143801d11e5006e453880b0e0e0d4c36f88f312fa11cc0a38287030d005600083b707720b04032801708ea04a2005c0010016004e19b80a9003e0582005c00b0002005c08e80970002005c007800b06360cf41a1801517be053c33e81f30b8a00941438012802b00041a1833d0592004400a81bd0cfa07cc2e28025056a0a1c035807700e21f2c51788df162a09fc35c401584260002009c7cb0bca2e5c10087ef10aa1edc31b878b149a0df42a8828710ca044458f80b1044e0fcc023885c8017025c00082c103ca08e400580130bca0df400b84750036160c25f850f0ca61e843c7863706360a42009c00b0472000416081e5050215d413d823b04a6005c23a81130036160c0f884bf0522001c2e2837f012e0c6c19e834301f608fc31b802d06d201f43c5824701fe1bdc1a3852905ae0aca005c23900020b040f282810aea094c04b8035002e11d4089801b0b0606640f884bf0a1e0a4c0ab800b0f12231400a80130b8a0d9c5c98724806b08e400082c103ca0a042ba827b04a6019400b8475039a160c00380a2805701bc33e402983c6009e1e1801f8592005a00ec4eb055d00460a783c0801b14d4156400185120004008800d00aa007c015886f003a222a00fc011001a0004015801701561714197813111e61b2c3c5897d011205a2006c011001a19bc405401d8666039c612400d8022025c01a81a3003a009c0068017003e19bc44580290112040c383895f0f1a1b1c62a400d802200d400e8027009600040d184ab012e00ac46e888b005200dc00b85c502ca23cc00680890c32040c31b808b0f161e5c0fe820512fe269c0078a8f150212dc0608042806f0cec25580c701d100d600084ab01e212840e68116803b004419282fb0002025c00e8153063a0b3c00b86df12fa25fc3378045006a24a42668c54806b0a6c4b88224803f02f4000401d8002004404b802b10de007400b85c5003e060406f803d00fd007e47987e511ba005c167804b064a0bec49484cd0c6e22543c5879703fa08144be86f7134e0b9c06086830efa022445381af0326003c2c88221096e05d41a3401d806a00061448011000203d401b801e8003007407a8011012e00040158c19094e00a416184ed050e2aa426c804506822b8411a82f08003025c008802b183224a41eb800102b5011644581530376103a015c66f0021007600880f5006e007c04b8011003a19bc2768287002e))) (q (ReplayFast.packedGroup 5 0xfcc25b810b0cb212c2003c4e5007a001c0db812a800f0b3c04b832d019a000c09f80c901b227ec01781f7047a01f400380f2801306c419e814c800b0cf415b40038002199400b800f0016015c000866b053e001400a80030b8a23cc0048121067a041416482d50d6a229c09888dd0fca025c2c8803d00420064445814b001a24a41f9801b03a219f40f2822b13ea0164083812d0ee6091410b81f70aee15941d38b110f620f4c27e89c30c1618a200dc0050296002c19e82c905aa015c00083c30b760e4c1c884750202006c14785830a6a126403a84c70711006e000842f0422010427e400d82960cf402b84e50246094410b855903ca2b843bf800d045207d45944019864e0b5c1c3863702161e2c4be86f703da264460488c70a0604242434015801e002c000866b053e001419e82c905aa002406584dd00ae041445386b511ba1f9404b8591002a222c2e288f30042006412885bb125200fc1f9827d09260a2c05782dd0071006604b83d70b22024c041808103ca11d401f837f0036167c00c85e10aa20f8c031401b812e1d4c3ad86f713160c7c3198bba8033025c2c880010b3e270c2ee85e70bc207ec13384fd02c6182c0c2834a802b025c2c884dd091204c402b832705ae28643c581bf058a11fc2e2801480130004005866b053e06840ac40058002002c002886d00ae021a002c0010cca0024002800b002e056419680970076257c3c686cb0027015c62a40098022002c000866b053e068400b400580021994004800110da001443740098012004633280008013056c0048017000219ac04b800b00ae0564460832d002204e40334011829e015c46e8201059e0ac448e815706a223cc09083530d96062c453878b07b22f7c4be802e8013005c1538008801719a40004009800219ac46080058cd2015a000c0010cda0024002800b006202cc19e8243078a094c160816b013a02840b685d7049900162e7886f001600441968219000a202a008c5cf002221bc009815100260e7c00040138016173c097880a8023002c00485cf0022000404b825b128a21bc059880b065a0e7c00d833711160b3c3c5897d11ba1e5c4d380cd0032084c0ec81c90122293427081f3004a171447980d51252095411f801280230024008800a80330dfc0a482c08027069403d807d00ca01b41608b29042604640e48090802302cc152400982b6025c2e780190012002c0008017006600d433680131116004401588a680270cf4336823b0e3a171447980270006052c3bf8217024e13ea008c03306ca00d4270866d11ba1f940e18591064e18dc3cb878d0d221b244f38011000600742f385e10b8a) (q (ReplayFast.packedGroup 4 0x1bbc003800d0007000433280010cd60a7c00086650012053c0018005063603aa002c003000a025c00b8015027e08cc0ac800f01a20074009400f8006002409f823302b2034426e8097001e01a4009400f80ae23743f2843d0b8a23cc1eb870b009e07f4102847f0902149a002c0010cd60a740048005002d00260008009000e1bbc0038009001b015c48d400980220034004800f02b200641938017051204d44454019800600340048097001e05640658019003a06b400d401d89ba008a00dc8f30c7a033c00d4019835a006200dc03101660cf4121816b07890066287800f02b2032c26e800d0006002404b80190e16005c14481f70552090c19e85dd02d608c200cc17111e5002600881ad001e056406584dd012e006400a8009065a008a00cc00f02b2032c26e800d0002025c00185150a42005c00a800900ae04fc196816f07ae1b2c3f288dd05521c2c1b0815d009e1e2c3cb878d027217740fb820503fa01f408184810f4a1a444b789e71116116433d823d021a172c3a5837f0aaa196a00ac28910dd003e006800303c60d0c075400d800219ac008829e8013095c47840078022005c000866b053e068402b8003001204e42e2800f012e015c437880b065a222c00088f30d961e5c4d3878b149a25f409082cf11ba164400389290222) (ReplayFast.packedGroup 0 0x170b82002c0008003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h56 h58 h59 h60 h64 h84 h94 h116 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3952,(R u1 Z6 1),(R u1 Z6 1)⟩,Z882,Z1820,Z2795⟩,⟨⟨(R u71 Z320 71),Z4041,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1124 u94 94),(R u57 Z2074 57),Z3326⟩,⟨⟨Z490,Z4120,Z490,Z490⟩,Z1353,(R u37 Z2285 37),Z3614⟩,⟨Z677,Z1554,Z2476,Z3833⟩⟩,⟨⟨⟨Z61,Z3970,Z61,Z61⟩,Z935,(R u101 Z1889 101),(R u116 Z2886 116)⟩,⟨⟨(R u71 Z365 71),Z4059,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1165 71),(R (R Z2166 u105 105) u122 122),Z3384⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,(R u60 Z1398 60),Z2347,Z3670⟩,⟨(R u7 Z716 7),Z1597,(R (R Z2563 u52 52) u58 58),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4006,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 Z1932 101),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z446,Z4077,Z446,Z446⟩,Z1222,Z2224,Z3439⟩,⟨⟨Z574,Z4160,Z574,Z574⟩,(R u84 Z1434 84),Z2372,Z3724⟩,⟨Z770,(R (R Z1656 u94 94) u128 128),(R u116 (R u84 Z2686 84) 116),Z3908⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4024,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),Z3257⟩,⟨⟨Z472,Z4102,Z472,Z472⟩,Z1288,(R u60 Z2242 60),Z3564⟩,⟨Z605,Z1506,Z2418,Z3786⟩,⟨Z802,Z1749,Z2760,(R Z3931 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3956 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z887 u20 20),(R Z1843 u52 52),Z2804⟩,⟨⟨(R u71 Z328 71),(R Z4046 u56 56),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1128 u94 94),Z2117,Z3333⟩,⟨⟨Z496,(R Z4125 u56 56),Z496,Z496⟩,(R Z1365 u59 59),(R u125 (R u101 Z2310 101) 125),Z3620⟩,⟨Z682,Z1580,(R Z2484 u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z945 84),(R u101 Z1895 101),Z2895⟩,⟨⟨Z386,Z4064,Z386,Z386⟩,(R u71 Z1172 71),Z2185,Z3401⟩,⟨⟨Z538,Z4145,Z538,Z538⟩,Z1406,Z2356,Z3696⟩,⟨(R u71 Z733 71),Z1606,(R (R Z2592 u113 113) u122 122),Z3882⟩⟩,⟨⟨⟨Z159,Z4010,Z159,Z159⟩,Z1025,(R u101 Z1936 101),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z452,Z4084,Z452,Z452⟩,(R u84 Z1226 84),(R u60 Z2229 60),Z3458⟩,⟨⟨Z578,Z4167,Z578,Z578⟩,(R Z1470 u61 61),Z2376,Z3752⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),Z2700,Z3916⟩⟩,⟨⟨⟨Z289,Z4028,Z289,Z289⟩,Z1094,(R Z2035 u56 56),(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z478,Z4106,Z478,Z478⟩,(R Z1312 u58 58),Z2253,Z3570⟩,⟨Z626,Z1510,Z2434,Z3792⟩,⟨Z811,Z1758,(R Z2776 u56 56),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z901 84),(R u116 Z1861 116),(R Z2830 u56 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4051,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),(R Z2140 u58 58),Z3339⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,(R (R Z1389 u89 89) u123 123),Z2333,Z3653⟩,⟨Z696,Z1584,(R u57 Z2490 57),Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3979,(R u65 Z71 65),(R u65 Z71 65)⟩,Z961,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),Z4068,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1210,(R Z2195 u59 59),Z3425⟩,⟨⟨Z546,(R Z4149 u56 56),Z546,Z546⟩,Z1421,Z2362,Z3710⟩,⟨(R u71 Z745 71),(R u64 Z1622 64),(R (R Z2618 u52 52) u59 59),Z3898⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4015,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1038,(R u101 Z1940 101),Z3178⟩,⟨⟨Z456,Z4088,Z456,Z456⟩,(R u57 Z1242 57),(R u60 Z2233 60),Z3486⟩,⟨Z593,Z1487,Z2382,Z3763⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37),Z3922⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4033,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1100,Z2054,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z482,(R Z4110 u56 56),Z482,Z482⟩,(R (R Z1335 u89 89) u94 94),Z2260,Z3577⟩,⟨(R Z649 u69 69),Z1514,Z2457,Z3816⟩,⟨(R u65 Z843 65),Z1765,Z2783,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3966,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z906 84),(R u37 Z1880 37),Z2850⟩,⟨⟨(R u7 Z340 7),Z4055,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1149 7),Z2156,Z3357⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,(R (R Z1393 u89 89) u123 123),Z2341,Z3663⟩,⟨(R Z702 u94 94),Z1589,(R u57 Z2503 57),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4002,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1002 84),(R u37 Z1911 37),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z440,Z4072,Z440,Z440⟩,Z1217,(R (R Z2219 u105 105) u123 123),Z3432⟩,⟨⟨Z570,(R Z4154 u56 56),Z570,Z570⟩,Z1426,Z2368,Z3716⟩,⟨(R u71 Z751 71),Z1638,(R u116 Z2679 116),Z3904⟩⟩,⟨⟨⟨Z189,Z4019,Z189,Z189⟩,Z1054,(R u37 (R u7 Z1973 7) 37),Z3231⟩,⟨⟨Z465,Z4094,Z465,Z465⟩,(R u57 Z1250 57),(R u60 Z2237 60),Z3505⟩,⟨Z597,Z1502,Z2409,Z3780⟩,⟨Z798,Z1728,(R u125 (R u101 Z2740 101) 125),Z3926⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4037,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1105,Z2060,Z3321⟩,⟨⟨Z486,Z4115,Z486,Z486⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z2273 u124 124),Z3591⟩,⟨Z671,Z1518,Z2468,Z3823⟩,⟨Z869,Z1813,Z2791,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z883,Z1822,Z2796⟩,⟨⟨(R u71 Z321 71),Z4043,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1125,(R u57 Z2076 57),Z3327⟩,⟨⟨Z491,Z4121,Z491,Z491⟩,Z1358,(R u37 Z2294 37),Z3615⟩,⟨Z678,Z1564,Z2479,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3971,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z938 u20 20),(R u101 Z1890 101),Z2888⟩,⟨⟨(R u71 Z366 71),Z4060,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R (R Z2167 u105 105) u122 122),Z3385⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,Z1400,Z2348,Z3674⟩,⟨(R u7 Z719 7),Z1598,(R (R Z2565 u52 52) u58 58),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4007,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u116 (R u84 Z1016 84) 116),(R u101 Z1933 101),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z447,Z4078,Z447,Z447⟩,Z1223,Z2225,Z3445⟩,⟨⟨Z575,Z4161,Z575,Z575⟩,(R u84 Z1437 84),Z2373,Z3733⟩,⟨Z771,(R Z1657 u128 128),(R u116 (R u84 Z2689 84) 116),Z3909⟩⟩,⟨⟨⟨Z285,Z4025,Z285,Z285⟩,Z1076,(R u101 (R u71 Z2000 71) 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z473,Z4103,Z473,Z473⟩,Z1291,(R u60 Z2243 60),Z3566⟩,⟨Z609,Z1507,Z2420,Z3787⟩,⟨Z803,Z1753,Z2770,(R Z3932 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3958,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z891 84),(R Z1844 u52 52),Z2806⟩,⟨⟨(R u71 Z330 71),Z4048,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1129,Z2122,Z3335⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,(R Z1366 u59 59),(R u101 Z2311 101),Z3632⟩,⟨Z683,Z1581,(R Z2485 u128 128),Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3975,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z948 84),(R u101 Z1896 101),(R u116 Z2898 116)⟩,⟨⟨Z387,Z4065,Z387,Z387⟩,Z1177,(R Z2191 u59 59),Z3410⟩,⟨⟨Z540,Z4146,Z540,Z540⟩,(R u60 Z1407 60),Z2358,Z3706⟩,⟨(R u71 Z736 71),(R u64 Z1610 64),Z2594,Z3883⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4011,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1027,(R u101 Z1937 101),Z3158⟩,⟨⟨Z453,Z4085,Z453,Z453⟩,(R u84 Z1227 84),Z2230,Z3469⟩,⟨Z579,(R Z1471 u61 61),Z2378,Z3753⟩,⟨Z788,(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),Z3919⟩⟩,⟨⟨⟨Z290,Z4029,Z290,Z290⟩,Z1095,Z2048,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z479,Z4107,Z479,Z479⟩,(R Z1313 u58 58),Z2254,Z3572⟩,⟨Z628,Z1511,Z2435,Z3801⟩,⟨(R u1 Z814 1),Z1759,(R Z2777 u56 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3963,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z902 84),Z1866,Z2834⟩,⟨⟨Z334,Z4052,Z334,Z334⟩,(R u7 Z1141 7),(R Z2141 u58 58),Z3341⟩,⟨⟨Z509,Z4132,Z509,Z509⟩,(R (R Z1390 u89 89) u123 123),Z2335,Z3656⟩,⟨(R Z699 u94 94),Z1585,(R u57 Z2493 57),Z3862⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,Z969,Z1905,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),Z4069,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1212,(R Z2196 u59 59),Z3427⟩,⟨⟨Z550,Z4151,Z550,Z550⟩,(R u84 Z1422 84),Z2365,Z3712⟩,⟨(R u71 Z746 71),(R u64 Z1624 64),(R (R Z2646 u113 113) u123 123),Z3901⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4016,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1050,(R u101 Z1941 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z458,Z4090,Z458,Z458⟩,(R u57 Z1244 57),Z2234,Z3488⟩,⟨Z594,(R u125 Z1493 125),Z2388,Z3775⟩,⟨Z795,Z1712,(R Z2722 u61 61),Z3923⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4034,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1101,Z2055,Z3317⟩,⟨⟨Z483,Z4112,Z483,Z483⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2262,Z3578⟩,⟨(R Z651 u69 69),Z1515,Z2462,Z3818⟩,⟨(R u65 Z849 65),Z1773,Z2784,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3967,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,(R u37 Z1883 37),Z2853⟩,⟨⟨(R u7 Z341 7),Z4056,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1158 71),Z2161,Z3359⟩,⟨⟨Z523,(R Z4136 u56 56),Z523,Z523⟩,Z1394,Z2342,Z3665⟩,⟨(R Z703 u94 94),Z1590,Z2541,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4003,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u116 (R u84 Z1005 84) 116),(R u37 Z1912 37),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z441,Z4073,Z441,Z441⟩,(R u84 Z1219 84),(R (R Z2220 u105 105) u123 123),Z3433⟩,⟨⟨Z571,Z4156,Z571,Z571⟩,(R u84 Z1428 84),Z2369,Z3718⟩,⟨Z754,(R Z1653 u94 94),(R u116 (R u84 Z2680 84) 116),Z3905⟩⟩,⟨⟨⟨Z261,Z4021,Z261,Z261⟩,Z1058,(R u37 (R u7 Z1974 7) 37),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z467,(R Z4096 u56 56),Z467,Z467⟩,(R u57 Z1251 57),Z2238,Z3506⟩,⟨Z598,Z1503,Z2411,Z3782⟩,⟨Z799,Z1729,(R u125 (R u101 Z2746 101) 125),Z3927⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4038,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1106,Z2061,Z3322⟩,⟨⟨Z487,Z4116,Z487,Z487⟩,Z1341,(R Z2274 u124 124),Z3593⟩,⟨Z673,Z1519,Z2470,Z3824⟩,⟨Z871,Z1814,Z2792,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,Z884,(R Z1839 u52 52),Z2799⟩,⟨⟨(R u71 Z322 71),Z4044,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1126 u94 94),(R u57 Z2080 57),Z3328⟩,⟨⟨Z492,Z4123,Z492,Z492⟩,(R Z1363 u59 59),(R Z2299 u61 61),Z3616⟩,⟨Z679,Z1565,(R Z2482 u128 128),Z3840⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3972,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z940 u20 20),(R u101 Z1891 101),(R u116 Z2891 116)⟩,⟨⟨(R u71 Z368 71),(R Z4061 u56 56),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),(R (R Z2168 u105 105) u122 122),Z3386⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R u60 Z1401 60),Z2349,Z3675⟩,⟨(R u7 Z722 7),Z1600,(R (R Z2567 u52 52) u58 58),Z3880⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,(R u84 Z1017 84),(R u101 Z1934 101),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z450,Z4080,Z450,Z450⟩,Z1224,(R u60 Z2226 60),Z3446⟩,⟨⟨Z576,(R Z4163 u56 56),Z576,Z576⟩,Z1447,Z2374,Z3745⟩,⟨Z782,(R (R Z1658 u94 94) u128 128),(R u116 (R u84 Z2692 84) 116),Z3910⟩⟩,⟨⟨⟨Z287,Z4026,Z287,Z287⟩,Z1082,Z2022,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z476,Z4104,Z476,Z476⟩,(R Z1310 u58 58),Z2250,Z3568⟩,⟨Z611,Z1508,Z2430,Z3789⟩,⟨Z804,Z1755,Z2771,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z892 84),(R u116 Z1856 116),Z2819⟩,⟨⟨(R u71 Z331 71),Z4049,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1132 7),Z2126,Z3337⟩,⟨⟨Z499,Z4129,Z499,Z499⟩,Z1384,(R u101 Z2317 101),Z3644⟩,⟨Z689,Z1582,(R Z2486 u128 128),Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3976 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z950 84),(R u101 Z1898 101),(R Z2909 u128 128)⟩,⟨⟨(R u1 Z398 1),Z4066,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1196,(R Z2193 u59 59),Z3417⟩,⟨⟨Z541,Z4147,Z541,Z541⟩,(R u60 Z1410 60),Z2359,Z3707⟩,⟨(R u71 Z739 71),(R u64 Z1616 64),(R (R Z2615 u52 52) u59 59),Z3896⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4012,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1028,(R u101 Z1938 101),(R u64 Z3172 64)⟩,⟨⟨Z454,Z4086,Z454,Z454⟩,Z1228,(R u60 Z2231 60),Z3477⟩,⟨Z583,(R Z1472 u61 61),Z2380,Z3756⟩,⟨Z790,(R u37 (R u1 Z1678 1) 37),(R u37 Z2710 37),Z3920⟩⟩,⟨⟨⟨Z293,(R Z4030 u56 56),Z293,Z293⟩,Z1097,Z2051,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z480,Z4108,Z480,Z480⟩,(R Z1314 u58 58),Z2256,Z3574⟩,⟨Z631,Z1512,Z2439,Z3805⟩,⟨(R u1 Z823 1),Z1761,Z2780,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3964,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z904 84),(R u37 Z1873 37),Z2837⟩,⟨⟨(R u7 Z335 7),Z4053,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1146 7),(R Z2143 u58 58),Z3351⟩,⟨⟨Z515,Z4133,Z515,Z515⟩,(R (R Z1391 u89 89) u123 123),Z2336,Z3658⟩,⟨Z700,Z1586,(R u57 Z2497 57),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4000,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z998 84),(R u37 Z1908 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z424 65),Z4070,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1213 84),(R (R Z2217 u105 105) u123 123),Z3428⟩,⟨⟨Z554,Z4152,Z554,Z554⟩,Z1423,Z2366,Z3713⟩,⟨(R u71 Z748 71),Z1627,(R u116 Z2674 116),Z3902⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,Z1051,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z459,Z4091,Z459,Z459⟩,(R u57 Z1245 57),(R u60 Z2235 60),Z3500⟩,⟨Z595,(R (R Z1494 u89 89) u94 94),Z2404,Z3776⟩,⟨Z796,Z1724,(R u125 (R u101 Z2734 101) 125),Z3924⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1102,Z2057,Z3318⟩,⟨⟨Z484,Z4113,Z484,Z484⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2264,Z3579⟩,⟨Z652,Z1516,Z2463,Z3820⟩,⟨(R (R Z859 u89 89) u113 113),Z1787,Z2788,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3968,(R u1 Z38 1),(R u1 Z38 1)⟩,Z930,(R u37 Z1885 37),Z2855⟩,⟨⟨(R u71 Z362 71),Z4057,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1161 71),(R (R Z2164 u105 105) u122 122),Z3375⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,Z1395,Z2344,Z3666⟩,⟨(R Z704 u94 94),Z1591,Z2548,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4004,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u116 (R u84 Z1009 84) 116),(R u37 Z1913 37),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z443,Z4074,Z443,Z443⟩,(R u84 Z1220 84),(R (R Z2222 u105 105) u123 123),Z3434⟩,⟨⟨Z572,Z4157,Z572,Z572⟩,(R u84 Z1431 84),Z2370,Z3721⟩,⟨Z758,(R (R Z1654 u94 94) u128 128),(R u116 (R u84 Z2683 84) 116),Z3906⟩⟩,⟨⟨⟨Z264,Z4022,Z264,Z264⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),(R u125 Z3252 125)⟩,⟨⟨Z469,Z4099,Z469,Z469⟩,(R u57 Z1253 57),(R u60 Z2239 60),Z3534⟩,⟨Z599,Z1504,Z2414,Z3783⟩,⟨Z800,Z1732,Z2753,Z3928⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4039,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1108,(R u57 Z2067 57),Z3323⟩,⟨⟨Z488,Z4117,Z488,Z488⟩,Z1346,(R Z2275 u124 124),Z3596⟩,⟨Z675,Z1520,Z2472,Z3825⟩,⟨Z873,Z1817,Z2793,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z885 u20 20),(R Z1842 u52 52),Z2802⟩,⟨⟨(R u71 Z327 71),Z4045,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1127 u94 94),Z2086,Z3331⟩,⟨⟨Z493,(R Z4124 u56 56),Z493,Z493⟩,(R Z1364 u59 59),(R u101 Z2304 101),Z3619⟩,⟨Z680,Z1566,Z2483,Z3841⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3973,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z944 84),(R u101 Z1892 101),(R u116 Z2892 116)⟩,⟨⟨(R u71 Z369 71),Z4063,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),Z2170,Z3388⟩,⟨⟨Z535,(R Z4143 u56 56),Z535,Z535⟩,(R u60 Z1404 60),Z2353,Z3689⟩,⟨(R u7 Z723 7),Z1605,(R u116 Z2583 116),Z3881⟩⟩,⟨⟨⟨Z156,Z4009,Z156,Z156⟩,Z1023,(R u101 Z1935 101),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z451,Z4083,Z451,Z451⟩,(R u84 Z1225 84),Z2227,Z3452⟩,⟨⟨Z577,(R Z4164 u56 56),Z577,Z577⟩,(R Z1469 u61 61),Z2375,Z3746⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),(R (R u116 Z2694 116) u124 124),Z3914⟩⟩,⟨⟨⟨Z288,Z4027,Z288,Z288⟩,Z1083,Z2029,(R u64 Z3268 64)⟩,⟨⟨Z477,Z4105,Z477,Z477⟩,(R Z1311 u58 58),Z2251,Z3569⟩,⟨(R Z621 u5 5),Z1509,Z2432,Z3791⟩,⟨Z806,Z1756,Z2772,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z894 84),(R u116 Z1858 116),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z332 71),Z4050,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),(R Z2138 u58 58),Z3338⟩,⟨⟨Z500,Z4130,Z500,Z500⟩,(R Z1388 u89 89),Z2329,Z3652⟩,⟨Z691,Z1583,(R Z2487 u128 128),Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z952 84),(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨Z410,Z4067,Z410,Z410⟩,(R u84 Z1209 84),(R Z2194 u59 59),Z3424⟩,⟨⟨Z545,Z4148,Z545,Z545⟩,(R u60 Z1413 60),Z2361,Z3708⟩,⟨(R u71 Z742 71),(R u64 Z1619 64),(R (R Z2616 u52 52) u59 59),Z3897⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4013 u56 56),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1032,(R u101 Z1939 101),(R u64 Z3173 64)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,(R u57 Z1239 57),Z2232,Z3479⟩,⟨Z588,(R Z1473 u61 61),Z2381,Z3762⟩,⟨Z791,(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37),Z3921⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4032,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1098,Z2052,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z481,Z4109,Z481,Z481⟩,Z1328,Z2258,Z3575⟩,⟨Z635,Z1513,(R u64 Z2443 64),Z3813⟩,⟨Z833,Z1763,Z2781,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3965,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z905 84),(R u37 Z1879 37),Z2841⟩,⟨⟨(R u7 Z339 7),Z4054,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),Z2154,Z3352⟩,⟨⟨Z519,Z4134,Z519,Z519⟩,(R Z1392 u123 123),Z2340,Z3661⟩,⟨(R Z701 u94 94),Z1588,(R u57 Z2499 57),Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4001,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u116 (R u84 Z1000 84) 116),(R u37 Z1910 37),(R u60 (R (R (R Z3076 u52 52) u58 58) u59 59) 60)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4071,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u84 Z1215 84),(R Z2218 u105 105),Z3430⟩,⟨⟨Z569,Z4153,Z569,Z569⟩,(R u84 Z1425 84),Z2367,Z3715⟩,⟨(R u71 Z749 71),Z1637,(R u116 (R u84 Z2677 84) 116),Z3903⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4018,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1053,(R u37 (R u7 Z1971 7) 37),Z3211⟩,⟨⟨Z460,Z4092,Z460,Z460⟩,(R u57 Z1248 57),Z2236,Z3501⟩,⟨Z596,Z1501,Z2408,Z3778⟩,⟨Z797,Z1726,(R u101 Z2736 101),Z3925⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4036,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1103,Z2059,Z3319⟩,⟨⟨Z485,Z4114,Z485,Z485⟩,(R (R Z1338 u89 89) u122 122),Z2267,Z3589⟩,⟨Z657,Z1517,Z2465,Z3821⟩,⟨Z864,Z1799,Z2790,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3969,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u37 (R Z1888 u5 5) 37),Z2858⟩,⟨⟨(R u71 Z364 71),Z4058,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1163 71),(R Z2165 u105 105),Z3382⟩,⟨⟨Z526,Z4139,Z526,Z526⟩,Z1397,Z2346,Z3668⟩,⟨(R u7 Z713 7),Z1592,(R (R Z2562 u52 52) u58 58),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4005,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u116 (R u84 Z1011 84) 116),Z1931,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z444,(R Z4075 u56 56),Z444,Z444⟩,(R u84 Z1221 84),Z2223,Z3437⟩,⟨⟨Z573,(R Z4158 u56 56),Z573,Z573⟩,Z1432,Z2371,Z3722⟩,⟨Z759,(R (R Z1655 u94 94) u128 128),(R u116 Z2685 116),Z3907⟩⟩,⟨⟨⟨Z267,Z4023,Z267,Z267⟩,(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),(R u125 Z3253 125)⟩,⟨⟨Z470,Z4100,Z470,Z470⟩,(R u57 Z1254 57),(R u60 Z2240 60),Z3563⟩,⟨Z602,Z1505,Z2415,Z3784⟩,⟨Z801,Z1734,Z2758,Z3930⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4040,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1123 u94 94),(R u57 Z2070 57),Z3324⟩,⟨⟨Z489,Z4119,Z489,Z489⟩,Z1349,(R u37 Z2278 37),Z3613⟩,⟨Z676,Z1553,Z2474,Z3830⟩,⟨Z881,Z1818,Z2794,Z3951⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
