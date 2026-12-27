import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1409159) (lf 155653) (lf 155653)) (lf 1532077) (lf 68725987057693) (lf 16712130775)) (node (node (lf 11879456905) (lf 16644276252) (lf 11879456905) (lf 11879456905)) (lf 7822338331541218279556) (lf 7181475939) (lf 141304358969537)) (node (node (lf 14966595743) (lf 139650862661696) (lf 14966595743) (lf 14966595743)) (lf 663631) (lf 132506789388457) (lf 3506473)) (node (node (lf 1053937981860438178) (lf 16644751446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 103367511432038389123694614) (lf 110621361574202983892762670) (lf 3318163))) (node (node (node (lf 4630683653) (lf 15033171975) (lf 4630683653) (lf 4630683653)) (lf 4362592303) (lf 139103053717661) (lf 8389615675)) (node (node (lf 46731190509573) (lf 131952670539816) (lf 46731190509573) (lf 46731190509573)) (lf 57729796874309) (lf 107598678058756990325784612) (lf 3252619)) (node (node (lf 53328528744465) (lf 16107724912) (lf 53328528744465) (lf 53328528744465)) (lf 101553310987325458780586000) (lf 7181459499) (lf 3522875)) (node (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 53332287332425) (lf 111225344864161882050265136) (lf 3408231))) (node (node (node (lf 22541666230281) (lf 11543969816) (lf 22541666230281) (lf 22541666230281)) (lf 1441187619047604256) (lf 105785658228184424664121374) (lf 1711436586065756268)) (node (node (lf 10330573011789929414664) (lf 16107536496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8560262142083443753096) (lf 131407277777123) (lf 3244303)) (node (node (lf 124256223805603) (lf 138551887888456) (lf 124256223805603) (lf 124256223805603)) (lf 6107619411) (lf 68726792429645) (lf 3375433)) (node (lf 132503030800529) (lf 123709622493337) (lf 958547) (lf 3506545))) (node (node (node (lf 1433745) (lf 139648178307096) (lf 1433745) (lf 1433745)) (lf 55530505183301) (lf 12986944728738600517712) (lf 14093884496544365527102)) (node (node (lf 51129237069845) (lf 16644522042) (lf 51129237069845) (lf 51129237069845)) (lf 5436448837) (lf 57731273269289) (lf 3195163)) (node (node (lf 1035923583015338118) (lf 16912449615) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 102762974726248130400518164) (lf 130307497500845) (lf 3391829)) (node (lf 1581209) (lf 16846135515) (lf 2056419) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 1335429) (lf 1335429)) (lf 1581213) (lf 68725718491165) (lf 17249018103)) (node (node (lf 1543675923) (lf 102265856147496) (lf 1543675923) (lf 1543675923)) (lf 56630687899719) (lf 15504023779) (lf 141304224751809)) (node (node (lf 14966579351) (lf 1597519) (lf 14966579351) (lf 14966579351)) (lf 1712335) (lf 136905372803273) (lf 3326251)) (node (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (lf 8191327264458147414166) (lf 140203773485287) (lf 3440993))) (node (node (node (lf 1105927) (lf 15435874311) (lf 1105927) (lf 1105927)) (lf 69823350956063) (lf 1826911) (lf 8255266875)) (node (node (lf 2080579607) (lf 12483657786) (lf 2080579607) (lf 2080579607)) (lf 99135754527523827993837576) (lf 130307497681093) (lf 3350935)) (node (node (lf 123705863954589) (lf 16913031292) (lf 123705863954589) (lf 123705863954589)) (lf 132506252353741) (lf 15906726059) (lf 3408193)) (node (node (lf 35737416622121) (lf 139654083887216) (lf 35737416622121) (lf 35737416622121)) (lf 12691792317210438565960) (lf 141303419363565) (lf 3539303))) (node (node (node (lf 79791760605864921497911300) (lf 13087473688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1441187619047604256) (lf 123710025195679) (lf 1711436585663037532)) (node (node (lf 972865490711134344) (lf 105565599039546) (lf 972865490711134344) (lf 972865490711134344)) (lf 12175328519692063703106) (lf 9076870068535266394310) (lf 3490065)) (node (node (lf 2751782947) (lf 14362001487) (lf 2751782947) (lf 2751782947)) (lf 14295916691) (lf 139104396091627) (lf 3490121)) (node (lf 417811) (lf 136904298930377) (lf 974931) (lf 3424627))) (node (node (node (lf 1695903) (lf 105563585773596) (lf 1695903) (lf 1695903)) (lf 55531042086981) (lf 12986944728738332016672) (lf 141304358887647)) (node (node (lf 14832345243) (lf 13087801408) (lf 14832345243) (lf 14832345243)) (lf 6241755205) (lf 62129453998121) (lf 3391773)) (node (node (lf 57727649128487) (lf 117661971955796) (lf 57727649128487) (lf 57727649128487)) (lf 990910679573217476) (lf 1957999) (lf 3539285)) (node (lf 2039961) (lf 9224371956933029675162) (lf 8389566565) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 13422878792) (lf 1335443) (lf 1335443)) (lf 2072749) (lf 139103053766869) (lf 17249018089)) (node (node (lf 10403111059) (lf 109962437656616) (lf 10403111059) (lf 10403111059)) (lf 127008023060679) (lf 15504007331) (lf 141303956119745)) (node (node (lf 35736342749209) (lf 14362894422) (lf 35736342749209) (lf 35736342749209)) (lf 1712209) (lf 8855486620552901755048) (lf 3359031)) (node (node (lf 3154468903) (lf 139653010145376) (lf 3154468903) (lf 3154468903)) (lf 9076798001593970114710) (lf 9372022478413690945710) (lf 3539297))) (node (node (node (lf 581639) (lf 2031623) (lf 581639) (lf 581639)) (lf 69823216705583) (lf 69825498701911) (lf 16980598971)) (node (node (lf 711652314142883974) (lf 13423181896) (lf 711652314142883974) (lf 711652314142883974)) (lf 128106595147973) (lf 129757741859012) (lf 3547567)) (node (node (lf 7084274890716363292816) (lf 13893173320) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 132506252353681) (lf 9224444023324234498218) (lf 3522881)) (node (lf 62126769446953) (lf 119311441764505) (lf 9445818464107210014896) (lf 3285391))) (node (node (node (lf 1207006482650996740) (lf 116558433779736) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 680003) (lf 140202699612375) (lf 16980484317)) (node (node (lf 50031738724379) (lf 12482895930) (lf 50031738724379) (lf 50031738724379)) (lf 1925325) (lf 9076870068535266164902) (lf 3227927)) (node (node (lf 3154436131) (lf 15301640271) (lf 3154436131) (lf 3154436131)) (lf 1744981) (lf 139104127639725) (lf 3244363)) (node (lf 4228177943) (lf 1794139) (lf 1007667) (lf 3449251))) (node (node (node (lf 5435957261) (lf 10469629980) (lf 5435957261) (lf 5435957261)) (lf 97926681079912863791333380) (lf 141302345490641) (lf 9445881521099197104318)) (node (node (lf 6375612447) (lf 116561118134336) (lf 6375612447) (lf 6375612447)) (lf 7315496973) (lf 128108608659625) (lf 3211559)) (node (node (lf 10920940892388331913224) (lf 131955623329876) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 120960776315076) (lf 62129856897071) (lf 3473751)) (node (lf 1531963) (lf 53332555816989) (lf 8523800679) (lf 3539327)))) (node (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (lf 1564735) (lf 123709890928797) (lf 2056315)) (node (node (lf 46731190509587) (lf 117659019165736) (lf 46731190509587) (lf 46731190509587)) (lf 1646665) (lf 64328745918501) (lf 9482761497348356702400)) (node (node (lf 53328528777241) (lf 15302418532) (lf 53328528777241) (lf 53328528777241)) (lf 62128917192777) (lf 7315742819) (lf 3506487)) (node (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 48934106603545) (lf 62129856946225) (lf 3457381))) (node (node (node (lf 1630343) (lf 17046683655) (lf 1630343) (lf 1630343)) (lf 140200551866527) (lf 52232909938719) (lf 16846250171)) (node (node (lf 48930482233367) (lf 14362706006) (lf 48930482233367) (lf 48930482233367)) (lf 7969930299079227113608) (lf 108203214782563847118798886) (lf 3195149)) (node (node (lf 2886000675) (lf 125357748158536) (lf 2886000675) (lf 2886000675)) (lf 1728595) (lf 68726792478821) (lf 3227973)) (node (lf 132503030849709) (lf 136903762043081) (lf 9445818463007429755056) (lf 3408241))) (node (node (node (lf 647215) (lf 126454038577176) (lf 647215) (lf 647215)) (lf 1728707) (lf 9371950412022486253726) (lf 69826975096895)) (node (node (lf 120409073901723) (lf 123157785346106) (lf 120409073901723) (lf 120409073901723)) (lf 1925315) (lf 57731273498697) (lf 3424537)) (node (node (lf 127005338443943) (lf 16107044943) (lf 127005338443943) (lf 127005338443943)) (lf 102762089264516544363790356) (lf 139104396091597) (lf 3178833)) (node (lf 1396180759832051734) (lf 6376087579) (lf 111830139851395718072385586) (lf 3391869))) (node (node (node (lf 5436088337) (lf 123155772080156) (lf 5436088337) (lf 5436088337)) (lf 117111478853765) (lf 9445746397715736690848) (lf 141304359002353)) (node (node (lf 4228112407) (lf 126456722931776) (lf 4228112407) (lf 4228112407)) (lf 14832738501) (lf 136904835915977) (lf 3375401)) (node (node (lf 58827026554915) (lf 123159664394326) (lf 58827026554915) (lf 58827026554915)) (lf 103367511432038939215151174) (lf 69826438324271) (lf 3277149)) (node (lf 94905178124557991190806554) (lf 68725987057749) (lf 974951) (lf 10470088732))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482723847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532061) (lf 68725718556749) (lf 17114783975)) (node (node (lf 14026940553) (lf 138548935098396) (lf 14026940553) (lf 14026940553)) (lf 8412634141899923931268) (lf 6778806307) (lf 141304358904033)) (node (node (lf 10671579287) (lf 13422362691) (lf 10671579287) (lf 10671579287)) (lf 647239) (lf 136904835899593) (lf 3522857)) (node (node (lf 15906250925) (lf 138552827412566) (lf 15906250925) (lf 15906250925)) (lf 119311441748167) (lf 140203907735787) (lf 3342687))) (node (node (node (lf 4630814725) (lf 15033491552) (lf 4630814725) (lf 4630814725)) (lf 4362592287) (lf 8265136760400524181660) (lf 8523833451)) (node (node (lf 10182728842672787832836) (lf 16644374568) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 44535120437257) (lf 107598678076771388835266596) (lf 3285391)) (node (node (lf 53330676293657) (lf 2031683) (lf 53330676293657) (lf 53330676293657)) (lf 101553901283135817486237712) (lf 16040960235) (lf 3277119)) (node (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (lf 53332287332377) (lf 13577312605488510795824) (lf 3424615))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (lf 175926223028272) (lf 105785658223678075989245982) (lf 1711436586065756252)) (node (node (lf 10330573015638421454856) (lf 2031788) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 647245) (lf 131407277777095) (lf 3260687)) (node (node (lf 55528088969251) (lf 139651399532616) (lf 55528088969251) (lf 55528088969251)) (lf 5839151123) (lf 13429734148749317144652) (lf 3408201)) (node (lf 7084346957107568115856) (lf 136903762026697) (lf 958515) (lf 3539313))) (node (node (node (lf 1695889) (lf 92369446043676) (lf 1695889) (lf 1695889)) (lf 55531042054213) (lf 106389051217826615441096736) (lf 14093884494345342271550)) (node (node (lf 51129505521685) (lf 138550948364346) (lf 51129505521685) (lf 51129505521685)) (lf 6241787981) (lf 62129454227529) (lf 3244315)) (node (node (lf 1384489) (lf 16913129596) (lf 1384489) (lf 1384489)) (lf 119311307530437) (lf 139104127393965) (lf 3424597)) (node (lf 2040001) (lf 14832853147) (lf 2056403) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 1105987) (lf 1597573) (lf 1597573)) (lf 2072769) (lf 105180088500219139439820828) (lf 16712130793)) (node (node (lf 1812111379) (lf 105564391079976) (lf 1812111379) (lf 1812111379)) (lf 98530627489893313900199942) (lf 15772459235) (lf 141304224686305)) (node (node (lf 14966841503) (lf 14227767363) (lf 14966841503) (lf 14966841503)) (lf 1695943) (lf 136905372803241) (lf 3178801)) (node (node (lf 3288719399) (lf 131956428636256) (lf 3288719399) (lf 3288719399)) (lf 9076798002144061571222) (lf 140203773452463) (lf 3473761))) (node (node (node (lf 73735) (lf 15436144742) (lf 73735) (lf 73735)) (lf 4228341807) (lf 53332690034775) (lf 17114833147)) (node (node (lf 5838675991) (lf 12886310976) (lf 5838675991) (lf 5838675991)) (lf 99135754527527676485877768) (lf 1062977070778040516) (lf 3449251)) (node (node (lf 123705863954585) (lf 17046683715) (lf 123705863954585) (lf 123705863954585)) (lf 132506252353737) (lf 16040943843) (lf 3440961)) (node (node (lf 62125695688745) (lf 16913465468) (lf 62125695688745) (lf 62125695688745)) (lf 123709622509781) (lf 132507192107217) (lf 3244397))) (node (node (node (lf 110512261177481) (lf 109961363914776) (lf 110512261177481) (lf 110512261177481)) (lf 175926222913568) (lf 140202833862871) (lf 16980599005)) (node (node (lf 1269787) (lf 12482797626) (lf 1269787) (lf 1269787)) (lf 1695949) (lf 9076870068535266394278) (lf 3358995)) (node (node (lf 3154452519) (lf 14362992726) (lf 3154452519) (lf 3154452519)) (lf 14698602707) (lf 132507057873069) (lf 3539273)) (node (lf 3959840803) (lf 136904298930329) (lf 974899) (lf 3506547))) (node (node (node (lf 1695919) (lf 10469531676) (lf 1695919) (lf 1695919)) (lf 46734412128261) (lf 12986944727638820388896) (lf 9445881521099734106334)) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (lf 7315497029) (lf 132506789404901) (lf 3522845)) (node (node (lf 10920940892388331929636) (lf 123159530176596) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 120960776315090) (lf 62129856929895) (lf 3359063)) (node (lf 16711688361) (lf 1810525) (lf 8389566549) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 1695751) (lf 1597587) (lf 1597587)) (lf 2072733) (lf 121510733455517) (lf 17249018073)) (node (node (lf 115459056910483) (lf 11274936360) (lf 115459056910483) (lf 115459056910483)) (lf 7896134315035445444742) (lf 15772442787) (lf 141303419248833)) (node (node (lf 53330676293663) (lf 15033172035) (lf 53330676293663) (lf 53330676293663)) (lf 53331750395977) (lf 9150666052579047833768) (lf 3408183)) (node (node (lf 7449468971) (lf 126459138850916) (lf 7449468971) (lf 7449468971)) (lf 1777753) (lf 1974385) (lf 3375461))) (node (node (node (lf 1122439) (lf 2031751) (lf 1122439) (lf 1122439)) (lf 8523341871) (lf 53332690001951) (lf 17114816747)) (node (node (lf 1253401) (lf 1409103) (lf 1253401) (lf 1253401)) (lf 119311039013063) (lf 129757943210180) (lf 3383707)) (node (node (lf 8265006124671624773784) (lf 116561655005256) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8265082710607389065360) (lf 1941613) (lf 3547567)) (node (lf 62125695639569) (lf 123709622509769) (lf 8892402629997261095088) (lf 3309935))) (node (node (node (lf 1207006483456303108) (lf 117657945423896) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 811075) (lf 140202699579551) (lf 1153060609606910172)) (node (node (lf 10404368998033204142098) (lf 13893058618) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1794255) (lf 9076870067985174806694) (lf 3277079)) (node (node (lf 6912532515) (lf 15302516836) (lf 6912532515) (lf 6912532515)) (lf 46734814781461) (lf 139104396091621) (lf 3260747)) (node (lf 7986470935) (lf 6376104027) (lf 811091) (lf 3187075))) (node (node (node (lf 3288473609) (lf 13892812828) (lf 3288473609) (lf 3288473609)) (lf 117111747322053) (lf 9445746397716005191888) (lf 9445881518900173848766)) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (lf 14027432133) (lf 136905372803303) (lf 3260711)) (node (node (lf 11879653543) (lf 16644735060) (lf 11879653543) (lf 11879653543)) (lf 1761367) (lf 69826572574767) (lf 3490135)) (node (lf 11585104751532957909034) (lf 68725718605909) (lf 8523800663) (lf 10200743943)))) (node (node (node (node (lf 872488965) (lf 14228185172) (lf 872488965) (lf 872488965)) (lf 4362592315) (lf 139103322218701) (lf 8523849851)) (node (node (lf 15944596496389) (lf 123156577386536) (lf 15944596496389) (lf 15944596496389)) (lf 44535120453701) (lf 59930162274341) (lf 3187075)) (node (node (lf 35736342732817) (lf 15435874371) (lf 35736342732817) (lf 35736342732817)) (lf 53331750363153) (lf 7315742763) (lf 3522871)) (node (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 53332287348809) (lf 62129722695761) (lf 3506533))) (node (node (node (lf 1122313) (lf 17046757502) (lf 1122313) (lf 1122313)) (lf 864796144299262110) (lf 69825364451359) (lf 16846119099)) (node (node (lf 48929945346057) (lf 15033794656) (lf 48929945346057) (lf 48929945346057)) (lf 8560226109437932765320) (lf 108203214755541699262988326) (lf 3326221)) (node (node (lf 6644129827) (lf 126457259802696) (lf 6644129827) (lf 6644129827)) (lf 5839167571) (lf 68727060930661) (lf 3211591)) (node (lf 132503030849705) (lf 136903762043033) (lf 974965) (lf 3441009))) (node (node (node (lf 9961593105864873607174) (lf 131951596797976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1859779) (lf 1843297) (lf 14093884496544902529118)) (node (node (lf 981871590655615122) (lf 125356808634426) (lf 981871590655615122) (lf 981871590655615122)) (lf 1925339) (lf 57731273498665) (lf 3473689)) (node (node (lf 127005338427555) (lf 16107823216) (lf 127005338427555) (lf 127005338427555)) (lf 102762974726248130400632852) (lf 139104396091565) (lf 3211601)) (node (lf 1396180759026647062) (lf 6107586587) (lf 2056439) (lf 3416479))) (node (node (node (lf 5436219409) (lf 125354795368476) (lf 5436219409) (lf 5436219409)) (lf 125908377247941) (lf 9445746396616225063072) (lf 141304359002337)) (node (node (lf 6375596055) (lf 131954281152576) (lf 6375596055) (lf 6375596055)) (lf 15906480325) (lf 136904835915945) (lf 3408169)) (node (node (lf 1342130966160039970) (lf 125358687682646) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 103367511432038939215151126) (lf 69826438291503) (lf 3211615)) (node (lf 12819325083) (lf 53332555767837) (lf 974935) (lf 11274616839))))) (node (node (node (node (node (lf 1106053) (lf 12483354682) (lf 1106053) (lf 1106053)) (lf 2072763) (lf 51132995575837) (lf 17114783959)) (node (node (lf 11879587985) (lf 139648446742556) (lf 11879587985) (lf 11879587985)) (lf 8412670172895966150788) (lf 7181492323) (lf 141304224751857)) (node (node (lf 14966579355) (lf 13423370312) (lf 14966579355) (lf 14966579355)) (lf 778319) (lf 136904835899561) (lf 3244331)) (node (node (lf 1062946280693907596) (lf 139652339056726) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 122610110881991) (lf 140203907735783) (lf 3375457))) (node (node (node (lf 13221568645) (lf 15301640199) (lf 13221568645) (lf 13221568645)) (lf 8523358271) (lf 9298167940976811278492) (lf 8523833435)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 99135754527527676485877828) (lf 107598678076773038304034852) (lf 3293443)) (node (node (lf 53330676293649) (lf 2031811) (lf 53330676293649) (lf 53330676293649)) (lf 123709085556937) (lf 15906726115) (lf 3350935)) (node (node (lf 16040583343) (lf 16644964464) (lf 16040583343) (lf 16040583343)) (lf 48933972287513) (lf 13577312605488242360368) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 105563317338136) (lf 40134926016521) (lf 40134926016521)) (lf 175926223028256) (lf 123710025195735) (lf 1711436586065690716)) (node (node (lf 10330573015638421438472) (lf 16912842876) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 745551) (lf 131407143526599) (lf 3293455)) (node (node (lf 55528088969221) (lf 14227767375) (lf 55528088969221) (lf 55528088969221)) (lf 14430150867) (lf 13429788193594314408012) (lf 3424585)) (node (lf 483379) (lf 119311307448473) (lf 1007735) (lf 3359091))) (node (node (node (lf 1302663) (lf 11544002588) (lf 1302663) (lf 1302663)) (lf 46734143692805) (lf 12986944728738600517664) (lf 141304358985967)) (node (node (lf 10478164982626875818004) (lf 139650460008506) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 7315529805) (lf 62129454227497) (lf 3277083)) (node (node (lf 26940786663461) (lf 17046683727) (lf 26940786663461) (lf 26940786663461)) (lf 121510330785989) (lf 9298240007368016167084) (lf 3473749)) (node (lf 1384601) (lf 14967070931) (lf 1859795) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 1597575) (lf 1204359) (lf 1204359)) (lf 12953428125) (lf 123709890978005) (lf 16712130777)) (node (node (lf 1812127763) (lf 11274838056) (lf 1812127763) (lf 1812127763)) (lf 98531217785703672605851654) (lf 15369789603) (lf 141303956250849)) (node (node (lf 1318945) (lf 14228676692) (lf 1318945) (lf 1318945)) (lf 1827023) (lf 132506789159081) (lf 3211569)) (node (node (lf 4228259887) (lf 16644833376) (lf 4228259887) (lf 4228259887)) (lf 9076770979996205891734) (lf 8855513644349823500462) (lf 3490145))) (node (node (node (lf 188423) (lf 16107044871) (lf 188423) (lf 188423)) (lf 4228341791) (lf 69825498701915) (lf 16980599019)) (node (node (lf 5838659603) (lf 1409091) (lf 5838659603) (lf 5838659603)) (lf 99135754527527676485861384) (lf 129757943210210) (lf 3482023)) (node (node (lf 123705863938201) (lf 17047249022) (lf 123705863938201) (lf 123705863938201)) (lf 123709085524113) (lf 16846282987) (lf 3473729)) (node (node (lf 62126769446959) (lf 17047683198) (lf 62126769446959) (lf 62126769446959)) (lf 119311441764553) (lf 141303419347153) (lf 3309933))) (node (node (node (lf 6198790635083801870468) (lf 10201194520) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 565315) (lf 123710025162911) (lf 141304224653533)) (node (node (lf 32437673631771) (lf 13087752250) (lf 32437673631771) (lf 32437673631771)) (lf 1679555) (lf 8781695141208057757862) (lf 3195157)) (node (node (lf 56628003282983) (lf 15033172047) (lf 56628003282983) (lf 56628003282983)) (lf 14430134419) (lf 139104127639781) (lf 3162443)) (node (lf 3959840787) (lf 136903761928345) (lf 1007715) (lf 3539315))) (node (node (node (lf 927837191354318982) (lf 13087506460) (lf 927837191354318982) (lf 927837191354318982)) (lf 55531042021381) (lf 123710025212113) (lf 9445881521099734106302)) (node (node (lf 2214846491) (lf 12885549120) (lf 2214846491) (lf 2214846491)) (lf 5167947789) (lf 136904835916005) (lf 3178785)) (node (node (lf 10920940888539839889416) (lf 125358553464916) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 118761551708356) (lf 69826572574827) (lf 3408215)) (node (lf 16711491737) (lf 53332555817045) (lf 7852564565) (lf 3473791)))) (node (node (node (node (lf 1597603) (lf 1105999) (lf 1597603) (lf 1597603)) (lf 16979959965) (lf 123709890928845) (lf 16712016089)) (node (node (lf 15944596496403) (lf 13892911144) (lf 15944596496403) (lf 15944596496403)) (lf 8486430125394151096454) (lf 8634112179769926238370) (lf 9482770506747171700928)) (node (node (lf 18143888220177) (lf 15033983072) (lf 18143888220177) (lf 18143888220177)) (lf 62127843418185) (lf 1925227) (lf 3424567)) (node (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (lf 53332287348821) (lf 62129856946281) (lf 3391845))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (lf 96114251527134608856825886) (lf 69825498701855) (lf 17114816731)) (node (node (lf 18143619768341) (lf 1695916) (lf 18143619768341) (lf 18143619768341)) (lf 128107132035271) (lf 1892455) (lf 3227913)) (node (node (lf 8265006124671490523280) (lf 117661166649416) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8855378520966094717072) (lf 62129722712165) (lf 3178821)) (node (lf 62126769446929) (lf 136904298930391) (lf 9445818464107209818288) (lf 3342703))) (node (node (node (lf 647185) (lf 123155503644696) (lf 647185) (lf 647185)) (lf 1614019) (lf 8265145767599913156766) (lf 2089087)) (node (node (lf 10404369013426501156891) (lf 116560715481146) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1925327) (lf 1908841) (lf 3375385)) (node (node (lf 6912598055) (lf 15435874383) (lf 6912598055) (lf 6912598055)) (lf 51132995510293) (lf 132507057823949) (lf 3293515)) (node (lf 1396149972701069334) (lf 6241869851) (lf 811059) (lf 3219847))) (node (node (node (lf 5435957257) (lf 116558702215196) (lf 5435957257) (lf 5435957257)) (lf 125907840344261) (lf 9445746397716005191840) (lf 9408965512754617893054)) (node (node (lf 4228112411) (lf 123158187999296) (lf 4228112411) (lf 4228112411)) (lf 14832771277) (lf 132506789404873) (lf 3309863)) (node (node (lf 1044931881915957384) (lf 138552693194836) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 52232775720983) (lf 69826438324327) (lf 3539287)) (node (lf 11585104751532957909018) (lf 51133398294557) (lf 1040503) (lf 10201653272)))) (node (node (node (node (lf 2483101701) (lf 14362001415) (lf 2483101701) (lf 2483101701)) (lf 35738356244511) (lf 123709890863261) (lf 8389615723)) (node (node (lf 46731190542357) (lf 125355600674856) (lf 46731190542357) (lf 46731190542357)) (lf 44535120453641) (lf 107598678076773038304280644) (lf 3195139)) (node (node (lf 53330676293661) (lf 15436636262) (lf 53330676293661) (lf 53330676293661)) (lf 62127843385361) (lf 7449960547) (lf 3359035)) (node (node (lf 16040468655) (lf 131956831289446) (lf 16040468655) (lf 16040468655)) (lf 53332287348761) (lf 13577312605488510992464) (lf 3539301))) (node (node (node (lf 22541666164741) (lf 85772107743256) (lf 22541666164741) (lf 22541666164741)) (lf 1581121) (lf 69825364418591) (lf 2072701)) (node (node (lf 10330320810210796666888) (lf 15302230116) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8560262138234951729288) (lf 108203214782563847118569510) (lf 3162383)) (node (node (lf 87650737709102135901454371) (lf 131954818023496) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 6107603027) (lf 62129722662989) (lf 3227975)) (node (lf 132503030833321) (lf 123709622493385) (lf 1007733) (lf 3457393))) (node (node (node (lf 1187975) (lf 16644243480) (lf 1187975) (lf 1187975)) (lf 1613893) (lf 53332690051153) (lf 14093884496544902529086)) (node (node (lf 981886983952629915) (lf 126456320278586) (lf 981886983952629915) (lf 981886983952629915)) (lf 1053962173398220994) (lf 62129454243913) (lf 3490073)) (node (node (lf 783718705347707014) (lf 2031695) (lf 783718705347707014) (lf 783718705347707014)) (lf 102762974708232082422267924) (lf 132507057627309) (lf 3342673)) (node (lf 1396180759831953430) (lf 14967087323) (lf 2023651) (lf 3441021))) (node (node (node (lf 82209907429036952849055752) (lf 126454307012636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 117111747289221) (lf 1859683) (lf 141304358969585)) (node (node (lf 10805829783) (lf 16644571200) (lf 10805829783) (lf 10805829783)) (lf 15906611405) (lf 136905372803301) (lf 3424553)) (node (node (lf 129204227498147) (lf 126458199326806) (lf 129204227498147) (lf 129204227498147)) (lf 103367511405016791359471638) (lf 110620845065368920025317422) (lf 3244383)) (node (lf 1126004372998013082) (lf 68725987057741) (lf 17114800375) (lf 11275395112))))) (node (node (node (node (node (lf 1204357) (lf 12885426183) (lf 1204357) (lf 1204357)) (lf 1581229) (lf 68725718556701) (lf 16577781975)) (node (node (lf 14027071633) (lf 11544100904) (lf 14027071633) (lf 14027071633)) (lf 1630279) (lf 6913024035) (lf 141304224751841)) (node (node (lf 12819095703) (lf 1695811) (lf 12819095703) (lf 12819095703)) (lf 909391) (lf 128108474212521) (lf 3309867)) (node (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (lf 9076798002144061571270) (lf 140203907735727) (lf 3408225))) (node (node (node (lf 107761535877253) (lf 15301927012) (lf 107761535877253) (lf 107761535877253)) (lf 69823350956079) (lf 9298154428528259072156) (lf 8523833403)) (node (node (lf 1677910035) (lf 139649252048936) (lf 1677910035) (lf 1677910035)) (lf 99135754491495030974873608) (lf 128108474425541) (lf 3326211)) (node (node (lf 87046200935750735069642768) (lf 16912449603) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 132505178579145) (lf 16846266603) (lf 3375425)) (node (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (lf 53332287234073) (lf 13577312604388730732592) (lf 3506535))) (node (node (node (lf 40134926082057) (lf 10201096216) (lf 40134926082057) (lf 40134926082057)) (lf 1441187619047604256) (lf 140202833862875) (lf 14020088513050675347548)) (node (node (lf 10805780617) (lf 17047060606) (lf 10805780617) (lf 10805780617)) (lf 876623) (lf 131407143526567) (lf 3326223)) (node (node (lf 1368103) (lf 14228774996) (lf 1368103) (lf 1368103)) (lf 14698586323) (lf 132507057873125) (lf 3457353)) (node (lf 417827) (lf 136903762026649) (lf 974947) (lf 3391859))) (node (node (node (lf 1433735) (lf 102265050841116) (lf 1433735) (lf 1433735)) (lf 55530236715013) (lf 12986944728738600452128) (lf 141304358985951)) (node (node (lf 10478164982626875768844) (lf 12885450816) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 5436448781) (lf 57731139051561) (lf 3326235)) (node (node (lf 26940786663433) (lf 17047347326) (lf 26940786663433) (lf 26940786663433)) (lf 121510599237829) (lf 9298240007367613317292) (lf 3490133)) (node (lf 2039977) (lf 16846151899) (lf 137455464104146) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 13422362631) (lf 1335431) (lf 1335431)) (lf 1417373) (lf 139103322218715) (lf 141303956185305)) (node (node (lf 82814444134824463330082835) (lf 13087604776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 98531217821735768159698950) (lf 15772475619) (lf 141303956250817)) (node (node (lf 35736342749213) (lf 14362001475) (lf 35736342749213) (lf 35736342749213)) (lf 1958095) (lf 136904835670185) (lf 3244337)) (node (node (lf 7449485359) (lf 138553498501216) (lf 7449485359) (lf 7449485359)) (lf 9076798002144061472918) (lf 9372026984762365821102) (lf 3514795))) (node (node (node (lf 319495) (lf 16107233392) (lf 319495) (lf 319495)) (lf 8523341883) (lf 53332690034719) (lf 16980599003)) (node (node (lf 84023517438318590189256710) (lf 1597612) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 119310502125765) (lf 127558718603460) (lf 3514795)) (node (node (lf 123705863938193) (lf 13422420040) (lf 123705863938193) (lf 123705863938193)) (lf 132505178546321) (lf 16040943787) (lf 3506497)) (node (node (lf 35737416572945) (lf 139654889193596) (lf 35737416572945) (lf 35737416572945)) (lf 136903762043093) (lf 9445818464107210014928) (lf 3211631))) (node (node (node (lf 1155085) (lf 13892780056) (lf 1155085) (lf 1155085)) (lf 581699) (lf 140202833862815) (lf 17249050845)) (node (node (lf 32437539397651) (lf 109963645616186) (lf 32437539397651) (lf 32437539397651)) (lf 1794253) (lf 9076843046387410583718) (lf 3211543)) (node (node (lf 6912548903) (lf 15034081376) (lf 6912548903) (lf 6912548903)) (lf 14698569875) (lf 130307900350637) (lf 3195211)) (node (lf 4228276263) (lf 8265118743802991411352) (lf 1007699) (lf 3252619))) (node (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (lf 97926090784102505085681668) (lf 141302345490653) (lf 9445881521099733975230)) (node (node (lf 2214846487) (lf 13893107776) (lf 2214846487) (lf 2214846487)) (lf 7315628109) (lf 128108608659657) (lf 3359011)) (node (node (lf 10920940892388331929608) (lf 126458065109076) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 120960574963908) (lf 69826572574823) (lf 3424599)) (node (lf 136352328122520) (lf 68725987057755) (lf 2023543) (lf 3506559)))) (node (node (node (node (lf 873787397950718084) (lf 1695879) (lf 873787397950718084) (lf 873787397950718084)) (lf 1135012671697289372) (lf 139103322218709) (lf 1153058410315186392)) (node (node (lf 46730922074131) (lf 116559507521576) (lf 46730922074131) (lf 46730922074131)) (lf 8486466157489704943750) (lf 1876069) (lf 9482770506746634698944)) (node (node (lf 35736342732825) (lf 15301640259) (lf 35736342732825) (lf 35736342732825)) (lf 62128917192781) (lf 7449976939) (lf 3473719)) (node (node (lf 7449600047) (lf 16644866148) (lf 7449600047) (lf 7449600047)) (lf 48934106603593) (lf 62129856946257) (lf 3424613))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (lf 140200551866543) (lf 69825364451415) (lf 17114816699)) (node (node (lf 13745439023113) (lf 14228488276) (lf 13745439023113) (lf 13745439023113)) (lf 8560262142083443769540) (lf 108203214782563847118798918) (lf 3178765)) (node (node (lf 2617548835) (lf 123158724870216) (lf 2617548835) (lf 2617548835)) (lf 8855446076609906966672) (lf 68727060930667) (lf 3195205)) (node (lf 11216124826914795094032) (lf 123709622509721) (lf 9445818464106941382832) (lf 3375473))) (node (node (node (lf 647199) (lf 125354526933016) (lf 647199) (lf 647199)) (lf 1630403) (lf 9371954918371161129118) (lf 69827243663455)) (node (node (lf 10404369013426501148690) (lf 117660227125306) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1794243) (lf 62129454243941) (lf 3408153)) (node (node (lf 88859811084653856798556166) (lf 15436734566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 102762974726248130400632900) (lf 132507057823917) (lf 3342667)) (node (lf 1396180759832051750) (lf 6376087635) (lf 679987) (lf 3375485))) (node (node (node (lf 3288604689) (lf 117658213859356) (lf 3288604689) (lf 3288604689)) (lf 125908377215173) (lf 9445746397716005126304) (lf 141304359002361)) (node (node (lf 6375596059) (lf 125357211287616) (lf 6375596059) (lf 6375596059)) (lf 15906513101) (lf 132506789404841) (lf 3326247)) (node (node (lf 1400875) (lf 139652204838996) (lf 1400875) (lf 1400875)) (lf 52232641372183) (lf 61030076833839) (lf 3211609)) (node (lf 11585104751532957843482) (lf 68725718605853) (lf 7986798679) (lf 10469212167)))) (node (node (node (node (lf 4630618117) (lf 14362402902) (lf 4630618117) (lf 4630618117)) (lf 69823350956091) (lf 139103053717709) (lf 8389615707)) (node (node (lf 46730922074117) (lf 126455112319016) (lf 46730922074117) (lf 46730922074117)) (lf 57729259986953) (lf 107598678076773038304280612) (lf 3227907)) (node (node (lf 35736342700049) (lf 16107044931) (lf 35736342700049) (lf 35736342700049)) (lf 62128917192721) (lf 7449960491) (lf 3391803)) (node (node (lf 11745452199) (lf 16644882534) (lf 11745452199) (lf 11745452199)) (lf 48934106505241) (lf 13577312605488510992432) (lf 3359079))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 35738356162593) (lf 105784551419033653416149022) (lf 14020088513050675347548)) (node (node (lf 10330573015638421454868) (lf 15436447846) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 8560262142083443769480) (lf 108203214782563297027211302) (lf 3211535)) (node (node (lf 11476983971) (lf 16644636744) (lf 11476983971) (lf 11476983971)) (lf 5704933395) (lf 68727060930637) (lf 3342663)) (node (lf 132503030833297) (lf 136904298930389) (lf 958563) (lf 3482023))) (node (node (node (lf 1302673) (lf 138548666662936) (lf 1302673) (lf 1302673)) (lf 46734412161093) (lf 53332690018337) (lf 14093884496544902398014)) (node (node (lf 1286173) (lf 131953878499386) (lf 1286173) (lf 1286173)) (lf 1679437) (lf 62129454243881) (lf 3522841)) (node (node (lf 1035923583082487942) (lf 2031823) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 102762974726246480931749908) (lf 139104127590573) (lf 3375445)) (node (lf 1581225) (lf 14832853203) (lf 2023635) (lf 3473789))) (node (node (node (lf 10805715081) (lf 131951865233436) (lf 10805715081) (lf 10805715081)) (lf 125908377182341) (lf 6913040483) (lf 141304358969569)) (node (node (lf 12819112095) (lf 138551351017536) (lf 12819112095) (lf 12819112095)) (lf 1695823) (lf 132506789388489) (lf 3457321)) (node (node (lf 129205167022243) (lf 131955757547606) (lf 129205167022243) (lf 129205167022243)) (lf 103367511432038939215052822) (lf 110621361578709332567638062) (lf 3277151)) (node (lf 12953542813) (lf 53332555702301) (lf 16712130791) (lf 1409031))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5aa560c5d10b96288a55fc14f09c205b255ec1231462190255dc417077e0dc23b5c7e70ed51c8e36187b10e452ae613d8368956f122413b84ef095d2ad613f84ae888b11141a58386956708941214ab1868e0da2557c9d10fad06ee0dd806c94f31784336474d8c5629e234dc69b0e9a0b22056c1d903ae02b40aa815313992ab60da831f0b4d2aae30d8640826b0a4453a85e5099d04ce2fa82250ade137c4db405f8266017c09a466386760dea330c6630b8a1982554c62703e52a9e2e585d10cbd2a963ee87638fa21d8a551c5f5045e0762550c33907152a7e2e88642953b09dc2554a9b891a12b254cc74f05912a5e11b823900d92a5647b855311f52a4e33d8a91889618143374a8f845e2402210c421068a0daa354c6a90ead2a36218865e9517142430b4a898bca0daa543c65f150b28743eb4a3587f211aa3cfca350f3d2a0e225838e95031224255455f8abe12b2374c7db0dd129fe239847b020204c253ec2fb05f2194a53dc62b0ca529e62c2866c866f297c15e82bf04ea0cda53bc21b048129d61488607071929ce310864294e3173c3214a6f8bfe180414b4a6794ce2962536c5dd095929ae3df87de94d309dc2574a67857e0af4139833694cb095412b82bc94c71e3c3f04a61833603fc0364a5f86120c2c15f4a5d8ed2039c375c6b10dd51ee63dc87958fb61e5252dc34706d5296615f82bd05e60a12355c6ab0f11295e19d835c94ab112c529c60507151b863ea86e0942b28543b0444988920fa2486c90d002d29461e683c512e5293e13b84ab149b17941b44a4b9036251c03640938692024a3cbc7d10f2d29264668805002d291e0f481e511451bce3d886f2948b16f42dd8a239446090a521c5ff09da185a359c6b3126617ac4eb8940948328743c24a21814a28840ed4a3d93a21be251ac7e70f6d288605f87118e221f9c36a4a0d80b60b2435f89eb8faa1d3a359c9eb0d6622c24f1c25d06d90d8e2f28363095d1ace35985c30b760844107820110de233c10d81e903ce212c448811713c60ebc49a80ab048a274c0ec49e390de045c4a085e9127220444828a2106d60db44f182f904fe24dc212801707c2123450685e69443040c2e185bb0bbe0d1430b893509fa02ac49e81d903621c5638a89cf0481278e2f48939126224141b5836d05f2278c2a7848b095a182c27e85e7127a26ec51089428d670d240f181e911d6212c51e88b10402233c10d8a350d6628fe3938244947b045c091886f126e0efc51dc41906d528e627e8616946b1c7438885c30b7a16ec10d81d9146a07d2506c5fd141a250a51bc3bf146528d606580a5012528ce20b836a946327741254a2f88ca28ae397878d8f1e1e32513c4650fb31f6450ac7db0f0d040e08189410bd624cc2f48939127e170c2dd88111262241430886130c12078c0f481e711d6212c4488a15128619fc33e8937127a048c0d8824b0e4e1acc3888a270436233c31b8a2b052a24ec0a781db014a02ac49a8a2d868a0e32515c8111262241424484ad095e179c17d8345068e0a4c16e8a298a461322513c103128224fc0f188eb03d2212c50a89430cfe24dc09185eb126617a449c81e7112219f449e81b104961c9c35987110c12184c2e185bb03b2075c05280ab029e24d449d8345071612245134a158206250449f85e91272078c47581e7112207a442586090c22089450a86b30e4e090c12281b1024624f43468936944f199c2f34a25943a1eda511c7e50cb92836300893508622832510c5bd0b7613b4282893b112215bc0d8865d13f709243f2c9fb0fc91e8e3e887a28e371ac438d4a1f87f604742324a1d8fce1f92506c5c30b7a16ec5064a118f461f443f546318c62179a081c5c30b7a16ec08189390bda24fc49986850cee1a1c34486130c1207a40f3893d128624dc475884b112206c4112812314220922081c103127d286e24484f10995040e34286770d0e1a24308860903d2079c49e8943126e23ac4258891044a048c0d8824913f62852048c103012202c250cc6b30ed60dea50bc117049528562e185bd0b761c443f281d70cba051c0a785691276284e24484ca94231c9c35987110fca076432f80a5015610a449a8a0f868a0e2a506c2250156197c0ec8a0b8fd628263e88714940f1fac502c7d10edd280e1a385e6940316fc2dd89ff829e12e24fec123049127ee3f3872693f30d141c349f78fb61b5a3e2c5d90c861f143f387d693eb0d241b549f3880e190a4f8c7c50bb1020e041817493df1cfc363c05b0d521b1a4f6c40108c927ae0f188ea93d313f44f3c55709591d9e09182448d5f1abc3b349e583ce22424f1c40d082a0b724efc12313bd27864ee824493bf091432189dd8e52276e3ed87d893b31f9c3cf49d7842222c24eac1d713a71c9c4e8c7e70e21273e3e8872a939b000c02d869d0faa1afa350c0030d3f1a8434f49cb8f7e1e62398c6b10e61272605281d8938f1f6c3b049c5881e106c16e49c380be018411d49c180060b2434f87cf0ea126fe20b8652884f0b6c21349bd866207042db470b8d7a1f4c38549bb8c6618d416e4129825e04a403649b9919e236c46a826306ad0b6616c8016936f053c25c85d503ad0d862fd80ab073a0df21acc3590b820d824dac1550ae212e24d9c37b0bae07621ffc31707fe11aa1f8c3f1085611924d8c27706d1) (q (ReplayFast.packedGroup 6 0x1f2e40487ca8fb7206c48647c9903e1f223e3c82b0f8d1efe3fc87be8f7b209c3de47a590761e923c7c7fd0f1d1e0640087808ee720443b942dd902e0b72392c8150e49095e01c82568fab0c2c537429786160a5a149c30b05250a561858294851f0c0c147428d86060a32145c30305150a3e127828e851b093c146428b849e0a2a16ec80d05b9005600a82dc8017002c16e401380260b7200bc921002d1f4e48a80168fa324a400b47cf9092005a3e6c925002d1f2e47480168f93244400b47c7923a005a3dfc86d002d1ef648c80168f4b24b400b478f911e005a3c0c8af002d1dce48280168e4b242400b42d785ae005a12bc257002d096612c8016859b0b3400b425584aa005a12dc25b002d1a9e39286a68e131c9438446f78e4a1bda373c7250dcd1aee39286ba85931e04164405b8f02016a001c78100051b463e786d08e7b1f3c39e47378faa2a6234ec7d50d391cce3ea87368d9b1f5436646b98faa1ae235ec7d30d791c0e39987028d8b1f4436247458fa21d12360c7db0d811c7e3ed871e80fb1e3c03e47558f1e1dca3a4c78f0e911d1e3df87bc8ddf1efc3d246cb8f7e1d1a09ec7e70279023e3f3808e8bb31f2c2ec46c98f9a1762362c7c90bb11b063e385d885931d54164413d8dde04f2047c6cb011d01f6364807c80b71b1402d46bd8d7a016a352c6c100b5000e35280028d4f1a9c00140ad8bee02b214dc39b053529965328a66846b06c411a467396a619ca58bc02d162d2b7e2f68ade8e9f0c1c3a74b2184a62c8257fc3a115fd29665328a5896ff0e645bf43538b820d4a4e2c25b138926d62fc89b4965f18045974135877204d2551c1c51545055e01781568aff0c1c2bf432386020c8a138c24d04e115f6183857c8b030c1c2c04443860a110a21fc305087d1106182844084df0934137404980560122147c031051d0a36018828c851700c4145432186020c82057c02d015d29be12b8a6e85030954140404d8066013219ac30906690cce1848332816300d4058415f806e057a2c6c30f0b19057601b815c82c300dc0b04457861a115a141c2550505163e187858e892b096c24a4459861a116222ac30d08a90a5e12b82968527095c1494591861e164214ac2570529024601a8090971315bc5c3c47f09712e1658c86429707112c23a4b818c0e0a442644b7f86762df6055837a8d871b0c02d4b7b828e02ac0ed4b798522235a4f5c43f059227ac3bd469d8d3a000a5bbc2630551298621486748e431ccc390471d8fce1c72042c08514c127c6225832b076611ca0dfc7e713e106e60df81b900d91b8e0be81408d3f034c001869f0dc51d3e164857d0e9e1f543d746a982f60b24354870896232c4432149bb91a626ea5bac5e50bc614c25b9c55709652dc621e843714191bb6376805a8537118414d83788ddb1af43e986ec9437181c50d4b6f8ad216c25b6c5890cd92dae2b485a4871f0c34184847887130e242ef838e96d3186c32147b1828e075a391c60705220e3a11ac1ab036608d4391805a8d871ec43614a798b0a29e459d4b5b91b2239421888d68ce719cc5ad428584aa0a125b3c4f50b0a16da5b2c5830a9616d25b1c291070d2d860d385b486a7174c1a984a096bf14cc2594b5d86760d6a5adc5b70b720bf429182dc96b30f7c1ee838696af0be417a82b696ab112c1c385e30cd52a0e3028a828ce7095412b82b68ce319cc2ed8670884f0b442134b53861e0c242db4b518c862d3e2e78356969b17241ad4b4b86760df25a4c3190b4d2d1e27f84aa968b122459d49bb900a01b2466c637119a26ea5a1c0a508520e2a5a0c34108560de259fc61b0cbd1ce63e78738967b132447c46b58f9e1ad259dc6030b0a132259cc6030922179a3b7c2a506f21dac3a046ab8d561dba59bc5f913452cd62fd898496672c3c598c71101852cbe1da838a965b12ec4ec86f896571884594c4010c851d5e3ab82c8964f0d141b64a9f8b862a7a4e9cb0f13a60912592c0c3159a092a572c47f09b62b0c572849e96471e242354b21890a121c4e04b1f8bd60fe41ad4b1d843607141208b1b93a62c3a58cc5cf06b52c5e05480a713992c5610788c695c7098c5714b138bae0d6a588caa506b52c3e05585fb03b129ae14484ba8e171c2c02d479994d61e62568c3a715d9298e1d38ad08dbb298c36e4b0d8bd21b7e29d86408db31f4436c46b18d621b7a35fc6bf00b52c2e3958a09158d2c263158ae68dff13e430b46ad8d5a1bfa583c05b0eb21f4c35e4b0583ce26b2581c9cf02e11bf63e886fc960313ac2564aff813a2b4257eca2b08d52bee0e2821b029e2b1c51e816e95f31a1c4c84af782e22bd612489cf939e1bf2579c1e7114d2bc618c8123055a0924577c9cf0e892bb618c846a8ea31d441644aeb822e0912574c17703e52b9e10888c693ef03143b0c9f70ec12b963ca86fa95c711fc24e4ae18746048c05f4adf8942174c1ae4adb87422b6a56ec26314ad2b6e131835895a304645684ad984ba0d6256bc3c915ab140c30b4ad3874a2b4602380c48ef31a1c4d647538ef21a8e16486a30ea508ae0a5822b03ad2b3e3c786dc938b178424589c50ca52b364e786d8959713a418c82aa95931224303829109de133a09ac5ff09f204d2563c5f9029e075a543c621045e17d45438640958b188410d864113ba090a561c4db029e) (ReplayFast.packedGroup 6 0x224c34486870cee1a14445889b114e22846078c138426218a608c5690995303e31385f502460e8c10d81c5013a0fec57587270e521cbc4e8871d143a1ba43c681d71552197c32e80e707fe11ac0ca851f00e22f12379c6270bea086c0e282450e4e274438e8a1d1546075c55481f5181a197c32e80a70152065409c83d901a6055c37986e4981b087c5ee4c0b9106083c4624c098ade17c432d4c07862211a2602c33d07da0d6a5a3c56d0a6a167a13ac275168d300e10888c2980317cc4c04bff944a167a406c00b10192ff610f8aea976f23bc5db4bfb876a23ca5e3c3a5178d2a860058aa097f30a1c5fbc56909912fd611382290d492fc604e83fb17e22bfa5f9c7950e852fc636b89c715b52fbe313821f15192fb613182ac97d7048c08b8878975706c40918bab04912ec63008bb097d31e342324be78ed61b525f2c21111511ee63dc859e97c70e8c04e83fb06b52f863138a8c97bf122427684ac97bb189c5cb4bab8e5e1e3439587450db22eaa2c7c4c9099e068c2c74a678522122456484c90346299a5edc65b140e0de25ebc66d0e8e2f5a5ecc53317af15a42cf4bd58c4e087c12187e5172d2f4e2b68736951b17cc5464bc1842221025cbc5f10ade197210ac215172e2f025e8c5f9029e136c5e54bcf8e8a1eea5e6c14f179711fc25d4bc987722b525e3c4e704c62b7a5e0c9ab1777078c47f4ba180162e825cbc21517762f02383c00b172d07e602d86c30e0e1b940bd80d303f12f16216843514192f0e02384e902e12f0610588fc977f031405f8041162d2eee10a8bba977b00f40b6408f867e029c0474ba9916a23042ac800b17512eee0f18bb9842222aa5dbc0150026002c3e54bb58d1222aa5d9c5f5029615cc0eb8a0b0cb9085610a891d847a07ba10ac21511c624744624b7787120e343348b76923b086c0e2885f12ea24741078883022e027457587270e56274436c8b0f158e2b4c4c189a114ca25045d8c4f9175f0ee430b4af1808e06c42748af0975b178433549258a3e016c3d9857c923b086c0e2885f12c2249c1078883022e027457587270e521cac4e889c70db22c3c5638ad3130626844a084f907722492488c6cb0db5085648e821512212dde2f284c8969b02945514a6f862e2832490c4e716ed000e001870702f52446488891d842622a448e88410cee1a1c43288b7169a2484537491d923a210252cc5ff0dfd247610d81c510ca22dc08b8aeb124202745378727123a27445878ac714ca29625d5c12306a92ea600980150f012e9e2f28386921b2c3c0eb81d9121a235a1aac3a3008e13a418c8ad3055a0d542354b2382320fec1d18b2315fd2e8e11785f5038a2a8c5c781d6922308f448881ef17462e6c108888311c6027408b81c504360914393872b13a21b645878ad313060ee44a04b4d8436071408b8aeb0e4e1ca4395872f13a2271c36c878d16992e960a480d10d51244611e8b9b03de24445d1c21110bd2446488821111c52e8600a801314912446488821111052a8600a80130f7d244610d81c5013a045c57587270e521cac4e889c70db22c3c5638ad3174224444938961130626844a084f9124b2a841d18925131d2a8614880c5017e00ec01e8041014a0af45c78a7504ba075c19c85bb06b9244604e811704362bac39586d915a6071439389d1161e2b1c532872f0f1a1ca44e386870cee2a845a683a312f226244888990969b027406280bf007a01045d183fb08d60d64180824d171e2d340eb4ba3922625344c88b8f12112a8608b809d126a040c49b83a307f62b84232835b014a10a45504ba194ca185c10889a109f225025cdc21112e92b2e02383a71595203600a880c82b722dc0ad8b9b1112218c4518b9d173f078c4454b9d907e02740e283930436045c57587270e521cac39789d1138e1b643c68b0f018a22641dc83b51122226c1fd846b05460d625cdc15b116e230c4208b931243219404e88a90726086c4908aeb07920ee439588bb11721b640558ae0971f052c5c74b9983c623225a6c5bb16992e561ec869e82b7056c5ca4b97802a004c3e64b9591862e4e0f188aa97231d7c3c2835908d6097418882c0971f052458b4b8d8e321d541be4b2386321b645914b8b83c623ea5bfc30313de0a3a0adc8b702b6219454cc88714df230c46288a91082071410d8aeb074a0e641d18727116222e445d89d10c021a1c5638a598c2e13e445f49258cfe24444d7415b924a21944438841013a045c46188c51152071410d8aeb0e4e1cac4e886d9161e2b1c06280bf117222fc532803b014a13e448c8a75052204d430b85e5069a096452c815b0cee1324533c4ad0a46163a532c5ff0c0225f2492c92510c924b62768489125312bc256828185f60a02492c8871082248604e8117123b247410d88a8923b091439586d9018a011c45849198bfe1a1448ac4f30c2d24462fa8aa303ae24360528147026924262fa81d6920b180c2c484c891d3178c1b548af835a14dc506433186621a0c2dc488f8d8e1e0a436c589091e14c2424c3890716181c14a44498916179a06cc3470c76036420684489037227429d88a0902f192432083f7081218743a848158bc60db2266c4cd0bba1342406c0130fb51fe612a836e866f0cdc53247e78bf62dfa00bc82f002d1f4e41187d28fa320dc3e847cf8fea1f3a3e6c8330f99))) (q (q (ReplayFast.packedGroup 6 0x14445dd814f0bf20f2414c816b04d209b412e847f08b602744b08927106a045c0d886b90286126c2d083210732260c30084050df205bc01d804101762d5425d84b9050e15a42b782b9088a26bc1928c2f0896316a2d0c1b1029e17e436a86db13a2276435689b502de010458b81db03ba32dc11186be86432efc61380bf136a15c405389d90d4e1edc3ae83210b411ae60d8814f0bf211fc56186f90e021bf44ec8acf0e5612e44f78983073202ac05f40f581ca039c07a80510d721afa0b5c16b17760e644c1860108fe25844938835022e06c42fc814f080a1be4393816f02e202ec02089ef09722d563d4871b03b6077465b8ca493df15a42b789af0492112c6374405829e17e44e889d9026612e425d89af0ad20a1c5aa416b92c2249c41a81e311fe045c0d8847f0bda02742fc814f13de0d6452b840507ea05ac25c84bb0ad60a2c39e875082d717b43d487a10e061e54628816b17d312740a185349647118c26a868d09e6142c28484fd134222944a08999074a011c13185f9029e2c8c5b0cc8b17752c8e23f85ed0daa1b5c36d89d90f2a1ab436584b9093a05bc5f685690a662d82510cacf0f1a02fc5a1846488c7263c231899909fa140c28289a712822c8c4524463813a263c08c83fb0c2a0e8c26a8961106a17b423188a517e2250428484f9134e268423f85f9029e27bc5f18b5d0672175c4c18a210c02053c2fc847f071a0e2c143842909762fa43d349ef829e17e43af876913b21ac44da84bb017e309c05580a913de0a2a231c3a3106e142c28784fb134e250414a831915b61da43b186b10f1202fc23180a5015610a41c48982998b2fc44cc4cc3829e2b1c25e8cc18dde1c5a65fc40d088e11d240ac81505f223a265ec03d0136031265dc5d10cb910e61be837f06861a8421c4cb982fe050221cc75108721a9265bc1c703921a7265ac5f909c232d42ea85d3158e320c1bc4cb58bf2053c25d87a90f4e1c6c3aa8ac70bae0de2659c277196332b42574caf889627e2656c5e506d932ae31f861d0c3e1d5a654ca310c9131ee18c83a5008e17ac29d8c7b04c6173424e8bf30559329e32d8a250b39329611182210d7d328e0a7816e9943138414485f705520aac12e8311095616bc23e8569096d325e5a28585192d327e2f984310cb531d62f4853b18e931ce2f5809d080e31cc6314c9d8bfe133c26481a302b9326e30083b50c2d32661ae87610181321e33e8585190e325e1c28670992b098c2738c93893a174c1ab4c918d1a0cac1e4847a991f07d404681f303ea146c0698c8d8dce1d5a645c09d022e2b4a644c5eb067a0fcc6388642990f13b41404c858cfe0ed45c14b8d971a076a641c7550e310a062ff8489099e13242c5815d00122f7c14084ae94af0e6452b4c818bfa19fc56b4c7f86020c0c60a8bcf0555285e0d88a1696bb0e645ae4c7d87460c7c0908a3498f70e8c29d84e5008e098c63d4be1845e07145f08a0b161d31ee2f583f9063218fc15687450fb931e61d18b1e93bf17ac1fc89de98ef07141178ac714162f7263ac621157b06c455e434f869e179a639c7dd0ec60d62638c7dd0ec60d5a637c2190ce1312e4a68c4a98db24dc148897898d712244f34c6982460fe4235835705c20c8a05bc149016e076a62acc4918a9319e14782aa98cb10a459f40ed843a03b412241cb8396120c36041cd839a0cfc3604c638c4227ca076c0ed03e931860c7874e98bf120424e422b838a08aa116c1c5015208b262ec58318b718cc3354c598ea2120c3504c5783a205ba62acc53141a0444114824498a706a4113824298a31e544e3826d028a2b7a619cc3303e51eb60e28ac68a87150c16487ac989f0cf41ab45798af21972626c82d123e2832625c82112262832624c1af023e092a623c20f11091d4e43f820f118119d643c820f117514be297867488171d4c20540f381e607d2622c4030a7e18fa621c251049a0d5a620c02304e1127e241849e987f254448b8825141930f61a585e69877075c5c781d89873112c3384c37823e1a925f6c311065625040238bec82e300f40a28170826f05c409b816e986b147c0bd422d845a076229ac53d0a6a126c3ab86a7067e025c1ae4c33839a1a82618c5690a6130be4b180150016004c3e8480d928e2032616c5530ca530ae316862f176d30a65db855911f5309e02081150189156e2ad8563184b256c00a800b0026005a611c2190cd930860d888aa893f050c24f4c1f8082047c06242158b4e085418f86be983b0474122401d82d600740b743ed87da119260dc48709753066016802b0185305e105821310d1305618083070b490b8e17182e106b1304e108821310c9303e12c825b0bcd2f4e180830508d1008e01e802302e12e7e39b82e986b60ba41ae44ef8c0e13bc5334b9d822208741224a99835e047c1244231860e0c1432d42158b4e167c18b8bd282b7189c11885730cb9009e10a87fd111220fc44b88a51146071460a8b9f0436303c45382110426056c4318b9d022e02745758a990e4e1ca439589d10dd2271c36c8b0f018a226401d802707f62e0c44d402781ce0d64027825d004d303e10d8c15038a20fc44687fb112617d43138c13173a2bac393872913a228744e38aa3161e197c05288990852180423a838b0c2e226c19c8c0f17c622842f684fd1139305641f888d0ff6) (ReplayFast.packedGroup 6 0x53c2fc84d50a5e2f9447180931006232c46882990a06236c29d847f15ca05140a1829d0442345c38b87df165a076c2e88640965b053c2fc80a701562c5c34e80410e7605bc1458b2c853b140c46d847f17ca238c29d81b1029e17e426a852f012634542e88ac70e2a1c4c38b81230f2a1ab4377874711b205bc25d829d0b4d34565f288e30a06236c29d81b1029e17e426a852f012634544728d170e5a1c5c3ef824913fa077431f810d11b202ac1f58c8511ad345e28188db08fe2f94471853b0362053c2fc84d501261ab44e586ef0e8e05bc24e84bb0b4e00ec12e82870622185415c4d15972e15bc5ff4d138bfa342e33e86169683187c5a08d0b0c85344630f86429a1f17fc48a4d0d835e04941254be7844a2f9c2b781b11581342e4ed876c885710cc2158a0c9a13117446e4d0787862a2a682c53b0b4d340e24e85cd0c7d34061c98be511c6024c52b835911ae0fe41da88d8949f186c049864315560fac299853b149e236a114c2270452283267fc4df0ae2169267ec53719f922be0d688af141a33f630e864094930fac1b8836b04f20d245244cfb8ae615b45064a27944e190a67cca1d167d33de1228acd018533d627d84d098ab186c5558643188a14dc1f98c5499e70fac1b44cf18c7e1f642304b8989ae2e225fbcb970cba2fdc46e4cef99de2cfa22ec04709c20a241cd85f70126200c46588d10246030c36a86d70db61dac4ec89db0d962d041be837f0556173c2e9843308ba0c4c18d84b7141a2f9428b863f11c533be503837e99db17941f583f906d62352675c1b117ca238c0498ab30e4e1ca44e889d913b604cc5558ce991ba339e299853b17be236a5bec50916f93396555822513c10a76143803b09aa0c4414e88cf0a060f2446d82b919c7097424e4ce184ba098c46a83bf08320dc2537c10506fd222618c8468842b236447288d716b60e6c0f3888909d206c42f9880311962344112821514122814667852e842b1cac3c487bb0fd609243308a8d022604942b9856d0c4a283410a8a6f05de1182664c71914121d543f58cc899bf28ac2344cdd852e0ee414a4a15942a0d5a66dc9d90e8133661a2836899af02941c44cd58ba612da669c48f0bcd3346208836a94df0c7c5374ccf815616461ce8b0f0bae0dea0cec5b90b5e06742c84ccd8a122eba665c39d0ece1c9c3b58a1d19930dec2e78a8c998f1ae411d4cb58bae172461d4ca58cd619b4214821908d2328e5158248990710a43354c6f863213a42d246ff8bfe0f0c37f479f8f3e12da3d3c4b70f4e1e8c3aa87eb06f2173c64f4baf8c022eba62dc1db0e220302616c33b06b60de4357c9c70ed9116635787188203040422c4c27822e0d6c5f6c761017d2fa60d88ab297cf06c41128b0b15652f0e14488d6971b0dec5f380be96fb0f2430b4b39936a2c5a578c5fd0c56179a514c119017d1e2e1448cb48e2b1c5456341058eaa1e9a049c09311aa17ac082465184e60dc2325c1e7111114be0f4884287c70e9c57843df8d961e2a0fec1b11785024e04988db0bd204165f288e281d3088c4e6409391c2234c04983bf03c603a455d8371195a106420684150962085c2a78ba081d32384402809303d2210c0f3888903c6234c13b827b119e03a42f285df068a0d1c46b8293174202ac1cf810511ba13b45148bde820b170c2e085bb029e0a245c640e984ee233c023827b11920efc469836b146e28ec206821710ce2e842a7848b095a2f7c26a84fd11ba237c0a781b1142e273c0b7409391c2170c2dd88d311b22df40f181e703d22324444884302460f7c13b827f04f6233c1d3804703fa29241a4836b0126030c36a89d103b2076c112814f11ca23742fe88cd01bb12242f340938692201405280ab0126235c07483e31092041406e41fd91c2201446c8b7d03d2210c0f3888907be09dc4678047074e09ec0f188c90246234c24681fd06d614bc05280ab11ae18041c688490bce0a541ee864b119a290c5ef80150a8e1a5a297c5c30b76234c06186d513a207640ed8225029e239446e88cd167107f62e185c10b76234c2ef85e3068a0d1c46b80150156030c36a89d10ed62c3c0ed81fd06f608640a384290a5e05021efcb7d11c207a442181e71112170c2de85bb06e20db465683eb068a0f7c25784b111ae194427685330156238c46e814f0c8a2abc0ed4b7d91c22e6447083c710860ebc46b80ab0786201414988cf02462df25ddc9d909752df61c985c30b76079c30686151112011c06186d513a2076c0a3814f11ba2d8624484ce96ab0294214884896072c0c125465191a6194420f84b109162e82591c7310ecd07fe5848c2c83fb17042dd88d716b62df206dc1fd03fe036a362c6c50fb92b0e1118113048927be12385a713ab1d1c39647b9824617e44ef82450ba227523cdc601075e27e235cc1a1034619b22d0cb0f19061f9a0ddc1c10375118e346861709e6142414a416b82d610160f388a487eb18041da832588960e1c1c485e3069a2a4408380b086431ee424e416b8c2205ac4cc850312820c84380816b1332140c4a0804709da268459189a709aa078c47f81b1194505ae59189a709aa2584493883502d6268427c894106421e6c19287690d622d82192c263074a17b404e835906ba2f1c1fa85d3028a2fa2190cacf16c105ae24b81631646269c23184d5096a)) (q (ReplayFast.packedGroup 6 0xa645f288e3100a200c46588d111aa114c3a587750f221b8446d828111ba0a540a7816f0e022b3c3a488d70642236409183f90186119405284290722178c33747498bf202ac1448b4a85030a0464382928dc3089447285fd053a14bc33e86170726086402388cd04c62374154828714f1023e01188df0a5e011c14c829d17ca238c402808f11ae0a4c2fd80ab06aa051c0a788dd0bfe13442b4858511ca186c511408f8046237c2978047053a2f9447188cb11a2180410a88d5074a0c8446c812307f227f4394872b0e5e271c36c86fd0e8a1e3404780c302de11ac18d8b8e86431a3464d42158c0214bc0238299053a2f944718805068a0ebc30b867d0d1a239446c85f5074e048c4fe87270e56287436c8b3f16aa030a011c52f053a008c1cf83a711ae236464d867f19d62392011c52f17ca238c01188d5042a088419083bf075e236446b8c57015611746744321842a089447285fd0a5e011c14e8be511c6185c33f88d902460c6462b8c070a6614ec3c888db08d633b4256421580462354297829d042a17bc2fd85f511ae1b84472421580462354297829d042a17f419086e1868a0ebc30b867f11b2278c1f143218a5e0a7402382150bfa0a645f288e3100a235c14980ab06aa0f540a3814f0f86237426784d1091215a446d853b0b3d085601188d506420efc1d7821486430a742978047004623544728321029e23742ff814717ca238c30d83d50e961fc432e856909a2132c14382a904ba32b21eac73104850c862978be511c605bc1aa86f90dfa02940558a1d0e56235c59f89fd068a10a459788d8804714bc023829d17ca238c46588d100462eac46c832111ca186c2fa83d511ae1804370816f06aa1be437d87010dfa274450e89c7159e1d2439581d70cba023c54c81c70ae62c5a370c3d511ae18042fa8be511c6186c2978047028e053c46e8ce70126162c2b484d109960a1c23e848911b6098c1548bf30939162e5ff865c87ab17d45f288e30c3614bc0238299012620141b980ab05260d540a3814f11ba17fc26784d108fa12242b488db0cba14ec13187e90f2a1272190c3510a5e011c14c816317ca238c04988050bfa19fc30b83b511ae0a4c2fd80ab06aa051c0a788dd0502133c26888db08fa15a4131853b06410d560b78a3d03b9008e297804717ca238c40188cb11a20864110822504462394229874b0f221f0c01187af0d7e0c7463e85a70b4a0aac46c85370ad21604144867f0ce2112c46b402391a2232c401852f008e114c3c887690e96089447285fd053a008c0b786f90e022744567808f196e0f541aa80c303b6048c2fd88d90b16235a1aac52f015602d446b835511b2162e33f8c9a87ab17f4297804701822b4c055812311ae23641da80d58cfe185a047c52f0126027c13280c105520d746808a57014a0a1c19c838d11ad008e37088d11196200c297804708a61da43a5822511ca088c1a8829902c62f944718093029e05240e881cf11ba0c5406086d50db61ab40fe808f0d3a051401188db05520a1c140408f867e023c1ad83d5080e0352229c22304421ac43818c0702de04dc08f81d10d7e030418ac097013e1a7214ec52f17ca238c04988031196234426a829d11ba13e427684f3119e236c46f80470a7606c422982190442089411188e51786219c62b88d90b1623541d28263179e0c5418e86bf1a2e1ac4381816f026e05c40e8869d012e030268bc2630ed21e7464a8c5f1a2b0fcc5064bcf8b4e2f3c1564c578362011c1d381230632169c3e18c078d621c0c62b80c28b1717fc46988050cfe0efc20c8a3b06e223a41a3866d0b12162c5d0812905e611ea5e1c1b1022e32a450b83f708121ca439689db0e8e33f42d3831d1419114e14e88dd09e6237c0d88be511c613b446d853b0a5e13e4467804709aa024c40188cb11a2114c0b7813702e222a45e187290e561cb44ed86d90e8e169c18e8b8f041e219c08b8817017a02543504bc3853a237427988df165b06c41214453853a237427988df03621bf43958242853b13542978803119623442fc814f053a237c28484fd119e236c02388cd08a61cc438d87031532075c0ee816d02de071c0e480a9028a06a44e6445389aa0a7446f8509119e13f446d88cd08fe14bc02384b5100a0a540a785f917ca238c0498803119623443a587910f3a1ea43f884b9097622a42b4828911ae114c4728b3f0af615d4214879b11aa0e941318ae309420ab42998541028a050c1888b2d02de069c0d785b5178a1a3446c4b2d8df21bf44e8872b03ba2a6458b44538c021424467852f0cfa114c33585e30c2a0e1a229c8d308a2114c2a5855d1741233623f852f008e053c2fc88d31006232c4688219044a23942fe867d15061e443d484b9097622a42b4866d0ce223342ae8bc308a710a446988050896114c46c81b9074e048c60385b49507088c110871b0e0605b40b78145028606bc58b86bf196e076a14ec14f0bf212d426a852f100a06c414e88cf052a011c0b786f90dfa27444ec872b0f7604cc4728a830baa2b1c0ed8219014a02ac46b8b2d0ad231bc46c8c3988960ed41c44a838a5e06c426a814f053a233c023816f0df227444ec813311ca1bf439584b5100a0a542fc84b9097615a414488d7165a08640ee89fd014a236430a8a82965b14bc125812311b219fc61c429d8362) (ReplayFast.packedGroup 6 0x14bc402823f0faa008c46783c3053a185c148834511ba0e2c0a780a5011e077446f89d10d1a1c9c3b388d8870317d45f288e30c3608fc1438023119e14bc32f87f10fde1c6c3aa838111ae0a4423888dc870302ac58785d70701162e402823f0faa0a742978023119e0f0c30b828717ca238c21487b906720d1446b85fb0156162c1c088e5140a186c3f5865e8f7310a4402823f0faa008c46783c3053a185c23888dd0522235c2c588e50cce08522c5c52f015617ec11f82870046233c14e84d10cfa236446f839d03620dfc263c9fd0e621dd2238c805047e1f5414e852f0046233c1e18617050e17e40a7847111ca134433e88d911be048c0d884df0e2a27f42ea8bbb0e4d11c60a785f9047e008c467829d050e2f94471861b0cbe1fc43f6871b0dde2b1c09985d511be12ec26d88db04ee2dcc454423f8046233c14e823f11ae18041dc8617098e23942c58471068a1e6c22b866788de0daa2c5c5f517ca238c30d86010e261fa432e8b3f0ad210a41c383890bca029426481dd029e2372238c8d5098e23942fa8be511c6186c11f88d70c020a742978023119e0ee430b80930f2a162c1c3838d0852029432f87f10fde1c6c3c681dd03b216440a785d511b22374190847114ce237c15b88db04ba14ec272849c8b17276c46a84c711ca17d45f288e30c3608fc46b829d0a5e024c40188cb11a2162c214865f0fe21fbc398878d0b2223641908c5511bd164609184328b1708fc46b85e511aa2f9447184c711ca186c300829d0a5e008c46783b90c2e0e24052858b11be1a344ef88d88b1717d45fb808f0fe2237438d84cf028e0772263c23f11ae180414e852f0046233c1dc861717ca238c04984d10cfa236446f812303620924394872f138e1e543c684c711aa0e8c1fc8a3508660c4421482b7070e097419c8356898f18041dc86170cfa237c5f288e301260d143cd866706da097413b88db0bce14ec272847d093910ce1d183f908c908fe01188cf053a14bc5f288e30126200c468823f11ca17f426387130e3227444e387550f1a1c9c54c84d111b20e744fe81b10352237c33e8d0711aa0cec3f38c6908662c1a268c5fd07920352263c23f11ca17f429780ab0bf60a745f288e31006232c4688b0f03ba051c0a7814b11ba133c26884890ad2161446d88df0a7613940d8859f0f861cc43818a99049205c40888453996e1afa11fc52f015617ec01188cf053a058c0598be511c6186c10a808111be06c404788dd0bfe08fc0ee8147099e1344244856911b614ec272858a847f058c29780b3053a008c46782150102237c0d889d10e4e090a047c14f011e2e5a040c3c90d1a0cac15b82bf004a013403f8081192211e41ee8672842b2f94471861b0caa14bc05585fb06e623645ad8a8d0fe21fbc38d87550b21008e14e852f17ca238c4028299008e008c0d881a911be22a410a88d7052617ec055839f047e1ee4472861b08ba236434684530bba17fc46e814f09c20a240ee871713ce1bbc5e588da88bb048c54680c30d621fc2229cbe511c60a7401181a90362237c10a88d705322014149823f0f72239430d852f015617ec30b845d11ba114c26484cf0ad2051c14044538a5e0a7414c80230362237c10a81a911ae2014149823f0c2e117446e845311b6139c5f288e30f72239430d839f015617ec023809308fa131c26885690cba1fc43f487ef0d621c6c3ca8755018607744d9811702ca2d6c4338ce10941131e0d38147098e07742d887130a6623364ed8aaa8f73058c2fe867d0c2e117446e87018b0a29e459d84d109221b2e0d0815c88bb14bc1cf80ab0bf6053c22e81dd11b21c641df87550e92235211fc52f073e02ac2fd81b111be011c10c8225047e239406185fd0cfa1b5453c89d10ed623740a7828903b60a862eb837c842b008c45481b111be06bc0d481a7053a234c30082a104320894472867d0c2e0ebc10a88dd09c2233446d855713ce2dcc2dc85e109160bcc337845117410a8630080230362237c14e852f17ca238c40282a1075e0c8430b88d90cfa048c472861b08ae0a1c2fa83a7068a011c14c836d06d609741f586e10852212405280c30daa1b6c4e886cb03ba05a415446e18cbe29042324457868a0ebc300879b145a04241b5835387ba115a150c023115206c446f81af03520a742978be511c6235410a88dd029e0c843dc88d8842b14bc46a83a506e6011c40184b518d6236c27382630642236409182150dae1d0c06182a901522dfa10acbe511c623541fc88db09ce14bc1d282990126200c46588d1138e1e5456d89b9192a027c04b833d06a6150429c81431381008e297804705320a740b18be511c6024c46588d1004613a427084e711be237446d8453064223641d38123042a23541fc86e113fa1c9c394872b0e5e27444e386d90f1a030c062846b013e0a8418d8357171e175c2e481d68dc317fc10c822511ca19f46438616842b0a7414c802309d2237c27088dd09ce236c22985ff042a0ebc11286170cfa2392229c4890bfe14bc5f288e3100a235c14985fb01562d1426784c911ca051c2b4861b044a0a0632e808f94160772011c299053a14bc402802311be023c10c8221044a23942fe867d0c2e0a041d783bf11ae0a4c46c80ab14f23422140c163011e089447285fd053a14bc01188df0cfa185c1c98219008e)))) (q (q (ReplayFast.packedGroup 6 0x11fc26b84b88c530e8c1cc897881a71b0c3728a0d01a618a40fa49b3875628ca486c4470c6a19ba471c1c5158e2abc3214025804a0a12470c40716b9237e2008a2691b7271c3ca8ade90e721cc55047a7851217cc1cd84310f4e17342e98bda91b3257c2ac85490e0d234631a86051879233e5638b0f10b1232e16e8013002a096412b87c9089618141c88387076e02c2433c20703dd201630e85390c81200e1ae85d309391d762408c588e9b0fdc6884733889618141c3470d831e062c25c46af8cf2180c3a6464b8d3a1c322e4c4eb18d5166e2758b448b17112c341866a8a5f1614301866b021619b2263c02311c1121e2e88b0e88e32a1432e40238046192a22cc345075e0daa1ebc123049503562fe80d486c3276c4e383f914e231e218bca9f03b50af650e8c64853b1f943b3423f8ef611020e9c14b0292273205bc1090161024e22c81da8047008c5cc408f8bf202ac1cf8289011e0df42eb85d303b6330425d408f8bf21dd43b8871b0dde076c2ea84ba809b17f427987008047058c29780b317ca238c469880311a20a7401188cf011e0884112822311ca17f426888d9024602dc46a83c30c2e19f446f81b101260fac52481d300121afc037804106e20dac026827706720d1419b88db11ae0a1c27283610eea0e746034093811e089447285fd053a14bc01188cf016e23541e186170cfa237c0d884d111b2048c5f288e301260af411f836c857b179404982bd195214cc29d84ab11b50af6049823f84ee236c10ac53b1951074e46988cb11a20fac1f783fd0e6e14541b58371068e09cc5d040b78a5e0a7401188cf011e089447284d111b2048c111822117ca238c0498803119623441d183f9047e1afc3638733016e17242fd85f903a6235c46e83b90522344c46f8317018600ec15f82bd0622097450a8a34816f200c468808f0446088411f86c70e7e232c5f288e30a5e0a7401188cf044a239426888d902461afc486821507f20e8c2fe809307ae235c05b83b91a16237a1ebc0ab03b6053c0a4828d062a2d2c3578b5c816f06c440188d1011e088c110823f0d8e1cfc4658be511c614bc14e8023119e089447284d111b2048c35f890d0e6608541fc83a30bfa024c46b828b0772185c18b8471007600f405b8ae1177e2e4405281d113b20e0446e84df183502de05b8314862f1e0c1fc83a302461b5c36c89c713b61e242c8846b08860c5c1eb8c0519560d5c04f853b04e111c61dc85fd0a5e200c46580c3018a02940e883150702237426f8487180e1ea425d438185222dda11fc52f053a008c467808f044a239426888d90746048c2fe8be511c606bc020823f11be31f43c886b1180e030c26f80a50156237446b83b905222ddc5d8423f8a5e010414e8023119e023c11288e509a223641d181230bfa19f430b83b911ae02ac06186d90e56312210ac52f053a008c467808f044a239426888d90746048c111822117ca238c04988031196234438c8acf0f1a08540208c7d0186237c055867d175e235a10ac12307460fe438c878d08d6164438b86ad0e26276c4e386bf0d8e1ccc3ae821503620c5c655853b0a6e166c39b8c4107ae0d5a10ac12307460fe438c878d08d61c4c4ed89c718d20c8c2e782e50c7d023e01188cf053a14bc5f288e30126201440188cb11a208fc14387d5011e23541c088df098e239430d85f50b16236410a812307460fe446b86e1052210d446e8867153209240d486bf0d8e1d7448684710e261c644ed878d0c7e11ac1728322921b0e8c2eb81c7196e0c5401e89f718f1219e0a78be511c6186c2fa86e1085a024c46588d10e4e1ca439789d113b228744ed878d08e2197431f846b0baa15d417284bb09b6150a2c5c3c90d1a185a263c38111be023c46a8805047e1f541438023119e0a7429784d10cfa236430b83a30772337415988d716ce17ec05581a7098e2d2a1c0c08f11aa08fc1438023119e0a7429781b10b16239426888d913fa0e0439383b90ed6235c3dcc33b06c1162e04788d5047e0a1c01188cf0a5e2f9447180931006232c468861b0b16219c46e829111ae0e643dc4867972e284409947b98bea186c0558b4b03ba1dd43b68a0502961cc44ed87eb1532311432e8b3f0ada2dc22c5c5f517ca238c30d808f11aa08fc01188cf0a5e024c40188cb11a21c4c4e88a0913b61c9c3f58c451532197459f8b970ada15cc46e8b7116f10e0604788d50a5e0e8c1c044718b1614ba1c0c1b1011e235411f82870046233c14e852f17ca238c04988cb11a2048c1fc89fd0e4e1ca4395872f13a21dac4e386fd0f1a31f451a83110702027c65a836106ae235c12e82910582237401d814f09be05ba1c0c52f13fa1ca44e3808f11aa2f944718381067231e21c0c08f11aa201411f87d50a5e2f94471809302460e8c1fc89fd0e521cbc4e38a2116ba235a047c805047e1f541438023119e0a742978be511c60f0c30b808f11ca134433e88d911be048c0d882490e4e1ca43b5879513b611c41c0458b958e243446e44718a5e0ce41a2836111ad0e06049836b06da0fac12e827711b614ec2728d02811f201411f87d50046233c1e1829d0c2e2f9447186550702023c5ad868d11be162c23887288b17023c14e8023119e08fc1e188050faa19541c08b5b0c2e1a345f488de88e3276c527408f8bea2f94471861b0b16) (q (ReplayFast.packedGroup 6 0xfbc5064c7b88020474218839b0dc131e6203833b072e29c2376c5550a8e30ba093c6ed024d319e38881d8984f13a40d88047074a09243d5872b029e052c0a486d90e8a0314061809f062a02ac58b873b063a319a275c5fd0b0a24b4275848900121b2c2654c118432086c3378637098d2bd623f85f5029e136c25d87a90f461c6c3f58a8b954e2b1a48ac0c30e2207723d5caf502dd15162c9860112c220d44938915014a2a2c26a850909fa13cc2858941052a26644d088a508fe078c0f488ff10be011c2fc814f000e25d413183a5150617b43a5879d0f520ab42508ae309720b940a281430a2e15143d586a10392025c62d4a83829e17e40238a831821001e1a289f902122b6c00380b09517180430b49158c022a2c3008915145a25d430b8c2718d707a442f4c2782d6302a608c14f0bf2011c38d8703158e077455f816f038e05140d781a9162d2456300891505292fa60a38c10977715742a58c2e8957179425549b38126185a457ccad095504be54e8277078a32b2030c061025d198e04e8c268acf17fc5dd44538be6114a231c04317d111862718c7a872b1f5423142e1868a26ca14dc4931971065e01b8039099903e6185830f099901e61fc85eb0c36190c3eb8a1d193e0e543b5833b0be610c41bc87dd0ec60d5c3f0878d05362a340cb866301f20c1c016846508c201e4352873d051a0b8435e87590ade0c8a2b2c56505a2159a29ac1b5115d126624c8534825f00e409747998bd21e62613c5eb184d2cbe2f58b2e88a710c4665402b8056114a5f4c3a717d129be1cf8a6e96b717cc5ad48038bda200a634c30719f510ae182842a83a700bc0e9425184a232d2632c5fb199d26de2fc89b6978b17e46614b71860a2dc252fc30517890cde52f8336979717dc5e54adf8bd62b7a4dcc5e913711c0630187008703180c1c043618bd60d82275c4eb192d31364ac8c4c98c7058c0134b778c0e2dda62cc1ab19fd1d261cb874894f3180c53c404d8cfa0132040c5090101118e01c846298af187c6444c458bd63112402c5e910092b8e26c8ae28b1718142c54b0189122c025bec68d16f931562ff8cf4983f13cc68942758aaa09d25d4c55b175128565208a148ab715442ad4bc98c022f22436c63310d9241624789048e0f257c3834bf3807233723eac0390fa90a5e01c8296852b00e414a442792ce002c21344538082114a579c0c1183e114e01e845291cb2c3c18bc71b0d91024e2fe8af30c1617f42ee8c551336024c4d7855f118d024e2fe8093110a315c5f9831712ee18044c2839901560cec2f58c2703c62402049cc570bfa17fc4d18601130a2fcc62a899b0bba182c257825d029e0c5c4bb839901560cec2f78213040626bc47285eb038a024c1ae4c578bfa2fcc18b8977013a2c5262ac5fd17e60c5c4bb88c718aa02746234c558bfa231c18b89770bda18044c28bf3073202ac19d81e31202083c4428c27188308444d74c27880e309a5f9c5fd17e52c5658a888497d30c6c09082ab122324440614317862e17f430089850bfe268c2ef81e70c1a07a4453836d10c209e45f44c058bba140c5344be997ca250a514c27706d90c5e2fe88c7041e0c5a471c0ab073a28a21e8c6210436238a18bc5fd110a2fa44c88601130a17fc4d18965107224ac2f785df0bba182c0f181e70c1a18240f48901114e21841b6836b023a053c055839d17ca0fac17c894314d2266c23f84db15ce26bc21285e9180a0b6c1e883170f3226a405f8cbd0a66150429c819d012a231c3ab831104021a9c23588e5038e1e1410d89d1119d30f656680be862f1b5436b89d113b60c5a60dc551118d30160d881170bbe17a429d8a1719521ca41f5879519c60da25f2c14f17c92ffe299864497ef103420a801497d317f44428be903ce0efc2ef8adb0bfa229c41d87d50c022614463860b03c607a4100890110c202044728117135206c458e4be983ce17f41df8be917e707a44304be98bfa229c2ff89a3029e18044c285df06da09dc4a18be589c2023a213c967002a004c3d2432d8e560922097c58d052a0cb423c8473025e109a5edc973068a26025e5c76b13b233541be4bc38a0e12aa5ddc489174313242c7852317bd0a4e01c82928f4f13742b787a6973311f40a384ce972313645e54b8f84ba12ba5bfc31b024a11aa355c6ab06fd29ae26c847f14d52de613185ed09412d6e2188a8d0b9e0de232dc61b0cb517661be87550bb12d46315866f0cd606942c682d105b6148c329821308452a861688aa093df048c18c89ee968b15a46414a6f8bf20a240558a6f096d1f661d383190fb12cbe32387dd0ec61e5c6494b11870a19aa583c28910a51e7e3cf859c95c717b45714ae182161152324c401023a192256fc9c713b62d423ccc36d06d609741f5849d0f32191256dc36d06d60be414147d982321004324c46b0fb2191632485bd0c89089e2f882270af61972557c869041e22aa550c2db08452a6604e8a85880e29c62f58b1094cf269c33b89a8850b0bec1424a4f918a19dc4634a4994921a3c34489a6949323ec34288fe94432884480867d11f52906346869111f528f63638a358a7215043ab4a338f961a3c00b49b98a76186c4dc4a238be22e22510c6810d1e26a250ac8f50d1e262a4fbc5eb18c526e631f85f113712736187830d0cd526e62b787d713b2) (ReplayFast.packedGroup 6 0x31ba59bc5f5166d34be2fa8900966b17d459a4d2d8bea2182695c4fb0a1e0a52540cbdd1501258e4b185f10be625f2613c3b3184d34a6315867b0cd533262068cc89a4f162424784d29a4b15543834d238a6612b268ccbdd19bf18cc22442af86d60abc1b74cd58c6a2f742574cc9882a0eac015800b0026095c4fc4cab995611ea65ac013002d30a61d98478984f0a441234bf78026002c00a87d297bb09fc13d82dd1777004c00a82548f8f004c00a800b0f8d2e9e24685e6971309ec2b084b2965316142c54af98b0a13d42d74ac991f615246144a97868e1c1a4fdc03500720e324e6c58700d90186030806c8dbf17142dd86de92cf259c66a496392c6268a4e2c489095d259e34886811321258e2fb898492bf257c57c89ae92bf19dc33f898e92b725dc33b897492af17e44c4494f834e09024a5c5850995107e20f8bb691df17e4477494792760e7c4be49319262224426c889e9263139c26d893a920f048c66f824491df17ec4be4007868a001c1c648d3885222221b2c5e506ca12c205bc0b7070d12ae13b84ab1969232e2e285bb16510e3e1a2838e805700ac5fb48b58056232a0ddc02b0375002e015800a802700ac009401580560052042c02b010922560158a96837300ac0dc487380562712036c02b00d904a60158128909f17e447c48138bf623ca2a8c551084d09f613e83708817150420547e58822107c383454587460e9449b43bb850e28b21c7c3ad13610de627e8320861f26ac4c783b513050c363468544861715144d34309933e260449f8ac9132d0bfe4c189a112ea2504148879a85ab260c22c897485a7267c285899c859710c4664418392b60922015c95f03ce00ac44a40f985120de2035c53f0c8900ae015895e80d3074c0ed4063829e2e22015c02b03060b4c16a82cb03c623bc0d8806312ae01a44b182130d0e19dc1028873129e259c469811d043e27ec5ee406980d222d40f482cb05a60b54107887303c623bc469806b0bd6251c185830d0f36252c0c181b11a42213a035c8d30306018c4ab81e311de06c4015806b129e19fc5ea896680d722d4031895703c623bc16982d50596083c439840107a101a610088b480c700ac0b1861101f100ae0f188ef00d608940c181b10056253c184894b08620c3a015c1e311de01ac112818305960b4c16a802b10e6241c40982ff00d2018c0f4884f0262045c1c783c9077e24c46138946805700ac4a783091296060c0f188ef036201ac2188225061f1f944fe872713a21dac63243098306078c477830b061a0c3c3cd894706120ee41dd8931109e2eac10c8671044a259a184c60106160c341c381e9139900ae185830d03d200ac4a58601076a27341c3402b83d2213c0f1806b11de058c01583c90c2a24c407c8be512ad00ae0558183044a06c448382ff06120c3423c8473021a106412489470e4e1cac1cc89d10ed61b640ea8b0f0fce030c0a5843d00552a962f582630a760d5c552863e827b120c09e413f827e05724e6c30b00d20c344e6495b93aa1692035c967012601aa0c1c95f03061f960f4884e8307257c1858069061a02cc5dd86090c26060c5d3894a8307060c4ad8309061e257c5dd86110b66069c33e89670d0a258c30d868d129e3464477822513fa1f945464bbb92be060c4ad8309061e16bc28584f30a1222544ab893117762f944a54bbb92be185430580b3061601a41868ba7870e27361c4834d016101ae0358069061a0c3c33889cd0c6e08ea5a9c2251905254e10d8c1c92132e9c26945b7829e0752248c1c51211060e0c1895e864b02941c842478c0a0c920c1c95b0306254c2ab88b48307060c45a40f9861601ac18780f88307348c4ad82d30ab6060a07cc5ff099203e4248815c83070b4c5dd853300d601a4186830f0306091c4b380930cfa19c44e68637040e08ea123c5e9120e204c1858309061a0c3c30d8b53129e1a342db84d509e614244ab893108fe17c4100820711a623bc10f8aab0fae1f8c3ee8a1d0e621e5c1138b3f0cba2b8c24e8575128e09843cd83bf12960e3c5b8810d035e091a5a9c5e915561f5c3f187dd143a1cc43cb8d2516a61a3c47782d305aa0b2c107820110e6234c08e821f04893496185830d09e614244ab893115c6251c10082070f36234c4778bef1295348e44a81e712bd348608b8b1c9a3f2acc68ec9dd1555346e0e480a703b534660f1895e9a2f0fac2394d1383e6344638f87129a170efc4d94d0987920ed41494b8189f22e02681c5eb0bd225b2680c97f17ca24f22e5c97b17ca24e20eec3f9137107560ee85cb03a9171e2ea85c703ad33fe055843e99f7265c4d2853b135533e644d81b1131533d630d8a8c99df164c67484e3113933b644d88911132229444f883f08620a240558cee9973226c44888991972227a675cceb19da264c26f899499db136c272899c99d7227445084d7113d33a667484e509d224e2674c99509ce24f2673c8c30cfe231a670c5bb0b8a190266ec8390cfe208266ac9010cfe23d2667c9ad131a1a0c4d24ccb860e1afc02d869d0f6600740d8857e9987266c33e8994997322843d388a6921308bc4844cb5878626c2628c09f18a132ae1798370993f18541b44c978b6e0bdc2d84c958082030a649c05b0f6532262a384ac990f08944cd4c838ece33e43934c7d8c36201455586430a82))) (q (q (ReplayFast.packedGroup 6 0x364e2018b7098e317ac2038c7113e535962a08b7093e717ac4f943db87e6190a19fc3db067e035a140c281108531461318986987b051c2484be983ce226a010c655047a00843698855044a2fa445d4c19823e1afa5f4c211041e36844c74b4f93a228742488b1997d21972553c1c5154d07e63eb81f913a205242484afd8e4e274438e8aa781e62a8a0fcc1c50c361f5c3f189d10e3a28743988aa3045608b455481f5167e1974624808d0147147c1ec81f8804300840518d6a911f058c0f740a3954e008437080230146223a553c021047a19543698a079782217a447cc1318151b861028d64850308044204021844a195411e86e10041063e0c5818f05011d6e5038aa68eb3080c44142a3813e364a010c2250546008203dcda910b50086369885f004201e442940218da6217c2f58a7506e60084369885f0bd60fe403d46e18c36277a151c2a30d7b084445d46238df21bec4e88c51064516f661e824887db223c21f42a39b4e081460180231826028e1fd809d043e048c1d18aeb00ea1cbc3c681230746028c151432d8db20cb203ac72b0e5e1b643c6807501890c7e0da831f15fa0922051c43501461b843c382e3938e15e2151c3a308d60fb439387290e5628744e386d9074630646ce80c506b215e4171824d05450c8e65b8c3a85470a8c5a783228af316f458c432386461d6c3ac87370d7a188c2bc4a2b94560912176c2ed01e936ae21888529b5304cc42c4da78da62f026d2c1e7107d368e29f8c68969f19745a7865e9b4321e45f58d8d880e36326cfc03b02e9364e01e80c499a31ce4137470b8e1606da5a7c43518d12c7e24584ac8da707a41e289ac84d709ac050835e815b32dc05646cf9afe1972366c34719a1117e14484f1133d044e43a820f116d0226107888080f72da43eb87e3143a1cc422f8b3e80430fe42f58b690fc21e3405187dd0ec6310c112861b0fae287432e8d9d0fc61cc44e88d81156601ec0c780890d7e175c65b8b1f00420d5a044c1d701120762051c435022501ee092824900f611aa044cd9d01120d6c2e78d930cba1b4c0ca86c28113367404480af0d9e1b4c36686c3014606540108b4e9b3b0c1c18286608caf17a40d8853b1a3d04ce1128132878b07a41e241338cae04ca1e2c3c51319366e381857a86a72a7c56341098c0211641b68277052a1e6c1c6810906a50f160f483c511f9365e5aa865e9b171f5c32144718c3608941e886430afa11c263ec5e918f90f160f483c4968727445458b430b6d0f161e28c03135626041128cf50fe21cc46cd43c59806362c1a283c51b2e170c1128833135617a44cb836d04ee36643938d9b9186083c60e88809b33274450e81d916aa2cfa6cbc9ab1b13089453a8c7a969b2d341c54a75823a10046c4490994ea0a44484454d89da12242ff858f0a9a2f7a6c9c33b067e02ba1d0c3a115d9195e32b8d930ba22b1a6cac47f062d364e2b784df172e195c50889b69417189c2488a0b0cbd195e50487eb0e2e1bbc0a784df0cae2e5a6c8c08d0005360e1498d7a826708942b786610fe21fb438d86ef02652e1e0a78b869afb32ec0eb4d6b980626aa63dcc7b110129ae0a28d7c8e4728744e882910e462426052860703aa07640a385d1154e19742148569121101d603a846a878b36441e3898d1b220f1c1e288fc944f053c53543c59b0636441a883b1078a0f1c6b582251b26260449f8a271355364e6c883c71805328e0d88ca3111136460f48d8b1319363e0d7811b0491362e6c581e911f9362e0f48d8a9b1b17ac6c44d8b9b06300c4b989ab11020fec11285eb023a36264f08b688f631ec42654d87898e361610088c2969f2d3c32e4d81805a00bc0ea4d7b89da36025ccc99f09c224fa34ec1c50c4e12445cc86c08af727644e88225029e2b1c54585b7136e071c0e480fb0af602bc36786d31af61a726c1c1e918f536062448c9d001224b26bfc569028e13326bec26d09412a2e4e88a1d151535be6b789729af71b0c0d7801c95bb17b456e432f8a1a0cba6bcc33914312f564be841f12fd0cbe19782be883f06c45ea44118822107a6bbc177028135d6218897c9acb08044624bf598a635941228bf5049535ce13b84ff056d04be27f812e88bf117c12243ed885a0fb266dccdb05511fe612c87f88caf173432b84b89ae3084445b4d6f8bda265a6b6c98b19f22f526b5c881078e21d26b4c243048a06bc0934d678aa613fc25648df823a237a5fac1af17e93596087811b0d492d6e50e876b049e2d6c4874d63805a00c45a5881c991f050c35041138226119263dc20f1185289e30d8c7a8acf13b42b340f381e6323a32cc1230b8a16ec1d183f913be19645134d6192ee17cc4b44d5f928617cc49a4c01980226b26a2c00b002a35126aec6330c6a00525b6c63316d9356e13f84b09ab317d44d74d57935217cc4bf4d55932217cc4bc4d53935e17cc4c14d518cd60e142644d4f918615742a587069a9b18d4228866a9a970bb400f80f49a9315842a787069a8f086c2634d4580261f3a0d6c221035a090a6a1c4fd1365350633e867f131528c608e8a31119534fe0058013002a1ef269ec41317b922d600588b48cd3179433483869a7713b45b04d39882a1c1a558c4b10ac2153c383840d156134de2248bdc9a6b15a421486709a67214c2fb88589a6328ac1254c6f8362) (ReplayFast.packedGroup 6 0x2f9405589a10bfe13cc6c189990bda139c1318c99013a025c04f888302da030c36a86d713a21a74363416d8222047c0e98355035205b4647851c82db074c35f862302d907de22d830f061a260a0a4c1a70b61031e08f870a804b0cac1e48509056e0afc063802516ae324205cc7271ad1026604c8cfe81030f241ca808080ef089430d85eb0e921dd43b68a050e62276c3f58243048a2aac5b48b3f0cba089c03b85171b2502660998099029202e20c9c6a10d3e1c140fb81931869052627985ff00421a342c98b7d0642185c1c981488d9f1dd4502871b0fd61b3c0ea46dd8a8214e463046258d4e28d20a4c3511b0612d411286250292128e10788bc829312d41a88d83044a18940a4820f1161052625a820f04c6315c023861b0bd622e445987ff115a128c19d80ab0a8214e40a446259b62186c2f5887710de1fdc438886b10f60cec05584a3008e098c2a0853918ae052664c8757012e027c353875d0292071c18b81d484bf06543a740b9813202cc01081330d1a02e428483c901021f5430b40b9813204cc12f80b88a7b080445c425f804213f4190861b04be0cec1cc8a9911b62f9431240b9813204cc0108593044a14f419084d50dba254441289170172264a36ec6dd1b621d6446dc87d041e22fa3acc263008e0e942e58031049e0c0c05c45cb99b62f3229ec53d0b96264a29ec9310a7a1b7649d8625925e240c40780b88a7b097c1cc833b0c3617ac023826318ae2f944148955123602ac2518c990a8214e404b809f0ea21d743508149038e050c0b687030d91097e4be8949103a243c05c40ef822e027436e89f281330084099868d06a203bc27e8321013217fc56b8d82813304cc07784fd00420c8414b822503d2020430d802108b621643f9884d1096214c0a784e105120e5c3c58437013235a439389d113b2049e2e384ba81330a244f98c7118f21f5c132825f0132276459084ba81df04cc07784f30bfe186c01081e916fa0c8442b884b10a6098c63880f1907a083c42040ef826600840778b7d03d21f5404040ef844a186c010845b03d221643f98847109a215c07884db06e636d4121824518a606bc29e89f31ad2049c59f80ef0fe21c6c2db453d8fae366c3f140f18c36008422d88590fe6211c42688571096214c26d8db504c60a24121824518a631c457a81af01e2049a28ec111186d07e627283a504c607f446d86fa826707e432a8133114a147411289a7036217fc121872b0e8a14f44cc84ed091218944c184ef1282159c1d284e9008e0a1c5c782a88c4b090c393876b13a20e640558b0f16962fe4560453d8362090c39586fd0e4e287438e89d1124e20d427281710a7a18940118627038a08b42488aa303ea197c0a480a7172918963ac853d8e5a1d1c0d884e5168e1cac37e81710db21c9c4e88961124e20d40108117013a322c4a083c9144a14f457985d10c4a07640eb8751014e05243504af38e561b643938a1d13a2258449388350cba197c2b984290e46260c1cc80ab161e10f45794a258e561bf427281710bda1cb43a386d90e521e543938a1d13a22584493849f0b3e15a42b98bbf0732260c48485e5170114760fc8c6a84632f7c5ec84ca83f304cc11888a10dea17ac25a82251b621474553887f044a2564416861b0c8207e4363c203004514761128db110fe247c4ac882d0c3617ac4ca84a30a8214e4101802303f208ac321872707e6314c6248b9d1899128e112861b0bd619046728d1f0fae1f74088811f0352274450e87970d8e1afc191865d0f6a09b40a2857d0a3a128a37ac1e910b508ae0e2861b13a21c7450e822b03ea197459f83d90e9d129630d8641158a1f5c3ee89d10f2e12440b284a4846304cc6db8231044a17ac25a86f5144a2a9e2998bde944b1224276861b0bfe19043eb89d1143a19742b485a3099630f401146f591261fec30d85eb103619043eb87e313a21c7450e87310cba090c1228573036a044402d86f50b46008c24881c50fdb07cc09c81568b47080444342318c3604cc0d88aa706020c1c1188a250fda1354272874712a2168c2448d22954f36dc09982250c3636b40d885eb04861c9c39489d10e3a276c6228aab0c8614cc29d83f317be245c55388bc9b7b34242b34dbb83d221326dbcdb71b7307a441f4db78bd604cc11281e90f0706c4121872913b62aac299853b17be215a099c783114a269c09989a09a2b011c0b747838f0633fe0f4883f044a36c4538c863041e221a4f5c61b188a08942f58ab3035a09143218cfd036a044468a47839b6e267448f8959105a07a442d80b9829e089430d85eb0042116c4f58c53048a312408886c70e7e1e0c05c8a710fae2aac3218403141a145c28c865d0fe21fb438d86ef0b6e26dc25f80ab09c20a2a538c9d1151633fc2db40b98bd60fcc19e86430fae27442db80b9016a29c24f5c61b0bd61c9c39489d1143a2a2c4ed85b70cba190c05580a90aea100c1f989ea944b08c45128c149b6f186c0f4813310b236b4112891b12aa06c430d85eb1566347c39387290a7e274438e89db117e190c1f98aa784022a9c0114d6998a609140788d689b6b0894393872b13a2276454586fd0b6e2f341bb857a8dbb1b7405f4db3823e010c5924db1822e36326d7cc8b159a285a6d6ca171b5327744f94da791b21c1c6d0c41b0ca531c619d839718e1)) (q (ReplayFast.packedGroup 6 0x1bbc39381f50976363c62980ed01a20a241f6412d92e620cc4fa836b11d20dc4544834717b609fc13b8bdd04b224fc2a38a9b160213544cf8289025a131c10b81c502fa30c45e2412d82fe0a6c29881a302bd043e36684170d16236447489be80b702b403d88c3011202b403d885d148e089446185e90c3625cc11e826b01e217d4491805b0e4e1ca44ed88050c8619041f582ef06d60ce410084c7038a046c115405b8bd2186c056807b12e62174523823d04d603c432a85f50da608944ae8831124609146c78c53021e016c3d9812d07d6103420a8b690e0e1f5c3f1851513a2276450e8703167e19742be84db0b6e15ec1bb8bd0825b0894122810f18a6363c55988c30bd2186c2fa895d1062248c1b583710672097410084c7038a04b432084a50fae05a44e885c7037d04b602d87b30bd217d42a08539141a0fdc238411b88fe0c5c56340f181e2265c6b58be7133e2adc49f84e90362164c32a823d0bea1b4c112863d0d2a046c4408243025a106439382bd08e9046e11e85930caa18f434a861b036217d4112895d12462acc39387290e5a274438e8a1d0876276c3a38b3f0cba10a42b6811b0a7e230c10084c7038a12440f98ba503e9046e32285a707d60c4423940f18cae35aa03dc1e910a207a450381e903ce20fc1e280f110ae01ec42d811b10aa195442c83b1029e21044f482810bca24c40848daa80f7215431e82250caa34b411e859303622acc03d86970e4e290c50e83af19ea214a078c855044a17a453a80f089d71fc43f4873113b634345618c5318f90f160f481e7107e0efc1e284eb10b61a3427e86170bba279c42044eb8caa34b42c984eb091201ea275c2250caa34b42c981b1156613ac03d87270b8629142ff84ed13a215a43d843c5877e07a40f3883f0caa34b442b85e909d6216c040868d1a1e216442b884b09ce089442085e908b6186c42688470fe636d46298245156604340d7832f0aea0d1c1a28d4510a6145441282890f422bd44ed83c51ad115d642b85e906d60fac10083d1108513ae11286551a5a164c3c1807a878b190c2048b7087630efc42a822507260ebc1e18853109610c43c540998bd217c404c426b8caa0ec41e08c010789046e2e48840806300c401784ba815b17d401080ad1ad502e60e289d10e3a28742488aa90cba065428f84eb0afa1bdc3da40ad80422574491883110ba08943ac84c7148e31ec05681c50c36028c6c689f3021e046c3eb87e313a21c7450e873109222aa432e8ab303162492057c1c5029e2b1c49889d1017102b630d85eb1b1a101c4f9810f02361f5c3f187dd13a2287454587310ec62b1c2db865d044e2fd40e485750da202bc35f833b015a09ac5b8480398ce03ca24cc5f513a2287465d8b0e867b17d401041f9813a13941d28263191607e436b8143028a271c3ca835d10060cf424c4a058016005460740a38bea028a3f6c5d103b113ae0e286270fda1242051c0210b26300c051443b943a27442b9814b1af9055e6ce843b01f607640ea85d1038e19745cb856d02ad0f560d883d4863f13ac5214125824a0c7a498c5f5126121ce2fc887289d72f2427540ad9b0202b24f5c5f519d923962738a828d9f17d436747238bea1c8a22ec39d08b90fbe2fd88e482430fbc5a04075824201d24e2c6071aa108ce1198bb2926308bc505475d84a61d72494c5ed14d521ce26d8b86904b17ec513432f882a32aa031c5f100c5012e025832e8957140c25547ff89e22712186c3b506191f563028d4c8e9f180c5b646f38c06349a376c29919dd0e562a986ec833f34241ca413f833e04fa0adc5d306bd028e01080a3135503ce08b809d017d028e01089a50e9e08946d880f302c60084491883112ba1d6426381c50de6044408f815b13a21c74051849102722aa20adc7270fae27aa051c1c50c36274438e8a1d154607d45548b3f0cba056c05380a28eb300846c2474f81e600840f2885c81e700844d58021134a008445181b1044a00844ae89230c3617ac12187270e52274438e89db13e631145558b691b0e0fcc0e280f303b11d2610084c68de317ac20185410c7d1a7e25689290ac2153c00545bd874a045c04e8bed15b914961e48a5884bf045c04e85bc831f149424a40c7844a186c06387270e52274450e89db15be075432e88050806097a063c2250c362acc122818f018d055e39b86f102ad074e0888c1882cb0e5c56e40998ade14ec30d8aab0fae2874112865c8043079c0108099004b08444434021813200840b2802501660204102802300421a1c1e48a5904221a7a012c09900421a1c0b283c914b2009456b85dd1ace074a012c02102ca0f241a8874901020e540124749813200840b2820500461a1c1e48a590e0a107c37a470583d2216234fc8c1083e22fa187c1e910810596187802101320594311c6870caa147415b86230d3b24ec5f3893c8a3b1a1c28e46238caa1a1c15b8213040a008c34e887f083e21f20b2c30f0132275c04c82050046188c6098225022e027464586d50dae1b644e889c70f2a1cac2488bc702ca090234ecc8b159a2ff2187c1e9061d188e10888bc8a3b13f42a9887309590c3e5e08098856f36f452141d383d201ea0b6cd83076a290a099cbe5134102660108133013207dc19d837303d2217c4b08927106a22941a8808112820e940238293044a) (ReplayFast.packedGroup 6 0x1174263821f067a25ac44b8123048a1c9c4e88a1d19ea25a430085f5038a068c248865d158e25c40a3856912de13f4509445d867a080445b44058132016c0f3840508730cf444b44058caa1014346837902da2cd4010893312d22f944b74405867a25c40d1c1b10bea2f9c057896e81d7097466c40b186020c0c0d140998132101402d80b3016203ac04c8317050e089432a8d59075e0d144a0899909ce10e44c7812308761cac12244538b86076221dc3a7008e1d144f182a88873016c11283af068a0dcc41b81f71476269c44181b1022e092439388c50e920f1650e89d10c4e365c55140eb8132101404c894100b6260c1cf86551aa602c4023822501560f144c780eb0596121a1e2c94113062f944d080ab044a0e7c32a8d53106a249c4b08999015a269c0d88340865b0cb40614341808e139c1aa814b048633dc6d987270e56074c4e886fd02e20c8a04cc099087202c41e28345075e24e4413805b016619540238c87062e17d421d8341130d10ee2fa805b068a0ebc4138a3b033e21ec4ca8a170e4e36640e2874911790f161e2843983ce2272150c2a1161d0f1649c805b008e25ec1cf8655078a0fb6251887a878b045c64383b1815633da0dfc1b115962bbc4fe41a388d20f7c15540998162016c0d18099037e079c2f4889b069b089453a8a70837f02cc18b83af068a17a40cf81e7103628ec0df8ce48133068c058805b01320d340f383778caa2cd444d889908622d4a1a6c1e70bd2227c056881b110e339408b8229841e218a04cc05b0132279402d81e70451093611280ab08a508ae1128a748453226c09182288133279404c8655166a1364115810d022e079c1df88991142218c1cf82890d1a106451d837108f611d419c825d062210a43b7422b83ce08a623f84d9069a195459a85e90ff6223444c839f01560a241128ce5011e33dc12285410a72054c0aa803f00861c9c3b58438837f045c43141a38bd202c402d824d034624ec48182250bea195c49e88b1015a24dc091876719ca1c9c2a0853904561d220d1c24d00b602c4059804709ce068c1d783450c020c5c4fd8229037e08942fa867506830e9c0918c8316aa33da0dfc65709ce17a430d8117044a17d46728a75048a150429c8821122625340df4229875e18041a289fb033e08a432b827f947621fa114c5e90c36045c1b4891f12b220b411285f519ca09142a08539037f1c9c394872b143a36644ed86fd0cba071c0e4874d18c21d5c0b886a68347011c30d829304520ddc13581bf034605140a1827f01d619d20dfc90f01d6244a0d1c04709ce195459a81a3076206fc279826b0bd2186c1f68225015603ac0fe8cf70d9e208439387d70222047c6298641100a15046258b7106820dea0dfc98b123e256441681be876320a44aa891b037e26221bbc22911b602b432b87528453139c02385e9022e0da41e283b1015a09ac1bb843b028a050c114827f8caa2cd44a4881d04fe25e21bbc90f06ee244a21dc3690bd20fb4114c377104202ac4a6822886ef186c1bb43ed8caa2cd44a4881d037e25e21d8c91b07610f164bf822501560e7c67b43b1928e20a44aa897d015608a21bbc43111bd02b61df80ac86d317a429d8d1d142d093602d85e90c3602c405984b50be20a5418b824d1206203c49a8225015616dc38989d11412276c39387eb0c8220146248c531aca2cfa18bc3af0c02001a126c05b09b611fc2f8834d049a0c5c5f288b9041e21da126c04709b6093c126890f073e172a1a6c307060a29bc4a4431797ca0c5c0a18145022e17c42f4881d044a23940a78ce5048a1f8c2a085390e4e1d344e8875103ae07243504317822e011c1128abf139e0912114c1170bd2186c67b8b25018606bc36b89db0452190215ec431190509ae1d3839f12f108a6402874d0a8208a2058c5f501620084135896c84ff089409185e919ee320c67280a7085a1892135c96b12ea22dc2f48225042f29d410b41bf844a048c2f4861b09d6320c6728b030cba10b436e40eb844a02ac22e40b183ce19540df829b04fe016c0df868d0166008440c8945121624cc4ba896d112e067c023861b0bd2051427388b7044a09ac687896f11ca2f940a787f112d22cfc113860108520e241c380a506720d341aa811b016206bc65b80eb0d7d09ae112826b112d09fe0df865504fe0a6e3468b37166a0ed4687427f80b606fc34680211266225c0cf8225116e09fc0238d0f12de2afc5f286f912d2274454585b70852335a13fc22504d7011c0cf8393076a25a40558be512de13cc0fe86d50186045c10bc20f10e907f605589d1093235fc0ea41bf867a25d44b688970cae25c20d1c5e90a7607f446686fa82ff19546b080a31aad05a62458c88825f103469c412d836202bc4be410f8272064435440f18bc618e431d8bdd06d102be30d8225091213b42ff8ab30e4e274450e865d0ad2132c0a381d70b862a9c68f40ad8d1a343a03dc68d1471016e32a823d015a01ec4b9885d106225740f28a4704d608942fa86d308b603c44d2810f1356016c4cb812d1102106451d8371068e2f742a382031602131c057899e825b25cc11e826b0caa17d436980f1134a043c4d5861b08b608944ae883101be04b41f5840d082a1c1c2a3812f127e230c2e48201133e2e64263814f038a24c41e884910b7e1c4c38b89d10e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x275a03ec1b104263484437402580fa0094109804704d62fac1d8817e8683184c1b540f1914225fc43f8047073e02ac08b8b31154501f603e82130caa2cd417780f1015a0ddc08b834086ef21dc5f2887c8683189c1228417077e1a1c3938a1d0cbe10a42398abb0d9a23a41948283137e152400542ef9132218c5fe80ab0e4e274455140f181e20e7c0bfc211117103c6023862702fe25fc078887e82ff33a40238655166a06c463f8099022e21dc43d87f710d602ac1a04099882e0efc34382490e4e287432f842908ea11cc55d82f3010e0cd203ec0b305de026413583cf0caa01f448c8963004225a45f0896a80fb05fc0ab8021112e25a403e896a85df19546af8021126507f60108d7082af05fc01089708133195404c829b0042225c4b48047073e084c43a80f1822e0ec204cc17f0042225c4b489710132084c43a40998362348203ec4310246328a03dc26b0caa32e42518be7024635d46514077852a115a029c07b118603c404c83730bea08944d580770c3610f44b98bdb03fa1c9c4e88a1d167e1974214856900a6170c0ec81d7014a051c50d899f052a2e5c1c889a50bba14044f3405380f608944d5861b0bea01dc02d809901e2230c21e897306e62f6c0fe8727143a197459f872b0e8a1ca44ed89d10e5e058c24b893f12ba20c44918aab16d2145c17783d30a861a6c3a887370ae6055c5cb85991b4616542cb86b70e7a074c021807d051e0ddc153801f00a510f64d5805b1b620222205c391012302441f441fd80b61d9c122898d022e22041d58a3a813301ec112805b00ee24fc4c082930132230c0fe8727048a101608b808883fb0e7c2fa80af08be0e7c2fa80af03fa0a244cf4377868a01ec4d58a7516d226341f581cb87560daa0c9c3a515a60a8c04b86a6831718e4224407780f626ac4ae892300b6265c2f48077131a048c11285f514ea361426380c7085a320a03bc07b132e26ac419895d1246016c22d8377098e087c078807712e617d40e280b9161e26045ed83ab078a101205cc21f0bd2186c38989d114121c7c4ed87270fd607d44028aab16d22ff459f83d9081501de0b1807b1356087c2f4861b127e2574418892300b6028c1d2826318e6315c2fa8077018e044408f818b1a3e2acc2a085390e4e283450e82270171062e2fa80a3043e186c0e580b90fae1bc4402870b0d46062c3bf843f1261031e0e2821f0bd2186c67282450a822bf203bc5f5074a098c62b8c730146087c055807703262e7406341cb8146186c23f84d90e16089c508870c83270cec2f4861b0e4e1ca438e8a1d138e072c59f865d14ae10f404b809f0325101651d872717fa22021bbc07b1b0903c603d809980b602cc48e407b83ce01ec078898f1282026402d8655114a0ddc20284c7043e3564010897508ae0a1c14a81bf134e172446244058c0222944c789410caa3564010822512ea0d1422b8287052a06fc2768489134e179c31c863b072a2a021bbc05b00f603c404c86551aa6263c4c182931282011c1d38123061a26842ff84ed0912133c0a3822501562452186c98317ca2502078c1e700f60a844ba83bf106e026402d8655114a3564112830d068a18041bc89a717ce26842448a4301e228ec2638883078a1262186c8a512820a4c4c18be5134217fc2768489015a2e82150c655014600844d3830d1aa501ee0f3807b080a186c04c805b0caa08f4150846f098e087c1bb860108ae0a54276848914861a5c2e484a591761d9c22e872686ef195411e829306ee13ac252446f8caa11bc1a2860108ae0a5424485e70c7218ec5ee836c88df195411e829308de13ae2ff84ed0912290c26486970b522f7a237c26b016608944f584a30c3613ac29e426b84d624dc135839d12690a8603d84050c36026402d8655075e0a4c23784c7043e2cd41bb84a50bfe13b424484c90ad20a8432e87f10e621d9c33a44a58caa2cd410f84a30ece320c393843113a21eb44be446f875e0a4c23783930166089425289ea88df17fc2768489099212b4257836308dd129611283af0c36128c25284eb88622a343f887ef0e361d5463244a5875e14f2251c93712f22f944c4446f8a46179c31d8bdc8543186c32a8117048a1c9c3948a1d13b619744658d5484ff0efc1a2879b0cce326a078c3450bce18e4078846f199101ee0f3807a825b180451640af81560a8203dc4050132016c13f84c7043e186c057807b1142128c44f85ff09da122422e8727025901ee0e283bf06f201ec44c85df161e28ec4e8849910c5128e10f8b970fe21cc4096c88717fa08a2057c21f0c3604b42ff84ed091202b4057845d0e4e2ff43a9445d8bea2d3a118c1b1091213b42ff804709d208c2096c21f077e195414a8b37094611744ce81c503622acc39389d115462c3c052812d14ca28b222ec41f08b9128e1df84fd06f201ec2ee89e70945117614a893d029e2f94498845d17a908c60b78147046109fe202809900b60efc32a827f015a13f41bc829b00f617742ef89e71476128c448889f1132218c112839f01560a2408b82450e4e0a864e8876b0541128e45f88b1090f2f9445c427f84fe08044438201118202be0d885f5015d09fe2d183bf090e24f44ce84e1029e0894047897f068a180413f8b430933045c51f448797ce11c610088be88bb10a43cd440583ce101430d809900b6) (q (ReplayFast.packedGroup 6 0x115c1488b370cbe10a45a64027847a01ec02d80b30042084c02f820500ee18f40038439004e193c6668bb1067a00ba051c23d00f6016c05980210426017c10284c7000e01dc31e889b01462ebc327845918c5028e28484f91ada262203bc02100f6016c1028211098e22ec03b88b88043079c03d80070172028c4c78021078609dc59380c700b5008632a80208147001c05c80eb078609dc593800701d60f0c05c85030146016c078817b02fe044c0d1cab7052d05fe6028d0682f709344bf411384ee35cc2d688ae81e3001c13b850300f6262c5b988ba81d7001c05c807b0caa08f40758bc90d2e0cf444b807b12d6001c07583b90c02140c02d8169044a17d43b38c830e4e10a4391896f168617941a58275101903ae03d805b01d625a4126896a818f09344c140b98caa016c003807b01e20f0c05c898f114a356411287670e4e274450e824d130618041a28b431212268205cc65500f603c41a880c7166a02e2063c65500b6001c03d80f10786180422b834505220abc1f580c7022622742f4834c822719540898c8713261d9c5a187268227186c2f48643044a2c8c3f140c78c36226c4c389890bd208945a18d8a8173016c05c812302f617a408984c7044a01dc6418a751292243c21680c68227080c100811282f7195464382bd12f5044e2f4822b10c902e602d8979122625344c380ab1176080426381c501722a8a078c07b0caa03c4010c9751ab20082078cd03067a25ac1128217116d03ae32a80210cb23552051c1e7000e195403d823d0b261a5c075850301460f0c60286168147028c4ba81a3112d03ae0f3865500f608f42c98697000e016c07586ff02fe131c089820f01e1044e10f8beb048a044c0bd417f84062fac1008225048a1ca44ed817b026a22f20bdc8a517ce268209ac61b161903ae051897512da25ac44b861b1a0614ec55e404b8656012c53f407b80f6001c07586870dfe016c05981e7040a08440ab84c7118203c645f841f110d03ae03d800701d6140c1e48cb281d7016c059800702ae0d4422d80eb098e087c31380f1134e247c4ac8753132a2ff42f487270e52276c402864116d21d342a083eb0e6e1d5c34d87510eee1c2439a817b03ce04d20bdc627079217fc27c8a8908b904d6450805b17fa1cac36c87290f2a1c9c50e871d022e2654416891f0c4e087c0038299133a33ac2f8822708fe197c09a803d197a026c05e8375075104d613784a1028605ec61940f181d6131c313821f00b6001c1a882990caa03c4462820f11062ff43938a1d181a079c4528d590362197c690842905fd03c60f380f08227189c3938729143a276c6068b0d132503c6313821f01e229c40d882430e52276c58683ec81e3189c003805b17fa1c9c39489d1143a276c6068b0d113a264c0d88aa3092234840528147026a25ea075c0990402016c059800702ae045c37088bd118217a429d8ce480f703c402d80b3000e055c19e807b12ea25c40d1807d83ce225a03dc07d098e001c02d80b302ae01ec19e811280f7087c07581e700f5055e0f3808081d736c4150407d80fa0266101820110c901f602d86e1040222dc1128db080f725d444b896d06d225c203bc21f02fd014e1658b0f0eb63192003c0071806014a012c5ff09f6185a003c1e7004a001c0298077067a225c1d783450ffa089402d8655084201ec43184c700fa2baa03bc0250c02001c029807700b6089432a82e100f6131c3138457052a13b4244855f094901ee17083450c0218c422b8489052901de00380530caa01dc2a9821117be2cdc01088b680ef016c0298025000e01dc112865500f60cf44b8896b036213a418c81bf0246060c143856f0ace25ba03bc6550d0e0de415b8623005f25bc5f38970800f00bc02d8053044a009403b860101660cf444b83af0132246414a800681330ebc21088631122226c1d381230c022284376831915d6241c395872f08521d143c689f915da0a1c1f580eb054901de1708438805f0264029802f004a19540ab83af123201da0abc05301e30cf46b8409980a60094017865505360b840fe402f80b600941128053013208142638ce90c0203c41d78345084227ec017893710de307403ec7270bea0f12017c3af08422fac1a28601008e00bc4c5887f074e307467b872b014a0eec21d402f875e108432a802f037e0a1c22b402f8362011c5f582490e561bf40b7802f130e244c03e40f199d201ec078833d12e103c602380a3036225b440c890b12d627f409183a706320f8c3968af71946060c130849b0e8e10d42168aad18d10266012822500a6016c10284c705c20cf4674807b12da25c440c890b00fb071431382330362011c55987270e561cb44e8871d0dfa1d1c5518aa903ea05c409b8b471b2101ee49980a312790096112805300b6009410284c700f6084c177407b813209ac03d84fd0d0a154c108821311761d9c03e8727008e010401e89d116b624bc5d1407d97d6195459a8627048a33dc393872b0e5e1c7450e86d90f1a19740628569038a02ac2d781f512f221dc18880e108d501ee04c80f100f601f449a40f192fe2f844c5407b81320a4c32a854d00f5026628e8623052619540ab82130a9a1a7432a8b350c4e03c41bb81b1022e02620abc2930caa055c2b3841f12dd0096112805300b6081401284c682ff0a745f74025804a) (ReplayFast.packedGroup 6 0x52c3a887370d42074c151412982c602cc0cf8157009a085a069c0a318f600bc01682af0d8e17ec2f5813a8147094c2f5802f18f6024c1a880b3014621c443b80d310f20e8c0d140d382c619fc1fa819f05c221fc030887b0362131c05ac53b1589028e1298c7b0146034c05a801d82c617ac0178093005a03b4489894d131633e400e8243096a1c9c394872b0e5a27444ed86fd0e8a1d1c67e806b02f61d4439e828f039a0e9409441cd926e31b41dc8bb109f22ddc05281d5028e133c33484cc8253011c274823118a20aa2076c3a3025100760b185eb12262534410898b19f2262412184df029e1c9c394872b13a2276c37e8ac719fa01ac0bd801d0392071c4e040d3929218a40d18978816b19f40b1802f012600b411e8ccd0a8a080c263862113be24dc05a867d1a1e13cc2c2870103fa1f541c285e10c6619c42658bf71386068464b820f038502d6016862113be0714410894d122617ac4ab898907a202d456383f3080606bc0d4871313a21c7c4ed872701da034c3208a0d0a32073205ac4e1029e011c2f5802d02de0d5437c86fb0dfa029c4e889d9138e1cac56389b70482175c0e3811f016a0d6c1ae82e907e6099458b8577138107f633e8d0f09e616145888700825300b40fe40a384a6058c63d802d06a219fc165812912fe06c412187270e5227444ed80a30c4207145868ac712f625f4640816c825331ec129802f01260d4405980610252131a0c3cac719822f42094c35102c602cc33f83f505c2188401c8c9b09aa112c1da85eb005a00bc11381b104861c9c394872d13a2276c3a38cfd00d605ec3218b0d182a0fac48b8c8508e60714164810d02520c4456387b3030e16040c1422786a2058c059867f07ea0b841438c9b09aa112c1da85eb005e024c016899505d62ec4261893d0cd6011c13185e3044e294c64280a5021a0e94176c91105510bae0b18511133a0ad468b83d085c319fc640816d05290b2e33f80b3033e0fd410788b88277188409d4253859631ec0f3886282770e6419d8373015607140ec85a107de1c4c38c830504a61c7c4e3875503e607d46b1813a8597083c07742bd8cfa079c0bf82bd113507f609182450e5e1e345e981a280c318dc0fe867f19360ed422583f5047208dc33580390986018215ec19f07e90ade4f08640844f18641f5841d0c86089c14fc3d50fc504ee1ec80f70a4204ec220877b062a2e7a088c2450486044414f42af805a048c4ef82450ba22c6a152c2fd08ed0a861d1898c834700b4017812307f2277c12285d10b8a187c39387290e5e27440d1878d03b21dfc2c880a908850a7e035817b0a690a764d583611319039608b809d01c909fe2878bae84df1694234856914c109ae06f809884c312542f3424d85ba0932016c21b005909360098a04805b131c01686e084930fec072423582f62702119c4f3167508ae25f84b9053e0a2a0dfc949037d089e31986350016357465a42259a92230a016c02d1a8d087e341866f0cda113c4e6402d843200b4182895d044a2534091820310e2027410f4225805e259431b8305060617ac0fe894906760e641018871013a101c54285c51859085e1bb886e837f243c40e8a0c805b00b408b8098831b333c548898082ff26040f38898805b086404c817f0e5200b40c6824a82ff101c04e85eb005e271c1b08b5d037d00b604c8219005e00b41d18399037e1ca40bf824a837f276c4f986190402231c45d88b919ce2a420bfc223005e08640f88099005a0e8c1cc817f074a101c04e85eb01ea08d40d781bf0d861b9410b87e30fba1bac3b180e501ce0cfc6a5835e842f101c2f5817b13e6191410b85cf0c3a150c17582f114ba0d7a07ac20101df230c039c1e7110d00b6203809d005a092c39489c713b615e44f9402d81de00b4203809d01ea1f8c3ee86b10dd61d8c06280e706b201cc00d82ec81eb03bc0168407013a27cc32285790ed21ac437580c501ce01cc00d82f101e903be07785cf0cc5087e1b087870865085e0bd8805141a100c2a0864483fb19fc54841bf924624ac487891f120619f4666417f906220e44108cdd02fe20720d1c9db02f6271c2f586430c8a2b7c621861d05d61a8a0bfc637152105ee2f5817a80d7100c035417b8c3e0f6a089c3f3189d03c600680050f9d028e46b820310ed01ee0eb81d902aa054c58b402f804200ba02dc3930766200c0558980805f300c003c021000e016c4d580a306a201ec4c680f104ee08942fa824d0ece320c4c08bdb0e4e1ca421483ad071e27444ed872307d6267c0178645153e17742998ac71786228a078c021132e00844d585e900f636244c6407b8146008400383bd00f609dc0758ab11185031e07583bd065613fc6b98a9d018e151c09740eb877a1794245812f1361031e1c781a28173141c659407b804226ac4cb85e9000e028c1de83510c36016c461822500f6228c1078881022e3394122853319f61c9c195850d037a28742d985690caa197433085ef0be217cc6008429133e2f6c5b140a3804225cc4d5805b044a36c463d407b80b60084059823d111d014e055839d0862014a03bc3c300bf140c659402f824608941228c830e4e1ca421489d113b60e2c54f89c8804f13e4148827e8043079c003807707721804010807b00b6195410284c7043e189c05187670e4e274450e8027068a))) (q (q (ReplayFast.packedGroup 6 0x6c051802f01e603544af801d17d103565d881e701a903ce1b9803d009200bc00d80930146045c01680b30cfa13cc2c28ccd03ce0af43ea893703fa322c31986d917ee1cac4a78c968177045c4c188e3159a091203dc62912f203144c7405b94560e8201ec05b009200bc00d80930146045c0168351007a262403d83a307f619dc5a8842900c100f602d80490146045c01680e5007a0e8c44d898b19f2137c0a782410f561c9c05d89d10b6d00f6072805b009200bc00d80930146045c0168351007a19dc5a884290d7a0fec030403d805a045c04e801f011a2584493898f134e137c0d8814f07f604941eb825f0f561c54393803d0baa071c4ec8b3881ab24dc44d8daf1315034e0168117013a151400f808d01a6263c5d589a680c328bc122405b8092018400d80a303ce016c00d80490c52028c10880c51171016e03d809d005a016c0768983114a02ac47187110b6d016e314898f00b625e2030c0e5003619f466682950092028c03080d5042222c445d88bd17e2221a06ac02f161219f466685450126027406f835109fa07fc2a98151096612b43b48a7d0bca1ac421180f308a20c92030c0e50092006c33e8ccd0a8a028c04e8117005a01ec069806101aa007c07fccc51149035604e8913129a20844c789871136101c13188e50ed20d62069c93701da250203dc98901da2682030c01b09fa039433e8ccd052a01242a280a300f6006c27e80490cfa33342a2802f0126028c04e8117005a17e40768061114a0e54531804709c2053c36a87ab13a227640d38b6f136d01ee04e898f1136101c64586d71176271c56c8b7280c300b4228834b00c20e442e1823080c311441a5825307222f8c052813c809300bc00d80930146045c01680b30cfe01241c983a5073203540308525126a112c1fa8179098625043358619044d018600d802f012601241c980d507320e940518117047a02cc0cb818f01fe018458480d280c3028c08b8049073202cc00d802f01260e940cb839301aa063c07f802d06a205ac030807a831f19fc2878d2b031d065e33f819f16fa063e1fa893482531b5c4e38075813a17ac470404980ea012400d867f005e024c0518351016604a40f3852502da05e40c780c58bf603120c7c81d1292243c4bf8935113225ec2f681f882f319fc22583f51936130c694412980ea00bc0248b090036024c0518117047a02cc06988ef03ce031407fc02d103a243c4bf897d113206c412087270e5627444ec86fd025103160628205004503960f3801a81a719fc22583b507ea326c5498d29052a069415a8479040a03fa03ac0490036028c11e813b0cfe00bc584819711de024c5be845b040a131c03a80c5805a0714055880280eb02cc03a82bc8093006c051809d022e00b402481e7011a03140b589a709a206c40c78940818b00b40518117013a007a046c01f1149012633f845b005e024c11e80b30276067c5be81e707ea034c2f584070092016c04e802d12fa24d464586d50dae27444e38b13158d01d6016897d126a07146458711158d0126059805b0579007e2038245044e0b8c394401b8036028c491895d1062027408b802d005e091439387290e561cbc37489c70db21e340bc89a501ca19ec150898d01e6031450f83ff07f6238c03a8249011a03ec0738aed06b20f64221801f009105e633c8683053905460ff855309660fac56c413d8ec203ca024c77d0ef61dfc39c86b50d4232dc39b86c304e201240bc8151028604f200dc0a30036300c4c6809d005a0a743948c1c8037028c00d8c0301cb045c016895d124626ac2038245044e1c9c39485d10b8a187430f862113a21ba44ed81d901ca01ac05480a7191a035a0cbca930896181469481a518ba2ca40fb81fb01fe08ec0cb8107052a0e441a5824c83f707dc302844b18ba2a4c1b98239116a103c1a581fb07d107de2ac8da08037028c016802f0166269400d8b0903ee26041028399015617ec26381c5100507de302844b165231746d3840f03460a540fb418f84822b34645401b816608f400d81ee810b330425f401b9356028c08b802d003601ee2638621044d01be194858509ee325c33885af010a0a9200dc9a51066116c051802f06a202cc31b801b07260e941cc893f130206341958197184e068c2868895010a01fc33985b90582234425482850012063a00dc01b1302016e19d80ab0cc5006e31b8163080e17ac4d2892312ba20cc418809d022e00b41b98a910b162ca444a8569133e01bc2fc805b0cc60d6c054875f0ed227444ec87310d621bac12080c501ce1c2c00d815500f6171c1158cb70e75016e4cf85f90896181401683390bae094c4018295014a016c5294253805a0ce42eb83910463029440142279b52091210bc58318ba2b8433641f78696114420541cd8bf602ba07fc0ff0475028e60980a283471a0c4f841978d060cac2258c2882b319f468784f30b0a13342658385175904ee33f819f009a142c2c28233032e29e462a89bd0bc2056444a81338a5e08ea076c2af01d904a60d8802d005e053c26f8ac70b6e26dc3d581c9038e02a42b585710082332a051c0a31815034e45280b303ee067c0ab804d02662502051c2530bd631ec01680a306e60e64069886b0fee21c405582af10f204a443f8b2d0e4e1ca439589d113b61b6458781d519fa01ac0bd81c9038e) (ReplayFast.packedGroup 6 0x2340908463147a03ca057c39f022e02ac2fd80af0daa1c9c05f80c304820254021864b036d0356133803f05d9020e4d580ef114600ec4cb85e900de022407f80ef1146006c4b981bd0112037c11e80b301060cac1de8b6516ce04bc14b804a810703bc45181bd0112045c4c08833047a24fc1498083024e267c2c289bd01a9049e1cf80ab0bf60a2426c80e5011e1b540a38d9f0185020e1cf80ef1146022408b8593015617ec491883109aa13dc169808f051205540a980e50daa02fc061809b012a010c10086a1098e1c3c0db8d208077006c4b98083024a101401d406f914601bc07741258bc218d43198d49018f2f74258406f9356006c03789a5018e265c67d85e90112045c09280ff81fe2632092c605003601242258c1101a5031e00d89730112045c063898d022224fc1d680b88223100408b83a715da1e443988c1d01d7086c3a440c78c0a0dcc00d89730092031c2258c11048a1c9c39489d113b603ac14a84f10912348c670808481d7141c0758a6880df25cc037898d0112020c4cb85e901ff1d2407dc21b1656277460e40f38bf21004324864519520c6c3eb87e313b21cc43868ac30e15020e0de85c90aae140425985b117122a6c2dc82770b0e05840418332819714ec3ec4087810e04c2037c37312e6031c065806f052903b618c83a716d63292072c0ab0ed607341bf8429182103660498d07075e350c6878295062d03562c2860314f22cec26688950bc21ae4099406f8b0a180c419844b0faa317403787068197181422581a318ba04ba063c97313022f6c1d58732811b17e400d898d0092195466781171246257441882190442088c0c6839f0512023c0e78153011a010c06186d50ed62f2c69a837e811b1b0c352877f0d4202541a185d9171a187c220408588a6034a03fc5e119a900ee00d8973018e24fc2808169025e012441980e5133e00ec2ee85df0c0a29b4257898117ba0e7c144844707d2032c03f84c70436071431081f51a222c3a03fc44701b201fc4de88950ce101fe0dd85f90ad2161c2d5806d08ee01fc0ba8147011a0df42eb85d3010a076a046c5f90eea1dc438d86ef03b6175425f403b803625cc06380e5133e14040b4808d01aa086401d40e58b362ca4149403b927e006c0248973096a0a540518981073e0a240e686d50e4e030c120803b034e05d435c816081ab2a6c2468555152e179a069c2450e4e1ca44e889db19c21fb432040c58caa024c33e850b0c2d02ee32a809303ce22641d7834508b20db42098d1881470eac657408d906619b4486821f0b060704692833080d7006c4b9898d0436071420c82450e4e2744587898117b6072a024c973014a02ac4c08bdb07562952016c55b17521524460401f998221ca00dc02f003601ec00d802f003e03b44c8401f803600bc00f8985073226b401689af04260314442402d803600bc02489a90146229c00f89851256259401685eb165a1c9c394872b13b61b6437e817b00d633f439b87570e7627441cc802d0156073404685b70519028e00d802f1609007e1b9845b003600bc02489a9135a24ac4b2802d0146257c2f581e7114e2cb439387290e5627444ec89db0db21bf40358cfd02f61cdc3ab873b011a250c14580bb09de266c36f84e5161a173400f40bb93462cdc26f814f024d02360d8802f1256259441c84e9008e04dc046816e8147006c0178049135226b40498c9b09aa079c45380a30bd617b44d7899b04262b5c4428daf1285028e017801b009226b404980a312862b5c292899b13462cdc23f88c71882007e00d802f135224ac4b28839005a2cb429d801f0e52007424f849d1252276c053826919fa08d2051c01b005e26a40d8892b12ca20e401680471b5e221410989af165a1ca439589db0db21bf40358cfd02f605bc09b87370eae02360a581d303250126017801b135a00bc00d8049132203b403dcae7135d0126017801b01260d445be868d0536250c0f388a7009226140558be5134605b44cd85bd16290126017809316fa250c02383a5033e1a34495883b12ca20e401683b506420de468784d51336268c13188e5029e1d2c3ce87a9118e0ab45718873062214cc2b485b5034e06e41aa844d19ad00f63a082a8803f00b43ce87970e621f74088401d8e4e1ca44e889db03b21744586401b80920074314801b0146027408b802d007a007c03d80bb03ce0fec04e8117005a00bc062881d1292243c4bf8899024a06c4122806104be1c9c394872b01f6274437489c70db2092415183d904a2110c5f1877b0b760c8a01ec049003a18a401e802f0036028c04e8117005a0d4411e80b30cfa343c0f383cf009a0a1c1598b67034e09043938729011a0d840698b090d5e14bc0cd82050475034e0e68982811b07344bc405b8cee13cc68781590b0a07f40b987d5138a325c247824c803b00f4024801b0146027408b802d005e00741d180d5003e039402d83b9176213e433b8a670702023405281b104bd016e1fd83a3022e00b4069805b0d6624f4448892f024a091439387290e5627444e386d917c60a8c128405b87f6045c016805b11422fc44ca848909da157c46040d5803a00f4017801b0126028c016823d0cfa13cc68781590b0a33340f387d503fa013430c862b0c6e18cc1c289df128203fc61786710b92325c0d089c3038500761b9803d0092)) (q (ReplayFast.packedGroup 6 0x10345ee8d370916149c256402b8012079c44581e9108a01dc52188eb11f20a545f288f30c02023c1bc8459068a11144808b8b082a31dc5db818b119100260048027977223fa004c1e903ce009c1a288f301022e2c409833911ee116c31e85e90a7600ac12e837107d601c44b380090dfe23e423f80d7119218840e286c50c8d01c647b853b0bd207a442280ab020d00ae0f481e7004e0d14479808100560fac1b8807500e1020644588450d1a020468788eb17ca23e203ac1e9108a02ac47b8b8b01ee1f5c09a40718c7a009c1a483470bc6177c2f281e708b62024480896700121bfc1398279176e0964455817d02821ae40af402b83d22114013834511e602ac1a385df03ce222c47b845b00562df45c5807512ce1bfc0388bb7082a194203ac8f70a7617a4083402b91ee17a431e81e9108a009c1a288f30156079c44588eb17ca23e40568b8b0a76041c004c027068a23cc0f3888b03d221144758be511f202b41cf8047052602ac4098349068e178c2ef833908b6202448089670012096403a8bb700560cbc1b8810d05e6030c23986d50852286203ac5890de61d3c33581a1027e042c11d886d04021592004c009017e2edc20a827c804f079c44588f701d2116c0f4836b06da28dc1f5840d082a097447f8bb700ea02b45c58111004e23ac56d831700320a1c090890112ce00ea090c1e9108a079c445804711ee14ec2f488ed11ce186c31f87d70fba27443a282a7063a22ac5d182011191044651b88ff11ee079c1b583eb06da09742068415176e01d40568b8b0a7617a422d81e9108a23cc05581110dfe041c4b3411183d2211447980ab11ee14ec24785e906d60fac0f38adb0526002464e8611017e2404083c61b0c7e1f5c07bc9d11546039e46480d7840222aa05fc6f30d961d3a03ac8f7111607a442288f900e223ec040819f11d60c5c075407191f2053c23f884f0bd203a422d81e9108a164c29d89b9093a240404989670f2618cc01d89d113b223cc25c80ab0ad2308c2db40518c3a14e431f400182320e8c203809d0bd623b447381070f0e11ac4f680750ed21d8c37587dd0492039c4fb817b0c8603dc03882e70c3a1d5c35d86e701ae00040284075813a0e8c20383590bd6041c5f1807511fa04641d1878713da10a420386d7013a044405280be822323cc3008339074611ac1c5839107722fcc475831904c623ec47b810f8b9222aa083c5eb138e276c5c240ed83d22142054c12301d9029e26f87270e5627444ec86fd0b6e075c2e389b5136e02a405381c70ad6332a07fcbe512d103f60e287210e36075c0f981471aed03d604e88e281e700bc4bb801b10c103be1e383af108a03ae5f288f281d3139c26d84e511d623e452086fe81cb180c4a540e1875e0a4a06ac3af19b102f60178bb5118502be10d87ac814718cc669408788aa0f9c16d826080db2dd41b54049860e324c2bf403b8756112c1a28a530c0a27ec0518a3b009200ec6648633152219ac4e18107034a01b201dc3ab08960d14529803b08e603f404340498896181431b8a910cd6179c11b852b098a163201fc0ef0422000e01f80ef045200fc07a84c70436000c44c81c5161e274424c400380920d1400183af007e229407a84c70c4202cc10d80af113a02ec4508b0d0fc61cc4575824510c6048c51d889a8177195433e80d8815f03d4263803f043607140248003075e0dcc4528621111a224c05980891142023c44d8123048a1c9c39480bb13a21c744ed886303e607d4045c0d10115023e33f83f51902290c14a408b8802232c32281d70a7e14dc08740898caa19f46a140858e561d14155406b86da34f41b5404f8a9e2c7a025c40115d900961d7827f004a26cc14a8505062d012600d8897007f079c001401d8a7625b2001c003042203ba001c0ef080a007445180ef00d626ac11e82450e4e1ca44e8871d0dd2276c01f898d0d3206f40248923106208042638621038a07d40f9808b041e220420088cb013619140eb851b0272064400140499b0a131c31081c503e605dc10788810802039c322804f0a66061201fc01b048a1cac36c872913b61c9c38e89d10caa116c0248ccf009600fc4c08b0f00df07143a4403f86e608042638621038a00fc0fa81d9017a03842dd8642807f07540a38923106218840e28b0d03ea07cc0ec80cf027206442dd85f919fa0c2401f800280d703ac077403b87562e0a00ec0ef0422228c077806f007626ac4d28981015617ec491895d106201ac2ee820f1102045c07582450e521cac00e89db0db228244cb8b0f010a170c0e481c70a7e14dc691874d0a0e270449f809b073e02fa035c01b12e626ac4d28981015617ec044811700d603ac1228727003a27444cb808504ee141c5af406b8112045c4d28981135624fc149811100d502362f48ac480d7006c4b989ab134a02ac025806b133e02344cb8cfb040217a46a380d2811b04942788489099216243ff808394062f72035c39f015617ec491895d10621374144808f01ca05540a986d50e4e02fc06182450136025402180e8809722046c2806b098d00ee45180ef0b2601bc4c089ab003625cc11e80b30076265c2f480830bb6180c107899f052e2204046893f01fe06f419583bd00962d94097408d822e11fc2f480ab0bf6248c4ae8831073e0a2426c808f02aa054c06a80af0446) (ReplayFast.packedGroup 6 0xee238899f03d2237409289a10c42045447c8121005e268c4cf821b038a216407788bf0116262433f83bf007625f458780ab0e261c644e8871f159e1c9c0f98b2d02ee267405f893b128e011c061810d022e32fc197887d0f8e10642c1854b00d900ee33f80bb0075022e45f811511f2216401789a3133e03bc46e812513421884090821b038a255448d87670e4e1ca44e8871d13b6233c0f981f512fa02ec4ce820f011621f2092c211117d04864b7899f022a23e400d8704822b078c4cf4111822a3252087c0cd03e9041e29d8b2e81ef1e5c07440ef807e2162074c5e90a76138c24e40e78c06028a06ec289030d02fe2fe8d06815b09e41398bba81032c24056867b082e0ef41b585df06e209cc04089bf0a4619ac227866d0a52082c10283bd082e0dc413c836b06922a2411d8067034205043fc40ad961202b43bc89be815b0ef420b8371161209cc60d80818d9a0dac2ef824c80f3006c059803f12ee26144d68025114d01160228071836605ba01ec22f078900ae2b0854f176d002600488fb03ce222c0f4884500e223ac05f802b11e2023c479807917ca240447c80ad01ee23d2015c1e9108a079c445803d017e23dc2f681e7111607a4422807111d60e9402388fb033e020447c884f0056053c5f2860b0c2a23cc123890101ae22ac10788c910d20714117809d18b6189c08d80a506720e32040c8fb03ce222c0f4884500e223ac05f88f704c60e9440388ed11ce13cc09d8c9b120223cc040809d013e025c4348c1711fe048430d80ab067617b40e2822f15460fbc2d087130902120c21b89c71382100c1ab40bf83ce222c47d84fd0056043c47c407991d6222c479829317ca03a2038c8fb0a1202fc1e188f1079200f647a88ab007a01c401e88fb09fa23dc5f88078807b23ec4758509005623e401e85c911ed00f647d88eb0a1200f44e380bf077223cc19d85ed17c601e6107886880d30714116806880e307a4422807111ee2fc45574071805623e408788fa807b00ac47c85ff02c602fc1c9800911f61c4c3b686d70e861fa403889011a5e00f447983b911d6011c57f886900f2178430c8203119212441178b1880f321a401588f9017e01e42b48c1711fe186c32e822f024101e61dc88eb0bfe01e426681470922039a03cc393050e0e0c49080dd11ed01c601588f90eda1bec1a885ff02c602fc00488fb0b0a013414387b911e60ee41c288eb008e19ac05f83b911d600ac47c88fb0b0a058c00485e10c6618d40728bb7028e325c0d3831f11ee139c0b7403d81562d2c3f3828708621c04480402b817e07a4422803d11d62f9447983b511ea03bc478839300f2271c01585ed0bd623fc60b83fb013a01c203cc1e9108a23ac47886d715fe2aba015c0bf03d2211401e88eb17ca23cc1da88f501de23c41c989c70056305c1fd809d17e201c61ac825d00e100ae4ed89c711ea211447888ff07f2190c2e7862117c600ac464403d807a00240a784b5109e07a442280bf072623ec1e183c9077223c447a88f301560cec08880f510d2084c47f85eb00f20fe44808093024a1c4c38c871b138e1d541ab87e704ba10a433587a9020e23dc5b988aa824b076c0e281218406232207ac33b015603d436a86d713a2271c0ed85c317c5044625a88fb022223fc3158c2b0c5e2b24193819c822318642f0833b0bd601e448086350c6e2edc4648275038a23dc6ca81da807b00240a781e9108a02fc47d803d0c5a18cc31c85270a5a23fc48088c90b6208bc24881a70e2e282435687eb021223ac1e483b911ea33d4479410989c2345201ec00903d2211405f88fb007a15243298213021223ac0778be517f62a82084c3c307922a8201ec1e9108a02fc47f803d0c1a042201ec0bf11f60ed41d788f511e205a447b803d155d042616d800911f623cc5f288eb07860f2447888f500f2085c48040bf83d202fa083c5690b0a21cc47c40bf801223ec422810711d6343c05f410791f6055c422800911f623d466689b311e603de5f080e681d3013447c40bf8c2e23e430088f317ca01d2047c317075e343c14a408183d221141d282630bda0cec0558c99008e01d60f3888a80e323ec47b8a9509fa12ca01ec1e9108a002447d81e711162fc4475803d199a23ca01ec12901e900265248a1503d22114455800911e2083c000c00110d1002652088fb0cfa07a44228d2f1156288450a820111922f840e2822f11e6115c0f38287111600f41438345075e002456d88f70522061c47c403d868a0ebc117880900120db447b825d04f223ac1e283a7008e139c01e402b840621a2004c1e711160024015861111fe2924038836b0c9a2c7c208400983ce222c00481e9108a01dc52188eb052a23e45f288f30c02115c1a289f900d70db42288d188057079c445860900562404510800911ea07a4422807106d60db41f5825d04ee23ac023831909d20e9c15687450f122b4408c886919be01aa038c00911ea07a442285e5068e0d14479839d0c2232cc25784ad11d609745ee85330a9e011c18c84e918422f3a015c63d0012195434b84fd03ce222c0158cb1001207a4422827717ba23ac1a3836b07c201c42448a0280e323e408480ea805713f40b4400983d221140f3888b001200ac304861100e217941a3834511e632cc25784ad11d60a4c5ee852317ca2cf2038c36b06da)))) (q (q (ReplayFast.packedGroup 6 0x36c14185e90a7633c41f58ca70ad205a40b5860f149900d64198039006a0ebc09640c9801e0014006805d0fa620cc01c803507260e6c09687c8808b003c002800d00ba1f4c18c878f02b2049c4198039006a00bc0d880930066092c395872d0dfa1d1c63785a70a2e14ec06d814f0212316402287cf01920f1c1cd8a2d0f910326019824b0e5e1e340078005001a01743e988330072202c014811507fa2224214879b08561f22019c00f000a003402e87d3106600cc01a810d02461f3c1e380c8824f0034002800f026e05443e7408182ae1f2a02ec833001e00140068131027e0172033cbe50f91017641981e3000a003c006878f024e1dcc033805d002d019e195813a80bb0014007800d10661f2c01787a50cfe024c3c781270ee62b543de806700ca017409487d10102292c00d8138825306c4007800d000a14ec2f48ac50e921e02093c00f001a00143e5802f0f4a04a43e48833024e036c0e6cbe5027307a43e74127801e003400287cb041a005c0d8829900a6017419a802f0f4a04a43e488330cfe019c0328039006e04e40e682dd088e11cc23c83eb081a049c0868a4b0fa217b410a420d801e003400287cb005e1e9409487c9106604e40d140db904e00ee06d803a810f12d404340e781ce00ea051c0a300750396072803a80b7016c01d4209896a128a0ffc4b506ed07f6119803a83f7117401d41f99a1e00ea0fbca59007507666c1803a83ab35ec01d41d3896a34ca0e7caf900750736379803a839712d442741c98ffe00ea0e3c4b519d5070e496803a8383172401d41bd8e0200ea0ddc58f007506de37f803a836714bc01d404d809a00ea0d1cc1f007506862cd803a833f327401d419d97be00ea0cdc86d0075065e482803a83272ec401d4191956e00ea0c7ca4300750636148803a831712d4288418589da00ea0c0c603007505ee303803a82f317fc01d417589e200ea0b9c4f9007505be27a803a82db12d42c6416b89a600ea0b4c4cd00750586267803a82bf132401d414b8b0a00ea0a0c48f007504ce244803a825f12d414a40f589e600ea078c4b50a25014e0298833001e0014006812f07960efc07887db01ea05b43fe40f5801e014c41983cb01e2003400283bf0fb6006c40483b5103e0cec055839301ea2044023818b104e098c2f68c99013a04ca09bc00f001a00143ed801b028104be0078005001a055c3e58137025e0bec17e837081eb014c09782f705f620cc01c803307920ae2029c12f05ee0bec41980390066003c002800d0fa60584029881105720aec1e183b90a1e13e43ed881f0ffa05ac01d88ef029e03d4099c2090f7d014e0b0800f000a00343e9812f05f60bf4419806700ca01740b98a4b01aa207c029882f027a05ec099413d801e001400687cb02ea06c4023815902d104ce0078005001a1f4c029882f06320584419805d00ce01940b98a4b025e0bf417d80d5103e02ac1d38533007200dc0a588270aca138c099882b0bfe04f43fe804702be1b6c3a3859d0ad2133426985e5193d04ce09988328297036c01d8be502dd036e4198039006e17fc69d405390660174033806502e6292c09782fd05f6035440f85fb02c202cc0078005001a1f4c16882cf007200dc09f85550aba1ff40a58181105617fc02684f31076133c017805317c21784404821901b626ea0b9c12f02e605e4417417382c2003c002800d0fa604bc0c68185104e006c404846102e5063609785611001062e14c88330072058c5f28d7b1055061641b817b8ac620020bcc55d100105d60078005001a00bc01f87a482a720cc02e80390066003c002800d066e0f0c0a94173827a1ff2097c12f02df1ff4419800f000a003409e87cb005e1e940f6803f01e105b600d81df101104de3ed8833003604da097c157025e05ae419800f001a00143e581371066019c032805d007200cc00d8a4b04e60f0c15c82f506e104be007800d000a055c3e5812f105e06c440884e902c2011c0b5805d00ce019400d8a4b1066003c002800d077e0ebc3e98169103d05ae419805d00ce0194007800d000a055c3e581610036292c4088047025e20bc274802f01261e940d88039006a28b440f8be501560e7c4158169104619fc20a8d0b148629ec41388370bd214ec56289bb0c6e05ac196810d065d05ae2fd8833005e024c0078005001a1e9410c8c110cda10a42b484c10b3e179c6bc87b682d30e7c0558833005e024c0078005001a1e94033806500ba0c6409180c3065a1b6c36c821904361d1c3c489bb0c6e09ba0b0c1371065057e0078005001a030c08c820d0f7d056626a8833007200dc27084e71056209c2ff8b608283055c404412f9066050441d802f025d05060a0815783c620ca0a0c8330cfa17f40078005001a1f2c0a088111a0e0c9c09d81538fb60f3400d80f08283003c00680050f9600e4419813f009a00ec3fe867d0caa019c032805d028205460f4883282970a644198039001e03c418b8be5103d05060788be50036207c06c8a4a827f079c419413d83d620ca09dc833007200cc28482be827320cc5f2813783d21fd2099cbe503d61ff2098c3bf0fb60f2c078801b025f078c4044129906600e401a8c38824f103c20d82dc824b13a405489d507ad048642d8d01114104566988aec81df0fe4539404b823a012a045c6890cee1b4a036c1b107ad) (q (ReplayFast.packedGroup 6 0x1c4978227058e0b14161805900ae015402380b109ce13a461f895903c6022411a40b1800e24bc4ae812d060a02c4091821e801b001c497895d025a0b1c16282c300b2015c02a81e9109a0e9c2fd81bf03ce224c02385f512ca02ec0f1895911da13a40d88c7e800f25746dd8007001a252405bc12d073a2574182830303c623b409180ab0d562f4a006c007016625740f38893001a042405b895082130d144ae8277002d02de4ae822712c20c14183830309b62f4408487a312b21fac05d8126801b25741e1860103ce0d140c6800d08b202dc0a08b59026d001e4ae83c3025a089c4b082c7058a0b0c02c805700aa079c44985fb037e085c476800712ca02fc4ac81b1146221c422c84130bf205cc0cb412d825a089c4ae8153027608d2096c22712c20c1c180822b12a2257409f822f046213544ac853b0b3a1edc3dd89d90e8a07a40f3884d112621cc0db892f008e04b2118c1f903ce224c28481e9125e21340478be5129108be4ae8227045e26ca115c2310456256211ac8ed000e2592118c95d027e08c2119c34703d707ac1b54231844e25746a1822f800e087a115c95d04560c1c181813f03ce063c2fc8893029e12f44ec87b7182a06c410f422b8456254427184d712ba06dc497422b845e137c115422f832224bc274822b8456224a084c22712c20c1c18183010a760422115c1e712b908a60f38892844f0844459422391da006c426405b8cee079c0c0862b00b603d414981bc843f078c4764197831a0d140cb800506d9085e0f1895c842b0664335400d82e6003208dc5f9023503e62fb80f880a317a4028421388b61a5a106c45b0849082e22d86988413116c22a406588f201920fec47700c907ee239806483db11ec032412b825601920f5c40d00c9077e1d58064839f0edc03241cd88da01920dcc44f00c9067e22380648333112c0324183865201920b8c41500c905a6341806482c31a4c032415d8d1a01920acc3c100c9055e20b806482a71a440324151876a019209fc3bf00c904f63438064827719fc0324139877a019209bc0150026002c392413182f606340b0412d86060c0415582a707260e7c12e8b27129104a61e48064824f196c4b2410988fe1e7a070c8c3118222dc45880bf8cfa02fa06dc1b701c2185a05bc3af02e606345ab8a88815b0c4c1fe846a811708bc0fd4087864e073a008c53303390036300818d033e004400640838eca17344e580e880cb01944c6406b8302052c3364065810e01944b5801b0105019605680b700d602cc32a81e311ea029c44d808b00ca04bc18b8208811701ac4c381e311ea029c045889a819306c429d85e9142e32a4394872b08121e544ed86fd093a205c0b88cd0816f01ac4c380b703ce226c0f188f5005e2644064808b9176022c29d88f50bd206c406d40c9931635040fc40b7819202dc0ef88f48193032445d806b130e0f0c30a83af0526022c2f481e30c2623d40178991037a262c29d80db958a1d22064c615075e0f0c14981e30c2623d40178cf9037a2642035c06b019205e41d783c3052604cc0c2815f03c623d4017819d06c62644291807f0bcd032603583c3075e079c104889a816f00bc053899080d701ac056c991005e020e0f188f480d701ac0c7813301060644149834506da09ec46880e717ed020e09981850bfa057c0cb8665010612ba035c1e311ea029c44d806b00ee0822035c0ad025e01aa056c345145101ae1a285fd00d61e6a045c08b1175029e0b1803e811708444c7408783d22152040c1330302179a033c14b0cd50196049899113163504683405d95a20f7c565405382c607ac0f688fb10b600bc01f89a8800b0014056403d800a00f201dc00504a900e60028258806f00144244035800a06e2019c19902b900a60998185095d007600e8970802f0f0c1b6400f800a0b3416b82d90e0e001401787a504b609640078af10fa1003e002801b0fb6096412a800f07260db2007c00504ae0964059801b0fb61f34017809300521f24055863d0f4a000c0b1825b00660efc1e187d30ee6048c023800f17ca030c00b819f030a1b6c0d884e906321ef43a38d048067001412c801b0fb609541b64029875e0032007c0050166096c12b80bb00ce07f2006c0b70719001609f8005001e0034014802f010100a6419800f000a003401d800d001e001401b8773024e20cc3d28039012606dc03b803500ba01940148c1108aa0f940434029801a003c00280370ee6049c41987a5007202fc00b805d0fa61e3c0d88033036e053c01a87c902a21f3c1ce80ab0bf6202c01489fd065a01040534045838a086c38a4039800a003c0068833006e1dcc02e87a50d0219f43e5861102a500de006800f000a20cc01b802f007500de006800f000a00dc00b8127006a1f243c7883300721e940e6804c806f0014007800d106600dc3e880450077078c3e54037801e0034002803704161f2a01bc00f000a003402e87d3063200dc09380c90f1e0564419802f036200cc3d28093161232942b48c6f03061f04608878d11a500de007800d000a049c01a87c90bf601743e98833007600dc3e88689011604f43e7403b9066003c002800d002e28cc33e802f0f4900de09380c9000a003c006878f02b20a6401a87c9106601743e98053007200dc18c80450f961a043d285f50c361e9c21881790076) (ReplayFast.packedGroup 6 0x52204cc1ad01321c9a0aac401023a32a209bc29f0c8904960a781dd00c503861a280e08217077c4fc405988fe00c45c884b7032a297c2bf80490f5e10bc02c40e183be00f206dc34503be0daa04cc9d913a226d40aa82210b8d01ce335866d02160822035c19f06e1016e246814680ab05a4035402d918607ec016805b118a01cc0b788c101321a0445581ed110e036c4328055117a31d410184c680ab07ec0598073118602643408055116e036c43288ab03da221c0b788c1026e00b403b88b109d2080c454811f0436067429989ee81b707ec03988c301321a0445581ed110e02cc02a88b702de2304016812300b623142008a170e521cbc4ed878d0c8a2b4429d88b100ee22f204cc8c300e605bc02d802d03c6084a047c13302be06ec291819c80e707ec059807302ae0152039c8c300e622dc0fd808f1172230c04c88c102c6055c455802f118e024c0708be50179023e4618099118207ec0598601199a0ebc51c808e8133230c5c9802d03f6230c017801b03da231c04988b7110e06c404c8047074e13a406d88bd024a13a40d88b49015214cc2f086330c6a031a092c1fb03da221c016812302b5036e0fd81ed110e13a40d8802d0246016c462853b03262d2204cc1fb03da221c461801b116e00b4091805b118a164c45688b100ee06dc45e81c708fe31d40038099098d02f607a80db0379016e0ab88ab03f607b4443863d017a00bc58488c30126231c01681d91162081402d88c118420492102c1fb02ae22ac0f6888703b222c427080470c7a1b8445480b300aa22dc01780bd11862f9457d88b90362036446041d98c7a1b8445481fb02ae22ac0f68887005e231c0598055116e00b409180bd11860a640db80e1184201120abc1e3118504b60b1837305322f940c7813f03b100b646181e303f602cc46188ab00aa00bc0f688b7118e024c443813f027626cc01688c101c203d4284821e805b088c01688c50bd2230c455802f118e04ec0fd80b300aa22dc09f89b309aa024c0f68887184214ec0ab88b9158a06641a284c7071618dc052812d0131055e01688c5044614ec45581fb03da221c61085e9118600bc463813b0166015445b813f136613540498ac50156131c31b812d04062192096c117142e034c396821917ad00b646188ab005e07ec0598055116e231c09d813f03da221c5848157025a081460988a908b2296c45c802d18423482111c8c3115600bc463813b03f602cc02a88b7027e024c0f68887117a01dc0c788b1043f04bc24380cf868a03fa031c14f0a76139430d8063137227643d183eb0f6e1fac06741fb861e230a05ec8c3118a02f4527416f82de230a0f6c02f014e231a0ebc12903ed05be33e868f118e00bc455416b9826220a072c0e5029605bc149816a83ab016411f41c388fe13645bc401f83be0d14302801e80730d2401c419f869209e401c4101827e26bc5848157027a04041b5865305ee231c1a3855083270e9c02381b109c6056e3e18731180e27f2080c13f02ae0dac0f681fb068e0d1408040a1814209b40ad8928831b05145de407183d2218408b8c468083010403841498a1226ca0a3c50714d104c610d81c513a504b60ab865281ff06640a8838681db160c62e81b9006903460cc8388819f15bc604859d08520c440fd40b1842e04a40ea4085833e019a00cc019116d007606780d1025900664b980190a66080446a801d03c623c401789770422079c4ba88970c42071410d80b1038203d40fc814b009a07a44b683930b5e0a1c10b82b310a20c44499876709ce011c04240b183ce225c07681e311e22b1c4e88727005e024c4bb876701fe185c044896d1a0602c208fc1c50436032200ec0190a6608444ba820111aa00740f188f1033a25c40e2821b03ce225c064cb0b165902c630a850901ea24cc097811b17ca0ce44b4801f83320e1a00cc973003225dc01780c8803325cc0648973042225d400f897100fa25cc10088d5036200646818ac4803f080446a821b038a007c4b9821112ea18842fe81e7112e02c43208d03038228e40f48ac710a2274407f87270ecd02c63eb87e313a21cc4563824301ea052c0a4401f973625cc00f855712e201f400cc0ed040223540e2890b03c623c408f81b104362cb456287270b7627440588ac703ae2c3c00c8133030a051c4b481310385007e0c98d0304022354310801f12e219043f1873112e6086c596807c803f087c10088d5031a225c0e28d0312da25cc0f188f1005e086c4bb80930c6a088c0cf80670cd62b1c2b4801e844725cc0f188f10436188415b812301d906360f3897282f705ec0c68b58806b00d42da419391e2078c4b9411f823e080446a411f805e25dc4b980a7112e06bc08f821b008a2c740e0818f005225a44b8825d032605441f1893281ff04a40a880ff1265087e2ae854b1019085e09481510525019e0c08066804307bc010888a837f1cbc214878d08cd05360a6842a826f00bc0d8803f118d03260f188f0800f001c0644069800e01a2096c0071381049e003870a8213001c3ae40b7800e2392058c00718750166003873680af001c58b40559082006c455400d8c0a06640e78386800f2574003894503c607a41114007801a001c4a48055016e213202ac1e912b9001e003892f12ba04b402a83a71b7501564ae81e912ba2134114895d075e))) (q (q (ReplayFast.packedGroup 6 0x9c478802b00c223fc0f3888b02de0fac01a85eb0012054409488f311d6020c096817a806b078c480800903ce222c0b78063006a05ea031c5eb001204940fb88eb074a027a013c1e3004e078c09f8d2f03ce222c0b78009120200ac045817b00c604d40db87d713a2055426380e1038a019c58788f2811f05c45db408b83c6079c4458009006b063c63b8164805705940f38153011e24040ae818d111631dc309861102f204f40a9808f11fe240430d816f03d205740c6802b02f614ec2f48b0d150e1f5c0d684290116029405585e5071623ca015c1791202186c099819d011614cc01587d70c8219142f583eb14b600d2047c15d02a6063409e802f00e226bc58288a70c4206c408f8a770e52276c586817b011e06140ce8217009e14cc0b981e90c8a109c07983eb14b506b60a987d70fc6274439881ad154624020d6c02f00e2086c122403581e623c2016c035005901c6038802c81db03b401641ab90ce00b20d3c1c1005900ae015802c815b02b4016404f809e00b20d2c69f005906865c4802c82fb05f401641978a9e00b20b6c55d0059059e107802c829b26944b881e311f6006c37a411d8c0a0852062c1a502d902b624986e280a7014c4d2408991e223cc1a281df0c0a06641c5406784362a3a030c211005901661cb82890f162d145e2405182d206640334045908a100408e802f10c21fcc4238051008a216c33e8089017e13f41c983af1096214c14981a103a60a240f3883f09c20164056846b13da2dfc188806104961ca439589db0c8a14cc2d785690f4612f40a684b680c3069c2dc805f8aae00b202cc4e105121e143c887870f12276439889db0e8a092c32281a70a6616c4650856902ce12f2028c851108a17ac07d8280808b36942008845023a06c40288851008a0e4c1e1819680a30474125872913b600b44fb8748808b211408e81b104961ca44ed802d08021914299872f0f1a00bc43080930c7a014402c805f10960114255405f85320e6c18c885308ce10a44fc812f0339016601780931366140c282818f109620fc097839b063206c4429824b037e27e2028c84500be216c02c805080bf211408e805f0fc61cc412581b11b49017e42284010c8a14ec42b811d1b4a06c408a805f1095016610c8401023a00bc43080930cfa022406289b303f2215c41f84d508fe17a402c842911be11942e286190f0a19b44ec856913fd016601788610cfa024c60840518802047401788610126211c60e80610e4e1ca4397842913b2276c3c688cb0c8a11ac17281ab10b6052433e8089109626cc0fc885716fe1354097805113f22c1c02c41ab88021914299802f10c2024c31e804b0a7600b442588570956011456a419f8802055c60e4197822a212a0c8c50114d902c6058818e831b26a4017800882f7266c01788f682e71584016415b8302058c0db80bd19d10516022802c80df006c42b405793ce00b2020c14f09ca063402085e90a76127c02b81ab0ae2167a018c02d0bf2053c4ec8a2313a200c44c280ab00dd00c6016814f13a217e4018806f80de076a018c02d13a200c40378ac6806302ac2f4853b029e2764511809309ca11fc2fc84bb049e26d401889d11a36125c0b1859302e62b940a281430d4e056c39f86fb0dfa0a2c3ca87bb05322d240c5813b0c2e2b8c09f801882e706c40f188f2826f081c01640119b4a00bc430885f07d6004442b85e9026e05962638155840200b2008c02f10c2217c008885b011213f41b3802396e600b2008c3eb005a08040088022826f058c2fe862104360f4432180bd0fc60f5442d4075874e048c0b2405d81f617a4036899a808b0174017867d0402008c03a820f026e0114533887f02aa03dc66141558402008c1f5806d8436254c0ab8729033a276c5ff404582460fac0d8806d1106285c397878d15a2250408180450321040e09183eb1106285c397878d15a225040d880b30786064c022815480db048c1f5862100da1ca439789db0f1a190c5688103078601dc089811f02ab05cc0bd8196826f083c03a805d0402008c33e83eb02aa07a442f885b0023086c08f8011026d0556011867d005e05546618a6701ee21fa0aacc6b02aa07a442b4155836214ec2f48155032b07a441e403f807e20fa03ac05d03ce000c6dc405d83c60804011807503c600242c9821303d2211447f83eb032a23dc0cf83dd082621a408c805d0a661f6403b88ea80bb07a44228009033a01dc475812f00ba1e6c14488f2833f078c0cf802b033a01dc074c5fd03d221144758be511e63464074419f868e00ac1b2419583c623fc31081e9108a201c00483eb0bd214ec31f87e30fc21ac43c6819506720d141a3820f11e621a4106839d1026046416f8cbd038a238c3e283f1012a04220cac1e311fe002429d84e50b26084c2fe81e9108a083c43480cb11d606541e183e10f3211f4501419583d2211447f800910d2083406582f9002e23aa0c9c11310bd05be0f4884482cb06c408a4113824604c443b898312f603de2f480fa81d30ebc593408f82f20614047409f84c6186c29d8aa50c7e174c07b87dc812f098c19d89c70f2a05941ab811301d2027c04b84030211057e18881fc829b12140a640a9832602a20adc1d10082063402b4083872e0cec131835701062a92076c54b01d9055e393872913a2276c1a941498cfa) (ReplayFast.packedGroup 6 0x1dc01f801f0052018e200806c809b131c0f4804d017e079c02cc03f00b2254c00f40598e4e2744057404d898e07a4024c01702263692015c09303d2009422c83af195a185c05d82f9094e062c10682b116b100a6186885e803f21bc0ff883c8023001c33b81450021005e2638113023e216a008c5e50681000e00380170c7a007c0a2800300520d9c0c7400380560fb400b863d000e007c0a2802f012607a40088003009206c4015815b024606dc63a84c70c6e09ac054886e809300ac003801f002e18f40a2802f0126079c05e87528057005c31e8007003e0514017809303d2004400181e7017a06dc1f5802b0bd200d607d8164803f007c0b2402b927201d44ca400f801e1f3a00fc1e9002e001c00f802f012600ac0998034805700ac07b8856805718f40018459005500d60148185009e2f7403f8a028057100406f863d00da044a00fc00702ce07a441e812308b2055443b8131098d00761e1801c802f005c0b2401d80d60daa00bc1e900c2217c05381e9114a001c00b83af00c2217c4c181230261005e1a88007002e19dc0a2885f024604c416a401782c600bc04980bd003a059c00b401d80c2269a00bc18f000e01840c9885f02061162003c0070bfa04ec0f1815500c2059c26381e9003a0d4409f81e7046600ac01f8017036e068c0c7801f006a217c4d381b11a42260c16a834502e2028c0058ada806b071410d803510b624f408b80470092019c055839f166501261a280db014605c461240358c42086c0e28b2d00d21ca403389db068a036c58680a302e234fa00fc16702d61d4c43d81b10a76023200bc007027600740f381e903c601840b38155098e00ac01f813f0caa007c0b58049023e005c6a1887e803f001c09d801d03ce07a40f1806102ce0554263802b007e04fc00f885f022e01ba00fc007027600740f381e903c601840b38155098e00ac09f801f0092005a018cc5d039a03b200fc5fd027600fc09f86551a862b54097801f023e0482015c655027604fc4d984d50bfa08cc0f38351001205bc47f88691116071401580310396053c0ed8713006a23dc56a80e911d60d14075403593b61e542f4847f0a76338c031403186a205bc2fe813b0056071431081e71116201c0048655027e26cc26a8233036e063c47588f7008e17a429d804d11e6204c1cf80310136025402c8339006a191c1fb840901c6042406186b10d9100d63eb87e313a200d202cc0a3011e0daa026c34501b6028c0474031801214ec2f4862111ce04fc06086d50dae27443b5879513b6191c1f583f708120dc41b5845904ba0ce4479881318be0dec11681d4805702940558088803b0554263816700c2078c003813b0caa006400e800902de23fc4348621080e027401589b309aa079c44581c50062075c05888eb11ee0e941318106806317ac004813b0bfa072c0268ad511ee14ec32380310fad01360a7812f11d60e940238be518b623cc05280d08057078c00e816f000e04ec00c816710d202740aa84c700c223fc3108151025223cc63c88ea803b001c09d801903d2006c0f1806102aa131c0b3883d003a0544429833b042e04a442f85eb005618d430c85e103ce185401f81a5038a086c0138069023601340a6401d83d20072015c13b0032006c41e813b0032006c42f86210bfa079c01f81c5043600740a88129042e214c425802b01620134034814c8057138402c401d8276006400d821b038a079c01f885f080e18842f588470fe619544d984d500e202bc0648713029a1c7c4e3879513b613f40fa8647004e150429c802b0142050c00e407183ce00fc09d80190036217c2f581a30162053401381b1016901be10d80af13a21c9c12081b1134e0c2c05f830c80d32cb4393872913a2276c5878b0d10ad01263108373007e19544d985fd038a086c08f80af0e261c5c38f86ef03e607d403480491a862b5409040498caa01bc0a4882d10fe01244ca406f97ca203c4378939009303346908873035e06a428f804880d3216c27e80bf10ae037442540178c42195409d813f136613540f481e7002e04bc0c5801f0bf2164c0bf8853121e207443b893512f6053c0e2821b015e011c05b847f0e262bec3d484b90e3e06bc0d481f303ea147c0668048802f195409d813f136617f40a48067019e0d14158801680cf1884429887712fe25ec08b821b0bd214ec15b4063838a18843608647067233ca01ac1e71116239c0b786b10222030404d809501ae01a4263403193b200c401a88f280630dcc01840418082076a01ac199027617f44398bd10ad20a1c33585e301fd00ae09d8655029207e442581c30f2627444ec80af104a21cc26388530ad218dc08e402780de23da003c02b03ce07a40f18027005e03cc453813f1366001c4a18063031a06c4033818f02f600d40804067805e21844538943008e135457d816480c7218407a80d917ca261201ac5e9036214ec5628164800f009c017802b03d203cc09f89b309aa059c442835110c2079c4538093125601c40f1829915aa075c683817b031a11fc003807a804f078c015806111fe079c445880702de002401388f10bd6018c01a839302a204a447988eb015604b402384e902f6025c131876d0dae1d0c3f380c3055a10a4086815e806b00ac0f1806111fe009c01a88f103c6101c557403583c600d4478406383c6)) (q (ReplayFast.packedGroup 6 0x16fc2e084b7020a03e2004c00305b6002200fc5e1006a0932009c36f0bbe0dbc2f285e3068e00e4023801f00760932001c0010006004a010c02d00a5003e010800e803f007c007401d803a003a014c029001d011e6ad800e808b0684007404380b6003a01fc147001d00f605c800e8047008c007403b82e6003a01bc4b3001d00d6245800e8063015c007402d8a02003a013c277001d0046283800e800700640598137002200b4007803f026605d455a81c90342013c001803d068e0d3c5d3803a802b04dc00a400f801e009609b8010801f04dc007400987ba0022007c061006e005400780450bd2005e01a8006801f04dc030800b002e00540238163008a009c1b98031014a009442e89ab0bd200ac003800f022e33ec06981551a8d00960218024804f002c00a800110ba260400381170091001608b80ab000220c40b1839f02aa131c69081c50c42086c58787130e321c7c567802703e6030c0c48004809304c40b24017802a005c00d801980160062023c00b005d008627f8020808b00044cb40338036005a006c00d0066042a009c973026e002c0094037800226aa009c00100260062001c003176d00c61a281df006600340188036801300240628044800f059c00340098cd60022022c66f0011010e09d800880831144004403f8302002201ec635001100ce302800880630eb4507402f800207ba016c001035500ae0178078803f122c00f402980be0642005c0010015009e10e810e803b05cc0cb80028033000442e4017800225ca007c169001100360cc80088017291c0f0800f11fa00240058973001a055403084c71356071410d8621002e265c01485e902b2009c4d28ccf1a9e00740158707102a05c400c836b0672046a015c4c7043607143198583003214c456381771a2500762ee8a8902e200c4383401780c226ac0aa84c70c42078447e821b02ce001c006800b12e6003c00481e5148e089400b85e10bca122c015870702b2007200bc4ad1ab612c40638277002e039c0cd817d0071005e31981c501e22b1c2c187130a621c7c574400d801625cc0f0800f001223f452382db0c6a0d1c00680170fca104c4d580070057055401484c7132e086c0cf8080802f002c4b9800d068e078447e8a4706d60e4c528893f00c226ac0b381550052001c263899712a6100410d872f02ae1e340d3804b134900361a3815903d5002e03081651356002c1a8802b1ade265c0f0800f001223f452381f1004e00344d28d4f0c6a00a400c400b86a200ac6b7899703c2003c00488fd03ca291c0b3815500c200a400384c71356009c66784070436188400689a5002e06040a580190bc218cc3838183010e00b42da893f025606e413180650726073c4c080e50bf60cec01980fd0015009e2c981b100790036057871313b6086c0e28621004e003201ec9ab19f62b12015c02b0bd635aa015c02b034e078447e8a4702aa131c10d89a502ce018400389ab080e2cb439489db14e500ae0f088fd148e055426380af0e26276c0b38061000e27dc4d5400d8236061c19c833b050e0032014c16702aa018400384c701ee26aa00cc02f0012006400b8d4f0302052c11e80290366050401681830e0d003600689808053015402881b3198e0392013c5eb01dd008613b8022803f065c6ad401d82e22ae200cc0010b2605840078cce802f18d40424015800223f2009c01b11f90046000800f805e23f2005c76906ad002600089ac800f000444040058086049a001c015001500060f181e9000a000c000802712d900060308155098e00240008003000e059c008801b12ea018c43a400980020024007401190be011441e400f800601f2002c0010006001403e802f000625dc00c867d12b6053400381e910a231d40b24005800a0002004c01b03ce36e2002c5ed003601846358155098e059c00d800701f60652000c003000e05bc478806102ce000447f4003800e000c0aa8061026e059c26388ff001205bc43481190802001447583a701961f6456888f70a661e143c88787033a27444ec89db09ba2cac54f81e71116011c5008ac70b32301a002c003026e018447f8007001205542638621001e01dc47b8b0d0fbe1d1c3ee87970fc61c0c3eb89d103ce222c473816f038a00140a281b70396053c020400582aa131c09b8003038a018447f80090c4201dc47b8b0d0fae27441e1816f06e2296c22c801d000a23cc4098b7b0159003e030815503c6000c0038aaf02de046447f84010012164c10984c7120207a469781e700422f8463b88f3036e0d141d788eb007a1e145684003800600bc03089af02aa131c0b38885000e10040178b0500ba229a001c1e902ce079c0aa800700c2003c0a28459007e003c33e80610006001c00b80770021003e017809300c2000c00381e9001e0d140f38155007e059c00883c31a0e2b5400b40118052001a007c00f005e024c008801f0bce18cc0638012805301642634013800e00bc04980610022007c0b380130bce18dc0268002802711641d7820d05f20db2007c007005e024c0308011003e07a4007816d00520bec06a8173000605540b38049098d003e01586331aba002e009800b001d00ae2f3824d068a148c0394029805e024c008801f00c2001c17e81670419007e31a8a02802301840018007005e00440b3802b02aa131c0f4804d03ce) (ReplayFast.packedGroup 3 0xb026e00bc00a8019006600040018009000a0e9c49f40038006006400080150066001c08b8025006a04bc00680491301001600181370002058c2fc8019002a00cc003811700c226ac49188310012100449f80050b26137408a87d9041602640da85990a7e14dc0158017085600b2002c003000224fc0978019002a00cc00380611356006c01289a5004200140118029006201144c08bdb0bc2007c02089f907220d9c0484009826e018400a8025001e009c01f80430022082c2ee85e10026002400e4011804e004401b4035827200f2016c0030512))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  intro h22 h27 h60 h64 h90 h92 h94 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3902 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u94 (R u90 Z1531 90) 94),Z2345,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z366 71),(R Z3977 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1760,(R u57 Z2493 57),Z3297⟩,⟨⟨(R u71 Z740 71),Z4078,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u7 Z1962 7) 37),Z2686,Z3514⟩,⟨⟨(R Z1072 u69 69),(R Z4144 u60 60),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2196,Z2832,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3925,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1558 27),Z2374,(R u57 Z3112 57)⟩,⟨⟨Z458,Z3995,Z458,Z458⟩,Z1830,Z2565,Z3322⟩,⟨⟨Z776,Z4096,Z776,Z776⟩,Z2033,(R u37 Z2719 37),Z3596⟩,⟨⟨(R u71 Z1172 71),Z4160,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2234,Z2882,Z3786⟩⟩,⟨⟨⟨Z158,(R Z3941 u22 22),Z158,Z158⟩,(R (R Z1627 u28 28) u30 30),Z2406,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z570 u28 28),(R Z4013 u22 22),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1870,Z2621,Z3385⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z4112,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,(R u57 Z2076 57),Z2770,Z3652⟩,⟨Z1227,Z2262,(R u57 Z2917 57),Z3831⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3959,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1724,(R Z2456 u64 64),(R Z3235 u64 64)⟩,⟨⟨Z659,(R Z4062 u60 60),Z659,Z659⟩,(R u37 Z1906 37),Z2657,Z3443⟩,⟨⟨(R Z969 u91 91),Z4128,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2143,Z2798,Z3708⟩,⟨(R u92 (R u90 Z1432 90) 92),(R u101 Z2310 101),(R u121 Z2939 121),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u94 (R u90 Z1538 90) 94),Z2349,(R u92 Z3085 92)⟩,⟨⟨(R u1 Z389 1),Z3983,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1773,(R u121 Z2516 121),Z3303⟩,⟨⟨(R u71 Z749 71),Z4083,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u71 Z1988 71) 101),Z2690,Z3525⟩,⟨⟨(R u7 Z1132 7),Z4148,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2218,Z2843,Z3760⟩⟩,⟨⟨⟨Z88,Z3929,Z88,Z88⟩,Z1563,Z2382,(R u57 Z3123 57)⟩,⟨⟨(R u27 Z499 27),(R Z4001 u22 22),(R u27 Z499 27),(R u27 Z499 27)⟩,Z1842,Z2573,Z3328⟩,⟨⟨Z788,Z4100,Z788,Z788⟩,Z2051,(R u101 Z2736 101),Z3615⟩,⟨⟨Z1187,Z4164,Z1187,Z1187⟩,(R Z2244 u60 60),Z2887,Z3792⟩⟩,⟨⟨⟨Z164,Z3947,Z164,Z164⟩,(R (R Z1631 u28 28) u64 64),Z2412,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z594 u74 74),Z4050,(R Z594 u74 74),(R Z594 u74 74)⟩,(R u37 (R Z1888 u5 5) 37),Z2641,Z3397⟩,⟨⟨(R u27 Z919 27),Z4116,(R u27 Z919 27),(R u27 Z919 27)⟩,(R u121 Z2100 121),Z2781,Z3658⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2266,(R u57 Z2921 57),Z3837⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3965,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1729,(R Z2460 u64 64),Z3245⟩,⟨⟨(R u94 Z688 94),Z4066,(R u94 Z688 94),(R u94 Z688 94)⟩,(R u37 Z1910 37),Z2666,Z3452⟩,⟨⟨Z977,Z4132,Z977,Z977⟩,(R Z2164 u122 122),Z2806,Z3715⟩,⟨(R u92 (R u90 Z1436 90) 92),Z2325,(R u57 Z2951 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 (R u90 Z1544 90) 94),Z2361,(R u92 Z3096 92)⟩,⟨⟨(R u65 Z424 65),Z3987,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1799,(R u121 Z2529 121),Z3309⟩,⟨⟨Z764,Z4088,Z764,Z764⟩,Z2011,Z2696,Z3572⟩,⟨⟨(R u7 Z1141 7),Z4152,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2222,Z2858,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3933 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1568,Z2388,(R u121 Z3138 121)⟩,⟨⟨(R Z540 u91 91),(R Z4005 u22 22),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1847,(R (R Z2592 u82 82) u122 122),Z3339⟩,⟨⟨Z805,Z4104,Z805,Z805⟩,Z2057,Z2748,Z3619⟩,⟨Z1200,Z2253,Z2907,Z3823⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3951,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u37 (R u1 Z1677 1) 37),Z2420,(R u94 Z3204 94)⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,(R u101 Z1892 101),Z2645,Z3425⟩,⟨⟨(R u27 Z928 27),Z4120,(R u27 Z928 27),(R u27 Z928 27)⟩,Z2117,Z2788,Z3665⟩,⟨(R u27 Z1358 27),Z2276,(R u57 Z2925 57),Z3861⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3969,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1735,Z2469,Z3261⟩,⟨⟨(R u7 Z714 7),Z4070,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 Z1915 37),Z2677,Z3500⟩,⟨⟨(R Z996 u28 28),Z4136,(R Z996 u28 28),(R Z996 u28 28)⟩,(R (R Z2169 u74 74) u122 122),Z2813,Z3721⟩,⟨Z1447,Z2333,(R u57 Z3010 57),Z3886⟩⟩⟩,⟨⟨⟨⟨Z35,Z3921,Z35,Z35⟩,Z1553,Z2368,Z3105⟩,⟨⟨Z447,Z3991,Z447,Z447⟩,Z1818,Z2559,Z3316⟩,⟨⟨Z771,Z4092,Z771,Z771⟩,Z2028,(R u37 Z2706 37),Z3578⟩,⟨⟨(R u71 Z1161 71),Z4156,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2227,Z2863,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3937,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1595,Z2395,(R u121 Z3149 121)⟩,⟨⟨Z553,(R Z4009 u22 22),Z553,Z553⟩,Z1866,Z2616,Z3373⟩,⟨⟨(R u1 Z823 1),Z4108,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2064,Z2758,Z3635⟩,⟨Z1212,Z2257,Z2911,Z3827⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3955,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2434,Z3230⟩,⟨⟨Z641,Z4058,Z641,Z641⟩,(R u101 Z1899 101),Z2650,Z3434⟩,⟨⟨Z950,Z4124,Z950,Z950⟩,Z2139,Z2793,Z3689⟩,⟨(R (R u27 Z1364 27) u28 28),(R u37 Z2291 37),(R u57 Z2929 57),Z3874⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3973,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1753,Z2486,Z3292⟩,⟨⟨(R u7 Z722 7),Z4074,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 Z1936 101),Z2681,Z3508⟩,⟨⟨Z1036,Z4140,Z1036,Z1036⟩,Z2191,Z2821,Z3746⟩,⟨Z1473,Z2341,(R u57 (R u27 Z3014 27) 57),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u94 (R u90 Z1532 90) 94),Z2346,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z367 71),Z3978,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1761,(R u57 Z2497 57),Z3298⟩,⟨⟨(R u71 Z742 71),Z4079,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u7 Z1971 7) 37),Z2687,Z3515⟩,⟨⟨(R u94 Z1117 94),Z4145,(R u94 Z1117 94),(R u94 Z1117 94)⟩,Z2198,Z2834,Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z1559 27),Z2377,(R u57 Z3116 57)⟩,⟨⟨(R Z461 u26 26),(R Z3996 u60 60),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1831,Z2566,Z3324⟩,⟨⟨Z777,(R Z4097 u60 60),Z777,Z777⟩,Z2034,(R u101 Z2729 101),Z3610⟩,⟨⟨(R u71 Z1174 71),Z4161,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2236,(R Z2883 u64 64),Z3787⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2408,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z571 u28 28),(R (R Z4014 u22 22) u60 60),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u37 Z1873 37),Z2626,Z3386⟩,⟨⟨Z868,Z4113,Z868,Z868⟩,(R u57 Z2080 57),(R Z2776 u22 22),Z3653⟩,⟨Z1229,Z2263,(R u57 Z2918 57),Z3832⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3960,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1726,Z2457,(R Z3236 u64 64)⟩,⟨⟨Z665,Z4063,Z665,Z665⟩,(R u37 Z1907 37),Z2659,Z3445⟩,⟨⟨Z970,Z4129,Z970,Z970⟩,Z2145,Z2799,Z3710⟩,⟨(R u92 (R u90 Z1433 90) 92),(R u101 Z2311 101),(R u121 Z2940 121),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3913,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u94 (R u90 Z1539 90) 94),Z2351,(R u92 Z3087 92)⟩,⟨⟨(R u1 Z392 1),Z3984,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1787,(R u121 Z2519 121),Z3304⟩,⟨⟨(R u71 Z751 71),Z4085,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 (R u71 Z1997 71) 101),Z2691,Z3545⟩,⟨⟨(R u7 Z1135 7),Z4149,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2219,Z2850,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3930,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u27 Z1564 27),Z2383,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z503 27),(R Z4002 u22 22),(R u27 Z503 27),(R u27 Z503 27)⟩,Z1843,(R Z2588 u122 122),Z3333⟩,⟨⟨Z791,Z4101,Z791,Z791⟩,Z2054,(R u101 Z2738 101),Z3616⟩,⟨⟨Z1189,(R Z4165 u60 60),Z1189,Z1189⟩,Z2250,Z2888,Z3813⟩⟩,⟨⟨⟨Z186,Z3948,Z186,Z186⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2414,(R u94 Z3194 94)⟩,⟨⟨Z599,Z4051,Z599,Z599⟩,(R u101 Z1889 101),Z2642,Z3401⟩,⟨⟨(R u27 Z922 27),Z4117,(R u27 Z922 27),(R u27 Z922 27)⟩,(R u121 Z2102 121),Z2783,Z3660⟩,⟨(R u57 Z1253 57),Z2268,(R u57 Z2922 57),Z3840⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3966,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1730,(R Z2461 u64 64),Z3258⟩,⟨⟨Z705,Z4067,Z705,Z705⟩,(R u37 Z1911 37),Z2674,Z3458⟩,⟨⟨(R Z992 u28 28),Z4133,(R Z992 u28 28),(R Z992 u28 28)⟩,(R (R Z2166 u74 74) u122 122),Z2807,Z3716⟩,⟨(R u92 Z1438 92),Z2329,(R u57 Z2952 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3918,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 (R u90 Z1545 90) 94),Z2362,(R u92 Z3097 92)⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z3988,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,Z1813,(R u121 Z2532 121),Z3310⟩,⟨⟨Z768,Z4089,Z768,Z768⟩,Z2022,Z2698,Z3574⟩,⟨⟨(R u7 Z1145 7),Z4153,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2223,Z2859,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u27 Z1571 27),Z2389,(R u121 Z3142 121)⟩,⟨⟨Z546,(R Z4006 u22 22),Z546,Z546⟩,Z1849,(R (R Z2593 u82 82) u122 122),Z3341⟩,⟨⟨Z807,Z4105,Z807,Z807⟩,Z2059,Z2753,Z3620⟩,⟨Z1201,Z2254,Z2908,Z3824⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3952,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u37 (R u1 Z1678 1) 37),Z2427,(R Z3205 u122 122)⟩,⟨⟨(R Z621 u5 5),Z4055,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u101 Z1895 101),Z2646,Z3427⟩,⟨⟨(R u27 Z932 27),Z4121,(R u27 Z932 27),(R u27 Z932 27)⟩,Z2126,Z2790,Z3666⟩,⟨(R u27 Z1360 27),(R u37 Z2278 37),(R u57 Z2926 57),Z3866⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3970,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1749,Z2482,Z3262⟩,⟨⟨(R u7 Z716 7),Z4071,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 Z1932 101),Z2678,Z3503⟩,⟨⟨(R u92 Z1001 92),(R Z4137 u60 60),(R u92 Z1001 92),(R u92 Z1001 92)⟩,Z2170,Z2815,Z3722⟩,⟨(R Z1469 u30 30),Z2335,(R u57 Z3011 57),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3922,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z1554 27),Z2369,(R u57 Z3106 57)⟩,⟨⟨Z451,Z3992,Z451,Z451⟩,Z1819,Z2560,Z3318⟩,⟨⟨Z772,Z4093,Z772,Z772⟩,Z2029,(R u37 Z2710 37),Z3579⟩,⟨⟨(R u71 Z1163 71),Z4157,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2228,Z2871,Z3782⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,(R Z1600 u91 91),Z2398,(R u121 Z3150 121)⟩,⟨⟨Z555,(R Z4010 u22 22),Z555,Z555⟩,Z1867,Z2618,Z3380⟩,⟨⟨(R u1 Z830 1),Z4109,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u57 Z2067 57),Z2764,Z3644⟩,⟨Z1215,Z2259,(R u57 Z2914 57),Z3828⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3956,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2435,(R Z3232 u64 64)⟩,⟨⟨(R Z647 u69 69),Z4059,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 Z1901 101),Z2651,Z3436⟩,⟨⟨Z956,Z4125,Z956,Z956⟩,Z2140,Z2794,Z3690⟩,⟨(R (R u27 Z1365 27) u28 28),(R u37 Z2294 37),(R u121 Z2935 121),Z3875⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3974,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1755,Z2487,Z3293⟩,⟨⟨(R u7 Z723 7),Z4075,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 Z1937 101),Z2682,Z3509⟩,⟨⟨(R (R Z1046 u5 5) u22 22),Z4141,(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,Z2193,Z2824,Z3752⟩,⟨(R u94 Z1476 94),Z2342,(R u57 (R u27 Z3015 27) 57),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u94 (R u90 Z1533 90) 94),Z2347,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z368 71),Z3979,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1763,(R u57 Z2499 57),Z3301⟩,⟨⟨(R u71 Z746 71),Z4080,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 (R u7 Z1973 7) 37),Z2688,Z3521⟩,⟨⟨(R Z1125 u82 82),Z4146,(R Z1125 u82 82),(R Z1125 u82 82)⟩,Z2201,Z2837,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1560 27),Z2379,(R u57 Z3117 57)⟩,⟨⟨Z493,Z3997,Z493,Z493⟩,Z1839,Z2567,Z3325⟩,⟨⟨Z778,(R Z4098 u60 60),Z778,Z778⟩,Z2048,(R u101 Z2732 101),Z3613⟩,⟨⟨(R u71 Z1175 71),(R Z4162 u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2238,(R Z2884 u64 64),Z3789⟩⟩,⟨⟨⟨Z160,Z3945,Z160,Z160⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2409,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z572 u28 28),(R Z4015 u22 22),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u37 Z1879 37),Z2632,Z3388⟩,⟨⟨Z880,Z4114,Z880,Z880⟩,(R u121 Z2093 121),(R Z2777 u22 22),Z3654⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2264,(R u57 Z2919 57),Z3833⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3961 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1727,(R Z2458 u64 64),Z3239⟩,⟨⟨(R Z675 u30 30),Z4064,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u37 Z1908 37),Z2660,Z3446⟩,⟨⟨Z971,Z4130,Z971,Z971⟩,Z2148,Z2801,Z3712⟩,⟨(R u92 (R u90 Z1434 90) 92),(R u101 Z2313 101),(R u121 Z2942 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1540 94),Z2356,(R u92 Z3088 92)⟩,⟨⟨(R u1 Z398 1),Z3985,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1788,(R u121 Z2523 121),Z3307⟩,⟨⟨Z758,Z4086,Z758,Z758⟩,(R u101 (R u71 Z1999 71) 101),Z2692,Z3546⟩,⟨⟨(R u7 Z1137 7),(R Z4150 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2220,Z2855,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3931,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u27 Z1565 27),Z2385,(R u121 Z3136 121)⟩,⟨⟨(R u27 Z509 27),(R Z4003 u22 22),(R u27 Z509 27),(R u27 Z509 27)⟩,Z1844,(R (R Z2589 u82 82) u122 122),Z3335⟩,⟨⟨Z797,Z4102,Z797,Z797⟩,Z2055,(R u101 Z2740 101),Z3617⟩,⟨⟨Z1191,(R Z4166 u60 60),Z1191,Z1191⟩,Z2251,Z2899,Z3816⟩⟩,⟨⟨⟨Z188,Z3949,Z188,Z188⟩,(R u37 (R u1 Z1666 1) 37),Z2415,Z3198⟩,⟨⟨Z602,Z4052,Z602,Z602⟩,(R u101 Z1890 101),Z2643,Z3413⟩,⟨⟨Z924,Z4118,Z924,Z924⟩,(R u121 Z2106 121),Z2784,Z3661⟩,⟨(R u57 Z1254 57),Z2269,(R u57 Z2923 57),Z3841⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3967,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1732,Z2463,Z3259⟩,⟨⟨(R u7 Z707 7),Z4068,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 Z1912 37),Z2675,Z3469⟩,⟨⟨(R Z994 u28 28),Z4134,(R Z994 u28 28),(R Z994 u28 28)⟩,(R (R Z2167 u74 74) u122 122),Z2808,Z3718⟩,⟨(R u92 Z1440 92),Z2330,(R u57 Z2954 57),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3919,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u94 Z1546 94),Z2366,(R u92 Z3098 92)⟩,⟨⟨Z441,Z3989,Z441,Z441⟩,Z1814,Z2537,Z3312⟩,⟨⟨Z769,Z4090,Z769,Z769⟩,Z2023,Z2700,Z3575⟩,⟨⟨(R u7 Z1148 7),Z4154,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2224,Z2860,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3935,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1577,Z2392,(R u121 Z3143 121)⟩,⟨⟨Z547,(R Z4007 u22 22),Z547,Z547⟩,Z1850,Z2594,Z3353⟩,⟨⟨Z810,Z4106,Z810,Z810⟩,Z2060,Z2754,Z3632⟩,⟨Z1202,Z2255,Z2909,Z3825⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3953,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2430,Z3211⟩,⟨⟨(R Z623 u5 5),Z4056,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u101 Z1896 101),Z2647,Z3432⟩,⟨⟨(R u27 Z935 27),Z4122,(R u27 Z935 27),(R u27 Z935 27)⟩,Z2135,Z2791,Z3668⟩,⟨(R (R u27 Z1362 27) u28 28),(R u37 Z2285 37),(R u57 Z2927 57),Z3868⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3971,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1750,Z2484,Z3263⟩,⟨⟨(R u7 Z719 7),Z4072,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u101 Z1933 101),Z2679,Z3505⟩,⟨⟨(R Z1019 u82 82),Z4138,(R Z1019 u82 82),(R Z1019 u82 82)⟩,Z2177,Z2817,Z3724⟩,⟨(R Z1470 u30 30),Z2336,(R u57 (R u27 Z3012 27) 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3923,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1556,Z2370,(R u57 Z3110 57)⟩,⟨⟨Z453,Z3993,Z453,Z453⟩,Z1825,Z2562,Z3319⟩,⟨⟨Z774,Z4094,Z774,Z774⟩,Z2030,(R u37 Z2712 37),Z3589⟩,⟨⟨(R u71 Z1165 71),Z4158,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2230,(R Z2880 u64 64),Z3783⟩⟩,⟨⟨⟨Z155,Z3939,Z155,Z155⟩,Z1606,Z2401,Z3158⟩,⟨⟨(R Z567 u28 28),(R Z4011 u22 22),(R Z567 u28 28),(R Z567 u28 28)⟩,Z1868,Z2619,Z3382⟩,⟨⟨Z833,Z4110,Z833,Z833⟩,(R u57 Z2070 57),Z2765,Z3645⟩,⟨Z1221,Z2260,(R u57 Z2915 57),Z3829⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3957 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1712,Z2437,(R Z3233 u64 64)⟩,⟨⟨(R Z649 u69 69),Z4060,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u101 (R Z1904 u69 69) 101),Z2653,Z3437⟩,⟨⟨(R Z964 u91 91),(R Z4126 u60 60),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2141,Z2795,Z3696⟩,⟨(R (R u27 Z1366 27) u28 28),(R u101 Z2304 101),(R u121 Z2936 121),Z3876⟩⟩,⟨⟨⟨Z360,Z3975,Z360,Z360⟩,Z1756,Z2488,Z3295⟩,⟨⟨(R u71 Z736 71),(R Z4076 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 Z1939 101),Z2684,Z3510⟩,⟨⟨Z1056,Z4142,Z1056,Z1056⟩,Z2194,Z2829,Z3753⟩,⟨(R Z1499 u89 89),Z2343,(R u121 Z3026 121),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u94 (R u90 Z1537 90) 94),Z2348,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z369 71),(R Z3980 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1765,(R u57 Z2503 57),Z3302⟩,⟨⟨(R u71 Z748 71),Z4082,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 (R u7 Z1974 7) 37),Z2689,Z3524⟩,⟨⟨Z1129,Z4147,Z1129,Z1129⟩,Z2217,Z2841,Z3759⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3928,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z1562,Z2380,(R u57 Z3118 57)⟩,⟨⟨(R u27 Z496 27),Z3998,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1841,Z2570,Z3327⟩,⟨⟨Z780,Z4099,Z780,Z780⟩,Z2049,(R u101 Z2734 101),Z3614⟩,⟨⟨Z1182,Z4163,Z1182,Z1182⟩,Z2241,(R Z2885 u64 64),Z3791⟩⟩,⟨⟨⟨Z161,Z3946,Z161,Z161⟩,(R (R Z1630 u30 30) u64 64),Z2411,(R Z3183 u30 30)⟩,⟨⟨(R u92 Z589 92),(R Z4016 u22 22),(R u92 Z589 92),(R u92 Z589 92)⟩,(R u37 Z1880 37),Z2633,Z3390⟩,⟨⟨Z917,Z4115,Z917,Z917⟩,(R u121 Z2096 121),Z2780,Z3656⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2265,(R u57 Z2920 57),Z3835⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3964,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1728,(R Z2459 u64 64),Z3240⟩,⟨⟨(R Z678 u30 30),Z4065,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u37 Z1909 37),Z2663,Z3449⟩,⟨⟨Z976,Z4131,Z976,Z976⟩,Z2154,Z2805,Z3713⟩,⟨(R u92 (R u90 Z1435 90) 92),(R u101 Z2316 101),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 (R u90 Z1543 90) 94),Z2358,Z3095⟩,⟨⟨Z410,Z3986,Z410,Z410⟩,Z1791,(R u121 Z2525 121),Z3308⟩,⟨⟨Z761,Z4087,Z761,Z761⟩,(R u101 (R u71 Z2000 71) 101),Z2693,Z3547⟩,⟨⟨(R u7 Z1139 7),Z4151,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2221,Z2856,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3932,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u27 Z1566 27),Z2386,(R u121 Z3137 121)⟩,⟨⟨Z515,(R Z4004 u22 22),Z515,Z515⟩,Z1846,(R (R Z2591 u82 82) u122 122),Z3337⟩,⟨⟨Z799,Z4103,Z799,Z799⟩,Z2056,(R u101 Z2742 101),Z3618⟩,⟨⟨Z1199,Z4167,Z1199,Z1199⟩,Z2252,Z2906,Z3820⟩⟩,⟨⟨⟨Z247,Z3950,Z247,Z247⟩,(R u37 (R u1 Z1672 1) 37),Z2418,(R u94 Z3200 94)⟩,⟨⟨Z605,Z4053,Z605,Z605⟩,(R u101 Z1891 101),Z2644,Z3424⟩,⟨⟨(R u27 Z926 27),Z4119,(R u27 Z926 27),(R u27 Z926 27)⟩,(R u121 Z2109 121),Z2786,Z3663⟩,⟨(R u27 Z1352 27),Z2271,(R u57 Z2924 57),Z3854⟩⟩,⟨⟨⟨Z334,Z3968,Z334,Z334⟩,Z1734,Z2464,Z3260⟩,⟨⟨(R u7 Z710 7),Z4069,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 Z1913 37),Z2676,Z3477⟩,⟨⟨(R Z995 u28 28),Z4135,(R Z995 u28 28),(R Z995 u28 28)⟩,(R (R Z2168 u74 74) u122 122),Z2811,Z3719⟩,⟨(R u92 (R Z1445 u91 91) 92),Z2332,Z2999,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3920,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u94 Z1550 94),Z2367,(R Z3099 u122 122)⟩,⟨⟨Z444,Z3990,Z444,Z444⟩,Z1817,Z2541,Z3314⟩,⟨⟨Z770,Z4091,Z770,Z770⟩,Z2025,(R u37 Z2703 37),Z3577⟩,⟨⟨(R u7 Z1149 7),(R Z4155 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2225,Z2862,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3936,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1594,Z2394,(R u121 Z3144 121)⟩,⟨⟨Z548,(R Z4008 u22 22),Z548,Z548⟩,Z1865,Z2615,Z3372⟩,⟨⟨(R u1 Z814 1),Z4107,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2061,Z2755,Z3633⟩,⟨(R Z1205 u22 22),Z2256,Z2910,Z3826⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3954,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2432,Z3225⟩,⟨⟨(R Z625 u5 5),Z4057,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u101 Z1898 101),Z2648,Z3433⟩,⟨⟨Z940,Z4123,Z940,Z940⟩,Z2138,Z2792,Z3670⟩,⟨(R (R u27 Z1363 27) u28 28),(R u37 Z2287 37),(R u57 Z2928 57),Z3873⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3972,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1752,Z2485,Z3291⟩,⟨⟨(R u7 Z720 7),Z4073,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 Z1934 101),Z2680,Z3506⟩,⟨⟨Z1023,Z4139,Z1023,Z1023⟩,Z2188,Z2819,Z3726⟩,⟨(R Z1471 u30 30),Z2339,(R u57 Z3013 57),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3924,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1557,Z2372,(R u57 Z3111 57)⟩,⟨⟨Z455,Z3994,Z455,Z455⟩,Z1828,Z2563,Z3321⟩,⟨⟨Z775,Z4095,Z775,Z775⟩,Z2031,(R u37 Z2716 37),Z3591⟩,⟨⟨(R u71 Z1167 71),(R Z4159 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2232,(R Z2881 u64 64),Z3784⟩⟩,⟨⟨⟨Z156,Z3940,Z156,Z156⟩,Z1614,Z2404,(R Z3179 u64 64)⟩,⟨⟨(R Z569 u28 28),(R Z4012 u22 22),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1869,Z2620,Z3384⟩,⟨⟨(R u65 Z849 65),(R Z4111 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2074 57),Z2767,Z3651⟩,⟨Z1224,Z2261,(R u57 Z2916 57),Z3830⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3958,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1723,Z2442,(R Z3234 u64 64)⟩,⟨⟨Z652,Z4061,Z652,Z652⟩,Z1905,Z2654,Z3439⟩,⟨⟨(R Z968 u91 91),(R Z4127 u60 60),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2142,Z2797,Z3707⟩,⟨(R u92 (R u90 Z1431 90) 92),(R u101 Z2307 101),(R u121 Z2937 121),Z3877⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3976,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1758,(R u57 Z2490 57),Z3296⟩,⟨⟨(R u71 Z739 71),Z4077,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1958,Z2685,Z3512⟩,⟨⟨Z1067,Z4143,Z1067,Z1067⟩,Z2195,Z2830,Z3754⟩,⟨(R u94 Z1529 94),Z2344,(R u121 Z3027 121),(R Z3901 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
