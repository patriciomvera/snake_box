import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (lf 56628003266595) (lf 1728707) (lf 130307766132933)) (node (node (lf 647199) (lf 14227767303) (lf 647199) (lf 647199)) (lf 8707709976289488486540) (lf 5436448837) (lf 68727060930661)) (node (node (lf 7896026205551422750854) (lf 17047060524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103366241173668) (lf 120960776315076) (lf 14020102025499227553884)) (node (node (lf 35736342732817) (lf 15301640259) (lf 35736342732817) (lf 35736342732817)) (lf 106115557187741) (lf 51132995575837) (lf 3522857))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 125907840311429) (lf 131407143526567)) (node (node (lf 5436219409) (lf 100066027552796) (lf 5436219409) (lf 5436219409)) (lf 16040452267) (lf 778319) (lf 62129856929895)) (node (node (lf 102815008792731) (lf 102266795671606) (lf 102815008792731) (lf 102815008792731)) (lf 104465886920854) (lf 53332287348821) (lf 8658067569)) (node (node (lf 15100813457) (lf 138551887888456) (lf 15100813457) (lf 15100813457)) (lf 139100905971869) (lf 121510330736797) (lf 3408193))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (lf 1044931881915941000) (lf 44535120453701) (lf 7047274537)) (node (node (lf 3422724115) (lf 98967321215016) (lf 3422724115) (lf 3422724115)) (lf 97318524526761) (lf 941365585509941392) (lf 111225898279995991730552880)) (node (node (lf 85835946946058649289785356) (lf 13087752250) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 94905178124558541550600218) (lf 123709622493385) (lf 3293443)) (node (node (lf 12013887651) (lf 2080975) (lf 12013887651) (lf 12013887651)) (lf 140200686117047) (lf 106390194929471084095537232) (lf 3162443))) (node (node (node (lf 24740957921293) (lf 10470088732) (lf 24740957921293) (lf 24740957921293)) (lf 59926672416805) (lf 7969930299079227113608) (lf 128108541542568)) (node (node (lf 10182836931262867980292) (lf 17047027752) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12148170915) (lf 8043744303020015894674) (lf 15168323762)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (lf 33539064438813) (lf 14698569883) (lf 3293455)) (node (node (lf 125906229436579) (lf 17047486560) (lf 125906229436579) (lf 125906229436579)) (lf 96718788228421268288176160) (lf 6913024035) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 55531042054213) (lf 8707908163813707907236)) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 14027432133) (lf 68726792429645)) (node (node (lf 10738647176) (lf 12080144436) (lf 10738647176) (lf 10738647176)) (lf 12617949348) (lf 103367511405016791359471638) (lf 14020102025498287898684)) (node (node (lf 10625612834976808796176) (lf 16912449603) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139100906021045) (lf 139103322218715) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 8412634141899923931268) (lf 1071984270166999206)) (node (node (lf 11879456909) (lf 13087506460) (lf 11879456909) (lf 11879456909)) (lf 8781505959783715651750) (lf 1958095) (lf 140203773452463)) (node (node (lf 120409073868947) (lf 109963377180726) (lf 120409073868947) (lf 120409073868947)) (lf 4362526761) (lf 6510288983) (lf 70926889525313)) (node (node (lf 1335331) (lf 14362001487) (lf 1335331) (lf 1335331)) (lf 9298010295745849426076) (lf 8265136760400524181660) (lf 3547567))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 58827831877675) (lf 57729796874309) (lf 7047258185)) (node (node (lf 12013723795) (lf 11274838056) (lf 12013723795) (lf 12013723795)) (lf 97318390276241) (lf 6107603027) (lf 974931)) (node (node (lf 103914654638235) (lf 116560715481146) (lf 103914654638235) (lf 103914654638235)) (lf 855787295844221082) (lf 1008925627905638600) (lf 3449251)) (node (node (lf 55528357404707) (lf 14227996756) (lf 55528357404707) (lf 55528357404707)) (lf 105015911309471) (lf 123709890961617) (lf 3342667))) (node (node (node (lf 95118293082253) (lf 11543830572) (lf 95118293082253) (lf 95118293082253)) (lf 90671650296583557193433100) (lf 8560262142083443753096) (lf 7315742763)) (node (node (lf 47832446984211) (lf 105564659515436) (lf 47832446984211) (lf 47832446984211)) (lf 12282388627) (lf 46734814781461) (lf 7986798679)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (lf 35738221977629) (lf 68725987057755) (lf 3227925)) (node (node (lf 99517145063557) (lf 17047519332) (lf 99517145063557) (lf 99517145063557)) (lf 106115557105825) (lf 15504007331) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 97926090784102505085681668) (lf 1892455)) (node (node (lf 1433759) (lf 1106032) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 14832738501) (lf 139104127590605)) (node (node (lf 14496825480) (lf 13893009460) (lf 14496825480) (lf 14496825480)) (lf 93696104730988573316399126) (lf 119311441649815) (lf 16980345020)) (node (node (lf 15100813471) (lf 13422420040) (lf 15100813471) (lf 15100813471)) (lf 106115557138605) (lf 139103053766813) (lf 3506485))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 98530627489893313900199942) (lf 62129454243941)) (node (node (lf 14026940553) (lf 116558702215196) (lf 14026940553) (lf 14026940553)) (lf 62126769446959) (lf 53331750363153) (lf 62129856946257)) (node (node (lf 981886983952621714) (lf 117659958689846) (lf 981886983952621714) (lf 981886983952621714)) (lf 434217) (lf 5973385289) (lf 8657838145)) (node (node (lf 6644129827) (lf 15302516836) (lf 6644129827) (lf 6644129827)) (lf 34638576148527) (lf 9298167940976408625308) (lf 3211591))) (node (node (node (lf 11342520453) (lf 3391869) (lf 11342520453) (lf 11342520453)) (lf 95669055742114) (lf 99135754527527676485861384) (lf 7584161833)) (node (node (lf 945853788618670227) (lf 13892911144) (lf 945853788618670227) (lf 945853788618670227)) (lf 864788446912544912) (lf 6107586579) (lf 1007667)) (node (node (lf 121508719763613) (lf 12483166266) (lf 121508719763613) (lf 121508719763613)) (lf 1548349) (lf 8255152219) (lf 3178761)) (node (node (lf 55528894341157) (lf 125358687682646) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833775) (lf 123709823778976) (lf 3342673))) (node (node (node (lf 112710479093893) (lf 12214919222) (lf 112710479093893) (lf 112710479093893)) (lf 90673421238059478307602444) (lf 876635) (lf 109412288176133265261609002)) (node (node (lf 12282159251) (lf 11543371820) (lf 12282159251) (lf 12282159251)) (lf 1482805) (lf 12544200349672429731860) (lf 1056857)) (node (node (lf 10671579287) (lf 13423370312) (lf 10671579287) (lf 10671579287)) (lf 68723839311901) (lf 68725718605853) (lf 3277079)) (node (node (lf 125906229502117) (lf 2080880) (lf 125906229502117) (lf 125906229502117)) (lf 106115624206496) (lf 59930162274341) (lf 3277151)))) (node (node (node (node (lf 873787397950718084) (lf 3359083) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 125908377215173) (lf 108203214782563847118569510)) (node (node (lf 3288473609) (lf 2080903) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 14832738445) (lf 138554371768524)) (node (node (lf 32437539397651) (lf 125356405981236) (lf 32437539397651) (lf 32437539397651)) (lf 855784546461073558) (lf 972895731106496662) (lf 17114710206)) (node (node (lf 15100813469) (lf 123158724870216) (lf 15100813469) (lf 15100813469)) (lf 139101174472877) (lf 139103322218701) (lf 3359035))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (lf 1044931881915957412) (lf 7896134315035445444742) (lf 7584161895)) (node (node (lf 7674638256168252833928) (lf 10469900316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 101553901350691461298487312) (lf 111225898279995991999184976)) (node (node (lf 51129505521691) (lf 12214730806) (lf 51129505521691) (lf 51129505521691)) (lf 34638576050203) (lf 14564384981) (lf 3195139)) (node (node (lf 15235063971) (lf 1695856) (lf 15235063971) (lf 15235063971)) (lf 106115691405471) (lf 12913153249393756454942) (lf 3408201))) (node (node (node (lf 13490069641) (lf 3506557) (lf 13490069641) (lf 13490069641)) (lf 26941055131685) (lf 114912455598217) (lf 128108608659625)) (node (node (lf 29139004465157) (lf 125355600674856) (lf 29139004465157) (lf 29139004465157)) (lf 3959840803) (lf 14295916691) (lf 13651140118577370775602)) (node (node (lf 990895282853224602) (lf 13087801408) (lf 990895282853224602) (lf 990895282853224602)) (lf 68723839311931) (lf 6107586587) (lf 3162383)) (node (node (lf 99517145063587) (lf 17047404630) (lf 99517145063587) (lf 99517145063587)) (lf 1581121) (lf 6913040483) (lf 3424597))) (node (node (node (lf 918828892453707908) (lf 1597575) (lf 918828892453707908) (lf 918828892453707908)) (lf 130304812916909) (lf 1794253) (lf 62129722712109)) (node (node (lf 14429905047) (lf 123156845821996) (lf 14429905047) (lf 14429905047)) (lf 3557072917) (lf 990910679573217476) (lf 8389615675)) (node (node (lf 1318945) (lf 14362001475) (lf 1318945) (lf 1318945)) (lf 68723570745373) (lf 68725987057741) (lf 3211559)) (node (lf 8412526040113757855906) (lf 680003) (lf 13134568224772871192612) (lf 3375457))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (lf 56628540137507) (lf 1859779) (lf 130307766132901)) (node (node (lf 647215) (lf 14228185172) (lf 647215) (lf 647215)) (lf 8707709976289488437388) (lf 6241787981) (lf 62129722662989)) (node (node (lf 10805764233) (lf 100067638165556) (lf 10805764233) (lf 10805764233)) (lf 12617949362) (lf 1761367) (lf 14020102025499227553852)) (node (node (lf 53328528777233) (lf 15302418532) (lf 53328528777233) (lf 53328528777233)) (lf 139101174472891) (lf 68725718556701) (lf 3457325))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (lf 89464347790445215167578120) (lf 125908377182341) (lf 127008828350631)) (node (node (lf 82209907429036952849055752) (lf 102265050841116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226791) (lf 909391) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 105565330604086) (lf 120407194837147) (lf 120407194837147)) (lf 855784546461073558) (lf 48934106603593) (lf 8658067553)) (node (node (lf 15101075617) (lf 17047289928) (lf 15101075617) (lf 15101075617)) (lf 139100905906333) (lf 139103053717661) (lf 3440961))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 48933166964805) (lf 7584161893)) (node (node (lf 5570207763) (lf 100066832859176) (lf 5570207763) (lf 5570207763)) (lf 106114751783085) (lf 1008921229322190992) (lf 111225898279994892218925104)) (node (node (lf 85837127663781805736280076) (lf 109963645616186) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 94905178115550791936065562) (lf 15101272277) (lf 3326211)) (node (node (lf 8338730055520019054755) (lf 117661971955796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117039) (lf 106390194929471084095537184) (lf 3195211))) (node (node (node (lf 24740957888517) (lf 11274616839) (lf 24740957888517) (lf 24740957888517)) (lf 59926672416781) (lf 8560226109437932765320) (lf 128108541313192)) (node (node (lf 10182981059645083369476) (lf 98967589650476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12148170899) (lf 1744981) (lf 974951)) (node (node (lf 2214846487) (lf 117660629778496) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 120960977617050) (lf 3326223)) (node (node (lf 99517413531813) (lf 126459138850916) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421873) (lf 106993846205060452603936802) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (lf 96218610196643) (lf 55530236715013) (lf 1044961022799544484)) (node (node (lf 1433745) (lf 15301640199) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 14832771277) (lf 68726792429613)) (node (node (lf 14496825494) (lf 13087703092) (lf 14496825494) (lf 14496825494)) (lf 1499191) (lf 103367511432038939215052822) (lf 139104127525053)) (node (node (lf 10805829789) (lf 16913031292) (lf 10805829789) (lf 10805829789)) (lf 103916399599773) (lf 123709890977949) (lf 3326257))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 8412670172895966150788) (lf 1044962122311188646)) (node (node (lf 14026940557) (lf 109961632350236) (lf 14026940557) (lf 14026940557)) (lf 1450033) (lf 1712209) (lf 139654017630414)) (node (node (lf 837756402579759250) (lf 12214460470) (lf 837756402579759250) (lf 837756402579759250)) (lf 532535) (lf 5973401673) (lf 70926889394241)) (node (node (lf 2885984291) (lf 14362992726) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 9298167940976811344028) (lf 3178821))) (node (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (lf 32438747488291) (lf 99135754527527676485877828) (lf 7047258153)) (node (node (lf 14161207443) (lf 13087604776) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 5704933395) (lf 974899)) (node (node (lf 121506840682651) (lf 117660227125306) (lf 121506840682651) (lf 121506840682651)) (lf 855787295844155546) (lf 1794139) (lf 3514795)) (node (node (lf 55528894275619) (lf 138552693194836) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866551) (lf 123709890896033) (lf 3178833))) (node (node (node (lf 112710479126669) (lf 12080021511) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238059478307651620) (lf 647245) (lf 7449960547)) (node (node (lf 10256632915856606773254) (lf 11543273516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550824099) (lf 51133264076869) (lf 7986798647)) (node (node (lf 10805829787) (lf 12885819456) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 53332555816989) (lf 3277077)) (node (node (lf 125906229469349) (lf 15435956326) (lf 125906229469349) (lf 125906229469349)) (lf 869299194305052832) (lf 1035953273856082082) (lf 3490139)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 97926681115943859833552900) (lf 108203214782563847118798918)) (node (node (lf 1695903) (lf 16912449543) (lf 1695903) (lf 1695903)) (lf 91277957943850287122169894) (lf 15906480325) (lf 139104127590573)) (node (node (lf 1269787) (lf 116560312827956) (lf 1269787) (lf 1269787)) (lf 105015642841239) (lf 118211661586583) (lf 139104060407996)) (node (node (lf 123708011454623) (lf 13893173320) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138589) (lf 123709890928845) (lf 3522869))) (node (node (node (lf 73735) (lf 3506545) (lf 73735) (lf 73735)) (lf 128104984289445) (lf 98531217785703672605851654) (lf 7047274597)) (node (node (lf 11879587985) (lf 117658213859356) (lf 11879587985) (lf 11879587985)) (lf 26941055115281) (lf 62128917192721) (lf 62129856913489)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (lf 532521) (lf 6510288969) (lf 70926084087873)) (node (node (lf 11208532131) (lf 15435874383) (lf 11208532131) (lf 11208532131)) (lf 34638576148511) (lf 53332690034775) (lf 3227975))) (node (node (node (lf 13490004101) (lf 3416479) (lf 13490004101) (lf 13490004101)) (lf 102266259734699) (lf 119310502125765) (lf 62129453998121)) (node (node (lf 29139004465171) (lf 116559507521576) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 102157552558725185994768402) (lf 811091)) (node (node (lf 121508719730829) (lf 138550948364346) (lf 121508719730829) (lf 121508719730829)) (lf 35738222026805) (lf 6241869851) (lf 3211529)) (node (node (lf 55528357404677) (lf 126458199326806) (lf 55528357404677) (lf 55528357404677)) (lf 140200551833759) (lf 123709555343520) (lf 3342675))) (node (node (node (lf 112711552966797) (lf 12483354682) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292645) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 14429642899) (lf 13892943916) (lf 14429642899) (lf 14429642899)) (lf 3557187605) (lf 12544182333624451366932) (lf 1693423836555182168)) (node (node (lf 12819095707) (lf 1597519) (lf 12819095707) (lf 12819095707)) (lf 33538661785629) (lf 53332555767885) (lf 3522845)) (node (node (lf 125905692565637) (lf 17047715964) (lf 125905692565637) (lf 125905692565637)) (lf 106115489988768) (lf 13134568226422340206660) (lf 3293535)))) (node (node (node (node (lf 1089541) (lf 3441003) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 117111478853765) (lf 131407277777123)) (node (node (lf 5435957257) (lf 92369446043676) (lf 5435957257) (lf 5435957257)) (lf 16040468655) (lf 15906480269) (lf 130307430383788)) (node (node (lf 50031738724379) (lf 12080513076) (lf 50031738724379) (lf 50031738724379)) (lf 104465887019174) (lf 118761685827734) (lf 2089150)) (node (node (lf 106113677893777) (lf 125357748158536) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472861) (lf 123709890863261) (lf 3440955))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 8486430125394151096454) (lf 62129454243913)) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (lf 62125695672337) (lf 123709085556881) (lf 111225898279995991999184944)) (node (node (lf 51129237069845) (lf 138550679928886) (lf 51129237069845) (lf 51129237069845)) (lf 94902964506261946789871642) (lf 123709622509769) (lf 3227907)) (node (node (lf 11476983971) (lf 16912449615) (lf 11476983971) (lf 11476983971)) (lf 140200686117051) (lf 12913148743045081579550) (lf 3424585))) (node (node (node (lf 110512261177481) (lf 3539325) (lf 110512261177481) (lf 110512261177481)) (lf 59926403964965) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 46731190509573) (lf 126455112319016) (lf 46731190509573) (lf 46731190509573)) (lf 3959840787) (lf 14698602707) (lf 1859795)) (node (node (lf 8117414157133615939724) (lf 109964048269376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 33539064504365) (lf 104576584825608357357961242) (lf 3211535)) (node (node (lf 125905424130211) (lf 125359358771296) (lf 125905424130211) (lf 125905424130211)) (lf 4362592305) (lf 7181475939) (lf 3473749))) (node (node (node (lf 253969) (lf 13422878792) (lf 253969) (lf 253969)) (lf 6936768500368374268044) (lf 1794255) (lf 68726792478821)) (node (node (lf 100615985488019) (lf 125355869110316) (lf 100615985488019) (lf 100615985488019)) (lf 33538661720085) (lf 120960776315090) (lf 8255266875)) (node (node (lf 35736342749213) (lf 14362894422) (lf 35736342749213) (lf 35736342749213)) (lf 95507501207548606221221916) (lf 53332555702301) (lf 3227943)) (node (lf 8412490009117514285188) (lf 811075) (lf 13134568226422339960868) (lf 3408225))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 1613893) (lf 1062977070778040516)) (node (node (lf 9961593105864873607174) (lf 14362001415) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 6241755205) (lf 62129722662957)) (node (node (lf 14563942551) (lf 102266661453876) (lf 14563942551) (lf 14563942551)) (lf 12148162724) (lf 103367511432038939215151174) (lf 14020102025499227422780)) (node (node (lf 53330676293661) (lf 917571) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 68725718491165) (lf 3522861))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 8412670172896167502018) (lf 131407143297191)) (node (node (lf 9731940489) (lf 105563585773596) (lf 9731940489) (lf 9731940489)) (lf 16040452263) (lf 1712335) (lf 13503521126143666798638)) (node (node (lf 102814874558611) (lf 12214362166) (lf 102814874558611) (lf 102814874558611)) (lf 4362526773) (lf 5973401685) (lf 8658067521)) (node (node (lf 123708011454609) (lf 14227767375) (lf 123708011454609) (lf 123708011454609)) (lf 9298023808194401697964) (lf 139103053652125) (lf 3506497))) (node (node (node (lf 40134925950981) (lf 3473785) (lf 40134925950981) (lf 40134925950981)) (lf 32438747504683) (lf 40136939708425) (lf 62129454227529)) (node (node (lf 3422740499) (lf 102265856147496) (lf 3422740499) (lf 3422740499)) (lf 106114751783081) (lf 1728595) (lf 1007735)) (node (node (lf 85837127663780156267462668) (lf 12482895930) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 105016045559979) (lf 14564368585) (lf 3350935)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 140200686117023) (lf 106390194929471083827036192) (lf 3244363))) (node (node (node (lf 42334217805837) (lf 11275395112) (lf 42334217805837) (lf 42334217805837)) (lf 59927477723173) (lf 8560262138234951729288) (lf 128108407095464)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 48933972369477) (lf 974935)) (node (node (lf 6375596059) (lf 123158187999296) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 1810525) (lf 3490065)) (node (node (lf 95119098552453) (lf 15301738596) (lf 95119098552453) (lf 95119098552453)) (lf 106115691421857) (lf 15504023779) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 55531042086981) (lf 1062975421309026468)) (node (node (lf 1302663) (lf 15301927012) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 15906513101) (lf 59930162339885)) (node (node (lf 14496743560) (lf 109963242962996) (lf 14496743560) (lf 14496743560)) (lf 4228309015) (lf 103367511432038389123694614) (lf 16980476124)) (node (node (lf 106113677910173) (lf 2080835) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021037) (lf 139103053766869) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (lf 128104984289447) (lf 1630279) (lf 1071983720075411622)) (node (node (lf 10805715081) (lf 10469629980) (lf 10805715081) (lf 10805715081)) (lf 35737416622125) (lf 62128917192781) (lf 131407076245678)) (node (node (lf 981871590655615122) (lf 13893025846) (lf 981871590655615122) (lf 981871590655615122)) (lf 450601) (lf 53332287332425) (lf 8657969249)) (node (node (lf 2886000675) (lf 15033172047) (lf 2886000675) (lf 2886000675)) (lf 35738356244511) (lf 9298167940976811278492) (lf 3227973))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (lf 102816082665643) (lf 99135754527523827993837576) (lf 57731139051561)) (node (node (lf 12013756563) (lf 109962437656616) (lf 12013756563) (lf 12013756563)) (lf 106114751733905) (lf 6107619411) (lf 1007715)) (node (node (lf 121506572230797) (lf 123157785346106) (lf 121506572230797) (lf 121506572230797)) (lf 846779546229620890) (lf 6376104027) (lf 3547567)) (node (node (lf 55528357437477) (lf 17047388244) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866543) (lf 123709823844560) (lf 3244369))) (node (node (node (lf 112711552868493) (lf 12080701492) (lf 112711552868493) (lf 112711552868493)) (lf 90673421238059478307651596) (lf 745551) (lf 8255299691)) (node (node (lf 10256777031044682629126) (lf 13087637548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550824083) (lf 51132995510293) (lf 7986667575)) (node (node (lf 10805829783) (lf 138551351017536) (lf 10805829783) (lf 10805829783)) (lf 35738221912093) (lf 68725718605909) (lf 3211543)) (node (node (lf 125905424130181) (lf 17047535718) (lf 125905424130181) (lf 125905424130181)) (lf 106115624304816) (lf 1876069) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 117111747322053) (lf 108203214782563847118798886)) (node (node (lf 927837191354318982) (lf 16912539772) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 13758931085) (lf 130307497500845)) (node (node (lf 17044376608787) (lf 117659824472116) (lf 17044376608787) (lf 17044376608787)) (lf 100617327796375) (lf 118761685926086) (lf 139104060407996)) (node (node (lf 10805813393) (lf 116561655005256) (lf 10805813393) (lf 10805813393)) (lf 139101174472885) (lf 139103322218709) (lf 3359031))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (lf 128104447385737) (lf 98531217821735768159698950) (lf 57731273498697)) (node (node (lf 14027071633) (lf 123155772080156) (lf 14027071633) (lf 14027071633)) (lf 62125695672361) (lf 101553310987325458780586000) (lf 62129856913457)) (node (node (lf 18143888236565) (lf 125356540198966) (lf 18143888236565) (lf 18143888236565)) (lf 1405158271735988264) (lf 123709622509781) (lf 3162371)) (node (node (lf 11476967587) (lf 15436734566) (lf 11476967587) (lf 11476967587)) (lf 106115691405495) (lf 53332690034719) (lf 3260743))) (node (node (node (lf 110512261111941) (lf 3441021) (lf 110512261111941) (lf 110512261111941)) (lf 102266259726498) (lf 110514274869385) (lf 7047028777)) (node (node (lf 46731190509587) (lf 117659019165736) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 14430150867) (lf 811059)) (node (node (lf 846764701413228684) (lf 17047175226) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738222026797) (lf 8255168603) (lf 3293449)) (node (node (lf 55528894275589) (lf 14362214486) (lf 55528894275589) (lf 55528894275589)) (lf 7084410014100092207262) (lf 1013430876934635680) (lf 3375445))) (node (node (node (lf 918820095555379332) (lf 12885426183) (lf 918820095555379332) (lf 918820095555379332)) (lf 95119232770189) (lf 1695949) (lf 62129722712165)) (node (node (lf 12282224791) (lf 116559775957036) (lf 12282224791) (lf 12282224791)) (lf 4094074917) (lf 12544200349672429617172) (lf 8389615723)) (node (node (lf 12819095703) (lf 14227767363) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 68725987057749) (lf 3178785)) (node (lf 125906229436549) (lf 565315) (lf 13134568226422340206628) (lf 3318163)))) (node (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (lf 8486285992611741450374) (lf 125907571875973) (lf 131407277777063)) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 663631) (lf 138554371571884)) (node (node (lf 50031738707987) (lf 138550545711156) (lf 50031738707987) (lf 50031738707987)) (lf 104465887019158) (lf 118211594469526) (lf 17114710206)) (node (node (lf 123708011454621) (lf 126457259802696) (lf 123708011454621) (lf 123708011454621)) (lf 103915996946589) (lf 139103322218653) (lf 3326269))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (lf 1044928033423917192) (lf 8486466157489704943750) (lf 62129454243881)) (node (node (lf 1543675923) (lf 17046929436) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 123709085524113) (lf 111225344864161882050265136)) (node (node (lf 18143888187405) (lf 17047142454) (lf 18143888187405) (lf 18143888187405)) (lf 94905178124558541550665770) (lf 15101272279) (lf 3252619)) (node (node (lf 12013854883) (lf 16913129596) (lf 12013854883) (lf 12013854883)) (lf 106115691372719) (lf 1843297) (lf 3457353))) (node (node (node (lf 13490266249) (lf 3383707) (lf 13490266249) (lf 13490266249)) (lf 33538393350181) (lf 128107668971721) (lf 128108474212521)) (node (node (lf 46732801187861) (lf 11275206696) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 14430134419) (lf 1859763)) (node (node (lf 990895282651873420) (lf 12885549120) (lf 990895282651873420) (lf 990895282651873420)) (lf 33539064504349) (lf 14832853203) (lf 3244303)) (node (node (lf 99517413499043) (lf 15033303136) (lf 99517413499043) (lf 99517413499043)) (lf 8657575997) (lf 6778806307) (lf 3490133))) (node (node (node (lf 385041) (lf 1105999) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 1794243) (lf 59930565189677)) (node (node (lf 118209782145171) (lf 11543642156) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 118761551708356) (lf 8255135803)) (node (node (lf 53328528793629) (lf 15033172035) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187765) (lf 68725987057693) (lf 3309863)) (node (lf 8412526040113757855876) (lf 1614019) (lf 130307497681093) (lf 3440993))))) (node (node (node (node (node (lf 1106053) (lf 3375461) (lf 1106053) (lf 1106053)) (lf 88858040197222780681601030) (lf 55530505183301) (lf 1062977070778040484)) (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 5167947789) (lf 68727060930605)) (node (node (lf 14563860617) (lf 105565196386356) (lf 14563860617) (lf 14563860617)) (lf 103366241173668) (lf 103367511432038939215151126) (lf 14020088513050138345532)) (node (node (lf 53330676293649) (lf 1597552) (lf 53330676293649) (lf 53330676293649)) (lf 103916399665309) (lf 123709890978005) (lf 3440943))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 7822338331541218279556) (lf 1071984270166999238)) (node (node (lf 10805715085) (lf 10469531676) (lf 10805715085) (lf 10805715085)) (lf 16040583343) (lf 1695943) (lf 13503516619794991923246)) (node (node (lf 120409073885339) (lf 13087719478) (lf 120409073885339) (lf 120409073885339)) (lf 450613) (lf 53332287348809) (lf 70926889525345)) (node (node (lf 8265006124671624773776) (lf 14228774996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808194401632412) (lf 9298167940976811344076) (lf 3522881))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 32438613270563) (lf 48933703852101) (lf 62129454227497)) (node (node (lf 10403111059) (lf 105564391079976) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 5839167571) (lf 974947)) (node (node (lf 85837127663781805736230924) (lf 13893058618) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 855787295844221098) (lf 15101272265) (lf 3416479)) (node (node (lf 55528088969251) (lf 125358553464916) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309487) (lf 106390194929469984315408416) (lf 3293515))) (node (node (node (lf 95117487743109) (lf 11543085063) (lf 95117487743109) (lf 95117487743109)) (lf 59926403915789) (lf 8560262142083443769480) (lf 7449976939)) (node (node (lf 47830836371475) (lf 102266124582956) (lf 47830836371475) (lf 47830836371475)) (lf 12282388643) (lf 51132995624981) (lf 974903)) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (lf 35738221977645) (lf 53332555817045) (lf 3195157)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 106115691323553) (lf 15369789603) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 55531042021381) (lf 1062977070777794724)) (node (node (lf 1433735) (lf 917511) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 14027432077) (lf 68726792233005)) (node (node (lf 118757994446984) (lf 12080242740) (lf 118757994446984) (lf 118757994446984)) (lf 3691307031) (lf 119311441748167) (lf 16980476092)) (node (node (lf 12953329823) (lf 2080963) (lf 12953329823) (lf 12953329823)) (lf 139100906021021) (lf 121510733455517) (lf 3473717))) (node (node (node (lf 882795696314450053) (lf 3457393) (lf 882795696314450053) (lf 882795696314450053)) (lf 128104447402121) (lf 56630687899719) (lf 1908841)) (node (node (lf 11879456905) (lf 13892812828) (lf 11879456905) (lf 11879456905)) (lf 62125695688749) (lf 62128917192777) (lf 139654017433774)) (node (node (lf 981886983952629915) (lf 116560447045686) (lf 981886983952629915) (lf 981886983952629915)) (lf 532533) (lf 6510288981) (lf 8657969217)) (node (node (lf 3422871587) (lf 15301640271) (lf 3422871587) (lf 3422871587)) (lf 35738356211743) (lf 9298154428528259072156) (lf 3162439))) (node (node (node (lf 110510650499205) (lf 3375485) (lf 110510650499205) (lf 110510650499205)) (lf 102815948431523) (lf 99135754527527676485877768) (lf 7584161865)) (node (node (lf 14161240211) (lf 11274936360) (lf 14161240211) (lf 14161240211)) (lf 797232803100295312) (lf 5839151123) (lf 1007699)) (node (node (lf 121508719730843) (lf 125356808634426) (lf 121508719730843) (lf 121508719730843)) (lf 855786745484361882) (lf 6241869907) (lf 3383707)) (node (node (lf 55528088969221) (lf 123159664394326) (lf 55528088969221) (lf 55528088969221)) (lf 140200551866527) (lf 123709823844512) (lf 3260753))) (node (node (node (lf 95118293049477) (lf 12214255623) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238057828838834188) (lf 876623) (lf 7449960491)) (node (node (lf 10671546515) (lf 109962706092076) (lf 10671546515) (lf 10671546515)) (lf 6863008549520194945170) (lf 12544200349672429731908) (lf 974953)) (node (node (lf 12819112095) (lf 17047224384) (lf 12819112095) (lf 12819112095)) (lf 68723839311917) (lf 51133398294557) (lf 3227927)) (node (node (lf 99517413499013) (lf 16912449648) (lf 99517413499013) (lf 99517413499013)) (lf 106115624304800) (lf 57731139264581) (lf 3244383)))) (node (node (node (node (lf 1597603) (lf 3506535) (lf 1597603) (lf 1597603)) (lf 127005875298467) (lf 125907840344261) (lf 108203214755541699262988326)) (node (node (lf 1187857) (lf 2080775) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 15906611405) (lf 139104127393965)) (node (node (lf 32437673631771) (lf 123157382692916) (lf 32437673631771) (lf 32437673631771)) (lf 105015642742935) (lf 118761685926038) (lf 2089198)) (node (node (lf 12953329821) (lf 117661166649416) (lf 12953329821) (lf 12953329821)) (lf 106115557073053) (lf 123709890928797) (lf 3277113))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (lf 792726454291169416) (lf 127008023060679) (lf 57731273498665)) (node (node (lf 14027202705) (lf 125354795368476) (lf 14027202705) (lf 14027202705)) (lf 35737416605713) (lf 101553901283135817486237712) (lf 70926084202577)) (node (node (lf 18143888236557) (lf 126456051843126) (lf 18143888236557) (lf 18143888236557)) (lf 1531963) (lf 119311441764553) (lf 3187075)) (node (node (lf 12013838499) (lf 917583) (lf 12013838499) (lf 12013838499)) (lf 106115691405487) (lf 53332690001951) (lf 3342663))) (node (node (node (lf 11342585993) (lf 3473789) (lf 11342585993) (lf 11342585993)) (lf 1417261) (lf 128106595147913) (lf 128108608659657)) (node (node (lf 46732801122323) (lf 123156577386536) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 14698586323) (lf 679987)) (node (node (lf 990879889489084556) (lf 12885450816) (lf 990879889489084556) (lf 990879889489084556)) (lf 35738222026781) (lf 6376087579) (lf 3326217)) (node (node (lf 95119098552483) (lf 138552827412566) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751483038) (lf 1859683) (lf 3391829))) (node (node (node (lf 918828891648401540) (lf 12886007872) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739125901) (lf 1679555) (lf 68727060930667)) (node (node (lf 14429708439) (lf 117659287601196) (lf 14429708439) (lf 14429708439)) (lf 4094074901) (lf 119311307530437) (lf 8389615707)) (node (node (lf 855771900802187414) (lf 14228676692) (lf 855771900802187414) (lf 855771900802187414)) (lf 68723570810909) (lf 53332555767837) (lf 3326241)) (node (lf 6641602578041397330052) (lf 581699) (lf 13134550210374361710628) (lf 3342687)))) (node (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 125908377247941) (lf 128108608413863)) (node (node (lf 5436088337) (lf 98966515908636) (lf 5436088337) (lf 5436088337)) (lf 12819226795) (lf 647239) (lf 1957999)) (node (node (lf 87421711769747) (lf 17047126068) (lf 87421711769747) (lf 87421711769747)) (lf 100617260679318) (lf 1777753) (lf 17114710206)) (node (node (lf 12953329809) (lf 13422690376) (lf 12953329809) (lf 12953329809)) (lf 139100905971885) (lf 139103053717709) (lf 3350935))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (lf 1044931881915957384) (lf 1646665) (lf 7047274569)) (node (node (lf 1812111379) (lf 94569274638376) (lf 1812111379) (lf 1812111379)) (lf 91880723694654925561987088) (lf 1008921229322191048) (lf 111225898279995991998988336)) (node (node (lf 51129237020685) (lf 105565599039546) (lf 51129237020685) (lf 51129237020685)) (lf 94905178124558541550665754) (lf 14564384969) (lf 3260675)) (node (node (lf 15235080355) (lf 2080847) (lf 15235080355) (lf 15235080355)) (lf 106115691372703) (lf 53332689952801) (lf 3490121))) (node (node (node (lf 7379454313395251101828) (lf 10469212167) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26941055082509) (lf 8560262142083443769540) (lf 128108541542600)) (node (node (lf 46732801122309) (lf 138549740404776) (lf 46732801122309) (lf 46732801122309)) (lf 12550840499) (lf 14698569875) (lf 1728691)) (node (node (lf 990895282853224588) (lf 13893107776) (lf 990895282853224588) (lf 990895282853224588)) (lf 68723570860085) (lf 14832853147) (lf 3260687)) (node (node (lf 125905692565667) (lf 138553498501216) (lf 125905692565667) (lf 125905692565667)) (lf 8657575985) (lf 7181492323) (lf 3539285))) (node (node (node (lf 647185) (lf 1695879) (lf 647185) (lf 647185)) (lf 8707655931444491223180) (lf 119860593524930) (lf 68726792478765)) (node (node (lf 118209782210711) (lf 138550008840236) (lf 118209782210711) (lf 118209782210711)) (lf 103915996995749) (lf 120960574963908) (lf 2072701)) (node (node (lf 53330676293663) (lf 15033983072) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187757) (lf 68725718556749) (lf 3326247)) (node (lf 1368103) (lf 1630403) (lf 125909316706469) (lf 3473761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21c44fac32b10ed 0x24d4321893893ef 0x190c31989ea93f3 0x278c31c89e493d7) (w 0x18e449c49e393d6 0x14a44e249eb926e 0x14ac4cc49fb9386 0x14cc4cb49fd939e)) (q (w 0x170a4fec9fd0a52 0x171a4ffc56b0b66 0x18522bdc4ad0af6 0x942102c2050d46) (w 0x85411f4a01836a 0x267410a88cc9407 0x1e22502c6330c96 0x20fa3c4c7591096))) (q (q (w 0x28264288a0790a6 0x1e32505c6f90e05 0xe5438747498e92 0x28362ca870c8f1b) (w 0x11cc39d883b0f89 0x22c1ea4a0f800a 0x214c3eb4a118112 0x1e9e3a687a69427)) (q (w 0x1e3c50ac8311019 0x1439e873a8f1f 0x1ce4426875a8e7b 0x17aa50bc005010a) (w 0x4c0fd45eb8372 0x21743ca4a198012 0x204e42e88128f2b 0x137c3704a1b900e)))) (q (q (q (w 0x287e4298850943b 0x2523a5c74b0fb9 0x87a510c193034a 0x15f42e14a238376) (w 0x2143a28762944b 0x1d8e41a86d88e8b 0x2523a7c74f098a 0x7141204a278342)) (q (w 0x28ae2c187049453 0x1e42516c4d909f5 0x21744274a2f8e96 0x1b6438288351463) (w 0x28d61e0871a9467 0x1e4a51bc4d50a29 0x162c23f4a398e9a 0x135428b458b8b36))) (q (q (w 0x28f617480189477 0x28fe17182e10031 0x1854520c8131079 0x179432c86289487) (w 0x291e26c86e0948b 0xcfa524c8431081 0x3c418e4a4b8226 0x293e1718302949b)) (q (w 0x1fea528ca1f1055 0x29564288a5390a6 0x200c4004a578b86 0x1b823d2c7a51003) (w 0x125c34e4a598bce 0x1d6c42687c294b7 0x1a8452ec08508e6 0x6e43704a5f8d46))))) (q (q (q (q (w 0x19740f5823c8373 0x298e2a2810c94c3 0x299646381a311ad 0x299e2a381a3021d) (w 0x62534c3950e21 0x202a4a0c94110e6 0x13640684a6b9086 0x25de4bb801894db)) (q (w 0x20fa537c1e311f5 0x1a4c3874a719426 0x23f4163896a94e7 0xb1c0f1823694eb) (w 0x294e52987d694ef 0x29e62bb852f09e9 0x29ee29284c709e5 0x1c3a53ec6db09f9))) (q (q (w 0x10aa53fc6930732 0x2a0623384650912 0x1c6a541c4d709f5 0xb841804a858776) (w 0xde41b08952950f 0x2a2e0ec83009513 0x20ac546c8531011 0x2a4636185fb151f)) (q (w 0x2022549c2c50129 0x20c43c14a07940e 0x1d343b9478390ae 0x129425384668e9b) (w 0xb14108823e8ee7 0x834173831e952b 0x2a660b78094952f 0x200c42c4a9b8532)))) (q (q (q (w 0x8341738318953b 0x2a861de8320953f 0x20c43ed4aa38422 0xee404a4aa5901a) (w 0x2a9e3fd85c68773 0x1192554c78f0bed 0x64555c3fd07fe 0x176431985f6955b)) (q (w 0x2ac620c860a955f 0x215a559caaf12cd 0x1e0c3814ab59062 0xba418e478384e2) (w 0x2ae6312871e956f 0x185a55dc6f90e09 0x83400c4a1b9436 0x2afe26c84fc957b))) (q (q (w 0x2b064228a15155d 0x1bca561c4370a31 0x2b1e3a38ac5907e 0x130a3dac8230f69) (w 0x1dcc2328467082e 0x2b2638d89e08ee7 0x8f2565c39f0601 0x12443864acd842a)) (q (w 0xf4c18e4acf8926 0x2b4e0ee8aca95a3 0x7c456ac6930c0d 0x2b660ee830695af) (w 0x8f256dc5e50c09 0xa7c04a4add83b6 0xbb4175801895bf 0xd9c1b588fe95c3)))))) (q (q (q (q (q (w 0x2b96108809495c7 0x171a573c3b50639 0x902574c7270aea 0x252575c23f0366) (w 0xfbc576c3c3078a 0xd9c1a988e695df 0x2bce1df83ea95e3 0x2bd62d1839b0e21)) (q (w 0x2a9a57bc3ab07c1 0x1a2c38447478e8e 0xf1c18c4aa786de 0xf2c18e4af98422) (w 0x2bf6160809495f7 0xd241a6816f15bd 0xb141f64adf82d6 0xede1db83b895ff))) (q (q (w 0xee617283c90639 0x2c062d184d509f5 0x8da581c72f1121 0x48404a4b0583ae) (w 0x28f61738a3c960f 0x2772584c71b12dd 0xf2c4b74b0b8e42 0xf341e78094961b)) (q (w 0x2c4631786f2961f 0x1c7a589c2c707e5 0x5bc5644b158536 0x7ac1824ac98322) (w 0x277c1b788f8962f 0x2c6e1aa89529633 0xd2258ec3c7068d 0x1f0c2394b1f870a)))) (q (q (q (w 0x2c8620c86048f87 0x2c72583c24d160d 0xf241a44b1d849a 0x2c7658e80950242) (w 0xfca591c24f068d 0xb1c5824b258346 0x2c9e42187d8960b 0xa6c11f4b2990aa)) (q (w 0x6644b24b2b854a 0x26c2254b2d832e 0x131c2834b2f889a 0x199c33585f29663) (w 0x10f432d84389667 0x2cde25986c2966b 0x2b0a59cc5d90be9 0x1f042394b3b81f2))) (q (q (w 0xa6c04a47378e6e 0x106c23247c18166 0x135c27c4b3d80a6 0x28c65188798967f) (w 0x14525a0c0f50129 0x108c3054b4389b6 0x13543704b4583da 0x106432b860a968f)) (q (w 0x135c27f4b498bca 0x2d3620f84f89697 0x1c0a5a7c1ed0479 0x1a043798b519412) (w 0xb7c1804b538c86 0xfc25abc37d16ab 0x11fa5acc19f059a 0x2c0fe4b5b892e))))) (q (q (q (q (w 0x21743f041f983f2 0x2d2e2c68b4a83fb 0x17d45aec6cd0e05 0x2026404885116bf) (w 0x18aa5b0c6590471 0x2d8e2f284370cae 0x42a5b2c0f9063d 0x6445134b6781f2)) (q (w 0x124c01384268323 0x7b411e86070c16 0x1b342fa4a27968a 0x10743054b698e0e) (w 0x2db60b8813096d7 0x95614e81bb04a9 0x1832039c0730505 0x83418d4b6f883e))) (q (q (w 0x2dce081823696e3 0xd0a5bac2ab07d5 0x181a5bbc1130486 0x3e418e4b798cb2) (w 0x2df637189ec96f7 0x2dfe296840909e9 0x2dfa5c0c6850be9 0x2db25c1c0dd0aee)) (q (w 0x19142fd4b6d818e 0x3e428c4b858812 0x2e262ec85f2970f 0x11ca5c5c72f13e1) (w 0x1b9c49e4b8d8f8a 0x2e4607e831e971f 0x18325c9c4af0b8d 0x7c41834b95892a)))) (q (q (q (w 0x2e660f58300972f 0x2ce25cdca7109e1 0xc6a5cec6f3140e 0xa541294b9f842a) (w 0x2e8e3d383e09743 0x2143e5884b0eb1 0x1e3e3c782fc8eb3 0x2123e5c3950605)) (q (w 0x1a04381475b8eb6 0x2e9e1c88300974b 0x17cc406cab51019 0xafc3c48084956b) (w 0xb2c16180948f13 0x2eae21786169753 0x1c0c5d6ca510d85 0x2ec653585f2975f))) (q (q (w 0x1c1c5d9cb2909e1 0x1014339860c976b 0x2ee62048b88976f 0x13c25ddc6cf09e1) (w 0x17845074bbd8aea 0x17423245e18bbe 0x2f061c98308977f 0x2f0e18286df09f9)) (q (w 0x2aea5e2c3591415 0x2ca43824bc786be 0xa8c54c4bc9977a 0x158a54cc31f063a) (w 0x19444f84bcb8b1a 0xb7c1c28306979b 0x1f263e48472979f 0x1c125e8c2150641))))))) (q (q (q (q (q (q (w 0x23825e9c6f90afa 0x2f5e0288bd58666 0x247c49e8a3f0639 0x22644c7832f0656) (w 0x5b40c7896f17ae 0x28bc2784a3f82de 0x2f5e1b4891e945f 0x1b823a3c74710a1)) (q (w 0x3942844bd98bd2 0x2f76198890697b7 0x2f7e42088431059 0x8fa5f0c3271245) (w 0x3740c44be380ba 0x1b9432186f297cb 0x2fa60e2830897cf 0x20ec3d64beb8bea))) (q (q (w 0x212c39a80048f5b 0x1a40ca815e8e6b 0x1b9439186f297db 0x13342d9850497df) (w 0x2fce02e824097e3 0x2fd616a835f05f9 0x70a5fbc05b047d 0xf2c38d4bf9849e)) (q (w 0x2ff6390896a97f7 0x2525ffc68712d5 0x10428e487390e6 0x1545a74c01807a) (w 0x28f407c8439169f 0x179418d83210c56 0x16aa601c659042a 0x24ca2d5c5b108f2)))) (q (q (q (w 0x259451a85b1864e 0x3cc0f68018980b 0x15c084824115d6 0x1aa43144c07859a) (w 0x12bc3614c098426 0xfac49482ab1817 0x5dc084814f00ba 0x302404a83c501ee)) (q (w 0x24d432c85e5180e 0x24c446186870bea 0x24b44388939126e 0x1bfc2d58197124e) (w 0x8ac0a783ea981b 0x3d419081770212 0x2520a7c3c1032e 0xfc10a8057136a))) (q (q (w 0x26d655183210212 0x1a1c60185f513a1 0x25ec4d589d513a6 0x53c4da803d01f2) (w 0xf0437f85ab032e 0xa9430e86ac829f 0x26ae1e0831b0e3e 0x24dc42886e3158d)) (q (w 0x230c34386590e12 0x10dc3b949b59272 0x301c494805d0a7e 0x1bcc498864f13d6) (w 0x1f6427786c9098e 0x21544298843107e 0x230c343870910a2 0x4423b9c8711272))))) (q (q (q (q (w 0x303e20e8c078a92 0xc8401380f9180d 0x301e32b861d084e 0x9c20e82370cc5) (w 0x23c14d82a5147a 0x1c7c4d58c070d5a 0x181c31789b50782 0x169c23e847b0c1a)) (q (w 0x95c52d83310e46 0x1bfc27185ab032e 0x15941ba852f064e 0x26d631789b49357) (w 0x296c4d584910c19 0x4224d5c6ff04ae 0xc8401f8a3d004a 0x2f1c5048bee980f))) (q (q (w 0x28f40f688c511aa 0xb94603803d01f2 0x28243844c118e46 0x23543438bef1827) (w 0xc6c07c822911ba 0x30563178723063a 0x305e23b847d0b4d 0xf4302802d1479)) (q (w 0x1b746088c070c5e 0x1dd63ba8be4980f 0x171c261884b012e 0x10cc255848b0f5e) (w 0x16dc216863908c6 0x2cc42848bef177a 0x1f843fd883f0fb2 0x215442e88531086)))) (q (q (q (w 0x1c2421f884f10a2 0x1a1c37284c70a92 0x218c46e88d50222 0xb446888c9119e) (w 0x6cc00c81ed004a 0x39401e80f901e2 0x301c18e831b182a 0x14bc198872306ea)) (q (w 0x95c52d8c170aca 0x303a5f2c6ff09c6 0xa5c10e4c07804e 0x15240a9865d07d6) (w 0x65c6038111005e 0x8bc0298662981f 0x64603860f181e 0xc6c01e80f901e2))) (q (q (w 0x1b742f385e5063a 0x305c1e08be51356 0x16ac0cb825714b6 0x8be60286ff09c6) (w 0x27ac49b86e30de5 0x1bcc3638c0c8cc7 0x1c8c331861117de 0x212c3ba85c697cb)) (q (w 0x10cc23187af0956 0x14245de85b7085a 0x24c404b84c71662 0x39407780f3012a) (w 0x193c494805d0212 0x1dcc2028be50dde 0x26ac0ed81ed0032 0x198c30885e51812)))))) (q (q (q (q (q (w 0x20ac41f87d91016 0x214c42187e10ff6 0x213c428885510ba 0x230c4da86870e12) (w 0x24ac49688711272 0x1c8c117886f124a 0x16ac0cb8c170662 0x14bc19386ff09c6)) (q (w 0x8be2b28375180a 0x20ac41f880b17c9 0x202442a88531086 0x27e449a86870e12) (w 0xc9c19887231272 0x17d2331c56506ea 0x53c46e88d90d0e 0x1c1442a88431016))) (q (q (w 0x1bcc36286c70dc6 0xdd4198872317de 0x27920a7c6630aca 0x14223b9c68b0d0e) (w 0x27542168775898e 0x1b7407280f90c56 0x237410a831b0642 0x3d416680948f5f)) (q (w 0x1741908a95047e 0x22344d8899b042a 0x1ebc321864f11b2 0x53c31786ef13c6) (w 0x217442987e1107e 0x1dcc384884f10a2 0x138c11786630782 0x14bc198872306ea)))) (q (q (q (w 0x8f20a7c565180a 0x193c10a899b00ba 0x8be4f2862f13c6 0x1bcc17c86c909e1) (w 0x1f644288853107e 0x27e2331c8551086 0x1c24331822f064e 0x1c8c1ba877311b2)) (q (w 0x7440e2852f0662 0x1c1436784ee845f 0x210c42988550fae 0x1c223d7c841107e) (w 0x13d434387dd153a 0xdd419382f91272 0x183c20287230a5e 0x26d23ebc22f038a))) (q (q (w 0x1c8c1ba87d7064e 0x1f5e117852f0662 0xe0418d822d07d5 0x1a1c46e895105ca) (w 0x18bc3318bc70e12 0xa9411c422d86ea 0x224460186ad0536 0xbe427a47dd91ba)) (q (w 0x1c2442a88430fb2 0x11ec38f87dd0d0e 0x183c20284910b4e 0x8bc3eb83c1045a) (w 0xdd40cb814f038a 0x14bc19887230b56 0x296c60b8565180a 0x53e37f84e304ae))))) (q (q (q (q (w 0x190c2fa86c70de5 0x179432c8604845b 0x1b8c2778969080a 0x1c8c29786f30d92) (w 0x2a40898154845f 0x1f0416a86f9067e 0x8fc49f83a5012a 0xeac1e583d30c52)) (q (w 0xc9c4918c03042a 0x256c2f2805d1812 0x18bc31c864f12d2 0x95c37f82f1045e) (w 0x21dc4af8331118e 0x20fc427885d0f32 0x210c3ec885110a6 0x1c8c343870910aa))) (q (q (w 0x744116422f86ea 0x20fc405822f12ce 0x214442a88531086 0x53c4b586870e12) (w 0xdd412b856514b6 0x3014391852f0b56 0x53e37f84e3182e 0x8be36386ef0be9)) (q (w 0xe9601e803b0211 0x2523ebc63f12d1 0xfc41e183c5074a 0x202602b80b88fbb) (w 0x1f74405c3271259 0xeec1d481531012 0xbc40d183f107e6 0xec08747dd8dfe)))) (q (q (q (w 0xc9c43849ab807a 0x26d60fe883c9363 0x202c4fccaed0e35 0x2f843ee82cd1362) (w 0x4423eec14f04ae 0x12944fc480b80ae 0x172c5f089ab1016 0x172e0a787dd0b92)) (q (w 0x1f763728b6712c5 0x1744d5c0f9021d 0x68436f8a989363 0x17407c810f0a2e) (w 0x14c4292895b12c6 0x296e43b895f0a3e 0xb4454ec4bd0ba5 0x151c604823f0322))) (q (q (w 0x256c2f2821500ba 0x18e4327896712d2 0x20fc379862f0c86 0x1a1c384885110a6) (w 0x257c12b896b0e42 0xf4c04a4be590ee 0x3c455e4c0587a2 0x28f4602831d0636)) (q (w 0x2f9255ec05700a2 0xc7a5f2ca5b0aca 0x854603c5170dbe 0x258c4b4853d01f2) (w 0x28d45f286e50dc6 0x2a4e1668a9297cb 0x53c1ba8be50b95 0x172e19888c6829f)))))))) (q (q (q (q (q (q (q (w 0x21ea5f2c14f146a 0x230a606c8650caa 0x2f94607c3270662 0xef404a414f829e) (w 0x2d9c6074be5877e 0x24f2608c5470346 0xc9c02e8a6701f2 0x18aa533c14f1822)) (q (w 0x179404a8627054a 0x236446d842d01ea 0x17402c8509181e 0x18e4085811101ca) (w 0xcc43798be70c5e 0x276437284c70a4a 0x151c44c89c114ce 0x21743f0814f0346))) (q (q (w 0x2144429883f109e 0xdd439086870e12 0x122c22f47e18aca 0x1f844b7445f8922) (w 0x18e44f647e1829e 0x20fc37285250de6 0x1a1c384885110a6 0x43a533c3750e42)) (q (w 0x236c07c853f00ba 0xc9c31c89eb13a6 0x214c41f83310de6 0x1c84343870910a2) (w 0x18e44b448db86ea 0x20fc46d86f3032e 0x1a1c384885110a6 0x278429783750e42)))) (q (q (q (w 0x145246dca6716fa 0x117c2d389eb8aba 0x196c4ec853f086e 0x1f840a785ab11b6) (w 0x23842b286ff09c6 0x25222fc14f0662 0x300c0848a6782ea 0x27a40cb8a95059a)) (q (w 0x8fc4b789c11132 0x24f4470805d042a 0x1bcc5f383270c5e 0x117c37285250662) (w 0x1f842d58c1711b6 0x20fc0a784e30dfe 0x1a1c384885110a6 0x117e2b283750e42))) (q (q (w 0x179410a84390c55 0x233443d892912e2 0x18bc327899b1326 0xcc43798be7064e) (w 0x20fc28186e50a4a 0x1a1c384885110a6 0x268a3f0c3750e42 0x214c41f86f30c9e)) (q (w 0x1c84343870910a2 0x28f418f48db86ea 0x4244708051042a 0x3e445e81970662) (w 0x22644ec893d01ba 0x1b9c278896f131e 0x210c3ec88db0d92 0x1c84343870910aa))))) (q (q (q (q (w 0x268a3f0c7e106ea 0x1f863f088db8a62 0x264e31c864f1339 0x2df44c988db0de5) (w 0x214c41f845f0fc2 0x1c84343870910a2 0x27c40a783750aca 0x68c2d5414f829e)) (q (w 0x3c4084445f832e 0xc6c07a8ae48fc3 0x2b1c42848db863a 0x1b5c17984f09327) (w 0x267626384f085e7 0x18260f385e50c11 0x17da563c0f30a2d 0x24e2572c6d309d2))) (q (q (w 0x30563908c11864e 0x16ba215c3fd0855 0x306605c849900d2 0x306e37286e71261) (w 0x307623a847b0b4d 0xa0260fc55f0691 0x14944e74b07960e 0x117c1f94c218a5e)) (q (w 0x308e1cb86ff09c6 0x309637f84e30b56 0x309661282c7181d 0x1d7a613c48b0985) (w 0x30945f0475f9046 0x30a619388e4984b 0x2a72612c14f184a 0x42a54ec54708be)))) (q (q (q (w 0x11ec2d74c2b81ca 0x27041db447588ea 0x10dc28d43b78776 0x21e443f847e88f7) (w 0x15945e389548b5f 0x21fe504870490f3 0x442616c0f70a35 0x117c6078c2f80ba)) (q (w 0x30c637f84e30a8e 0x30ce493892d0b15 0x30c65f08c311849 0x30d6298852f1331) (w 0x198c61bc64f1271 0x30ee2af81549873 0x303a61ecae509dd 0x138c22f837f1626))) (q (q (w 0x30e417e4b138dfe 0x1e4c61988a101ba 0xd7c5e3885b0f52 0x14c4589892105aa) (w 0x15945f083271252 0x228a589cc251862 0x2c4a612c37706be 0x2c4e0a78c29182a)) (q (w 0x259a60ac0251831 0x1924601c9691806 0xa0a60cc8770c7e 0x2bc0174c15982a) (w 0x12442458c1504e6 0x53409285a70032 0x307c1278b5b0296 0xf2c1a38349163a)))))) (q (q (q (q (q (w 0xe2c1728c1d182e 0x138c589887712de 0xb9458e414b8dfe 0x196c501414d8716) (w 0x122c25f87170d5a 0x301403481951012 0x305c60e8abd07a2 0x1b8c31c86f28b4f)) (q (w 0x25bc2d3871a9407 0x4222d3c6ff10ee 0xc7c51e8b1d80a2 0xb2404a818b01ea) (w 0x25a410a85a70582 0x20fc19888c71406 0x24fc5e3885110a6 0x14bc391896b0296))) (q (q (w 0x2c4c2b2887712ca 0x1bfc2718c1d182e 0xfba2d3cc230297 0xcc44328be508be) (w 0xe5c2d382c70596 0x138c37f8c1d0296 0x2824380414b9626 0x280c5a98c028b4f)) (q (w 0x1c8443b895f12b2 0x1f7429e896296b7 0x30144b747dd8dca 0x21dc4af8b131807) (w 0x25644af858a982b 0xf044f8458b8296 0x30761e08954982f 0x307e1cb819d07e5)))) (q (q (q (w 0x2f92439c94710e5 0x308e1e088991382 0xb9401e803f0631 0xfba618c873012a) (w 0x67460f82cb1846 0x1c6c4aa4c1f872e 0x30e607c851a9867 0x162a61fc71b13e1)) (q (w 0x52e589814b183e 0x2c422c5cb0d1625 0x79c4298241107e 0x2d4c5e3896710a2) (w 0x15c52d896b0e42 0x1be445283770aca 0x16ac3ee858b127e 0x2c4c37f84e30296))) (q (q (w 0x138c23a8b131806 0x162e37f814b10ee 0x64452dc3d112dd 0x162c2e54b1190ee) (w 0x11d42d58b131622 0x162e0a586ff09c6 0x172c2c582c91829 0x43c07c89628b17)) (q (w 0x1c1260ac51f0a4a 0x162c5844bb39766 0x2c2639089f08b17 0x14c4327866305f9) (w 0x22f44d182d501ba 0x1ea43c989f112aa 0x2c2443c8c1f90b6 0x138c2d58565153a))))) (q (q (q (q (w 0xed461283c10dfe 0x117c1d2847517ca 0x238223ac4e30dfe 0x11d41f845ab8662) (w 0x117e37f84e308be 0xb2c611871b0b55 0x52c2c5845f058e 0x28d4480414b9626)) (q (w 0x11d639088fc88bf 0x2c4c0a5845f11d1 0x137c068414b829e 0x6423f812101de) (w 0x9341278ae1012a 0xa0c13e807300de 0xe2c14180690716 0x53e570834680e7))) (q (q (w 0x2fb2127c06f04ee 0x2c1c0ad42778716 0x9d40a7415b8716 0x1cc13b815b00de) (w 0x1e7c40240738716 0x53e00285e30e86 0xd220adc85d0ec5 0xe2c1274125824a)) (q (w 0x2f82039c07302be 0x25640a58073161a 0x1ce1c5887712be 0x25a42638b9b1405) (w 0x15c10a8963182a 0xc7446d831b01f2 0x37419888c7161a 0x25ac03988a50b06)))) (q (q (q (w 0x2f84172887712be 0x93e0ca814c80e7 0x101431787af0de5 0x1b940f2802f0482) (w 0x3c410689630032 0xc6c05380ad01f2 0x14bc58688db063a 0x160c172895912ca)) (q (w 0x257c43b824f114a 0x6441e388da84eb 0x22941bb82750342 0x1cc19888c7049e) (w 0x2f84172887712be 0x1a4601407397fa 0xc8a13ac157049f 0x44c13a42779572))) (q (q (w 0x257c0a583ab067e 0x1be416a8be110ee 0x213c42e879906be 0x44e4b28575178e) (w 0xcc44638b5b12d5 0xc8e07c810884eb 0x1b944b78963157a 0x214c41f811304ea)) (q (w 0x25942ba8bc710a2 0x2f8443b895f12b2 0x1cc49f835f0df2 0x9fa089c331118e) (w 0x90c33981c5049e 0x1e4c19e870317ea 0x210c3d4879910aa 0x20f4420884910ba))))))) (q (q (q (q (q (q (w 0x1be416a887712be 0x256a127c3ab06be 0x8e45f982150fae 0x9d63178331118e) (w 0x3c44ad85470215 0x75c4b380190c92 0x256413a81e703ca 0x117e19888c710ee)) (q (w 0x1b6439d81b10009 0x37c06b84e71076 0x19a4239824f0f8a 0xeac19f833d0aa6) (w 0xb544ae895710ea 0x20f442e88350f32 0x2154382857f0e06 0x1be41af88411086))) (q (q (w 0x55c5bb827e8363 0x21dc4af88da849f 0x178e037824e8b17 0x28f42c58069049d) (w 0x52c5fa81c50bc6 0xb545f0887712b2 0x1cc49f835f0df2 0x7942f1424f8ce6)) (q (w 0x25a410a831b147a 0x35c27386d90bc2 0x6c42b6824f01be 0x1c14381857f0ce6) (w 0x1e6441a88550f26 0x212442e88430f52 0x117c379883d1082 0x21d40a581130fba)))) (q (q (q (w 0x21dc4ae895712b2 0xd7c37c82d517c2 0xcc44638073127e 0x71413a86628227) (w 0x216c3d4879317ea 0x22942c180dd178e 0x24fc5f081130363 0x1744ad411380e6)) (q (w 0x44c2988c15049f 0x44e5f08331118e 0x9d643b895f1805 0x18bc60c824f047d) (w 0xc82127c95f12b2 0x93c5f7896301f2 0x2144429883f04ea 0x15d404a8bc70422))) (q (q (w 0x257c59681950316 0xcc446381b110ee 0x84458883208363 0x25944b1819101f2) (w 0x231c0d8852f0a4a 0x21dc4af81130662 0x2ff4039893f17c2 0x44e07e831c80e7)) (q (w 0x70a0d8c6d50be9 0xb24601424f8bce 0x21dc4af8331118e 0x25a213ac07317c2) (w 0x214c41f8a0317a2 0x15d4297870510a2 0xc64115810888bf 0x25407a8b1d147a))))) (q (q (q (q (w 0xcc446382c10592 0x2f8443b895f12b2 0x2a6a13ac27500e6 0x62c57e43198166) (w 0x21dc4af8331118e 0x139e03982750166 0x259449f86f908bd 0x2540c882e501ea)) (q (w 0x231c53a82c111b6 0x139c45283770662 0x95c13a80b30632 0x1cc5f0887712be) (w 0x21743cc407397fa 0x117e34f861484eb 0x139e325865113c9 0xfca2c5c0571609))) (q (q (w 0x8da2f1c073072e 0x1ce4002473b809a 0x1d7e3af80848e73 0x189a3b1c437177d) (w 0x28a417e4799886e 0xbce37982f30c5e 0xfac1da83bb1279 0x1f16039837f064e)) (q (w 0x2d9a3ebc3c107e1 0x1f5c45e47dd8a7a 0x24a2402c3271142 0x1b24179805d186e) (w 0x1f645fa84f10cc6 0x1ea4421883f0f26 0x214442d885510a6 0xc9c6078921178e)))) (q (q (q (w 0xbcc02e8c1e8cc7 0x1e4c3ec84f10d92 0x214c3d48843107e 0x2f1c428885b10aa) (w 0xbce61289550b56 0xbca2d5cbbb0e09 0x37461286630fae 0x1852179c8050b06)) (q (w 0x173c49946638bb2 0x26c44d14793864e 0x14c428f87d713b2 0x1f7446b47d98a4a) (w 0xcc43c987d911aa 0xbcc292852f0a3e 0x1cc0a585e30f8a 0xbce150825080e7))) (q (q (w 0x10e221dc3ff0875 0xffc21e443987fe 0x178e20185ea887b 0x1aaa2f5c4a90d5d) (w 0xff421446ab8952 0x10961fe84248853 0x27ea270c40109c1 0xfc10f46af9842)) (q (w 0x86e01f821a843f 0x872356c4a90d59 0xa74511421d807e 0x40601e81008f27) (w 0x130a25fc4a5097d 0x129426044c3894a 0x17e01d805e8983 0x2b4a213c3fd084d)))))) (q (q (q (q (q (w 0x12a43e047c585c2 0x1f661e5871e8f83 0x3b2252c4a5184d 0x127425c40ed806a) (w 0x12d624e84b48973 0x10ca218c0390861 0xe421a44338072 0x11e0198046886b)) (q (w 0x1042019c0330091 0xfd4209404987ea 0x104e25085b88823 0x1a9a2dcc4a10b75) (w 0x127425b45bb8946 0x1a9625186a4896f 0x822269c3f909a5 0xd40754209806e))) (q (q (w 0x3ae01b8206806b 0x2982103c6491409 0xb9457c46a780ba 0x20161ff8b348fbb) (w 0x2cf241ac6331671 0x135c5e548418a8a 0x182632c860890a3 0xc72102c6eb0409)) (q (w 0x14a45f746eb85ca 0x26c61e9871a90f3 0x2b7a4fdcaab1501 0xfec2f040938126) (w 0x28160068a268bc3 0x123a1c7430009 0x1d04002473f8e7e 0x1d063ae8084800b)))) (q (q (q (w 0x28a042c7610109 0x1e1c14940a38eca 0x11ce3e384728527 0x156a269c7d309a5) (w 0x1fa42ad475d8fd6 0x1d8640c86708ab7 0x1b62338c81b0ce1 0x20e436c4765906e)) (q (w 0x1d8642e87608db3 0x20ba3c3c8310f79 0x200c3df47bd9062 0x1f1e40187e68f7f) (w 0x1d72051c8030145 0x214c3b2475d9006 0x1eee42187ba8ecb 0x1e1236cc8430db1))) (q (q (w 0x1ea43c047858f52 0x1ea6425881c8f03 0x1ce23b3c84d0ecd 0x21343e14739909a) (w 0x1ece41d87b28f87 0x1dba3b4c83b0ed1 0x20ec3bd476f9076 0x1f3e41187ce8ef7)) (q (w 0x1fca39fc8230e7d 0x1fd43aa47d38fea 0x163fa80048eab 0x11ca042c7f50109) (w 0x1e7c3ab44738fea 0x1dde3cf87768eaf 0x1e2a3bfc79f0efd 0x1e7c3ce478b8f3e))))) (q (q (q (q (w 0x1d0e3cf87428f3b 0x62201c4030031 0x11dc00c43fd87fa 0x1006200801888ef) (w 0x621ffc3ff0031 0x25cc00c447d88fa 0x1f9e4b880188f3f 0x623f4c8ed0031)) (q (w 0x263c00c47eb9196 0x1fd64c180188fe7 0x62401c8a90031 0x242c00c481992f6) (w 0x20764ac80189037 0x62411c9270031 0x25fc00c482f9316 0x664c380189063))) (q (q (w 0x11fa00ac01508fd 0x5c23f400d801a 0x10c61fb8430802f 0x10d2219c3f70865) (w 0x127c218443587ee 0x10ce24f84328863 0x10ea21ac49f0869 0x129c21c443b894e)) (q (w 0x10f6253843c8873 0xffa23fc03f0f25 0x21f43cf43ff8082 0x129e25388048f27) (w 0x1fa23cfc87b0fcd 0x21943f547e790d2 0x1fae44c87f28fd3 0x200a3f9c88d0fe9)))) (q (q (q (w 0x221c40c47f590c2 0x201644189769007 0x207240cc86d1035 0x21c4411481b90ee) (w 0x208e44a882e903b 0x62417c8891061 0x23404940199122 0x20c63908b528127)) (q (w 0x1b7c17583fd09fd 0x20e600a8804906f 0x13fa094c12908f9 0x14e4080483b8dbe) (w 0x2e32421c1110212 0x1c0c2b885850dea 0x1a0446e484b8e12 0x176c0ad484d91b2))) (q (q (w 0x217602680b890a7 0x21865be82170fd5 0x21de24b849309fd 0x11f2441c49509fd) (w 0xfaa444c2ed05d6 0x3d437548a9858e 0xed41bf83eb1752 0xb241608c308dd7)) (q (w 0x5c406381009197 0x233c4648a16818f 0x276c32588d691db 0x18425880a29217) (w 0x249e04482ce8147 0x25661ab836d11cd 0x182c3038493084d 0x22741aa88a292e3))))))))) (q (q (q (q (q (q (q (q (w 0xae4361495992b2 0x25de15a86c292e7 0x20e24bdc71b123d 0x543fa4839802e) (w 0x544a0497f802e 0x1b6c28a4983802e 0x1f9a4c3c4370c4e 0x10024c5c015002e)) (q (w 0x10426d84dd002e 0x29724c7c51b0a2e 0xb844114a17895a 0x289e1708ad89447) (w 0x206a514c6851709 0x28f600b8015001a 0x5c00a800d1031 0x262e006898a94c3))) (q (q (w 0xace159806104e1 0x1b0a540c71b1201 0xb2c57745bf8b7e 0x344c14a9b87e6) (w 0x2a762ec86169307 0x10ca555c7bb1059 0x112a3d9c7410f66 0xa6c3564ab9885a)) (q (w 0x1a142578a90957b 0xa942f54a91856a 0xc02569c6270c56 0xa8c10e4ad985ba) (w 0x32e06586e095bf 0x2072570c8011065 0x24b400b800d002a 0x2be60e685f495df)))) (q (q (q (w 0x1a44488c91114c1 0x2bf6339870c94c3 0x17dc582ca8d0f71 0x344bf4b07889a) (w 0x257e4af8a3c92ff 0xfcc1f783bf1751 0x2c3638d89cc947b 0x17aa41cc00d1071)) (q (w 0x195c3024b11854e 0x176c2fa4417882e 0xe6451e4b138cea 0x5c00a87e8963b) (w 0x7bc1844b35801a 0x23464688b349673 0x2c4c2fd840d0f85 0x1774572815a966b))) (q (q (w 0x15342784b3d838e 0x12142794b538992 0x100c370448589e2 0xe8444e4b5b8802) (w 0x120427a4b77873e 0x128c36044838906 0x16d42e14b9b893a 0x2f1e16e8302977f)) (q (w 0x2f2e1ca83a11149 0x171a5f7c5670b85 0x71c2fa4bf58306 0x2ff63738902838f) (w 0x62601c6e51661 0x26e400b800d002a 0x20e64d388389373 0x5c00680151045))))) (q (q (q (q (w 0x1d6425a49a7937a 0x1d6635d86c3051e 0xc6a4dec3c10639 0x16ea60ac2dd0782) (w 0x1a0c3e14c19903e 0x184a59acb13166a 0x12143e44c1f8dc6 0x121636786fb0dfa)) (q (w 0xb3a610c3c107dd 0x1a843094b15962a 0x309e26d86e0984b 0x26bc4c0888b14b9) (w 0x179432b86069117 0x71e2ee81c69863 0x30de24e84a30d71 0x31061fc83f509dd))) (q (q (w 0x1702621c2e31039 0x2272622c49d0942 0x1aea623c3930722 0xd7c4834c498556) (w 0x7c45d34c4b86b2 0x17a410b8628974f 0x217c4538a5c989b 0x2e342ee873c90bf)) (q (w 0x179460f89b2989f 0x26ce251849f0bae 0x17ca60fc6d30c2d 0xd945154c518bb6) (w 0x59c2e14a2b8df2 0x1a40af416382c6 0x31562ed8af898a7 0x13ba62bc4cb09e5)))) (q (q (q (w 0x1b8262cc855164e 0x297a62dc4df05c6 0x1b0c35d84b3095a 0x19ae335815a94bf) (w 0x1f9a62ec2dd0609 0x7d43f34c5f949e 0xb8c17081f118c3 0x317a631c3030612)) (q (w 0x317e0f881f503c2 0x319644f839711c5 0x319e47c83971169 0x2eba54dc3911535) (w 0x1c12634c687056a 0x31ae264856d18b2 0x31b62f986d309dd 0x86a637c4090c9a))) (q (q (w 0x18ac313821b854a 0x31ce1c9830298e3 0x1d0a63ac68b15f1 0x2b943e48b3d039e) (w 0x19ec36b86c90996 0x31bc63584ef0d12 0x213c204864d16fe 0x1c1442a8a6b164e)) (q (w 0x1ae20e7c52d0aea 0x1c0a59ec70314a2 0x1a2c63bca1510ae 0x1a7c3094c7998ea) (w 0x31f652886ba98f7 0x182a63fc3931145 0xff2640c41914fa 0x283a641c2e705d2)))))) (q (q (q (q (q (w 0xc7a642c4cd099e 0x19f462a4c8785ba 0xc7410c8b4098ab 0x4025a0cbe50636) (w 0xb945734c898192 0x322e0f18bce95cf 0x492646c1bb04a1 0xbac591412585da)) (q (w 0x323614e8c8c9647 0xa8c647c2a50e31 0x324e0f5860a9923 0x32561b583591209) (w 0x24ea64bc6d910a9 0xff264cc9210df2 0x151427e4c9b8846 0x327e0f58308993b))) (q (q (w 0x18aa650c6df09f5 0xb8464d4ca38bca 0x326e1828bc305c6 0x158a4a3c9471305) (w 0x31ec38b4983819a 0x2b843614c7b9026 0x7644a04ae18b8e 0x6145704ca583d2)) (q (w 0x15dc257852d0e66 0x17cc55284ee95c3 0x1c5c15386ac994f 0xe545e34ca98e36) (w 0x32b616683f29957 0xf0c3564caf8336 0x1c42658c71b0e2e 0x32d634d8cb3892e)))) (q (q (q (w 0x1a1435d4cb78e1e 0x32ee01684269973 0x17e222fc45f0e31 0x12cc50b4cbd8da6) (w 0x32fe20d84fc942f 0x432660c58d09f5 0x113a661c4fd004e 0x13e2662c42d0086)) (q (w 0x131c2824cc789aa 0x294e52984ee9993 0x2b2a65dccbb0c09 0x1a442134ccb83c6) (w 0x33362f3860b0c0e 0x2bda667c39115b1 0x10142f94af782f2 0x1c22669c46119a3))) (q (q (w 0x169c3794cd5901a 0x335e36386cd0b4f 0x29563808a550b81 0x336631d842f089d) (w 0x186201ac0bd0069 0x295c3824cdb83fe 0x131c2ba8bc894af 0x19dc37a87029793)) (q (w 0x31ce16e8c728cef 0x1c0266ec0b508c1 0x2eb43844cdf8d9a 0x17ca670c2b5175b) (w 0x16cc52e4ce38d9a 0x2c142254ce58b6e 0x17ca674c5f319cf 0xb8c4a04b05960a))))) (q (q (q (q (w 0x1b5430b4ceb85c2 0x33be3f6841299db 0x33c6473868b129d 0x27e2679c17907e5) (w 0x2aac3614cf5859a 0x1bd433f87029557 0x1d1e3a3870899ef 0x30e2091c1230ac5)) (q (w 0x338c3814563886e 0x33ee0cb83f299f3 0x26604c809b0d85 0xd441ba8c9f1209) (w 0x2d8c10d879899fb 0x63404a4cff8bca 0x102453d419b8336 0x1852681c0dd1a03))) (q (q (w 0x432143c289050e 0x43a682c11102da 0xf0c38c4d0781ea 0x17d2685c6a91a13) (w 0x1eac0244d0d940e 0xb1c59247358e6a 0x30744904b258732 0x30cc197893f064e)) (q (w 0x3e429c851a983b 0x343e0788a629867 0x254688c0f50641 0x344e16682c517ca) (w 0x17ca627c5db189d 0x1c0a279c4f30da6 0x1c0233dc6f50cf6 0x12a438b4d159776)))) (q (q (q (w 0x16bc1778b5a9a2f 0x346600b8015001a 0x2e52543c1e1150d 0xa8c0e14b958936) (w 0x294c2e04d1b853e 0x22be457897e94a7 0x247a4bfc2df163d 0x27a44d189cd1706)) (q (w 0x76c1ff862a963f 0x2e4268ec5e503da 0x15f452b4b9185d2 0x8e4057823c94af) (w 0x348617383fe9a3f 0x10ea691c1b105f9 0x85c18f4d258c3e 0x15142804d2785ce))) (q (q (w 0x34ae02d82409a53 0x34b62ec86310c29 0x17d2697c39d0611 0x28ca698c5d90c62) (w 0x215453585f909d2 0x1a0469844e98e02 0x34ce51a88bc8bf3 0x206a69ac6d705f9)) (q (w 0x23d269bc2e705d2 0x23da69cc9610572 0xc0a69dc9630572 0x1a7c35f4d3d870e) (w 0x3506179871e9a7f 0x2a2a547ca8f0be9 0x7a43f54a8b85c2 0x2ca45de4d4383b2))))))) (q (q (q (q (q (q (w 0x15d417a82f90e12 0x35160f68240977b 0xd8c4714d4780aa 0xd6c47f4d4986be) (w 0xc7a6a4cd49123a 0x10742314d4b842a 0x307c284405580aa 0x2dc61738b70983f)) (q (w 0xb2402681e50481 0x8e4012823e9a9b 0x1a0463b85f89a9f 0x8441e8831a9aa3) (w 0x8e468f82d09aa7 0x355e1b288a49aab 0x356601e803f063d 0x13f427d84910851))) (q (q (w 0x159466a85f29ab7 0x357627e84fb080a 0x1d1e2be81850e8d 0x357e0ec81e90801) (w 0x13646af86df0609 0x204c35b86129ac3 0x17645dc880719d2 0x29ac63646b78812)) (q (w 0x33a63838855164e 0x358e01e803f0641 0x1a140e8878f1a61 0x1f1e3e3880e8f1f) (w 0x1c3a6b2c027046d 0xf0c0cd4d67873e 0x19c26b4c3f307da 0x33a2338c6a10492)))) (q (q (q (w 0x5d418d4d6b8812 0x102c5074d6d863e 0x17645d54d6f880e 0x61c2e34bab8c6a) (w 0x3f428e4d718962 0x287c3844d7389ba 0x2a7631a8a9c9aeb 0x1a722fcc1c50bf1)) (q (w 0x134120427984f2 0x1a14698404d859a 0x1b7c28a4d7783a2 0x8441e3831a9af3) (w 0x10421c43c785ca 0x1b7c18a851c8873 0x35ee34389e6862b 0x2d3a651c6591945))) (q (q (w 0x79439d4b4f8cba 0x35f6172831a8e77 0xb346954d7f876a 0x360610a8ca29a57) (w 0x27604f809d0d7d 0x1afe2ec86350be9 0x43a209c7f70825 0x360e04480570202)) (q (w 0x112a6c2c80d0e0d 0x1c226c3c4af0c76 0x28fc0d34d898e4e 0x362e33e86a4947f) (w 0xc126c6cd050201 0x1bf40ad4d8f83d2 0x15dc51782fc9b23 0x10c46124a2f81ba))))) (q (q (q (q (w 0x872612c7b70f92 0x1d0c61241bb8376 0x10ea612c4c90996 0x10421e443b8082) (w 0x129e02084a6887b 0x3492675c2df19d5 0x23cc4c54d25807e 0x262e6238c6491e7)) (q (w 0x2e3a049c0890125 0x1494601486190c2 0x105e2f284169807 0x152623c65d1a8d) (w 0x18d45dc40558cba 0x1cee164873a9773 0x31aa41bc2ed106d 0x195c67f4c658dee))) (q (q (w 0x33f61b18cfc98d7 0x34725e9c36517a5 0x14fc59d4cff8cb2 0x28fe0568a3e9677) (w 0x2a62502cb4f1409 0x218c4764a999ab2 0x28e0c180a291db 0x321242fc8ad10bd)) (q (w 0x2c66648ad87f2 0x1cd61fa8734969f 0x1d1a5e4c5211791 0x1b6c27d474786e2) (w 0x33362508ce4990b 0x35ba50bc49d142d 0x194c5484ce587ea 0x1ade31d86b68ca7)))) (q (q (q (w 0x297a4fccd1713f1 0x2e6c3ac4a5f9736 0x1d1e39587468eb3 0x1d62329c1cd0ca5) (w 0x15c0844759806e 0x345e2c6870c9523 0xd2268ec7bf0895 0x75c5fc4d478716)) (q (w 0x173a5fcc2eb0bd2 0x1d5c3db4d6f8a7a 0x70c14f83d69b27 0x2b1a14fcd6d0636) (w 0x2bc5334ac789ba 0xec1f983ef0532 0x16842c78aee8533 0x284c50f8d1494cf))) (q (q (w 0x35ae3458d6a9b2b 0x310a6cbc0851049 0x7343c14c4385c2 0x15d427a47838d16) (w 0x102429884f29b33 0x15d429785a69b37 0x367631986f28b4f 0x194a6cfc4231075)) (q (w 0x4c40aa46538812 0x1f026d0c3e7078a 0x368e38c83ef031a 0xf9c6d08c3b02bd) (w 0x24b449e8d691b46 0x310c01482df10e2 0xf9e1818a4f0612 0x2f02496c3bb068d)))))) (q (q (q (q (q (w 0x167c5774c3b838a 0xb7c1814d698b1a 0x57405380769b43 0x1b143814da382b2) (w 0x32ce659870e9b4b 0x5a6d3c6810bf5 0x1a545b74da98d2e 0xccc4b641df83be)) (q (w 0x2dbe1998bdc8d2b 0x231c5eec32b1185 0x231a6d6cb6f1b57 0x2dbc4608daf865e) (w 0x2fe61078bf89b63 0x24746d9c3271275 0x36de198891a9b6b 0x88a6dcc51f0221))) (q (q (w 0x25ba6ddc28f0512 0x36fe4708dbd8666 0x2526e0c4e711b9 0x27ca6e1cd6d078e) (w 0x1c5c4e04dc58796 0x286c5dc44a98952 0x28da4e0c5d9085e 0x78c1844a1b8a72)) (q (w 0x371e07c851c946f 0x2f3a0c3c1870e89 0xe241814dc983e2 0x3736078831e9b97) (w 0x1a042778b290e01 0x13642004b298812 0x37460f081f51b9f 0xfaa6e9c4d509f9)))) (q (q (q (w 0x1a1c3814dd5832e 0x376621785049baf 0x169a6edc5391935 0x377639086810c86) (w 0xc226efc2c700e5 0x1d0c3db4de183d2 0x12ce2598bf49bc7 0x118a5fac2e516f5)) (q (w 0x10bc6c34de5880a 0x379e1d08bc69b0f 0x22ba6f4c3890e21 0x168e2d1858d0b3e) (w 0x37ae342864715f1 0x37aa6f6c6470be9 0x2dc11f4deb8d8e 0x28542f940b18162))) (q (q (w 0x37c601384289bdf 0x23a26f9ccff16c1 0x2b8e571896d06ea 0x5540af855f0261) (w 0x1b142ba8b288263 0x12a404a455f8d92 0x536254814c812b 0x642510c4a91441)) (q (w 0x12a454c41918952 0x236e25488da9533 0x2c3a576c4a915d9 0x12a46024b0f8952) (w 0xc662548318980b 0x1baa5f2c4a917c9 0x12a400b46eb8952 0x263e254898e802f))))) (q (q (q (q (w 0x2ea2465c4a91195 0x12a400a4ba98952 0x36254800c802b 0x2d0258ec4a91639) (w 0x12a454d4b418952 0x28f62548a3c9537 0x33d20cdc4a90335 0x12a468c4cf58952)) (q (w 0x344e2548d129a33 0x2a4a6d4c4a91b51 0x12a414c4a938952 0x12a62548dc28533) (w 0x200a6e1c7f70b71 0x167c4af4df5802e 0x37e637489d89bef 0x37ee2f281e70c15))) (q (q (w 0x14525c9c7331725 0x19444cf4dfd8a6e 0x106c2804dff8caa 0x233432788dc9c03) (w 0x2bee1728afa9c07 0x167c702c6910e19 0x5400b83fc9c0f 0x108c20f85af1c13)) (q (w 0x7de00681f69c17 0x540068017105d 0x3400a8df49c1b 0x38162cc8e049beb) (w 0x3482095c0cd0255 0x13743704d2185d2 0x384610880949c1f 0x384e10a8d211945)))) (q (q (q (w 0x385632786431335 0x38544f28649133d 0x38362cf8e0c9c2b 0x17945a28e130dc1) (w 0x1a7c3ec4e178cb2 0x1c6c0b9812a9c33 0xf04709831a8257 0x22240954e1b842a)) (q (w 0x381c3708aef10a2 0x386c49d887115ea 0x135432c85e5168a 0x18ac6a78d208257) (w 0x207257ac6dd042a 0x23941dd8bf9024a 0xd441af83751242 0x299c0cd815e824b))) (q (q (w 0x794037827b049a 0x49449088e5058e 0x21c41a8835f06ea 0x1b8c37289d2824b) (w 0x24fc1ae88a48337 0x16442d28aee93a7 0x2fe61a9895294cf 0x353e1b483531145)) (q (w 0x2fe44b649d393a6 0x312c1b5893e97f3 0x18a25fcc2f117f2 0x2282625c62d094e) (w 0x2fb40a64e0786ee 0x2fb6028810c829b 0x42270dc6591409 0xc8418f8af50632)))))))) (q (q (q (q (q (q (q (w 0x13ba70ec051042a 0x387e36484090a5a 0x44263ecc7d0e05 0x16404a4e21832a) (w 0x388602c8e209c47 0xc7410c80f50129 0x38966ac8c050636 0x2652713c04b0221)) (q (w 0x265a714c9c30a4e 0x38a671485210a5a 0x382a2afc52d0abd 0x38ae27d850109ae) (w 0x2b72716c08b034d 0x301446d4add841a 0x85c3154e2f9ab2 0x5361c5814c9c63))) (q (q (w 0x1b74719c6a91895 0x38d610a8e2f012a 0x28343868d171c19 0x16ec00288249c6f) (w 0x16242cc8d189c73 0x38f66598d189c77 0x3400a80170fe5 0x39060ca80949c7f)) (q (w 0x44407b80570129 0x14e45804e438216 0x2b560f38ad49603 0x2b9a722c0f30219) (w 0x9c6ad4ae781f2 0x24a42af892e9c8f 0x63c04a455f926a 0x7cc3064e49833e)))) (q (q (q (w 0x302472141f38846 0x8fa725c5e50cb2 0x344a726c2151a26 0x3d45684e4f842a) (w 0x394e21184fc9ca3 0xc7a51dc0f91475 0x25ba72acca31a42 0x387472a4e57865e)) (q (w 0x2a445f24e55842a 0x395c19888e117a2 0x27645c780f91132 0x8645504be58dca) (w 0x2f9472b8aa19c92 0x2e3c44c89d901f2 0x344c74be58dca 0x1040c88d6f0b32))) (q (q (w 0x10628b851b09b6 0x646392872f13dd 0x263e392873113bd 0x22942c885a512bd) (w 0x299c1b988a08b4b 0xd44539871111ca 0x28ee29c8a3a94cf 0x29ce07c85390215)) (q (w 0x114421a8d93008d 0xcbc4b144358896 0x158a72cc6e51b27 0x2f446d745638a7e) (w 0x396e72c80f90662 0x384a72ec3311b5d 0x384e36e82151c36 0x14e46198cc307fd))))) (q (q (q (q (w 0x2c1421a4e1b81f2 0x25ac47484af0d0a 0x102460280970e76 0x259c29780070036) (w 0x25844b2881b12b6 0x384c70d8e15065e 0xc7c36f82e71676 0x396c72e82151722)) (q (w 0x1b8c3638e5901f2 0x28d41988be50dca 0x2d0c577443597ca 0x196c3b184670912) (w 0x2c1629f843700ba 0x90449781c5145d 0x1b2436586590256 0x306c58289290a66))) (q (q (w 0x1b9c19888c317ca 0x4ec09a85c68257 0x28e4400833f05fa 0x201c408880f04ea) (w 0x24d434281d10bea 0xe6c47288a10256 0x15c1f983510732 0xeec5768a931242)) (q (w 0x392438d83ab078a 0x1b2c19789231a16 0x21c437f86c70d8a 0x24e4257864f0a66) (w 0x230c58289291266 0x10d45f28c1b0662 0x24cc49c872d0dce 0x11a095c6e7086a)))) (q (q (q (w 0x248a023c44d165e 0x1b9c21a8a2f865e 0x392429c8e429cb7 0x21c432c85e51812) (w 0x306c19888c31cb6 0x397e373843517ca 0xd441ba88a911c9 0x113c02181089cc3)) (q (w 0x2392227c42d0a22 0x2cf433986870c12 0x101422786270d3e 0x1eec5938e4b09de) (w 0x1b24362870510aa 0x1794582892910e2 0xeec490444f8cb2 0x113a288c35f1cc2))) (q (q (w 0x193c72f892f0aea 0x24a42998723095e 0x14444998c1b160a 0x19642f28c091c92) (w 0x4ac49d8e5b10e2 0x2f9421a83311186 0x1b9c21a89390dce 0x4960928e06889f)) (q (w 0x21c41098e491c85 0x331411b45118a72 0x71453e85110c5a 0x29242f9822d080a) (w 0x1a7c15587bb14d6 0x1c0c59e8baf10aa 0x1a042578539024a 0x1c8c36386c50abe)))))) (q (q (q (q (q (w 0x24cc299812b1276 0x113c49a86491cb6 0xcc44618b051252 0x1b9c21a8be51836) (w 0x49637384351272 0x1b7c13b83c11b5d 0x3e429e851b0a2e 0xcc45f286e511aa)) (q (w 0x3d471a412b824a 0xf045e88b591ac6 0x9de0958be51cb2 0x9dc07c853d180d) (w 0x4ae092812b042a 0x390a13bc6e7145e 0x174c24584c10116 0x2c1413b81a30b9e))) (q (q (w 0x306c46188710a7a 0x1b9c19881250256 0x4941978968824b 0x24dc5be8a350dc6) (w 0x49609286e30dce 0x17a4718412b923e 0x17a40ec829e84ef 0x356a14fc21505ba)) (q (w 0x2a6221ac30503d2 0x17a227c105032a 0x5bc0848511804a 0x2fe448e451b8112) (w 0x30f45bf455f992a 0x18262048a8d1426 0x2bc4482835511c5 0x28be19988c0926f)))) (q (q (q (w 0x127c3d94af1865e 0x2c16197891e8f67 0x267259ec73b1031 0x25ba4cec57701ba) (w 0xd441844b7f960a 0x6141b88a5697cb 0x2fe60f7882e94af 0x100a603c64b0de5)) (q (w 0x312a604c5e91b1e 0x3e40788c091622 0x36fc10a8c870636 0x2c465bf82dd1ab2) (w 0x4c6098817302a9 0x241264ac3691139 0xec7114cc593a6 0x381e21788aa9b5f))) (q (q (w 0xd1c18d829d0375 0xb746e541bb85ca 0x2b7e56f8c86853b 0x388e0fa81e1105d) (w 0x38466b18e110641 0x422718c18b1c81 0x113271ac057032a 0x62c04a444d885e)) (q (w 0x39060288e350212 0x392e0ec81e91005 0x39660ec81e91009 0x396e0ec81e91035) (w 0x397e39c877901d5 0x39860ec81e9105d 0x794731c211046d 0x1c0288e410582))))) (q (q (q (q (w 0x24541b488b29ccb 0xd5c1a9889e9ccf 0x5bc71683d69cd3 0x38b66a1830487af) (w 0x10ec58282dd1ae6 0x35dc4804e6b8a7e 0xb2404a4e6d93e2 0x39be0eb82370582)) (q (w 0x1f0c738c81f0d49 0xa3c20386850cfa 0x2eac30985f7106a 0x7f44098a8d17e2) (w 0x1764379883d107e 0x78c0f5890113d2 0x18fc2178305038a 0x26fc4c6851f1346))) (q (q (w 0x1c12739c9d913c2 0x1be43178e759326 0x39e616e844e9cef 0x27a441f86811ae9) (w 0x18bc32e86f313e2 0x1ebc6ce89e89aeb 0x118c120840503d6 0xa744f983711aea)) (q (w 0xc7405980b507ae 0x15dc21e851f1532 0x273402e8e79117a 0x247c16e8e730a8a) (w 0x25bc73587311cae 0x27846df8b1113da 0xb74739805d0212 0x25bc73589e10e62)))) (q (q (q (w 0x395c48f8b1113da 0x3c471643d79b7e 0x395c48f82dd07ae 0x15dc45e43d79b7e) (w 0x1b7c6908b869623 0x42c0568a989a43 0x367607c8d75821a 0x31d2716c3890601)) (q (w 0x3312735c5d90c6e 0xe1447f4cc586ae 0x13862b084e09ce7 0x1da6fbc58d1bed) (w 0x13142824e79814a 0x43c05a8a989cf7 0x10745568c8301e2 0x197456e846708ca))) (q (q (w 0xec0864c8380ba 0x106432e84649cfb 0x33fc5664e7f80ba 0x20ba740c2150cb2) (w 0x3c40864e8385d2 0x357c1fe84fc9d0b 0xc146c7803d03b2 0x1e1c4224e87821a)) (q (w 0x7ac6e78d5a9d13 0x14401d830503b2 0x3a147434dcf80ba 0x1faa745c2dd1b9e) (w 0xc6418d4e8d81e2 0x65404a8211046e 0x3a140888d051a86 0x1db2747c2dd1132))))))) (q (q (q (q (q (q (w 0x8401a80e10ece 0x13c42778167017a 0x7f450985090a0a 0x10bc379883d107e) (w 0x3a3205ec4c70c7e 0x8542548c87053e 0x268c05e829f93da 0x3a3c028805700ba)) (q (w 0x36744f989d90aea 0x226418581331bce 0xb74297896f0e62 0x350c62e40bd923e) (w 0x247c6df83d71d0a 0x30ac3ba44a99cae 0x7f46ce89d9085e 0x14bc31f86f3107a))) (q (q (w 0x17451f89a3053e 0x2f4254805100ae 0x36fc72b891f05ba 0x278444c83d70e62) (w 0x2dfa05ec9cd12de 0xf5c05e8dbf1d16 0x356c01684fc817b 0x7d40f087e8853f)) (q (w 0x1f6c3668dee87af 0x54006879e8953 0x1db616f86e08ecf 0x86a301c6030e1d) (w 0x18ac313821b8366 0x1cfc3b580e09133 0x1cfe6f1843281c3 0x248a3b5c2df1b95)))) (q (q (q (w 0x2dfe1998a3f865a 0xac2144dcb9b56 0x5fe0bf81869bc7 0x61e32b85e515ad) (w 0x119256bc58d1c19 0x34f26f7c9fb005a 0xbb450e4d3d85be 0x183e20e860e943b)) (q (w 0x383647f835911cd 0xc225fccbf90611 0x207272bc8a10742 0x293c746c1d903d2) (w 0x395e4508e570742 0xf8262bc0d718ad 0x1e9615c8b930f4a 0x2a2c5278de11035))) (q (q (w 0x293c72c83089d1f 0x1a1425789729d23 0x32f427749738c8a 0x25265eca6b164e) (w 0x10d2749ce211a0a 0x3a1a21ac30503d6 0x136421a4e959b9e 0x134a743cdcf1d0e)) (q (w 0x196430544d38e86 0x3a663248b329d2f 0xc12660c4d71981 0x3a764178e9b85c6) (w 0x13f274fc6dd0609 0x374620c8b491ba2 0x3a865278d430611 0x1fac751c1f50611))))) (q (q (q (q (w 0x32fc3f54ea5950e 0xc0c36f82e1053e 0x2402753ca4f0612 0x27c2754c36f146e) (w 0xcac49e4eab8d02 0x2f64b780bd1d5b 0x502757c40d09e9 0x1d5c3e8426384c6)) (q (w 0x3ac634b895e8eaf 0x1f22759c28d0c29 0xb74665479d8f3a 0x3ade16f83469d6b) (w 0x3ae60f481d90031 0x1f9a75dc3870611 0xb7c7164ebd8bce 0x3afe16e8a4c9c5b))) (q (q (w 0x22fc0f781dd0fd1 0x7640f487e69d83 0x39ca760cec103c6 0x14942784e738712) (w 0x1a1c45c4ec3898e 0x176431b8af89d8b 0xf5e0f583d68c6f 0x3b1e44d81e90fe9)) (q (w 0x3b2646283871135 0x29063798a411755 0x1c12765c32f1031 0x26d43ba4ecd8ada) (w 0x131c2918dd8936b 0xfdc1fd86129d9f 0x7840fa80189da3 0x3b5629886f29da7)))) (q (q (q (w 0xf8276bc1e31a5d 0x6061b68181056e 0x3b662c0840d09dd 0xf5a76dc1d91045) (w 0x3b761c48e2d149e 0x10243408c771b4d 0x2e8e5d1884898ef 0x2f7276fc2b91971)) (q (w 0xcac49d4bdd96fe 0x3b8e19589309dc3 0x3b02772c32b1251 0xf645ee4ee7949e) (w 0x31de3228c7697bb 0x3ee07d811f01a1 0x1d9a08fcacf0855 0x1a6a3b3c8ef1b52))) (q (q (w 0x1dec0754da984ae 0xc2475f8ec09dd3 0x34f4645889c9dd7 0x383476b88a29ddb) (w 0x157e1ec83590abe 0x252777c0e50ee9 0x39cc1844ef18582 0x512779c8ff03c6)) (q (w 0x2520a2c58100ca 0x8da07fc03d01fe 0x179456a4ef580ae 0x310e16e8c4295ab) (w 0x28da6f1c4951bc5 0xe545454ef78722 0x2b5e2ca8ad69df3 0x2a420efc5e703bd)))))) (q (q (q (q (q (w 0xe4c1f34efb833e 0x37ee32c8dfa87cf 0x2eaa662c1331989 0x151465f4bab8dd2) (w 0x1ece01c87b29dfb 0x3a5a767c6e91d9d 0xba407d4e978bca 0x1d8e29f876281f7)) (q (w 0x3902737c0111cdd 0x1bec3384e41800e 0x18d631a89c08ce3 0x38724e0c6591ca9) (w 0x135470d4e1d800e 0x146e0ba851a9c37 0x295a72ac6dd1811 0xfec6274a578e56))) (q (q (w 0x3aa61a88ea8989f 0x169a2afc3710abd 0x14f402045a78e46 0x1e9639987a48083) (w 0x3312612c6c91849 0x196c3b14cc587b2 0x2676290899c8ec7 0x18d2338c6790ce1)) (q (w 0xdbc2af46358dd2 0x182629686088abf 0x2b2a33cc4c71849 0x2b2e16e839f1dce) (w 0x2b52612cde71135 0x1dac4814ad58cb2 0x293c54587e69dcf 0x3bfe16f8d8f1916)))) (q (q (q (w 0xc223aec4c90eb9 0x231447381e3073e 0x3c061ab836d198a 0x1fd2781c9d3113d) (w 0xe3c6d04f059516 0x32966528308871f 0xb8c783cec10611 0x36bc2304f098606)) (q (w 0x3400b8b5a9e17 0x33e06784e09e1b 0xfec4c086430bed 0x1a242f943fb87ea) (w 0x1a2613085f689c3 0x185a413c77f104d 0x3b6a01cc039006e 0x7d4182498183d2))) (q (q (w 0x1740288d5a9db7 0x3c4617388189e1f 0x1402789c02d07f9 0x19746404f158846) (w 0x3c6626c8d5a9e2f 0x1b8278dc5df0c25 0x19fc3e44f1d85d6 0xe1444e467f8d1e)) (q (w 0xe2c471468f870e 0x2dea347c68f113e 0x3c864a58f1f85ba 0x38b21b4c3691239) (w 0x3292791c8a31d8e 0x293c5458f23071e 0x192429586f2871f 0x3c8e1d08e90994b))))) (q (q (q (q (w 0x13c265dccbb0c0d 0x2c6a09cc139026a 0x38367068b1b86de 0x17da1b4c37106d1) (w 0x1bdc7664f25989e 0x1bdc2b6875c9d9b 0x25fe4bf8a808ebb 0x3c9e4bc888514b9)) (q (w 0x3172794c1f5060d 0x33244d44f2b83d2 0x26a47934f2d893e 0x3cbe033827e9e4f) (w 0x166e45d859b13bd 0x3c362d780151e19 0x3b7a150c2a10d59 0x190c798c8450f7a))) (q (q (w 0x2b3c3488ada9e67 0x3cde16e8d589e6b 0x70a79ccec10601 0x3cf62f38f3b84a6) (w 0xf5279fc3cb0635 0x15cc757416f82de 0x3d060e88b849d5f 0x3d0e202862f08c5)) (q (w 0x8fa7a2ca071771 0x1182056c319015a 0x1d9a7a3c469094e 0x1ab234bc8ef0d2e) (w 0x6d46a046ad8c22 0xac615884b68ecf 0x3c926a0c2b913dd 0x15ce2b9856709da)))) (q (q (q (w 0x3d261b883591145 0x3d2e1b68367113d 0x32567a58c9511c5 0x3d2e4738eb51189) (w 0xae476f8d7b0d75 0x1a2c0e886be9af7 0x3d360db82ee8d7f 0x3d3e2d0858f11e5)) (q (w 0x8e27a8ce0b0c19 0x173a778cd1f1de2 0x7947974f538a6a 0x3d5634089c69e5f) (w 0x44a7abc1e318b9 0x167c68c411385d2 0x142268bc70d1a2e 0x1a927acc3f707f2))) (q (q (w 0xc6a6cbc4a31b2e 0x18fc30b4f5b85ba 0x2f27aec6e5085e 0xc6a7afc1a11c92) (w 0x280a7b0c1b3036e 0x2e243fc72110fe 0x6cc0fd8225044e 0xc7418f8d59180a)) (q (w 0x55c0af8b6d073a 0x3cdc7184f6385ba 0x3c3279bc2dd1aa6 0x1be463c4f658b42) (w 0x7840fa83fe9ecf 0xb747b24f699692 0x1be46784f658b1e 0x1bcc50487050e12)))))))))) (q (q (q (q (q (q (w 0x19ec67b88fa8e0b 0x23a41b1893e8cf7 0xd1a678ce0d12da 0x2db40ab47678ece) (w 0x38360f0840099ef 0x38c2629c39d18a5 0x3cdc0fd8f6107a2 0x10a423c84891ec6)) (q (w 0xe1c6ac8f651bc6 0xc140168303073a 0x13dc7104f3785ba 0xc147b081b9180a) (w 0x13ea0dcc2dd1ab2 0x6e40fd8d610a8a 0xe746ac8f651e6e 0xb74182802d0606))) (q (q (w 0x17fc5238f128373 0x356418281b903c2 0x7d470641b985ba 0x113c67b81088bff) (w 0x7ec012802919ef 0x135c181839d070e 0x13642ff85011ac2 0x35647b281b909fe)) (q (w 0x3c32706c2dd060a 0xc7c0838cf700d6 0x38347b081b3180a 0x6e427f850109ae) (w 0xc0c1828d59070e 0x231a035c2dd1eca 0x3582083c923065a 0x25920dccdcb13ee)))) (q (q (q (w 0x38ca67bc9330656 0x7344634d598426 0x39f2706c96711d2 0x36340864e21807a) (w 0x38ce3458b5e9b1b 0x39f600481011df5 0x39d279bc20d1cdd 0x31d27b1c57d0e46)) (q (w 0x3a439f464d8c9a 0x14942638c030a0a 0x3d965528d008e7f 0x331a077c0ef0211) (w 0x1ea42dd4cc78a6a 0x1a6a3d5c0490f56 0x190c6d34f6b88f2 0x2c5e16e8b169edb))) (q (q (w 0x1bca78dc6a11e35 0xa8438c4f6f97be 0x18446544f71868e 0x284c50f85aa9ee7) (w 0x1f363d687cc8b57 0x1a1c7bac3790e11 0x3de616e8d9c9eef 0x3572697c1f11a5d)) (q (w 0x2ad43804f7b89aa 0x325e64b87069efb 0x3dfe5278a871035 0xbf27c0c3871149) (w 0x3ca47bf4aa99552 0x1be40ad4f7f870e 0x23a41ce8c629f07 0x13145ed831e9f0b))))) (q (q (q (q (w 0x121c2fd4bdb8dbe 0x13e2243c68d04e2 0x3400a83fd0802 0x23a27c3c5af002e) (w 0x6cc6254f899d62 0x76c1ff41f983f2 0x3c5c32e8e7f168a 0x106c20a8e089f17)) (q (w 0x10d617184349c13 0x13344568ce509c1 0x1a2c6c244e1899e 0x67c1db464d8c9a) (w 0x1832456c3f307da 0x361621181f51d3e 0x3dda526c3c11499 0x3c7a7c6c57d0e4e))) (q (q (w 0x3cc28c4f8f8782 0x7b4026451989ba 0xac24a842a9f23 0x125632e860e8057) (w 0x17429c80f90219 0x3e4e322896a8c1f 0x8f25bcc5e516f1 0x17d27cac05d0cb6)) (q (w 0x163c4af4f9799ae 0x163e29c84fb0b42 0x1b9405e806b16fd 0x241c2de858f12c6) (w 0x1ac0dc458f8662 0xcc448385bd017a 0x163c26a89630dca 0x1a047c289668373)))) (q (q (q (w 0x241c12b896d12d6 0xeac525458f8662 0x2ffc47445a181a2 0xdea2c7c96d0b1e) (w 0x31d4384840d0f3a 0x284c5468a1f09de 0x1bd437b8c07107e 0x192c66b86c50d9e)) (q (w 0x21545358bea86f7 0xcdc1c3837b0e02 0x241c099895d12ae 0x1c8c3258cd70662) (w 0x25842ba852f0b1e 0x256a1bdc96d0372 0x258c6378d9d0a7e 0x1b945938a6b05ba))) (q (q (w 0x1c042d3885516fe 0x192c1bd893f0df2 0x25842ba852f0e46 0x241c2c7896d0372) (w 0x13742d0437b8662 0x21e43658963063a 0x292442782750b4e 0x1c8c37c870110aa)) (q (w 0x16408445a18aea 0x256c4b48e25032a 0x1bbc32a8641017a 0x7d440d80f10b42) (w 0xb74678830503c2 0x25b449f8b7f1a5e 0x163c0dc89610b7a 0xcc4483837b12ce)))))) (q (q (q (w 0x6e416f8f7e8373 0xcc4483837b12ce 0x2a3450f8b688373 0x1a0432285f286f7) (w 0x2a340e68e328b1f 0x1c845d245a1943e 0xcfc51887028d97 0xba471a8e2e8ddf)) (q (w 0x3bd4717479d81e2 0x27b24b4c2e7041a 0x2b7c18e49ed9952 0x28c616e801301e2) (w 0xdbc525c68b19f1 0x2da629c8d9c95bf 0x170a5f5c5831d85 0xb0c1f64bff82fa))) (q (q (w 0x32a67b28a2898df 0x375a67cc2df1259 0x15a43804dd786c6 0x151464045698dee) (w 0x3bd629c84fa9903 0x1446a24f6589aa 0xe041da8dd49a8b 0xb9464683469bab)) (w 0x151478b4f7f876a 0x33863438ce09e2f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,14631403653),(10,14631403667),(11,14631403683),(12,89070240825456),(21,125358554259597),(25,1188989885118226436),(26,1252030385236402197),(28,13208400238713586335751),(32,1139534415212691606),(35,6653284013773808845578436851597316),(36,11953868503918762827780),(38,8560158537849054044293),(42,8449545644995675234437),(47,900812294115631236),(53,1148535015250239645),(57,435807185773686822540839223349),(66,14942214005766452543494),(73,846779546229547167),(74,95668115996806),(76,111225898279994892218408969),(78,111225898279995991998603281),(81,1062181872851422762905601449992),(86,70124744955084256478109830),(88,1044950023857815697),(94,139653010686070),(99,117659959255191),(101,124256760553619),(103,117661972979867),(112,163423802475829895813851561988),(117,10846928735012546469922),(118,1252047977422446610),(119,87971601735816),(125,945856537733341331),(127,968374536876777616),(128,963870386419851410),(131,105565331456064),(137,118210252169363),(143,1139536064278995076),(145,990912328638914717),(146,974901),(148,8080516166485946712196),(149,17047126135),(152,57733144700127760042049676),(156,102761941677051503249170459),(162,703175634828831635082536239124),(165,995364242830393397),(166,8117409666179446055046),(167,2150187987981889525463080228667396),(173,15237560108916392214578),(177,106390194929469984315006999),(183,7084410014100092207265),(191,123616244075262640916799494),(192,96718788228421267281387537),(195,9335092958718527447213),(200,16912490561),(205,15436791927),(216,13134568226422339821604),(220,9298023790596242014249),(221,8486358061202238005416),(227,13134568226422339739683),(231,1427417854162196049566013710300546121934905350),(239,1031441426414936227),(249,8707894651364685750405),(251,65893984251321865720864930),(252,4827785482884358016810916724908195),(254,3383639),(258,108203030288100962167349295),(259,900820541996081253),(260,10847144907794660253730),(269,1076460377775333541),(270,1035923583082487970),(271,1035927981531652258),(278,931038508663427117728634961956),(279,1603346895534333988),(295,8449410519962276364451),(298,12483649703),(305,5760474216501333891119185895047188),(314,3383611),(315,1044962120432017571),(316,1135037411917013169),(323,108203214755541699262816303),(329,126941269622481847776002086),(332,869298092914172041),(334,139100771770549),(335,8412688192243150422181),(336,16040902827),(344,831920189951852135087438422032),(345,742796666782169733297973993489),(377,131403183644834),(394,968382783818195111),(396,105015240040582),(401,118209782218888),(436,1135006066506440733),(445,1032479775680835256241600561188),(455,76471494881641455270821916),(466,1310855),(475,869299743993495686),(476,102816619421846),(483,102816619552937),(491,1031423831544315944),(499,869294795788623926),(509,1603406819253313572),(510,887298196832829572),(511,109412279795844),(512,950348591616016516),(513,1022406185653944452),(520,11953940565911115702276),(521,1837521430901375006),(523,1062976521022054601),(530,1026937276964864197),(531,954875284611965060),(532,1026932878649892996),(533,1026937276964839556),(536,179226167279687),(537,179227241021511),(538,65289853518031260761792659),(540,14362935495),(541,15436677319),(542,15436792007),(550,812120101642945084477399400456),(551,977381736400035997),(559,886442144159626939384837455910),(569,14942340130748496445506),(570,94566658056236),(571,923326993851793540),(573,1040450275608436886),(574,986377388634980484),(575,126456052408487),(577,12544182333624384331796),(578,8276064954694311554513083642109972),(579,7221280614359363798183568682098724),(586,8707894637617837539461),(594,123160135082128),(595,128107467563177),(596,12581233460404688822340),(601,871548477452536442068228349969),(602,12396644407632368042000),(603,12396716465226405969936),(604,12396716473473078755344),(607,123159329734856),(608,114912656949392),(609,123159329734800),(617,1825629815405912092242252031639556),(624,32519805371484503681167478438865655560670323720196),(627,15301681193),(628,11693407061299534870681953027767661169450737238037),(633,7221379650771543236786418746949652),(648,900812295524974729),(652,118761685827731),(653,900824940110192799),(685,126941712488478997090025498),(687,9297996775597426614333),(689,127008023060663),(692,14020102025498287939675),(697,3969674219586561100392815582411545615609675780),(701,871548477452536439868466921501),(709,7121222428107295973521),(711,107599010140682713744089156),(717,9298154421375527026716),(720,1032480683002389265717458739241),(721,139103053717532),(722,1139532214645030940),(723,37783433399995283477897301),(725,1032480683002335215376782557204),(727,14631403655),(728,123157516910645),(732,1576312102422495262),(733,1648378493627318318),(735,7464243680950011142623852033867809),(741,105564391079989),(752,255045572327589054522597621764),(753,126459139874981),(757,17047609518),(764,13134824943146777763941),(767,8449559144797226287238),(769,1139538814198841509),(772,1032473428561996332260836057124),(775,968391031363395753),(794,32644797613785568709779494),(795,13134568225872583958569),(806,2535603288355037357259617449910313),(809,316946805938140662435689111593),(817,108203214782563847118823462),(821,124826092412250233525387314),(824,126941380505638513257439277),(827,14020102025498623565884),(828,267897727131297793740453417331652345778334388377927684),(829,114856365353376896194011196),(831,123315045777652445849600045),(836,881446255037152939147771912237),(839,851283137400242204),(842,138551351017513),(843,9335119974268909715500),(850,1648379043718709294),(851,1031434827734524070),(853,17047609574),(854,16040444007),(855,123159665344601),(859,21436195036172093023793642868339974214),(863,107599010095646715792498733),(869,14020088513050473963580),(876,15532708014095745040434),(885,7121285486199130292358),(887,2596457951153457433556250242990106),(898,37886770833946445341073338469815353404),(922,207996898847158477818741964804),(923,14352044320389790793794),(924,14499438098204019703812),(925,779215655408902277),(926,14647012050793696116740),(927,3813588059175486948345042339932361803157258244),(928,14610172612439680614406),(929,15089733908562725355524),(930,15089787958356128956422),(931,37782916796574630708518941),(932,3449141),(933,3514709),(934,3547421),(935,15237960931483593752626),(938,3318025),(939,2760969),(940,4103511359879034376755541690397597659153285136),(941,14462598659850004201478),(942,15827869416879370706970),(943,14794640053176776130566),(944,124826092376219787239112746),(945,1040449724913057961),(946,15385134061506068627506),(947,77076031609960165746770085),(948,3252501),(949,16980074677),(950,124258908332213),(951,3252503),(953,125352715067437),(954,103367511405016791560798230),(955,3350817),(957,3252519),(959,3350823),(960,3547433),(961,2596457951153199170125421045161996),(962,3547437),(963,3481929),(964,1582186420220897410657437207363590),(965,3350833),(966,139104060186805),(967,279805582444863566835836362772),(969,89070240825423),(970,3383607),(972,8781695141208057897161),(974,1148518521636102291),(975,900808995714924616),(978,18777313062001057206856292859377983520),(979,3547457),(980,3187055),(981,2251609940124371713167009396408324),(982,3252549),(983,933445479859504793384852684860),(985,3763460089245669244944),(986,3285319),(989,3449161),(990,3481969),(991,3514697),(992,1076457628526428294),(993,14499618272979467206722),(994,139100369035427),(995,2924887),(996,15053020595190753755202),(997,139101174407346),(998,2761029),(999,3285329),(1001,3318111),(1003,1148524020133920928),(1004,140203705983159),(1006,842273747377660054),(1008,100616052564104),(1011,774708206148550700),(1012,756693807639068712),(1013,139648849559684),(1017,1026909785281298532),(1018,729668911339962396),(1024,3514721),(1025,963859390498111574),(1026,954852191243370580),(1028,7674638261117061832844),(1029,118758598508689),(1030,3121509),(1033,3383655),(1036,810737003167514676),(1037,864780198695960640),(1038,819744202422255670),(1041,1134996176338190460),(1043,3006759),(1047,1008895386771816544),(1048,37783433399998032055566396),(1050,1603340847884836900),(1051,8117526761969183408260),(1052,119860996178004),(1053,120960574849203),(1056,1044952225028817029),(1057,7859132718503985037448),(1061,8032775076166156777010240961347613),(1062,1026913082406707240),(1064,139102919499930),(1065,124826092412248034099478578),(1070,62870636635070970534658181),(1071,386269332112014665571836854288),(1072,1144006124372000887),(1081,837765198806908986),(1083,130306423800013),(1084,1693422186348159063),(1087,37783433377474535756595260),(1089,990909030104408205),(1092,986391134744920196),(1093,564532698138107373520033136656),(1100,70126220951332925597876389),(1108,7121298999746791547040),(1110,869298094726316166),(1111,119860458913820),(1125,57430728737258116637507642),(1128,119860459012136),(1133,7010587004609315864710),(1142,415961757322706005379592093700),(1145,119860459044908),(1157,1026943871617933408),(1160,119860459110452),(1171,797232803100295327),(1174,9408708775686597656746),(1179,837768498280669245),(1184,837758600931737658),(1187,119860459159610),(1196,837764099160416317),(1199,119860459208768),(1204,9408663733092046110883),(1208,70126147164364328548991108),(1209,911162558709686628011282538541),(1211,911162558709718157057434427433),(1213,12752158772),(1215,855786745685557292),(1216,9297974257601974780028),(1217,990912328639078547),(1219,8781695141207386808521),(1221,869298635421351964),(1223,138553498542145),(1225,1715941834692034648),(1230,12544222867120810532893),(1235,138553096503420),(1237,972895729294246024),(1240,17114259615),(1241,1612414575914582095),(1242,113945612326644796839477270),(1244,14631403632),(1246,1148524020133937302),(1248,8523427186985137258630),(1257,864793393506000949),(1265,15436906601),(1269,995415928669397190),(1270,1884262),(1274,12886007863),(1275,12886392967),(1276,140200685731974),(1277,574473094970082794893887996036),(1278,123159665246297),(1279,871548476862213607912668135453),(1280,95669055742117),(1281,1693423836219629656),(1282,8560320698772056490117),(1283,3088741),(1284,3121529),(1285,14020102025498287636539),(1286,139104060448981),(1287,2150158270771006118228631549427716),(1288,864796144299327633),(1289,3416405),(1290,3481957),(1291,2292174757820739162940200003551238),(1292,1026915284316102803),(1293,14430150854),(1294,124259512311955),(1295,3416445),(1296,1013416030708703366),(1297,9297974263098257735804),(1298,871548477895258300936769241117),(1299,103366241132707),(1300,107598567364772951415431204),(1301,14020102025496744124445),(1302,120960776315027),(1303,98967321321524),(1304,1035928531757236371),(1305,2596457951153826530584904748990514),(1306,17114341559),(1307,103366241132713),(1308,3547445),(1309,14430150839),(1310,7121289989798757662854),(1311,105565330604073),(1312,2596440614552556958181613783031846),(1313,113945612425733335698653222),(1314,1071983720276500646),(1315,124259109585043),(1316,3449209),(1317,7708197101385844333972135791263789),(1318,1148524020133937299),(1319,12617949331),(1320,3121521),(1321,2596388618048186536255428714168388),(1322,2596457951153457591200931113533520),(1323,37783433305411993647718429),(1324,125908175700131),(1325,864796144097943616),(1326,2150158270771006118235229424582662),(1327,4103511359879034376757658085426249045511487494),(1328,9335119980317432512564),(1329,117111478468744),(1330,756693254527254568),(1331,9335083925671353172021),(1332,139102986444981),(1333,3449189),(1334,959364587500781715),(1335,8412530542063915925548),(1336,3088725),(1337,118211795673248),(1338,797230050293841964),(1339,7121258459103539544200),(1340,12544222866020157857812),(1341,1531271707766587412),(1342,124809067012292),(1343,139103590424749),(1344,12752093228),(1345,120960977666261),(1346,17114341563),(1347,125906699329699),(1348,1135009364772757533),(1349,103366241099939),(1350,3416421),(1351,13614183572338788548644),(1352,92919471194257),(1353,869292046204256390),(1354,8560158545546373832840),(1355,100616656674966),(1356,824256599149428880),(1357,9408708771837367287942),(1358,108203214751036998446268454),(1359,855784545857069206),(1360,8523265057398015049862),(1361,869295345141883030),(1362,2924885),(1363,114852675792878126175363117),(1364,2109620692288900978903601092263956),(1365,99438871538752257765539888),(1366,574469467638996418572978274436),(1367,1603338098971279396),(1368,8560320698775009566884),(1369,107602810525747365972279332),(1370,14056905430107817787460),(1371,104465886789779),(1372,99139259480963673854910532),(1373,14020102025497213894715),(1374,16040902833),(1375,118761551593619),(1376,1697913691146059812),(1377,8523368657784919367830),(1378,1873567821650002008),(1379,14497276051),(1380,10805829728),(1381,9334876759546254426152),(1382,8560329682331811217544),(1383,16980222149),(1384,1148518522240098454),(1385,1144041864204927174),(1386,1139537714687090857),(1387,139103053717600),(1388,103366375415972),(1389,1062977070912282820),(1390,8560320675132556468360),(1391,7708197101385844333972135791304749),(1392,2292179711696774761222180664901661),(1393,1135012670756855861),(1394,107598235323379625314517013),(1395,118210453528759),(1396,871547570758171728897123156000),(1397,1044931881915932808),(1398,1148524020670529670),(1399,119860459126838),(1400,12080971841),(1401,7121289989798958989471),(1402,8560329682332482404521),(1403,96721112950556404138606640),(1404,107598382910851810972770345),(1405,140200283398294),(1406,16980344941),(1407,869299194305044649),(1408,139102651064477),(1409,9060753473),(1410,17047126081),(1411,2109620692289638907222691686940680),(1412,17046708349),(1413,123153960378464),(1414,14228635732),(1415,1148522920890466438),(1416,1144000073769394261),(1417,13134590746069945851940),(1418,9408695258839394877584),(1419,125906363785385),(1420,9298167914030587977789),(1421,1135009365041324077),(1422,9334921796642040709254),(1423,841876001916274286579799564317),(1424,8707908163813708046537),(1425,855787295844180131),(1426,1139534413736288425),(1427,3449173),(1428,21270183535850635891957489159732084809),(1429,1076487866035806344),(1430,88521222914112),(1431,99135754527523827993837585),(1432,103367511432038939215175702),(1433,13134581738870691110980),(1434,65305546110558776927524043133746167844),(1435,911162558709718157058575302673),(1436,103366241132677),(1437,1040449725517078711),(1438,445710706420182415197703643188),(1439,990912329042010308),(1440,8523265057399155851398),(1441,120411020517574),(1442,8560320698775009304709),(1443,124259244089522),(1444,1040457422299799716),(1445,139102919499972),(1446,8449599696438547857613),(1447,76473118411316372855619747),(1448,13909421561056970244156),(1449,12544213862120780636180),(1450,103366643851428),(1451,106115422920868),(1452,106115624149137),(1453,801729803912790148),(1454,14020102025498287956028),(1455,7708197101385844351988185782779940),(1456,8523427183136846692516),(1457,1040457422434017446),(1458,118209782366374),(1459,118761685704864),(1460,118211795673266),(1461,8560320698774203957381),(1462,119859250946199),(1463,12886376489),(1464,104465886945443),(1465,6494015113553260060823),(1466,869299194304921649),(1467,1139514621720625180),(1468,1062976521021759652),(1469,118210252169394),(1470,17047535735),(1471,12886392873),(1472,107598567378292548068286500),(1473,102762421346442267177951261),(1474,107598567396306945705582628),(1475,972895731106496695),(1476,13134568226422474448964),(1477,17046708289),(1478,14610298737421724516418),(1479,17047142519),(1480,118209782268051),(1481,871543943390394556651951104032),(1482,1031448573240443021),(1483,1031427680909017261),(1484,1031427680909017257),(1485,13577380161131920351280),(1486,316948317353701132848966860836),(1487,1040435979809603753),(1488,102266461061291),(1489,113945981157929734027739168),(1490,114852675792889672457035836),(1491,1031430429688086701),(1492,869292046472691846),(1493,13208332683068834390054),(1494,2596457948433374528592112544874544),(1495,2596457951153642108186760862728240),(1496,15532644956004581916740),(1497,2596457951152867254853227287904276),(1498,2535603290470436162648534027829268),(1499,1031448570488528965),(1500,13134568225872584286281),(1501,12544339963460102823956),(1502,2596457946921811353642762271891493),(1503,871548476862218113161630056479),(1504,106115020128413),(1505,972894630655205540),(1506,14020102025498287677499),(1507,12617965749),(1508,316950433490362758519331454996),(1509,1139514621720789020),(1510,17046511657),(1511,102816485318820),(1512,1040435979809530006),(1513,14020102025497549430813),(1514,17047027777),(1515,1144013265761181725),(1516,127007687327907),(1517,846814764460440773112898445382),(1518,12215189569),(1519,3088753),(1520,105565330604085),(1521,1044945626281091238),(1522,12148047933),(1523,13872528066311071924311),(1524,12617949221),(1525,12544348967910376710164),(1526,118758598426757),(1527,871548476862227120360885231648),(1528,103367511445551387431854150),(1529,1044945626281091236),(1530,118210252202167),(1531,8560194570494699421841),(1532,67706782689437599757647968),(1533,17114292407),(1534,100067638698036),(1535,871548476862227120910640603165),(1536,14430126215),(1537,1540282755446382614),(1538,1148522920622030982),(1539,13872528069059850993705),(1540,69823841719803699407241350),(1541,911162558709718157058575507504),(1542,109962438172777),(1543,12215189557),(1544,12214730805),(1545,13909421561056030588988),(1546,1148524020133961894),(1547,106115691372656),(1548,1765472083938951214),(1549,14362787959),(1550,12482723893),(1551,59489889687644719326815724927050891286),(1552,1148524020469522592),(1553,106115691372688),(1554,9334876759545918849052),(1555,124259512541362),(1556,100067101286444),(1557,14496825367),(1558,118761685827743),(1559,118760746066080),(1560,1062976521022021796),(1561,118211795796151),(1562,123158724812885),(1563,13577380161132188991567),(1564,118761685827767),(1565,106115020070949),(1566,59157542089216054855065195877165727765),(1567,1556592),(1568,1531274456747122755),(1569,99517815881782),(1570,12987084341976316444751),(1571,1031434827398979717),(1572,111227706128470859347492968),(1573,8781690634858845773990),(1574,1071984270166646947),(1575,250093812170447533423001124868),(1576,13134568228071808999492),(1577,8117382639083251277969),(1578,13134563722822712401961),(1579,12544182333623511719955),(1580,14056833363716612964420),(1581,124259512262803),(1582,12282405028),(1583,1031427680908910636),(1584,69217681669002059599462444),(1585,125906699329580),(1586,38690238323562511285649468),(1587,8265010643660253265948),(1588,2596457951153642090159166871412777),(1589,69823915659915026832359586),(1590,7221379650771543236788617971671108),(1591,869299194305044653),(1592,70126220951332925597876386),(1593,106115154485405),(1594,107599010100150317097525289),(1595,2596457951153642076651117640908836),(1596,2596457951153310035264936822022185),(1597,124830999246169991707115590),(1598,2596457951153642117196160751337520),(1599,7121294495048188510236),(1600,1044961021927170212),(1601,69218973071709751813152902),(1602,124809335472341),(1603,100617462005910),(1604,963870387829194903),(1605,102816485318825),(1606,11544125607),(1607,140200484659367),(1608,17114194087),(1609,8560320698773868552361),(1610,810742501396193341),(1611,2535603293493341052535310234648626),(1612,1135009372893569078),(1613,8449581680388623073414),(1614,117112082866372),(1615,125906699329705),(1616,120960776315059),(1617,1040457421292904614),(1618,13872528069059850985545),(1619,2190757759251544686370865824809028),(1620,279804977465557526442846486548),(1621,139101174423733),(1622,869298093518225553),(1623,869298093518200977),(1624,17114644673),(1625,16980222140),(1626,1139541013154988204),(1627,139103523274924),(1628,911162558709727164258098479149),(1629,71335183677961896250147016),(1630,1042378157802076468892043608100),(1631,972894631594893445),(1632,139102919524565),(1633,972894631594475653),(1634,837768491099987997),(1635,1013430876867567812),(1636,103367511432038939215175750),(1637,1139510223473844393),(1638,2150175607069896720337866078683142),(1639,869295345544568996),(1640,13134969048988400787554),(1641,59155027327946957275708018381730652258),(1642,13171551798107648524348),(1643,38690238400132501983690840),(1644,812122821726039217393512292360),(1645,108205022599515166275854406),(1646,65289410742128095838478472),(1647,14020102025498287956060),(1648,2596457948433226900589728927948841),(1649,13134635782615975370820),(1650,2150185509078721673959301611405318),(1651,107900466719733738002497604),(1652,20771662155537440301522509057554415676),(1653,99517815881786),(1654,108203214755541697383784486),(1655,1765463836863447070),(1656,1135012671697289277),(1657,106115489988641),(1658,1148524019731210374),(1659,123158188703840),(1660,9408708775686597681322),(1661,106115489988765),(1662,8449446548206787207213),(1663,8523427179288354660498),(1664,12544240881519320178708),(1665,102762421301406270904246301),(1666,14496817288),(1667,972878135564689544),(1668,140203706032303),(1669,140203236270255),(1670,13909331477518141374500),(1671,959377233830633608),(1672,104465886920863),(1673,7121267468501817540742),(1674,7708157487304587219812791068827668),(1675,9335115467919564652724),(1676,981896881436541108),(1677,8338788606713825362083),(1678,129661131472797063147208772),(1679,1044928033423917201),(1680,972895729294401668),(1681,7221300422609028972433429892464660),(1682,128106528039079),(1683,127005875265686),(1684,120960574890180),(1685,8560194579840548241553),(1686,108203214796077944535818278),(1687,125906229502109),(1688,13134590746619634556964),(1689,106115154280476),(1690,11363568181163061444628),(1691,864791745782644800),(1692,7822284272946888998961),(1693,7896071249241727221809),(1694,12550840477),(1695,111229993524735999197446192),(1696,1134975280180764717),(1697,1144013822497169554),(1698,1044961019443880069),(1699,7010605019008093888666),(1700,1135006073687089211),(1701,1040432131183288470),(1702,1044930232648343685),(1703,837755296960454709),(1704,316950433490434824910536146980),(1705,1148518522240229545),(1706,70124781871093701105991844),(1707,7084252354570109820987),(1708,9408879933364970578089),(1709,8412688192243150422148),(1710,35893476559411813112462939351843356732),(1711,7785341243557791547526),(1712,959382731254734982),(1713,12752183431),(1714,7268809891495854506117),(1715,139104060088493),(1716,1139532216055283766),(1717,20771662145633012960815346511126167597),(1718,100617260679327),(1719,123709823836320),(1720,871548476862218111511356252177),(1721,118210789040275),(1722,118759538180246),(1723,13134590743870720876589),(1724,118761685827763),(1725,7464550724837109141155108247576621),(1726,104466155495590),(1727,106115422937254),(1728,1040457421293019305),(1729,65289890285401574774816913),(1730,1062975420436488325),(1731,812122821726079750340384202820),(1732,114852565058374337016070204),(1733,110620845065370569225388077),(1734,972895179471208584),(1735,99517749076101),(1736,124825944748214654507376690),(1737,117660629778485),(1738,1032480683002407275170045272084),(1739,33854018603800831694340102),(1740,102763306790159455309299732),(1741,881516070650823149021578207252),(1742,118761685704882),(1743,1031445275242553477),(1744,12617998517),(1745,66498447197157976588894340),(1746,14020102025499026227260),(1747,107599010140684363212816420),(1748,130307430383661),(1749,105565331456040),(1750,105565331554472),(1751,110512596828297),(1752,12886376616),(1753,138550679928885),(1754,138550680387708),(1755,12080513065),(1756,10738532441),(1757,89464606297067124970258440),(1758,17047224361),(1759,17047224488),(1760,125355600773225),(1761,1837520880809984030),(1762,1135012122008674428),(1763,118211594469559),(1764,125906632220845),(1765,12886393000),(1766,100617260679315),(1767,7969952806080905289865),(1768,69823915664425224804671622),(1769,118761685950660),(1770,869297544702066845),(1771,114852675792889672456691757),(1772,846786653983331405525146026057),(1773,8449577176788995702918),(1774,37783433399998032055640149),(1775,3914933431841384546748081767972917),(1776,103366241099909),(1777,125357748953229),(1778,8560226109437932273733),(1779,139100503318685),(1780,139102986395829),(1781,13134617770966043172905),(1782,107598567396306946577735716),(1783,574473094970082794893888233608),(1784,1026932878649893001),(1785,8523427183136846692498),(1786,119861130395734),(1787,1139532216055365696),(1788,139652338999399),(1789,1040457421158719657),(1790,968391031967523014),(1791,13422633001),(1792,990910679573143685),(1793,109962437926952),(1794,139103590686925),(1795,7379400247656378327068),(1796,981901830245621894),(1797,125908712857797),(1798,8412580083309285474341),(1799,124259243802771),(1800,7010586999660775391376),(1801,1040457420286353577),(1802,15302459497),(1803,8523427203480563409065),(1804,140200283398255),(1805,968391030155264146),(1806,8560329682331811102853),(1807,102763085447249917576388681),(1808,1769607),(1809,8449617691592382103648),(1810,1148544910854865040),(1811,118757994406021),(1812,963886881912397913),(1813,125908847100117),(1814,139100771754148),(1815,1148518522240180368),(1816,95668317429894),(1817,7708197101385844333972135254269988),(1818,92919269867665),(1819,139104060350560),(1820,2251609940123707495251472887627780),(1821,9335065932721710088372),(1822,9335034389382376636596),(1823,125358956970084),(1824,783719254432333957),(1825,7969961809431265280134),(1826,118761685409928),(1827,68916741670855888258769033),(1828,106114550341766),(1829,7896021708000048857174),(1830,70126220802705890684764294),(1831,8523265057399088947334),(1832,140200014921887),(1833,1031443076219551877),(1834,8523418178686370857094),(1835,9334872255946358702108),(1836,7822234731705210650708),(1837,7084364968756828586048),(1838,12886278197),(1839,1338772745269375909803418336673796),(1840,8264956589474239889504),(1841,6752301060730723270792),(1842,6752287546632500854917),(1843,7896017197248293642301),(1844,810733699196231739),(1845,13134644787066249257001),(1846,13135225789351465885749),(1847,6383334649110935617672),(1848,1765472634030342190),(1849,851283146057941036),(1850,316950433490457343457825062972),(1851,576918748545432370003441057851),(1852,918828891447042180),(1853,103370942634526338850676806),(1854,64684652612343164252070021),(1855,8449581680389965529257),(1856,8523427186985137225864),(1857,8264965602170851328096),(1858,118759537926280),(1859,7969952816526467154089),(1860,3088713),(1861,972894629782790313),(1862,6715430087282637553718),(1863,864794494696235072),(1864,954866487243645012),(1865,7969898759035676590214),(1866,7969952806080905289874),(1867,1040457421158686884),(1868,13134581738870489555012),(1869,12148048019),(1870,8264956586725259378784),(1871,15235195044),(1872,139650594676905),(1873,125906699329669),(1874,1144040212051435666),(1875,9371972928921044222133),(1876,9371761233894127968317),(1877,139646366228581),(1878,17047142465),(1879,102762421346443917250895892),(1880,9335119974268373672000),(1881,886400735498763035597200678959),(1882,1139511323186798761),(1883,855787295844245674),(1884,815244452360765552),(1885,102816485245085),(1886,8449631197442186706988),(1887,104465887043731),(1888,815242252061605928),(1889,1531274456680013844),(1890,702630268661768220),(1891,54709981492775205646696476),(1892,6973684503757633945628),(1893,810737003167514689),(1894,14020102025497146990652),(1895,12618036868861838139465),(1896,13208400242012188368963),(1897,1031423831544316016),(1898,13872528069060052295753),(1899,99517413531805),(1900,102762421305909871135793181),(1901,125906229543045),(1902,1139536612356956200),(1903,911162558709727164258098618413),(1904,138550679928897),(1905,117659958689857),(1906,109963377180737),(1907,1139513522276188212),(1908,14646958014196714102818),(1909,7010609525357036273704),(1910,842272647462354972),(1911,103368729025234195102474310),(1912,70124080872297603135684742),(1913,9298001285797077024812),(1914,120960709206226),(1915,106115020202153),(1916,1139516820744904867),(1917,106114214707345),(1918,117112082866309),(1919,846779546430939180),(1920,9334890206565945901085),(1921,7084387492801674715164),(1922,56826192004436362800431132),(1923,846776245546221608),(1924,103366240075816),(1925,65289669010057028514988190),(1926,14631403698),(1927,8412688192243150168201),(1928,6752319077326712242228),(1929,887299847174111366),(1930,1031445275444158597),(1931,1031441426146468004),(1932,8412688192242478899332),(1933,108203214796076295335501894),(1934,124258908332195),(1935,118210252169397),(1936,7010600518157781876794),(1937,9335007363935180660820),(1938,484579372508107798630940965591815636959236),(1939,529870376669163829950157144080),(1940,1031427680909017221),(1941,100617462030469),(1942,103371053314990781107970127),(1943,71333117390393272435875973),(1944,933445479416864009206282854445),(1945,113945981374128907172192301),(1946,1139538264577581261),(1947,6752287546632903573640),(1948,6936791021113678594088),(1949,559605119375428575655932231843),(1950,567032759611140857305326977187),(1951,1148520721599053990),(1952,881447464110546499220133027885),(1953,7674750867049053757509),(1954,13909331476968385454153),(1955,65289890402512759688601736),(1956,837755300987019325),(1957,76471421103678956757155880),(1958,6863008549520194969746),(1959,995412627181248556),(1960,8707894651365021622436),(1961,1013430876867567776),(1962,8412670129459619012692),(1963,100617462063273),(1964,12618104419557713666070),(1965,104465887043750),(1966,13208332681419566948390),(1967,9371729704300032606326),(1968,104465886912675),(1969,309521886412743344003530326045),(1970,14765711573),(1971,2596457945713033153002973608386601),(1972,69823915650907828718575762),(1973,130307430506668),(1974,13134644792563807584292),(1975,1661898639163588696),(1976,9408875409972389175474),(1977,2089063),(1978,114852675792881974465896477),(1979,114852675792884723244965917),(1980,118761685704885),(1981,35893517131658660651516068895740674108),(1982,2596457951153457622729977198510148),(1983,7121289991998452105383),(1984,7084401007450525270044),(1985,124826203092707527279206450),(1987,990911779286196428),(1988,9335119974268372779052),(1989,69219342074153467959910546),(1990,14020088508101597437981),(1991,1148536115432972469),(1992,8560320680630114459781),(1993,864748859594186816),(1994,1040442026183934116),(1995,7220854769332968556382571364810788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc1f782cb076d 0x26ae29f89aa9f0b 0x39fa5ffc57717fd 0x4145514e7f8a8a) (w 0x1f0c60c4f999c92 0x15a433b87090af2 0x8401182fc9833 0x1a0468a40238822)) (q (w 0xbec38444118aea 0x15d434084111f2e 0x20fc50f8a8d1426 0xbee092872d0de6) (w 0x65c02e853f0221 0x34562ba8aba8823 0x3e6e1da82e5068d 0x3e44d58aa31c91))) (q (q (w 0x1be46eb4f9d80ba 0xfbc16683b69f3f 0x2e927d0c383115a 0x193c76a4fa3901a) (w 0x14fc402887b1f4b 0x44003800f0a72 0x3ea639088909f4f 0x1faa7d5c6df0a39)) (q (w 0x2c0c40d4fad946a 0x20bc39688909607 0x3ec62cf85ae9f5f 0xf418f82dd1d95) (w 0x1c40d8871007e 0x358a765c011001e 0x3c76587eb0782 0x21c64388011000e)))) (q (q (q (w 0x358e44686431121 0x21b2765c51f1c41 0x27d44384fb3864e 0x3ec67d88a6893eb) (w 0x250444a8bd30fe9 0x3c1be83950726 0x1b027dac011000e 0x1a1452f46c18c86)) (q (w 0x15ec62785f49f6f 0x2a3443e80310d0a 0x22444238801107e 0x19241eb888c8063) (w 0x223243ec00f0caa 0x16347d84fb98bee 0x287c5e9889514d2 0x33ac43e86f3107e))) (q (q (w 0x21c437383030612 0x151443d882f1d96 0x4240cb87f51c42 0x3c008803b007a) (w 0x21f411d4fb1800e 0x2924379862f181a 0x3ec47da83e910aa 0xfc01d803d0212)) (q (w 0x20bc76588710dce 0x21ec0088007001e 0xc2c4fb8e210a8a 0x8ee4388fb310e2) (w 0x443fa81970749 0xc2c4fb8007001e 0x29dc128487d90e2 0x21b44328fb519f2))))) (q (q (q (q (w 0xfc01d8327065a 0x1c007882f10e2 0x21c04788730022 0x21f451587eb011a) (w 0x3c003823b100a 0x3e9c44840878022 0x292427784c7110e 0x3b2c43886e7164e)) (q (w 0x20bc43e85771c42 0x3c003823b100a 0xf5c6b1408d8022 0xec007862f047a) (w 0x2194193886d007e 0x3ee2047c871065a 0x1b4c1848c9f038a 0x20fc5098a8d09de))) (q (q (w 0x21941ca808f0de6 0x1b9c193832d10da 0x21f42bb8ecb10e2 0x1c11d8805105e) (w 0x21c44a8011001e 0xc2c4fb808d10aa 0x1b7c600408790e2 0x21ec204888d1732)) (q (w 0x20bc7da88050a7e 0x2360088007001e 0x5e40e289ff0061 0x8444681090612) (w 0x152476186a701aa 0x20047da808d110e 0x211c4348a13143e 0x21943798a77107e)))) (q (q (q (w 0xc9c196808f10da 0x21f42bb808713ea 0x20bc710823b100a 0x44003803d001e) (w 0x21c4373803f0076 0x68c1d240319d96 0x123c26040318062 0xc601889f48077)) (q (w 0x3eca01ecfa91129 0x3c581887114d2 0xfe0188011000e 0x3ebc2c485990b5d) (w 0x44003800f007e 0x1e018803d0062 0x15d459484a909dd 0x3e204852d0e4e))) (q (q (w 0x197a008c6110875 0x184433040318c22 0xfe308843c807b 0x178a043c5e513d9) (w 0x18844f6408d8c22 0x8ee30d89ec811f 0x278a1d2c62313d9 0x1844355443b8c22)) (q (w 0x12a631389ec887b 0x27b2296c62b13d9 0x18b44f645af8c52 0x87e308821e8bc7) (w 0x11fa10ec6110439 0x195c4f6447f8c22 0x186e32d89ec8bcb 0x27b2310c65913d9)))))) (q (q (q (q (q (w 0x17a44f64215842a 0x188e35489ec8bd3 0x27b230ec61d13d9 0x85c4f64437886e) (w 0x83e10789ec842f 0x27b230fc61f13d9 0x84c4f646258c4a 0x86610c89ec8427)) (q (w 0x27b2313cac313d9 0x2d844f6462996c6 0x18b65a489ec8c57 0x27b232bcbd913d9) (w 0x30c44f64659989a 0x105e20b89ec8cb7 0x27b232fcb4113d9 0x2b344f6466198e2))) (q (q (w 0x1aae63589ec8d53 0x27b2432cadb13d9 0x1e644f6486995a6 0x21b63088cb08f33) (w 0x27b2438cd0b13d9 0x328c4f6487399fe 0x21f659d89ec90f7 0x27b2443cdf313d9)) (q (w 0x312c4f6447b88f6 0x22464e089ec911b 0x27b244ace4d13d9 0x1d8c4f649c19c3a) (w 0x9de13b89ec8ec7 0x27b24f1cdfb13d9 0x2a844f649f59c2e 0x29de5e889ec93ef)))) (q (q (q (w 0x27b2550c61116f9 0x384c4f64ac395ea 0x291652289ec959b 0x27b20cdc6110335) (w 0x38944f645638ac6 0x2b6e72789ec95a7 0x27b257acd2713d9 0x22644f64187830e)) (q (w 0x2c0e74089ec9133 0x6ea594ce5513d9 0x3a5c4f641bb8c22 0x2d066e889ec9677) (w 0x27b256acad513d9 0x2e7c4f64b499b02 0x2d8e6a589ec96c3 0x27b25becc0913d9))) (q (q (w 0x3cd44f64987930e 0x2f467b489ec973f 0x3dc25eccf9513d9 0x2de44f64c018c22) (w 0x7e60fc89ec96f3 0xa824f6cd5913d9 0x184451842a18c22 0x18463088abc9463)) (q (w 0x3df255ec7211f49 0x1a0400786cf0da6 0x15d439386450812 0x1b4436b8bb4801f) (w 0x21545dd87068daf 0xbf43c887490e96 0x160c06e83770dae 0x1d2615a86ba8daf))))) (q (q (q (q (w 0x1e460038c4316b5 0x331a5dacf551391 0xb7449c4bbb8b2a 0x302609286e71236) (w 0xeda04ac0070129 0x1c51043b7800e 0x1f0600387c09443 0x2bb246dc00711b5)) (q (w 0x1c5874aed800e 0x30160038c04961f 0x1baa18cc0070631 0x1c23b46eb800e) (w 0x1006003840088ef 0x11f2556c0071559 0x1c201447d800e 0xff600383fc8807))) (q (q (w 0x2ea241bc007106d 0x1c4444ba9800e 0x4a600381289113 0x2d6a58ec0071639) (w 0x1c64d4b5b800e 0x197e003865e981b 0x28f254dc0071535 0x1c67a4a3d800e)) (q (w 0x27e600389f89863 0x344a625c0071abd 0x1c5494c4d800e 0x31ae0038dda9527) (w 0x2252448c0071121 0x1c4fb4895800e 0x31c60038e4293ef 0x53264dc0071c91)))) (q (q (q (w 0x1c56d414d800e 0x2ca60038b2895b7 0x3582641c0071905 0x1c7494ca3800e) (w 0x2d060038b409963 0x3bc25bec00716f9 0x1c0564cc7800e 0x22b600388ac815b)) (q (w 0x38c267ac0071e25 0x1c7044cff800e 0x17fe00385fe9a17 0x3e12689c0071ebd) (w 0x1c7cc4d27800e 0x35660038f9c9a97 0x2022003c0071f41 0x293c00c4d5f859a))) (q (q (w 0x22b40c78ba89ac3 0x2cc04a4d279a4e 0xfbc14b816d1ac7 0x7f44098c1e82db) (w 0x360651a89f0983f 0x1e344f74dd19272 0x2ee26edc6730ee6 0x10bc37487750f8e)) (q (w 0x37ce07a80948f8f 0x30d26fdc21517b1 0xfc2704c6af1ab2 0xe0c4564e139846) (w 0x38761db83489c2f 0x388630780111865 0x38962f482e70dc1 0x2782718cc9b021d))))))) (q (q (q (q (q (q (w 0x16c64b285b1146a 0x221a721c5451f15 0x392610a89f509b2 0x39822d8c32f0b61) (w 0x3936181830905c6 0x16c448b89df072a 0x189e29b86269c9f 0x245a72ac32b1265)) (q (w 0x33da726c5b11c9a 0x16c448b8e4f05ba 0x3a062d88917060a 0x1cbc15c8ba30de5) (w 0x147c0bc89dd1747 0x15c1d58e850212 0x18cc05e8e2f063a 0x25940788b630dc6))) (q (q (w 0xe7c47c83511c9e 0x393417f8e6113be 0x245c74081eb13b6 0x30d44e24e4d8b62) (w 0x30d628f8dcf00ba 0x393c4b28e4d1ca9 0x393619988d69b9f 0xb7476d4dcf9b9e)) (q (w 0x395604386e09c9f 0x20ba28cc4370a31 0xe545278a871d46 0x3a064ef85b1122e) (w 0xe5465bc257196d 0x277c2d889171d27 0x3a066e789651d02 0x3a0447c87c517f1)))) (q (q (q (w 0x373c4b28395149e 0x277e4ef85b1122e 0x20ba5fcc1cd1451 0x35aa6e7c2e105c6) (w 0x9cc1794e818b06 0x33e41f68719036a 0xfc2139cb550776 0xd7c5054b15962a)) (q (w 0x1244245846886bf 0x33e60cb83f096ab 0x3cfa74bc2910d49 0x190c4ee4ecb85ca) (w 0x3bc602e88949db7 0x308c18e4f138c36 0x278279ac2dd1df6 0x16c448b82dd137a))) (q (q (w 0x301c2d0883e9eab 0x16c463989169ebf 0x27f46d781109ed3 0x197c603808b0a3e) (w 0x31e42d085d9107e 0x3df658589de9ee3 0x17647c2c19f0cbd 0x242c7be8c791ee2)) (q (w 0x398446b8e2313b6 0x3d407882dd060a 0x3d5407c89cf0dca 0x22d41bc85b1122e) (w 0x242e47c89df1ed2 0x27841be8f7f1e7d 0x277c48586f9129a 0x242e2d8891705ba))))) (q (q (q (q (w 0x2532711c0570481 0x1b1437c80bd17f6 0x25925fdc90b13be 0x3d5646b890b0666) (w 0x3a7672781eb1d39 0x118435780b51355 0x110c28f89991d16 0x17cc379842d080a)) (q (w 0x176437180570c2e 0x204c5358a490c66 0x1a2c381884f10aa 0x38bc1068e9d13b6) (w 0xb740ff8f55042a 0x25944c788f906de 0x245c4ef86ff1216 0x1aba221cbfb0b62))) (q (q (w 0x2924379851f1d16 0x27743178dd710aa 0x263c47c8e611a3e 0x277c37f890b12ca) (w 0x3cfc4a680f117f6 0x273c372831b180a 0xb74221831f01f2 0x259472685b1122e)) (q (w 0x3a1a221c9e11216 0xa54500490b8a72 0x2cb45e0892d07d6 0x22d44b282df0776) (w 0xd8c1bc8b19129a 0x23e44ef86ff06a2 0x24b64f085b1122e 0x263e16f837d0605)))) (q (q (q (w 0x277c38186f9129a 0x24cc19688d69403 0x15145a04b198886 0x39361be88ac97f7) (w 0x202a743c44319ed 0x1446e74f55833e 0x3cc4fe4c35986a 0x8fc11b861b1cc2)) (q (w 0x3e0a730c213186a 0x25342728f6985ae 0xc245e1837d138a 0x20d42f981c5080a) (w 0x326c5498e610bb2 0x30d408681111a0a 0x213c37389df0a3e 0x1bca61ac85514d6))) (q (q (w 0x21545248c351616 0x110c49986e713be 0x245c58c8e871db6 0x3df45004b0b8b62) (w 0x16c448b8e87125a 0x19745b5492d9616 0x361443b869c9403 0x21de0f583050dbe)) (q (w 0x1c846eb8a091579 0x27144ee8a098df2 0x2534500899910ee 0xc1436e82df1b9e) (w 0x23e44ef86ff03d6 0x2c6422189330dce 0x24b2221c5b1122e 0x277c22189db0d16)))))) (q (q (q (q (q (w 0x85c0e1444391f2 0x21de68686f28b63 0x12d247cc6c50d9a 0x12d624080490f9a) (w 0xc123e6c51f09f9 0x3052496c2e103b2 0xba46e64b0b842e 0x95612a827e9633)) (q (w 0xb7413fc0f916c5 0x1b9c48b89cf1266 0x30d609286e30dca 0x11326e6c0f115f5) (w 0x266431f89cf13fa 0xb941e58c00889b 0x2403781309803 0xdfc16388ac8263))) (q (q (w 0x192477889989b9f 0x24ca6ebc62f0c66 0xcbc19389651c12 0xa3c7744e0989c6) (w 0x3c6c54e8613171a 0x20ba31dc5d90c76 0x3e45c88a9717da 0x3c4c4fe4e61842a)) (q (w 0x1182730c51f1cc2 0x106c7008f55094a 0x343c2218f37105e 0x63c68344a580ba) (w 0x27f401f805d094a 0x25944998e611c42 0x38244e2832f064e 0x367435744a58a3e)))) (q (q (q (w 0x1abe28f82dd1d16 0x110c3578ef719ed 0x245a252c4a5122e 0x24cc1938cf71dee) (w 0x28dc48b46af8886 0x110c4ef835106ee 0x25341bf88ac93fb 0x287c4fe86cb0df2)) (q (w 0x277439086f3107e 0x129422182c71bae 0x22b661a89df0d5e 0x25941978f57122d) (w 0x2a8a51bc6af0886 0x2dce64d821116e6 0x112c11b86b119b5 0x273c226842f0086))) (q (q (w 0x2de43d68e210046 0x1c0c33b8673171a 0x204c51c8a1f0f7e 0x20fc42385850ae2) (w 0x1bcc73a883d1092 0x271478b89990c9e 0x253437c82d51bbe 0x3a7439089171b9e)) (q (w 0x25f44b489fd13ba 0x30d44ef84a5135a 0x276c0f38b7307b2 0x28dc22182c7115a) (w 0x384a011c9e10d5e 0xb0404a444d80ae 0x390474144a58592 0x301407a8e2f16e2))))) (q (q (q (q (w 0x259405e83251266 0xb2416382c1094a 0x110c76b8917024a 0x2f22b8c023116a) (w 0x75c54f8969077e 0x319c579458581ea 0x1614417879d017a 0x2440c580f51c82)) (q (w 0x3b5c48b812504ae 0x15c401188b50886 0x38441de80bc8317 0x3c471a879d012a) (w 0x20bc106858a817b 0x37541f581311846 0x15c412b8c67032e 0x245c092818b017a))) (q (q (w 0x8c45a84431dae 0x2f41978964817b 0x22d42218ed7122e 0x319c1f940bd8046) (w 0x24cc1928965165a 0x3b5c48b8571017a 0x8c45a844304ae 0x67c61183ec8047)) (q (w 0x2594221839107e6 0x63c1df83ee817b 0x24cc1c880bd1752 0xccc196891712ca) (w 0x8c46b84430662 0x10642a28a7c8047 0x4c61bf8d26817b 0x351a0c5c51f08cd)))) (q (q (q (w 0x34e44e44325824e 0x127c25186128887 0x16162958dd88ae3 0x162e39685331405) (w 0x26fa357c72d136d 0x39ec27c482f9ee6 0x150c5dd85951352 0x26ea456c4a1093e)) (q (w 0x159433986810e1a 0x20043de85c10d72 0x1cb43798847108a 0x12740928649136e) (w 0x22d629984a10946 0x1cb43278f6f186d 0x19cc4db88d78a66 0x22d44d7862110ca))) (q (q (w 0xcc4467882f024a 0x1bcc744844a916b 0x26dc396864f122f 0x127409288b5080a) (w 0x2de245ac533093e 0x1654389493383ce 0x1a0447889bb0732 0x28344dd47138d0a)) (q (w 0x26bc49988f10d0e 0x2a144a247138e26 0x26fc4158a1f06be 0x28344dd8721186e) (w 0xcc4467882f0e26 0x26dc32788b50046 0x2d9a389c32f12ba 0x14ac49589a90346)))))))) (q (q (q (q (q (q (q (w 0x292437983270a3e 0x8c0928c37105a 0x25744db864f116a 0x1014456494d865e) (w 0x20b40fe87bb0896 0x127c24e81251052 0x3d4c4d4852b0c9e 0x257441788711442)) (q (w 0x1c844dd8595065e 0x26dc4df88b50046 0x1eee3898673129a 0x28b44fc87d71b05) (w 0xaac5108f530a86 0x165443887bb0d7a 0x253439089bf1376 0x128c24e87130ce6))) (q (q (w 0x8c19888cf105e 0x25744db864f116a 0x1a1c4784595865e 0x233c390894d1bbe) (w 0x16544d289b70662 0x257445a80230346 0x381465d4713865e 0x1a144d78621010e)) (q (w 0x3e471d47bb8ce6 0x24aa020cd6f0082 0x10e45a487d7864e 0x1c21f82f10082) (w 0x21c419888cf0346 0x8c38989bb137e 0xcbc4ae882f116a 0x3d042048ce68083)))) (q (q (q (w 0x23c43dd8041135e 0x14c438989bb164a 0xcbc4ae8595134a 0x22d401189b70c9e) (w 0x127421f8331119e 0x26da020c82f093e 0xcbc4ae45958e5e 0x14b621b852c8e27)) (q (w 0x264430d8ef10e25 0x342a389c82f0082 0x1eee21b87631686 0x1e4a389c7130fad) (w 0x1f5e00b8015001a 0x233a20bc691082d 0x1c4e38988718662 0x8a15ec2bd0d81))) (q (q (w 0x67401145418a82 0x150e2a18022833b 0x8a2cec59d0045 0x165c01141998332) (w 0x16662cc80228b2f 0x8a2c9c5930045 0x12ec01144bd897a 0x17262e480228977)) (q (w 0x8a2a3c5470045 0x14f4011453b8a76 0x14d629a80228a7b 0x8a0d1c1a30045) (w 0x162401145878b0e 0x64e0c980228b13 0x8a0d2c1a50045 0x175401141a18342))))) (q (q (q (q (w 0x17362e680228bab 0x8a2e7c5cf0045 0x174c01145d18ba2 0x12fe2de84be8047) (w 0x16a2261c5bd0985 0x16f42d645a98b7a 0x69e2de81a68b5b 0x38022a4c5bd0a91)) (q (w 0x22c68945bd8a8a 0x1b0612b8aca8ba7 0x357a2afc6ff0abd 0x14fc28c48ad833e) (w 0x22d61108f088a33 0x25ca1c7c221071d 0x1ba46ec494d8e66 0xde01b8e5e92cb))) (q (q (w 0x1bba4b9c3d91bbd 0x1bb439f46ef8df2 0x1cfe50087928ddb 0x7ac77c808705c6) (w 0x190c467888b1732 0x20c040807f0ca2 0xe54237846d08d6 0x33d24bec713121e)) (q (w 0x135418484fd036e 0x3c9c4d287cb149e 0x20403f85290a5e 0x11bc236846b0106) (w 0x1f5a4ccc51f072a 0x29a42cc89ad8b12 0x1c4c4878999138b 0x1c4465989ac9333)))) (q (q (q (w 0x1c4c4e2890e935b 0x19cc61b89b6939f 0x17043ff87bd0e1e 0x1c44250849d0aca) (w 0x243c1ca8999139e 0x25f44db47ff8e26 0x1abc4e247ff8ffe 0x1abe389890f0ffe)) (q (w 0x312a3ffc32b1255 0x233c4958b6301e2 0x1b7c199832b060a 0x233c66588f092fb) (w 0x128c24e82bd1dbe 0x25f44ae42bd8c86 0x1a14547497d8d5e 0x23c44db8643057a))) (q (q (w 0xc0c182839f038a 0x26bc357895d0b2a 0x25f437085d7010e 0xaf416e87fe857b) (w 0x233a15ec6af12ba 0x1c4c48745958666 0xaac67942bd857a 0x24ac74588ce8d5f)) (q (w 0x26dc46b89ac8fff 0xaf44c8870f0ce6 0x1b9c5e3892a92fb 0x2644020890f12fa) (w 0x14ac285497d857a 0x2d9407289a90dca 0x128424f821516c6 0x1654020890f05ba)))))) (q (q (q (q (q (w 0x20a40fe832b1256 0xae4327872f1736 0xe544ae839f11e2 0x2644020890f12fa) (w 0xaf641789b7057a 0x142e199832b0ffd 0x26da2cac72f1405 0x1a9c46747ff8c72)) (q (w 0x266615386ac92fb 0x17362e780b50b99 0x1f5e2c985870fad 0x5d415380950b9a) (w 0x135428b871b0e2e 0x10dc6fe45358a6a 0x14d44df49ad9322 0x13e63eb84f88a6b))) (q (q (w 0x1f5e2f280871641 0x26424e2c5411681 0x1c4c48789c50c9e 0x190c4d749cf8c72) (w 0x3ddc42f49cf939e 0x173c47885650b2e 0x142c4ae81a31536 0x287c5248be70a3e)) (q (w 0x1ae44df882b105a 0x1fc251849d0e42 0x11b423580830102 0x243c29a89a908de) (w 0x26dc34089cf0e26 0x276e4d782bd1376 0x2bb40d280ab0045 0x9f414182a10e3a)))) (q (q (q (w 0xaac47881f10722 0x1ae45cd86730d0e 0xaf44dd84a3093a 0x68c61548f1936e) (w 0x204c2b886d30a1a 0x127c478882903fa 0x273c389890f0942 0x276c39089a90dca)) (q (w 0xaf44dd89b70a6a 0x131420284f88a1b 0x7f43df85050896 0x14ac379883d108e) (w 0x127428689c51322 0x1c4c48784a1093e 0x1c844d486e5139e 0x26ec4db853513b6))) (q (q (w 0x257227cc9bf057a 0x1c4c48784f90a16 0x2edc35c44f98a86 0x1efc3de89b30896) (w 0x20f442388451026 0x128c24f849d0de6 0x142e15e89bb0e42 0x1ae2286c1a30215)) (q (w 0x128c24e86810c86 0x1e4a251c2bd1376 0x26da29ac2e305c2 0x245c20c89910c9e) (w 0x101420c89910a66 0x13e4391849f093a 0x26a22b8c2bd1376 0x131426a85058a0a))))) (q (q (q (q (w 0x20042e0856509fe 0x1bcc41e884703fa 0x1c8c250849f093a 0x20a615e89bb09f2) (w 0x147c2948dd31e4d 0x11ac041808100fe 0x23c627c846f08da 0x19540438c93119d)) (q (w 0x1e4a48bc62f0c7e 0x21c31681e1148e 0x1ffe48b89910ffe 0x18bc3ff81f51901) (w 0x182a3ffc9171322 0x1ffc36e853503ea 0x15c447888290c5e 0x18b40f688708ae3))) (q (q (w 0x1ffe0208991105e 0x20ec37c856514a9 0x1ffc3c982ed128a 0x1c8c250849d036e) (w 0x18b415e89bb09f2 0x179404386050ce6 0x1044c88419105e 0x7f45a38504836f)) (q (w 0x311452a87f90d9e 0x1c8c250849f093a 0x19cc15e89bb09f2 0x20bc2f280870c0a) (w 0x6dc02089910832 0x34a20dbc571121e 0x264420c81b70aca 0x6de2b8890f0082)))) (q (q (q (w 0x1e643b185630435 0x6dc2948f270a5a 0x11ac041808100fe 0x21c27c846f08da) (w 0x1064417862d0bca 0x15c448780411322 0x190c7b784a2836f 0x13e439188f10437)) (q (w 0x6dc4d782bd1376 0x27ac6854505936e 0x14d46138d0a8ae3 0x26444878f270836) (w 0x86c46b87130a52 0x1fc28289b70d02 0x11b423580830102 0x26ec27c872308de))) (q (q (w 0x14d60db89af057a 0x3212367c21b136d 0x14d441784370ae2 0x1b3a282c5050a6e) (w 0x1c8c0db89af0a52 0x26a415e89bb09f2 0x101468e45058a0a 0x19243798829108e)) (q (w 0x26bc28289910a66 0x1c8c24f849d036e 0x6de15e89bb09f2 0x14cc52b8f8f12b9) (w 0x26b415e89bb0942 0x24ac26a806b10be 0x1b9c48789bf1e4e 0x1b1409286e30dca))))))) (q (q (q (q (q (q (w 0x20c040807f036e 0x13e4237846d08d6 0x13e6327850a836f 0x1a9a282c82f0ac5) (w 0x243c4678a03042a 0x7f41978333107a 0x222c25085051e5a 0x11ac23680810436)) (q (w 0x2694237807f0106 0x1c8c5294505836e 0x101425e85750a5e 0x2546d7846508ce) (w 0x11ec28a80f7098a 0x6dc4d284a1093a 0x14fc21b82bd1376 0xf5c107873e88f7))) (q (q (w 0xc9c196890f119e 0xa9423d449d810e 0x179431480870f32 0x29347278792854b) (w 0xccc487895d05ba 0x3c4c467447b8662 0x1bcc282865112ba 0x7f441e89b70e42)) (q (w 0x26942928cc91376 0x1b9424f84a1036e 0xa9615e82a51352 0xc9c196897d121d) (w 0x3a6a24fc2a51256 0xc9c48784a183d6 0x127c152892b093a 0x127419688ce893b)))) (q (q (q (w 0x8e2152c2a51256 0x2e645b0821507c6 0x127616e862103d6 0x233c4df8b0b08f5) (w 0x2644020890f093a 0x7ac4b8447b854a 0xccc4678d8f0c42 0x6dc16e847b12ba)) (q (w 0x2644020890f010e 0x13e44db447b854a 0x1b9c19688cf03d6 0x2694298847b1256) (w 0x2644020890f036e 0x13ac66f4041854a 0x29246d385f5045a 0x20ac4168a8d143e))) (q (q (w 0x1c8425186810c86 0xaf44dd81b7134a 0x1044d781c5136e 0x10dc6bc8304854b) (w 0x14942988f271322 0x20c040807f0a3e 0x2694237846d08d6 0x1c4c48782a5036e)) (q (w 0x2061a88ad880ff 0x86c3738da51256 0x1c4c50f890f00fe 0x1c8425186811056) (w 0x1044d782a5136e 0x10641782bd1376 0x1fe25e81a50045 0x43c1f880f71525))))) (q (q (q (q (w 0x20e29d805d0346 0x2520dbc53d1871 0x15d4382421b8326 0x2f92152c52f0e46) (w 0x11ae38482bd838a 0x29ba236cc3107d9 0xd9473a446f83d6 0x12761668e2288f7)) (q (w 0x1b8224fc6f91ec5 0x12f423044a38ac2 0x15dc202854709d7 0x7da27ccec314f6) (w 0xcbc48941f7802e 0x142e04889268a0b 0x291228ac1a51845 0x149448a4535842a))) (q (q (w 0x158602085e08a6f 0x1d022b1c0411095 0x1045c645718082 0x21602080848bc3) (w 0x1d7a314c0410eb5 0x1043a246c58082 0x1c1602087c88d9f 0x1cda389c0410f85)) (q (w 0x10423947378082 0x1cfe0208b3488e7 0x12123a0c04114b9 0x1040e744858082) (w 0x1d160208ce4839f 0x19e23adc0410f11 0x1040bf46798082 0x1d7e0208c4e82ff)))) (q (q (q (w 0x283a3c4c0411e49 0x10433f47938082 0x15ce02085728cff 0x3062270c04109c1) (w 0x10431d47c38082 0x18ee0788c868083 0x12a23e4c59912bd 0x101467147ff8d3e)) (q (w 0x3d945168d8c9053 0x212e72b8902905f 0x20ba42fc32f17ba 0x21c6607805d0a8a) (w 0x1782445cebb1241 0xc22024c0490f5a 0x220c0ae47ad872a 0xb74370415d9b46))) (q (q (w 0x233e1c98a4e9107 0x4ba46bcf79171d 0x35cc1d284a3119e 0x2d9443084dd01a2) (w 0xb745bd83bf15ce 0x247c5c780f90dc6 0x34637289d9024a 0x27dc068804b0211)) (q (w 0x3e4199896f0cbe 0x2e3c48f89d905ba 0x34609286e30dca 0x247a251cbcd0de5) (w 0x24f2430c3311ef2 0x276443088cf865a 0x344251851f0a52 0x391c5e140d18e46)))))) (q (q (q (q (q (w 0x36f2251c29f0222 0x21864ec80f90a1a 0x233c06889a30a56 0x16432f48f18a3e) (w 0xcc448f82dd0222 0x344199896f0346 0x243e478851f119e 0xd444808f6712a9)) (q (w 0x247c753839106fa 0x27a432583310de2 0x1764199896f0a3e 0x2dea378c9e9121e) (w 0x2d9a487c0591846 0x149443049178346 0x34428f86f1139a 0x14f446b46f1919e))) (q (q (w 0x494372891f13b2 0x21845848c0690c3 0x1bc606889e90de2 0x3444308b090de5) (w 0x13f407885fe90c3 0xcc448f810b181a 0x276429289cd0832 0x233c06881a3122e)) (q (w 0x2184478851f0de2 0x3465e6833312de 0x1bc64e1869f0f31 0x2012430c5891071) (w 0xdf45278f29150e 0xe544e548d785be 0x326c1e189cc91e3 0x3292493c3ed07e6)))) (q (q (q (w 0x39645ec89950dca 0x321c5b280f11386 0x2584197891305ba 0x25c2495c215189a) (w 0x7ac31086a7140a 0xe547484945810e 0xcac497495d9396 0x1c44659886092bf)) (q (w 0x25f61e589cc90c3 0x2524c8cb0f0e35 0x24ba4d2c193034a 0x1c6c4b083cb0652) (w 0xe14645827311a6 0xe444b04273939a 0x11e434c49a99d22 0x234c13f89c28d33))) (q (q (w 0x1ca4501833317ce 0x20e213fc32b125e 0x38ba4d6c6ff0d32 0xccc2ea88d30342) (w 0x1c5a4d7c51f10f2 0x147c7bc49b38d5a 0x9fc4d789c3136f 0x190c195892f05ba)) (q (w 0x26b424b848d1392 0x1c0c42a8a49138e 0xd6437c89c90e52 0x26b64e682731292) (w 0x2a6c64d83c318dd 0x26b44b08391139a 0x1c5c1e886ac935b 0x234a4d7c9cd0e36))))) (q (q (q (q (w 0xcac4d449bb865a 0x25824d4c32d11a6 0x27161c889bf8656 0x258458b833311a5) (w 0x7c44d4892f199e 0xe7c5e349a9935a 0x175c44149ad9396 0x3a444dd49cf8bea)) (q (w 0x26b4497839f1377 0x359c4d4c9a91396 0x271c0f18b78935b 0x1944321863911a6) (w 0x14ac5b289c293b7 0x186c4e3899504fe 0x35b42528cc70c56 0x18ae16e81e3042a))) (q (q (w 0xcf24eec9b11399 0x7c412189c70362 0x6c61418281038a 0x6c40538aed1399) (w 0x213c42a827514d6 0x9cc4a486f90e06 0x26b44e587210722 0x6c61d589a913b6)) (q (w 0x6c41b281971161 0x9cc4a483ed07e6 0x6c64d689cb0722 0x234c19689dd125d) (w 0x6c60d882c71752 0x24ba121c7191399 0x6c44e44281865a 0xa8418b87188363)))) (q (q (q (w 0x3a144028f2f021a 0xb2402b8969046e 0x280c28f89cd1c5e 0xccc46981e30c56) (w 0x2724195892f05ba 0x1c0c42a8a490e4a 0x6c44b083590e4a 0x25244d689cb0df2)) (q (w 0xfb20d8c9a904e6 0x64c0d28ba915da 0x27144dd892e84e7 0x7c4182462b925e) (w 0x18ac16e81b1176a 0x18ac6b389ca8c57 0x1e320d8c1b10ce6 0x18ae4e581b1196a))) (q (q (w 0x249c54983c508d9 0x270a236c32d11a6 0x11b443c892f1f1e 0x18ac7cf88551492) (w 0x190c0d888f5139a 0x11b64e4872d138e 0x25841998e9111a5 0x270a236c46d0c57)) (q (w 0x64c54949279e3e 0xfba4d4c3ed07de 0x46c3c949ad8346 0xf0414049bb8232) (w 0x27324e2c9ad139a 0x271431549db8782 0x6941f949c588da 0x27341e28aed1526))))))))) (q (q (q (q (q (q (q (q (w 0x18ac4d689c511a6 0x147c7aa446d88da 0x2bb449786e71062 0x272c4e686f90782) (w 0x18ae1a889c9072a 0x2234495869f1e61 0x3e472c8b7d046e 0x190c5b1821501e2)) (q (w 0xcac49782dd0e5e 0xc40ff8d1e9257 0x12d4220843f153a 0x17cc36181c503a6) (w 0x204c54687bd106a 0x1a1441e883f108a 0x176437180970c86 0x27146dc8a02938b))) (q (q (w 0x68402b892b138b 0x2734195892f180a 0x18ac4b084430e5e 0x27244e381b111ea) (w 0x2712315c8d308da 0x273471781a100ae 0xcac49782dd16c2 0x110c4e4872f138e)) (q (w 0x234c0d888f512c2 0x12ac01149c58c56 0x68c1f882ab175e 0x190c37388310a3e) (w 0x90a4eec7210df2 0x190c63e82438d3e 0x354c4e649df8e42 0xfc40c981a5012a)))) (q (q (q (w 0x24bc16e89df0556 0xe544e586f913ba 0x23d4342862b138a 0xd444e489c70362) (w 0x249a0c9c8d308da 0x90c76f462b8a52 0x3e7c4e5839512c2 0x20fc4228a1f0f7a)) (q (w 0x2d84371862b0de6 0x1cb432181b111ea 0x714182424385ba 0x2a344958835124f) (w 0xf8460287a100ae 0x110c4588185139a 0x272c1ca83a112c2 0xd444e388f50d0a))) (q (q (w 0xeac16e89c90e5a 0x9fc4ed89608887 0x292443c89c3136e 0x90c2218f9f10aa) (w 0x190c0d888f505ba 0x1cb4469846d138e 0x2582121c9c90326 0x287c1958f9f11e2)) (q (w 0xf94088427f907e 0x2734648823687cb 0xfa464d80f31cb2 0x270c02e8111021a) (w 0x147c2998529132a 0x9fc19586f312c2 0x1cb4121892f0dce 0x6c447a88d30326))))) (q (q (q (q (w 0x11b44e489c70c86 0xeac31584b48327 0x26ec2fd86ef088e 0x176c2ee8a6b180e) (w 0x18c41f86d50d8e 0x31a442a806500c2 0x3e7c3c185a118f2 0x22c44e586f90e42)) (q (w 0x22044ba8393072a 0x7341a886430d0a 0x90e196892f056a 0x90c13fc33312c1) (w 0x6c447a846d0326 0x2c320c9c9c9138e 0x90e0c9894912fa 0x110e1be83bb1351))) (q (q (w 0x111e4af8a8512c1 0xfb41f780931525 0x111c4e6409385be 0x64e0c989490486) (w 0x17da121c1611525 0x1c32223c1d30816 0x122c011446d8b32 0xd8c50544b58b9e)) (q (w 0x1e8616e8e508c57 0x2012440c1990221 0x28045ec8e9b041e 0x3d8a478c08703d6) (w 0x3a8c402492b8a52 0x35cc4024975949e 0xb747278b65042e 0x9dc3f0880492fb)))) (q (q (q (w 0x393c2f2819f00b2 0xb744be85490cbe 0x64c19989610502 0x5d44ae83d492fb) (w 0x136c3b6851d0e36 0x21a434e88390dfe 0x2d240d8887b0426 0x21c310860b0926)) (q (w 0x25f446981eb16f2 0x23c42a444db8326 0x64c4be88d309b6 0x22c437c892a89b7) (w 0xe541c989491396 0x258452788d706a2 0x7d43288333100a 0x23c430588d303c2))) (q (q (w 0x10e437285e508a6 0x114e04389c91386 0x1db637c836318d1 0xe54434ca8712e9) (w 0x25243b689cb12eb 0x23d4199896111ae 0x2aaa3b6c9c90e5a 0x10146a2844b0556)) (q (w 0x2de430589710ce6 0x1db446981eb0c42 0x10dc4ca864f095e 0x147c26d842d08a6) (w 0x1cb40c980870362 0xa5c6b144539392 0x35144a281111a0a 0x18840f5860b004e)))))) (q (q (q (q (q (w 0x10fc013c971010e 0x136e0f580870c42 0x64c26d88f11329 0xe5413f445388a6) (w 0xa0226dc45311a6 0x32cc41c855d1106 0x64c04384db0e22 0x24ba26dc45311a6)) (q (w 0xcb4458896118e6 0x20ac50f8f8d0666 0xad439684af0d86 0xa023b6c6870ca2) (w 0x9fc22988d318e6 0x1aea13fc45311a6 0x29243de88790de2 0x22c47c6885510ae))) (q (q (w 0x1db44ca85e504fe 0x194426d89cb0d0e 0x1cb422988d3056a 0x21c4e481b111ea) (w 0x28d44b0427f8326 0xcb419989cd125e 0xccc4ba896088a7 0x114c47888d289b7)) (q (w 0x188401344538326 0xa0404388d307ae 0x114c13f853d158e 0x9fc29e8f790326) (w 0x252446b89be804f 0x1bcc41f8a1f1f3e 0x2d2446942818e42 0x2584195892f09b6)))) (q (q (q (w 0x9fc0c98861072a 0x252470c86ba84ff 0x1ef44698f9f056a 0x20fc4228b49143e) (w 0x1c8414086f3125e 0x14ac13f89cb0d0e 0x9c4e184390dca 0x193c0c981b111ea)) (q (w 0x27344e48453132a 0x6c6308871c804f 0x9fe4e6886d004d 0x234c19489af125d) (w 0x9e13f8961004e 0x64c0138b1712bd 0x422013c27f12c2 0x3c4581419381ea))) (q (q (w 0x9c282427f9122 0x1a0466b858e8503 0x3ec04a43298c9e 0x3cd207dc0f11c6a) (w 0x14c4740445381e2 0x169c0d144db8c8a 0x14fc5c7862f0222 0x136c4d1805d17e6)) (q (w 0xd445e088bd13e2 0xc241be89550df2 0x27cc77b89010d16 0x16b226dcd430f5a) (w 0x68c77e8d2513d6 0x1fac2488241046e 0x3d9478784fd0222 0x27346518539125a))))) (q (q (q (q (w 0x1eb45e089e909b6 0x28244f844919a86 0x27343f58c471346 0x1244635892d171e) (w 0x1eb44f98ef71202 0x350c184837d12aa 0x136e195896e8923 0x18467508505872a)) (q (w 0x2d143f546f1927a 0x7ac18286dd05c2 0x17456e471d8942 0x1bc472787eb169e) (w 0x1db625081eb0e3a 0x20e60f582e10609 0x39d476b85831179 0x282458486f91202))) (q (q (w 0xb7c4aa850513e6 0x1fac7278305127a 0x2a844d185311072 0x18bc310865d13e2) (w 0x3a841a884a103d6 0x24f41c884da9073 0x83c50087ea90c3 0x20c4ec486d810e)) (q (w 0x18e443f85a70a4a 0xf8c45e858310da 0x904195896f1782 0x1a1c4d1805d0d4e) (w 0x1be443089011412 0x3a841a884a103d6 0xf8e5c7893d1072 0xf8c4aa8b5709b5)))) (q (q (q (w 0x27c41f1c93d03d6 0x1c744a28215139a 0x1bc44f948618c42 0x1c744a2821510c2) (w 0x20e43b646f18c42 0x2b7402e89708edb 0xf8c72787eb0bce 0x20e43b689f313e2)) (q (w 0xf8e25081eb09c6 0x54c4f9849f1179 0x14441d802f0e16 0x25543f58d850846) (w 0x150c31782df05c2 0x1c746fc83050a3e 0xf8c4e68c6b181a 0x128475083510de2))) (q (q (w 0x68c4b7415383d6 0x147c299832b0222 0x1be45c789f11062 0x3a841a8815313d2) (w 0xb7c4aa8c5d127a 0x1fac77e89a300a2 0x328c74d830505c2 0xf8c28289f287c7)) (q (w 0xf8e62e893d1d42 0xa7c28f8f630a85 0x27c2282c43f0c92 0x27640d185291062) (w 0x350c53180f30222 0x1be428289a30a8a 0xe4c45e837d12aa 0xd441f1839513e6))))))) (q (q (q (q (q (q (w 0x328c0a989e91d42 0x1be428289a300ba 0xe4c4f98955117a 0x54c4f4839506fa) (w 0xf8c75083511946 0x136e49e8b8f09b6 0x199c378c7131ce1 0x20d44a6828f0d1a)) (q (w 0x1ef45f88bab0c26 0x21140fe8813151a 0x10bc652883d107e 0x268c37486330bb2) (w 0x15144ec8b630e62 0x3c44b7851f0a86 0x136c2298e8b16d2 0x7140a989e9131a))) (q (q (w 0x24046a18ea105fe 0x31b21f1c3e303c6 0x1e4a26dca13151a 0x36c57286678392) (w 0x13bc27a84c90996 0x2d92385ca13151a 0x8544ec871d85ba 0x1db637186e5171e)) (q (w 0xf8c4e68b8b1da9 0x1db40a989e90c92 0x21861ca8ea09073 0x240437c8e811179) (w 0x235e58489f290db 0x3b5441c896f10c2 0x54c4f486490eda 0x255241cc3e3139a)))) (q (q (q (w 0xdf41c9839110da 0x2fa42fd486d86a2 0x21b477b89010d16 0x54c4f486490812) (w 0x21b61f189cd0a62 0x22f476b8a4b1201 0x1c9475487af0b06 0x1924204886d12de)) (q (w 0x2734298815313d2 0x20fc50f8a8d07c6 0x15bc2c0870490db 0x7c06a84ef0e86) (w 0x17ec62886d30bba 0x10242f98d9b003f 0x27c23a1c5310c92 0x240445e87430d0a))) (q (q (w 0x27cc750839f0742 0x20fc5098a8d10da 0x27a44c688971072 0x20e61f189cd02a6) (w 0x15942c1870d13e5 0x21b633983e3139a 0x199e346867d0ccd 0x27cc478c3a11d41)) (q (w 0x27a476b89010d16 0x2a4c248494982a6 0x3cc49e832b12de 0x14fc0868d0501f2) (w 0x13bc26389d90923 0x27344a488bd10da 0x12424afc05d07c6 0x2e2c4b7449180ba))))) (q (q (q (q (w 0x13bc2c189f310c2 0x273424889d9098e 0x2a3441f86f307c6 0x25d641c89a30eda) (w 0x25d42f9801f09e5 0xf8c4e6898d112e 0x268c4af815313d2 0x3ab44b7401f9072)) (q (w 0x71430d8bc10d52 0x27a42f985fb0bb2 0x2a4a44bc05d02a6 0x65c67d8d4301de) (w 0x27ca4bac3931782 0xcac392893d1bce 0x20fc379897512de 0x7c45e8897151a))) (q (q (w 0x268c02e876d12be 0x190c4f8401f9072 0x7c44bc15313d2 0x25540e28eba803f) (w 0x1c8c2d386f911f2 0x27a44a488f113e6 0x1db41f189cd02a6 0x11ae2358f9691e3)) (q (w 0x20fc5468a1f1d56 0x27a439188791293 0x23c445e857702a6 0x2a624afc3e3139a) (w 0x3c408489758ba6 0x24f416e8c5d1a86 0x225c4af89f30c22 0x1db42a3853f13b2)))) (q (q (q (w 0x184641c89a300ba 0xcac0ff871d1279 0x10b425385d90c2e 0x12ac23484610c36) (w 0x211c40988010b8e 0x1cc40c286f3107a 0x54c4f4886112de 0x7c202805d0eda)) (q (w 0x225c47888bd0aee 0x273441c89a30c22 0x3e44ba471d87c6 0x3bdc480495f9356) (w 0x11ac2e9868b034e 0x2a3450f8d050222 0x27cc39186f3107e 0x23c445e85770e3a))) (q (q (w 0x54c4f4805d0eda 0x184444b83e3139a 0x1bca38ec8391346 0x1db40a989e91292) (w 0xeac16e88da82a7 0x24041958ba3127a 0x1dac7508f01073e 0x68c4b7815313e6)) (q (w 0x88408881790ba6 0x225c02e871d13e2 0x1db441c89a30c22 0x27cc430896e82a7) (w 0x23c64f88b090e5e 0x12ac16e895f1e8d 0xae419586c3127a 0x3a844b7839f1202)))))) (q (q (q (q (q (w 0x160c43689f310c2 0x1ef444088bd02a6 0x27c447886f3108a 0x101430888970e3a) (w 0x1db41f189cd003e 0x7e41c89a300ba 0x1db444b88f10de5 0x18462bb8f7482a7)) (q (w 0x7c509883f02a5 0x20e424889a2803f 0x273400f852513b2 0x1ac4669401f87c6) (w 0x1ac46cb41538956 0x112c0b3828f1666 0x2eac3098bb9165e 0x2a343df8ecf0eea))) (q (q (w 0x20fc42381fd1026 0x10bc2ec8409107a 0x190c34084f287c7 0x182a248ca8d1426) (w 0x7ac20c84f3810e 0x23604686e08d63 0x355238ec63316c5 0x136414d84a510e6)) (q (w 0x18847248acd1ada 0x1db610a89f50a6a 0x39d241cc65d1561 0x218639185330c92) (w 0x293c59c8a270fd5 0x21b664d81108fd7 0x118a440c40d0f25 0x301a052c0ab014a)))) (q (q (q (w 0x17640e686851a1a 0x1af231ec6e30c7a 0xb8c70746bd8b76 0x23c610a8d7e912f) (w 0x1d42393c7271815 0x14cc37947378e6e 0x240c1f388a09293 0x293c59c87f487cf)) (q (w 0x25f64de88bc92eb 0x3a2a4baca2712e9 0x17024c6c89b0a86 0x1514088409f813e) (w 0xe5449f49ab80ba 0x188446e49af8712 0x181e0438606936f 0x280204fc09f0b85))) (q (q (w 0xb1464d49bf83da 0x271663f893e858b 0x27164e2837d1f01 0x276e4628d3d1135) (w 0x1fd20dcc1b91149 0x24b44d5843500a2 0x68c2a18ca30222 0x277e2a38c2e93bb)) (q (w 0x226c77c8ec70f59 0x28b24f0c395149e 0x26e24f5c54315ae 0x14b24fec5990b12) (w 0x30fa296c5e9041e 0x12f40114a0182ea 0x13642004a058342 0x39fc01f827e9417))))) (q (q (q (q (w 0x252307c05d0c1e 0x3fa506c1a11592 0x2d8421c8057054e 0x9fc29a8891159a) (w 0x385431f80ff9692 0x3e44fb8a728a6b 0x8545b289d4941f 0x288637186e51812)) (q (w 0x390429e8b831171 0x246c00c89e516ce 0x2b3455189f71392 0x2e4450782dd05ce) (w 0x27de10a8b6501f2 0x15cc1cd819d02bd 0x35c27788b90aca 0x223c26384091a06))) (q (q (w 0x422447ca8d1426 0xa7c6a583f10626 0xbf44f7888f1392 0x79447e835b1c66) (w 0x14411b81c50052 0xb9c48d80190036 0xb4c36f82dd05d2 0x287c54688491472)) (q (w 0x23c44a88adb042a 0x10e45a489e513aa 0x1bcc41f8a1313ee 0x14d64cf85351442) (w 0x14d629a8c1716c1 0x8dc447cb730899 0x283e39689f093ef 0x20fc5098b1f1179)))) (q (q (q (w 0x283c714812b0de6 0x33e40d18d4b09fa 0x9fc56d8f1307e2 0x29dc07c88950c5e) (w 0x27542958534945b 0x28b229acf13133e 0x3d407c809513da 0xba41738a7719ea)) (q (w 0x308c36e86df05ba 0x28de5ac8a2d8cbe 0x223451b83c10bd5 0x1b74516808b042a) (w 0xc8e516819f0646 0x28de20185eb1119 0x122c25d84ff0a91 0x1a0443b4a478db6))) (q (q (w 0x282447d487793e6 0x271c4f3894f1336 0x23c4789853510ee 0x4ac44a862f04fe) (w 0x150c2e4870d11ae 0x175c523869b097e 0x9fc10a8f13111a 0x4ae0cf81110a3e)) (q (w 0x4aa29ac0dd1951 0xa40f2885d0bd6 0x71456d8cf5146e 0x3c4516819f0116) (w 0x2d945b083c1063e 0x7e2095c2150646 0x4ac0eb85e90bd6 0xc8c5b08b650782)))))))) (q (q (q (q (q (q (w 0x28b4045827f042a 0x2d941e08a368257 0x2d8422981d903d2 0x28b4045812b05ba) (w 0x2b0c32f412b842a 0x2b6c0958057046a 0x4ae10a8adb13ee 0x7e6447822b1899)) (q (w 0x64a115c35b0f1d 0x7e6549818f03f2 0x1bca11ac5830b55 0x18fc3718c1f107a) (w 0x2a4a191c52b085e 0x2dca229c3f11a0e 0xc5c77d45ab858a 0x7e44fb83f11846))) (q (q (w 0x151c08741f98b56 0x1b3452145ab80ba 0x46c20945eb8de6 0x1b34351833f0d9e) (w 0x25947ae861902ce 0x9d40fe8813183e 0xc82209c42f0dd2 0x7e411380571846)) (q (w 0x11dc2d68f868c33 0x308c229469b88fa 0x2a8c64d810888a7 0x21de5518e308f1f) (w 0x4aa447c5290de5 0x3c43c748958062 0x7e40ed889491af 0x68c2a18110912b)))) (q (q (q (w 0x7e40f6803091e3 0x22547d649f78256 0x130a44ac8d713ee 0x23c47aa84610916) (w 0x2f9a245c5450b7a 0x277a46bc5290e5a 0x20fc46b89f78346 0x244c47a8d77151a)) (q (w 0x122c4e189c9138e 0xfc0f4802d03ca 0x28b651a89cc8917 0xaa2115c2d50455) (w 0x67c64d8c23087a 0x2dc2154c12b1356 0x33d40da82a90782 0x343c0fc82290466))) (q (q (w 0x68c25e8452836b 0x356401f854508c2 0x2dc423b42338256 0x2762154cc230986) (w 0x1b8c546883f111e 0x3d54154443d941e 0x343c0da84610466 0xfc2458a2d0a8a)) (q (w 0x7e444a8d590cba 0xc5c5ac41b58256 0x8ce5498095047e 0x8ca154c3bf1a21) (w 0x6d454a878f01ea 0x8ce014885c836b 0x326c3c7831707e1 0x114e0fc8211044a))))) (q (q (q (q (w 0x7b4119845d0061 0x4ac0fc8fad1c26 0x114c1548a93047e 0x37411542339a96) (w 0x252c45989d111ee 0x39b448f445d922a 0x2dc41e089e9087a 0x4ac0188547087b)) (q (w 0xaa4549823f0c5e 0x7640ed81d708a6 0x2c64119448b83f2 0x442119c4530916) (w 0x1e3e119848b8346 0x1e3c317843d0255 0x7e40ec81db03ae 0x114c1548a93047e))) (q (q (w 0x200458885c6887b 0x1b8c50786f3108e 0x11842558a350a5e 0x2a4c11f862f0062) (w 0x4ac01f84530552 0x10f467a81b50f1e 0x5e40fc887701e2 0x6d61198111032e)) (q (w 0x7e40da81ed1f59 0x10f4119887701e2 0x2d940088faa836b 0x114c0da8d5901f2) (w 0x40c226412b8256 0x7e409582310c32 0x4ae10880948207 0x6d631c863f133d)))) (q (q (q (w 0x7e610681d90479 0x147c0d0849f1285 0x4340848afb1156 0xcbc48642339c6a) (w 0x10f2226c1e9087b 0x1136226879f03b2 0x1e7c229c2e71c5d 0x398a30cc05100ae)) (q (w 0x3cac21e478f8582 0x93a42ec10312b6 0x3cfc16480311742 0x8344b48e2f047a) (w 0x113442e879f05ce 0x40c4ad89a30c32 0x256c250843c889b 0x2d2c097443d8206))) (q (q (w 0x2abc6e689a1080a 0x69c0e285d30466 0x293c1a88149060a 0xcbc41f890d151a) (w 0x147c2a187310de6 0x29b4084810d02d6 0x3c4174810312b6 0x6d4226843d1336)) (q (w 0x35cc2a441498dc6 0x4474281090342 0x5244d18e2f01e2 0x268a0a4c44d05d2) (w 0xba40a480571c5e 0x84407d4149889a 0x3ee1748b6509ba 0x14402b84531005)))))) (q (q (q (q (q (w 0x8ce0818d9282d7 0x1136795843d922a 0x37341e58b711006 0x2dc02a445393b2) (w 0xcbc48a4055988e 0x113440184a10c33 0x94a226c10312c6 0x354c6b6824f1cde)) (q (w 0xb9c10681db02d6 0x114c4ec844d0026 0x5fc2da85c48027 0x1ec43db873f0d9e) (w 0x185430b86a30862 0x7144098a8d1002 0x7fc41e883f108e 0x1cbc2ca89c30482))) (q (q (w 0x151c25580b70162 0x118c0cd851f0a8a 0xfc2ec863108ca 0x17421f8979110a) (w 0x392c30c444d812e 0x8545ec84539632 0x27440818963089a 0x1862226c9d50026)) (q (w 0x1134717873f85ba 0x11364ec810312c6 0x1aa221ec2dd0879 0x40c4b1821508a6) (w 0x114e4ec8e2f00ae 0x1e7e2c58bdf1299 0x150c5018f451385 0x1e7c0d081110a3e)))) (q (q (q (w 0x40c4b186850e5e 0x23dc4ea8057132e 0x4c4ec8e2f13a2 0x78c30c445388a6) (w 0x114c164824110bb 0x113421e8e2f00ae 0x11364ec810312c6 0x245243bc79d13b1)) (q (w 0x200a119c2331eae 0x38bc6b6873b1e6e 0x22564ec8b1902d6 0x363c72581c30f21) (w 0x1862507c32f122a 0x94c507ca0f16fa 0x2c6439f8d531e7e 0x258c4ec830b042a))) (q (q (w 0xc12516c1030466 0x258c19789151c96 0x2efa51bcb190206 0x1b3c0bf89c30ace) (w 0x147c2a285470e26 0x54c24087b10f6e 0x1b0c35086a30862 0x1ef469686170be6)) (q (w 0x21144098a8d1002 0x221441e883f108e 0x5fe21f85d912f2 0x118440180ab005d) (w 0x5fc2ca851f1d0a 0x25c0ff820d0452 0x17439f8e2f146e 0x1a1451686e30062))))) (q (q (q (w 0x1cbc11988f71a76 0x18bc4ec810312c6 0x4c4e8844d094e 0x3ad430c423393aa) (w 0x17ca226c10312c6 0x1ca434086f91f46 0x275a350c6310bb2 0x258c4a586a1089a)) (q (w 0x101400989d10206 0x34b2226c2150466 0x17cc40388131c32 0x24544eb81250d02) (w 0x11346008385071a 0x17640ff8233080a 0x27644ea82150c62 0x113600989d111ee))) (q (q (w 0x1cec2528c051a21 0x33d41fe844d046e 0x23dc11989d902d6 0x124c0368254889b) (w 0x10a4687842a80db 0x217403642558012 0x38bc02b82c904aa 0x11341748dcd1632)) (w 0x2764081896311ee 0x215c2330026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048942596),(3,1139516821147558048),(6,14631403653),(7,4612194980717128228937),(8,13423403111),(9,1031441974694322262),(10,14631403667),(11,14631403683),(12,89070240825456),(15,17047134377),(17,118761215754336),(19,14228562004),(21,125358554259597),(24,128108407095399),(25,1188989885118226436),(26,1252030385236402197),(27,163424407381515613989675089924),(28,13208400238713586335751),(29,114912388055181),(30,128108406833255),(31,14362927207),(32,32702415033070411809028937164888071762322244567074),(35,6653284013773808845578436851597316),(36,262470492258837264976979705860),(38,8560158537849054044293),(42,8449514118147069845637),(47,900812294115631236),(53,1148535015250239645),(54,507614962566603457268829946001),(57,435807185773686822540839223349),(63,972888033383817312),(64,100617461989437),(65,7933005281335832813664),(66,1823983139865886726),(67,15369789542),(70,1026936175708119143),(71,131406874599526),(73,7121298999747731169449),(74,11678236816),(76,111225898279994892218408969),(78,111225898279995991998603281),(79,106390194929471084095537169),(81,1062181872851422762905601449992),(82,8560194582591139094669),(86,8560149530649933652113),(88,1044950023857815697),(94,125909316837577),(99,117659959255191),(101,124256760553619),(103,117661972979867),(104,206725232697385),(112,163423802475829895813851561988),(117,10846928735012546469922),(118,1252047977422446610),(119,87971601735816),(125,968374536541282451),(127,1031434278112927846),(128,963870386419851410),(129,12953510057),(131,105565331456064),(137,118210252169363),(143,1139536064278995076),(145,990912328638914717),(146,974901),(148,986391133604241540),(149,824251651749822608),(152,12953542829),(156,102761941677051503249170459),(162,703175634828831635082536239124),(164,900820542130282568),(165,995364242830393397),(166,990894734641045661),(167,2150187987981889525463080228667396),(169,484597983728557160397603940590513384341585),(173,15237560108916392214578),(174,544758000333941082215662436484),(177,106390194929469984315006999),(181,77076917031147807915974742),(182,7121298999747059966103),(183,7084410014100092207265),(191,155099552157969239940925557699305130695533163699038471711688540176),(192,96718788228421267281387537),(195,9335083936124767674470),(197,8560226109437932273753),(200,16912490561),(201,100616052662408),(204,10805813344),(205,14362271847),(206,106113677893728),(208,10805715040),(209,12953329760),(210,106113677795424),(211,7084274890716363227233),(216,140200484675687),(218,13422633063),(219,118210789040224),(220,9298023757608678400028),(221,7010609527556194762855),(227,13134568226422339739683),(231,174245343525658697456788760473825303666694),(239,1031441426414936227),(249,8707894651364685750405),(251,8043699249428938686629),(252,8560113508450185797768),(254,3383639),(258,108203030288100962167349295),(259,900820541996081253),(260,10847144907794660253730),(263,92919941062758),(265,96218610196582),(266,100616656707686),(267,100616522457190),(268,100617059360870),(269,869290396399829088),(270,783718705347706983),(271,819750800901554279),(277,34155954888288459867660308),(278,931038508663427117728634961956),(279,1603346895534333988),(281,963878084679114838),(282,1032480683002317199327327658004),(285,131407277744230),(289,106114751733791),(295,8449410519962276364451),(298,8412634140249716580488),(305,5760474216501333891119185895047188),(313,9408708775685657993312),(314,3383611),(315,1044943977483362406),(316,1135037411917013169),(319,1031424931324297318),(320,14227767361),(323,108203214755541699262816303),(329,126941269622481847776002086),(332,869298092914172041),(334,139100771770549),(335,8412688192243150422181),(336,16040419431),(338,4624849955315617479051654812311612),(340,106115154362527),(344,831920189951852135087438422032),(345,742796666782169733297973993489),(350,12147204133),(354,106114751733921),(377,131403183644834),(381,309519165813126866225137885237),(394,968382783818195111),(396,12819243169),(401,4722830401464919441430),(402,8080529691030267994269),(404,7220854769333153010307561507332164),(431,14020102025498287628341),(436,1135006066506440733),(445,1032479775680835256241600561188),(455,9334899277544122957852),(466,124807925784678),(475,106115691405456),(476,102816619421846),(483,102816619552937),(491,1031423831544315944),(497,62642262883220053145554774862628200454),(498,972883635203448968),(499,869294787264938012),(509,1603406819253313572),(510,108312768168068),(511,109412279795844),(512,116009349562500),(513,124805442584708),(520,968384433756643485),(521,169904020680978540932458298432094385040915389303594344176196648966),(523,1139536613565079654),(530,1026937276964864197),(531,954875284611965060),(532,1026932878649892996),(533,64684283618911041781989420),(536,179226167279687),(537,179227241021511),(538,65289853518031260761792659),(539,118210990497894),(540,14362935495),(541,15301681255),(542,963870937585098838),(545,9408708775136439115872),(547,107598235323386771469082629),(551,977381736400035997),(553,574468863139287716297748848726),(558,37887338776093386457655931532376457301),(559,886442144159626939384837455910),(565,63145550785775388417309552600375066712),(566,139104060285024),(567,815244452360388652),(569,1824016129241743426),(570,94566658056236),(571,112710814679172),(573,2596457951153826557606502915858461),(574,120407396073604),(575,100067035111527),(577,12544182333624384331796),(578,1010261835289832953430967541780),(579,7221280614359363798183568682098724),(581,118760208924768),(584,1032479775865289179032518688788),(586,8707894637617837539461),(590,1044941227764777105),(591,309520676970383365163415199773),(592,125906229469331),(593,68916741670855888258637984),(594,97318390276254),(595,128107467563177),(596,1071984269831225446),(601,871548477452536442068228349969),(602,118761014427744),(603,12396716465226405969936),(604,12396716473473078755344),(605,114912723607648),(606,114912455172192),(607,114912656949345),(608,114912656949392),(609,114912656490593),(617,1825629815405912092242252031639556),(621,1032474637598514425730978979908),(624,3969702804136291953267514457869339968411844612),(627,15301681193),(628,11693407061299534870681953027767661169450737238037),(629,65289410742128094764662880),(633,1044961020786016358),(636,6896516976984538906255478585794580),(642,310372913586998226826962070351825160601629),(645,97318323159199),(646,118760209039456),(648,900812295524974729),(650,869299743725199456),(652,118210990071910),(653,900824940110192799),(662,8560257634633377931366),(666,2292162375397847256624197068423197),(667,963869282277171252),(669,119311441666144),(670,14564384864),(672,119311307448416),(673,14564368480),(675,14564270176),(676,977398781112287329),(685,126941712488478997090025498),(687,837762447812599869),(688,31133492715769044853112836),(689,980563363789814059692827574301),(692,14020102025498287939675),(696,1783450743219552262),(697,484579372508125134325294681740415988711428),(701,871548477452536439868466921501),(706,103367511472574634396368969),(707,121510733455456),(708,139103053766752),(709,1693415589211283529),(711,107599010140682713744089156),(713,121510330736736),(714,1693415589211209793),(715,121510330343520),(716,139103053652064),(717,9298154421375527026716),(718,139103053258848),(720,1032480683002389265717458739241),(721,139103053717532),(722,1139532214645030940),(723,37783433399995283477897301),(724,8154442781860312612961),(725,905316444572663904),(726,9298154428527721807969),(727,1071984269830963302),(728,68311061118291729234288742),(732,1576312102422495262),(733,1648378493627318318),(734,120960574890117),(735,7464243680950011142623852033867809),(740,121510599204960),(741,105564391079989),(742,120960775757920),(743,120960775880800),(744,120960239009888),(745,139648782442614),(746,990910679237263456),(752,1783483732595408962),(753,1071980969417031782),(754,128108474212454),(756,15235047526),(757,316949828879937554757280530470),(764,13134824943146777763941),(767,1031440325292630162),(769,1139538814198841509),(771,1062977070777532518),(772,1032473428561996332260836057124),(775,1031441426146582697),(776,940873120095289137576087494685),(780,117659824472129),(781,128106594902118),(782,131407277252710),(783,128106460668006),(784,128108473950310),(785,140203772993638),(786,131404995551334),(787,7933059333877948137574),(788,1765436344710070278),(789,14020102025498287628333),(790,1031441426146426982),(794,32644797613785568709779494),(795,13134568225872583958569),(797,100617462005907),(798,38689795655755084811575337),(806,2535603288355037357259617449910313),(809,316946805938140662435689111593),(811,115460667629670),(812,1071984266945257574),(813,1062975419631042662),(815,869295345343004774),(816,70126036357782601903390822),(817,108203214782563847118823462),(819,2211032737889233837254991509766148),(821,124826092412250233525387314),(824,126941380505638513257439277),(827,14020102025498623565884),(828,32702359268957250212457692545293912996525304233988),(829,114856365353376896194011196),(831,15053106174029839482925),(836,881446255037152939147771912237),(839,851283137400242204),(842,138551351017513),(843,9335119974268909715500),(844,138554371768539),(845,623987069653133492836201693281),(850,1648379043718709294),(851,1031434827734524070),(852,8560113501852780265574),(853,69218936178212807294337126),(854,16040444007),(855,106115488948257),(856,70126147105811484804194406),(859,21436195036172093023793642868339974214),(862,61151911447828160451754000649919266862),(863,107599010095646715792498733),(864,1139511323186798632),(866,1805968741356404742),(869,14020088513050473963580),(871,1841997538375368710),(875,37782916756040582982565917),(876,15532708014095745040434),(885,869297544702042272),(886,465523227511552005697698957750849952071684),(887,316950432973696283623354155034),(888,33854018603825024037568558),(898,1837526928123854914),(901,38091568504006427437466809384741607941358917754886),(905,1769972933713297474),(910,6752310064630167576677),(915,911161652015353446086694477872),(922,207996898847158477818741964804),(923,1193512181409873986),(924,14499438098204019703812),(925,779215655408902277),(926,14647012050793696116740),(927,963870937584418881),(928,262470491963644309505084358662),(929,7221379650771432484256134839115782),(930,262473817026188621641226010630),(931,37782916796574630708518941),(932,911162558709727166457323036713),(933,3514709),(934,3547421),(935,15237960931483593752626),(938,3318025),(939,2760969),(940,4103511359879034376755541690397597659153285136),(941,158471136067117589551607054342),(942,15827869416879370706970),(943,30529029805961730265759748),(944,124826092376219787239112746),(945,968384433957970022),(946,15385134061506068627506),(947,77076031609960165746770085),(948,3252501),(949,16980074677),(950,8449568158045003128934),(951,3252503),(953,125352715067437),(954,103367511405016791560798230),(955,3350817),(957,3252519),(959,3350823),(960,3547433),(961,2596457951153199170125421045161996),(962,3547437),(963,3481929),(964,59152755433118627688743013153593409540),(965,3350833),(966,139104060186805),(967,6752296556031584272520),(968,815240602794885174),(969,262470491963644302907209203716),(970,3383607),(972,8781695138458540515430),(974,1148518521636102291),(975,34155954888309351930929197),(976,140200014946463),(978,18777313062001057206856292859377983520),(979,3547457),(980,3187055),(981,2251609940124371713167009396408324),(982,139101174407332),(983,933445479859504793384852684860),(985,3763460089245669244944),(986,3285319),(989,7969961830873889579110),(990,3481969),(991,3514697),(992,131403519107230),(993,517250467903340031575309613591159376412718),(994,139100369035427),(995,267426182052135883570458206230),(996,9335047916674335113280),(997,139101174407346),(998,117112082825305),(999,3285329),(1001,3318111),(1003,1062975420436652134),(1004,140203705983159),(1006,842273747377660054),(1008,100616052564104),(1011,774708206148550700),(1012,756693807639068712),(1013,139650594676909),(1017,1026909785281298532),(1018,729668911339962396),(1023,1044959371652358246),(1024,3514721),(1025,963859390498111574),(1026,954852191243370580),(1028,7674638261117061832844),(1029,118758598508689),(1030,3121509),(1033,3383655),(1036,810737003167514676),(1037,864780198695960640),(1038,819744202422255670),(1041,1134996176338190460),(1043,3006759),(1044,13134969057235006455909),(1047,990910679572988040),(1048,37783433399998032055566396),(1050,1603340847884836900),(1051,990909028560691332),(1052,8449626716386238996644),(1053,120960574849203),(1056,1044952225028817029),(1057,7859132718503985037448),(1061,9334872249341571399708),(1062,1026913082406707240),(1064,139102919499930),(1065,124826092412248034099478578),(1071,1139510765645381660),(1072,309521886412729833204916756540),(1074,1062977070777794662),(1076,1031440875518337108),(1078,118760209236104),(1080,990909029500239925),(1081,8449369985366539518054),(1083,7896030715198766735446),(1084,1693422186348159063),(1085,1031433177661751398),(1086,968389382095954022),(1087,37783433377474535756595260),(1088,17614319690375003425671461013129576452),(1089,124258908299445),(1091,8449401512213265662054),(1092,120409074065540),(1093,6715430084533320892470),(1094,8781668110260619231334),(1095,13872528069060052394071),(1096,1031424931324412006),(1098,64684283659449491313180758),(1099,124259243827347),(1100,70126036357782601903415398),(1108,7121298999746791547040),(1110,936854836707729548),(1111,119860458913820),(1114,103366241099820),(1125,57430728737258116637507642),(1127,17047142441),(1128,119860459012136),(1131,1693415589077065815),(1133,855784546461098128),(1142,415961757322706005379592093700),(1144,117110941483104),(1145,119860459044908),(1148,38690164613156207279669284),(1157,7933059328379048050857),(1159,7933005281335363125385),(1160,119860459110452),(1163,972895729965523040),(1171,12148162597),(1173,309521886412743344003463217181),(1174,12148088995),(1177,1062975417752035430),(1179,837768498280669245),(1184,837758600931737658),(1186,8449563648397122256998),(1187,119860459159610),(1188,13872528069060052394057),(1190,111225344823623436009480237),(1196,837764099160416317),(1198,7822288781498077118548),(1199,76774722550804790062940278),(1202,103366958029716727928602697),(1204,9408663733092046110883),(1208,70126147164364328548991108),(1209,477897147441575262054209200181),(1210,846776247359078428),(1211,911162558709718157057434427433),(1213,12752158772),(1214,7121267469050700808220),(1215,855786745685557292),(1216,9297974257601974780028),(1217,990912328639078547),(1219,8781695132960982376550),(1221,869298635421351964),(1222,64382052218047282152800284),(1223,12953542837),(1224,17114292368),(1225,1715941834692034648),(1228,16040583271),(1230,12544222867120810532893),(1234,106114550341728),(1235,138553096503420),(1236,869299194304995424),(1237,117111478624416),(1238,106115624304736),(1239,1139514621720789050),(1240,17114259615),(1241,17114185831),(1242,113945612326644796839477270),(1243,1049464614775734312),(1244,14631403632),(1245,2150123604822501335320604474130436),(1246,1148524020133937302),(1247,1031448572972048517),(1248,8560113501851840716902),(1250,851279839670779932),(1255,881476783329044065650706522148),(1257,864793393506000949),(1261,815243895423434780),(1262,64382421152935907196403740),(1263,110512261300320),(1264,9334921795541387247644),(1265,1031432078418583654),(1269,139102516306016),(1270,9408857408767146664038),(1274,8449568167940607778918),(1275,110513871986784),(1276,17114341520),(1277,574473094970082794893887996036),(1278,139103052890208),(1279,871548476862213607912668135453),(1280,10671546480),(1281,1693423836219629656),(1282,118760745869408),(1283,3088741),(1284,37783285803512049200226349),(1285,117112149655684),(1286,11678261344),(1287,35560459577106646195396927119593840694),(1288,864796144299327633),(1289,3416405),(1290,3481957),(1291,2292174757820739162940200003551238),(1292,1026915284316102803),(1293,14430150854),(1294,124259512311955),(1295,3416445),(1296,100616656314480),(1297,9297974263098257735804),(1298,871548477895258300936769241117),(1299,103366241132707),(1300,107598567364772951415431204),(1301,14020102025496744124445),(1303,98967321321524),(1304,824258248886607975),(1305,2596457951153826530584904748990514),(1306,17114341559),(1308,3547445),(1309,14430150839),(1310,869298094457856160),(1311,105565330604073),(1312,2596440614552556958181613783031846),(1314,1071982616738316390),(1316,3449209),(1318,1148524020133937299),(1319,12617949331),(1320,3121521),(1323,37783433305411993647718429),(1324,125908175700131),(1325,864796144097943616),(1327,4103511359879034376757658085426249045511487494),(1328,9335119980317432512564),(1329,117111478468744),(1330,756693254527254568),(1331,9335083925671353172021),(1332,139102986444981),(1333,3449189),(1334,959364587500781715),(1336,3088725),(1338,797230050293841964),(1339,855784545856962662),(1340,12544222866020157857812),(1341,1531271707766587412),(1343,139103590424749),(1344,12752093228),(1345,120960977666261),(1346,17114341563),(1347,125906699329699),(1348,1135009364772757533),(1349,103366241099939),(1350,3416421),(1352,92919471194257),(1353,106114751733918),(1355,100616656674966),(1356,824256599149428880),(1357,1148524019999678624),(1358,108203214751036998446268454),(1359,855784545857069206),(1362,2924885),(1363,114852675792878126175363117),(1364,2109620692288900978903601092263956),(1366,70125667436400930001584260),(1367,1603338098971279396),(1368,8560320698775009566884),(1369,107602810525747365972279332),(1370,14056905430107817787460),(1371,104465886789779),(1372,99139259480963673854910532),(1373,14020102025497213894715),(1374,13872514558261774164041),(1375,118761551593619),(1376,1697913691146059812),(1378,1873567821650002008),(1379,14497276051),(1380,10805829728),(1383,16980222149),(1384,1148518522240098454),(1385,1148518522239975526),(1386,1139536611417333862),(1387,139103053717600),(1390,8560320675132556468360),(1391,7708197101385844333972135791304749),(1392,2292179711696774761222180664901661),(1393,1135012670756855861),(1396,871547570758171728897123156000),(1397,1044931881915932808),(1398,140200686117008),(1399,119860459126838),(1400,12080971841),(1402,100616253915238),(1403,96721112950556404138606640),(1404,107598382910851810972770345),(1405,140200283398294),(1406,16980344941),(1407,869299194305044649),(1408,139102651064477),(1410,17047126081),(1411,2109620692289638907222691686940680),(1412,17046708349),(1417,13134590746069945851940),(1418,77076142299423560250425488),(1419,125906363785385),(1420,12282282131),(1421,1135009365041324077),(1422,1139516820879155360),(1425,855787295844180131),(1427,3449173),(1428,1022416632558010470),(1429,1076487866035806344),(1431,99135754527523827993837585),(1432,103367511432038939215175702),(1435,911162558709718157058575302673),(1436,103366241132677),(1437,1031432078150107238),(1438,445710706420182415197703643188),(1439,990912329042010308),(1442,8560320698775009304709),(1444,1031433178601300070),(1445,139102919499972),(1446,8449599696438547857613),(1447,76473118411316372855619747),(1448,13909421561056970244156),(1449,12544213862120780636180),(1450,8560284664479895593096),(1451,106115422920868),(1453,97867407704196),(1454,14020102025498287956028),(1455,7708197101385844351988185782779940),(1456,855784546461098086),(1457,824256599686299750),(1458,118209782366374),(1459,118761685704864),(1460,118211795673266),(1461,8560320698774203957381),(1462,119859250946199),(1463,12886376489),(1464,104465886945443),(1466,869299194304921649),(1467,1139514621720625180),(1468,1062975417483559014),(1469,118210252169394),(1470,8375637058864567959654),(1471,12886392873),(1472,107598567378292548068286500),(1473,102762421346442267177951261),(1474,107598567396306945705582628),(1475,972895731106496695),(1476,13134568226422474448964),(1480,118209782268051),(1481,871543943390394556651951104032),(1482,1031448573240443021),(1483,1031427680909017261),(1486,316948317353701132848966860836),(1487,1139538264443166822),(1488,102266461061291),(1489,2393604139115093835673298943713312),(1490,114852675792889672457035836),(1491,1031430429688086701),(1492,106114751766686),(1493,13208332683068834390054),(1494,2596457948433374528592112544874544),(1496,15532644956004581916740),(1497,2596457951152867254853227287904276),(1500,13134568225872584286281),(1502,2596457946921811353642762271891493),(1503,871548476862218113161630056479),(1504,106115020128413),(1505,972894630655205540),(1506,14020102025498287677499),(1507,12617965749),(1508,316950433490362758519331454996),(1509,1139514621720789020),(1511,102816485318820),(1512,69218862391245859177250918),(1513,14020102025497549430813),(1514,17047027777),(1515,1144013265761181725),(1516,905316444975431782),(1517,846814764460440773112898445382),(1518,12215189569),(1519,3088753),(1520,105565330604085),(1521,1044945626281091238),(1522,12148047933),(1523,13872528066311071924311),(1524,12617949221),(1525,12544348967910376710164),(1526,118758598426757),(1527,871548476862227120360885231648),(1528,103367511445551387431854150),(1529,1044945626281091236),(1530,118210252202167),(1531,8560194570494699421841),(1532,107598567364772951415431209),(1533,1031441426146566246),(1534,100067638698036),(1535,871548476862227118711416021021),(1537,1540282755446382614),(1538,140200551833744),(1539,13872528069059850993705),(1540,12013461616),(1542,1031443076219314340),(1543,12215189557),(1544,12214730805),(1545,13909421561056030588988),(1546,1148524020133961894),(1549,14362787959),(1550,12482723893),(1552,1148524020469522592),(1553,106115691372688),(1554,9334876759545918849052),(1556,100067101286444),(1558,118761685827743),(1561,118211795796151),(1564,118761685827767),(1565,106115020070949),(1566,59157542089216054855065195877165727765),(1568,1531274456747122755),(1569,99517815881782),(1571,1031434827398979717),(1572,111227706128470859347492968),(1573,950359038520238226),(1576,13134568228071808999492),(1577,8117382639083251277969),(1578,13134563722822712401961),(1579,12544182333623511719955),(1580,14056833363716612964420),(1581,124259512262803),(1582,12282405028),(1583,1031427680908910636),(1584,69217681669002059599462444),(1585,125906699329580),(1586,38690238323562511285649468),(1592,972895728690340000),(1593,106115154485405),(1594,107599010100150317097525289),(1595,2596457951153642076651117640908836),(1596,2596457951153310035264936822022185),(1597,124830999246169991707115590),(1598,2596457951153642117196160751337520),(1601,8449581673792694313129),(1603,100617462005910),(1604,963870387829194903),(1606,11544125607),(1607,140200484659367),(1610,810742501396193341),(1611,2535603293493341052535310234648626),(1612,1135009372893569078),(1613,12953436321),(1614,117112082866372),(1615,125906699329705),(1616,120960776315059),(1617,117112149811369),(1618,13872528069059850985545),(1619,2190757759251544686370865824809028),(1621,139101174423733),(1622,869298093518225553),(1623,869298093518200977),(1624,972888032108847240),(1625,16980222140),(1627,139103523274797),(1628,911162558709727164258098479149),(1629,71335183677961896250147016),(1630,1042378157802076468892043608100),(1631,972894631594893445),(1632,139102919524565),(1633,972894631594475653),(1634,837768491099987997),(1638,2150175607069896720337866078683142),(1640,13134969048988400787554),(1642,13171551798107648524348),(1643,38690238400132501983690840),(1644,812122821726039217393512292360),(1646,65289410742128095838478472),(1647,14020102025498287956060),(1648,2596457948433226900589728927948841),(1652,20771662155537440301522509057554415676),(1653,99517815881786),(1654,108203214755541697383784486),(1655,1765463836863447070),(1656,1135012671697289277),(1658,108312969625746),(1661,106115489988765),(1662,8449446548206787207213),(1663,11678261405),(1664,12544240881519320178708),(1666,14496817288),(1667,972878135564689544),(1668,140203706032303),(1669,119861063262405),(1671,959377233830633608),(1674,114852675792875926682304571),(1675,9335115467919564652724),(1676,981896881436541108),(1677,8338788606713825362083),(1680,972895729294401668),(1681,7221300422609028972433429892464660),(1685,8560194579840548241553),(1687,125906229502109),(1688,13134590746619634556964),(1689,106115154280476),(1690,11363568181163061444628),(1691,864791745782644800),(1695,111229993524735999197446192),(1696,1134975280180764717),(1698,1044961019443880069),(1700,1135006073687089211),(1702,1044930232648343685),(1703,837755296960454709),(1704,316950433490434824910536146980),(1705,1148518522240229545),(1706,70124781871093701105991844),(1707,7084252354570109820987),(1709,8412688192243150422148),(1710,35893476559411813112462939351843356732),(1712,846776246620684400),(1714,7268809891495854506117),(1715,139104060088493),(1716,1139532216055283766),(1717,20771662145633012960815346511126167597),(1718,100617260679327),(1720,871548476862218111511356252177),(1721,118210789040275),(1722,118759538180246),(1723,13134590743870720876589),(1725,7464550724837109141155108247576621),(1726,104466155495590),(1727,106115422937254),(1728,12953510000),(1731,812122821726079750340384202820),(1732,114852565058374337016070204),(1733,110620845065370569225388077),(1734,972895179471208584),(1735,99517749076101),(1736,124825944748214654507376690),(1738,1032480683002407275170045272084),(1739,33854018603800831694340102),(1740,102763306790159455309299732),(1742,118761685704882),(1743,1031445275242553477),(1744,12617998517),(1746,14020102025499026227260),(1748,130307430383661),(1749,105565331456040),(1750,105565331554472),(1751,110512596828297),(1752,12886376616),(1753,138550679928885),(1754,138550680387708),(1755,12080513065),(1757,89464606297067124970258440),(1759,17047224488),(1760,125355600773225),(1761,1837520880809984030),(1762,1135012122008674428),(1763,118211594469559),(1764,125906632220845),(1765,12886393000),(1766,140200283398291),(1768,12952928310),(1773,8412584591852957442093),(1774,37783433399998032055640149),(1776,103366241099909),(1777,125357748953229),(1778,8560226109437932273733),(1779,139100503318685),(1780,139102986395829),(1781,13134617770966043172905),(1782,107598567396306946577735716),(1783,574473094970082794893888233608),(1784,1026932878649893001),(1785,100616992120976),(1786,119861130395734),(1787,1139532216055365696),(1789,905324141758152806),(1790,968391031967523014),(1791,13422633001),(1793,109962437926952),(1795,7379400247656378327068),(1797,125908712857797),(1798,8412580083309285474341),(1800,7010586999660775391376),(1802,15302459497),(1803,139101174456496),(1804,140200283398255),(1805,968391030155264146),(1806,7121289991998116413584),(1807,102763085447249917576388681),(1810,115461003173990),(1811,118757994406021),(1813,125908847100117),(1814,139100771754148),(1815,1148518522240180368),(1818,92919269867665),(1819,139104060350560),(1820,2251609940123707495251472887627780),(1822,9335034389382376636596),(1823,125358956970084),(1824,783719254432333957),(1825,8449626716386238996626),(1826,118761685409928),(1830,106115422920880),(1831,125906363785349),(1833,1031443076219551877),(1834,125908175700070),(1835,9334872255946358702108),(1837,7084364968756828586048),(1838,12886278197),(1842,6752287546632500854917),(1843,7896017197248293642301),(1844,810733699196231739),(1845,13134644787066249257001),(1847,6383334649110935617672),(1849,851283146057941036),(1850,316950433490457343457825062972),(1851,576918748545432370003441057851),(1852,918828891447042180),(1854,64684652612343164252070021),(1856,20771662145633012813227876524625338397),(1858,118759537926280),(1861,972894629782790313),(1862,6715430087282637553718),(1863,864794494696235072),(1865,1139536063003795501),(1866,7969952806080905289874),(1867,1648379043718709311),(1868,13134581738870489555012),(1869,12148048019),(1871,15235195044),(1873,125906699329669),(1874,1144040212051435666),(1875,9371972928921044222133),(1879,102762421346443917250895892),(1880,9335119974268373672000),(1881,886400735498763035597200678959),(1883,855787295844245674),(1884,815244452360765552),(1886,8449631197442186706988),(1887,104465887043731),(1888,815242252061605928),(1889,1531274456680013844),(1890,702630268661768220),(1891,54709981492775205646696476),(1892,6973684503757633945628),(1893,140200283398310),(1894,14020102025497146990652),(1895,12618036868861838139465),(1896,13208400242012188368963),(1897,1031423831544316016),(1898,13872528069060052295753),(1899,99517413531805),(1900,102762421305909871135793181),(1902,1139536612356956200),(1903,911162558709727164258098618413),(1904,138550679928897),(1905,117659958689857),(1906,109963377180737),(1907,1139513522276188212),(1909,7010609525357036273704),(1910,842272647462354972),(1911,103368729025234195102474310),(1913,9298001285797077024812),(1914,120960709206226),(1915,106115020202153),(1916,1139516820744904867),(1917,106114214707345),(1918,117112082866309),(1919,846779546430939180),(1921,7084387492801674715164),(1922,56826192004436362800431132),(1923,846776245546221608),(1925,65289669010057028514988190),(1926,14631403698),(1927,8412688192243150168201),(1928,6752319077326712242228),(1930,1031445275444158597),(1931,1031441426146468004),(1932,8412688192242478899332),(1933,108203214796076295335501894),(1934,124258908332195),(1935,118210252169397),(1936,7010600518157781876794),(1937,9335007363935180660820),(1941,100617462030469),(1945,113945981374128907172192301),(1947,6752287546632903573640),(1948,6936791021113678594088),(1949,559605119375428575655932231843),(1950,567032759611140857305326977187),(1951,1148520721599053990),(1953,7674750867049053757509),(1955,65289890402512759688601736),(1956,837755300987019325),(1957,76471421103678956757155880),(1958,6863008549520194969746),(1959,995412627181248556),(1960,8707894651365021622436),(1962,118760209195153),(1963,100617462063273),(1964,12618104419557713666070),(1965,104465887043750),(1966,13208332681419566948390),(1967,2596457949944384215644810089177129),(1968,104465886912675),(1969,309521886412743344003530326045),(1970,14765711573),(1972,124826203092707527279206455),(1973,130307430506668),(1974,13134644792563807584292),(1977,2089063),(1979,114852675792884723244965917),(1981,35893517131658660651516068895740674108),(1986,869295345343144038),(1988,9335119974268372779052),(1990,14020088508101597437981),(1991,1148536115432972469),(1992,8560320680630114459781),(1993,864748859594186816),(1995,7220854769332968556382571364810788),(1997,869298094726373546),(1999,14020102025498623172653),(2011,33615965060128384980113481214066568332254124425222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae4342817f0b29 0x66c28f86310e66 0x114c74289d50a8e 0x274408189630452) (w 0xfc0ff842b04ae 0x38bc02b8097042a 0x5fe00989d905d2 0x270c4ea8e9b08b9)) (q (w 0x11e4097817f14da 0x38bc568805704aa 0xba40788dcd10ee 0x95c119801313b2) (w 0x18620bfc2150856 0xff408189631b1e 0x5fe21e823302fe 0x44418c873f0635))) (q (q (w 0x8dc081896308b6 0x2c640b58cf5047a 0xc411989d902fe 0x8cc67a823d0026) (w 0x27640bf8b1902d6 0x354c1288a0e8027 0x5fc58c80130e7e 0x258c185842b04ae)) (q (w 0x3172009c9d90206 0xcbc48a816b83b2 0x4e08189630026 0x22544a5835511ed) (w 0x258c173820d1e7e 0x5fe00989d90206 0x24544598ed711ed 0x66e1a9835706aa)))) (q (q (q (w 0xc940a684971be9 0x19c0f28e670506 0x88447b8eeb1196 0xb9471783cb06a2) (w 0x3d40bf8dcd1006 0x4c0cd894b15f6 0x5364ec810312c6 0xdbc48a876b13ad)) (q (w 0x66c4a5814d06ce 0x4e08189630026 0xe3c18e8dc512a5 0x2520a6c0f905ba) (w 0x32541e383b91c6a 0xdb41b7814d126e 0x5361a880f904ae 0x4220bfce35113d))) (q (q (w 0x5fc092819b8ba6 0xf1c04a805715f6 0x2f5c07c8bf50792 0x2502119c0f915f6) (w 0x24dc6a780fb1cca 0x3e454b8233120a 0x3d2c2af89528467 0x534119801f15f6)) (q (w 0x20620a6c0f90442 0x39a449b80fb1cca 0xcdc1a98355116a 0xd4407c8a97029a) (w 0x3ec732881a829b 0xcdc1ad89d311d2 0x53407c8a970206 0x24fc57d896e81f7))))) (q (q (q (q (w 0x3e4081890701f6 0xd440a68e8f029a 0x363c40d40fb8206 0x367429f80111ae6) (w 0x2a5c08182dd16c6 0x1b4212414d81f2 0x7140e8802f11d2 0x259c2ec84091552)) (q (w 0x24fc16a896112b6 0x29e4538858a80db 0x7b4017840512d6 0x29c0da8afb00da) (w 0x2a6410a83190ba6 0x49407d8b6516f6 0x14fc4ad853d0212 0x25840a6890701ba))) (q (q (w 0x3e4028810d0a72 0x4428e406d8206 0x1b7c028810d0a7e 0x3e472088a500da) (w 0x1cb4562406d8206 0x18bc5c1896b1426 0x1b444889c112ce 0x241c0928e41114a)) (q (w 0x256c0a6853d0a3e 0x43429c89610a7e 0x1b608180f900a2 0x22c0488a5b1c21) (w 0x1b608180f900da 0x85429f80111ae5 0x206c1748b911b3a 0x3e454b810300da)))) (q (q (q (w 0x4418a406d8026 0x2dec36f85170a7e 0x4c07c8a770642 0x14f407c8bec829b) (w 0x68408742338026 0x30e2141c05704ab 0xa0c54c85ab0022 0x8cc6908b65042a)) (q (w 0x8ce00980f90a7a 0x4c07c8bed1a41 0x246a18ac0131b3a 0x244c44f85771726) (w 0xcbc44f4319865e 0x200418c8185064b 0x5240da86f3108e 0x8cc03686e30e62))) (q (q (w 0x390410a853f0a3e 0x2d6c6c78b650422 0x1b7c26e80f9152e 0xc6600983150a72) (w 0x4a1a9c2dd16c5 0x1e9218cc3191b8e 0x227c47181850aee 0x30141e8873b1c82)) (q (w 0xcbc48d890d1226 0xeac119851f0a72 0xffc07d806d029a 0x8546438a971722) (w 0xc5429f83190022 0xcbc48f801301f2 0xc640088215190e 0x3e403683150a7e)))))) (q (q (q (q (q (w 0x2e8c48d40138026 0xeac08480ad0c5e 0x238c5f6851f00a2 0x1b940bf81850e76) (w 0x2b63218ba280db 0x4c48f806d1809 0x1cec7208c9480db 0x1f7472040fb8116)) (q (w 0x241218ac937192a 0x390404a8e690792 0x3ec18a81e50f1e 0x2062036c05100da) (w 0x1b60368b19152e 0x3ee19d86d10681 0x247c10a82111365 0x165448d406d80da))) (q (q (w 0x345218ac813107a 0xba18cc72b18b2 0x246219dc42303da 0x3844053833b1482) (w 0x18fc398891f1362 0x43428f8545121a 0xc840ff80510212 0x4c0368a770dd2)) (q (w 0x66e02b819a86ab 0xd541adcab71031 0xd6a1aac06d153e 0xd6e54f810900a2) (w 0x1b470889b1123d 0x18cc2ec845e86cf 0x152418a8c471232 0x2cc18e82e91032)))) (q (q (q (w 0x15c1ad819b021a 0xd54489852106ce 0x140c19081ff153e 0x4c0368a770dd2) (w 0x10bc4da8ed480db 0x10e44868b490c7e 0x8f20cdc6e50a06 0x20640f680550256)) (q (w 0x197413f8add007e 0x4c281819b00ba 0x15607a80f101ca 0x4ae48f8c0512f5) (w 0x7f43de85bf1661 0xae441e88451746 0x14845f386430d0a 0x246c0cdc7310dca))) (q (q (w 0xeac4718315926e 0xb9c5b88f371e7e 0x247c48c80e501ea 0x4c290873100aa) (w 0x4ac02b806d1226 0xeac1e583148643 0x1cc402a891901ca 0x247c03680130a42)) (q (w 0xc8459e431591c6 0x4ac4bd8317062a 0xc56489806d01e2 0x15c39d8f371031) (w 0x27b2190c0f501e2 0xc8404a8e2f0dba 0x253401888e3042a 0x246403680f50a06))))) (q (q (q (q (w 0x18bc37988450f7a 0x4c29486e50e62 0x301438f4355921a 0xd561aa891a86b7) (w 0x2abc40c81c512d1 0x2d423084050836 0xd9e2a2805d0166 0x2dc436f8efd1031)) (q (w 0x26aa1c7cc051c5e 0xd5430d838f06ce 0x129c379883f151a 0x1b407885030c5e) (w 0x14a439886e5062a 0x2c21aac9190026 0x21042338819041a 0x246a1b3c0570a8a))) (q (q (w 0x7fc19088e3129a 0x1ef41b3890d1756 0x1bcc41e88451026 0x3c4281803f0c66) (w 0x1cc4372831500da 0xd9e48c80130a52 0x3b7c2eb869f0b5d 0x211454687bd0bea)) (q (w 0x2f9c3218685107e 0xc8448d81c511c6 0x15c1b382150d52 0x4c294873100da) (w 0xd6a1b3c3551232 0x2dc440c80511656 0xd541b38095180a 0x247c03680f501e2)))) (q (q (q (w 0x25414d835a86ab 0x7b419d82370152 0xc8412940a980a2 0x354c7178f3f049e) (w 0x2064173824f83b6 0xc8c0ff891f0152 0x183c21c890d1692 0x3d418a873106aa)) (q (w 0x140c03680e501e2 0x93c54b406d8026 0x247c58c881905ce 0x204c67684128153) (w 0x10bc3728595107a 0x6d448984c71236 0x147c2a18cc5121a 0xa0c0bf83ab0b56))) (q (q (w 0xc7448280970342 0xba40788dcd1c5e 0x7fc10682151032 0x21ac009891f0152) (w 0xd6c48f40a980da 0x93e3898cee82ff 0x4240d08c051c21 0x2a4028806d123e)) (q (w 0xa6c56481088537 0xa6e054805100da 0x4c397852500a9 0x3202ac29b1236) (w 0x394c78a84d70b26 0x2a402a89130a86 0x1b7c46d405580da 0x8dc3e0817e8153))))))) (q (q (q (q (q (q (w 0x4440d080950422 0x5fe03685431a0a 0x14042c985870019 0x3c4005817f19ea) (w 0x5fe0368543021a 0x20641738e2f123d 0x44407881a102fe 0x5fe0368543021a)) (q (w 0x8446a98b191e21 0xa6e0bf8051123e 0x25407a8ac90215 0x150c0bf80570536) (w 0x12f4018417f80da 0x151c25e8f468537 0x15c2028409121a 0x1a7c10a888c862b))) (q (q (w 0x17cc76f85d70bb2 0x20fc4228a8d0f7a 0x140c292872f17ce 0x4ac18a86430d0a) (w 0x15448c817f1226 0x238c009850300da 0xa6c05c417f9236 0x206410a8d4d00ce)) (q (w 0x12940d080f10642 0x42402b80891e6e 0x1b40d0805700aa 0xcbc02ac12b02fe) (w 0x1b63d08bd480cf 0x300a095c2dd1ae9 0x952073c5b701ce 0xc5c15180951b5e)))) (q (q (q (w 0x43c2168eee82ff 0x2546d781a109d6 0x9560438882821f 0x367218ac4dd1462) (w 0x1402190c2dd0a7a 0x150c4f58ad719ea 0xd565bb88ba8677 0x16621adc6910029)) (q (w 0x1c3400a84170a92 0x225c26c84df06b6 0x3c4043812b1106 0x393c0f087911462) (w 0xb74182830b03d6 0x106c66e8e2686cf 0x17a479d438f8a8a 0x308c5498bf68773))) (q (q (w 0xb46b243bf877e 0x136416e808c8793 0x104e0d283f0811b 0x86e209821b07e1) (w 0x1b64427854f0e0d 0x325a209c79b04ea 0x104c19f85530ab2 0x10962a1850c8827)) (q (w 0x23f2215c58d167d 0x1b40bf443d8c86 0x4c4778b7b16ca 0x147c292853111ee) (w 0x22fa226c2dd11d2 0x116e47484538666 0x2d7222ec46f18b9 0xf2c340858f19e2))))) (q (q (q (q (w 0x23fc3928b6111fa 0x19241f1445f91d2 0x287c22e840908be 0xb74433883f151a) (w 0x240400986e50a62 0x18fc23786a888bb 0x117476a8ca50c5e 0xb744808e2f00ae)) (q (w 0x23fc39280130dca 0x293c79c445d91d2 0x1524506810888bf 0x125e7608e8501e2) (w 0x7e41dc8f3d0061 0x125c74d87e7041a 0x363c02b845f1ce6 0x11746a98e2f0dfe))) (q (q (w 0x88400985031202 0x114c47784e305ba 0x11321dcc8e311d2 0x1c7443c444d8a5e) (w 0x3b04009846f01e2 0x117616e8333117e 0x23a416e833308bd 0x18bc6aa88be892f)) (q (w 0x292473a833308ba 0x23dc18b88550dca 0x14fc08485751a2a 0x1be46588cff0a8e) (w 0x113447f83a70e4a 0xf446d783cb11ce 0xd4448087a11502 0xc1222ec8e9092e)))) (q (q (q (w 0x125e16e82211d82 0x116a253c5471409 0x5fa22dcb19092e 0x834229417f8a8e) (w 0xb746c78452892f 0x1bcc2028ac089bb 0x1b9401f863308c6 0x2d447b82150452)) (q (w 0x71429f88fb1432 0x3a6c74283670212 0x1cc424b84dd0fce 0x117422d831702fe) (w 0x2a041e88c051b5e 0xee422689010f42 0x342a18bc8e311d2 0x20e21dcc4fd0b0e))) (q (q (w 0x186c296444d8bce 0x11760f08c6088b7 0xc14110808d1d81 0x23616e845306ce) (w 0x114c5be82150c75 0xb74370808d05ba 0x23a4471831711ea 0xb746258304811b)) (q (w 0x234229849789b2 0x238c18b88f511d2 0x37341998ec0811b 0xc14480806b074e) (w 0xc5c47a82dd178e 0x236474808d11c6 0x184c30b828f01d5 0x7fc3318214862f)))))) (q (q (q (q (q (w 0x23a4197808c88a7 0x2843ad408d946a 0x85430d83be8143 0x2360468900877f) (w 0x4420b6c16d07d9 0x2de226ec54700b2 0xd9411a450d88de 0x280c473889d107e)) (q (w 0x11bc2868b571782 0xc9c19588e311d2 0x1c84339808d11ca 0x143647e868111f6) (w 0x2f044738a2b1139 0xcb445f451796ae 0x234472850d0a3b 0x2e540388ebc8a1b))) (q (q (w 0x57c0ac812711e6 0x49e542890080e3 0x14b6046851d11c9 0x23942a9c32b11d1) (w 0x23e44184559811a 0x71423786430abf 0x1c8404688e50dce 0x15645e0889c88df)) (q (w 0x143429688fd08de 0x1194312879888df 0x1a9c47b8405010e 0x13d447d805d0a8e) (w 0x18bc32188ef1d86 0x1bcc55e8a03164e 0x8d4384883f10aa 0x2394373846f0b06)))) (q (q (q (w 0x1c84296850d011a 0xc9c471423591fa 0x234472823508cb 0x1aec05086b8846b) (w 0x352409388e68143 0x49e11a85590dfe 0x2bb41b28caf1139 0xd4422189a911ce)) (q (w 0x2a4c11880ee8887 0x49c22189008463 0x49e2968559046a 0x182a11ac43d11f5) (w 0x2c9c27a84051d3e 0x8d40f5851710aa 0xcac31788e311d2 0x365441f86f3064e))) (q (q (w 0x14b409387230aea 0x23447286e70a1a 0x193c53a8d44824f 0x11d473a42358c5e) (w 0x1be44df88ef046a 0x1b7417187e70b06 0x24b41a8898b11ce 0x7ac64f8b57060a)) (q (w 0xbc404688e50dce 0x182441f423587b2 0x227221ec6491292 0x13b42c18f6d1876) (w 0x20fc5468a1f08d6 0x23f434086430de6 0x1b9c11a88fb08ea 0x154c093808d11ca))))) (q (q (q (q (w 0x239428e808d11ca 0x2344728465011a 0x8d60468c28824f 0x23ca221c531024d) (w 0x14cc237c5930b0e 0x14ac47b84d509f6 0x17642dd44758a3e 0x239227ac5f318a2)) (q (w 0x1192286c08d0656 0x239428688e914d2 0x1ffc35c4517811a 0x147633986010bfa) (w 0x234472845d08c9 0x336404c8ccc88bb 0x15e414487c312ca 0x19cc6c487270d72))) (q (q (w 0x1364257845d0c1a 0x13fc2a186db098a 0x23dc47588670a02 0x1efc41e81fd1eca) (w 0x19dc42287bd108e 0x1c84379883f143e 0x239437384750c9e 0x145c47f88fd011a)) (q (w 0x23a4193898a8133 0x20dc473832b17a6 0x112c21780870dc2 0x135c5418543095e) (w 0x26420284231c16 0x211c3df8f6511ee 0x1bcc41f8a1f06a2 0x1b9c23a864f0e42)))) (q (q (q (w 0x23fc47e808d11ca 0xc9c347445d8a2e 0x101428085430afa 0x1b3437c858f11ce) (w 0x23ec34088310e12 0x287c546835108ba 0x23fc39086f3107e 0x11d447e864f0a2e)) (q (w 0x117604688e50dce 0x14245f880e90e89 0x102c28084e10a86 0x163c1018f1b080a) (w 0x3a62ec8bab085e 0x234472830708c9 0x2a342fa8203838a 0x1b9c23a86f3107e))) (q (q (w 0x1c84327808d11ca 0x11cc41244c58d02 0x13142ed85bb08e7 0x1c9c1448569080e) (w 0x1ae4475883f143e 0x1bcc42287bd095e 0x23447286e708ea 0x131634087210c9e)) (q (w 0x13d4628857908e5 0x1a04390864f0652 0x101441d84c48653 0x15a435c82890652) (w 0x287c47584af0e4e 0x1a0422e88450f7a 0x204c41f8a8d01d2 0x1c84379883d03fa)))))))) (q (q (q (q (q (q (q (w 0x23f4327851711fe 0x1b9c23a8f6511ee 0x3a6433808d11ca 0x3db42a18ca10405) (w 0x3a42a18501080a 0x1bcc41f8a8d11f6 0x193c28b88ff0e42 0x2394373847511fa)) (q (w 0xc1a074c45d011a 0x38ac07442038bfe 0x65c3b380708653 0x2b8c473889d0776) (w 0x80c4718d4906ee 0x20ec04c84ff09b2 0x3a422e851711fe 0x33442140719202))) (q (q (w 0x22740ae81970246 0x239c1958bd311d2 0x10c04386e1106e 0x382c2258451085e) (w 0x1c4202842309ee 0x3a41948543095e 0x211c50f87bf08ba 0x23fc39086f3107e)) (q (w 0x23dc47e864f0a2e 0x23447286e71eca 0x179c78e407188ea 0x23bc7a780708133) (w 0x105473c40e98a8a 0x14040ab88ef0836 0x2340638f4f00e2 0x65c074810b0222)))) (q (q (q (w 0x23bc22a8dfc8247 0x3a408880710a02 0x3d3c09184d5032e 0x48e34f8c4881d3) (w 0x19aa0aecf1b0f25 0x18e452f42038cda 0x105629781268653 0x23a420dc05910d9)) (q (w 0x2bb41e185450a1a 0x240428688e90e36 0x136426a810088a3 0x23bc237807088ab) (w 0x263c473445d88a2 0x23a4074889d17a6 0x20fc50f87230a1a 0x193c4a4823511c6))) (q (q (w 0x1c8c04688e50dce 0x23f422888ef08ba 0x114403888ee81d3 0x171c35786c280e3) (w 0x211c42288010f7a 0x239437386731292 0x14344748395011a 0x159439684af0c9e)) (q (w 0x23fc47e80710f1a 0x23bc23a845d01d2 0x23a411a88e308a2 0x1eb447440718a1a) (w 0xcb476040e98a1a 0x293c074808d11ca 0x3a628688e9072a 0x2c5211ac5470915))))) (q (q (q (q (w 0x240403f8aed0106 0x147c29288f70346 0x110c093841511de 0x143447480e911fe) (w 0x2bb2038c07111ea 0x1192074c71b00fe 0x1c604688e500e2 0x1a046c21317c5)) (q (w 0x16cc3764007858a 0xb160e885fa824f 0xb1220ac213046d 0xb12221cf930d0a) (w 0xaec59b42c58c86 0x24a408188cc8577 0x28e45468d2288a3 0x241a22ec849107e))) (q (q (w 0x16243e44465864e 0x13242b784ee88df 0x1024620870a88e7 0x1a3433e8a130c92) (w 0x207c2da871288eb 0x184c14786a51b2e 0x122e2ec8039153a 0x51c2ab80bf0ccd)) (q (w 0x17dc0e982670286 0x1b8c01c848b0882 0x1a3433e85d90c92 0xf840b48d96817f) (w 0x2a742fb828f04c2 0x2fc1fb83f51da2 0x6141b685c70b86 0x21243a687a70f3e)))) (q (q (q (w 0x204c01c883f151a 0x35c433e85d9107a 0x192437988471002 0x2fe39885330dc6) (w 0x1df20a1c79f1309 0x51e18b80470eaa 0x2bc2133ce2d1e41 0x217c133c267029a)) (q (w 0x237c0a6893a87ef 0x2fe2b580be829b 0x1bf416d811d0685 0x1c4c39c80bf07ee) (w 0x96c0e2803904ea 0x5340a1868d0cfa 0x74c0e48147085e 0x20f440988470f7e))) (q (q (w 0x21243d383e10756 0x1a2c13282610656 0x17642fb81cd0be6 0x1cc4379883f151a) (w 0x47637186490a66 0x185212dc28d01d5 0x1de440f825b1d2e 0x1e7c1f0832b023a)) (q (w 0x20f440988490f4e 0x99413081c9039a 0x2a342f9867d0bee 0x14cc39886f3107e) (w 0x4762ec86490dc6 0x2bc2130c2911d65 0x230a132c01313b6 0x2bc2146c93b1096)))))) (q (q (q (q (q (w 0xa4600988df184a 0x10bc195828d851a 0x211c3df8753008e 0x1b8c29987310de6) (w 0x2c0446943f7830a 0x131646f88d51136 0x13867708b011dc5 0x13844e58f231225)) (q (w 0x13d619588a089c3 0x1316262801309c2 0x2fc2270c56709dd 0x134427084c5085e) (w 0x6141fb87130e72 0x19f43468143023a 0x7440e981c90d16 0x7f42fb85f3039a))) (q (q (w 0xe441f8a8d1426 0x1cc4379883d1026 0x176432486e30a66 0x80c0628508823b) (w 0x7241958037099e 0x1e7c378867d106a 0x101c1fa883f151a 0x7f45f8811d0816)) (q (w 0x17642178613051e 0x1bcc41e88131756 0x1b8c32485330e62 0x14240b38584818b) (w 0xdc3be84cf010a 0x184c1478039062e 0xcac0a1c6e3085e 0x1bcc41e881303fa)))) (q (q (q (w 0xfde37185330e62 0x1e7c3788c550189 0x101c1fa883f151a 0xa3c0fe8bf1023a) (w 0x2eac2ec842f0c26 0x1cc4379883d1026 0x31637186490a66 0xdbc2b4867b0de1)) (q (w 0x131612b85ed0d16 0x133e0b486cf1b85 0xebc2e28441062d 0x15342e243af82d2) (w 0x12c66b884b109a3 0x2a72270c8210d49 0x153c220815b035e 0xebc2e185c50aa2))) (q (q (w 0x20f440985d90b6a 0x1cc437988471002 0x365c37186490a66 0x204c01c84e10ef6) (w 0x12c423885d9107a 0x192437988471002 0x6be29987310dc6 0xa36195832f0519)) (q (w 0x22821d7c4d10b8d 0x99419589031116 0xdbc5af862b038a 0x287c54686bf0d16) (w 0x14cc37980c5107e 0xa3439886e30c92 0x184a062c333018a 0x5a474b85c50882))))) (q (q (q (q (w 0x6b413480610e82 0x1c4c3bc881f04b6 0x1e7c41a867d017e 0x200441f8a8d0f0a) (w 0x101c1fa8039108e 0x9841958333023a 0x61442487a707c2 0x20f440980c506da)) (q (w 0x176429987310de6 0x248205fc6490dc6 0x534133825b9dce 0xcbc03d83ad07ee) (w 0x19bc309407b8756 0x12c413684450e0a 0x1ec2b880610146 0x3ac3bd877f0ac6))) (q (q (w 0x2fc0e285f10392 0x200441f8a1f0f0a 0x101c1fa8039108e 0xcac199811d0816) (w 0x21243d383e104c2 0x204c062836d030a 0x14cc39886f3107a 0x18632486e30bb2)) (q (w 0x6bc2e280a3099d 0x2eac30a8441088a 0xf841308061153a 0xe442388010f3e) (w 0x4742ec883d1026 0x1bcc42487a70666 0x61437186490a66 0x186062836d0e62)))) (q (q (q (w 0x80c389407b87b6 0x5043bc80c10186 0x72412f80eb006e 0x2fe12d893a8147) (w 0x3060098c3311a9 0x7240518115006d 0x2a74378867d106a 0x2a343a6883d1026)) (q (w 0xdb40c283330816 0xab442480c50656 0x4741fa840700c2 0x192429986f3107e) (w 0xde3cf87310dc6 0x4c051c0c111a5 0x19bc1a080bf817e 0x1bc4197832b0cda))) (q (q (w 0x10bc22085c502ca 0x10fc00884c5006e 0x287c41e82750f3e 0xfd44238801107e) (w 0xccc08e84070812 0x184156836d030a 0x1cc437980c500f6 0xde37186490a66)) (q (w 0x72407182631069 0x1de43b480eb0006 0x2fa001c7130bc2 0x19f441a825901f6) (w 0x17142be81650006 0x185421784410b8e 0x10fc00880370c26 0x20f440982750bb2))))))) (q (q (q (q (q (q (w 0x200441f8a8d0e9a 0x101c20483f5108e 0x614199811d0816 0xcac03082ad06da) (w 0x2124062807b065e 0x192429987310de6 0x15ac5df40038dc6 0x1bcc42388010006)) (q (w 0x1b8c32485330e62 0x20d2001c0c5030a 0x1d0418b867d0392 0x170c2e2856b0882) (w 0x211c400883f151a 0x15c43bd840707ea 0x1bcc41e88130072 0x176432486e30a66))) (q (q (w 0x3ac5d585b8806f 0x1d0433e88350392 0x15c43bd86cf0fee 0x176432486e30072) (w 0xebc220848a80f7 0xc01b807b08e2 0x18415682b70656 0x101c06281850666)) (q (w 0x2a34400811d07ea 0x20f441f88471026 0x1e7c29987310de6 0x111a001c6e30c92) (w 0x1a2c31540378c92 0x204c01c83e280c3 0x329203dc5d9107a 0x17dc54683df107e)))) (q (q (q (w 0x2fe2ec86e30c92 0x3d64042816712c9 0xc5c0a1877d07f2 0x184c14780390a56) (w 0x734195842f0dc6 0x2eac32485d90392 0x1a9441383168183 0x211c74c85950656)) (q (w 0x2cbc3dc87bf151a 0x2eac309828f0182 0x14ac2ec86e30c92 0x3060e481cd085e) (w 0x1a3425c8757008d 0x17cc2258b2f0b2a 0x204c54687bf107a 0x17643248815102e))) (q (q (w 0x30e217852b0006 0x1f943c3832b028d 0x7340e480c30182 0x14ac2ec86e30c92) (w 0x1ea46c540c1885e 0x1d4410083dd04d6 0x184c3798595035a 0x20fc0a380471756)) (q (w 0xccc40987850f7e 0x20444078a8d0656 0x30405f85f7100e 0x14ac2ec86e30c92) (w 0x19a43524047885e 0xf74410826904e2 0x1bcc2ca877b051e 0x20fc18b8bab0c26))))) (q (q (q (q (w 0x7419588130f0a 0x201c4088a8d008a 0x74c01b80bf160e 0x1b8c32480470002) (w 0x6217852b0bb2 0x13340ad855512c9 0x278444f401d83fa 0xf145494037864e)) (q (w 0xc22022c3ef07e6 0xdc45040479d8e 0x228205fc2211a66 0x1fd2060c3270206) (w 0x22ac65f810d01e6 0x24b46518f0f1166 0x227c4ee88791292 0xf9404140c38182))) (q (q (w 0x149445588b300ba 0x30c45882a51412 0x228437388310a3e 0x227c4c583910206) (w 0x2e9442a8a490182 0x22dc321833706a2 0x2fc45d86f90e42 0x293c17080468107)) (q (w 0x227a023c2210606 0x20e04180470182 0x1764204840d0cf1 0x30e1cc8070817f) (w 0x11464d83c315fd 0x13602689f8808b 0xd1a062c52109dd 0x301418d40e3879a)))) (q (q (q (w 0x4561bf807081d7 0x31ea08ec6810e4d 0x1c020a0c6e9085e 0x2c7403841438aea) (w 0x5361958906828f 0x25220b2c1a307e1 0x2f7c39341ad8c9e 0x6be396864f035a)) (q (w 0x19c2101c6e30bd5 0x2b5c2e742598bbe 0x1c8434386ba84b7 0x269c2ce88ae84bf) (w 0x98c2cc859a84c7 0x3ddc528825e84c7 0x1c212fc6510e42 0x17a4201426583ce))) (q (q (w 0x9a62f78cbc84cf 0xa365278ed30611 0x1354251428f872a 0x2fca152c53d0346) (w 0x240a0f3c65d03ce 0xab61958af100aa 0xa2636182890d71 0x113215bc3790b41)) (q (w 0x1364505843910e6 0x1f14038431789aa 0xd060e28c5c866f 0xdfe0fa85e516d5) (w 0x34520f8c1f100e1 0x10b40c543998e56 0x204c41f86170de6 0x93a0c5c807151a)))))) (q (q (q (q (q (w 0x12ac69f43ad82ce 0x28a45038ed4875f 0x1a144bb43cd8c86 0xf7615a8cb887b7) (w 0x1c21efca7f00e1 0x32cc2d443f7873e 0x1cb43a443f994d2 0x4a6094812c888b)) (q (w 0x326c0c787c11a11 0x111e1ca83ef07da 0x246a226c3fd0c19 0x1132238c8b90726) (w 0x11365278b39144e 0x122e5e185ff09f9 0x3ac2258c0271225 0xe7c6b387110b12))) (q (q (w 0xf14285821a873f 0x16e404f421b8122 0x131636287ef0973 0xff2266ccc11f11) (w 0x293c543848b0846 0x78467a442390d2 0x68c0858c0d01e6 0x231a267c4d509fa)) (q (w 0x1c2268c9230026 0xff427e41318262 0x234c51d88d489c3 0x17408644f78026) (w 0x82c64d89aa8a17 0x17449780711cde 0x82e26884f71252 0x3e3449d8d6910e1)))) (q (q (q (w 0x82c6bb8a6b10aa 0x2bac49c865d126a 0x3dc0798a93103a 0x1044450805d0a16) (w 0x24c44978929181e 0xc9c19784d109ee 0x14bc29985290662 0x24c426a8efd0a3e)) (q (w 0xc9c27b8929125e 0x14bc29985290662 0x14644208aac8417 0x82c21b861b08b6) (w 0x24bc4948c0f00ba 0xc9c19884f71262 0x14a4299852f0a3e 0x9ee13d80708417))) (q (q (w 0x8dc11c805d0061 0x1e0038e1689ef 0x31c2126c24d00e1 0x1eb2048c091031e) (w 0x142e1ca8a4f1d72 0x354a0a0c1410fa9 0xcac49c450d85ba 0x14865458d608a2f)) (q (w 0x14b64b5832f1235 0xcbc4b581031821 0x153e4b980708a9b 0x31722a8c51712d5) (w 0x27c43ce85539d72 0xcbc48d832b1272 0x9a613484e88aab 0x2f0475c823119f5))))) (q (q (q (q (w 0x15544b581970726 0x155e193891a89d3 0x25ac081893909d2 0x3dc2d544e98aaa) (w 0x15362a6891a8aab 0x154a2acc9f913e1 0x38bc50680570fc2 0x27c42a882dd0a1a)) (q (w 0x15464b5832f1236 0x246a290cde10a41 0x25ac28b832f162e 0x62c6f285f68aa7) (w 0x10ec2ec818b816a 0x4240ff8229007e 0x3c458c899f16c6 0x31740e28eb9087a))) (q (q (w 0x38bc510850300ae 0xcac49c82dd0026 0x246c4e4857713e2 0x22e42a88731065e) (w 0x154c4f2896b09d2 0x3c40018b628ac7 0x78c75c899f00e2 0xb747458c5d0a8a)) (q (w 0x145c4f2832f1236 0x25ac2a885530ac6 0x24e42a8cd810a2f 0x68c29e85ce8aa7) (w 0x2bb40d881648ac7 0x27c203fc54700fe 0x3bdc03841b19ee6 0x13a445c83610acf)))) (q (q (q (w 0x13ca2b4c51712a2 0x10143b18e1503d6 0x22e45f58a7913aa 0x62279c62f09d2) (w 0x24b40f584a1009a 0x15e669589f8809b 0x376c2bc81c504d1 0x18bc02689e51c2a)) (q (w 0x2c9c2798ef700e2 0x22e42bb852f1cea 0x21544e4872309d2 0x27bc37c87231456) (w 0x13a445c89f10a16 0x154c16b86e71392 0x15a428b81b112a2 0x279470a8e80809b))) (q (q (w 0x267c29884e91172 0x3514210827884d3 0x21c64f89710c16 0x9a40f58b79136e) (w 0x88477b89df00e2 0x142c4f781a31392 0x254428589ef0df2 0x1342b485170362)) (q (w 0x3032026c5530aae 0x328c25141b183d6 0x1342a181b084d3 0x23c20d8c3271236) (w 0x24b4171801900a2 0x145c02683271236 0x15041dc84fa8843 0x134193891b1946))))))))) (q (q (q (q (q (q (q (q (w 0xee4282899e8773 0x22e46518421060a 0x1be42b486e709d2 0x27bc0d889e512a2) (w 0xc9c48d804d0a16 0x6c628b8dd10a2e 0x1b7c0268efd0031 0x108617085568773)) (q (w 0x155a251c5511272 0x24e425183b905c6 0x3bec2ac43b98aa2 0x108400c44a38a2e) (w 0x3242a8893900a2 0x127c4f744218946 0x6f431782ef0a16 0x13a445c82370482))) (q (q (w 0x14cc2a88c0912a2 0x145c0d883b9133e 0x6f621084a30192 0xbbe2a88eb91e99) (w 0x145c0de8a011525 0x6f625180c905de 0x22e41ae85691235 0x6f4177c95109d2)) (q (w 0x326c1f4808c837b 0x267c4d5861b06bb 0x27943b98861106a 0xc1437381c503d6) (w 0x215453581031272 0x1be42be872317a6 0x142c1c889ef00e2 0x254427488b90a42)))) (q (q (q (w 0xbbc0d8804d0a2e 0x145c6e88557037a 0x6c62608022809b 0x37341e58b710031) (w 0xcac49c89f1009a 0x14846c7837d12d6 0x1362a6804d05be 0x393404982cd076d)) (q (w 0x1ebc76a409386fa 0x6f629886490812 0x29a2177c3cb16c1 0xcb446e43b793fa) (w 0xed40dd43b9809a 0xee61dc89388377 0x1086026833311b9 0xede1db849f92d6))) (q (q (w 0x2db408443f987f2 0x7ec014802502aa 0x65c5e0830305c2 0xa3c7b5876b07f2) (w 0xa6026842112d6 0x293c59c8a270031 0xa3e199896a8033 0xa638780190051)) (q (w 0xa60148395093d 0x284c5468c3d1b31 0x3e3c4f843f98aea 0x21e419689d51272) (w 0x127e02688dd09ce 0x15d43d782bd07f1 0x2a3423542bd907e 0x128e52689f087f3))))) (q (q (q (q (w 0x62274c32d1271 0xfe43b980710722 0x139c24f8575107e 0x1c8c297804d11ba) (w 0x127c41f8a1f13ca 0x127e7698c5c8033 0x13446e832d1272 0xcb449c82dd0946)) (q (w 0x2374210896b0032 0x43a00cc9ef009a 0x267c20287e30a8e 0x7346b58ce906f6) (w 0x23744f284e70ee6 0x1be424f86e5009a 0xdf445c89510b06 0x59414b83510726))) (q (q (w 0x30546108a4d13aa 0x1c416e8f8f0782 0x1340d18a9b0436 0x644f789f10772) (w 0x59602688dd051e 0x2d944b5806d02fd 0x13416e8f1f122e 0x267c29289d50772)) (q (w 0x640b2851f0a62 0x1c2014c9c90052 0xe7403841658722 0xe2e1c58070851f) (w 0x1c21c8c39700e1 0x78c03842cb8596 0xb26164807083c7 0x1c20f7c1ef00e1)))) (q (q (q (w 0x75c03841dd83ba 0x7960f2807083af 0x1c21c2c38500e1 0x1a4c038438d871a) (w 0xe7612b83a8872f 0x1c21d3c257074d 0x95c129427d84fa 0x94612b825084a7)) (q (w 0xb3a168c25705a1 0x95c03b42cf84ae 0x7ee12b81fa80ef 0x1c2163c2c700e1) (w 0x1bc03843a38746 0xea612b869c80df 0x1c203cc25700f1 0xb0c03842c18582))) (q (q (w 0x1a603480708587 0x2e821dccbcf00e1 0x95c179442184ae 0x1ce039807085e7) (w 0x1c224fc25712b1 0x2ea403844a38dd6 0x1416454807089e7 0x1c2285cba700e1)) (q (w 0x28f403845179536 0x153612b8c8c8a43 0x1c22a8c2571aa9 0x1cec03841df83be) (w 0x155e59180708aa7 0x1c22accb9700e1 0x95c57145699b92 0x161656a80708af3)))))) (q (q (q (q (q (w 0x1c22c5c6c100e1 0x95c706458f9eae 0x167651380708b37 0x1c22dfc25719e1) (w 0x3cdc03845c598a6 0x178669780708ba7 0x1c22f5c2571431 0x278c0384187830e)) (q (w 0x180649980708bfb 0x1c20fbc25703ed 0x2ce403844a5894a 0x7ce0f980708c13) (w 0x1c2307c7eb00e1 0x95c6a4461392ea 0x9ce13980708c2b 0x1d9a30cc78f00e1))) (q (q (w 0x79c038465d84ae 0x1136226807083cf 0x86a038c39f00e1 0x17ac74d421b84ae) (w 0xe7e0ee8cf484af 0x145a331c3591aad 0x282a139c16504e6 0xc1e2ce830703de)) (q (w 0x7be0f781dd1415 0x19a641d830709fd 0x236205fc40f017d 0x3c1a335c1f103c6) (w 0xfdc5e3881d065a 0x7c41cb860c8cdb 0x18bc33985a68cdf 0x2342306c60b0c1a)))) (q (q (q (w 0x18bc32589fb00ba 0x19c45f28e748ce3 0x1b9c37c860d0fe6 0xee462e8947103a) (w 0x11dc23e83ff0806 0x327440285750a5e 0x208c391840107fa 0x1a044dc460d8cda)) (q (w 0x301c41f8a8d1f2e 0x15d4297847708fa 0x10041fe8c9d100a 0x71433688230e46) (w 0x7c43f98ec10c96 0x200c5c3881c8cdb 0x183433686e50dce 0x206a1ffc3ff0802))) (q (q (w 0xcb446885670656 0x1b943368c5d103a 0x11dc1ff853f1006 0x59449f43ff88fa) (w 0x354278460d870a 0xd044e744cb8996 0x40c470466d892e 0x19de02688dc8ce3)) (q (w 0x21bc43a810310c5 0x19ee1fe860a8cf3 0x1b5a346c0131261 0x162413146938d16) (w 0x1a762028aae84c7 0xc0a2acc2e30ab1 0xb947c246a187ee 0x20346f646a58946))))) (q (q (q (q (w 0x11a354c681174a 0xa9c50646af938a 0x1b0651a88a08d7f 0x326c1de82c307d9) (w 0xda0a3c0c3028e 0xef669988a1065a 0x30619880c11135 0x228c504807f1155)) (q (w 0xef445d86e30126 0x1fe45c80c1113e 0x145c03f832d1135 0x1b04060889f0346) (w 0x317c36e844c80ff 0x19cc34088b70a16 0x22dc2b488a2889b 0x11340a183f90df2))) (q (q (w 0x18e4501883f143e 0x30444f898b0032 0xef445d87230aea 0x6645e807f0a5e) (w 0x169c37c8da11145 0x30444f86e30c72 0x22f403f83bd1176 0x21fc45c41439172)) (q (w 0xf641a889c50df2 0x145c76281428a2f 0x1fc2ba852f0032 0x227c1de88bb117a) (w 0x3a8c3fa40198182 0x1fd203fca87149e 0x50e7278c5d03c2 0x145e00c832b1149)))) (q (q (q (w 0x155c30487a10251 0x227c347897f1d7e 0x177c1d641298796 0x22ac7ae8ecf0646) (w 0x20f40fe881309ba 0x8dc31781ff0de6 0x25425280570482 0x78c28687a1141a)) (q (w 0xcac44d88a10026 0x229c197889f0666 0x229445e87250dc6 0x15b42bf85750032) (w 0x39dc12043239d8a 0x4a416480571146 0x22840f182dd1c5e 0x1c94199832b1136))) (q (q (w 0x22f43718ec505e2 0xc941918019114a 0x226a164c019114a 0x227c77683238666) (w 0xdac1d6c36f1e92 0xb2600c88a50592 0x1b478f817f16c9 0x227c27a82dd0026)) (q (w 0x22cc455832f02ff 0xb2429785250a62 0x5fa164c019114a 0x5fe00c88a50a06) (w 0x4428b81b71141 0x1bd4127417f82fe 0x1c0c76681670afe 0x287c76787750e12))))))) (q (q (q (q (q (q (w 0x1bcc41e883f03fa 0x229c4558e070c7e 0x149416487250dc6 0x80a0b3c019114a) (w 0x228c79f81ff1c32 0x20fc50f8bc50e06 0xb2439286e30de6 0x6445288bd0a4a)) (q (w 0x22dc641889a836f 0x151c0db86330c82 0x4a445e416782ce 0xb740b3836f1e92) (w 0x22cc44f8019114a 0x229427a817f007e 0x165445c41298032 0x1c9438488551492))) (q (q (w 0x15d41648019114a 0x22941d681290a5e 0x64452832f0032 0x59e26e80948253) (w 0x22920bfc3d10e35 0x80e00c81b7865e 0x7f43538e070ee9 0x1bcc0cd883d116e)) (q (w 0x18bc45c83ab01ca 0x7e41068b71152e 0x14bc3718e9b0f22 0x363c2c582910e62) (w 0x38bc02b81291176 0x80c44f82dd117a 0x2294199889b1142 0x8a40c5419b8032)))) (q (q (q (w 0x2c64455810903fe 0x18cc2ec800301e2 0x7ac0ec88b71d8e 0xfc02b819b038a) (w 0x226c2c585031c5e 0x1b8c39883330522 0xb7445e81291176 0x644528203113e)) (q (w 0x5ac3c841299142 0x38bc50680570fc2 0x228416e8d8f0a1a 0x80c44f81290646) (w 0xcac00c88a5117a 0x2fba094c019114a 0xc8c452416b8b66 0x264445e418b8032))) (q (q (w 0x66c04589b28337 0x1824782419b917a 0x127c78181e31d36 0x4a41a8818b0336) (w 0x154a00cc019114a 0x2c643fa827f1b52 0x301410a8e2500ae 0xccc44d832b1142)) (q (w 0x32cc38d88af0aba 0x1c3c00c88bd0e22 0x62e37f82628253 0x4a609483bd1149) (w 0x1b3437e88810bed 0x80e37d88528337 0x70a114c0c1036d 0x1fd40ec89690842))))) (q (q (q (q (w 0xb7458c8d8f16fa 0xcac44d88a1042a 0x2f2c1aa88bd0666 0x640948229113e) (w 0xbbc45e41298dfe 0x4a41728019049f 0xcc414e889e84c7 0x4a609482631136)) (q (w 0xcac19680371149 0x1e4a01bc1291142 0x1a2c66f4127824e 0x4a650f8a8d18ea) (w 0x2ab2131c0510221 0x186c02e845b0a32 0x2a345f48b848523 0x79e16381e68593))) (q (q (w 0x14943728831116d 0x226c10a8233128a 0x28d445286630666 0x227c45c801909c6) (w 0xdc45d86f90452 0x12744fc4233917a 0x226c04181eb0c42 0x2284195832d114a)) (q (w 0x22e400c88bd0466 0x22aa119c229113e 0x83c50487f506fe 0x1fc4a284a102ca) (w 0x229444d88b7010e 0x1b9c195832d1bba 0x227c45c801909c6 0xdc45d86f90452)))) (q (q (q (w 0xd8c226407f8466 0x1c8473a85a706a2 0x15d437c8229113e 0x8cc29780371176) (w 0x2284081889b0ca2 0x22ca1b5c8b900fe 0xdac37288bd1f1e 0x1fc4508229113e)) (q (w 0x251446b88b686d7 0x215410a80131492 0x198c19983991136 0x64271836b114a) (w 0x227c45c80371176 0x1fc45082330452 0x67c12884a2806f 0x197c10c8217068e))) (q (q (w 0xdf416f83b51afe 0xcb4049889a80ff 0x227c00c807f1142 0x1fe01b88a30452) (w 0x22f444d82ef1141 0x1fc45283330656 0x227c01b88a305be 0x93a00cc0190452)) (q (w 0x1ac4455403785be 0x18bc321864f116e 0xea203fc0191162 0x1db427a40938926) (w 0x8a645280191162 0x644588a6b0cd9 0x2d94594888c8467 0x20b435d869f0c76)))))) (q (q (q (q (q (w 0x228416e82150466 0xd5434282b90656 0x1fc452872f008e 0x13d203fc229116e) (w 0x11c45283a7006e 0x228201bc07f0dfe 0xdc0f1832b18ba 0x13543134037914a)) (q (w 0xc8c01b88b880ff 0xde4528325114a 0x6445883331319 0x2282114c32b1142) (w 0xccc195889b162e 0x6de45281b7113e 0x2292119c2e114b1 0x163c450424f864a))) (q (q (w 0x93c199832b1136 0x1c94030424f914a 0xcbc114889e80c3 0x15147454229914a) (w 0xcac44d88a105df 0x227c00c88b10666 0x8a4001832f1156 0x93c0db88b7006e)) (q (w 0x15145e14037914a 0x8a6045841a836f 0x30444f898b0c25 0x2bc167424f806e) (w 0x305447883f1052e 0xcb445081a30782 0x227c00c88b10442 0xdc45e824f0182)))) (q (q (q (w 0xb3c4ee889a859f 0x30444f80191162 0x264c31542cf806e 0xc8e371868b0c66) (w 0x292478b81ad1155 0x3e7c041885503d6 0x22ec39186af049e 0x6445880471796)) (q (w 0xb3c060889f07b2 0xdc08188a10dce 0x20e3248948808f 0x3d7a023c0471171) (w 0x3c44be43258c96 0x14a419288b70286 0x2f1c1a887230dca 0x22cc1278cab1176))) (q (q (w 0x6445882dd16d2 0x228401b80c1113e 0xb3c023889b065a 0x151455f848a8033) (w 0x2ae428e40378832 0x21143de88470f7e 0xd9455d4047880a 0x50e32186768183)) (q (w 0x28ac4aa837d178d 0x20fc50f8c730032 0x27cc58489f301a2 0xb3e00f8bd4849f) (w 0x24f400f832d11c1 0x6760ce801886ab 0x25bc1b5c1650c1d 0x8d414c810a8733))))) (q (q (q (q (w 0x151475342998a8e 0x25bc6398354875b 0xdec41f4355859e 0x1a2c06883790b06) (w 0x7c47081cd0c96 0xdec74989f286f7 0x25bc1cc83550032 0x27321bdc9e9059e)) (q (w 0x25bc1ca837b075a 0x2c242d0437b859e 0x27cc0688379107e 0xe641aa801906f6) (w 0x23844f4864b059e 0xf6c1b54355803e 0x1ef41aa89a3095e 0x192c4f88b09108a))) (q (q (w 0x23844f980d113d2 0xd447534355803e 0xd541b585430b42 0x20fc4f4864b1612) (w 0x7c47089f301a2 0x273412788ce86ab 0x36fc00f88e106aa 0x32ac467424f803e)) (q (w 0x93c1aac2cf12de 0x3a92127c01f11c2 0x2382127c24f149e 0x27c21aac01f06aa) (w 0x34441f8a1f1f3e 0x7c470835513e6 0x93c1be89551612 0x7e1aa89f306d6)))) (q (q (q (w 0x7e00f82cf12dd 0x3382068c5271b0d 0xcc448f424f895e 0x341c25242cf803e) (w 0x42c02b8df286ab 0x621b5ca0d0222 0x341c0b3437b8b2e 0xc5a0b3c54700ba)) (q (w 0x85404389f5168a 0x2c1218bcb490c42 0x24f4338896f003e 0x14fc14842cf859e) (w 0x390c26c8c9c8523 0x10743b143998832 0x247c19382ce875b 0xe4400c401f803e))) (q (q (w 0xb1c06183f2859f 0xd2c0ba8c888723 0x621a6c0c7069a 0x243c4af41998332) (w 0x16247c4870e876b 0x1d8c49843bd8e22 0x10860e886928837 0x2b4a226c72f0ced)) (q (w 0x2f7457882dd140a 0x122e1eb830488b7 0x10e43f482770cca 0x12c0958d9d01e2) (w 0x9de5ee8af105ba 0xb7413b8ad3003d 0x19da13bcbdd15e2 0xc14760849d929a)))))))) (q (q (q (q (q (w 0x1ef416e848b11b2 0x6843988083108a 0x2364372801f15a6 0x3a146ce848b11aa) (w 0xb7446682770222 0x118213bcbdd15e2 0xc1467a84690c3e 0x2b4c05a800b0012)) (q (w 0x14c0888bdd05ba 0x19da27acaf104ee 0xbc3178ec11746 0xc12234c00908d2) (w 0x23141ab8469005a 0x13d418d8f3f0756 0x29c05a85290032 0x5e456981a1032a))) (q (q (w 0x1b9413b80530222 0x2f7416e8d9d11aa 0x7a016c01f15e2 0x2b2053c27708b6) (w 0x3cfc0ca8677093e 0x29c294801f15a6 0x1b9410b831b0756 0x1fa457a80f911aa)) (q (w 0x23640888179005a 0x2f7416e8e850916 0x1be441840a795e2 0x283433b88c50a52) (w 0xc2468d834506a2 0xcdc76088df0386 0x122c08888d9014e 0xb7410b831b04ce)))) (q (q (q (w 0x2bd407c88d50dca 0xb45788e850fd2 0x115c2f140a797ba 0x99c3f482a70cb2) (w 0x36bc10c863b0636 0xb7413b802d014e 0xb65ee8af100da 0x164053cc05003d)) (q (w 0x2f6c6ad40ad97ba 0x20f41f181fd11a6 0x233421788d910c6 0x99c2ca867684cf) (w 0x14ac00f80eb0096 0x2d9446a86e3119a 0x18cc5ee8af105ba 0x122c056802d11b2))) (q (q (w 0x2f7457882dd0636 0x6cc01287e8815b 0x2f7462e8af0804b 0x223a012c0ad004a) (w 0x2a340d0883f0e62 0x10140d98aaf01d6 0x1b8c2de85010fd2 0x367446a80250222)) (q (w 0x28c424588d90c66 0x7c0168af105ba 0x1a72056c1c517ba 0x2d441f8461151a) (w 0x1cc429481a70de6 0x6ce31986e307b2 0x2b42c3859311a1 0x2b401e8dee815b))))) (q (q (q (q (w 0x44403681c50366 0x367401f88d5004a 0xb4518848b11b2 0xf65ee8af105ba) (w 0x1b64628aa70709 0x2bc45ee803d18b9 0xf4464780ea807b 0x44401e8cff032a)) (q (w 0x2bc416e8a31004a 0xf65ee801f005a 0x3b04001817f1419 0x7c01e88cd060a) (w 0xb74088848b11b2 0x2f740168a31004a 0x504680402595e2 0xb62ec8633003e))) (q (q (w 0x143c00883a50dc1 0x2bc416e8b650a7e 0xf8201ec02517ba 0xeac3e786c50562) (w 0xd4240831d0ee2 0x20043ba85c701ca 0x21642db81fd0f4e 0x2ecc52b884f10b6)) (q (w 0x61437c8a2b0632 0xd61b88577098e 0x2b676586250fb1 0x236441e88d70ced) (w 0x3943ba836703fa 0x3ae46986e50a3e 0x3ac18f86250e2d 0x7c216802505ba)))) (q (q (q (w 0xd446f8af117ba 0x2b4c04b80ad118a 0x151439888d3003e 0x10e4372843f0a8e) (w 0x10b401e88d5007e 0x2bc416e832b10c6 0xd6012851f17ba 0x18bc08480b508c5)) (q (w 0x13bc37980e5080a 0x7f45098a491806 0x170c3fc87fb0ffa 0x15dc0c284c70dca) (w 0x122c46c403d80b2 0x2d433b87e111ae 0x1bcc202862f08c6 0x1ff45098a4909de))) (q (w 0x131c37282dd0ff6 0x1bca056c0590aee 0x2c9c52484ef1e86 0x122c0a188d881d7) (w 0x14185ba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31133566489232894897692717),(1,3800484196077745479725),(2,14942159955973048942596),(3,139101174456489),(6,14631403653),(7,4612194980717128228937),(8,13423403111),(9,12282306646),(10,14631403667),(11,14631403683),(12,1277980),(14,8376927351290867061626189736648754),(15,254),(17,118761215754336),(18,118758530621480),(19,14228562004),(20,14228562032),(21,125358554259597),(22,3800484190580992712724),(24,128108407095399),(25,1188989885118226436),(26,896308689185865757),(27,125908377215157),(28,13208400238713586335751),(29,114912388055181),(30,273619924338596535791876332327825744338973),(31,14362927207),(32,32702415033070411809028937164888071762322244567074),(34,140200686092457),(35,513185192341309917337010310462732262572105),(36,262470492258837264976979705860),(38,1384560),(42,824257699197231156),(47,900812294115631236),(48,14020088501502380302381),(51,100617394921537),(52,86321394720812),(53,1148535015250239645),(54,517260604402759007906217358845610633412648),(55,86321126219820),(56,9334917291937733541932),(57,435803255584167921488086081580),(59,918813498284212269),(60,918820095353978925),(61,7646760605861822893744479353348169),(63,968391031363125350),(64,100617461989437),(65,13872528069059851067465),(66,1823983139865886726),(67,15369789542),(70,8560194570495102099558),(71,131406874599526),(72,972895729965408415),(73,138554371514413),(74,11678236816),(76,125908175773859),(78,111225898279995991998603281),(79,106390194929471084095537169),(80,4103511359879074951480686716821763452901244934),(81,7305734904285540024360),(82,8560194582591139094669),(83,12819292304),(84,950363987262120080),(86,264164322246979930716680142172248128483317527880204317),(88,1044950023857815697),(94,125909316837577),(95,487303126885849986572636982142785829486598),(96,14020102025497213886493),(97,139101174472748),(98,102762273749972779681857604),(99,117659959255191),(101,124256760553619),(103,117661972979867),(104,99136086636484344456749124),(112,163423802475829895813851561988),(113,9408686257138100986026),(115,12618009843415648559123),(116,1148536665725739104),(117,573070069900005375982761868556523574829138),(118,1252047977422446610),(119,87971601735816),(125,11584834534455803985946),(127,1031434278112927846),(128,963870386419851410),(129,12953510057),(131,105565331456064),(135,465542171180979666169953345879644259934293),(137,118210252169363),(138,106115557187628),(142,911161652015335430038917554224),(143,1139536064278995076),(145,111229993745420627611582568),(146,974901),(147,255924466289007790961476879868033769665324404220936196),(148,1032480683002389265719606222889),(149,118759538204822),(152,12953542700),(156,102761941677051503249170459),(160,6752323574879025438760),(162,703175634828831635082536239124),(163,139101174423596),(164,900820542130282568),(165,995364242830393397),(166,105565196312628),(167,2150187987981889525463080228667396),(169,484597983728557160397603940590513384341585),(173,15237560108916392214578),(174,32702415033070578003093229486564827089663913148420),(177,106390194929469984315006999),(178,106115557138476),(179,7416415372031902875744),(181,871548476862213607912668569632),(182,869299194304979095),(183,7084410014100092207265),(192,96718788228421267281387537),(195,9335083936124767092780),(197,139103052759068),(200,16912490561),(201,100616052662408),(204,10805313564),(205,32519783070739305150512144114379777160194314780676),(206,106113677393948),(208,10805715040),(209,12953329760),(210,106113677795424),(211,7084274890716363227233),(214,13872528069060656373833),(215,37783285803524695194673200),(216,7969912284128411254880),(218,13422633063),(219,959377234703327396),(220,9298023757608678400028),(221,7121289991998452072551),(222,316950433342806823076943700028),(227,13134568226422339739683),(231,174245343525658697456788760473825303666694),(235,92919806844972),(238,99516876611628),(239,1031441426414854188),(241,99517145063468),(242,92919806599212),(243,1031434828539830316),(247,959382731254702124),(248,125906229436460),(249,8707894651364685422636),(251,8043699249428670226477),(252,8560113508450185797768),(253,8412471993069535789101),(254,3383639),(257,124825944788752548711850034),(258,108203030288100962167349295),(259,900820541996081253),(260,10847144907794660253730),(261,6510288949),(263,92919941062758),(265,96218610196582),(266,100616656707686),(267,100616522457190),(268,100617059360870),(269,9408708764689601658925),(270,783718705347706983),(271,819750800901554279),(276,118760746262673),(277,34155954888288459867660308),(278,931038508663427117728634961956),(279,1603346895534333988),(280,7121240442505738322067),(281,125908175724707),(282,110513871716448),(285,131407277744230),(289,106114751733791),(294,102816082649132),(295,21270183513564994954152550458213113897),(296,95668988559405),(297,102266259726381),(298,1031439775671165030),(299,1026920232118280237),(300,15495773987504701005869),(301,1139529467276034144),(303,309519166034447235772085248029),(304,108203214755541699262930991),(305,118758598508677),(306,125905424130092),(308,68916741670850389425332384),(313,1148524019999047724),(314,3383611),(316,1135037411917013169),(317,6936768498718703976492),(318,8707709976289287110700),(319,1031424931324297318),(320,14227767361),(321,972870438312091744),(323,108203214755541699262816303),(324,111225898279994892218925103),(326,125906699329648),(327,103915996815404),(328,968384432145727590),(329,126941269622481847776002086),(332,905329640591327328),(333,8597209673972388257888),(334,139100771770549),(335,8412688192243150422181),(336,16040419431),(338,68916704777362242811633760),(340,106115154362527),(342,12080128052),(345,742796666782169733297973993489),(347,1032480683002389265716452073501),(349,911162558709718157058575278097),(350,62643540734452854289236633930250756164),(352,97318524493868),(353,106114751782956),(354,107598567396306944564568109),(355,106114751733804),(356,1032498818955759357658237935689),(357,106114751537196),(359,106115556016156),(360,864788446912315437),(375,959377233830912169),(377,131403116462125),(381,309519165813126866225137885237),(387,7859263338287885336620),(394,8449577160296321319059),(395,1031441424938508390),(396,20771155055678431459010425711363588155),(400,118209782390880),(401,38690238377612853840928813),(402,316950433342806820876242493481),(404,500916914047733688266597211885199369158662),(411,139100368953388),(413,1139527814787383392),(416,12282404901),(422,7896053243094186147991),(425,824258248953741414),(426,65288746564751006645682220),(429,1139541013222342803),(430,70125113998064766646755430),(431,14020102025498287628341),(435,139103590342837),(436,1135006066506440733),(437,972878136504295520),(445,121510329843740),(447,8449626709787826757734),(450,103916399665196),(453,103916399468588),(454,139100906020908),(455,7859218307786753507461),(456,1139516819939524652),(459,139104127590444),(460,1031448573777617065),(462,9298010295745849294893),(463,887308643468460076),(465,139100905775148),(467,9298023808194401501229),(468,138554371571757),(470,8449577170191120375910),(471,111229993889535815687438384),(474,76774722550810287956967542),(475,139100368535648),(476,102816485244972),(478,9334917295786024239148),(479,7416460417374965014630),(483,102816619552937),(484,887305894957990021),(486,316948317538155052889696215076),(491,1031423831544315944),(493,911162558709700141009657503785),(494,911162558709727164258098454569),(495,139103590424620),(497,62642262883220053145554774862628200454),(498,972883635203448968),(499,869294787264938012),(507,139100905971756),(508,69293717044111111969579834988202524760),(509,1603406819253313572),(510,108312768168068),(511,60755200886653211728683052),(512,116009349562500),(513,124805442584708),(520,968384433756643485),(521,20771662180297449902364746847497969714),(522,6494042136800291520614),(523,1139536613565079654),(525,60755754379060057933004854),(528,37782658501623551048917021),(529,1031443074541592660),(530,117110941597792),(531,954875284611965060),(532,1026932878649892996),(533,1139531116745236676),(536,179226167279687),(537,179227241021511),(538,65289853518031260761792659),(539,118210990497894),(540,14362935495),(541,15301681255),(542,316948317095415184571253727268),(545,7221013222030961232167106725191725),(546,911158025127214137756912820265),(547,1148557006153957557),(550,8657575976),(551,977381736400035997),(552,900826033178460200),(553,886420382720331309042683936869),(554,959382731321753751),(558,933439434455683986144513785876),(559,846776247693705256),(562,105565196386359),(565,63145550785775388417309552600375066712),(566,139104060285024),(567,1139532214645293120),(568,869298639447949340),(569,12544195846072802246685),(570,69288220313027234383694908344546598918),(571,112710814679172),(573,2596457951153826557606502915858461),(574,120407396073604),(575,100067035111527),(577,12544182333624384331796),(578,1010261835289832953430967541780),(579,7221280614359363798183568682098724),(581,1031423832416731176),(584,1032479775865289179032518688788),(586,8707894637617837539461),(587,959382731389051049),(590,111224902083738073794191400),(592,125906229469331),(593,869297544701935660),(594,97318121750572),(595,13490069600),(596,1071984269831225446),(600,14227767348),(601,871548477452536442068228349969),(602,118761014427744),(603,12396716465226405969936),(604,58493130974839546395205179235251765265),(605,114912723607648),(606,114912455172192),(607,114912656949345),(608,114912656949392),(609,114912656490593),(610,4471838478063220909557779556651151421759275014),(613,12544200349672429297683),(614,76473302820210864013443116),(615,69218973134768393604735072),(616,864738411750539304),(617,1825629815405912092242252031639556),(621,1032474637598514425730978979908),(622,110511657197664),(624,7969952822022749962372),(627,15301681193),(628,12214730793),(629,65289410742128094764662880),(633,106114751643692),(635,8412508024065846706279),(636,6896516976984538906255478585794580),(642,7121298999746523037740),(645,1031430429688086572),(648,900812295524974729),(650,869299743725199456),(653,900824940110192799),(656,869298094457749548),(662,12886376560),(666,2292162375397847256624197068423197),(667,963869282277171252),(669,119311441666144),(670,14564384864),(672,119311307448416),(673,14564368480),(675,14564270176),(676,977398781112287329),(678,11476983853),(679,477895938183570137258234650668),(680,70124781871092051637207085),(681,761199606222594092),(682,7933005268139679932512),(683,855787295844098092),(684,1031427680908763180),(685,126941712488478997090025498),(687,21270183525947115835982914335027986468),(688,31133492715769044853112836),(689,120960709042272),(691,106115020169260),(696,1783450743219552262),(697,484579372508125134325294681740415988711428),(700,1135012663307706413),(701,871548477452536439868466921501),(706,1139536611148349484),(707,121510733455456),(708,139103053766752),(709,1139511323185741864),(711,100617462030380),(713,121510330736736),(714,1693415589211209793),(716,139103053652064),(717,8412580081103282741285),(718,103366241050668),(720,1032480683002389265717458739241),(721,139103053717532),(722,1139532214645030940),(724,8154442781860312612961),(725,905316444572663904),(726,9298154428527721807969),(727,1071984269830963302),(728,68311061118291729234288742),(732,1576312102422495262),(733,1648378493627318318),(735,1135012671696379949),(738,8117382631936224272428),(740,121510599204960),(741,105564391079989),(742,120960775757920),(743,120960775880800),(744,120960239009888),(745,6752269528935523483692),(746,990910679237263456),(752,125906229370924),(753,1071980969417031782),(754,128108474212454),(756,15235047526),(757,1026913085091373101),(764,13134824943146777763941),(766,1031432078149599276),(767,1031440325292630162),(768,1062975417483051052),(769,1139538814198841509),(771,1062977070777532518),(772,103366240804908),(774,851279839670779948),(776,940873120095289137576087494685),(778,1135006066237988909),(780,6752296553832225243180),(781,128106594902118),(782,131407277252710),(784,128108473950310),(785,140203772993638),(788,1765436344710070278),(789,14020102025498287628333),(790,1031441426146426982),(794,32644797613785568709779494),(795,13134568225872583958569),(797,100617462005907),(798,38689795655755084811575337),(806,2535603288355037357259617449910313),(809,316946805938140662435689111593),(811,115460667629670),(813,1062975419631042662),(814,77076031609960165746712621),(815,869295345343004774),(816,70126036357782601903390822),(819,2211032737889233837254991509766148),(820,8117526766917590097964),(821,815242248974598184),(822,881477690023408810157960659045),(823,9335083949869669720108),(827,917544),(828,35187996295175),(829,70126147164337937719640196),(831,15053106174029839482925),(836,881446255037152939147771912237),(838,117659086274614),(842,138551351017513),(843,9335119974268909715500),(844,138554371768539),(845,623987069653133492836201693281),(848,139100369076268),(850,869297544701460524),(852,2596457951153642076658263593918500),(853,69218936178212807294337126),(854,16040444007),(859,21436195036172093023793642868339974214),(862,61151911447828160451754000649919266862),(863,131404458631264),(866,1805968741356404742),(869,14020088513050473963580),(871,1841997538375368710),(875,37782916756040582982565917),(876,15532708014095745040434),(887,316950432973696283623354155034),(905,1769972933713297474),(922,207996898847158477818741964804),(923,1193512181409873986),(924,14499438098204019703812),(926,14647012050793696116740),(928,262470491963644309505084358662),(929,7221379650771432484256134839115782),(931,37782916796574630708518941),(933,3514709),(934,3547421),(935,15237960931483593752626),(940,4103511359879034376755541690397597659153285136),(942,15827869416879370706970),(943,30529029805961730265759748),(944,124826092376219787239112746),(945,968384433957970022),(946,15385134061506068627506),(949,16980074677),(951,3252503),(954,103367511405016791560798230),(955,3350817),(960,3547433),(961,2596457951153199170125421045161996),(962,3547437),(964,59152755433118627688743013153593409540),(965,3350833),(969,262470491963644302907209203716),(970,3383607),(972,8781695138458540515430),(979,3547457),(981,2251609940124371713167009396408324),(982,139101174407332),(985,3763460089245669244944),(986,3285319),(989,7969961830873889579110),(990,3481969),(991,3514697),(992,131403519107230),(995,267426182052135883570458206230),(997,139101174407346),(998,117112082825305),(1001,3318111),(1003,1062975420436652134),(1008,100616052564104),(1012,756693807639068712),(1017,1026909785281298532),(1024,3514721),(1025,963859390498111574),(1028,7674638261117061832844),(1029,118758598508689),(1033,3383655),(1036,810737003167514676),(1037,864780198695960640),(1038,819744202422255670),(1041,1134996176338190460),(1044,13134969057235006455909),(1047,990910679572988040),(1048,37783433399998032055566396),(1050,1603340847884836900),(1053,120960574849203),(1057,7859132718503985037448),(1062,1026913082406707240),(1064,139102919499930),(1072,309521886412729833204916756540),(1074,1062977070777794662),(1084,1693422186348159063),(1085,1031433177661751398),(1086,968389382095954022),(1087,37783433377474535756595260),(1091,8449401512213265662054),(1092,120409074065540),(1094,8781668110260619231334),(1099,124259243827347),(1100,70126036357782601903415398),(1110,936854836707729548),(1114,103366241099820),(1128,119860459012136),(1131,1693415589077065815),(1142,415961757322706005379592093700),(1144,117110941483104),(1148,38690164613156207279669284),(1157,7933059328379048050857),(1160,119860459110452),(1163,972895729965523040),(1171,12148162597),(1173,309521886412743344003463217181),(1174,12148088995),(1186,8449563648397122256998),(1188,13872528069060052394057),(1190,111225344823623436009480237),(1198,7822288781498077118548),(1216,9297974257601974780028),(1217,990912328639078547),(1219,8781695132960982376550),(1224,17114292368),(1225,1715941834692034648),(1228,16040583271),(1230,12544222867120810532893),(1234,106114550341728),(1235,138553096503420),(1237,117111478624416),(1238,106115624304736),(1239,1139514621720789050),(1245,2150123604822501335320604474130436),(1246,1148524020133937302),(1247,1031448572972048517),(1250,851279839670779932),(1261,815243895423434780),(1263,110512261300320),(1275,110513871986784),(1279,871548476862213607912668135453),(1281,1693423836219629656),(1283,3088741),(1284,37783285803512049200226349),(1285,117112149655684),(1286,11678261344),(1288,864796144299327633),(1289,3416405),(1290,3481957),(1291,2292174757820739162940200003551238),(1293,14430150854),(1294,124259512311955),(1295,3416445),(1297,9297974263098257735804),(1298,871548477895258300936769241117),(1303,98967321321524),(1304,824258248886607975),(1305,2596457951153826530584904748990514),(1306,17114341559),(1308,3547445),(1311,105565330604073),(1314,1071982616738316390),(1316,3449209),(1319,12617949331),(1328,9335119980317432512564),(1329,117111478468744),(1330,756693254527254568),(1331,9335083925671353172021),(1332,139102986444981),(1333,3449189),(1334,959364587500781715),(1340,12544222866020157857812),(1341,1531271707766587412),(1345,120960977666261),(1346,17114341563),(1347,125906699329699),(1348,1135009364772757533),(1350,3416421),(1352,92919471194257),(1353,106114751733918),(1356,824256599149428880),(1362,2924885),(1366,70125667436400930001584260),(1367,1603338098971279396),(1368,8560320698775009566884),(1369,107602810525747365972279332),(1370,14056905430107817787460),(1374,13872514558261774164041),(1378,1873567821650002008),(1379,14497276051),(1380,10805829728),(1383,16980222149),(1385,1148518522239975526),(1387,139103053717600),(1391,7708197101385844333972135791304749),(1392,2292179711696774761222180664901661),(1396,871547570758171728897123156000),(1398,140200686117008),(1399,119860459126838),(1400,12080971841),(1403,96721112950556404138606640),(1404,107598382910851810972770345),(1405,140200283398294),(1406,16980344941),(1417,13134590746069945851940),(1419,125906363785385),(1420,12282282131),(1421,1135009365041324077),(1427,3449173),(1428,1022416632558010470),(1432,103367511432038939215175702),(1437,1031432078150107238),(1442,8560320698775009304709),(1445,139102919499972),(1446,8449599696438547857613),(1447,76473118411316372855619747),(1448,13909421561056970244156),(1449,12544213862120780636180),(1450,8560284664479895593096),(1453,97867407704196),(1455,7708197101385844351988185782779940),(1456,855784546461098086),(1458,118209782366374),(1459,118761685704864),(1460,118211795673266),(1463,12886376489),(1464,104465886945443),(1466,869299194304921649),(1468,1062975417483559014),(1469,118210252169394),(1471,12886392873),(1472,107598567378292548068286500),(1476,13134568226422474448964),(1481,871543943390394556651951104032),(1486,316948317353701132848966860836),(1487,1139538264443166822),(1489,2393604139115093835673298943713312),(1493,13208332683068834390054),(1494,2596457948433374528592112544874544),(1496,15532644956004581916740),(1500,13134568225872584286281),(1502,2596457946921811353642762271891493),(1507,12617965749),(1508,316950433490362758519331454996),(1509,1139514621720789020),(1512,69218862391245859177250918),(1513,14020102025497549430813),(1516,905316444975431782),(1517,846814764460440773112898445382),(1518,12215189569),(1520,105565330604085),(1523,13872528066311071924311),(1524,12617949221),(1525,12544348967910376710164),(1529,1044945626281091236),(1532,107598567364772951415431209),(1533,1031441426146566246),(1534,100067638698036),(1535,871548476862227118711416021021),(1539,13872528069059850993705),(1542,1031443076219314340),(1543,12215189557),(1545,13909421561056030588988),(1549,14362787959),(1550,12482723893),(1553,106115691372688),(1558,118761685827743),(1561,118211795796151),(1568,1531274456747122755),(1569,99517815881782),(1573,950359038520238226),(1578,13134563722822712401961),(1579,12544182333623511719955),(1581,124259512262803),(1582,12282405028),(1585,125906699329580),(1586,38690238323562511285649468),(1592,972895728690340000),(1593,106115154485405),(1595,2596457951153642076651117640908836),(1596,2596457951153310035264936822022185),(1598,2596457951153642117196160751337520),(1604,963870387829194903),(1612,1135009372893569078),(1613,12953436321),(1614,117112082866372),(1615,125906699329705),(1616,120960776315059),(1617,117112149811369),(1618,13872528069059850985545),(1619,2190757759251544686370865824809028),(1622,869298093518225553),(1625,16980222140),(1627,139103523274797),(1629,71335183677961896250147016),(1631,972894631594893445),(1632,139102919524565),(1633,972894631594475653),(1638,2150175607069896720337866078683142),(1640,13134969048988400787554),(1642,13171551798107648524348),(1643,38690238400132501983690840),(1644,812122821726039217393512292360),(1648,2596457948433226900589728927948841),(1652,20771662155537440301522509057554415676),(1653,99517815881786),(1658,108312969625746),(1662,8449446548206787207213),(1664,12544240881519320178708),(1666,14496817288),(1671,959377233830633608),(1674,114852675792875926682304571),(1675,9335115467919564652724),(1676,981896881436541108),(1680,972895729294401668),(1688,13134590746619634556964),(1690,11363568181163061444628),(1691,864791745782644800),(1696,1134975280180764717),(1698,1044961019443880069),(1704,316950433490434824910536146980),(1709,8412688192243150422148),(1710,35893476559411813112462939351843356732),(1716,1139532216055283766),(1718,100617260679327),(1723,13134590743870720876589),(1725,7464550724837109141155108247576621),(1726,104466155495590),(1732,114852565058374337016070204),(1734,972895179471208584),(1735,99517749076101),(1736,124825944748214654507376690),(1742,118761685704882),(1743,1031445275242553477),(1744,12617998517),(1746,14020102025499026227260),(1748,130307430383661),(1749,105565331456040),(1750,105565331554472),(1751,110512596828297),(1752,12886376616),(1753,138550679928885),(1754,138550680387708),(1755,12080513065),(1757,89464606297067124970258440),(1760,125355600773225),(1765,12886393000),(1766,140200283398291),(1768,12952928310),(1774,37783433399998032055640149),(1777,125357748953229),(1779,139100503318685),(1780,139102986395829),(1781,13134617770966043172905),(1784,1026932878649893001),(1785,100616992120976),(1787,1139532216055365696),(1789,905324141758152806),(1791,13422633001),(1793,109962437926952),(1797,125908712857797),(1802,15302459497),(1805,968391030155264146),(1806,7121289991998116413584),(1807,102763085447249917576388681),(1810,115461003173990),(1819,139104060350560),(1820,2251609940123707495251472887627780),(1822,9335034389382376636596),(1823,125358956970084),(1826,118761685409928),(1831,125906363785349),(1833,1031443076219551877),(1834,125908175700070),(1835,9334872255946358702108),(1837,7084364968756828586048),(1838,12886278197),(1845,13134644787066249257001),(1850,316950433490457343457825062972),(1854,64684652612343164252070021),(1858,118759537926280),(1861,972894629782790313),(1862,6715430087282637553718),(1863,864794494696235072),(1865,1139536063003795501),(1866,7969952806080905289874),(1869,12148048019),(1879,102762421346443917250895892),(1883,855787295844245674),(1887,104465887043731),(1888,815242252061605928),(1889,1531274456680013844),(1892,6973684503757633945628),(1898,13872528069060052295753),(1900,102762421305909871135793181),(1902,1139536612356956200),(1903,911162558709727164258098618413),(1904,138550679928897),(1905,117659958689857),(1906,109963377180737),(1907,1139513522276188212),(1909,7010609525357036273704),(1913,9298001285797077024812),(1914,120960709206226),(1916,1139516820744904867),(1918,117112082866309),(1919,846779546430939180),(1925,65289669010057028514988190),(1926,14631403698),(1927,8412688192243150168201),(1932,8412688192242478899332),(1935,118210252169397),(1941,100617462030469),(1945,113945981374128907172192301),(1960,8707894651365021622436),(1962,118760209195153),(1965,104465887043750),(1966,13208332681419566948390),(1968,104465886912675),(1969,309521886412743344003530326045),(1970,14765711573),(1972,124826203092707527279206455),(1979,114852675792884723244965917),(1981,35893517131658660651516068895740674108),(1990,14020088508101597437981),(1991,1148536115432972469),(1992,8560320680630114459781),(1997,869298094726373546),(1999,14020102025498623172653),(2011,33615965060128384980113481214066568332254124425222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c1b385eb0609 0x373446280c111be 0x3b020a0c2dd0282 0x11aa0a1c1c51702) (w 0x50a0bfc8d9109a 0x237c2c583050bd6 0x19dc46c875f02fe 0x101424084630bca)) (q (w 0x13e426584ef01b6 0x1bcc41f8a13151a 0x12ac07588550282 0xf42d980ad0b8e) (w 0xb744318ad300b2 0x9428f8bdd15e2 0x7c26386e5006a 0x317201ec577030a))) (q (q (w 0x122c46c86770286 0x36c240856105ba 0x132c277816b0b8e 0x284c54688011d86) (w 0x218c379883f108e 0x131c37280250a3e 0xf45188577030a 0x19da056cbdd15e2)) (q (w 0x152401e80ad0c72 0xf627188d5004a 0x2f1c6e683a70cd5 0x17b42458367060a) (w 0x199c2c540ad85ba 0x16042c1878911be 0x13bc23980db01aa 0x23242048d010e86)))) (q (q (q (w 0x23620a0c4c710c6 0x284c5468141015a 0x233470186f3107e 0x2bc41ec803d0a8e) (w 0x1b9409980250a3e 0x11345ee801f11aa 0x150c24e858a807b 0x15f4060806c8283)) (q (w 0x1b40a088de80db 0x20fc4228a1f0f7a 0xc0c46a86e50106 0x150c3988545119a) (w 0xb7401e88d3004a 0x7a01ecaf117ba 0x3c41b383a715f6 0xf446c866b0916))) (q (q (w 0xb741ec8303060a 0xf60998bdd15e2 0x7c09980ad15e1 0x10f2036c3d917ba) (w 0x2b62bb87310682 0x28542c5868907c1 0x1f7c3ed88df0f4e 0x1b2470f8319194e)) (q (w 0x236420480ad0d8e 0x2bec462835700da 0x23341d5801f1c06 0x28c39881850aee) (w 0x14f429f8b7b01f2 0xb7401a803d0a06 0x9428f8bdd15e2 0xf6035801e806b))))) (q (q (q (q (w 0x1644668a090ced 0x28c42278ad30fc2 0x1b9401e88d3003e 0x379c46f802511aa) (w 0x3b2416e848b0bc2 0xd45ee8019178e 0xb74245831515e2 0xc6202ccaf117ba)) (q (w 0x20c46286c906b2 0x102400f82bd15f6 0x234c2ba8207119a 0x14f45b2853f01f2) (w 0x9428f82dd0a72 0x646f388df0e4a 0x23645788bdd006a 0x1842e2406b80b2))) (q (q (w 0xf8c2b28a1f15a6 0x192465281bd107e 0x7c372872505ba 0xb64070406186b2) (w 0x842f786d905b6 0x345418c8e7510aa 0x23342a385751792 0x23241ac86f900c2)) (q (w 0x1c9428f832f10c6 0x16446c8de711be 0x1ac46a84c70dca 0x2bc416e8025089e) (w 0x965ee80350032 0xf2c184865d1dd5 0x7c01288c51d92 0x2bc401a8bdd05ba)))) (q (q (q (w 0x9401e88d2804b 0x2bc45ee80350032 0xd623a8742804b 0x16ba01ec5751b11) (w 0x2bb431183f1052e 0x21c2a384dd021e 0x2364466862f080a 0x2af437984ef10fe)) (q (w 0x1b9429284c717ce 0x3a446640598e42 0x14f446186e7157a 0x292402c88d51f1e) (w 0x213c42a81fd164e 0x19dc10d87211eee 0xd4446f80190b06 0x231437c839302ca))) (q (q (w 0x7c1ca88df06fa 0x10ca02cc8c714ca 0x3943cb85090f6a 0xc2c16e89bd066a) (w 0x9240a7406185e2 0x1dd4186833d048e 0x23643058899085a 0xb5c51985d70bde)) (q (w 0x380c21f80611186 0x13bc31780db080a 0x131c4958bc911c2 0x231c43188c90dca) (w 0x213c0fe82750df2 0x345442a8b270996 0x18629785830e46 0x1dbc122811b0989)))))) (q (q (q (q (q (w 0x3b419e833f0ee2 0x1ae16b830d02c6 0x1df43e984b90109 0x91408d81170412) (w 0xcf419f8311048e 0x36c0a2406d85ae 0x27c4768741010b 0x160c43188c90eba)) (q (w 0x21438940a39002 0x16e43f787ed0e7a 0x842f7814e810b 0x13246328b531466) (w 0xce412480a3010a 0x1be443188c9048e 0x132c42d874d10b2 0x160c68a8855164e))) (q (q (w 0x1b1425986768043 0x1d82042c5b90fe2 0x1d0413684b70d6a 0x120c3e8867f0892) (w 0x4dc36786d314f2 0x170404f8139026a 0xd0c08d8085144a 0x1b41d883b30042)) (q (w 0x1b9c16b8f6300d6 0x218c4648f8f1186 0x213c13a87950df2 0x2164400885b0f0a) (w 0x345442a8b270996 0x235429785830e46 0x864638061003e 0x18616e8f8f0769)))) (q (q (q (w 0x14bc010887f0ced 0x160c0b2835100b2 0x231437c83930032 0x231c1ca88df06fa) (w 0x944634021804a 0x1ae00c839300b3 0x23543728e031ce9 0x151429c857d0e46)) (q (w 0x231428f86f90a86 0x231c1ca88df06fa 0x84469806b004a 0x193c4c9406b86a2) (w 0x2e22036c7211f3e 0x2364202868b0c66 0xa92042c03709fa 0x233429588d5099e))) (q (q (w 0x8401b88d2813f 0x235443c821a8147 0x195a056c4d508aa 0x2b465f87e905c2) (w 0x2154524806b003e 0x1c8432182571f3e 0x19dc46c837d118a 0x594051839511be)) (q (w 0x844698025118e 0x14a403f88d4815b 0x1b9c41880ad084a 0x1be41a880a311b2) (w 0x19dc461837d118a 0x94463839511be 0x21203fc02111a6 0x236403f85d90e9e))))) (q (q (q (q (w 0x230c37382d70146 0x1ac37c802111a6 0x3e7c42a8a6b109e 0x1c840b2837d118a) (w 0x231c1ca88df0cee 0x17e446c407f804a 0x197a042c03718ba 0x214051c2dd0452)) (q (w 0x1ac01088d300fe 0x23147cf885514d6 0x19dc390816506fa 0x94463839511be) (w 0x2334299809e80ff 0x3e3c37388c2810b 0x1b9404fc01f11aa 0x233432780850de6))) (q (q (w 0x3e7c42a8a4900fe 0x231403586770e42 0xe540b2837d11be 0x844698025118e) (w 0x17442468da88043 0x1fe1b18d1480d7 0x2ff2056c1b9118d 0x53448140c1824a)) (q (w 0x3a64c8801e81c3 0x7a076c719003d 0xa54128410f8e36 0x176c33e85f4822f) (w 0x4d67b08cf48237 0x4de506853d18e1 0x14c45098a8d0069 0x4e610781c2806b)))) (q (q (q (w 0x9bc12382490f25 0x13bc06d80d5027e 0x1e143a58a7b1db2 0x14c42fd8811101e) (w 0xfba09fc4c70812 0x135465f414186fa 0x24c4494881d028b 0x5ae10c85ae829f)) (q (w 0x11420bfc5931699 0x7a0d9c3270662 0x160c23d41b98c46 0x14b2103c7210df2) (w 0x7bc27e42098052 0x164400c41ef873e 0x86e07887f28433 0xffa051c5450145))) (q (q (w 0x2ac2114c59d149e 0x62123c5e703c2 0xf2c00f415f82be 0x946139801e8493) (w 0x99e27d8ca1060d 0x266a136ca85003d 0x1b9c28f806d0a8e 0x3e3c49a427393ca)) (q (w 0x1b9c48c801f13a2 0x6213bc1250dca 0x111c4f38bd318e6 0x246450f801f0782) (w 0x7a472287f2852b 0x90214bc05d0a7e 0x7a4131830907d2 0x40c49a83271232))))))) (q (q (q (q (q (q (w 0x271a152c05d0a7e 0x1bcc11a852f028a 0x17429f82a50c5e 0x24b434d414584ee) (w 0x14bc4e384d5197e 0x3e3442a8a490de6 0x186c371862f0dfe 0xa9600c872d0ace)) (q (w 0x279c77c82970f59 0x104408680f3054a 0x43602e853f046a 0x1eea022c045003d) (w 0x1c5c00f42358a8a 0x38e12680e2852f 0x62152c3870031 0xcbc15642b18716))) (q (q (w 0xb6651a801e857b 0xb747ad816d0639 0x38e071801e82db 0x1cbc4f242db812a) (w 0xc3634f80ec860f 0x2f41cc43158d76 0xc661db891a817b 0x32e0808c890195)) (q (w 0x134218fc5430a01 0xcd64838b6f064e 0x258219ccb6916fd 0x2ac01d433d8502) (w 0x9619980248077 0x2d82055c04d1b81 0x7b424a433f85ba 0xd0e0b286088683)))) (q (q (q (w 0x3bfa1a2c58914d1 0x151c48b4357871a 0xd9e4ae833c86b3 0xcd21bfc08706fd) (w 0xd5c7794335857a 0xe1e26c843486af 0xb121c5c5230f8d 0x13c1c742c58d0a)) (q (w 0x6b639681ac809f 0xf6a1c7c64707b9 0x191408e43998c8e 0x1261fa8048823b) (w 0xbea1cfc1031cf9 0x194422242fb8a5e 0x97e15a825e874b 0xf8a00ec6e90039))) (q (q (w 0x1bdc20943b38dd2 0x1ee374807a876b 0xca20a9c6b302a5 0x287c1fc43298e5a) (w 0xf061e0801e876f 0x7a1ddc3bb003d 0xf4400f43cb87a6 0xf0e1e1801e87a3)) (q (w 0x7a1e2c3c5003d 0x48400c401f879e 0xe4e1c980188243 0x621cdc39b0031) (w 0xe0400c43a18742 0x65e0cb80188703 0x620cac1950031 0x54400c406f80de))))) (q (q (q (q (w 0x1a6034801882a3 0x620c6c18d0031 0xa3c00c43a38746 0x5660ac8018851f) (w 0x620abc1570031 0x4cc097401982aa 0x4b6099812c825f 0x1e203ac13300e9)) (q (w 0x4cc1ce40798266 0xe7609985ac82ab 0x69a1e7c1330b51 0x4cc1d341a78266) (w 0xe9e34f82968267 0xf6e3de83d38d72 0xedc41f43dd908a 0xf8e2ba864311ae))) (q (q (w 0xfd614b8999021d 0xfe626387b30a11 0x206a05cc4bd0171 0x75e0eb83ff83ca) (w 0x312208c0530221 0x187414b40c5898e 0x109618686b88827 0xd1a21ac24901d9)) (q (w 0xa8612484350542 0x2a0a1a3c37b0a01 0xdec27d443d8b0e 0xd4416444458a86) (w 0xbe436689070d96 0x287c24885fb0be6 0x14c43408649151a 0xc8449142c98812)))) (q (q (q (w 0x4943738963120e 0xb2441f86f317ce 0x1c84324800f0a62 0x389440d42c992ce) (w 0x231c1a98f2b01fa 0x248c26a82dd0672 0x4943738963120e 0x3f63798be71406)) (q (w 0x369449181c50101 0x287c54686e7045e 0xd444938b5e8103 0x1a0439082dd0606) (w 0x20a427f422f92ce 0x11ac1a885651062 0x2dfc4638e8f1946 0x2a343408081045e))) (q (q (w 0x1c8407e883f143e 0x190c76f408192ce 0x111e0cb83f2845f 0x303c460832d1205) (w 0x4a441f8c068893 0xedc56241298c96 0x113e60986f2889b 0x402228c3271221)) (q (w 0x40608881090a7a 0x25222ac2bd17c1 0x25b222bc3c50786 0xe4c1f9445b9dc2) (w 0x150c6064461833a 0x11462288aee88d3 0x1382235c05708ad 0x3400b80150802)))))) (q (q (q (q (q (w 0x329a00bc5870a86 0x1b2409284b10812 0xcb449a44018d8e 0x260048f1888eb) (w 0xf6422d8e8b0049 0x378c0af447b8a8a 0xa3c1bd82668907 0x235429588cc84cf)) (q (w 0x2414f84d51896 0x23464d40098a3e 0xeb61d68290811b 0x1b941e08f1f13ad) (w 0x1024239813e8917 0xfc2246c685039a 0x6e407644918782 0x40c19888de892b))) (q (q (w 0x197c16e849d923a 0xcc2d98736893f 0x1b4c24084af0a0e 0x315457c85fb0732) (w 0x1e0454687bd0446 0x212441f884503fa 0x1cb43428be7107a 0x73428f848b0c96)) (q (w 0x393c02589e70222 0x39407888230036 0xc740ff821713ae 0x262416e8f5b1e3e) (w 0xf044f782b5012e 0x40c46f849f033e 0x12e1d486068037 0x88e17682eb1031)))) (q (q (q (w 0x24d2175ca11021d 0xd8c49044818656 0xb8c511448b9276 0xbce17980ec896f) (w 0x12e64d0800313cd 0xc1426a8cbf096d 0x14cc19e89d71342 0x12f628f852f0a52)) (q (w 0x41608281951531 0x16dc2d98fb70411 0x4c37180e51662 0x2bdc08442098c66) (w 0x1e9c3de8209063a 0x20f4424884503fa 0x272c4f386330de6 0x2c5c02e8d4105ba))) (q (q (w 0x224c012845b08f6 0x12f439886e31312 0x2c5c25c420987b2 0xf64012845b0412) (w 0x12e629e8c2c8413 0x1b9437380131275 0x13161e080ec897b 0x252264c4d71221)) (q (w 0x4841a444cf80d2 0xc2200fc01f0562 0x14f401144dd851e 0x78c62e848089eb) (w 0x54465044f9804a 0x141e0f4830904c6 0x3d82284c2dd0901 0x4440fd8daf07a2))))) (q (q (q (q (w 0x153418d450d8822 0x145e1e8831a8a1f 0x4ac11381050fc1 0x7643f980f11632) (w 0x1fca082c3051b1e 0x24d20f4c1e903b2 0x1424012832b020a 0x16342cf8e3e820b)) (q (w 0x5cc097450993ce 0x5ce124831c825f 0x2f1c0f4813301e2 0xcac49a82dd18ba) (w 0x13e41ec85090dfe 0x142619988d9020a 0xc7a28cc4a70129 0xc7209acc5d026a))) (q (q (w 0x3c45368173025e 0x13fc21481e908f2 0x3cac24b82ef18ba 0xcac012893505ba) (w 0x2792097c509020a 0x92419f44798572 0xc745b8821a892f 0x6d42bb80ea8437)) (q (w 0xd4c50680b5007e 0x7e43f980f10fc2 0x140c52486f30c5e 0x4c26385250dca) (w 0x11e41f040b580ae 0xeac27c836d030a 0xf2c04a80b50f46 0xa0416e8d8f07a2)))) (q (q (q (w 0x2d60828307025e 0x28343f081e90609 0xf4404a8057016a 0x363c10d82dd0796) (w 0x2d624082dd004a 0x32b2075c2cd08ad 0xcb446c4105834a 0xfbc16189a4825f)) (q (w 0x126c03a41b587da 0x7e6165845680eb 0x24d20b6c3c102d9 0x48404a421b85b2) (w 0xefc19f42819c3a 0x10ec2738e1511b2 0x120a183c0b512ce 0x99c1bd86690a82))) (q (q (w 0xa660d1829884cf 0x4ba057c0af0a21 0x4be05a8967008a 0x4be0978bc71269) (w 0x1fcc6118f6118b9 0x266c07884a700a6 0x147c295810b0222 0xc1c19086f313a2)) (q (w 0x215452481a304ee 0x1c841be894f1f3e 0x259c097816513ca 0x9a44e34053816a) (w 0x23644ef899b157a 0x14c49a832d04e6 0x253c7cf88551492 0x9dc097816506fa)))))))) (q (q (q (q (q (q (q (w 0x259c0d189e50e42 0xec43d94053816a 0x42407287750622 0x2a4c1f481ff02c2) (w 0xb5c02e8bf317b2 0x5861f48230825f 0x23408480ef0195 0x175c09781e902c2)) (q (w 0x9dc4e884c71ed2 0x253c4cd805d126a 0x213c0fe879506fa 0x3ddc42c88010966) (w 0x1141c9872102ca 0x14bc2ba80b512ce 0xa42077c9e500a6 0xc1c46c80ef028a))) (q (q (w 0x1bcc501862f09ce 0x6b44cd87210a5e 0x259c13b805313ca 0xd744d540ef816a) (w 0x139c46c8145808a 0x1c843798a030c5e 0x14c4f281ad1336 0x271c05a896704ee)) (q (w 0x3cc556416181de 0x174086892d14c6 0x24d465f832d11b2 0x14a44e8806109aa) (w 0x3bc4e3854502c2 0x259c13b81ad1336 0x3be02989e5016a 0x253a086c2e103f5)))) (q (q (q (w 0x27943908f9f1b42 0x586077883f143e 0x4c44a7829508e9 0x14c4f2872105e2) (w 0x11446c80ef107e 0x58605a896702c2 0x5840b28f8d0725 0x14c077883f143e)) (q (w 0x14e05a896713ca 0x279c1ca816d08e9 0x236405a896700a6 0x14c4f38395008a) (w 0x6d2029c0b512ce 0x86a05ac5210a2a 0x3be0298919064e 0x158a0b0c457021d))) (q (q (w 0x30c02241b58b12 0x30e3568b60808b 0x3bc4b380530579 0xfcc0fc83ee80a7) (w 0xa82077c2cf032e 0xf2427e41e985ca 0xeec1c083ee83f3 0xb341f541fb833a)) (q (w 0x8c61248d7c8437 0xc2407881dd1035 0x151c51f812b0c12 0x99c19e82c912b6) (w 0x25ac0cc8907051e 0x38c267815e83bb 0x287c56f4267803e 0x1c42134c83f151a))))) (q (q (q (q (w 0x9de0c582738742 0x258a14ac1990b9d 0x7744b642a18dca 0x945bf82dd0d42) (w 0x14320eec33116de 0x151c18481590242 0x256c1a885bf0aca 0x149416483250252)) (q (w 0x1b940cc81dd00a6 0x2dbc5bf832112c6 0x48639086ff004a 0x14ac07a850d12b5) (w 0x150c040810b18ba 0x192c0ee8121067a 0xc844b1819900a6 0x25ac0128b6f16fe))) (q (q (w 0x9dc4b64081804a 0x1645b780250102 0x173c35f810e8103 0x164c00b4121852e) (w 0x1f404d86bc802f 0xce3a9881f0066 0x113203ec46f0241 0x149437287210d02)) (q (w 0x192c4b1896b0137 0xcf42c1805316de 0x2a9424641dd8102 0x24fc4ad836117f2) (w 0xc6403e829d0a8e 0x774292896d0d42 0x192c4ab8875067a 0xc844b182dd05e2)))) (q (q (q (w 0x14c0408b6f16fe 0x924287834e80fb 0xf4428c842883bb 0xc7c09a800b159e) (w 0x7740998ad70676 0x3d4078812d03de 0xc0c21e83050256 0x2dbc16e807d0a86)) (q (w 0x26a005cb7f0102 0x13ac04a407d8b06 0xf2c04a408187a2 0xa5c08784a70372) (w 0x1c442c48696826b 0x7764d083f70e1e 0x7be3638f7b1835 0x2e02c80250015))) (q (q (w 0x277a13bc021196d 0x1741aa429d8332 0x1c844ad80730a8e 0x11540cc896b0592) (w 0x1ce19e800b120e 0x1cc166c1e309b9 0x1c845f340738016 0x284c41f896b060f)) (q (w 0xcd406e85251d86 0x9ea188c583120e 0x1d6304827d00ea 0x28cc53584e50be5) (w 0x1c2437c82d710aa 0x176403a83510c1a 0x90411b861b08fe 0x1d602e81e30b06)))))) (q (q (q (q (q (w 0x9ee2528ac90aa9 0x6fc78585130dc1 0x202410f802b05c2 0x22c04481a10506) (w 0x8dc03a861b0536 0x14ec0f180530482 0x1b9c226827b00ba 0x256c4b1801309a2)) (q (w 0x1a0432187210136 0xc442c182210592 0x14c005833d00e6 0x1b9437384d08057) (w 0xae015896a80e7 0x34da03ac2110a2d 0xf4418d80a903f2 0xdac04582c10422))) (q (q (w 0xac005854308aa 0x5c27d4089920e 0x22400bc5431946 0xef2015c00b0056) (w 0x174c40d40898746 0xf2c04a80570aa6 0x2c6414b810f0372 0x22406e802d042a)) (q (w 0x29a016c071120e 0xb44ad810f094e 0x115419a800b00a6 0xac4b68071120e) (w 0x38dc2a184cc805b 0xac4b6802d067a 0xb6164896a8057 0x5bc1ea81750b55)))) (q (q (q (w 0x1c614b810f054e 0x18d2016c02d12b5 0xcf2044c38b061e 0x12e43e0408b805a) (w 0x10dc4c3824104c6 0x1742a3861b0522 0x129c07480708137 0x25ac321807c814f)) (q (w 0x2c053808a8153 0x108405489068117 0x4c292802d053a 0xac19e800b0116) (w 0x28440d8402d80a6 0x43c2cc82a702de 0x22e29e8121052e 0x3a6c2b781c5027d))) (q (q (w 0x10242eb8b29194e 0xf52053c4c70a62 0x2a6076888d0546 0x6e45068a910129) (w 0x1c32054c0cb0152 0x2a4564846f00d6 0x22c4b18089014e 0xd441d08389135e)) (q (w 0x248c19389071d1e 0x1a1419e895710ea 0x25b402686430056 0x256c029800b005a) (w 0x8ec18986e080d7 0x2c421780cf0212 0x254225815700ae 0xf44255803b08a6))))) (q (q (q (q (w 0x43c2e8869f0796 0x203c40987bf052e 0x9cc4838443100e 0x884039818b0332) (w 0x14c4204804d0c86 0x4c281833d12b6 0x2260e885348077 0x10bc1d986b70de5)) (q (w 0x206a054c5310c86 0x18ec1298e5b0386 0xcfc10a80a707a2 0xd441c489af0152) (w 0x241c16e8e8f1b1e 0x1ac009803b0112 0x1cc4ab887512b6 0xac342833d0442))) (q (q (w 0xb44b6804d0c86 0x1c201dc0530016 0xc9c4838e8f0712 0x2c016896d1246) (w 0x62c14a406b8076 0xec2a3802d12da 0x8ac1248c1c814f 0x29c06e8135021e)) (q (w 0xec029804d0056 0xae19e800b00d6 0x2dc401f8d6d0101 0x206c08f8dfb041a) (w 0xb747428d8f1cb6 0x4c281802b120e 0xec2a3805d00d6 0xae005802d12da)))) (q (q (q (w 0xac00bc0170015 0xb64918327120e 0x43a01dc6430155 0x150c016836b07a2) (w 0xb6a015c00b0056 0xaf200fc2b1003e 0x1f4771402d859a 0xaf4026806b8c86)) (q (w 0x113a03ec45b005a 0x134040c6430d02 0x1c9401683710b06 0x29e00985250dca) (w 0x2ae1a888b506d1 0x3ea058ca0d02cd 0x254c1d587890356 0x35406d813b0f26))) (q (q (w 0x13bc33a8357067e 0x1d0c03d8d0108e6 0x1d405881dd0812 0x2a3476c82bd05ba) (w 0x20f441f82751426 0x131c397864317ce 0x262444980130a4a 0x29c016804d0156)) (q (w 0x1c203dc33d00fa 0x129c07485030026 0x140c009832b1252 0x160c20081bc80fb) (w 0x1f4298802d06e2 0x1c9419e86430d02 0x4c22d807b009a 0x2c015807b0a06))))))) (q (q (q (q (q (q (w 0xa94184402d80a6 0xf341958921038a 0x277c77287251412 0xcbc070806b0332) (w 0x9a476a406b9836 0x1ee39286490812 0xaa035c06b0099 0x125c4a1407d865e)) (q (w 0x20c405886f90292 0x1d400986e50a4a 0x1f402a804d05ba 0x1ac00986e500f6) (w 0xac005805306de 0x1f619780e080d7 0x64434f8f3317cd 0x2c6459485e3009a))) (q (q (w 0x102421c8001042a 0x2682000c525087e 0xb7403a80010162 0x1ac4eb845b00ce) (w 0x6029802b0016 0xf840c0817b0eb1 0x3b421683ab0c2e 0x35ec206869f02a6)) (q (w 0x1e9c53587bd0be6 0x216c42a88571026 0x18c47bb8bad109e 0xdbc34582b90e52) (w 0x19e2c180530bb2 0x1ae281801300f9 0x1ec3638ab51b49 0xdbc34586490812)))) (q (q (q (w 0x1b8c033407b8e4a 0xa741958e8d0136 0x140c0098ee500ba 0x4035853d158e) (w 0x14c015807b0016 0x4c22d800b009a 0xcf400580010a06 0xcac0154001805a)) (q (w 0x1824621845e805b 0xcbc016890307ee 0x2c01580010442 0x3b9c038808a805b) (w 0x162c15e40678656 0x40158221005a 0xe9c76f402d8016 0x14945f388450f7a))) (q (q (w 0x1cbc19e832b0d1a 0x14c321802d0056 0x19a016c00b009a 0xcbc01685030026) (w 0x5c015800b0002 0x402000c02b057a 0xfbc2f5851b015e 0x67418484610532)) (q (w 0x5b41f3400b8726 0x37c200bc2f10726 0x1754478848908b2 0xdec0ce8543068e) (w 0xb616c88c28057 0x502033c2d91275 0x5940b6406b8776 0x1f61be8eb680e3))))) (q (q (q (q (w 0x1122045c2ab0629 0x4128809b8616 0x2ae19688de814f 0x19dc418851f0045) (w 0xfcc37c8457016e 0x841bc88c507de 0x68c04d800b00d6 0xc2c0008053065a)) (q (w 0x1ae05580a70dce 0x31f204dc3c10891 0x241415586f9061a 0x2d4098849106a2) (w 0x1c8434083310892 0x374412881a30c96 0x402982510136 0xb9c18e40a780d6))) (q (q (w 0x127c07a82a9043a 0xfc416584f30586 0x29c49d81a30782 0x29e0358001005a) (w 0x18c03289bb0ddd 0x1e0c36a85db0bba 0x24e439082b50d52 0x21bc492809b0016)) (q (w 0xf0424589211932 0x1ac00083ab0776 0x14c05381cd0d16 0x2e005890280cb) (w 0x1b1c1ac85371061 0x1be463b86a9121a 0x12c41a88393120a 0x2c01581fb07de)))) (q (q (q (w 0x68c03583310e42 0x14c05381cd0002 0x11c41f7400b80ca 0x40d1800b0662) (w 0x20ac18a400b80ca 0x1a2c39082b5056e 0x1940058dd10c96 0x4053806b00a6)) (q (w 0x19c0358001005a 0x202a005c00100d6 0xc9c48a402b8a3e 0x2824490402d8d1a) (w 0x19619381b3125e 0x24144868a090961 0x277c405854300ca 0x2a4c2308c1b034a))) (q (q (w 0x24ba033c105059e 0x81a035c54f064e 0x241448684b10a56 0x3854390806b122a) (w 0x202a035cc1b009a 0xac22640a78a86 0x190c3908c1b0b06 0x29e0d280a68057)) (q (w 0x1a2c0d2802b004e 0x19a015c10502aa 0xf041dd804d026e 0x115c00583c50786) (w 0x29c03540678002 0x694082816513be 0x1c241ed885680d7 0x173401185650956)))))) (q (q (q (q (q (w 0x4141a880238a7a 0x1c84321868100d6 0xeec0058053009a 0x422b81a50782) (w 0x3074482406b80ce 0x8c0158052815f 0xeec00587210c86 0x422b81a50782)) (q (w 0x1ac1bc80530d16 0x43c005804d00ce 0xae321804c8047 0xf1454984611b69) (w 0x1ae0118db480cf 0x17441cf849900f1 0x902058c1a5115a 0x4fc0e282370c3a))) (q (q (w 0x2a414b89a70a96 0x275c4c488930d0a 0x272c05884bb009a 0x15c4ef80a71342) (w 0xeec4a981a50dce 0xf14549802b1276 0x4140b2806706a2 0x14f41f2402b88ae)) (q (w 0x414035802b00ae 0x4005802308ae 0x416c810f00a6 0x8e01d80528017) (w 0xfcc1658cb70015 0x26b40008457034a 0x12d468c402b8002 0x26a01dc1b50a7a)))) (q (q (q (w 0x2c000802b072a 0x115c4d6402b821e 0x150c12d4067820a 0x24bc044892880d7) (w 0x40c4ef802d064e 0x40c026803b0346 0xe541cd81a30722 0x2c2016c00700ce)) (q (w 0xee0d1880b0b92 0x2c425d8da90e19 0xe6c0d183910076 0xac0338457078a) (w 0x244201dc0010016 0xec0da853d096a 0x68c0338395005a 0x2c02980010056))) (q (q (w 0x40d1806b021e 0x182440d40018016 0x9241c285571d7e 0x3e429f812a8017) (w 0x73c372895b12c6 0x21d437c83651cea 0x14bc391858312ae 0xa84094402b8c96)) (q (w 0x24fc124800b1e3e 0x1c8c2978b6f0056 0x2b4463896d0b06 0x9419e800100a6) (w 0x65400f400b9b96 0x39d437c860c803f 0x258c29486e5064a 0xb741818b6906a2))))) (q (q (q (q (w 0x192c391810716de 0x2b4463896d0afa 0x94005800100a6 0x169400f82668017) (w 0x2dfa00fc2e50746 0x2c5b78bcb178e 0x2dfc16e86a08057 0x3672016c00b16de)) (q (w 0x20fc46b89630a7e 0x36ec2dd403b951a 0x1439c88250066 0x284c3de84cb071e) (w 0x20fc422840f0f02 0x8b40e385fb1092 0x194c4ad803b18aa 0x1cb434282b50c7a))) (q (q (w 0x14bc325895710ea 0x2dfc16e896b0aee 0xac016859b16de 0x156a002c0530002) (w 0x12bc66680490ad6 0x91403186d31376 0x2be40e385fb0732 0xacc135827118aa)) (q (w 0x1e1454687bd090e 0x212441f88451492 0x1a1415a88f901fa 0x192c4ab88750e5a) (w 0x258c4b58529067a 0xc0c19c8351135e 0x2dfc16e8005067a 0xac016859b16de)))) (q (q (q (w 0x94005800100a6 0xedc483400580b2 0x1a0437982fb107e 0x88403987230c86) (w 0x134005c52f0aea 0x12bc1e9402b92da 0x92417280c2805b 0xd7c49f8435078e)) (q (w 0x82c07e883f143e 0x190c483872308aa 0xac19e896d0d02 0x21844ad4033809a) (w 0x206c1a886f91dfa 0x328c2be893f05c2 0xee41828e9b0612 0xcf401981e3059a))) (q (q (w 0x25b411080730056 0xae0298001000a 0xce42287bd0059 0x17430d853f08cd) (w 0x165477284ab086e 0x4c297800f0e8e 0x215452488790d1a 0x15f434083711b12)) (q (w 0x53a01dc32b0c86 0xc140f782e1035a 0xec19e85391d36 0x292443c80130d1a) (w 0x15f41b88d8910aa 0xcac15681e3059a 0x190c340872b065e 0xac000800500a6))))))))) (q (q (q (q (q (q (q (q (w 0x21543668bb08077 0x132024c70919d2 0xaf201dc0050076 0xec195893b0b1e) (w 0x3a3a015c02b000a 0xbe42b9403b87ee 0x340462b80c501be 0x16629786430812)) (q (w 0x85458c81d71bf5 0x1594339871480cf 0xbdc17a8ec3106a 0x35c0cd406b8746) (w 0x3b2044c2d505fa 0x25c34f80950796 0xca414382bf0142 0x1e4c2f8878b01ce))) (q (q (w 0x18647578a7b090a 0x88404481c505f2 0x212451c881303fa 0x21143de8a8d1426) (w 0x1d9437e883d0406 0x1bcc41f85d905aa 0x131c297872d0c86 0x2540bc81928113)) (q (w 0x1d0450b80970b8e 0x58c2db8b30812f 0x92c14382928143 0x29e13086a30402) (w 0x1d430c81e51a6d 0x103c0ea8aae8153 0x13b405080968163 0x20d455982fd0d06)))) (q (q (q (w 0x2c404481cb014e 0x1d9437e806b0152 0x7c49f82d50406 0x256c02e80670bb2) (w 0x1344263899d00b2 0xec48383271246 0x28e45098a8d1002 0x211c52481fd1026)) (q (w 0x1bcc41e8849107e 0xac002822100e6 0x190c396895710ea 0x7e000852f00a6) (w 0x14015803b0669 0x1ae2bd873480b3 0x1d46b685530129 0x85436e85e90806))) (q (q (w 0x1ae46fb8afc80eb 0x12bc03a888d0d3e 0x8540338b1912b6 0xcf432183271246) (w 0x1ef4281803b120e 0x1cb42948be7108a 0x1d601d846480cf 0xffa044c38d03d1)) (q (w 0x10411e8b190352 0x101c01881ff0086 0x3442178f5d19b2 0x255c21f84af003a) (w 0x20f4409822100e6 0x14a45f388470f7e 0x248c02985d90e5a 0x174c027881a803b))))) (q (q (q (q (w 0x341468780a9012a 0x744ad854500ba 0x248c044893f05aa 0x140c033803f00ea) (w 0x14c01d890700b2 0xcf401580050002 0x76002804d003e 0x7e5a5883b1e19)) (q (w 0xaf40f183f70611 0xfe25784248077 0x74015803b0009 0x242c2838d5a803b) (w 0x82c2af402b8a72 0x1cb4342857903a2 0x544088403b8c86 0x20c428f84fb1e1e))) (q (q (w 0x3a3c1a889c50df2 0xcf401d89071946 0x14c4b680730016 0x154070403b8442) (w 0x10143b189288083 0x4c49886e30087 0xf8c195844d0092 0x1a141b7807b0aea)) (q (w 0xcbc02086430e5a 0x2c62027c33d0a5e 0x7144c08d31042a 0x1541048dfa80ab) (w 0xcac49d84351636 0x253411789a10d3e 0x20fc4228a8d0f7a 0x14bc02784bd0de6)))) (q (q (q (w 0x190c3968685067a 0x19b2027c32f0082 0x6bc41f8929151a 0x1a3429486e5060e) (w 0x328c02986430056 0x310c0a883028057 0x26ac2a28efd09f6 0xae651832b0056)) (q (w 0x14a45f38a0700a9 0xcac49d801318ba 0xae4020804f0056 0x1a14002803b065e) (w 0x4396801d00a6 0x1bcc47c8b508057 0x14015804c8077 0x2f1c1958e568057))) (q (q (w 0xac00282bd0742 0x8fc09185ae8083 0x175c1938923042a 0x1ef46bb85f50c36) (w 0x20fc422805d151a 0x1cb41e686f312b6 0x14bc4b580230d0a 0x8840398001067a)) (q (w 0x10448381d1000a 0x256a027c053003a 0x15145ed86b90882 0x223428084ff0d3e) (w 0x17d410a84050bae 0x2a343de8d77058a 0x20f441f884503fa 0x1a143968be708aa)))))) (q (q (q (q (q (w 0x258c294896b0046 0x74402785a31eca 0xac00e8001120e 0x884020807300a6) (w 0xe84747404f800a 0xac0028041009e 0x10602680048057 0x13e31986e31739)) (q (w 0x170c39e81690ae1 0x98462084cb0966 0x204c50988010072 0x20fc42381c903a6) (w 0x16545d1804f107a 0xdb40c285770a5e 0x176432186850e62 0x14a402740398dc6))) (q (q (w 0xc1407981c51dc6 0x328c65f8c431d2a 0xcf4177854514c6 0x1a14398832b0072) (w 0x8ba02ac05d00a6 0xeac42287bd061a 0x190c3988ba30de6 0x1014009841a80b3)) (q (w 0x1b1c36486e5194e 0x15dc297832b00b2 0x190c342836d030a 0x2d5400a8d8c80b3) (w 0x151411a8cc1105e 0x186c02c833d05de 0x74000805300aa 0x17415e80410056)))) (q (q (q (w 0x328c6ae4015800a 0xcf42a2847b00ab 0x1cc41b685d90072 0x16401cc6430d0a) (w 0x8fc047829680b3 0x69c1ce80b318b6 0x34144178b551b1a 0x26ac1778545046a)) (q (w 0xe430d8059067a 0x4029805d002a 0xaf4015801d000a 0x52477240158082) (w 0xeac5d140038006 0xb745b085290dca 0x159477a40138026 0x6b45c98ca31836))) (q (q (w 0x20cc19e8a491002 0x14cc4a68ae1105a 0xc19580131252 0x190c342836d030a) (w 0xaf400a80410572 0x74002800100a6 0x14bc22640038056 0x39414283f88027)) (q (w 0x4f4084827104de 0x113a00ac1790306 0x1a2c1bc87230afa 0x744105804e8073) (w 0x56a02cc72d0d0a 0x1e4c37e830505a6 0x96405f84cb081a 0x74c4098a1309b6))))) (q (q (q (q (w 0x20fc52481c50392 0x14bc501804f107a 0x190c39686850aee 0xff2033c6e30bb2) (w 0x258c0798e9505c2 0x2a3441f8a030a52 0x13f477e84050be6 0xcf42a28a631946)) (q (w 0x17474789af00ce 0x1cb4342895710ea 0x16448385d90c86 0xcf428f805480cf) (w 0xde42be800b0102 0x164483806712da 0x1cb434285d90dc6 0x27fc3af40558c86))) (q (q (w 0x15dc05085f5002a 0xb4c1018126802b 0x7246fd83051246 0x24fc1a88015038a) (w 0x3b0c483876b1d1e 0x1d8c4b1899d098e 0x132c202840d081e 0x284c54684db1002)) (q (w 0x20fc42381fd0f0a 0x14bc379883d1092 0x10fc4ab88750aee 0x19e110807300ba) (w 0x34142d787c1047d 0x248c2eb82151356 0x1a140e883270bea 0x151402e861b0c86)))) (q (q (q (w 0x69a03ac83f151a 0xbbc3b58d0505d6 0x2f9c03a89071356 0x151411a89630a52) (w 0x1a1402e8067067a 0x19e02a86430e5a 0x258c00582350679 0x3e3442a8a4910f2)) (q (w 0x190c02a806712da 0x1400080530082 0x2e001802b003a 0x88403980330359) (w 0x10439686850c92 0x74001800b12b6 0xe0008053000a 0xe6c1f780eb088d))) (q (q (w 0xdd401e4005832e 0xca412183ea8017 0xd4412e87bd0776 0x20437b8845120a) (w 0x3774501804f0646 0x1b8c342852f0aea 0x164484886b0e5a 0x7602c891d1226)) (q (w 0x4440e2851f009d 0x26ac00e83930612 0x19dc34280050e5a 0x7602e8221032e) (w 0x132c2068d910f25 0x284c26d8259017e 0x29240e481d31026 0x280c027883d107e))))))) (q (q (q (q (q (q (w 0x1a142ec85770a5e 0x21ac39686e30c62 0x582015c0591212 0x151402e8111033e) (w 0xb5c01580339226 0x1c05781031206 0x19dc02c8003003a 0xae02980010442)) (q (w 0xed4377811909a5 0xeec05782d71ed2 0x7240e9810f0756 0x14bc2948a6b1a62) (w 0x3e3401c884f10aa 0x240c015891d06f2 0x40c2ec886b1212 0x18c43428003003a))) (q (q (w 0x19dc02c872d0dc6 0xae02980010442 0x57201ece930005 0x2ffc05085b50862) (w 0x12cc39c87b10c52 0x200410284cb081a 0x7f44098a1309b6 0x74c44989891276)) (q (w 0x20f441f88470392 0x14bc501804f0072 0x18c434285d90aee 0x3272020c72d0dc6) (w 0x3cc4968cbf07fa 0x272c4eb8a631946 0x147c29488551f1a 0x174698804f14d6)))) (q (q (q (w 0x40c020872d0d0a 0x1040134055887e 0xac01e843f0206 0xc00e82210cee) (w 0xff2033c00100a6 0x6dc74d892d197e 0x71428f80671946 0x19dc015803d00aa)) (q (w 0x4001801d0442 0x33440db406780a6 0xe441f89cb151a 0x1540e280671406) (w 0x1cb4015803d0082 0x19dc34286310dc6 0x41108103003a 0x10fc02985d90006))) (q (q (w 0xae1cd83ee803b 0x245202acdb70ced 0x330c690406796ce 0xf045bd80f909aa) (w 0x14a42248913122a 0x230431e851f0a5e 0x14c02a872d00b2 0x1ce00e80030002)) (q (w 0x151418184110219 0x65c1c983090052 0x5b427440758006 0x3354735407b872a) (w 0x1a2c1bc87230afa 0x1d433b807b13de 0x74001800100a6 0x7413b407580e6))))) (q (q (q (q (w 0x18ac4ed407b80e6 0x17ac0a18a6b10aa 0x18c434285d90612 0x403a872d00a6) (w 0x1ec46f80730042 0x3dec46a4089803a 0x147c297852911a6 0x237c04483790072)) (q (w 0x1a1400e85d900f6 0x1cb437180530c62 0x53a00ec00100ea 0x9c52787cb05c2) (w 0x24ea03dc39502da 0x5c7c689d700c2 0x14a4196885500f6 0x18f4535851f0a5e))) (q (q (w 0x1b8c396801d0c6e 0x10fc03980750d0a 0x76001800100a6 0xaac120805702c1) (w 0x1ef446081c50d86 0x12bc422863d009e 0xc448680830a66 0x15434280590e5a)) (q (w 0x18cc00e80030002 0x13a018c6e300a6 0xc202ac68b0e46 0xfca02cc0031d26) (w 0x65c1c983ef01d6 0x14bc004899480c3 0xe4c18481c5009e 0x26001800100a6)))) (q (q (q (w 0x286c1c38f0f1b19 0xe44ca851f1946 0x444d080090082 0x18cc02c8031003a) (w 0x1a1400181030dc6 0x433b872d00a6 0x1061c983088013 0xe44e58a1b13ad)) (q (w 0x13dc0ff8bab0082 0x1ef45dc86c30556 0x21140e28813151a 0x12bc027883d107e) (w 0x1cb40048533035a 0x4400086770d0a 0x1640018031003a 0x2637180530c66))) (q (q (w 0x1a2c3918be9009d 0x233446f80210a66 0x7400080530012 0x24a2004c0590062) (w 0xcb44ca89971866 0x1c8c027852f0a52 0x73400889a10d16 0xc6396863c8023)) (q (w 0x14cc018805513dd 0x16400481cd0022 0x260298001003a 0x582008c5750025) (w 0x63401540139eaa 0x2a4c046401d88ae 0x177471c40319a0a 0x11241e0802a8083)))))) (q (q (q (q (q (w 0xae0018005032e 0x9c2027c02d00d5 0x5f409e8629055e 0xaec2ee8739009e) (w 0x34c1fd82c50bea 0x20043de80dd01b2 0x211422e8785151a 0x19e4424883f108e)) (q (w 0x1cb410583270de6 0xf6400086770d0a 0x14c0e881250006 0xac19883730046) (w 0x15624e8db4809f 0x23e402a83751061 0x8c33b86850e5a 0x49400180010416))) (q (q (w 0xcc4027805303a2 0xe0404583ea809f 0x1ef47cf89050776 0x16641f8845143e) (w 0x14cc48989ab1219 0x164379406b8a5e 0x65c08180c100d6 0x246c01180598e46)) (q (w 0x14c34580031182 0x4027802b123a 0x24540cb8b6680d7 0x240c01d88790a3e) (w 0x168419686c7107e 0x1a2c30a86f918f2 0x192c0e6891d0e46 0x3e6c2a6823080e7)))) (q (q (q (w 0x1cc48283810892 0x14c015806b0442 0xae02780030002 0x49a009c51f0025) (w 0x3b0c10180150392 0x10343b18915098e 0x132c26d8405081e 0xb5c484886b0aee)) (q (w 0x2a3450981fd06c2 0x2434019890d00ba 0x240c48d872d0d0a 0x1c05781030182) (w 0x20043de802d0026 0x20fc42388450f0a 0x304379883d1092 0x1cb434281030026))) (q (q (w 0x402980231236 0xac02780090006 0x245411a8912800f 0x252443c852f121a) (w 0x40c06080230072 0x215452480090006 0xac1bc857d0e12 0x247439180530d16)) (q (w 0x402788c1000e 0x147c2948066800f 0x20b45468a49045a 0x1a1439683a51056) (w 0x125448d869f1936 0x11241e081cd098a 0x14c02780070442 0x1e00480030002))))) (q (q (q (q (w 0xf0419f4013807a 0xc03080068057 0x7140978308805b 0x224c5448953002a) (w 0x564d0805d0c36 0xdf418481d905e5 0x3b0c00a83bb00fa 0x1034259876313ae)) (q (w 0x132c4d08405081e 0x2a3401a84db1002 0x1e540fe87851426 0x20f4424883f108e) (w 0x1a142bb852f0de6 0x24ec25e89891126 0x186c0a240158056 0x2ec20580408067))) (q (q (w 0x26042fd811b0bea 0xd64c48893038a 0x326c42183c501d9 0x3a6c25b8051082a) (w 0x1a7c1558035060a 0x1ef414486b90d86 0x252441f8845151a 0xd9c01989a1095e)) (q (w 0x1a1401584bd002a 0x1b9c0218c1a802b 0x14bc00780110092 0x186c0188110806b) (w 0x270c018c53f00ba 0x1b9c4a440338066 0x326a01cc92f132a 0x2440888a93082a)))) (q (q (q (w 0xf629c829f1e1e 0xf460d81ad132d 0xd401980391946 0x3e3442a8a4910f2) (w 0x1a1400a83790afa 0x4c00086770046 0x24003802b00a6 0x19dc396802d0006)) (q (w 0xf8c04f40158002 0xae391852f0022 0xd8c37387cd0075 0xb8446181c519ea) (w 0x2f1c18488c50dbe 0x234c12b8da10606 0x19dc39180210056 0x4c46f868b0046))) (q (q (w 0xc0038053002a 0x3a4c4f740158002 0x13a2015c0070006 0x5400480030146) (w 0x13a2016c0070052 0x1932019c393178e 0x23e41bc857d19ae 0x192c34581cd0a66)) (q (w 0x267c01980358e46 0xc000802b005a 0xae0298015000e 0x24ea016c32d07cd) (w 0x6c49d4033865a 0x24001832d0026 0x4e0008015000e 0xc1968017000d)))))))) (q (q (q (q (q (w 0x443d54017802a 0x2c4c2fd828b00c6 0x29ac13582711bd6 0x216c42a84ad0f0a) (w 0x3e3401a8bad04be 0x1a140e683790afa 0x5c39682b50c8e 0x1c00a802b0026)) (q (w 0x1e00080530012 0xa004c2c7088d 0x13ca008c00701de 0xb3c22382cb003a) (w 0x2616780088027 0xc0a380450891 0x560018055000e 0x1fa200bc1bb0d49))) (q (q (w 0x5940228343149e 0x6e0038003066e 0x29a4038832d1ad1 0x6e00d8003000e) (w 0xd0c00eca4f08f9 0x4c00d83cf066e 0x5946598a690002 0x237a009c0070006)) (q (w 0x5400980030ace 0x115c1f7401b800e 0xc03880328057 0x1c00a80130036) (w 0x1c8c10580808027 0x15f41bb8677024a 0x185c2168a1a802b 0x35440e284f703fe)))) (q (q (q (w 0x204c48a82350bb2 0x213c2948913121a 0x2f4c0408ddd10c2 0x1c8c2be83650df2) (w 0x8c08180c1058e 0x1c00a88c10cee 0x4c02980010006 0x4b434c827c8037)) (q (w 0x88c176834b03ca 0x326c0c780e3049a 0x2bc1dd81150a0a 0x5446082c70036) (w 0x1c001800100a6 0x5600880130dfe 0x2dd200dc56502bd 0x17a011c1af08ae))) (q (q (w 0x5c408581090a8a 0x115c0ac83eb09e6 0x6c489806900de 0x65c16785650aea) (w 0x245429f890c8037 0x1ef443c811d0216 0x1c0442a88571492 0xaac27986f901ea)) (q (w 0x26c25183eb120a 0x246c340801b0892 0x1c8c11082cf032e 0x21f4486401b8c96) (w 0x244c297800f10fe 0x44c36f82e71c36 0x292443c891516f6 0xd9437c8bd310aa))))) (q (w 0x5a007c57d0e46 0xf040078905022a 0xcc400d891b0892 0x14c00a82210c96) (w 0x4c00380030002 0x566218302801f 0xd0c0b28ceb0605 0x2f)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1867872),(1,1867968),(2,139101174308892),(3,1867821),(4,106114213838876),(5,940872212958202568835177291821),(6,14631403653),(7,1867956),(8,1867804),(9,1867900),(10,103366240796726),(11,106115019259948),(12,846764701211787292),(14,986391684635181188),(15,1139531666299650244),(16,103915996905512),(17,32071438887500920460889367343587401801),(18,1376321),(19,14228562004),(20,14228562032),(21,106115489857680),(22,869294787130630172),(24,968384433756643430),(27,125908377215157),(31,911181297613347026219700068425),(35,513185192341309917337010310462732262572105),(37,76170886956408315099004973),(38,1384560),(41,1867876),(44,262727898320906396583958548572878114496540),(50,35228598848122077895982400577839996973),(54,37783285803513698467668013),(59,918813498284212269),(60,918811848412078109),(63,114852675792875926682296365),(64,316950433342860871220744355900),(66,534854479650745681488955252776),(67,15369789542),(72,972895729965408415),(73,138554371514413),(74,11678236816),(76,125908175773859),(78,111225898279995991998603281),(80,58492968715569064226871212396826501151),(82,8560194582591139094669),(85,138549740404791),(86,9298023796643555967004),(92,60755016410204726159802464),(94,125908377215145),(96,12215287927),(98,12544222869869724082244),(99,117659959255191),(101,1017931175745011863),(127,1031434278112927846),(130,869298093518102624),(135,190),(139,97318256001069),(146,974901),(149,118759538204822),(153,9298023808194400591901),(156,68310876614821645363994726),(165,995364242830393397),(166,105565196312628),(170,9298010295745848385565),(171,990879889287643164),(172,990895282853199900),(176,1581200),(178,106115557138476),(181,8781695138456392818790),(183,7084410014100092207265),(185,102816619577494),(191,8449581680390569566304),(195,9335083936124767092780),(197,139103052759068),(203,12953329692),(206,106113677393948),(209,12953329760),(214,1693418338661441609),(217,109964115378229),(220,16040452198),(239,1031441426414854188),(243,1031434828539830316),(248,125906229436460),(249,8707894651364685422636),(251,8043699249428670226477),(254,3383639),(259,309520677302456283689256443933),(261,6510288949),(263,92919941062758),(265,96218610196582),(267,100616522457190),(268,139103053766684),(269,7121298999746523037841),(273,842272098378350644),(276,7416437893875846881324),(281,125908175724707),(291,8560320691627378516131),(295,21270183513564994954152550458213113897),(296,106115019571244),(297,102266259726381),(298,1031439775671165030),(301,1139529467276034144),(303,37783101322564359634100253),(305,118758598508677),(306,125905424130092),(310,1581243),(316,1135037411917013169),(319,1031424931324297318),(320,58337607614448571002257436),(326,125906699329648),(327,103915995889692),(350,1474625),(355,106114751733804),(360,864788446912315437),(364,1581239),(373,105565600006289),(395,1031441424938508390),(400,118209782390880),(410,12886376534),(411,139100368953388),(414,14228652116),(416,1062975419631083653),(417,106115019874348),(418,1139531115201470560),(422,7896053243094186147991),(429,1139541013222342803),(447,1031434827734229094),(448,106115557187612),(457,106115557138460),(459,139104127590444),(461,139101174472732),(464,139100905971740),(468,138554371571757),(470,1031442525658095718),(471,111229993889535815687438384),(477,12953575611),(480,12953575607),(482,12953575583),(487,8154442781860312129565),(491,1031423831544315944),(494,13909421554458960920656),(495,139103590424620),(499,869294787264938012),(506,103),(507,139100905971756),(510,108312768168068),(521,15637733478),(523,1139536613565079654),(529,1031443074541592660),(531,954875284611965060),(533,1139531116745236676),(537,179227241021511),(539,118210990497894),(540,14362935495),(542,120411020501088),(546,117112082006044),(548,12215287976),(551,316950433342838354871874945084),(552,119860459126964),(554,105565331554357),(555,12953575568),(557,138551351492732),(564,1031441424804249696),(565,106115691257993),(566,139104060285024),(571,112710814679172),(574,120407396073604),(592,125906229469331),(595,13490069600),(596,1071984269831225446),(601,871548477452536442068228349969),(607,114912656949345),(608,114912656949392),(609,114912656490593),(612,959382732798328884),(624,7969952822022749962372),(634,118211459940448),(642,7121298999746523037740),(645,1031430429688086572),(673,14564368480),(675,14564270176),(676,977398781112287329),(679,477895938183570137258234650668),(680,70124781871092051637207085),(684,1031427680908763180),(691,106115020169260),(706,1139536611148349484),(708,139103053766752),(728,68311061118291729234288742),(741,105564391079989),(744,120960239009888),(754,128108474212454),(766,1031432078149599276),(767,1031440325292630162),(768,1062975417483051052),(769,1139538814198841509),(772,103366240804908),(776,940873120095289137576087494685),(784,128108473950310),(790,1031441426146426982),(797,100617462005907),(813,1062975419631042662),(816,70126036357782601903390822),(823,9335083949869669720108),(827,917544),(829,70126147164337937719640196),(842,138551351017513),(853,69218936178212807294337126),(875,37782916756040582982565917),(954,103367511405016791560798230),(955,3350817),(972,8781695138458540515430),(982,139101174407332),(985,3763460089245669244944),(990,3481969),(997,139101174407346),(1003,1062975420436652134),(1024,3514721),(1025,963859390498111574),(1036,810737003167514676),(1037,864780198695960640),(1064,139102919499930),(1074,1062977070777794662),(1085,1031433177661751398),(1091,8449401512213265662054),(1092,120409074065540),(1099,124259243827347),(1100,70126036357782601903415398),(1110,936854836707729548),(1114,103366241099820),(1128,119860459012136),(1160,119860459110452),(1174,12148088995),(1186,8449563648397122256998),(1217,990912328639078547),(1234,106114550341728),(1247,1031448572972048517),(1250,851279839670779932),(1263,110512261300320),(1275,110513871986784),(1284,37783285803512049200226349),(1285,117112149655684),(1288,864796144299327633),(1289,3416405),(1294,124259512311955),(1295,3416445),(1303,98967321321524),(1308,3547445),(1314,1071982616738316390),(1316,3449209),(1319,12617949331),(1328,9335119980317432512564),(1331,9335083925671353172021),(1332,139102986444981),(1347,125906699329699),(1353,106114751733918),(1374,13872514558261774164041),(1396,871547570758171728897123156000),(1399,119860459126838),(1400,12080971841),(1427,3449173),(1437,1031432078150107238),(1442,8560320698775009304709),(1445,139102919499972),(1447,76473118411316372855619747),(1453,97867407704196),(1468,1062975417483559014),(1471,12886392873),(1487,1139538264443166822),(1502,2596457946921811353642762271891493),(1507,12617965749),(1512,69218862391245859177250918),(1518,12215189569),(1525,12544348967910376710164),(1533,1031441426146566246),(1543,12215189557),(1549,14362787959),(1569,99517815881782),(1581,124259512262803),(1582,12282405028),(1585,125906699329580),(1592,972895728690340000),(1613,12953436321),(1615,125906699329705),(1625,16980222140),(1629,71335183677961896250147016),(1648,2596457948433226900589728927948841),(1662,8449446548206787207213),(1675,9335115467919564652724),(1676,981896881436541108),(1690,11363568181163061444628),(1698,1044961019443880069),(1743,1031445275242553477),(1749,105565331456040),(1750,105565331554472),(1752,12886376616),(1753,138550679928885),(1754,138550680387708),(1765,12886393000),(1780,139102986395829),(1785,100616992120976),(1787,1139532216055365696),(1791,13422633001),(1797,125908712857797),(1810,115461003173990),(1822,9335034389382376636596),(1831,125906363785349),(1833,1031443076219551877),(1834,125908175700070),(1838,12886278197),(1902,1139536612356956200),(1926,14631403698),(1960,8707894651365021622436),(1962,118760209195153),(1965,104465887043750),(1970,14765711573),(1979,114852675792884723244965917),(1990,14020088508101597437981),(1992,8560320680630114459781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3c000852f004d 0x22d411480848037 0xc0b283430036 0x4003800f0a3e) (w 0xd9437380808037 0x5941a18017002a 0x19dc00d857d0e46 0x1c00780530006)) (q (w 0x600980010022 0xd0c0b2832d0029 0xc003800f0002 0xe26085d08003) (w 0x1e38882191c79 0x2432007c3e71245 0x4646089150062 0x17f432784af008d))) (q (q (w 0x4460890d0c02 0x5613689048027 0x21c305841f0095 0x4c0d640178002) (w 0x79c486891b0a66 0x1c8c22480010442 0x11ac1f840138182 0x188413282c70482)) (q (w 0x21c7a8401b8002 0xcb446040318002 0x4c0d1801b0067 0x84c44340139206) (w 0x42c6388a9301e6 0x429c81970122 0x10e4107887a806b 0x2d1422280351416)))) (q (q (q (w 0x405e80870c42 0x1a1c32780588073 0x405e890d1236 0x1a1c327844e8077) (w 0xde42be891b007b 0x2f448685330076 0x30422480010e46 0x10f40bf89108077)) (q (w 0x2d1400b81db1416 0x42a180870c42 0x240c009803b0066 0x19ea009c903029a) (w 0x2d140f584a1125a 0x5e00080870c42 0xc2429c81f51005 0x138c5278423150e))) (q (q (w 0x59463140338002 0xcb41eb403b8002 0x3c1c98a4f0612 0x113a007c00107b2) (w 0xf5c28f86870ca2 0x293c2118309051a 0x106000803b09c6 0x1b9c020832d0041)) (q (w 0x15f401d83790e46 0x24e46ff824e8083 0x15f402088c31252 0xdc391800f06f2) (w 0x1b82007c0010076 0x7842118a0b05fe 0x3c234854303ea 0x4c04384e3002e))))) (q (q (q (q (w 0xcac463400f8002 0xee5fd8000806f 0x372a01bc32d006d 0x3e009800f002e) (w 0x24ec48e80170155 0x4e16c800f801e 0x4e00982bd120d 0x2020c4190001)) (q (w 0x1814000404383d6 0x12620f8000808b 0x2027c6910001 0x7840004053883a) (w 0x1660fa800080ab 0x202fc1ed0001 0x182c000406183b6 0x19e5a2800080c7))) (q (q (w 0x2034ca610001 0x2d3c000406b993e 0x1c667e800080df 0x2039ca870001) (w 0x299c000407583be 0x1f6705800080f7 0x2040ce530001 0x3b74000408387ae)) (q (w 0x22665d8000810b 0x2045cf910001 0xd04000408d97a2 0x2462ff8000811f) (w 0x204bcb3b0001 0x18b4000409b8d56 0x28e2f28000813f 0x2053c87b0001)))) (q (q (q (w 0x2e7c00040a98cb6 0x2c64328000815f 0x2043c0870001 0x291400040b396f2) (w 0x2de3108000816b 0x205dc4170001 0x351400040bf9c9e 0x33e4df80008187)) (q (w 0x2068c9450001 0x128400040d384fe 0x35e3eb800081ab 0x206cce550001) (w 0xd6c00040998132 0x37e1bf800081b7 0x2070c50b0001 0xf7c00040e383e6))) (q (q (w 0x3a62c2800081cf 0x2075c1f10001 0x61c00040ed872e 0x3ce132800081df) (w 0x207ac66f0001 0x180c00040f98466 0x2f605e800081f7 0x207ec3170001)) (q (w 0x11c00041018ab2 0x40e1238000808f 0x207fc0ff0001 0x12c00041079b3e) (w 0x42e12a80008097 0x42a000c3ad0001 0x3c45ad410d9416 0x317402a810c8227)))))) (q (q (q (q (q (w 0x3c009810d817e 0x4e02483a8801f 0x11e059804700c5 0x18a024c07d00c5) (w 0x2dc04380b30026 0x40419b83fc8027 0x21c023410187ee 0x40407a4047816e)) (q (w 0x1a207ac0ed01c6 0x1a606b80411696 0x226406c82e30119 0x37c08180431416) (w 0x21c051809f00d2 0x11f4066885080d3 0x206417480d8811b 0x3b407180f51416))) (q (q (w 0x132471240d7810e 0x21c07a80d700ea 0x35e07e85ca80eb 0x5da071c04f1e19) (w 0x326c23e80cd0192 0x83c3708457012a 0x8e426b80570426 0x3cc16380490482)) (q (w 0x12604380b700ce 0x303a02bc0870cc1 0x20423e40498092 0x25626b8a1d0132) (w 0x3c178804908a9 0x2666d9800e8093 0x10e405382250025 0x65c1c0803507d6)))) (q (q (q (w 0x6b40d940c9817a 0x3367c688551492 0x49405e804d0192 0x1241dd800f181e) (w 0x24a403689208193 0x89c088851f064e 0xd421c80a70026 0x13405e8125032e)) (q (w 0x49405e804d019a 0x124064800f181e 0xea402240358132 0x2224176807d08ee) (w 0x4c0308a0b0dc2 0x4e04380b700ce 0x1b600782f108a9 0x9b46d64035806a))) (q (q (w 0x3c17880490026 0x554082802a8027 0xbc460781a30072 0xd4009800f0092) (w 0xae10980b48027 0xb64009c01300d9 0xd472e800e806b 0x39c007c01301fa)) (q (w 0x3d40748dad0027 0x2bc201ac00f010e 0x35c074808701ea 0x3c01a80750026) (w 0xce1ca80328027 0x1e425f88ad02c1 0x2dc002c005015e 0x4c0348449006b))))) (q (q (q (q (w 0x20400785030066 0xd201cc53909aa 0x2040078013017a 0x234201ac53909aa) (w 0xe0c04a8cb30662 0x3c01c80870a72 0x345c0074035806a 0x34642c68f648073)) (q (w 0xcc01a8039009e 0x12019c00f0a06 0x21c05e80b700ce 0x7da002c00f0026) (w 0x151404f80bb0856 0x4e009800f0082 0x15a01ac0050891 0xb8421c830901f6))) (q (q (w 0xd401d83950f96 0x160078033000a 0x142a181a304b5 0x140c19a8005801e) (w 0x225c07c84e08067 0x14e426a80810066 0x2f40094033810e 0x282c04680d88027)) (q (w 0x4c21c80a7041e 0x21c05b80670066 0x13c2284013801e 0x2dc009807d0162) (w 0x38c38a4013801e 0x140098dac8067 0x3e4083847c8027 0x135c2c68c5b01b2)))) (q (q (q (w 0x13c0184035810e 0x13fc00f84d90122 0x37da00fc03500fa 0x4c00b801f17ba) (w 0x241a002c005001e 0x2bc406b400f945e 0x1416c80fd001e 0x2a2002c005021a)) (q (w 0x21c05184371132 0x4e02180b2801f 0x8452780830611 0x2a4c07b8108802f) (w 0x37c06180510a92 0x18c64d83fd04c6 0x3540218213041e 0x7e002808701a2))) (q (q (w 0x1eb2018c39500d5 0x193c01f403580b2 0x24141dd804d0d0e 0xe648e890d00fe) (w 0xaa005c6870015 0x70408b402b8372 0x141423582408077 0xe401fc2c701e6)) (q (w 0x20fc4228a1f0f7a 0x326c05b804d035a 0x400289130056 0xe611085030022) (w 0x1060158c9b0035 0x10401ec03d0099 0x140c008803906a2 0x14bc39182210182))))))) (q (q (q (q (q (q (w 0x1419389130aea 0xec1a440119b6a 0xeec063834d07d6 0x287c38480710212) (w 0x13401f86870aea 0x29403b403980ba 0x56400c842d0932 0x42407280c70eea)) (q (w 0x6629780c5080a 0xeec111821b0501 0x2c9c42a870900e2 0x15d439180c10032) (w 0x326c01f8687122a 0xea200cc05d009a 0x23c029802f0936 0x17401f801900be))) (q (q (w 0x1448980390fc6 0x2dc391802b1936 0x118c15783ae8033 0x1dd421687b30952) (w 0xbe202810901ca 0x12cc42a8b27018a 0x20ac05080190c22 0x17401c87e30ff6)) (q (w 0x1c8c0608087087e 0x1448985750a5e 0x326c01f8687122a 0x6602680b70056) (w 0x15244868f550045 0x13401f86870032 0x36d405b80050182 0x440158c9b064e)))) (q (q (q (w 0x624343809c8033 0x12ac3bb804d15d2 0x12a423187b70d3e 0x10143ba842d0866) (w 0x42406280a101ca 0x7f459387bd1002 0x213c42a885710b2 0x21c1c0890500fe)) (q (w 0xac64d80b707b2 0x10fc00289130aea 0x12cc017402380ba 0x1ef440080c50142) (w 0x215c42c81fd164e 0x3ddc343884f10aa 0x10fc02e8023009a 0x326c39180b7010e))) (q (q (w 0x244c2ba852f0056 0x2432011c041000a 0xd440208023007a 0x15d400889150032) (w 0xc9c39189130a5e 0x4600280c11b6a 0x400cc03d1251 0x326c2a783750182)) (q (w 0x240c002892f0056 0x118c24784c28047 0x1dd40ab842d014a 0x101408480e5018e) (w 0x7f459386d7018a 0x1a1c4278855177a 0x2dc02e804d0016 0x153c1ec814b0aea))))) (q (q (q (q (w 0x131c391802b1936 0xdd401189310032 0x15d43918c9b0a9e 0x24bc49d89030416) (w 0x14060802b0022 0xf14087400b8892 0x402e81090196 0x460158c9b010e)) (q (w 0x193c257867307b9 0x444868089035a 0x1cb422480b7015e 0x1406080871236) (w 0x9b400340198016 0xc9c00c40078736 0x37469a84f08033 0x28e450981c50aee))) (q (q (w 0x212441f8047000e 0x24a40d6864f095e 0x1449780c10022 0x1cb4481807b0416) (w 0x2c00c84491272 0x1c05b801e800f 0x4604980628017 0xf9c00cc32d002d)) (q (w 0x7e005800705e2 0x113c34f87991835 0x19441bc868704be 0x37c621802901c2) (w 0x8e00280870146 0x59407086091885 0xde41278028805f 0x8c4948655005e)))) (q (q (q (w 0x230c29785770e46 0x7c00c892f1276 0x2e00380050016 0x66577832d11a1) (w 0xd423e401f8432 0xf3c62d855d01f2 0xc45348cb3003e 0x21c003800b072a)) (q (w 0x11544834007800a 0x7e003800b857a 0x18c24982790611 0x83c1fe80c3010e) (w 0x4c00280d101aa 0x2dc043804300c6 0x1c6e5801f005f 0x30c17582d0806b))) (q (q (w 0x35404b820f07fa 0x2dc021802b0aa2 0x2dfc00f808501d2 0x2dfc6d58035000e) (w 0x1540084007800e 0x28c043809b001e 0x462ae83ce801f 0x2c003819d13bd)) (q (w 0x54504890c803f 0x36d200ac913123a 0x134004801500ca 0x7c00280c104da) (w 0x241a004c4490016 0x53400383d913ee 0x9b40a640159206 0x1343278207120a)))))) (q (q (q (q (q (w 0x30400a890d0a62 0x14489891d1206 0x24a200ac4490012 0x2fac55e89310002) (w 0x3ddc42a8b271492 0x13406e85830e42 0xc9c0d1892f0036 0x14060800708aa)) (q (w 0x112400a80091b6a 0x124c02585668003 0x2dc043804300c6 0xbc00040098026) (w 0x6e178802c802b 0x3c01185251261 0xa43908583065a 0x13d460d400f800a))) (q (q (w 0xcb40078929157a 0x338442a84ab1492 0x6c2c183791eee 0x94401380170ca2) (w 0x1401487210346 0x1c00a8037001f 0x2dfc46140178002 0x1c00a800f002e)) (q (w 0x2422d400f8002 0x4007893b0156 0x62c1cd87108003 0x3e030806e8013) (w 0x33c03c805b0171 0x137c4c180d8802b 0x34642c4808b08fa 0x115c5498015001e)))) (q (q (q (w 0x2694136810f078a 0x21c05b802b015e 0x2600480e7000a 0x1122007c04f08d9) (w 0x2c00380010012 0xd1400780188013 0x1624071400b8062 0x4e200ac2df1bd2)) (q (w 0x5e021808705c2 0xa00ccc5b01b5 0x16240878a1102de 0x641fe80df001a) (w 0xac00a8253002e 0x10c0098097009e 0x24005808701d2 0x2c6e580070002))) (q (q (w 0x600380010012 0x6e40b5400385b2 0x1740694007810e 0xc6d8400981fe) (w 0x2b2001c0010012 0x2f1c1c98009004a 0x4aa005c0030002 0x151c25380071be6)) (q (w 0x1b94504400d8146 0xe4c4e2896312b6 0xa40068025051e 0xcf4004800b0642) (w 0xc0008bc70726 0xe4c0108695000a 0x40018009178e 0xc7410b81128017))))) (q (q (q (w 0x2fc16e83c11eb6 0x293c0418300801b 0x5cc09940138042 0x5616e80f1149e) (w 0x317200bc0eb18b9 0x2fc199881b00aa 0x5416e80090026 0xc005800d002e)) (q (w 0xe845e340098002 0x2e00080030012 0x3601980730039 0x94c04885b116b5) (w 0x341c4870d0032 0x140438011000e 0x28c000810b05ba 0x2406f80bb01de))) (q (q (w 0x242003c00b0006 0x2e02280630032 0x317409580f10121 0x42c0038547001b) (w 0x1522003c0010006 0x31740068091112e 0xc0858007010e 0x18ea006c0050002)) (q (w 0x317408580910826 0x2fc00784270016 0xc0858007001a 0x400280870012) (w 0x7ea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h63 h74 h76 h111 h117 h120 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,Z930,(R u101 (R u65 Z1703 65) 101),Z2579⟩,⟨⟨(R u7 Z315 7),Z3921,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1126,(R u37 Z1906 37),Z2764⟩,⟨⟨Z545,(R Z4016 u63 63),Z545,Z545⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2169 u74 74) u122 122),(R Z3179 u58 58)⟩,⟨⟨Z772,Z4091,Z772,Z772⟩,Z1529,Z2347,Z3515⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,Z1757,Z2633⟩,⟨⟨(R u7 Z344 7),Z3963,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1171 71),(R u37 (R u7 Z1973 7) 37),Z2807⟩,⟨⟨Z628,Z4034,Z628,Z628⟩,(R (R Z1392 u92 92) u123 123),Z2224,(R u60 Z3275 60)⟩,⟨⟨(R u76 Z802 76),Z4112,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1545,Z2373,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1022 u92 92),Z1819,(R u60 Z2656 60)⟩,⟨⟨(R u1 Z395 1),Z3981,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1209,(R Z2060 u120 120),Z2884⟩,⟨⟨Z673,Z4052,Z673,Z673⟩,Z1471,Z2260,Z3325⟩,⟨⟨(R u65 Z854 65),(R Z4131 u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1586,Z2456,Z3661⟩⟩,⟨⟨⟨Z261,Z3898,Z261,Z261⟩,Z1089,Z1866,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R Z461 u12 12),(R Z3998 u63 63),(R Z461 u12 12),(R Z461 u12 12)⟩,(R u121 Z1270 121),Z2112,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z705,Z4070,Z705,Z705⟩,Z1508,(R u101 Z2320 101),Z3388⟩,⟨⟨Z899,(R Z4152 u63 63),Z899,Z899⟩,Z1630,(R u57 Z2503 57),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,Z940,Z1726,Z2590⟩,⟨⟨(R u71 Z320 71),Z3926,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),(R u101 Z1932 101),Z2770⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u92 92),Z4020,(R (R u76 (R Z593 u74 74) 76) u92 92),(R (R u76 (R Z593 u74 74) 76) u92 92)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2194,(R Z3184 u58 58)⟩,⟨⟨(R Z779 u12 12),Z4099,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1533,Z2358,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1000,Z1761,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z363 71),Z3967,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1177,(R u101 (R u71 Z2000 71) 101),Z2850⟩,⟨⟨Z644,Z4038,Z644,Z644⟩,(R u28 Z1399 28),(R u60 Z2229 60),Z3279⟩,⟨⟨Z811,Z4116,Z811,Z811⟩,Z1551,Z2377,Z3620⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3864,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1032,Z1830,(R u60 Z2661 60)⟩,⟨⟨(R u65 Z427 65),Z3985,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1220,(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z681,Z4056,Z681,Z681⟩,(R Z1496 u125 125),(R Z2270 u124 124),Z3333⟩,⟨⟨Z871,(R Z4136 u120 120),Z871,Z871⟩,Z1591,Z2472,Z3670⟩⟩,⟨⟨⟨Z287,Z3902,Z287,Z287⟩,Z1097,Z1870,(R u37 Z2710 37)⟩,⟨⟨Z509,Z4002,Z509,Z509⟩,(R u121 Z1277 121),Z2126,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z725 7),Z4074,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1512,Z2332,Z3415⟩,⟨⟨Z904,(R Z4157 u63 63),Z904,Z904⟩,Z1646,(R u121 Z2529 121),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,Z1734,Z2594⟩,⟨⟨(R u71 Z330 71),(R Z3932 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),(R u101 Z1936 101),Z2796⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u92 92),Z4024,(R (R u76 (R Z598 u74 74) 76) u92 92),(R (R u76 (R Z598 u74 74) 76) u92 92)⟩,Z1367,Z2205,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u76 Z791 76),Z4103,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1537,Z2365,Z3569⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z1008,Z1787,Z2648⟩,⟨⟨(R u71 Z367 71),Z3971,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1191,Z2029,Z2862⟩,⟨⟨(R Z651 u69 69),Z4042,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u60 (R u28 Z1409 28) 60),(R u60 Z2237 60),(R u60 Z3283 60)⟩,⟨⟨(R u1 Z830 1),Z4121,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1564,Z2381,Z3644⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3874,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1072 u69 69) u117 117),Z1844,(R u60 Z2665 60)⟩,⟨⟨(R Z436 u74 74),Z3989,(R Z436 u74 74),(R Z436 u74 74)⟩,(R Z1232 u120 120),(R u57 Z2083 57),(R u57 Z2925 57)⟩,⟨⟨Z694,(R Z4061 u120 120),Z694,Z694⟩,Z1500,(R u37 Z2284 37),Z3351⟩,⟨⟨Z882,Z4141,Z882,Z882⟩,Z1597,(R (R Z2485 u111 111) u128 128),Z3696⟩⟩,⟨⟨⟨Z291,Z3906,Z291,Z291⟩,Z1102,(R u37 Z1885 37),Z2722⟩,⟨⟨(R u76 Z522 76),Z4006,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1288,(R Z2140 u58 58),(R u60 (R u28 Z3071 28) 60)⟩,⟨⟨(R u71 Z742 71),Z4080,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1516,Z2339,Z3427⟩,⟨⟨Z908,(R (R Z4164 u63 63) u120 120),Z908,Z908⟩,(R (R Z1657 u92 92) u128 128),Z2560,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z961,Z1752,Z2619⟩,⟨⟨(R u7 Z340 7),(R Z3938 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),(R u101 Z1940 101),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z605,Z4028,Z605,Z605⟩,(R Z1388 u92 92),(R Z2220 u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u76 Z797 76),Z4107,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1541,Z2369,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1018 u92 92),Z1813,(R u60 Z2652 60)⟩,⟨⟨Z386,(R Z3976 u120 120),Z386,Z386⟩,Z1197,Z2035,Z2880⟩,⟨⟨Z656,(R Z4046 u120 120),Z656,Z656⟩,Z1461,(R u76 Z2253 76),Z3319⟩,⟨⟨(R u65 Z847 65),(R Z4125 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1582,(R Z2406 u63 63),Z3653⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3878,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1077,Z1857,Z2677⟩,⟨⟨Z457,Z3993,Z457,Z457⟩,(R u57 Z1253 57),(R u121 Z2100 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z701 u74 74),Z4066,(R Z701 u74 74),(R Z701 u74 74)⟩,Z1504,(R u37 Z2294 37),Z3382⟩,⟨⟨Z892,(R Z4146 u63 63),Z892,Z892⟩,Z1606,(R u57 Z2490 57),Z3710⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3914,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1117,(R u101 Z1891 101),Z2757⟩,⟨⟨(R u76 Z529 76),Z4010,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u28 Z1302 28),(R Z2164 u122 122),(R u57 Z3112 57)⟩,⟨⟨Z758,Z4087,Z758,Z758⟩,Z1520,Z2343,Z3500⟩,⟨Z912,(R u37 (R u1 Z1677 1) 37),(R Z2566 u58 58),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,Z932,(R u101 (R u65 Z1704 65) 101),Z2580⟩,⟨⟨(R u7 Z316 7),Z3922,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1128,(R u37 Z1907 37),Z2765⟩,⟨⟨(R u76 Z577 76),Z4017,(R u76 Z577 76),(R u76 Z577 76)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2170,(R Z3180 u58 58)⟩,⟨⟨Z773,Z4092,Z773,Z773⟩,Z1530,Z2348,Z3531⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,Z993,Z1758,Z2636⟩,⟨⟨Z360,Z3964,Z360,Z360⟩,(R u71 Z1172 71),(R u37 (R u7 Z1974 7) 37),Z2813⟩,⟨⟨Z629,Z4035,Z629,Z629⟩,(R Z1393 u123 123),Z2225,(R u60 Z3276 60)⟩,⟨⟨(R u76 Z803 76),(R Z4113 u63 63),(R u76 Z803 76),(R u76 Z803 76)⟩,Z1546,Z2374,Z3616⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,Z1023,Z1820,(R u60 Z2658 60)⟩,⟨⟨(R u1 Z396 1),Z3982,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1210,(R Z2061 u120 120),Z2885⟩,⟨⟨Z676,Z4053,Z676,Z676⟩,Z1472,(R u76 Z2262 76),Z3327⟩,⟨⟨Z859,Z4132,Z859,Z859⟩,Z1588,Z2458,Z3663⟩⟩,⟨⟨⟨Z264,Z3899,Z264,Z264⟩,Z1092,Z1867,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R Z464 u12 12),Z3999,(R Z464 u12 12),(R Z464 u12 12)⟩,(R u121 Z1271 121),Z2117,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z710 7),Z4071,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1509,(R (R Z2325 u111 111) u125 125),Z3390⟩,⟨⟨Z901,Z4153,Z901,Z901⟩,Z1634,Z2511,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,Z1728,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z321 71),Z3927,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),(R u101 Z1933 101),Z2771⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u92 92),Z4021,(R (R u76 (R Z595 u74 74) 76) u92 92),(R (R u76 (R Z595 u74 74) 76) u92 92)⟩,Z1341,Z2195,Z3204⟩,⟨⟨(R u76 Z785 76),Z4100,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1534,Z2359,Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1002,Z1763,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z364 71),Z3968,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1182,Z2011,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R Z646 u69 69),Z4039,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u60 (R u28 Z1401 28) 60),(R u60 Z2231 60),Z3280⟩,⟨⟨(R u1 Z817 1),Z4117,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1553,Z2378,Z3632⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3866,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1034,Z1839,(R u60 Z2662 60)⟩,⟨⟨(R u65 Z428 65),Z3986,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1222,(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨Z682,Z4057,Z682,Z682⟩,(R Z1497 u125 125),Z2276,Z3337⟩,⟨⟨Z873,Z4138,Z873,Z873⟩,Z1592,Z2476,Z3689⟩⟩,⟨⟨⟨Z288,Z3903,Z288,Z288⟩,Z1098,(R u37 Z1873 37),(R u37 Z2712 37)⟩,⟨⟨(R Z514 u12 12),Z4003,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u121 Z1279 121),Z2128,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z733 71),(R Z4075 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1513,Z2333,Z3417⟩,⟨⟨Z905,(R Z4158 u120 120),Z905,Z905⟩,(R Z1653 u92 92),(R Z2537 u117 117),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,Z1737,Z2615⟩,⟨⟨(R u71 Z331 71),Z3935,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1151,(R u101 Z1937 101),Z2797⟩,⟨⟨Z599,Z4025,Z599,Z599⟩,Z1379,Z2211,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z794,Z4104,Z794,Z794⟩,Z1538,Z2366,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1009,Z1788,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z368 71),Z3972,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1194,Z2031,Z2865⟩,⟨⟨Z652,Z4043,Z652,Z652⟩,(R u60 (R u28 Z1412 28) 60),(R u60 Z2240 60),Z3284⟩,⟨⟨(R u65 Z840 65),Z4122,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1565,Z2383,Z3645⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3875,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1073 u69 69) u117 117),Z1846,Z2666⟩,⟨⟨Z446,Z3990,Z446,Z446⟩,Z1235,Z2086,(R u57 Z2926 57)⟩,⟨⟨Z698,Z4063,Z698,Z698⟩,Z1501,(R u37 Z2285 37),Z3352⟩,⟨⟨Z883,Z4142,Z883,Z883⟩,Z1598,(R (R Z2486 u111 111) u128 128),Z3706⟩⟩,⟨⟨⟨Z293,Z3908,Z293,Z293⟩,Z1103,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨(R u76 Z523 76),Z4007,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u28 Z1291 28),(R Z2141 u58 58),(R u60 (R Z3073 u58 58) 60)⟩,⟨⟨(R u71 Z745 71),Z4083,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1517,Z2340,Z3458⟩,⟨⟨Z909,(R Z4167 u63 63),Z909,Z909⟩,(R (R Z1658 u92 92) u128 128),(R Z2562 u58 58),Z3755⟩⟩⟩,⟨⟨⟨⟨Z35,Z3805,Z35,Z35⟩,Z964,Z1753,Z2621⟩,⟨⟨(R u7 Z341 7),Z3960,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1165 71),(R u101 Z1941 101),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z609,(R Z4030 u120 120),Z609,Z609⟩,(R (R Z1389 u92 92) u123 123),(R (R Z2221 u111 111) u123 123),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z798,Z4108,Z798,Z798⟩,Z1542,Z2370,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,Z1814,Z2653⟩,⟨⟨Z387,Z3978,Z387,Z387⟩,Z1198,Z2052,Z2881⟩,⟨⟨Z659,Z4048,Z659,Z659⟩,Z1468,Z2254,Z3321⟩,⟨⟨(R u65 Z849 65),Z4128,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1583,(R Z2408 u63 63),Z3654⟩⟩,⟨⟨⟨Z186,Z3879,Z186,Z186⟩,Z1083,Z1858,Z2683⟩,⟨⟨Z458,Z3994,Z458,Z458⟩,(R u57 Z1254 57),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨Z702,Z4067,Z702,Z702⟩,Z1505,Z2299,Z3384⟩,⟨⟨Z894,Z4147,Z894,Z894⟩,(R u28 Z1611 28),(R u57 Z2493 57),Z3712⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3916,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1123,(R u101 Z1895 101),Z2758⟩,⟨⟨Z531,Z4011,Z531,Z531⟩,Z1305,(R (R Z2166 u74 74) u122 122),(R u57 Z3123 57)⟩,⟨⟨Z761,Z4088,Z761,Z761⟩,Z1521,Z2344,Z3501⟩,⟨Z913,(R u37 (R u1 Z1678 1) 37),(R Z2567 u58 58),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3774,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z935,Z1712,(R Z2588 u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3923,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1132 7),(R u37 Z1910 37),Z2766⟩,⟨⟨(R u76 Z579 76),Z4018,(R u76 Z579 76),(R u76 Z579 76)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2191,(R Z3181 u58 58)⟩,⟨⟨Z774,(R Z4095 u120 120),Z774,Z774⟩,Z1531,Z2349,Z3534⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,Z997,Z1759,Z2639⟩,⟨⟨(R u71 Z361 71),Z3965,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1174 71),(R u101 (R u71 Z1988 71) 101),(R Z2830 u63 63)⟩,⟨⟨Z631,Z4036,Z631,Z631⟩,(R u28 Z1395 28),(R u60 Z2226 60),(R u60 Z3277 60)⟩,⟨⟨Z804,Z4114,Z804,Z804⟩,Z1548,Z2375,Z3618⟩⟩,⟨⟨⟨Z157,Z3862,Z157,Z157⟩,Z1025,Z1822,Z2659⟩,⟨⟨(R u1 Z401 1),Z3983,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1213,Z2064,(R u57 Z2919 57)⟩,⟨⟨Z677,Z4054,Z677,Z677⟩,Z1475,(R u76 Z2264 76),Z3328⟩,⟨⟨Z864,Z4133,Z864,Z864⟩,Z1589,Z2460,Z3665⟩⟩,⟨⟨⟨Z267,Z3900,Z267,Z267⟩,Z1094,Z1868,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z493,Z4000,Z493,Z493⟩,(R u121 Z1274 121),Z2119,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z720 7),Z4072,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1510,Z2329,Z3397⟩,⟨⟨Z902,(R Z4154 u120 120),Z902,Z902⟩,Z1635,(R u121 Z2516 121),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,Z1729,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z327 71),Z3928,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R u101 Z1934 101),Z2772⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u92 92),Z4022,(R (R u76 (R Z596 u74 74) 76) u92 92),(R (R u76 (R Z596 u74 74) 76) u92 92)⟩,(R u28 Z1347 28),Z2196,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z787,(R Z4101 u63 63),Z787,Z787⟩,Z1535,Z2361,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1003,Z1765,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z365 71),Z3969,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1184,Z2025,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R Z647 u69 69),Z4040,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u60 (R u28 Z1403 28) 60),Z2234,(R u60 Z3281 60)⟩,⟨⟨(R u1 Z823 1),Z4118,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1556,Z2379,Z3635⟩⟩,⟨⟨⟨Z179,Z3868,Z179,Z179⟩,Z1051,Z1842,Z2663⟩,⟨⟨(R u65 Z430 65),Z3987,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1225,(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨Z687,Z4058,Z687,Z687⟩,(R Z1498 u125 125),(R u37 Z2278 37),Z3339⟩,⟨⟨Z877,(R Z4139 u63 63),Z877,Z877⟩,Z1594,(R (R Z2482 u111 111) u128 128),Z3691⟩⟩,⟨⟨⟨Z289,Z3904,Z289,Z289⟩,Z1100,(R u37 Z1879 37),(R u37 Z2714 37)⟩,⟨⟨(R Z515 u12 12),Z4004,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u121 Z1280 121),Z2135,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z736 71),Z4077,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1514,Z2335,Z3424⟩,⟨⟨Z906,(R Z4161 u63 63),Z906,Z906⟩,(R (R Z1654 u92 92) u128 128),Z2541,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,Z952,Z1749,Z2616⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3936,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1158 71),(R u101 Z1938 101),Z2798⟩,⟨⟨Z600,Z4026,Z600,Z600⟩,Z1381,(R (R Z2217 u111 111) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u76 Z795 76),Z4105,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1539,Z2367,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1012,Z1791,Z2650⟩,⟨⟨(R u71 Z369 71),Z3973,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1195,Z2033,Z2866⟩,⟨⟨Z653,Z4044,Z653,Z653⟩,(R u28 (R Z1415 u12 12) 28),Z2250,Z3317⟩,⟨⟨(R u65 Z843 65),Z4123,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1580,Z2386,Z3647⟩⟩,⟨⟨⟨Z183,Z3876,Z183,Z183⟩,(R (R Z1075 u69 69) u117 117),Z1848,(R u60 Z2667 60)⟩,⟨⟨Z447,Z3991,Z447,Z447⟩,(R u57 Z1242 57),(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨⟨(R Z699 u74 74),(R Z4064 u63 63),(R Z699 u74 74),(R Z699 u74 74)⟩,Z1502,(R u37 Z2290 37),Z3357⟩,⟨⟨Z884,(R Z4143 u120 120),Z884,Z884⟩,Z1600,(R Z2487 u128 128),Z3707⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3909,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1108,(R u101 Z1889 101),Z2754⟩,⟨⟨(R u76 Z525 76),Z4008,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u28 Z1299 28),(R Z2143 u58 58),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z748 71),Z4085,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1518,Z2341,Z3469⟩,⟨Z910,(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,Z966,Z1754,Z2627⟩,⟨⟨(R u7 Z342 7),Z3961,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),(R u37 (R u7 Z1962 7) 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z618,Z4032,Z618,Z618⟩,(R (R Z1390 u92 92) u123 123),(R (R Z2222 u111 111) u123 123),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z800,Z4109,Z800,Z800⟩,Z1543,Z2371,Z3604⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1020 u92 92),Z1817,Z2654⟩,⟨⟨(R u1 Z389 1),(R Z3979 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1200,Z2055,Z2882⟩,⟨⟨Z663,(R Z4049 u63 63),Z663,Z663⟩,Z1469,(R u76 Z2256 76),Z3322⟩,⟨⟨(R u65 Z851 65),Z4129,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1584,Z2435,Z3656⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3881,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1087,Z1861,Z2689⟩,⟨⟨Z459,(R Z3995 u120 120),Z459,Z459⟩,(R u121 Z1265 121),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨(R Z703 u74 74),Z4068,(R Z703 u74 74),(R Z703 u74 74)⟩,Z1506,(R u101 Z2307 101),Z3385⟩,⟨⟨Z895,(R Z4149 u120 120),Z895,Z895⟩,(R u28 Z1619 28),(R u57 Z2497 57),Z3713⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3919,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1124,(R u101 Z1898 101),Z2760⟩,⟨⟨Z535,(R Z4013 u120 120),Z535,Z535⟩,(R Z1313 u58 58),(R (R Z2167 u74 74) u122 122),(R u57 Z3124 57)⟩,⟨⟨Z762,Z4089,Z762,Z762⟩,Z1527,Z2345,Z3505⟩,⟨Z916,(R u101 (R u65 Z1692 65) 101),Z2573,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R u65 Z19 65),(R u65 Z19 65)⟩,Z938,Z1724,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z319 71),Z3924,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),(R u37 Z1912 37),Z2768⟩,⟨⟨(R u76 Z581 76),Z4019,(R u76 Z581 76),(R u76 Z581 76)⟩,(R (R Z1339 u74 74) u122 122),Z2193,(R Z3183 u58 58)⟩,⟨⟨Z778,(R Z4096 u120 120),Z778,Z778⟩,Z1532,Z2356,Z3539⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,Z999,Z1760,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z362 71),Z3966,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1175 71),(R u101 (R u71 Z1997 71) 101),(R Z2832 u63 63)⟩,⟨⟨Z635,Z4037,Z635,Z635⟩,(R u60 (R u28 Z1398 28) 60),Z2228,Z3278⟩,⟨⟨Z808,Z4115,Z808,Z808⟩,Z1550,Z2376,Z3619⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3863,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1028,Z1829,Z2660⟩,⟨⟨(R u65 Z424 65),Z3984,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1219,(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨Z678,Z4055,Z678,Z678⟩,(R Z1495 u125 125),(R u76 Z2267 76),Z3331⟩,⟨⟨Z868,Z4134,Z868,Z868⟩,Z1590,Z2461,Z3668⟩⟩,⟨⟨⟨Z285,Z3901,Z285,Z285⟩,Z1095,Z1869,(R u37 Z2703 37)⟩,⟨⟨Z506,Z4001,Z506,Z506⟩,(R u121 Z1276 121),Z2124,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z723 7),Z4073,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1511,Z2330,Z3413⟩,⟨⟨Z903,Z4156,Z903,Z903⟩,Z1640,(R u121 Z2523 121),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,Z1732,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z328 71),(R Z3931 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),(R u101 Z1935 101),Z2773⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4023,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R u28 Z1349 28),Z2198,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u76 Z790 76),(R Z4102 u63 63),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1536,Z2362,Z3568⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3829,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1006,Z1773,Z2647⟩,⟨⟨(R u71 Z366 71),Z3970,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1186,Z2028,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R Z649 u69 69),Z4041,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u60 (R u28 Z1407 28) 60),(R u60 Z2235 60),(R u60 Z3282 60)⟩,⟨⟨(R u1 Z825 1),Z4120,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1559,Z2380,Z3642⟩⟩,⟨⟨⟨Z180,Z3873,Z180,Z180⟩,Z1054,Z1843,(R u60 Z2664 60)⟩,⟨⟨(R u65 Z431 65),Z3988,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1231 u120 120),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨Z688,Z4059,Z688,Z688⟩,(R Z1499 u125 125),(R u37 Z2281 37),Z3341⟩,⟨⟨Z880,Z4140,Z880,Z880⟩,Z1595,(R (R Z2484 u111 111) u128 128),Z3692⟩⟩,⟨⟨⟨Z290,Z3905,Z290,Z290⟩,Z1101,(R u37 Z1880 37),(R u37 Z2716 37)⟩,⟨⟨(R u76 Z520 76),Z4005,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1282,(R Z2138 u58 58),(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R u71 Z739 71),(R Z4078 u63 63),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1515,Z2336,Z3425⟩,⟨⟨Z907,(R Z4163 u120 120),Z907,Z907⟩,(R (R Z1655 u92 92) u128 128),Z2544,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3791,(R u65 Z33 65),(R u65 Z33 65)⟩,Z958,Z1750,Z2618⟩,⟨⟨Z334,(R Z3937 u63 63),Z334,Z334⟩,(R u71 Z1161 71),(R u101 Z1939 101),Z2799⟩,⟨⟨Z602,Z4027,Z602,Z602⟩,Z1384,(R (R Z2219 u111 111) u123 123),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u76 Z796 76),Z4106,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1540,Z2368,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1017 u92 92),Z1799,Z2651⟩,⟨⟨(R u71 Z370 71),Z3974,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1196,Z2034,Z2867⟩,⟨⟨Z654,Z4045,Z654,Z654⟩,Z1447,Z2251,Z3318⟩,⟨⟨(R u65 Z845 65),(R Z4124 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1581,Z2389,Z3651⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3877,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1076,Z1854,Z2676⟩,⟨⟨Z450,Z3992,Z450,Z450⟩,(R u57 Z1248 57),(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨⟨(R Z700 u74 74),Z4065,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1503,(R u37 Z2291 37),Z3359⟩,⟨⟨Z891,Z4145,Z891,Z891⟩,Z1603,Z2488,Z3708⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3910,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1112,(R u101 Z1890 101),Z2755⟩,⟨⟨(R u76 Z526 76),Z4009,(R u76 Z526 76),(R u76 Z526 76)⟩,(R u28 Z1300 28),Z2145,(R u57 Z3111 57)⟩,⟨⟨(R Z754 u111 111),Z4086,(R Z754 u111 111),(R Z754 u111 111)⟩,Z1519,Z2342,Z3475⟩,⟨Z911,(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,Z1755,Z2630⟩,⟨⟨(R u7 Z343 7),Z3962,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1169 71),(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨Z626,(R Z4033 u63 63),Z626,Z626⟩,(R (R Z1391 u92 92) u123 123),Z2223,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u76 Z801 76),(R Z4110 u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,Z1544,Z2372,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1021 u92 92),Z1818,(R u60 Z2655 60)⟩,⟨⟨(R u1 Z392 1),Z3980,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1203,(R Z2058 u120 120),Z2883⟩,⟨⟨Z670,Z4050,Z670,Z670⟩,Z1470,(R u76 Z2258 76),Z3323⟩,⟨⟨(R u65 Z853 65),(R Z4130 u63 63),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1585,Z2444,Z3658⟩⟩,⟨⟨⟨Z190,Z3897,Z190,Z190⟩,Z1088,Z1865,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,(R u121 Z1268 121),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨(R Z704 u74 74),Z4069,(R Z704 u74 74),(R Z704 u74 74)⟩,Z1507,(R u101 Z2311 101),Z3386⟩,⟨⟨Z897,Z4151,Z897,Z897⟩,(R u28 Z1624 28),(R u57 Z2499 57),Z3715⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3920,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1125,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z2762⟩,⟨⟨Z538,Z4015,Z538,Z538⟩,Z1319,(R (R Z2168 u74 74) u122 122),Z3158⟩,⟨⟨Z768,Z4090,Z768,Z768⟩,Z1528,Z2346,Z3506⟩,⟨Z917,(R u101 (R u65 Z1698 65) 101),Z2577,Z3761⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
