import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2369359 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 14698569883) (lf 1695879)) (node (lf 14027202705) (lf 106115288604825) (lf 195719848296484) (lf 15436447788)) (node (lf 120407194837147) (lf 117111747322053) (lf 132507192058031) (lf 15301640271)) (node (lf 95119098552483) (lf 1827023) (lf 3473689) (lf 95119098552483))) (node (node (lf 11074183301) (lf 91882494649641645491191824) (lf 139103053766813) (lf 105563317338136)) (node (lf 99516339626131) (lf 68723570860085) (lf 132506789404901) (lf 105565599039546)) (node (lf 990879889489035404) (lf 127008023060679) (lf 2056403) (lf 15302574180)) (node (lf 8412526037914533249156) (lf 14430150867) (lf 3359035) (lf 8412526037914533249156))) (node (node (lf 92919001391241) (lf 8855234388183685070992) (lf 9298167940976408625308) (lf 10469531676)) (node (lf 7822230220957683957892) (lf 106115691405487) (lf 15772442795) (lf 14362869824)) (node (lf 87046201075363972919820304) (lf 8560226109437932765320) (lf 16980590812) (lf 2080998)) (node (lf 128105521160357) (lf 972894631594852500) (lf 3318163) (lf 128105521160357))) (node (node (lf 9961593105864873607174) (lf 12819161239) (lf 123709622460577) (lf 14362673192)) (node (lf 101715094462613) (lf 106115288670369) (lf 139104396091597) (lf 16107724912)) (node (lf 7084274890716363292816) (lf 1053962173398220994) (lf 8389402689) (lf 7084274890716363292816)) (node (lf 129205167022243) (lf 123709622509769) (lf 3441021) (lf 129205167022243)))) (node (node (node (lf 1597573) (lf 12819226795) (lf 68725718605909) (lf 15033171975)) (node (lf 14161240211) (lf 1414164371881811994) (lf 1062977070778040516) (lf 102266661453876)) (node (lf 837756402579759250) (lf 117111478853765) (lf 140203773452463) (lf 16107823216)) (node (lf 125905692565667) (lf 123709085556937) (lf 3178785) (lf 125905692565667))) (node (node (lf 581639) (lf 132503030849705) (lf 139103322218701) (lf 13892780056)) (node (lf 99516339658901) (lf 35738221977645) (lf 132506789404841) (lf 14362820666)) (node (lf 12819112095) (lf 1646665) (lf 16980599019) (lf 2080982)) (node (lf 127004935774371) (lf 14430134419) (lf 3227975) (lf 127004935774371))) (node (node (lf 7379382255801213173892) (lf 169328817643540) (lf 123710025162911) (lf 14362574876)) (node (lf 14429659287) (lf 12953575583) (lf 68727060930661) (lf 131954281152576)) (node (lf 123705863954585) (lf 647245) (lf 140204578693311) (lf 123705863954585)) (node (lf 8560118005452542083208) (lf 122610110881991) (lf 3424613) (lf 8560118005452542083208))) (node (node (lf 1302663) (lf 12349390998) (lf 1013431976446263456) (lf 138549740404776)) (node (lf 101715094446217) (lf 106115624206496) (lf 139104127590573) (lf 116561655005256)) (node (lf 11208532131) (lf 15906513101) (lf 3195139) (lf 11208532131)) (node (lf 1053944579064422562) (lf 123709622493337) (lf 10201653272) (lf 1053944579064422562)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 68725718556749) (lf 16107233392)) (node (lf 29139004497941) (lf 137451705688218) (lf 1062977070777794724) (lf 13893009460)) (node (lf 85837127663781805736280084) (lf 125908377182341) (lf 13577312605488510795824) (lf 2080975)) (node (lf 99517145063557) (lf 123709085556881) (lf 3522857) (lf 99517145063557))) (node (node (lf 1630343) (lf 132503030833321) (lf 121510330736797) (lf 125354526933016)) (node (lf 117110136316053) (lf 68723839311917) (lf 132506789159081) (lf 138550948364346)) (node (lf 14966579355) (lf 1477224663142137864) (lf 17114816731) (lf 138553498501216)) (node (lf 15503581351) (lf 186923151433796) (lf 3539273) (lf 15503581351))) (node (node (lf 95117487743109) (lf 101716973625493) (lf 140202699579551) (lf 138548935098396)) (node (lf 7895918115861830975622) (lf 12819325103) (lf 139104396091627) (lf 1597519)) (node (lf 123705863938201) (lf 1695949) (lf 140204511576254) (lf 123705863938201)) (node (lf 32438747504683) (lf 999917878962176198) (lf 3457393) (lf 32438747504683))) (node (node (lf 3288604689) (lf 12416622761) (lf 15369789603) (lf 105564659515436)) (node (lf 7969822186296669536392) (lf 1614019) (lf 8855504637150434525356) (lf 131954818023496)) (node (lf 15235113123) (lf 13758931085) (lf 3482023) (lf 15235113123)) (node (lf 97318390292645) (lf 1008925627905540248) (lf 11543830572) (lf 97318390292645)))) (node (node (node (lf 11074084997) (lf 26941055115281) (lf 139103322218715) (lf 85772107743256)) (node (lf 46732801187861) (lf 35738222026781) (lf 1071984270166999206) (lf 15436513332)) (node (lf 720662262378037388) (lf 8412670170696942895236) (lf 1085498367919390896) (lf 131955623329876)) (node (lf 125906229502117) (lf 132505178546321) (lf 3424565) (lf 125906229502117))) (node (node (lf 84122371432581) (lf 106114751733905) (lf 8265136760400524181660) (lf 17046896664)) (node (lf 117110136283269) (lf 68723570810909) (lf 16846266603) (lf 109964048269376)) (node (lf 1318945) (lf 128106595147913) (lf 2072701) (lf 138553766936676)) (node (lf 1333091880732508196) (lf 1531274456545656852) (lf 3391829) (lf 1333091880732508196))) (node (node (lf 112711552966797) (lf 12148048020) (lf 6510321745) (lf 13087604776)) (node (lf 1261025489527685128) (lf 17114325151) (lf 139104127639725) (lf 15033172035)) (node (lf 106113677861009) (lf 1794255) (lf 1024097) (lf 106113677861009)) (node (lf 102815948431523) (lf 999917328870719638) (lf 3187075) (lf 102815948431523))) (node (node (lf 11879456905) (lf 12416524441) (lf 1876069) (lf 116559775957036)) (node (lf 32437539397651) (lf 1613893) (lf 132507192090855) (lf 14228774996)) (node (lf 29140078370853) (lf 663631) (lf 3211535) (lf 29140078370853)) (node (lf 1062946280693907596) (lf 14832853147) (lf 12886007872) (lf 1062946280693907596))))) (node (node (node (node (lf 1106053) (lf 12819243183) (lf 16846119067) (lf 14228185172)) (node (lf 7674638256168252833928) (lf 864792845361676440) (lf 1603340847750348836) (lf 131952938975276)) (node (lf 102814874558611) (lf 125907840344261) (lf 140203907735727) (lf 15302516836)) (node (lf 99517145063587) (lf 1958095) (lf 3490073) (lf 99517145063587))) (node (node (lf 13221666949) (lf 106114751783085) (lf 123709890928845) (lf 13087473688)) (node (lf 117108525670547) (lf 33539064438813) (lf 128108608659657) (lf 13087752250)) (node (lf 2214846487) (lf 7896134315035445444742) (lf 1859795) (lf 1884374)) (node (lf 8412526040113556504708) (lf 14698586323) (lf 3408193) (lf 8412526040113556504708))) (node (node (lf 110511187435657) (lf 1482805) (lf 123710025195735) (lf 13087506460)) (node (lf 1237015) (lf 106115691405471) (lf 9224444023324234498218) (lf 123158187999296)) (node (lf 106113677910173) (lf 8560262138234951729288) (lf 139105000063196) (lf 138554572243056)) (node (lf 6789194545579406164104) (lf 990909030104334484) (lf 3514795) (lf 6789194545579406164104))) (node (node (lf 1187975) (lf 104465954029718) (lf 1013431976714764496) (lf 123156577386536)) (node (lf 101715631349911) (lf 869299194036617376) (lf 139104396091565) (lf 16913031292)) (node (lf 8264866511433774596240) (lf 1679437) (lf 925793) (lf 8264866511433774596240)) (node (lf 837765199746654370) (lf 123709622509721) (lf 3473789) (lf 837765199746654370)))) (node (node (node (lf 1204359) (lf 16040452267) (lf 68725987057749) (lf 15033491552)) (node (lf 945840594210685075) (lf 138001528610971) (lf 1062977070778040484) (lf 105565196386356)) (node (lf 981871590655615122) (lf 125907571875973) (lf 8855513644349823500462) (lf 16912449615)) (node (lf 125906229436579) (lf 132505178579145) (lf 3408169) (lf 125906229436579))) (node (node (lf 1122439) (lf 132504104607919) (lf 123709890863261) (lf 116558433779736)) (node (lf 117108525703317) (lf 35738221977629) (lf 128108608430249) (lf 123157785346106)) (node (lf 14966595743) (lf 1477224663142154308) (lf 16980599003) (lf 125359358771296)) (node (lf 11745435815) (lf 14698569875) (lf 3408201) (lf 11745435815))) (node (node (lf 7379454313395251101828) (lf 169328347742228) (lf 140202833862815) (lf 123155772080156)) (node (lf 10671546515) (lf 17114341567) (lf 62129722662957) (lf 138551351017536)) (node (lf 123708011454623) (lf 745551) (lf 140203773386943) (lf 123708011454623)) (node (lf 8560118009301034123400) (lf 122610110881943) (lf 3457381) (lf 8560118009301034123400))) (node (node (lf 1433735) (lf 104465954029718) (lf 1013430876934635680) (lf 17047027752)) (node (lf 6789122479188201341064) (lf 869299194036617376) (lf 130307497500845) (lf 14362935368)) (node (lf 11476967587) (lf 14027432077) (lf 3227907) (lf 11476967587)) (node (lf 1417261) (lf 123709622395033) (lf 10469212167) (lf 1417261)))) (node (node (node (lf 1597603) (lf 1450033) (lf 51132995575837) (lf 16912539772)) (node (lf 46731190542357) (lf 137451504222362) (lf 131407277777063) (lf 14362771508)) (node (lf 85837127663781805736230924) (lf 8412670172896167502018) (lf 132507192074417) (lf 14363033684)) (node (lf 125906229469349) (lf 132505178579089) (lf 3522861) (lf 125906229469349))) (node (node (lf 1122313) (lf 106114751766673) (lf 139103053717661) (lf 15436283928)) (node (lf 99516339626117) (lf 68723839311901) (lf 1080992019110461608) (lf 17047175226)) (node (lf 12819095703) (lf 114912455614661) (lf 17114816699) (lf 17047486560)) (node (lf 8486285992611741450374) (lf 1531274456545656852) (lf 3195211) (lf 8486285992611741450374))) (node (node (lf 95118293082253) (lf 12349513892) (lf 8265145767599913156766) (lf 17046929436)) (node (lf 1253401) (lf 12819325087) (lf 132507057873069) (lf 14228676692)) (node (lf 106113677893777) (lf 1679555) (lf 140203706269886) (lf 106113677893777)) (node (lf 32438613270563) (lf 999917878962176150) (lf 3482023) (lf 32438613270563))) (node (node (lf 10805715085) (lf 12416622745) (lf 15772475619) (lf 13087637548)) (node (lf 7969822190145161576584) (lf 1630403) (lf 9298226494919463764140) (lf 138551887888456)) (node (lf 1017906985415508131) (lf 15906611405) (lf 3514795) (lf 1017906985415508131)) (node (lf 130303739125925) (lf 14967087323) (lf 12080701492) (lf 130303739125925)))) (node (node (node (lf 13221568645) (lf 62125695672361) (lf 123709890977949) (lf 92369177608216)) (node (lf 86321931657363) (lf 68723839311931) (lf 1044962122311188646) (lf 131953475846196)) (node (lf 990879889489084564) (lf 8412670172895966150788) (lf 1085498367650955440) (lf 138552693194836)) (node (lf 125906229436549) (lf 132506252353681) (lf 3473717) (lf 125906229436549))) (node (node (lf 92918464454789) (lf 132504104607913) (lf 9298167940976811344028) (lf 94568469331996)) (node (lf 6641530511650192507012) (lf 68723570745373) (lf 16040943843) (lf 12885549120)) (node (lf 35736342732825) (lf 128107668906181) (lf 1711436585126035516) (lf 17047519332)) (node (lf 1333088032240467976) (lf 121510330785941) (lf 3473749) (lf 1333088032240467976))) (node (node (lf 647185) (lf 101167217803412) (lf 123710025212121) (lf 11274936360)) (node (lf 1261025489527668744) (lf 9371810785588751483038) (lf 139104396091621) (lf 15033983072)) (node (lf 123705863905425) (lf 1794243) (lf 1024065) (lf 123705863905425)) (node (lf 129204227498147) (lf 123709622509781) (lf 3219847) (lf 129204227498147))) (node (node (lf 14026940553) (lf 106115288703145) (lf 195720318328900) (lf 14362705964)) (node (lf 50031738724379) (lf 55531042054213) (lf 140203907735787) (lf 1753167)) (node (lf 55528357437477) (lf 647239) (lf 3293455) (lf 55528357437477)) (node (lf 1062944631225090188) (lf 14967070931) (lf 1597575) (lf 1062944631225090188))))) (node (node (node (node (lf 1204357) (lf 16040468655) (lf 9224371956933029675162) (lf 1753095)) (node (lf 10134659219) (lf 1531963) (lf 125909316706469) (lf 138550008840236)) (node (lf 120407060603027) (lf 112713432342661) (lf 140203773485287) (lf 1884367)) (node (lf 125905424130211) (lf 1712209) (lf 3522841) (lf 125905424130211))) (node (node (lf 13221798021) (lf 132503030849709) (lf 139103322218709) (lf 109961363914776)) (node (lf 117110136283283) (lf 68723570860077) (lf 128108608659625) (lf 13893058618)) (node (lf 10805829787) (lf 8486430125394151096454) (lf 16779067602) (lf 16107880560)) (node (lf 1368103) (lf 14295916691) (lf 3440961) (lf 1368103))) (node (node (lf 110512261177481) (lf 1387141674136010772) (lf 140202833862875) (lf 10469629980)) (node (lf 10268893331) (lf 140200686117051) (lf 1941613) (lf 125357211287616)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 16980476124) (lf 17047617648)) (node (lf 8560118009301034123428) (lf 990910679573102740) (lf 3375461) (lf 8560118009301034123428))) (node (node (lf 1302673) (lf 12752191654) (lf 1013431976714764448) (lf 15436415016)) (node (lf 101715631349909) (lf 106115624272048) (lf 132507057627309) (lf 2080963)) (node (lf 8265006124671624741008) (lf 14027432133) (lf 925761) (lf 8265006124671624741008)) (node (lf 1053937981860438178) (lf 119311441666201) (lf 3539325) (lf 1053937981860438178)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 53332555767837) (lf 15301927012)) (node (lf 1220629) (lf 104466155389082) (lf 1044961022799544484) (lf 13087703092)) (node (lf 981886983952621714) (lf 125908377247941) (lf 9372026984762365821102) (lf 16913129596)) (node (lf 99517413531813) (lf 114912724066449) (lf 3424553) (lf 99517413531813))) (node (node (lf 1237127) (lf 106114751766697) (lf 139103322218653) (lf 14362542104)) (node (lf 99516071190661) (lf 68723839311925) (lf 132506789388489) (lf 15436562490)) (node (lf 10671579287) (lf 1477220814650114056) (lf 16980598971) (lf 15436873824)) (node (lf 15503532199) (lf 8043744303020015894674) (lf 3457353) (lf 15503532199))) (node (node (lf 24740957921293) (lf 1387141674136010772) (lf 140202699612375) (lf 15436316700)) (node (lf 14429642899) (lf 140200686117039) (lf 68726792429613) (lf 17047224384)) (node (lf 88521223381137) (lf 876623) (lf 140204511707358) (lf 88521223381137)) (node (lf 8560118009301034107016) (lf 119311441649815) (lf 3506533) (lf 8560118009301034107016))) (node (node (lf 1433759) (lf 12752044182) (lf 15504023779) (lf 98967589650476)) (node (lf 7969714099905612644488) (lf 106115221553312) (lf 139104127393965) (lf 123158724870216)) (node (lf 15235063971) (lf 14832738501) (lf 3416479) (lf 15235063971)) (node (lf 90673421238059478307651620) (lf 1008925627905638600) (lf 10470088732) (lf 90673421238059478307651620)))) (node (node (node (lf 873787397950718084) (lf 26941189365801) (lf 68725718556701) (lf 2080775)) (node (lf 46730922074117) (lf 35738222026805) (lf 131407143526599) (lf 123157382692916)) (node (lf 88521223397525) (lf 7822338331541218279556) (lf 1085498367919587536) (lf 123159530176596)) (node (lf 125905424130181) (lf 132506252353737) (lf 3309873) (lf 125905424130181))) (node (node (lf 22541666230281) (lf 132504104607917) (lf 139103053652125) (lf 131951596797976)) (node (lf 117108525670533) (lf 33538661785629) (lf 1080992018976014504) (lf 12885450816)) (node (lf 14966579351) (lf 119310502125765) (lf 16846250171) (lf 15436906596)) (node (lf 1384489) (lf 186923151433748) (lf 3244363) (lf 1384489))) (node (node (lf 112710479126669) (lf 12349513876) (lf 9371954918371161129118) (lf 98967321215016)) (node (lf 1261025489527685140) (lf 17114325179) (lf 139104127639781) (lf 1753155)) (node (lf 123705863938193) (lf 1794253) (lf 1148555359906676926) (lf 123705863938193)) (node (lf 58827831877675) (lf 972895731106496662) (lf 3252619) (lf 58827831877675))) (node (node (lf 14026940557) (lf 12953526441) (lf 15504007331) (lf 11543371820)) (node (lf 7969822190145161560200) (lf 1728707) (lf 9298240007367613317292) (lf 17047289928)) (node (lf 1351717) (lf 14832738445) (lf 3547567) (lf 1351717)) (node (lf 792728653582860428) (lf 14832853203) (lf 12483354682) (lf 792728653582860428)))) (node (node (node (lf 11074117765) (lf 62126769446957) (lf 139103053766869) (lf 94568200896536)) (node (lf 99516071190675) (lf 33539064504365) (lf 1071984270166769830) (lf 138550545711156)) (node (lf 990879889489084556) (lf 1630279) (lf 1085497268139327664) (lf 17047388244)) (node (lf 6641602578041397330052) (lf 8265082710607389065360) (lf 3506485) (lf 6641602578041397330052))) (node (node (lf 110510650499205) (lf 132503030800529) (lf 9298167940976811278492) (lf 102265050841116)) (node (lf 7822122132367603810436) (lf 1564735) (lf 16846282987) (lf 13893107776)) (node (lf 53328528777241) (lf 8560262142083443769540) (lf 139105000063196) (lf 16108011632)) (node (lf 1333091880732491784) (lf 990910679573217476) (lf 3490133) (lf 1333091880732491784))) (node (node (lf 647199) (lf 12819308711) (lf 123710025212113) (lf 13892911144)) (node (lf 88520954929301) (lf 1581121) (lf 132507057823949) (lf 15302418532)) (node (lf 123708011454617) (lf 1925315) (lf 8389533793) (lf 123708011454617)) (node (lf 129205167038635) (lf 119311441764553) (lf 3375485) (lf 129205167038635))) (node (node (lf 11879587985) (lf 106115288703129) (lf 195720318328868) (lf 123156845821996)) (node (lf 87421711769747) (lf 55531042086981) (lf 132507192090799) (lf 1753295)) (node (lf 55528894308389) (lf 1712335) (lf 3408153) (lf 55528894308389)) (node (lf 1062946280693858444) (lf 16846151899) (lf 13422878792) (lf 1062946280693858444))))) (node (node (node (node (lf 1335429) (lf 11745452199) (lf 1810525) (lf 1753223)) (node (lf 10403111059) (lf 1414164371881812010) (lf 130307497435301) (lf 17047060524)) (node (lf 120409073885339) (lf 125908377215173) (lf 140203773485231) (lf 16107044943)) (node (lf 99517413499043) (lf 101553901350691461298487312) (lf 3522845) (lf 99517413499043))) (node (node (lf 7231862348606289805445) (lf 106114751783081) (lf 123709890928797) (lf 10201194520)) (node (lf 86321931657349) (lf 68723570860061) (lf 132506789404873) (lf 116560715481146)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 17114833147) (lf 16913186940)) (node (lf 11342766243) (lf 14698602707) (lf 3547567) (lf 11342766243))) (node (node (lf 6198790635083801870468) (lf 169328817643556) (lf 140202833862871) (lf 13892812828)) (node (lf 10671562903) (lf 12953575599) (lf 68726792478821) (lf 15436611648)) (node (lf 106113677910169) (lf 8560262142083443753096) (lf 140204578824415) (lf 17047715964)) (node (lf 8560081976655523119240) (lf 119311441748167) (lf 3391845) (lf 8560081976655523119240))) (node (node (lf 1433745) (lf 12752191638) (lf 1013431976714698912) (lf 131952670539816)) (node (lf 119307817394325) (lf 106115624272032) (lf 139104127590605) (lf 13422420040)) (node (lf 1335331) (lf 14832771277) (lf 794689) (lf 1335331)) (node (lf 1053944579064430763) (lf 123709622493385) (lf 3383707) (lf 1053944579064430763)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 68725987057693) (lf 1884295)) (node (lf 46730922074131) (lf 137451705688234) (lf 1062975421309026468) (lf 12080242740)) (node (lf 1286173) (lf 117111747289221) (lf 1974385) (lf 2080847)) (node (lf 95119098552453) (lf 132506252353741) (lf 3457321) (lf 95119098552453))) (node (node (lf 1368199) (lf 97318390276241) (lf 139103053717709) (lf 123155503644696)) (node (lf 117108257235077) (lf 35738221912093) (lf 128108474212521) (lf 131953878499386)) (node (lf 12819095707) (lf 1477224663142154248) (lf 17114816747) (lf 131956428636256)) (node (lf 15503515811) (lf 1744981) (lf 3490121) (lf 15503515811))) (node (node (lf 24740957888517) (lf 1387141674136010772) (lf 140202699612319) (lf 131951865233436)) (node (lf 14429708439) (lf 140200686117023) (lf 132507057873125) (lf 13423370312)) (node (lf 106113677893785) (lf 12175328519692063703106) (lf 140204511707326) (lf 106113677893785)) (node (lf 1400875) (lf 122609976533143) (lf 3539301) (lf 1400875))) (node (node (lf 927837191354318982) (lf 12953526453) (lf 15772459235) (lf 102266124582956)) (node (lf 7969822190145161576596) (lf 581699) (lf 9298240007368016167084) (lf 15436677192)) (node (lf 11476983971) (lf 15906480325) (lf 3449251) (lf 11476983971)) (node (lf 90673421238059478307602444) (lf 977398781112287384) (lf 11275395112) (lf 90673421238059478307602444)))) (node (node (node (lf 10000343173) (lf 35737416605737) (lf 123709890978005) (lf 2080903)) (node (lf 46732801155093) (lf 35738222026797) (lf 1071984270166999238) (lf 125356405981236)) (node (lf 121506840682651) (lf 8412634141899923931268) (lf 1085498367919587504) (lf 15436775508)) (node (lf 99517413499013) (lf 123709085524113) (lf 3391797) (lf 99517413499013))) (node (node (lf 40134926082057) (lf 132503030833297) (lf 9298167940976811344076) (lf 138548666662936)) (node (lf 117110136348821) (lf 68723570810925) (lf 16040960235) (lf 13087801408)) (node (lf 14966841503) (lf 128107132035271) (lf 16846119099) (lf 131956697071716)) (node (lf 10920688686960707141640) (lf 186922681532436) (lf 3244369) (lf 10920688686960707141640))) (node (node (lf 95118293049477) (lf 101167217803412) (lf 1843297) (lf 105564391079976)) (node (lf 1261021641035644936) (lf 17114325167) (lf 130307900350637) (lf 1753283)) (node (lf 123708011454621) (lf 1925325) (lf 1024113) (lf 123708011454621)) (node (lf 102816082665643) (lf 999917878962077846) (lf 3449251) (lf 102816082665643))) (node (node (lf 10805715081) (lf 12953526425) (lf 15772442787) (lf 13892943916)) (node (lf 32437673631771) (lf 1859779) (lf 1957999) (lf 14227767375)) (node (lf 55528088969251) (lf 8707854109071898083468) (lf 3162383) (lf 55528088969251)) (node (lf 1062946280693907620) (lf 16846135515) (lf 12885426183) (lf 1062946280693907620)))) (node (node (node (lf 13221601413) (lf 62126769446953) (lf 121510733455517) (lf 102264782405656)) (node (lf 117108257235091) (lf 33539064504349) (lf 1071983720075411622) (lf 17047126068)) (node (lf 990878240020267148) (lf 1468216364241534982) (lf 2056419) (lf 15034138720)) (node (lf 8412490009117514285188) (lf 8855378520966094717072) (lf 3522869) (lf 8412490009117514285188))) (node (node (lf 110512261111941) (lf 132504104607889) (lf 9298154428528259072156) (lf 105563585773596)) (node (lf 7822230218758660702340) (lf 12953575611) (lf 16040943787) (lf 116561118134336)) (node (lf 53330676293657) (lf 7969930299079227113608) (lf 16980590828) (lf 16913318012)) (node (lf 128104447402149) (lf 990910679573217428) (lf 3539285) (lf 128104447402149))) (node (node (lf 647215) (lf 12819308695) (lf 123710025212065) (lf 116559507521576)) (node (lf 84122774184073) (lf 11806208975238779502624) (lf 132507057823917) (lf 1884355)) (node (lf 123708011454609) (lf 1925339) (lf 8389533761) (lf 123708011454609)) (node (lf 102816082649251) (lf 119311441764505) (lf 3416479) (lf 102816082649251))) (node (node (lf 14027071633) (lf 101716973658265) (lf 1603340847750348836) (lf 125355869110316)) (node (lf 102815008792731) (lf 55531042021381) (lf 140203907735783) (lf 15033172047)) (node (lf 55528894341157) (lf 1695943) (lf 3424537) (lf 55528894341157)) (node (lf 3288719399) (lf 14967070875) (lf 1105999) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd823a4c3070779 0x523a5c421086a 0xbec1d8435d86ba 0x12a40d681ca8e9b) (w 0x60c0c880148e9f 0x1d4e0ab82e88ea3 0x1d560aa814500dd 0x1d5e297853106c1)) (q (w 0x146a3acc5df0b2d 0x10fa3adc39b047a 0x109429e475d86be 0x15ac2ea85b48ebf) (w 0xd822b5c001069e 0x16e22dac4190852 0x10bc1b047618bbe 0x174c2e54763883a))) (q (q (w 0x11f43b3c59b0ecb 0x15a42ed85788ed3 0x3e407b800100c2 0x60898111009e) (w 0x13e002800f033d 0x7a207bc39b08cd 0x4460fe81f902d6 0x122a089c5730b79)) (q (w 0x119a2b4c4df0332 0x57c037476b8836 0x8d4174476d8296 0x1dc60bc82468edf) (w 0x9623b9c05303f9 0x3fc1484775816e 0x1de60ad806e8eef 0x15f23bdc1130b39)))) (q (q (q (w 0x1dfe2cb877d8bbe 0xe841e8478181ae 0x1e162ba859e8f07 0x1e1e215841b06c1) (w 0x1e260c5819b0029 0x1e2e23684a50931 0xf523c6c0a504a9 0x10941df478f8742)) (q (w 0x1e4e293853e8f23 0xefa3cac4330a81 0xd7c21e4797884e 0x15e42ed85b286bf) (w 0x42a1a7c061069e 0x8ec28d45798262 0x1a8c2fa80148b67 0x17262eb85c88bb7))) (q (q (w 0x11aa3ccc3a50115 0x1be4037479b872a 0x1b4c00a479d8c06 0x1e7e274853e8da7) (w 0x1e86338823b0d05 0x1e8411682310d91 0x1e8604e82548463 0x1e221dcc40d0771)) (q (w 0x1e261298255013a 0x14fc2a285290ec5 0x1e96271853e8f47 0x171a3d3c18304a5) (w 0x89c03745df8bbe 0x161e2ba85868f53 0x72a3d5c5710b35 0x1ba3d6c2270356))))) (q (q (q (q (w 0x1ec610187af8252 0x16ea3d9c2c704d5 0x1ba3dac5cb0ba6 0x1d9c24042c38586) (w 0x153a3dcc24b0f6f 0x174c2f147bb8596 0x1ef619083d48bc7 0x14f23dfc4ff0a9d)) (q (w 0x6b40e447c18a4e 0xdbc1b6853c8f87 0x1f1e16c82668f8b 0x9623e4c18704a5) (w 0x11b424447cb830e 0x1f3e104806e8f9b 0x1f4615482ad0d09 0x1ba3e9c2ad0c6d))) (q (q (w 0xafc13347d58356 0xb34167806e8faf 0xaa414a866e8fb3 0x1f762b2872e8fb7) (w 0x14ac1b047df8ace 0x11aa3f1c5290fc3 0x4a43e747e58712 0x19c23e7c2910526)) (q (w 0xb0416147e78fae 0x14b429987468583 0x10cc1d083be8587 0x76414947e98156) (w 0x1fb629083d28fd7 0x1b223f7c4470aa1 0x15423f8c6c509b6 0xa5c35847f38a4e)))) (q (q (q (w 0x1fde22585508feb 0xf623fcc2d1051d 0xc1c24447fb8642 0x1fe60eb87f88ffb) (w 0x1ffe07f82d30521 0x91a400c7f900de 0x9223b3c4810ece 0x148c24d4803812e)) (q (w 0x1f82402c3210f7a 0x15142a084d109c2 0x844105828e8fc3 0xc8a403c4b70a1a) (w 0x91a404c3270956 0x3243de480b852a 0x1f4102806e901b 0x194416587f2901f))) (q (q (w 0x111c2b285570c7e 0x1ba3f9c6530c92 0x8ac03748118732 0x156c31f422b847e) (w 0x154c29382cb0ca2 0x111c32784ff0a9a 0x192432686530fe6 0x1efe29387be8fe7)) (q (w 0x1944409c64f0596 0x159c2ac85630c7e 0x194c32687f30c96 0x205627f87ba8fe7) (w 0x122240bc51f0a9d 0x1ba40cc4cf08de 0x57423542298452 0x2076222854c9037)))))) (q (q (q (q (q (w 0xcf240fc0c700dd 0x1e0c18383bd08ba 0xe9c1e848218742 0x134428a48238886) (w 0x209e2258552904b 0x13fc28d822b059e 0x654188848c9053 0xc1c251848c9057)) (q (w 0x1f4037482d88da 0x6540e4482f8256 0x8e414082ea9063 0xdb43f1483382b2) (w 0x126a41ac7e10a7e 0x20de23683210946 0x151429f85290b69 0x158c25087449073))) (q (q (w 0x20e41b687330912 0x11b438886e50a8a 0x324134483b89ce 0x1de60a48778907b) (w 0x12341b7801b0629 0x20ac0ca81c90916 0x20fe0ee81fa9057 0x1cca420c29d0ee1)) (q (w 0x21161f188438ab2 0x16642b785e10a75 0x80c03c806e8adf 0x211e3a881c9038a) (w 0x7a22c1c5c30b05 0xef2424c20702de 0x212e290830107ba 0x7f2426c26f0d99)))) (q (q (q (w 0xc34247484f80b2 0x69e0d3826490a3 0x1512429c80d0e81 0x194c343874b09da) (w 0x1c44372829f053a 0x5741f587e490ab 0x6b441e48578b6a 0x1f94417846290b3)) (q (w 0xdb41dc873307c2 0xee6388861705f2 0xcc399813d01b5 0xee419e834107c2) (w 0x1434270838b0a3a 0x147c24d8497041e 0x1b9438887e30a52 0x15121dcc3210a4e))) (q (q (w 0x216e23e8407098a 0x1cec335817d076a 0x15f41dc84a30956 0x15c42e585970ada) (w 0x16742b985bd0b36 0xa7c04c87290492 0xee629685270d66 0x18e4429c3e510a5)) (q (w 0x149c39485210772 0xbec41d873a8773 0x1d041dc86f5076e 0x9242ce85730b7a) (w 0x1f8c329829f0132 0x14b435986e50e22 0x202a1dcc5270d3e 0x25c1db45738f6e))))) (q (q (q (q (w 0x20ee2b287448b7b 0x151242ec1750495 0x1da4123485f8e96 0x1cec343817f10c3) (w 0x151426284e709da 0x1acc3f1852910aa 0x149c37287110a5a 0x1c4429483b90e96)) (q (w 0xee6293869f0dca 0x4f442ac03701b5 0x2196064826690c7 0x3521d9c2fb0765) (w 0xbec2414867827e 0x21ae06483d490d3 0x120c436c5df0b15 0x1a1c10e817b037a))) (q (q (w 0x131427084ed0e8a 0x120e3be85b8843b 0x101c09f83b301b6 0x1b9441c85450e66) (w 0x172c240486f8e22 0x21c61db85bb0ae2 0x2132439c08d02ea 0x213641c87330ace)) (q (w 0x149c38886e504a6 0x138443983b910eb 0x1b9438887e3096a 0x1b32439c52708f2) (w 0x21d413d84e11076 0x1b9438887e304a6 0x21d643985270772 0x1d440df808504d1)))) (q (q (q (w 0x1b94439887504a2 0x21ce29383b90c2e 0x213638886e51099 0x9640e084b509c2) (w 0x1b9438887e304aa 0x21cc29384790772 0x1d020e0c2fb0652 0x1d440428269035a)) (q (w 0x33c423475184a6 0x6b41348265019a 0x1c4430b87410e52 0x7041dc85270dca) (w 0x9a20e0c3b904e2 0x23412c4847819a 0x87443748738772 0x9cc3668639006e))) (q (q (w 0x1f8c439825304de 0xbec1dc86e50e22 0x21be29381c10cd6 0x24c10e885f0ca5) (w 0x9cc3668639006e 0x1f8c294825504de 0xee429386e50e22 0x5d4438808d05f6)) (q (w 0x70433582fb10de 0x16e41da41c18a4e 0x218c10ec57d0ada 0x9543c4808d0c72) (w 0x218a3c4c6170dca 0x159c366486f8126 0x19ac426878890e7 0x1ccc329848f0326))))))) (q (q (q (q (q (q (w 0x20e4203874b06da 0xee4294851f0a8a 0x1f8c0e0873b09ce 0x70629386e50e22) (w 0x94a3c4c4a10915 0x175c2c6487584e2 0x122425187408b1b 0x1f8c28f84e70606)) (q (w 0x70437a86e50e22 0x2341da48778a4e 0x1514203884d04aa 0x15b42dc83b90a4e) (w 0x131423e45b98b16 0x15b42e385b9109b 0x149c394456d8b16 0x81410882e48b73))) (q (q (w 0x12cc190849f0a1a 0x81629485270a3e 0x16e410284a70e81 0x6d40e086f50e22) (w 0x6e429381a510ee 0x5d443b873b0ada 0xd9c2a242058a4e 0xc843a044b386d2)) (q (w 0xdb41a087290b8f 0x12cc0e086f50a8a 0x149c37287110fc6 0xd042e385b890f3) (w 0x1bd4102887906de 0x15b40de80330382 0x12cc0ba88770e76 0x149c37287110fc6)))) (q (q (q (w 0x12ce20683b4840b 0x8161dc826f0409 0xdd40b180670221 0x67c27685451072) (w 0x58e01080bd001e 0x13b43a2821b0d0d 0x1b943a5885f0fc2 0xf4c394456d8e22)) (q (w 0x215c06e80e708aa 0xbb4094856d02c6 0x14ac294852105ca 0x1b9438887e30a5a) (w 0x95410981b5075e 0x1bd41dc8877040a 0xee413785270382 0x39e137825281bb))) (q (q (w 0x1d4206ec3b901ba 0x4a612a86e50c2e 0x149c06e866b04f6 0x63443a40dd8772) (w 0x6362b286cc82c7 0x213a0e0c1ad04c9 0x1f843a2420589da 0xee638886e50aca)) (q (w 0xee22b6c5670e65 0x14a42b387330b6a 0x37436686e50e22 0x15c42c740dd8a4e) (w 0x11ac1b283bc8773 0x16d62b686cc8ae3 0x1ca22b8c5210ae1 0x158c3a245b987b6))))) (q (q (q (q (w 0x1d2e05b82548b8f 0x171a3a8c0b104a9 0x37438e87630fc2 0x149c38885290dca) (w 0x9143bf80da8fc3 0x20e63ac85aa848b 0xef22bac5750b09 0x1d8c290836f0b72)) (q (w 0x1f8439980dd0e3a 0x14a437287110fc6 0x1c4437287a30a4e 0x161629380dd0e3a) (w 0x172a2bfc5d70afd 0x1ba2dcc47b0bc6 0xa322e5c2330446 0x5f439d45e381fe))) (q (q (w 0x163e3d5858e8ec7 0x9a22cbc5970495 0xa8412447a3834a 0x1f8620583b48f57) (w 0x9a4133820d0f5d 0x1f8e14a82488f5f 0x215e06d877f0491 0x36c2cbc77d0b2d)) (q (w 0x217e04888568efb 0x1b3243bc2ad0d99 0xfc243cc6530556 0x21ee1e183c50742) (w 0x1dec1da487d8866 0xb92440c24910ff 0x11d4292422d845a 0x221627f84969107)))) (q (q (q (w 0x1d5c443c2d90a9d 0x14c0a681209113 0x2236150824c9117 0x223e11e80450395) (w 0x7d2448c1d902e5 0x792449c18103b2 0x25c43f4895897e 0x25c44bc249080e)) (q (w 0x17d40374899856e 0x227623688849137 0x20c244fc1ad04d1 0x6b41354831807e) (w 0x11041aa843a9143 0x110625684888877 0xebc21d814f05cd 0x18bc13b82cb0a72))) (q (q (w 0x10da451c8990d86 0x228a1adc35306b6 0xdf428d48a38ab2 0x9dc17348a58706) (w 0x99a454c2cb114f 0x22b616c88ab818e 0x3ca3aec3570eb9 0x112c037802d0056)) (q (w 0xbb2457c4690702 0x216436348b18472 0x11a242cc2790d82 0xb6403748b3872e) (w 0x6b428548b585ae 0x15441c184bd04ca 0x116c45744bd8aa6 0x8ec11384bd08ba)))))) (q (q (q (q (q (w 0x574165883305d6 0x1ea225ec27910b2 0x1db417347a98472 0xb2c13a82650356) (w 0x12f431085e90c52 0x18b225ec8a31132 0x144c1744859888e 0x18c428184890eda)) (q (w 0x14ec2ab84cd0c6a 0x21042cc85d70bc2 0x1d5c30f836d06e6 0x154c2a8851f0a66) (w 0x17a431482cb10b2 0x101c31186210c36 0x12f44518899056e 0x21660ae88a88c53))) (q (q (w 0x1224454c4a10d8d 0x155c26686c90d8a 0x16642eb85e10a76 0x1a841b683731082) (w 0x101c28f85330eae 0x195c35e86b7056e 0x111c36048af897a 0x216445788b78aa2)) (q (w 0x1b1a457c8a30c52 0x22a428a48b989fe 0x1b24362839b1172 0x14ec2ab84c5099a) (w 0x21042cc85d70bc2 0x22bc16a88b50d42 0x17e435e82b7080e 0x228c31488590cae)))) (q (q (q (w 0x1f6441344bd897a 0xbc4179833c8c53 0x2166290854c904f 0x228e01780310939) (w 0x1ba454c56f048d 0xcf2457c2c9058e 0x19aa45dc36d06ce 0x155c3a248bd913e)) (q (w 0x53c0ae843a917f 0xdcc25b8360829f 0x3ba460c51b0a3a 0x23442282770192) (w 0x1ccc0ae88810e52 0x101c31c82b70ab2 0x99406387d4908b 0x211436647d584ce))) (q (q (w 0xf4225ec899097a 0x1fb42a848458642 0xba23f6c44707c2 0x22663ec806f0446) (w 0x230e27d84d30a31 0x146a462c3750221 0x18f2463c4a709fe 0xba2351c6a30f0e)) (q (w 0xbc418d48c9858a 0x209e41388c08637 0x10da460c4e50a31 0xa42465c35106b2) (w 0x2212466c3f707f2 0x10fa467c4ff102e 0xf5a1a8c35106b2 0x14cc3fb43598642))))) (q (q (q (q (w 0x15dc2ec858891a3 0x13fc28b457780c2 0xb143bb822a8b13 0x131428c45d98a66) (w 0x226646888988eef 0x1f6416680530221 0x230a468c7870dca 0xa8431e48d38736)) (q (w 0x176446448d58572 0x23262ac86c28bb3 0x1cda43fc87f0495 0x25c43f48d782fa) (w 0x2366165884290ff 0x146246dc5590e5d 0x1d5c46ec36706e6 0x1bc46d85030a9e))) (q (q (w 0xba40a981431086 0x14e41d788cb06b6 0xb2c399435b91b2 0xd6e1ad88c89197) (w 0x182a46cc4ff0939 0x9dc45548df8ab2 0xd6c11a88da91c3 0xd6e2ab88c911be)) (q (w 0x236e30d817d0c61 0x17e436688d31169 0x234e35e86b70f0e 0x234c46fc5570d91) (w 0x77414748d386b6 0x141436348e38a6a 0x1d5c36084470aaa 0x1adc3c3842b0d9a)))) (q (q (q (w 0xd6c46988e58d7a 0x239e1f186c091a7 0x17e435e88b50d99 0x23ae11b88de91d3) (w 0x239446988e991d2 0x9d417648d386b6 0x146425f81f891cb 0x134c25fc0530736)) (q (w 0x17d435786a3115e 0x17d615f810f0d4a 0x5d446d84df03ed 0x1eac12381cf012e) (w 0x169c2d0859f050e 0xa842ee85e50bce 0x234425f88ae839f 0x1c441658617057e))) (q (q (w 0x9dc0e7853b098a 0xb2c15e840705da 0x17d4150815711ca 0x1d4c2ab82cb0e8a) (w 0x7de352889a839f 0xb2c30b8711115d 0xb40178262897f 0x1fda2cfc06f04c7)) (q (w 0x1bc37087450eae 0x177621585570c22 0xe0c1c085530e21 0x88c11984bf0bba) (w 0xd6c46981cf046a 0x131445c8518839f 0x22d42f0839b0a76 0x166436486cd0bae)))))))) (q (q (q (q (q (q (q (w 0x10ec20382490aae 0x17e429c83af06a2 0x73c31f80990572 0x26444b435b91d2) (w 0xdcc46245998572 0x14622ebc5330eae 0x175c1b383730a06 0x1d7421d88b70eae)) (q (w 0x1adc29c83af06a2 0x1b3446f81cf06b6 0x11a22eec8eb0baf 0x1d5c225836711ce) (w 0x89445b877900de 0x177446f85f90d6e 0xebc1a8843b0d9a 0x175c0e7835b0a72))) (q (q (w 0x1f1c06786c086b7 0x8dc112828300de 0x1b342ab86c90462 0x90c2fc85d706b6) (w 0xebc0e78351097a 0x9dc17642318a72 0xd6e29c83af029e 0xc01580c101d5)) (q (w 0x2202060c00b005a 0xb2c31c85d7812e 0x177620382bf11aa 0x17d6016802f04d9) (w 0xdd61b9837503f1 0x17d43b6843f03ae 0xd4421d82e9119a 0x186404c8880887f)))) (q (q (q (w 0xfcc2a8461991aa 0x175c30c475387ee 0x177421f840711aa 0xd6e29c83af06b6) (w 0x1ba21fc27704cd 0xd4413b80c111c2 0x88c0a78233097e 0x90c1d7853906b6)) (q (w 0x22fc30888988183 0x8cc25f83510aae 0xebc21d835b046a 0x33c13345dd8a72) (w 0x52c170859e8c33 0x8cc25f83510bba 0x14e41d7843b0446 0x175c31a42e186b6))) (q (q (w 0x30417088d50aae 0x73c118835b046a 0xb2c34340c1880e 0x14e40a788a6839f) (w 0x19f20a7c1cf075e 0x73c17481570ab2 0x8ac27d8888839f 0x1a0c343842b0f0e)) (q (w 0x19cc2ac85570cfa 0x73e0e786770be2 0x19c413b80c90fcd 0x3040a786708463) (w 0x166431d414f897a 0x12f40608671039e 0x73c0a7861c839f 0x5ca060c4bd0182))))) (q (q (q (q (w 0x14d4147414f83b6 0x76e0ec828e839f 0x89611b822500dd 0x111c1ca83e108c5) (w 0xd4629986cc85c3 0x12621adc0cd04cd 0xa0c132443b8a3e 0x166603e87b0897b)) (q (w 0xcb22d0c5e70b41 0x14cc2aa45d785f6 0x179e19084968bbb 0xbaa3abc44708c9) (w 0x82c44a47878596 0xc9617983248f63 0xc9a191c2f30645 0xe04229432785e6))) (q (q (w 0x14361c1850c88a7 0xc5a18cc2f10631 0xbc4189431785e2 0xeb617a83ac8627) (w 0x142a22ac38108a9 0xbc0d9450b8706 0x34601680d08367 0xe7a1cec37d0739)) (q (w 0xac024437d86fa 0x11e01580468093 0xc52025c02b0095 0xe04417431585e2) (w 0x1f1e1c1880e873f 0xe1a2eec2d50bb9 0xa418f438786f2 0xc7e13a87ac8053)))) (q (q (q (w 0x20fa3d6c2f31011 0x1a9435147e789b2 0x1fde258888e8d47 0x20822b8c4230ae1) (w 0xe0c403480987c2 0x203e1788834900f 0x209a410c0091055 0x9e43ea4827914a)) (q (w 0x615180008fab 0x16b2030c57b00c1 0x174c2e8457b8ba6 0x16be2e185ae8b5b) (w 0x16422c9c5a70b25 0x17542d445918b4e 0x1862e080608b4f 0x5217bc2f70029))) (q (q (w 0xd4c00a42f185e2 0xbd617a801486a7 0x52179c2f30029 0x1b3c00a45a98da2) (w 0x170e33980148b83 0x522e8c6590029 0x1b7400a45d38dca 0x190e32180148bab)) (q (w 0x5232cc6df0029 0x1a3400a46738dae 0x1ade35b80148d1b 0x52311c6230029) (w 0x1b6c00a46cf8dc6 0x5637080148da3 0xd82008c01106c1 0x4c1b040098012)))))) (q (q (q (q (q (w 0xd862fd83608027 0xa61bd82ef0051 0xc8a177c37f0649 0xdfc193432386fe) (w 0xbce01882f2864b 0xd82193c5ff0b51 0xdfc3d643618c02 0x17062fe85c08b53)) (q (w 0x17422e1c5f10b85 0x185c2e945d18bde 0x175630685d48ba7 0x19622f6c5ed0c85) (w 0x181c33945ef8c1e 0x17ee30186d28be3 0x1ada2fec5f30d19 0x17a431145ff8bf2))) (q (q (w 0x180e30986ce8c03 0x52306c60b0da1 0x442ff40158c22 0x4c00481a08c1f) (w 0x7e40fa84d309be 0x188e00885fa8343 0xa4a321c5210781 0x1ba32cc3f90a6e)) (q (w 0x88c11982c10bc6 0xb0601d80828447 0xb542f1c533051d 0x3fc169828c8ce7) (w 0x1d040d785d285a7 0xdcc1b783c28d1b 0x7e41b883c28d6f 0x1492367c6b706ea)))) (q (q (q (w 0xe5c041446f88de 0x1b4e47180108da3 0x73e0ec81cf0025 0x9dc17188ab0b95) (w 0x11cc26142e3857e 0x14841df46d78a0a 0x1b7602981f48db7 0x6f236fc505092d)) (q (w 0x19412046e182f6 0xa64157866e8483 0x122c1b783148dc7 0xa5c31e46e5891a) (w 0x188a31dc6e30c76 0x442f646238026 0x442ed45ed8026 0x14a429584ed0026))) (q (q (w 0xf42371c5410a8a 0xc8424b87ad8a46 0x4400985c29057 0x474050810c905f) (w 0x13b400448358242 0x15042a285290a56 0xea400982f4907f 0xf5c1e98031074e)) (q (w 0x223e05082549113 0x1602371c83f0dc5 0x1a9437145818af6 0x20fc009860e8d4b) (w 0x151427684d90d7a 0x17fa307c5410a56 0x1b8e00980110012 0x4c00880090bf9))))) (q (q (q (q (w 0x225600885d4907f 0x7ba417c009105d 0x6f2026c219009a 0x5b429241ef806e) (w 0x226617d8480912f 0x125c24d820f0a19 0x1c840bd867a9137 0x12ce04984b2914b)) (q (w 0x1156067845507a1 0x192a453c7610965 0x34209fc13f0276 0x9941348133010a) (w 0x22de06180d69157 0x20fa45cc17b08f9 0x1d841d946918d22 0x177c2d543b38afa))) (q (q (w 0xcb4462c481107f 0x10341d9886e91a3 0x1dec25943b38126 0x115622a83d491a7) (w 0x1b8a2f6c0090bd9 0x30c13646bd8d7a 0xb9c16485ca8dc7 0x2431148e185da)) (q (w 0x239626a85428c47 0x1222473c2110a19 0x1102474c3030946 0xb2411544418606) (w 0x4c00885d091d7 0x65c12d45d18012 0x174632e85d091db 0x1f8a0a0c5770281)))) (q (q (q (w 0x13a42a14577812e 0x1f8e10981b88cbb 0x23be17a82f70a49 0x952478c4e90e6d) (w 0x87c33848f384de 0x3742a048f58436 0x23e616582e891ef 0x168a307c60f0ce1)) (q (w 0x136c33f48a7914e 0x138c478467f8d06 0x4c00488948d07 0x1c0e39b870309c2) (w 0x4c00480110029 0x136c27387098e12 0x138c2768708912b 0x6ec06187a291e3))) (q (q (w 0x23ee1c784668f47 0x23f635e84e10d91 0x1c0a47fc2190379 0x14ac35e4703912a) (w 0x136c29e49018a52 0x24162c285409207 0x180a311c6f90c45 0x1c3400980090022)) (q (w 0x1c3616582668df3 0x241e13782cb04c9 0x111c07b88b50aa5 0x242e22384669213) (w 0xb9a486c4ff0e7d 0x23ae13782ed11d6 0x1192487c3a70a49 0xb2c3f7491187c2))))))) (q (q (q (q (q (q (w 0x11b4251848a9227 0x284059860c922b 0x165411049178c96 0xa84345406180c2) (w 0x66412942218536 0x11d40d784988b2b 0x244248dc4a71233 0x19041a74911888e)) (q (w 0x14bc2a645eb8bd6 0x20dc39e464189f6 0x15a248ec6f10e4a 0xc8438f456988da) (w 0xf84235491f8dda 0x1ccc37a8729072a 0xbc418180109243 0x208c19e84f90036))) (q (q (w 0xc840d78497068a 0x11b41ca83e1106e 0x185c38886f50e52 0x15ec2dd43038e82) (w 0x3341d487bc8af7 0x24c09d88548b77 0x24961e485529247 0x2492493c4cd1171)) (q (w 0x153a492c89d09fe 0x148c1e045078a0e 0x24ae22387829253 0x230611b83931181) (w 0x207a496c27304d1 0x22bc13282670362 0xa7c124481f84ee 0xe3c235492f8122)))) (q (q (q (w 0x8c18b49318846 0x1ee249ac3bf1267 0x8f4114493782fa 0x7960b781e48453) (w 0x180a49cc1030521 0x79249dc93903b6 0xa6c34441e5840e 0x16144814689855a)) (q (w 0x24fe236849a927b 0x14fc407851f0911 0x25c49b480f89b6 0x173c2c881ee926f) (w 0x1ed63da83b09283 0x54c458494388f6 0x14ac20e85409163 0x251e2398524928b))) (q (q (w 0x16f24a4c3a10779 0x205c24f494b85f6 0x6bc136481789fe 0x21ae291886a929b) (w 0xcc24a7c3a10e91 0x5f40dc457b8af6 0xbec49b421f843e 0x254e093826692a3)) (q (w 0x2556048813b0489 0x20fe23d883f0655 0x15aa4abc0b70f2d 0x12320bbc4c702ee) (w 0x144c31444c782ea 0x1ba289c23f0456 0x14642a9839b0896 0x40608084048c53))))) (q (q (q (q (w 0x1532443c4ff110d 0x128444e4959888e 0xb944a987c6913b 0x20424a9c2cb05ce) (w 0x1ba408c8c7110e 0x11cc24c41438286 0x11cc2f3495b89f2 0x54c0a1495d89f2)) (q (w 0x54e27f89588287 0x159c35985850d56 0x15a6250856892bf 0x1aa24b0c4a10f99) (w 0x156c35886ad12be 0x258e13c883c92bf 0x15943574965835a 0x24124afc95f12cf))) (q (q (w 0x1edc1274969884a 0xefc1de808d05f2 0x1ede190892a849f 0x153a3e1c2790f85) (w 0x20424b5c509059a 0x221c3df822b059a 0x101c2a2496d8a4e 0x3241ef878e92df)) (q (w 0x1bc063826a92e3 0xa0411c8227115e 0x9ae1f3879a818f 0x1e6e00880090175) (w 0xf624b9c18b04a5 0xdfc1c0838310b2 0x25d6298890e90b3 0x836104820d02e5)))) (q (q (q (w 0x25de25583210939 0x17b24bcc5630e65 0xbcc24d45ed8c8e 0x6162368195030a) (w 0x65615c82ab0d95 0x191e0e280790391 0x198c4bdc9510e55 0x25f648f862f0e2a)) (q (w 0x3ca00dc01b0635 0x9a218dc0ef002e 0x14c42a8497f835e 0xf6c3c84981888a) (w 0x260e09680d08f23 0x99a0e6c0450399 0xe042a649858196 0x261403749878706))) (q (q (w 0x140c2a74985915e 0xbc0e54989859a 0x294178498b8056 0xd0a4c6c3bf077a) (w 0x101c2a0498f8642 0x72c02288ae9323 0x260a4c5c98b04ca 0x2141e14983810e)) (q (w 0x12ec2924993874a 0x71400c81ca932b 0x6ac16b8264932f 0xb401782689333) (w 0xefc1b683169337 0x107c004499d8782 0x64417a499f8862 0x26861d282570306)))))) (q (q (q (q (q (w 0x153c2a6813708a5 0x16e62dc853a9347 0x153a4d2c3ad0a49 0x47a4d3c53305aa) (w 0x3341ec49a98206 0x89c0a149ab8752 0xec24d6c2e505ce 0x21417b457b8af6)) (q (w 0x26be1de83bf0046 0x72632380490391 0x191e457861900dd 0x26c60338049063d) (w 0x712191c0310645 0x6ac11389b10032 0x135429f431f863e 0x24fe252893e9363))) (q (q (w 0x22c64d688b1115d 0x262e0d684ab1315 0x191a257c4af1061 0x89e4c58239044e) (w 0x24fa418c2bf04c9 0x45c085493f835a 0x7cc148808306ee 0x14012801903e2)) (q (w 0x13642a2405180a2 0x118c0aa875c83e3 0x142c177839708d2 0x4c00885d283e7) (w 0x108c00943778e22 0x136429f475d882e 0x26b603d80469317 0x3624d9c1dd0525)))) (q (q (q (w 0x95a2c0c32f0b02 0x26de05689b58322 0x21e22c7c58f048d 0x1b4243cc15d02a2) (w 0x241bb46d180a6 0x40c2e943778e22 0x26e6090811b00ae 0xc92177c03105dd)) (q (w 0xc42d443258062 0x19de33b882e8b53 0x1b5a36fc4730dbd 0x1a0c33f46d78a5e) (w 0x1a0e26a88948cff 0x2582417c4d911e1 0x129c4ae489589b6 0x110626e844091e3))) (q (q (w 0x1e22474c46d11d1 0x9d418f478988da 0x6162528184863f 0x2082406c3e51019) (w 0x266c3d744af895e 0x17ae32285ea8f5f 0x2552322c4a11249 0x9d445848218556)) (q (w 0x249600589849163 0x89a4aac523135d 0xc40f9422784ea 0x13bc1ab84f483e7) (w 0x13d61d0879089df 0x3aa0f9c06703e5 0x1a1a3c8c2810082 0x1314271847d02fe))))) (q (q (q (q (w 0x161420e853c92bb 0x24a6494848892c3 0x261627284d30df1 0x267e1df899f1339) (w 0x224623a81811121 0x26be0c381970c05 0x26ee22383e308c9 0x26f626e84cf0df1)) (q (w 0x26fe24b851f0f75 0xa424e0c4d10a7d 0x22324e1c537020e 0x14d4149488d8ade) (w 0x13e427d8740938b 0x133417d85b8938f 0xb9c11f87d89393 0x15c0fe49cb85da))) (q (q (w 0x6660cc8774939b 0xf624c4c5331311 0xda428b49cf85de 0x10b447b49d18a36) (w 0x178e16285e291ef 0x1faa1dac0970769 0xd7a3f5c1070a6e 0xdcc2a0435f86ae)) (q (w 0x2d41e049d38a7e 0x271400943098612 0x275e275801293ab 0x6824ecc1870ee9) (w 0x4a0d0c1f909ca 0x150c4edc4ed09b2 0x14b63f5852d0866 0x2714106812f00dd)))) (q (q (q (w 0x1b7402c801308ee 0x343f581811126 0x14d4400418183b2 0x1fac02c80530026) (w 0x135c4eb420d801a 0x2714218801289af 0x1b760ec87eb023a 0x21460c484eb10a1)) (q (w 0x1fac11281810341 0xa4c097820d001a 0x7ea0c0c1d9051e 0x1d020c4c18909ae) (w 0x235c34d44d785aa 0x5f439a48938cce 0x172c17448d78d32 0x76414680ff001a))) (q (q (w 0x76c29987408b97 0x6a444844d789ae 0xf0c19d84b48353 0x1f1c08a84990db6) (w 0x2ac25e433b8a42 0x88c112833b0242 0x12f219dc28d01fe 0x1b3c05581150b96)) (q (w 0x148414681a90676 0x11d40e7843103b6 0x764106818909ae 0xa364ec800d0fd6) (w 0xa34003800f0d19 0x1d1a146c1db0a66 0x764296833b8ce6 0x1b3e1d085248b97))))))))) (q (q (q (q (q (q (q (q (w 0x8942e5855b11bd 0x88c2cc86dd025e 0x764146820d001a 0x19cc2af86cc8b97) (w 0x76414682bf0dbb 0xa343398744851b 0x6a44ec85cb0342 0x1fac0ec820d09ae)) (q (w 0x1b2c2f18746851b 0xa3419d45cb8aca 0x602146c1d90a5a 0x276c4c241818586) (w 0x7ec0c381808677 0x8340ec87eb0676 0x88c3ef86c88303 0x20bc2a281f9085a))) (q (q (w 0x88c36141fb8e86 0x276c2a281f9085a 0x7ec2e585630aca 0x76400687eb0302) (w 0x14cc2864181841a 0x1e402341fb8a6a 0xcee2ae8732808f 0x1d12296c77f01a9)) (q (w 0x260c136433b8676 0x6040ab833a8abb 0x7d40c381a10bc6 0x76411181a9041a) (w 0x10da19dc00d0fd6 0xdd4090443786ea 0xafc17181cf017e 0x88c0fa81870676)))) (q (q (q (w 0x3400387eb001e 0x73e146820d03b2 0x6bc4a680e104c9 0x20e19b808281c3) (w 0xc8a074c0e9096a 0x9a406480df0106 0x201c48c849f01d2 0x384168828b00de)) (q (w 0x3c08e8121017e 0xb4c339828d0312 0x6a410681a103f2 0x11d40d78173030e) (w 0x3400387eb03b2 0x12dc25a89188107 0x20c1ba801303f2 0x11d40b981870342))) (q (q (w 0x8340c481a9035e 0x1b4206fc7eb03b2 0x246424f80df0672 0x4c29a84b71002) (w 0x1fac0418375086e 0x60429c828d001a 0x8340fc81af08ea 0x45c4ea408383b2)) (q (w 0x37e0ec87eb06ea 0x253413280e301a1 0x2fa070c1af001e 0xa2c037811f029a) (w 0xeb429280e105a2 0x3400387eb001e 0x61c169828d041a 0x76423a81af02e6))))) (q (q (q (q (w 0x12f2041c08301be 0x7ec2908211101a 0x20c190849f100e 0x6840fc8673039e) (w 0x5cc0c381a9041a 0x1fac0ec8475035e 0x62425a849a8107 0x5cc0c381a90342)) (q (w 0x8343f58475035e 0xa0a05fc08303b2 0x8444a682650192 0x12d448c880703f6) (w 0x68404180bf0646 0x1fac106818903f2 0x61c33981cf0352 0x76423a81af02e6))) (q (q (w 0x60436e87448107 0x20c1128673039e 0x20e0ec82d3001a 0x148c1ec40bf89ae) (w 0x386165855281bf 0x127a071c1b304d9 0x261c42c851f04c2 0x1c4438286fd0aa6)) (q (w 0x3a61bf83810706 0x27320c4c0b711e5 0x10b42a241a1831e 0x7661398254839f) (w 0x95a0fac0c504d1 0x4f442f41fb84e6 0x66c1d282f4841b 0x2a40ec42238316)))) (q (q (q (w 0xa3613e87508517 0xb460598057023d 0x131a169c025062d 0xb8e2de824b05f2) (w 0x115401683f312a9 0xc841ee87bd0f06 0x17b219bc4750a46 0xce6219841d085e)) (q (w 0x1944218841f0df1 0x137c3a1433b8e36 0x6f21bac67f0d0a 0x254438c437f8b1e) (w 0x129c1ca833c8703 0x5d410981b68707 0x256c2488517034a 0x6de25084cf09f2))) (q (q (w 0x1bc2185c30b0f99 0x1bba1c0c7370702 0x1c8221bc73512a2 0x1156375871312a2) (w 0x1bb42ce81130fc1 0x25c4a8824b0de6 0x1e8c06b449182fa 0x16742cd85830772)) (q (w 0x1dec40144b58496 0x1e143b082e2897b 0x1ce2171c5b10b56 0x1da412544c78922) (w 0xb8a26bc17d0992 0x86c1bf42e3812e 0x91a14ec179053a 0xbe40ba83311072)))))) (q (q (q (q (q (w 0x1d22245c4890916 0xc743c744df87ba 0xcb606b832d0186 0xefc04682f90f71) (w 0x165c431458f877a 0xff61fe85248b2f 0x36c091807100c1 0x12bc0e4406181ae)) (q (w 0x24ca038c46d030a 0x36e1de83bf0f8a 0x6161de8023077d 0x1c20e4c77b1295) (w 0x25c4334071894a 0x7260e48802895f 0x23ba2d8c39b08d5 0x3a447186d30012))) (q (q (w 0x241b088ee8b97 0x178e07488cd0022 0x18fa368c8770e8d 0x6560ca8651055a) (w 0xc3e05a830f0789 0xf4182838d068d 0x1b2c15b8670807b 0x132423e43058fa2)) (q (w 0xfe4086438d82fa 0x1d1a1fcc1190242 0x220a264c687056e 0x13641bb46d38a66) (w 0xab436346dd8842 0x5f443046fd8e7e 0x1e7c262873b0e0b 0x3a43aa47118a7e)))) (q (q (q (w 0x1be074806e8ea3 0x1f3a3aac0e91001 0x3a4414476981d2 0x1db6074876c8ef7) (w 0x8aa3bcc0e90ef1 0x3a43d7422b81d2 0x89607482248eff 0x1f522cfc0e90b3d)) (q (w 0x3a42ec478f81d2 0x1e8e07487d88bb3 0x16623d7c0e91169 0x3a4457459981d2) (w 0x4e07480128f73 0x423e7c0e91111 0x3a4004401181d2 0x1f5607488e08013))) (q (q (w 0x24223ecc0e911d5 0x3a411447e181d2 0x1fae074881e8453 0x25b2400c0e9101d) (w 0x3a40a1480781d2 0x18a607486288287 0x2042289c0e90a25 0x3a4458480f81d2)) (q (w 0x191e07486469023 0x1e6a40fc0e91249 0x3a4063479b81d2 0x6060748180818f) (w 0x272a3aec0e90eb9 0x3a43d4482981d2 0x89e07482268f53 0x20a417c0e9133d))))) (q (q (q (q (w 0x3a405f408381d2 0x109c1d084de817f 0x20e63c9873081d3 0x1be242cc42f0d79) (w 0x7cc3d7485f8a5e 0xc422387ef0a9a 0x218627f849883e7 0x218e0bc821706fd)) (q (w 0x194a433c9830521 0x1caa43bc733085a 0x1c5425e87151296 0x22262c28794897b) (w 0xddc15a84d90d0d 0x254438e48918ca6 0x21fa457c66b0e76 0x1c74343887f82f2))) (q (q (w 0x102c44048b18cd6 0x102e36586bf012e 0x22d639c89510e35 0x1bd2466c9530f75) (w 0x22d437948af915e 0x25ec38a48b58cd2 0x1c6c0e486f291c3 0x140c03748eb8e72)) (q (w 0x15442a784511213 0xc41ea49258f5e 0xcdc29243d5805a 0x5f42c743378742) (w 0xdda3a4c7490e76 0x11b4220890f921e 0x10943a4493391e2 0x1d2639483a107c2)))) (q (q (q (w 0x23c41c1830106ed 0x1d1a4a9c3e10642 0x1b343a4896d8ab6 0xbe449b873a8e93) (w 0x15943a283831266 0xf843a0832101ba 0x1d2438e896d0e52 0x11b43b147498d9a)) (q (w 0x2342c28525096a 0x1ca41d0874109ea 0x1bd401b86cd12da 0x200227ac5b50e92) (w 0x15943a287638942 0x13d4457896d0e82 0x1b3433585b50e92 0x13d606982430506))) (q (q (w 0x1b043a4c5670e3d 0x10cc36f879a926f 0x137c25183c1085e 0xc841ee83a1060e) (w 0x2616130849c92f7 0x163c21789470d79 0x261e29386c502fa 0x244296c52d0495)) (q (w 0x163c219813f0c96 0x261c2b3872b02fa 0x1e0c061844d12f6 0x34c12183210f7a) (w 0x13d449b83dd0742 0x267e2b3872c930f 0x261e4c389c58d8e 0x272e270838b0a29))))))) (q (q (q (q (q (q (w 0x273632b85670cc5 0x1b3c3604987930e 0x275623685270ace 0x11b44ea86cf0e3d) (w 0x134447e49d58a4e 0x113429f88fd8d92 0x158c36484ff0a9a 0x13d429385670d82)) (q (w 0x20843ca864a93af 0x1b0c376817d006e 0x149c4ea89d70e56 0x261e4e2898709ea) (w 0x27324e2c46d0a49 0xb0c2924987930e 0x275615682950d62 0x26b22e0c0130b81))) (q (q (w 0xc841a1833d0612 0xe8418384a307ba 0x275e29985248613 0x159c4edc5590d95) (w 0x1cc42ad86c293bb 0x261e4c389dd13bf 0x1cc2442c4a71109 0x278e2b389e18ab6)) (q (w 0x1c644f2c3211139 0x69410f49e78e26 0x158c3f8853e843f 0x131429e47f188f2) (w 0x1d941da847d080e 0x92c2ce859b0226 0x149c3f886c502fa 0x1afc32b89db012e)))) (q (q (q (w 0x1fc64c384f50ace 0xb5421a88e30bc5 0x19f4355865d017e 0xaac15482950c96) (w 0x22543ef45e38a4e 0x167408985bd05f2 0x178e39685e31006 0xb5c40781a50fc5)) (q (w 0x1efc1dc88a3093a 0x1f7c2cd84ff094e 0x25f40be86ed0496 0x149c2f1872b11c2) (w 0x25c396866301a6 0x1fc436189e10e2a 0x14522f1c4f5130e 0xcba32ec4ff094e))) (q (q (w 0x227428a831d070a 0x11a197c4ff0942 0x6641688c70032 0xf4c00b80850175) (w 0xe8422380e90782 0xd1c19e8019064a 0x5e1838395095a 0x66389872507ce)) (q (w 0x11e1f08425129d 0x1d0a05dc9e70e2d 0xf8405d8017008e 0x227439240178032) (w 0x150200cc3230e46 0x2ee2938047884a 0x2ec38b84ff0e31 0x111c29380e98a9a))))) (q (q (q (q (w 0x154c1308498864b 0x11b425084ff07a6 0x1cfc3a183a107b6 0x6422383250e36) (w 0x228c1cf4017802e 0x9ac16b88c708c6 0x129c3df839509fe 0x1c8c39283e7084a)) (q (w 0x111c074426b8e26 0x9ae293826b01d3 0x1cfc39383e70f6d 0x1152135c26b0e36) (w 0x11e29380e9008e 0x2084297833b0b1d 0x13fc01b817d12b2 0x1bcc39c83a107b6))) (q (q (w 0x1c6c39f87270e86 0x90c00b826b008e 0x15942f184f501a6 0x242f840178ab6) (w 0x197422284e10022 0xe5448c88250a9a 0x1c9429384a709fe 0xd62023c7270e46)) (q (w 0xca439e891d04c2 0x3a4256880081d3 0xf8422385270fde 0x1cfc4f2874281d3) (w 0xcc19f40e981d2 0xbe403784b5072e 0xd6416c8871005a 0x1cf439b88930642)))) (q (q (q (w 0xa0c00b8565012e 0x13d422380d30486 0x1932135c5e307c2 0x101c21688810556) (w 0x9ac1ca84ff08c6 0x149c3f7854d0422 0x13d42238017012e 0x233a135c5e307c2)) (q (w 0xc841ac84ff130a 0x9ac39f8743094e 0x11c22383e101d2 0x3a627a85e30aca) (w 0x14f2135c01908a9 0x220443184070cfe 0x1fbc16a86af052a 0x1d0c3788527006e))) (q (q (w 0x11e41d7826b012e 0xcfe26d853e864b 0x26f419743478a4e 0x256429882e385c6) (w 0x128423684ff006e 0xc941a3873f0de6 0x10da192c3af04d6 0xe04293854d09fe)) (q (w 0x9ac2238325116a 0x15941d784f501d2 0x211200bc5e3002e 0xe5432e40e987c2) (w 0x5e2ad801684d7 0x1af41c8842308c5 0x154c29785310f5e 0x155c36484ff12b2)))))) (q (q (q (q (q (w 0xf6c1ea80bb0d96 0x1b0422386c70742 0x10a41c48462864b 0xc841f088230d7a) (w 0xa7c47b863e886f 0xe1447a851088ab 0x14f423384c509d2 0x166c20381390b5a)) (q (w 0x1154401888110ae 0x1ae401b89510d8a 0xb5436486a1086e 0x154427b84ff0a0a) (w 0x111c36385270a9a 0xc9435f80970d82 0x15441cb87ae886f 0xf5c290802d08c6))) (q (q (w 0x1b1c19083e107a2 0x1b2c06086c1088e 0x115619286bf086e 0x1a8409c822110ad) (w 0x13fc01885dd0fc2 0x1b142ab86c9113a 0x115435c803712a2 0x25c21b86cb0182)) (q (w 0x1b0422383250d7e 0x13d412180170d8e 0x159433340178bc6 0x19a4293854d09fe) (w 0x198422386650cae 0x156c00b85e309ea 0xc3a00bc0170cae 0x129c4df430f8862)))) (q (q (q (w 0x2712192c32109fe 0x1d0439484378742 0x14fc20e889088ab 0x12d63ca854113a6) (w 0x12d410687950ca5 0x1d0419b86f5006e 0x1d1a19bc7290e66 0x1ccc19b84b58ab2)) (q (w 0xcdc2c284b4866f 0x1c9a19bc7330e3a 0x12d63ca873f086e 0xe8426f841d12f5) (w 0x137a274c72d0e3e 0x1c9434183a1083a 0x11b425188950ffa 0x1e6c49444f5860e))) (q (q (w 0xf7427d8961085e 0x1eec26d8903095a 0x158c27a873d0e46 0x34c121830709d2) (w 0x13d628287ba89d3 0x10bc27bc4e70f81 0x27141a3873c8a23 0x16b62b180190742)) (q (w 0x10de39684370e3d 0x5c21b84e90b59 0x13a62b18742886f 0x1cc439f85ad902a) (w 0x5c25a84370bbb 0x158c3924437866e 0x14b225ac2cb0f7e 0x224c3278091027a))))) (q (q (q (q (w 0xc943de80c30ac6 0x90c25a83a107ba 0x17ba25ac0170f2a 0x13ec00880130012) (w 0x113421785630e7a 0xe841ee85510b1e 0x235c39182cb0f76 0x5c12184b50e6a)) (q (w 0x1bc44498596896b 0x204c40a80910486 0x4f43be452d802e 0x235c32680370122) (w 0x12d42b1852d0dde 0x20e225ac7950486 0x166c3b2847d098a 0x1cac048817d0496))) (q (q (w 0x17743ca84b50c96 0x10de19b8017086e 0xd84008801305e1 0xc36188830d096b) (w 0x20542cbc5570e5d 0x5c2eec5590e5a 0x1c9221bc437066e 0x156439645e3902a)) (q (w 0x1abe2b187188cff 0x10dc38a8717102a 0x210221bc337002e 0x253434280c30f02) (w 0x28c01b860310a2 0xf0c379808d016a 0x1be419d82cb0612 0x43c06987270d62)))) (q (q (q (w 0x240ce40a3861a 0x234203888c816b 0x190c4a48175098a 0x1284322848d0912) (w 0xb2c15085570e5e 0x28c2ac871f0d56 0x149c290851f002e 0x14bc298830d0a66)) (q (w 0x1cfa051c337086e 0x149c05183098cfe 0x1a12051c337086e 0x162c3b787591082) (w 0x6940d881bb0286 0xdc2a983c9093e 0x1d0c379858f09fe 0x158c165884b02fa))) (q (q (w 0x1ac437c833b0e72 0x5c39887270c26 0x14cc29385210a3e 0xcdc21b85310a5e) (w 0x1b8a322c0a3021e 0x50c01b80d90362 0xc943b786ed0272 0xe34493872f0cfa)) (q (w 0x16742cd85830eca 0x5f415085f5048e 0x1c7c39586ab0596 0x14cc00b86450ab2) (w 0xc240518337086e 0x28e19b84370a4e 0x1bcc25183dd131d 0xa7c1068033006e)))))))) (q (q (q (q (q (q (q (w 0x1cc439386b10ca2 0xc8445d843c81b3 0x10f625184df07ba 0x69424681750375) (w 0x30c397826d0942 0x1bb401b80d70aae 0x166c2c183b9087a 0xb2c048892f0b3a)) (q (w 0x156438f864b0d56 0x148428f801701b2 0xc3405185330a4e 0xcdc21b852f0a62) (w 0x1bcc192874281b3 0xa7c10680370ac6 0x1cc439386b10ca2 0x28c1848533002e))) (q (q (w 0x83619b84370a4e 0x1860dd81ff00c1 0xdc49381ff86fe 0x1bb42c183b90eca) (w 0x5f4192859d0b36 0x1cac355872f0f56 0x24437f86090e3e 0x155c46a87f30ab2)) (q (w 0x28c18480d9041a 0x14cc293801705ba 0x1c6a051c337086e 0x149c05187150ab2) (w 0x1d12051c337086e 0x101c45840d992f2 0x3741d785410f3e 0x25bc1da420d8146)))) (q (q (q (w 0x1d14089876512ba 0x92c4bc859d0b36 0x1d1c106873b02fa 0x21fa106c0a3012e) (w 0x15043408337880e 0x1c0a21bc73f0f3e 0x150426a84210ac6 0x10dc2d684790f26)) (q (w 0x10de10680a3002e 0x1e7c2a083370cf9 0xcde05184370e62 0x1cc421bc32509d1) (w 0x1d0c25082e2887b 0x10f437980370ac6 0x14c4398873f0e4e 0x5c19b851f0a4e))) (q (q (w 0xed2171c20d0146 0x166c089876510b6 0x224c19bc24b0b3a 0x158c2f183250e6e) (w 0x28c04b80170486 0x16b417183b5841a 0xcda21ec20d002e 0x90c39f873511ae)) (q (w 0x5f419b44df812e 0x25c274c7310e56 0xe02322c2e30146 0xebc21e8563102a) (w 0x28c10682e309be 0x1c9a21ec645002e 0x10f429384c7086e 0x83417184df0c8a))))) (q (q (q (q (w 0x1564171c0a3002e 0x1c7c1928596886f 0xb8c42184370e5a 0x17744214437802e) (w 0x137405a848c887b 0x1dbc19782f91232 0x1cbc2de84ff0942 0x155c09c85af0226)) (q (w 0xa843d588570b3a 0x1bb435582cb006e 0x14bc29885590e5a 0x10dc21e851f0a66) (w 0xb8c42180970486 0x1caa05ac0170146 0x2d421b84910ab2 0x2d605182e30a72))) (q (q (w 0x5d42b183751229 0x16fc15a87850496 0x1fcc20684b31102 0x11e405a80a3012e) (w 0xd1c2b1873c85c7 0xa7c440432f8e7e 0x10de3588375881a 0xb8e10682e3065d)) (q (w 0x10f6259848310dd 0x120e1a388130de2 0x158c24188150e85 0x10dc328432f865e) (w 0xcbc21bc5270a66 0x28c04b801705c6 0x1832171c20d016a 0xcbe00880090026)))) (q (q (q (w 0x1544282844d13a6 0x1cc416585270f76 0x5c171872d0e3e 0x234c12542e3841a) (w 0x16b417183b48907 0x19321dac20d002e 0x25c12188d70906 0x22d42b1852c8907)) (q (w 0x120c10683af076a 0x10dc05180b505c6 0x83405a80a3012e 0x28c04b82e309d2) (w 0x105415c8880841b 0x8342ac864b05c7 0x28e0518097016a 0x226c34684d50615))) (q (q (w 0x128c41b83210b76 0x11b439483e11266 0x1a1a05ac5850e82 0x8362c282b50f3e) (w 0xdfc49e821b0e89 0x2204343840702f2 0x1bd401b820d0e22 0x25c47b8653016a)) (q (w 0x11b42c286cf0e3a 0x2d63a087290e8e 0x2400880130be1 0xb2c26a8981041b) (w 0x244c38985110ebe 0xc2e48987268437 0x108c1de421b8436 0x1c9c37c830d07b6)))))) (q (q (q (q (q (w 0x149c29785310e36 0x13da10dc21b0a42 0x141410643b58852 0x1c8c16587bb1302) (w 0xc2c1da8913086f 0x33c249826c8617 0xda41b2806f0f9a 0xa7c32843b58722)) (q (w 0x242c203842b1102 0x154c284876d076a 0x1ac437c82cb088e 0x14c439f87270c26) (w 0xc2c29385330a5e 0x2d605a821b012e 0x10941d083db0b1d 0x1c7404b83368437))) (q (q (w 0x1cec0be87290436 0x5c05180b50e8e 0xcde29385408617 0x244c29384370852) (w 0xf6c2b844378a4e 0x120c07488b48907 0x14bc28486f90eda 0x1fbc4c085530a42)) (q (w 0x1c9c30982cb088e 0x2d418584370e7e 0x1d5205ac0a3002e 0x6c403740e98466) (w 0xc2e41b83970467 0xa8426488e30d65 0x133c24544378a72 0xdc21b88bf0942)))) (q (q (q (w 0x110c1bb830b0dea 0x11ac23283850892 0x1ca43a0846d0c2e 0x16f417c81b68917) (w 0x166c45f81130772 0x1d0421b88030b3a 0x1bd44878491806e 0x1d04236848b07c2)) (q (w 0x115438e80c10e52 0x28c0ab82dd016a 0x3a43594493802e 0x14e415084c905d2) (w 0xbe43e640e98c2e 0x44c25084dd0b7a 0x3a4401859d117e 0x5c3a081570926))) (q (q (w 0x28c05a84550e3a 0x13e426e837681d3 0x3dc28d851d0886 0x22fc250823f0736) (w 0x1bd2174c6170f72 0x110c18583770922 0x185c23584650892 0x3a2185c7290e82)) (q (w 0xb8c329815705d2 0x115438e80970182 0x2d4051801705ba 0x122a074c7290e82) (w 0xf6c0ab84270906 0xc8440444558e52 0x105c1bb448b8946 0x4e44988949036e))))) (q (q (q (q (w 0xcb442b88bf05f2 0x166c2c185af0772 0x24415c82490b3a 0x122c37a803707b6) (w 0x22fa0dbc7410e52 0x115423587b90736 0x6dc3298157084e 0x6de394861707b6)) (q (w 0x1ca41f087e50615 0x35c09181408617 0xdfc2c182150432 0x200c42b81790b3a) (w 0x22fc3b784c90d0e 0xba418586f5006e 0x304171865302ae 0x3a40db871d012e))) (q (q (w 0x185438787410e52 0x28c22b801705ba 0x1f92074c0b50a72 0x482091c42307ce) (w 0x8cc24f414180aa 0x112c2a383910646 0x147c232846b0fca 0x118c1c482ee836f)) (q (w 0x22dc1ec421987a2 0x155c2f14233806e 0x3a416587ef0e46 0xba605a80170146) (w 0x62185c4230e25 0xc341de83e70aae 0x155c2208724865b 0x19240ab81b707de)))) (q (q (q (w 0xcb4389809705c6 0x147c00b80a301a6 0x14bc10687230a42 0x2d407482e90a62) (w 0x6dc060830a836f 0x5c16e820d0bea 0x14c429780b50146 0x25220dbc0e905d2)) (q (w 0x119a185c3db061a 0x14242fa83b50eda 0x111c2a987170c46 0xed4384430b8616) (w 0x13fc3b6890b0aae 0xcb622385530a12 0xbbc37785830465 0x55c3d589110b3a))) (q (q (w 0x8ce223864d0d5a 0xb8c11985f50659 0x148405a830b012e 0xba4298852f0a66) (w 0x5c05180e9036e 0xc343cd83c08617 0xcb6211842707b6 0xdfe27f85570e31)) (q (w 0xcb438b84470aa6 0x90c0db830b0182 0x28c00b82dd01a6 0x14c42978521016a) (w 0x3a416580e905d2 0x10dc3b340e9802e 0x6de04683c505f2 0x249c01b80610379))))))) (q (q (q (q (q (q (w 0x160c1dc87650dea 0x1d142ce859b11e2 0x18540db84d70496 0x1ca40be87410e1e) (w 0x4e442a86f480c3 0x167449889530b06 0x1d0426b824b0e8a 0x6de39483db02fa)) (q (w 0x194c1b2815708d5 0x6dc0468091078a 0x6de39483db06ee 0x118c09c83850b01) (w 0x30c37a803708ca 0x208c1e9831d0642 0xf6c03081b70886 0x1ca43a082dd0742))) (q (q (w 0x1d1417c838280c3 0xf8419084d710e2 0x28c38e88af012e 0x1cec0be8741016a) (w 0x1d120dbc72901d2 0x166c3b2838d0b62 0x1acc0af82a1048e 0x185c03082bf0f72)) (q (w 0x18639483db02fa 0x133437a803703fd 0x15bc4a985830772 0x92c3a2859d0b36) (w 0x194c04882b909ae 0x1842138417080e 0x1cec0be8729036e 0xb7430a870f0e82)))) (q (q (q (w 0x3a405a80a3002e 0x6de29784f480c3 0x120c10c85090ed9 0x6f6290844707b6) (w 0x1dec23e85130eed 0x13fc1c787650bea 0x135c12587250b36 0x1c8c0db820d02fa)) (q (w 0x6c431441ff9302 0x205c2fa86b70a26 0x1c9429084ff119e 0x48c19185570bc6) (w 0x234048864902ae 0x1c840db820d03fe 0x1e6a091c9810e46 0xf5436d8157037a))) (q (q (w 0xf6c2a9852f0eae 0x48c22387ef0742 0x55e4c080d30486 0x1c84389809703fd) (w 0x13fc2ab8736837b 0x1db448841ff8e6a 0x142427f83810bea 0x55c0de84470aa6)) (q (w 0x5c03080b501d2 0xb8c11942198146 0x148426b82190e2e 0x154c3f7853303fe) (w 0x1840ab81bd088e 0x5c05180b501d2 0x1c5c2ab8218837b 0x2d40ab81bd012e))))) (q (q (q (q (w 0x5c051806101d2 0x55e00b80610596 0x1e0a091c1230e25 0x1d74004801105e6) (w 0x1c5a0dec42307b6 0x154c29781bd06fe 0x260409184470fde 0x55c16582dd0182)) (q (w 0x28c05a80e900c2 0x274c2e84061802e 0xb2c2938551089a 0x199433481b70cc2) (w 0x156403080170cd6 0x199a051c0610cc6 0x149c27f86690aae 0x28c22387ef0aa6))) (q (q (w 0x19ac33286610596 0x149200bc01700c2 0x10741bb40618752 0x1d6442e81c68147) (w 0x12bc477857d007e 0x25c00b80c3019a 0x12403b82ec807f 0x12a411d81cb132e)) (q (w 0x9d40d680d301b2 0x1d0400b85b5044e 0xa4205ac7290c2e 0xa5435482d50aba) (w 0xce419d40e98a4e 0xb541364123875e 0x72e217832e82af 0x1c8c39381ad01d1)))) (q (q (q (w 0xc8c114880e81d3 0x1efc24e888705ae 0x228c39381ad0a4e 0x71a0ffc4a909fe) (w 0x1ec27180090346 0x113428d851713a2 0x68e492854d047a 0x11b40d185670e61)) (q (w 0x24644ad84990a3e 0x13fc4518243035a 0x5c05a81ff0952 0x1b0a0e3c7df133e) (w 0x68a10cc1c70ac6 0x256c45181a39232 0x86436484a909fe 0xe840d68527138a))) (q (q (w 0x71c36386c10d96 0x71e05a80170486 0x8661df83350785 0x8ce20f84310419) (w 0x71a11ec52f08dd 0x71e0e388c90ab6 0x6b4165827504c9 0x2d4174c0170543)) (q (w 0x99a196c1c70617 0x16742c180d50186 0x24409e82b50492 0x1e54116864d0d02) (w 0x5c13a82cb0a4e 0x1cb40e380b50612 0x3a436041c7865a 0x8b62b186c881d3)))))) (q (q (q (w 0x159c116403f807e 0x1a8414f863e865b 0x2d43df832c866b 0x1afc14a86a68673) (w 0xd1c4ad81a28677 0x90c19684a909fe 0x6b4069853901d2 0x176a0d1c0b5002e)) (q (w 0xc00685ff052a 0x2d416a81a30016 0xa5435841a38672 0x1b2c11086a0865b) (w 0x68e0d189dc86ff 0x149c29989d506fd 0xdfe121851f0a42 0x63c11782050011))) (q (q (w 0x17bc102c755020e 0x238c49c85f50522 0x1a04356818105aa 0xaac15482950c9a) (w 0x68c36386fd0ac2 0x68e05a801706fe 0xe060e385670d7d 0x11d4040803f07b1)) (q (w 0xd0427f854b0a46 0xc844bb80450936 0x149c00b81ad0956 0x16f417c85670d82) (w 0x68c401859d0226 0xce405a87af0702 0x7f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25942680003081725013854013281011702741382419578886),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(11,11274723353),(12,1148543813423792240),(13,1026937276964839561),(20,2670663),(30,8560262140434175893637),(31,5132021625729284817247325238239257),(35,9408852905169263755376),(36,900803498022609028),(37,900812294115631236),(38,742796666782169733297973993489),(39,1026915284316102803),(40,2787889910604369205882404728529762579614146693),(48,137454121836691),(55,95668115996806),(56,571997516532545009258778001554),(65,1040434329870950557),(81,9372085528807870210252),(90,139653009547289),(93,140204712927445),(95,102815948365981),(96,995364242830393397),(99,7121240442505805373574),(104,963857191877664914),(108,17047617760),(109,626473226154834541713504747720),(110,16980598869),(111,1022439175633813654),(112,140203706269889),(113,8486358053504381370518),(115,12953493668),(116,631414104651204239072099278901),(123,8892344075504718184593),(128,75566055071195379098968221),(136,71335257271255916770336908),(137,3514709),(145,1053963823134769180),(148,139650326241449),(159,1008892082800304153),(160,8117490718327281189009),(161,869290396399935622),(167,8670987623278172209315),(169,9408965510005369086167),(171,140200283259030),(177,12148121769),(187,1393944954803470532306562123364968728857985028),(192,842268249014116476),(194,990910679573217413),(196,117110941851805),(198,17047224433),(202,1135012669683114037),(204,1031441424804323485),(208,8707655931444424056965),(209,8265006089480742281241),(211,104465954054307),(212,1040434329870999715),(217,1035923583082487970),(219,140203505017025),(222,70730462482209603961151701),(224,127006345199785),(227,123159596933145),(228,3726625148993857298457),(229,76473192175779618567659616),(230,70125113957525223174865041),(231,139104060448925),(236,12147957908),(237,1126004372998037667),(242,128654404575399),(247,10920801280799883427865),(248,139103993299117),(249,42374254151906877348138402538042589383),(250,101166211080339),(251,837765198806908986),(253,99516809420948),(255,9408924972110023303292),(258,42041906548511339449148481823491276933),(262,128657491935436),(268,8117526774615044055188),(269,76472860093849489249837092),(270,154487558414356),(271,89466672372965465511075881),(272,864790092890742843),(273,8449568168490229342342),(274,1085464828586475654),(275,8523364146487569490054),(276,1085464828318040198),(277,1085473624947933318),(278,131954281029696),(280,7932942219393693646892),(281,1053963823202607261),(286,140203505000658),(288,8855234388183685071007),(290,18135842811238431282331656),(295,544758907139085297782429753380),(305,12752191623),(309,9408924974859943682249),(325,12147990681),(326,117110941851801),(334,4169229902176451895304),(336,140203236270249),(352,62870636635070970534658181),(353,16845856892),(360,8117382639083049926789),(361,1026932878649893029),(368,9408924968811891450057),(369,562996686222499860),(372,1148544911524929561),(375,15436677319),(376,887298196832829572),(377,109412279795844),(378,950348591616016516),(379,1022406185653944452),(385,9372031484513367105608),(386,1135012670756855861),(388,16913318112),(389,1040454672177340441),(390,1053968221517553861),(391,972894631258988677),(393,1026937276964864197),(394,954875284611965060),(395,1026932878649892996),(396,1026937276696404100),(397,7969822190145161576581),(399,8560190076241323565208),(401,14362935495),(402,9408924972110090674369),(403,89070240825423),(406,9297996750854388424757),(407,1053965472738410592),(410,7084387479601361166389),(411,17114833116),(412,626467483609491304544245030937),(413,7822284280641524047925),(415,139105000104165),(419,140204713058533),(423,2150158270771006118235229424582662),(424,138001595719744),(425,923326993851793540),(428,8523395679932774949014),(429,118210252177555),(430,1058434982672908420),(431,1135036313747824796),(432,128657491853447),(442,3579051188707129532436),(443,139653681987788),(446,1080978823225868432),(447,1148555906574164021),(448,8265006089482285785113),(449,72846304040972138493558980),(451,12396716473473078755344),(462,1008921229187940496),(463,1004400035360940166),(470,981902380739747986),(473,30528955996465789566951449),(476,3481897),(490,118761685926023),(508,56220954281838906400981132),(510,124259781009618),(517,623985859952257842552139849753),(541,1130534363924848806),(542,3579051196402905620505),(543,106115624018070),(553,1008928926708973726),(567,137454725931218),(602,1053962173263945860),(606,564568365581883697541063024665),(607,12953575568),(631,1135039063399366828),(643,1148555359705088175),(645,1080995317913796782),(646,1144046262788374702),(692,1085494519158710445),(693,2150158270771006118228631549427716),(694,17047486529),(695,1391681011582730300),(697,3726548583402078380068),(698,3547417),(699,11363577191111498047513),(700,1004422574141300882),(701,3394583759516248604680),(703,3449113),(705,3514649),(706,2072827),(707,3547421),(708,9408924974860010840240),(710,3449129),(711,66498890031626623264399396),(712,3547433),(713,3547437),(714,125906430894253),(715,131956428742752),(716,105015240040582),(719,855785095948386448),(720,3383611),(723,3252551),(724,128107467563177),(727,3514697),(729,8892402627796627103913),(730,17047486656),(732,4612172462718655692860),(733,1040450275608436883),(734,1531270607113986073),(736,70730204146716229030150216),(737,774708206148550700),(739,17047617633),(740,3449189),(741,619035913626986503558229409926),(744,1053962173263708200),(745,139648849559684),(746,1026909785281298532),(747,12101519022649973981192),(748,77077913200373681049804934),(751,3416421),(753,9408965504506669834352),(755,8781695141208057897161),(757,386269332112014665571836854288),(758,1053962173263609884),(759,126454710026372),(760,117658617004164),(762,1556615),(765,954852191243370580),(766,810737003167514676),(767,864780198695960640),(768,729666712316706840),(769,1134996176338190460),(774,1008895386771816544),(775,1139531664889217068),(780,118210252177567),(785,1053962173800874068),(797,837764099160416317),(800,140203907703006),(801,1130522268021588116),(803,7932969247589937578118),(812,121510733242538),(814,9408924974859943542985),(825,17114292394),(827,1053962173263740972),(833,1139541013222342768),(836,837768495126552637),(838,139649185104004),(840,1053962173263806516),(849,8634089657920746111004),(850,1139531664487456826),(855,131955623206996),(859,1067470223769706644),(862,1053962173263904832),(871,137454121836757),(872,1144052856702607413),(873,1148544912666878115),(875,1148547663124029610),(877,1130524467246309524),(878,76776124665504871040262301),(879,1148547113166889158),(880,10920927381589718278152),(882,70126147164364328548991108),(892,1135035763589218428),(897,9335119983066211024996),(898,486444289120182313),(900,1080992568060772464),(902,140200686059670),(932,15034138689),(933,117110337872029),(934,1531279404817883209),(935,8892371076208808763528),(936,1013405584475791494),(937,140202565394622),(938,9224214305103387164806),(939,9408852908468806017184),(940,3416373),(941,8892402627797767757969),(943,1139548160517742805),(944,3416405),(945,139104396042469),(946,3481957),(947,454900949786730532),(948,9224214298506116071558),(949,8302034752697057673373),(950,1013416030708703366),(952,1387141674136084521),(953,8707655931444088512657),(954,117110136406173),(956,1013405584475758726),(959,101165875511440),(961,999917878962200774),(962,3547445),(963,1148524020201029792),(964,1085497268072390820),(965,1071983720276500646),(966,117110337872019),(967,855776848201777286),(968,58336906516562834594365585),(969,17114833132),(970,139104999874717),(971,8302007727800892760212),(972,959351393092796563),(974,954858789118541908),(975,139105000005805),(976,101167217713299),(977,1148524020670529670),(978,139105000104109),(979,101167217844387),(980,869292046204256390),(982,1022439175701061830),(983,140200551514246),(984,131403183644834),(985,869295894897672342),(986,196269000269892),(988,106115691053190),(989,140204511707329),(991,1148557009375518910),(992,140204713017564),(993,8560329674634894188680),(994,139104999809221),(995,1076457628526428294),(996,101167217877155),(997,99517413482644),(998,1062977070912282820),(999,70730351774720264464679044),(1000,1135001668459929653),(1001,9297843596031196307480),(1002,869295894763405446),(1003,106115422945430),(1004,1085473625216385158),(1005,837764093053476917),(1006,131956428505153),(1007,16107962433),(1011,9335110950025413558412),(1012,9335025397028340605081),(1013,1040437627063500934),(1014,9408852905719020109974),(1015,1148555359034204350),(1017,1277980),(1018,9297996750854388424749),(1019,8892235968219517862033),(1020,137451504263341),(1021,8523395679382683590806),(1023,137451504132253),(1025,1387155418501259289),(1026,70126220906306276448059542),(1027,77078356138428424200396934),(1029,1387144423317872676),(1030,1040449725517078681),(1031,631424986791640940076630130822),(1032,106114214764678),(1034,1148555360108077249),(1036,1085496718383685828),(1037,8302025743848535761049),(1038,1148555359906701531),(1039,869295894830407824),(1041,1013430327178879174),(1043,596757224787533725053115506864),(1044,9408924951217289035910),(1045,71939646596774211337511113),(1046,1040457422299799716),(1047,579424855127228824541048578196),(1048,106115422945446),(1049,869299193029795985),(1050,544759510605740353169678114956),(1051,1040457422434017446),(1053,17047617601),(1054,118209849376921),(1055,3984951627468992200772),(1059,118209849376915),(1060,128655344099495),(1062,195728975372324),(1063,8707786537483153735837),(1065,1144032516946600089),(1066,10330505466592283009044),(1068,76473192162267170082390080),(1071,9408974522701309378684),(1072,9408924972660920434854),(1074,118210252177561),(1075,9224335911641188335767),(1076,13134568224771998818340),(1077,1022435877098930329),(1078,2924841),(1080,454910296172298260),(1081,17047224417),(1082,12148088996),(1083,1144053408404865052),(1084,9371959387881564774453),(1085,67707963425188350933532820),(1086,626465367583514641421160349844),(1088,414377898989232148),(1089,137454457340067),(1090,9408924972110828871878),(1091,1148555360108077215),(1092,16980287645),(1093,8117346601489669456017),(1095,101167217746067),(1098,1139543212379906244),(1099,137453047685283),(1100,1603336998385950756),(1102,1148550411634647238),(1103,127005942423702),(1104,1040435979876638870),(1106,1026938374327705637),(1107,1445708812404367385),(1108,4612172457768705761316),(1109,963871486468358293),(1110,140200081875097),(1113,8302034751047320469649),(1116,1603340847750160425),(1118,1144041311294373928),(1119,17047617661),(1120,1085498365838729361),(1121,9408924974308643963053),(1122,180876441321508),(1125,123158255886432),(1126,1148555356886466694),(1127,9408924972660920205502),(1128,3726571104149598142472),(1132,9408924972660920205478),(1133,8412471985915394564120),(1134,1085498366912733360),(1135,131954281259072),(1137,129205368479917),(1138,1139548160450666716),(1139,1144046262788374719),(1140,1062976521022054601),(1141,623990696393869967764188733465),(1142,828761848849531013),(1143,1125988977083465860),(1144,1085496718316462281),(1145,12953493652),(1146,864785694038827049),(1147,139103321694293),(1148,140200685994144),(1149,8892344075504718553248),(1150,9335119974268373172288),(1151,10920675176161690656776),(1152,1139548708125802560),(1153,1139548160853319900),(1154,2072796),(1155,140200686035110),(1156,9408924976504311513222),(1158,1148556459619770492),(1162,1062976521022021796),(1163,8264956585624875040796),(1164,130857454854307),(1165,1085498367583789219),(1167,1040454672580345928),(1168,9372031477911665770568),(1169,84627943648315082530856985),(1170,9408965510004294680710),(1171,1603350193598996521),(1173,9408852906269715636422),(1174,99516943638678),(1176,8892344072205713907872),(1178,564567156804165031984178462917),(1179,15034138816),(1180,1126004372997906579),(1181,623997344674162589130818617468),(1182,139104396026076),(1183,127008962560169),(1184,13171304057792448725017),(1185,486444291267928132),(1186,16980336853),(1187,137454725947602),(1188,990910679707459780),(1189,12544240880419003080729),(1190,127006345027734),(1194,68614657803417266240544902),(1195,8302007727800892956829),(1196,1148555359906701527),(1197,1085496718383702182),(1199,12482781242),(1201,118208842743961),(1202,127008022798489),(1203,131953878114362),(1204,16980386005),(1205,1148555359436677295),(1206,17047715905),(1208,118211795796121),(1209,125906430894243),(1210,140202900938967),(1211,8781690628810659405990),(1215,127005942374550),(1216,140202833830078),(1217,117658147291287),(1220,1148550409084166319),(1221,139105000054957),(1222,544758907139085341769740632196),(1224,16980590685),(1225,990909029164441747),(1226,137454994415826),(1227,8560118009301034123397),(1228,140200082006185),(1229,1507463),(1230,68916741670855888258367620),(1231,15436873793),(1232,64383085249239957564981382),(1233,9408965508355631825110),(1234,9224389970231692001426),(1235,17114710203),(1236,8117409651884117090444),(1237,122060220711059),(1238,941344691298836612),(1239,9297974259800998035580),(1240,139105000055013),(1241,1126029112009662618),(1242,828761848581095557),(1243,828761848581136517),(1244,628940037776913479627451900052),(1245,9408852908468738457753),(1247,9408911461862038094017),(1248,139105000104171),(1249,120409275457693),(1250,137454457495762),(1251,16175194347),(1252,37782658519637950900699181),(1253,9335137999664684048585),(1254,123158188589096),(1255,8486502191235264479382),(1256,1085498367650930864),(1257,16980590797),(1259,140202900865211),(1260,959366238043398301),(1261,138551350796352),(1263,138553499058272),(1265,16913268801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369359,get4 s2369359 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369359 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252c36288950459 0x37a022c5bd05f2 0xfc24d854b005a 0x1ae4255832112ee) (w 0x16743608113008a 0xce41c088030ace 0x5c0d681a3016a 0xfc2b3840a807f)) (q (w 0x1b1a01fc1a3038e 0xfe01f80458ace 0x238c2fa82050c19 0xb5449c81a90522) (w 0x192c398867d0d56 0xaac15682a9052a 0x12f206fc6c306fe 0x25dc24c86ed08da))) (q (q (w 0x37c3ef84a909fe 0x1b0c396871f035a 0x71c05a8017007e 0x17ba06fc30b007f) (w 0x23320d1c00b0006 0x68c18481c78a4e 0x37c1658275034e 0xfe00b80b5007e)) (q (w 0xb043f3839106ed 0x41c08185d3031e 0x5541178053023a 0x1acc16181a90eaa) (w 0xa5432988770d0e 0x185c36682ab0552 0x18f205ac53908ae 0x37e19a82ab052a)))) (q (q (q (w 0x1fbc16a833b11ee 0x2d41bf80e90176 0xfc00b80d30a72 0x1b0415680e8816b) (w 0x47619686ca81d3 0x47411082ad0d41 0xb543f7411d8486 0xdfc074811d0353)) (q (w 0x5c06980b50da2 0x6a435640b5807e 0xfc1bf86c7052a 0x2d605a87410e46) (w 0xe84292847512a9 0x2202074c42507b6 0x81638e80971322 0xdda074c0e904d9))) (q (q (w 0xcf441184b70712 0xf84255832112ee 0xfc07482048443 0x185c00b81ad016a) (w 0x16ec06d40e98e52 0x6144e2847505e2 0xf6c1d086cf1292 0x1ca430b803f084a)) (q (w 0x1354473849881b7 0x1cec252846d127a 0x14f411086f51296 0x101c08985bd05f2) (w 0x25c40188810b3a 0xfc07480db0e3a 0x1ca400b81ad016a 0x11cc24f40e98b0a))))) (q (q (q (q (w 0x159436042058a0a 0xc2605d803e8443 0x7fc185c5650e49 0x7fe29c80170d82) (w 0x12ac19087ad0935 0x159438c432d87c2 0x101c19b43358d7e 0x13fc19a80971102)) (q (w 0xc240ff84470a9a 0x2d401f80e90a4e 0x3a44b686cc81d3 0xc2621d895883ff) (w 0x1c9a19cc4a911b1 0x105c0de433b8ab6 0x126448c847312aa 0x6f61ed83a107aa))) (q (q (w 0x23404887970ca1 0x11921c0c3a107b6 0x4e409d8651084e 0x9242ce858301aa) (w 0xe841e980c30702 0x156c01f844707b6 0x12a446f42498676 0x6f636081ad037a)) (q (w 0x6f41c0c4ff11bd 0x111c1ed83a107a6 0x5c12486c10d96 0x7fc07480b5007e) (w 0x127c2d48498837b 0xc2625483088493 0xcb43c5855b11d5 0x5c01f833b088e)))) (q (q (q (w 0xe362b287428713 0xe2427f83918ab6 0x1e2a1c4c017035a 0x1ae44a586c50702) (w 0x111c2ce832d0226 0x1afc36086cb1006 0x3a40ff81bd0712 0x2d401f8017035a)) (q (w 0x6f627f830881d3 0x142a0ffc5270a99 0x22041a3840711ca 0x1fbc38b82d7012e) (w 0x2d429380bb03fe 0xfc3a08723088e 0x156c39f430981d2 0x3a43638309065b))) (q (q (w 0x1b1c2af873c8613 0xfc3a080bb0e7e 0x105c413434781d2 0x12c41ca822908c6) (w 0xf4c17780cf068e 0xf6c1d0878307aa 0x1d043918447002e 0x1cf21a3c0e9007e)) (q (w 0x111c23183950aca 0x44c4a586ef07c2 0x200c440859d080e 0x1cd41a38717012e) (w 0x1c8c3a086c70612 0x25e01f80b501d2 0x191c3b682390f0d 0x89c03840b59332)))))) (q (q (q (q (q (w 0x3a613a81ad108e 0x185c14f88110ca5 0x1cec0e486f48473 0x185c113823901d2) (w 0x20c435980d30e52 0x25c13a8741035a 0x161406d40e9802e 0x36e074871d0e82)) (q (w 0x265c024807b08d1 0xf4c06787a90e9e 0xc7c3b68275035a 0xdda024c2270952) (w 0x1db402489310886 0x1d14254895b063e 0xe8406d87470aae 0x89c074871d07b6))) (q (q (w 0x185c3a08729035a 0x25c01f801701a6 0x33e04b82e90093 0x9d40d381a30169) (w 0x12406787230596 0x5e00b803f012e 0x188201fc44d0aa1 0x1b7434340498fa6)) (q (w 0x15044e9853f0ca6 0x14a4295830c812f 0x2d621286cf1292 0x1ba067c279113d) (w 0xbec3b340db8086 0x1ebc3c740e982fa 0x9742aa41a39336 0x726298830c834f)))) (q (q (q (w 0x225419183330cb9 0x145a113c89d09b6 0x1de445942398102 0xe540ad8468853f) (w 0xe8429081f3124a 0x111c1eb82ef07a6 0x68a0f9c0c907c6 0x15241e942e984f2)) (q (w 0x2262184c52104ce 0x4c2ea431f90da 0x221a3c0090022 0x4430043818a0a) (w 0x1f14040839c8713 0x22542f385150a2e 0x1532040c46d0942 0x1d321dac531089a))) (q (q (w 0x51c03743d1880e 0x7a40fc440b82b2 0xcc04680ea83d3 0x16bc0898331076e) (w 0x10de2998938876f 0x179c021820f00dd 0x10e23684a3106e 0x31a01fc531007d)) (q (w 0x22b411540c7835a 0x10ee13c88a0841f 0x174a220c0cf0cd5 0x16143c4802500c2) (w 0x110e23684db112a 0x110c3e280070629 0x11b405a88950b0a 0xc0c194896d016b))))) (q (q (q (q (w 0x1ca425088730e66 0xc0e0c687450d9a 0x10a420c80090d19 0x129c2dd88f1100a) (w 0x115c39486f51242 0x1a1c04189b88653 0x257c046865310ee 0x15cc43882ab0552)) (q (w 0x1c7419482fb0ece 0x18e439480c90436 0x16d422b86cd002e 0x1cec0be818d0e8a) (w 0x20e366896d0606 0x6bc29283c70935 0x63623684a10886 0x20c10dc3e30ad9))) (q (q (w 0x18e436689650cd6 0x194a041c729002e 0x27c04d871d06ea 0x1acc39982690d1a) (w 0x1ca406482770fae 0x26e04680170c72 0x32404f868d04d1 0xb2430c43038e52)) (q (w 0x1f5434342c984ee 0x1f5c3598617053a 0x1ca406480f30066 0xa7600b863904ee) (w 0x2d440d80c10e8d 0x12c03d829d0e8a 0x3cc16e86170086 0xb240da83030e3a)))) (q (q (q (w 0x9dc18d80ef0136 0x18e439480830192 0x1ecc06d4043802e 0x6ec44c81a50dea) (w 0x92c2cd83b90eca 0xb24021873b02fa 0x23407980330c2e 0xc6c07783030e3a)) (q (w 0x20c13b87290192 0x1ee2019c0170c72 0xcc335843b0082 0x1ca4064861701e6) (w 0x5c31c808304ee 0x36406e818c8067 0xf8c39985590e8e 0x1ca401983df0e3a))) (q (q (w 0x1d32021c0170c72 0x173408983b708b2 0x1cec0be82fb1132 0x20c13b80c90086) (w 0xf9437a83df0e3a 0x1ca401983e30e66 0x9dc45e80170c72 0x18e439480c90106)) (q (w 0x2bc1814033802e 0x394181404381ca 0xf4c22f83bf030a 0x1ee39480c90742) (w 0x1d1c2b280b50e89 0x1ec38e809905c6 0x6c43668729106e 0x54432986170ef2))))))) (q (q (q (q (q (q (w 0x5c31c80330b6a 0x117c02183c480f7 0x1ca406483a107a6 0x127c108826c8087) (w 0x1bd442983210a46 0xbe4021871d05f6 0x1ec39d817d0ece 0x16d43bc88790362)) (q (w 0x18e439480c90c2e 0x1eca021c033002e 0x1ee13b840b0362 0x1ec366821b0085) (w 0x185c39480c90066 0x32422080170c72 0xce00b86390e52 0x5c021c5670c5d))) (q (q (w 0x26e2ad86368107 0x98418440b58176 0x12844ac84990aa6 0x111c2b2863509fe) (w 0x1884019846d0106 0x18b40da82430506 0x87c31a40bb802e 0x187c16a87bf04ca)) (q (w 0x1644123880b0092 0xa0c31080330f0a 0x12600b81b50486 0x10e00b80430c41) (w 0xe0c060c5650c69 0x188444c86250642 0x1242e7848105f2 0x2ec31881b511b6)))) (q (q (q (w 0x12600b862d0086 0x10c02480b50c55 0x10e01980170c42 0x13fc024c4db0101) (w 0xe40a680ec8103 0x1cba05ac755014e 0x149c2b385650102 0xf400440818066)) (q (w 0x6bc22882f500de 0x1b7c1d3802f0362 0x16ec251883706b2 0xf60648321101a) (w 0x2ee49b808113c5 0x1b0c2b187630d91 0x2ec36189db0176 0x36601781568177))) (q (q (w 0x192a072c2d50f7d 0xaac2b387150fd2 0xcba076c7490086 0x93c226842f128e) (w 0x1c540be83a107a6 0x149c06485670e56 0x2ec02180ed0066 0x1fca076c9e30e92)) (q (w 0x2d430640f38556 0xb540c085f5086e 0x3cc2b3867d0d56 0x149c29c82a9052a) (w 0x1f7a05ac0c90066 0x1bb448f886b110a 0x1cac0be876705f6 0x10c01980b50ace))))) (q (q (q (q (w 0x278c07687490176 0x8c40ed85ca816b 0x113421782b505aa 0xf4c2c7863f01be) (w 0x3241d087e907aa 0x8b206fc5270d82 0x3b6190886b110a 0x1b0c02186c10066)) (q (w 0xed447e40f3816a 0x101c364854509fe 0x1734089874d0ac6 0x1afc07986b91132) (w 0x1b04021803301be 0x2d4362817d0d86 0x220c17940df8176 0x25c41e080af013e))) (q (q (w 0x1ae204fc5270742 0x27c35f82fb01da 0xcc06f876705f2 0x5f436186c10086) (w 0x276c05d80b50d8a 0x83204fc0b50d86 0xb540e7898109da 0x19ec354842d03e2)) (q (w 0x1a8c35240af8c92 0xa5415582d50fb6 0x153428285270fde 0xaa414a80af088e) (w 0x2d601985270556 0x2ee01982270615 0x131405d87050e41 0x2d401985270ebe)))) (q (q (q (w 0x159402340df813e 0x5f43b382fb0dd6 0x37c38980bb0e42 0x27c05a85390066) (w 0x10a400487ce808f 0xe9c01887791376 0x2d622383d307ae 0x153428285090192)) (q (w 0xcc2938047088e 0x1492023c09f0086 0xb5c2aa40bb8746 0x54c1c840df8a12) (w 0x111c06483d30a42 0x4a076c0330676 0x27a079c52f0a62 0x11e021804701da))) (q (q (w 0x111c0ff85050169 0x3b62ab86ca816b 0x54c06f86c9016a 0x111c06483d30a42) (w 0x10c04f80470d82 0x2bc39340438066 0xab415582a9052a 0x1c842b28018808f)) (q (w 0x1c4c375804701d2 0x18b449b83e907d6 0x10c01980170d82 0x1f7c07286aa8033) (w 0x11e14a80330ace 0xd9c1b68051004d 0x15c05380091116 0x1d5407f81070072)))))) (q (q (q (q (q (w 0x19cc47182911276 0xc140ca861305aa 0xab40418047023a 0x18d201cc03306fe) (w 0x20400c404789fe 0x1c5407486ec8103 0x18bc39583df07ca 0x10c0408567002e)) (q (w 0xe64f180390032 0x17342a2811307a1 0x2274362817d1132 0xed42a688fd0792) (w 0x149c2b186c909fe 0xf7c35f86c30066 0x5c31083e50d72 0x276c01c80190086))) (q (q (w 0x30201cc0390d86 0x188404d852702a6 0x10c00c803907c6 0x233200cc033002e) (w 0x18b4165827704c6 0xcc00c8527002e 0x2400983888073 0xb2c0db803f13a6)) (q (w 0xcc00c8527002e 0x98c0e340398072 0xe401fc2cb04ee 0x18d201cc0330032) (w 0x10e31788150ac6 0x2062f185630e3d 0x20e31785590c6d 0x26e38f85590e4d)))) (q (q (q (w 0x98c064807b05cd 0x6401982cb04ee 0xe404d80170106 0x1fbc1f1830880f7) (w 0x11c2a9409f8192 0x18b431b84470aae 0x1c9c2ab8724808f 0x98c175820f013e)) (q (w 0xb2c023827702ba 0x5c00c807b0072 0xf9401e40198066 0x10c2b386208073) (w 0x33c4e6403d8c5e 0x10e00c89370192 0x10ec33385630cc5 0x20416588150192))) (q (q (w 0x6400b803d0086 0x26c01ec0330a4e 0x1ee165843e808f 0x10ec33485590cc5) (w 0x20c02180c90596 0x640198017008e 0x155c334403d807a 0x54c06f8667016a)) (q (w 0x111c1f183d30a42 0x5c30d86610192 0x6601e80190066 0x13fc254875b0345) (w 0x20cc174404384f2 0x10c39282210596 0xf401980170c5a 0x159431040438032))))) (q (q (q (q (w 0x5c31a8017008f 0x10c15081ad037a 0x258c019803d0032 0x6600c81ad0086) (w 0x3243a0807b008a 0x6439180170c66 0x84414f87ae8067 0xf5c01881ff0fde)) (q (w 0x3241f183d30a42 0xbbc0f9803d888e 0x111c1f183d70062 0x18cc06480330e5a) (w 0x5c00c87230e82 0x23ba00cc69f002f 0x1e22019c0a50172 0x225426d8315004a))) (q (q (w 0x1a2408e869c8087 0xbec3b083b080f7 0x1a74158866c8103 0xdb402140838fa2) (w 0x27405685fe8087 0xa3c10381b28137 0xac06d409f84da 0x29e21a83768057)) (q (w 0xcba057c22503f9 0x274c39784d10842 0x17c205ac53f0a82 0x17fa060c1830322) (w 0x1832067c1830322 0x23ba06dc1830322 0x1dc3bf40df82d2 0x324072c0f101de)))) (q (q (q (w 0x3be20083ac81d3 0xf02078c41d10b1 0xc5a083c99d004a 0x10740e5401f803e) (w 0x5360cb8258823b 0x57608189b30021 0x23b20bec4d10c45 0x4bc0854181815a)) (q (w 0x4be20e830c8217 0x636342829b0cdd 0x42e147810b0525 0x18320d1c9351291) (w 0x36c12d41b38f42 0x27405685d2836b 0x6f626883768377 0xc1c41682230781))) (q (q (w 0x2b40cd825a8397 0x7c62768542839f 0x10e48180431129 0x7ce21a84210d79) (w 0x1b820ffc4ed0d79 0x9c412a4207842e 0x79626081e4841f 0x86e0c881830029)) (q (w 0x87e1d480cd07a5 0x223c01081870c05 0xcba111c25304aa 0x66c00a422d89a6) (w 0xbf41d842318316 0x5b417b42438826 0x92e214853c848f 0x12c411481cd00dd)))))))) (q (q (q (q (q (q (q (w 0x32c07e808a839b 0x7340d581c48117 0x42065c4b10452 0x10ac0aec15d0a6a) (w 0x14dc0ae41ab8836 0x57602c80530ed2 0x71608181ab0235 0x73600880090b81)) (q (w 0x27a127c4c50a29 0x24c06a409f90ce 0xdc400f42638276 0x476212811c803f) (w 0x1e4203dc2dd00f5 0x194028429382b2 0x4c477405186aa 0x22407742958012))) (q (q (w 0x3be1f083588113 0x70214ec271113d 0x94178429f84e2 0x2e405280148543) (w 0xaae0c2898c8553 0xab605c80a50c19 0x912164c4dd0911 0xc0425a40918122)) (q (w 0x21920c2c185077a 0xc300424584e6 0x10241d842e38016 0xc0e00880bc85fb) (w 0x6360c682b10fe9 0xc02b8197015d 0x26a40ae81c4815f 0x11ea0aec00b0142)))) (q (q (q (w 0x5de17e848102ee 0x1fba065c2710195 0x1a1c33e867b0a66 0x1b54302834e838b) (w 0x2cc0cd825885fb 0x536059814c860b 0x1d44037842b0281 0x5060ef81e10026)) (q (w 0x24220efc3ff0af1 0x7862a8854f0896 0x111c29087ed139d 0x1d4421580f68613) (w 0x119c28187508653 0xd3e1c7842b0aa6 0xd3c27f802d0611 0x1462184c4470aa6))) (q (q (w 0xd662258547044a 0x1dca17ec6fb05f9 0x1461c984e500a2 0xfe21b8c29f0e7d) (w 0x10ac398437582ca 0x24342a9437f8ca2 0xaf43a189e3088e 0x156c39385650ab6)) (q (w 0xa5600882948707 0x1f7c2b387bf0e59 0xe0c15e80dd0fde 0x138421487c08713) (w 0x13ec49b8981041a 0xc2c06e82dd0a9e 0xe0e15e83830712 0xa521c4c14d1275))))) (q (q (q (q (w 0x14fc25b829586c2 0x153c2a0875313a6 0x9b40f289d68753 0xa441c489830112) (w 0x139c3e64089851e 0x37429f41e58f8a 0xe261c1855b0e8e 0xddc2b284d10e89)) (q (w 0xe242a089d30832 0xe0c2ad874701ba 0x25a1c1c3830ada 0x6f204bc2970532) (w 0x10ac47d41bd8832 0xa5e2a684fb052a 0x217a1c4c37308cd 0xc263f789810612))) (q (q (w 0xd6214bc52f052d 0x20d21acc38f09ca 0x83202ac42b00aa 0xd5402a43b78a5e) (w 0x106c14b86f880ab 0x1ebc3a8832901ee 0x111c1c8830905ae 0x194439389e30c26)) (q (w 0x12b428a40f78ab6 0x6ac0ae429789ba 0x5c34c41038206 0x6ae00b869482bb) (w 0x156c184c0170d39 0xee62b2864e8653 0xf1607b88f70fe5 0x1a0c38184d10e6d)))) (q (q (q (w 0xcbc268872e878f 0xa5426887de8793 0x150429f89d30842 0x1fcc1e280f701ba) (w 0x14542cc838881ef 0x13fc25489d10aa6 0x13841254389871e 0xf1626886d68497)) (q (w 0x101417789ab0211 0xe9c0a9844705c2 0x54c39f42e18832 0x1ebc0f041538ab6) (w 0x1d0c0a9872683c3 0x3bc37941538ab6 0x15fc13189230186 0x1a1410b82df0b4a))) (q (q (w 0x154c33487af1182 0x111c19684ff0712 0x1be4309813b0706 0x1c9c2ad85310a5e) (w 0x3dc2ad874302a6 0xb5416c82e081df 0x111c32082950fde 0x37439181538496)) (q (w 0xb8607b810f01de 0x153422289c10419 0x92c0a982e109fe 0x3bc06e80f7021e) (w 0xb8606e89d282a7 0x4244d5849512e9 0x1c2420c83a7080a 0xb5439e850505c2)))))) (q (q (q (q (q (w 0x111c3f7854d05b2 0x1c9406e80f7021e 0x3be2b280ef02a6 0x152c1f988dd0871) (w 0xf241da871e8213 0x153408487c109c2 0x159c4cf87bf09fe 0xe0c1d782df0426)) (q (w 0x278c06e813b021e 0x42607b80ef0fbe 0x131426d88b90e55 0xe6411285150cfa) (w 0x248c376880f094e 0x15dc34a829d0cc6 0xb5c16a87af0d56 0x267c3df84ff110e))) (q (q (w 0x15fc30582630186 0x169445387590bbe 0x3743ef81090b46 0x159407b80ef13c6) (w 0x14fc0de854081df 0x159439987450496 0x156c3a380dd0ace 0x63c01340ef81de)) (q (w 0xdbc16081150076 0x1bc11781a106d2 0x77434880ff00ae 0x270c14885fd03ae) (w 0x2fc2f98939051e 0xee2288554804f 0x3430982b10b85 0x269207bc00b0006)))) (q (q (q (w 0xb5414789c302e2 0x2cc05088ef0352 0x3fe07780f7075e 0xac42aa84470111) (w 0x7144e181410f62 0x115c16a86730ffe 0xebc06980ff01ee 0xb406c408981de)) (q (w 0x2fc0a6810311de 0x1cc08d40898112 0x2244f14073823e 0x20c16a80268113) (w 0x1a42013c08901de 0x270c11285fd00a2 0x1ffc471859f1272 0x1a6c3fc82d50ce6))) (q (q (w 0x2fc01382830aca 0x34c04480830be6 0x9e00b80ef05ba 0x230c37c84450ed5) (w 0x55411b839b00aa 0x278c1c881e100ca 0x1ec0c6855b0c26 0x27a013c0ef004e)) (q (w 0x76c3f7854f09fe 0xb541b8405185aa 0x1444f140558d3a 0x1a1402a85650e86) (w 0x34c2ad8651055e 0x3bc16e8027032a 0xacc14d863c80a3 0x1ac414c865080ab))))) (q (q (q (q (w 0x3bc013805100aa 0x4642158164804f 0x21241368087023e 0x944033806d0412) (w 0x213c08881f9135e 0xd641a7405180b2 0x14411282d913c6 0xb742b2874309ca)) (q (w 0x14bc37c86130a66 0xa6432882230a62 0x1ec0c6855b0d62 0x3bc06980270a66) (w 0x37416a83a8804f 0x5c3364051804e 0x3742b380b480ab 0x1662b2802711ee))) (q (q (w 0x1ba03dc44f0201 0xee2041c11100a6 0x1e9407789670532 0x16431d802701ba) (w 0x1d1a013c0ef00a2 0x15b4013855b11ee 0x1e9441d4051804e 0x1d1c15786870586)) (q (w 0x3bc02886530566 0x37404b4051804e 0x144359829b0e8e 0x24aa013c02701de) (w 0x1fc0b0405187b6 0x2260d6833880b3 0x1d5a04bc30d0591 0x49c02c409f87b6)))) (q (q (q (w 0xe841e9809f08c6 0x255a02cc3db088e 0xc8a04fc3a107b6 0x2243d788470fee) (w 0x992044c29f035a 0x5a413240b584de 0x34e2938794817f 0x36612b827307e1)) (q (w 0x14c418b84850a49 0x14c420240ef86aa 0x3fe05b820e81ef 0xbc2080c52f128d) (w 0x5940318073020a 0x1c22039c29500f6 0x14c444286bd0aca 0x9418080730a3e))) (q (q (w 0x8cc08083c30432 0x1d2c13980b70312 0x20ba039c1010eea 0x2dc080807307e2) (w 0xbc2039c74b04e6 0x38a03dc0690116 0x22e03682d9024e 0x69a039c0730e45)) (q (w 0x2439182050a0a 0x19417a8453061e 0xe8c1d2852100c6 0x1d2c1f8832300e6) (w 0x1554187838081c7 0xb64095808b05ea 0xe8c1d2852100d2 0x22c07181648117))))))) (q (q (q (q (q (q (w 0x1cc07f818907e2 0x4044f186c680e7 0x107c21880090117 0x1cc43d887d0742) (w 0xc00380250ea2 0xb5c13980b70312 0xc8c102872281c7 0x3cc00985250742)) (q (w 0x1d4443d841f0862 0x2dc0cf800d02da 0x97416b827301fe 0x15241ec410381c6) (w 0xe843cc82f311de 0x21ec0398063022e 0x9cc05b818902ca 0x2764071825f05b2))) (q (q (w 0x156c2fc40738206 0x1d4406981038c26 0x1ce16b818900e6 0x3c2cc81e9033d) (w 0xdbc08f810d0016 0xc5c1aa83570862 0x2dc0718073003e 0xb6416b82d501fe)) (q (w 0x34e4f186c080e7 0x20b40c5819b05e5 0xfe4039854e81c7 0x149425d84c10ce6) (w 0x107c004801d0a5e 0x2dc3a587750862 0x426079889681ff 0xf74002806501fd)))) (q (q (q (w 0x9405b83a10782 0xec1ba40658eea 0x130433980650f5e 0x6241d085250976) (w 0x1405b81d9084e 0x14bc3ba801d0006 0xee218841f0012 0xa542a685050e45)) (q (w 0x107c21384530862 0x10c420f83b680cb 0x9b400e80de81ff 0x4c409a81190f32) (w 0x1a416c85510256 0x1dd405b80ff00ca 0x48c2ad86bc803b 0x10c420f810f0a5e))) (q (q (w 0x11bc01d85ee80cb 0x62403282950202 0x741d08109083e 0x4201dc4310eea) (w 0x741d0803b0116 0x107c21384330312 0x9c44da401d8862 0x1960c480d28077)) (q (w 0x91a045c5610c19 0x275c49c85f5004a 0xf0c16a85330eea 0x20a069c01d016e) (w 0x5942fa806700fa 0x2dc090819f00e6 0x9cc138801d0312 0x1ec1ab86b704b2))))) (q (q (q (q (w 0xefc1ee801f062e 0x34c00e80b70786 0x962039c0650742 0x2dc1e18073004a) (w 0x1ce03283a1003a 0x47c09081250219 0x3c003831706aa 0xf7400f80d300e6)) (q (w 0x1941d083c3077e 0x1b02003c01d016e 0x624003809f0676 0x1960c582f4800f) (w 0x24e406983050bea 0x1ce16a85330eea 0x14841d2830511dd 0x33422280d880f7))) (q (q (w 0x3bc082879901ee 0xc1c18882f1061a 0x1ec1e183bf047a 0x1c081801d016e) (w 0x724292407b8312 0x79a041c3c3047a 0x5cc102849f0416 0x11c441681af0646)) (q (w 0x62c04183a10e46 0x664039807b08e2 0x1e00e80b7000e 0x1e003801d066d) (w 0x95200ec19b00c9 0x33a003c0b7000e 0x14ac47e4065814a 0x1ce21285450a82)))) (q (q (q (w 0x16636080590d99 0x14ec2f085c9124d 0x133415d8059080e 0x195c31f80730d96) (w 0x14a429240598d8a 0x7b203dc35f00e7 0x13400081d1042a 0x14ec2f285870b26)) (q (w 0x1b2a000c2a3099a 0x1ad403d800101e2 0x4f432b85f70d76 0x101c310863f0d86) (w 0x1ee1a8810a809b 0xeec02686a10cb2 0x1362ff8167011a 0x1b1c36683a30da5))) (q (q (w 0xcdc366407b80f6 0x1b2c20780008107 0x13403d86a10106 0x1ad402c86c3027a) (w 0x188404685f70d76 0x195c05b863f0162 0x1b1405285ff02ce 0x448280ec8003)) (q (w 0x5ac0b681870ce2 0x19405285ff0316 0x1af2026c1750042 0x3b4217841d00e6) (w 0x19c4000804d0776 0x62c0c3816b02da 0x5d405280650bfe 0x5c34540018042)))))) (q (q (q (q (q (w 0x482000c001009b 0x2bc02b82d1024a 0x196298881c80b3 0x1ce31f84d103e5) (w 0x7fa03dc0790681 0x824261408389b2 0x2be00b85f2813f 0x1a4a041c0830ce1)) (q (w 0x14bc28340cd802e 0x14bc4ca854e81a7 0x37e165824481b3 0x3be26784dd0011) (w 0x1b1a07bc0b103b1 0x1cb207fc73f0ab6 0x1b1c196804512d2 0xf5c01e82ee8203))) (q (q (w 0x1c8c06483e3088e 0x1d04022872d01fe 0x40438b80270c66 0xb2c3a0403d8d8e) (w 0x9bc12980bf008b 0x1141ad40ff807a 0xf413780210bde 0x23cc01e80e701fe)) (q (w 0x1adc279403d807a 0xf601e8722808b 0x572048c0370121 0x1e4075403d807a) (w 0x3c0ef829081d7 0x3fc3d8828e81ff 0x3fe299854f0aa2 0x406266856f0ee1)))) (q (q (q (w 0xb40fb81570c2d 0x1ac0348063005e 0x1e74028808a8207 0x9bc2ff82db004e) (w 0x24b4136899b05c6 0x34001802d0016 0x1a40318031005e 0x2bc081828500d6)) (q (w 0x266a018c6070c26 0x17e4028c0af04de 0x1a64b4803080c7 0x1614035c8150079) (w 0x158c2fc86110ba6 0x2c034860d0ace 0x1a6018800d0006 0xd82031c56500c5))) (q (q (w 0xb2c27d89810496 0xc00585d30f76 0x13fc01e408b801a 0x17a449680ae8207) (w 0x184404585ff004e 0xc4017802d00c6 0x2c00180690bf6 0xb60188585001a)) (q (w 0x183402885670bfd 0x34001800b005a 0x2e27f80648007 0xf2006c4cf0a29) (w 0x1d3c01e402d8942 0xc6236803c805f 0xf2028c4730079 0x126c01e4063892e))))) (q (q (q (q (w 0x1a624e803c80cb 0xf2045c49f0079 0x128c01e40af894e 0x426254803c820b) (w 0xf2085c1ad0079 0x141401e410d88ea 0x456284803c8223 0xf208bc5010079)) (q (w 0x6bc01e41198642 0x48e0d8803c823f 0xf2092c8370079 0x220c01e412b905a) (w 0x4ee48c803c8263 0xf20a0c91b0079 0x245401e414d8b12 0x55e474803c82a7))) (q (q (w 0xf20aec7eb0079 0x201c01e4165913a 0x5ae3e1803c82cf 0xf20b6c8950079) (w 0x23c401e41718f7e 0x63e4a6803c831b 0xf20cac8cf0079 0x15a401e41998bce)) (q (w 0x69e4b5803c8343 0xf20d4c7fb0079 0x1c401e41ad937e 0x6be124803c80e3) (w 0xf20d8c3250079 0x271401e41bd844e 0x726135803c838b 0xf20e8c65d0079)))) (q (q (q (w 0x12401e41b7836e 0xe601c803c8093 0xf2063c0c70079 0x10c01e41d792fe) (w 0x72e0e5803c8087 0xf20edc93f0079 0xa7c01e41c18382 0x77e14e803c83bb)) (q (w 0xf20f0c82b0079 0xf1401e41e583ca 0x7b6430803c83d3 0xf2044c0890079) (w 0x2c01e40e381c6 0xae42b7824c8017 0x23ba01ec4150132 0x174c04cc0030a4e))) (q (q (w 0x23ba0f9c55b0c06 0x5c34d41f78006 0x1be001806e83f3 0x8aa0ffc003073d) (w 0xc3e342058006 0x82e00182248413 0x1e8a10ac0030bb1 0xc3d742198006)) (q (w 0x89600185988447 0xbd2113c00306a5 0xc1ae422b8006 0x8ce00182f6845f) (w 0x1f6211bc00305e1 0xc114423d8006 0x576001815c8453 0x50a0b3c00302cd))))))))) (q (q (q (q (q (q (q (q (w 0xc41441438006 0xce0018032848b 0x102a123c0031199 0xc06342498006) (w 0x71e00181c6818f 0x72a125c0031341 0xc15541cb8006 0x32e00180ca849b)) (q (w 0x222128c0030541 0xc00e40898006 0x760f584ee8007 0x804093807d00dd) (w 0x9e40e0407d85ce 0xbb411f84be824f 0x12fa100c27705ce 0x92211fc1c10082))) (q (q (w 0x92610082e5058e 0x12608180490379 0x1cca0c2c11d0309 0x9ec39881bd838e) (w 0x6ca12ec0170d2a 0x6ce00b8695015a 0xec30680890e65 0x9c38a82ad0e5e)) (q (w 0x1a5412e86c30c5e 0x5c34a87a7002e 0xee00b869504e2 0x1b0a034c10900d1) (w 0xee01d825d0aca 0x1e9c3d081b30369 0x22600b869504fe 0xea0d9c0c90e3d)))) (q (q (q (w 0x40c2a6403b8112 0x18bc01387148113 0x5c34a828b000e 0x13ec0c689a2800f) (w 0x1cc4293811d083a 0x47442687c0823b 0x177c2c681ef0dda 0x5ec39885a30b4a)) (q (w 0x5c208ec03b0cc6 0x1f7c08e82df057a 0x85c013813f0e2a 0xabc398803b0cc6) (w 0x1e39980070c96 0x1c7c08ec3df01d1 0x1c31782730162 0x6e209fc0170d2a))) (q (q (w 0xf940d286ed063e 0x1c7c06480e904d2 0xec331817b042e 0x1a54003862f04e6) (w 0xee09f8715002e 0x27430681b303ad 0x18bc139803b015a 0x1e00b8695000e)) (q (w 0x12201dc273039d 0x1c39587dd0a4e 0x1f7a003c7330e62 0x19f439985270f4a) (w 0x6f2003c731000e 0x1cc400386c304de 0x812003c0170d2a 0x21a2024c249028e))))) (q (q (q (q (w 0x2940e5413f9282 0x10544e4414781c6 0x69612883c082e3 0xcba0d9c1030a9d) (w 0x6d6069850313a2 0x99a0dcc1430429 0x6f61398293097e 0x1b0c003853913c5)) (q (w 0xb940ac8218839f 0x232c1324159848a 0x916137825a842b 0x1a124c2ad04ad) (w 0xf3c2a942518b2e 0x40c137870d0596 0x1a5439981650e3e 0x1c7a0b2c251002e))) (q (q (w 0x1ac2a986430796 0x9440cf80250206 0x924165870d055a 0x9600b869504de) (w 0x36403f80450a39 0x36c0df8787103e 0x9411d89990496 0x9bc165824904ca)) (q (w 0xab412880070a72 0x59439980170d2a 0xe841d189a2804b 0x47c48340458a42) (w 0x1ccc00b8695004a 0x1cac4e486ec804b 0x19f4003802d015e 0xf3c22940d984a2)))) (q (q (q (w 0x36e2a98531026a 0x3fe4c481b901fd 0x59600b88f30d29 0x94415f80ff0e65) (w 0xb2c06d81ac81ff 0x1ccc081806b0e1a 0x47c48b841501b2 0x1a54012871504a2)) (q (w 0x1aac1528165002e 0x85433e800701fe 0x73c00b869504de 0x1ae0d58163004b) (w 0x77a06cc36b0739 0x8fc01740db810a 0xed44e8822c805f 0x8d438f8103029a))) (q (q (w 0x9c3618733004a 0x5360d0802481ff 0x146403ac07501b1 0x9411a80af0206) (w 0x6c437640d98e66 0x9c361887105f6 0x1cac049871f0e66 0x3640fe4165829a)) (q (w 0x1bb417d85b9098a 0x1cac0b28175015e 0x1b0c11a80ff029a 0x1c20a8025004e) (w 0x8d413e815881b3 0x94003855b0d86 0x18ba0a6c73301ff 0x5c34a80d901fe)))))) (q (q (q (q (q (w 0x6ca06cc7330e2a 0x1b0c3998533058a 0x36415382b30d56 0x23e439940d9800e) (w 0x18bc01386c3046a 0x5da07fc715004a 0x25404787610bbe 0xbec19888710b56)) (q (w 0x1bb43958385006e 0x2bc016851902ea 0x6d41b184e5109e 0x69c0698531065e) (w 0x1bfc36c8609059a 0x8d4003806b0cc6 0x45c01280270d86 0x192c07f81430e66))) (q (q (w 0x1c5431780270d86 0x53434a406b81b2 0x1a035c06b002e 0x1ac128408f8aae) (w 0x2561c581d080d7 0x1c29c823513bd 0x366047872f004a 0x36428c807503f9)) (q (w 0x149407984e5012a 0x23c3978103008a 0x941568187021a 0x1ccc03580170d2a) (w 0x1c29c89df11e6 0x28a003c0170d2a 0x964e9854109b2 0x612022c11900c9)))) (q (q (q (w 0x19629085290a56 0x158c38781670e0d 0xc9a035c5670d76 0x1d600980110012) (w 0x1d2047c4e702ad 0x72400584d109c2 0x1c2b2870f0e0e 0xf9c003400b80d6)) (q (w 0x28e2128006812b 0x1a06cc3e9000d 0x10b400340f388b6 0x50e0aa800681ff) (w 0x1a0a6c151000d 0x10a40034151884e 0x55e215800682ab 0x1a0acc423000d))) (q (q (w 0x111c0034165871e 0x5de222800682cf 0x1a0c2c44b000d 0x117400341878892) (w 0x69e1ca80068343 0x1a0d5c397000d 0xfac00341ad88c2 0x6d61f080068367)) (q (w 0x1a0dcc3e3000d 0x105c00341bf87b6 0x73e20c80068393 0x1a0e8c41b000d) (w 0x524003414b8296 0x5160a280068293 0x1a0afc15f000d 0x11ac003415b82b6))))) (q (q (q (q (w 0x856231800683fb 0x1a116c465000d 0x11a4003423588ce 0x8ee22b8452800f) (w 0x10e211fc4570739 0x115c1f6424988ae 0x19604a80648497 0x122128c38b052d)) (q (w 0xa04017404984ee 0x25e1aa8096805f 0x19412bc0a30a81 0x9760b3854c80cb) (w 0x15044e981cf00e9 0x1bdc38780dd036e 0x1aea035c06b00ca 0x189a005c06b0016))) (q (q (w 0x9cc035c6bb004e 0x91a0dbc25301ce 0x5c34786bb04de 0x7da123c70f0a4e) (w 0x9cc010809d03ae 0x9c31381d90192 0x159c0df41b7836e 0xcc12c810704bf)) (q (w 0xe8436781310062 0xbf412381b70dee 0xd2402f805d00b6 0x5c347834d0696) (w 0x2e38785270016 0x852083c16705f9 0x1c2a03fc22d00fe 0x1c1c0dbc00b0aae)))) (q (q (q (w 0x66c05889ac848f 0x72c1a1833d0326 0x2540a383070256 0x6fc37d412b820a) (w 0x5940ac8214828f 0x68e1d081a28327 0x190408183b500e9 0x17402d870f05fa)) (q (w 0xd341a5834900be 0x51e12381470326 0xc9a0e5c64100e9 0x41c38742478316) (w 0xd2402f805d00b6 0x51c083c34d0696 0x2c2ac870a828f 0xd120a3c14704c7))) (q (q (w 0x61c037802b0356 0xe4387402b87ca 0x155c38340398df6 0x2c38581b1030f) (w 0x51c37b80270d76 0xd2c01c862705fa 0x16c02f805d0692 0x91a01cc70f069a)) (q (w 0x91403541ab8336 0x123437280230076 0x5c34781470dee 0x1454081870e8077) (w 0x121c18a836500d7 0xb401d819b028e 0x1a3c01881b70e0e 0x1c3a0d8c039002e))))))) (q (q (q (q (q (q (w 0x1d41d585250a62 0x6c440c848909ba 0x1c1c016803b0356 0xe400b868f036e) (w 0x231419540398062 0x1bdc1bd837905f6 0x1ec4e8403b828e 0x65403a82230716)) (q (w 0x40c08c818d076a 0x17402d870f05fa 0xd341a5834900be 0xdbc0354075815e) (w 0xd1408c86fa80d7 0x1ec0da86fa80f7 0x51c03583130036 0x10541d8401b8072))) (q (q (w 0x19d43b080590bd6 0x8c347817b0b56 0xec195836d06de 0xc4c18c865b002e) (w 0x6c05781090dce 0xdec1bc82f904c6 0xd2402f805d00b6 0x51c37b834d0696)) (q (w 0xe4380800b0e16 0x146411285528037 0x13142038103046a 0x41c41f83b10e1e) (w 0xcac13185ab0ec2 0xde405786e705f6 0x1c040a386f706f6 0x93c41f40238072)))) (q (q (q (w 0x1c3c373810305f6 0x1bdc1bd837900ea 0x6c01c8701028e 0xed40e5401b8046) (w 0x98c0b2810302ce 0x61c38786fb0036 0x19c2005c00b0e16 0x149200dc61d004e)) (q (w 0xff2011c4010806 0x59c044403987f6 0x12602482008077 0x12fa02cc06d0481) (w 0x211c191405b82be 0x67202ec1db0216 0x7f2002c005001e 0x2c2b5400f82ca))) (q (q (w 0x17e0b386408017 0x352006c9c70019 0x1ca40d480c3043a 0x4f41d980930dea) (w 0xfcc21081cf0ca6 0x134439d837707ea 0x14fc4e9840709b6 0x1ae3a280dd0a82)) (q (w 0x1b603588890e39 0x1d63a28585067d 0x1a7c25f81230169 0x57c0a5806f002e) (w 0x5c11e869e80f7 0x22fc2ad86cd00f6 0x274346407b8ab2 0x20f406480e90636))))) (q (q (q (q (w 0x1a7c39481b904e6 0x3243bf40d5802e 0x1a7c394815b04e6 0xaa06ac01701aa) (w 0x49408c83d70246 0x188a015c1b30192 0x8a428d4107839e 0x61e10c871c828f)) (q (w 0x149c2a089d3020d 0x5f6270817c820f 0x1ba0cac5850f3d 0x14620d4c14b02be) (w 0x42c41e41ab8416 0x6de2c2853e8363 0x1eea0e5c55b0d7d 0x16143c98107096e))) (q (q (w 0x41e2ab871b0e3a 0x2e07c80fb0015 0x1c6435781070669 0x3ee0aa853c81f3) (w 0x5f2069c20301a5 0xcdc044853f07e6 0x1c7438d80f90a4e 0x23740af8234820f)) (q (w 0x154c31181870726 0x1c4c0b383b50c82 0x6120afc1030ab2 0x81416785530ab2) (w 0x41c07c810302be 0x3e608381cb0e3a 0x1452083c1770111 0x26c20afc48906ca)))) (q (q (q (w 0x28c29e417d8b0a 0x27406281bc830f 0x72e41e8728837b 0x29a094c2710251) (w 0x4a400c40a78842 0xa2c31c41db8cd6 0x1a7c094866b00da 0x174a036c50f002e)) (q (w 0x6063d081810f92 0x962c280250a7d 0x89a100c07b0e8d 0x145210cc0a50172) (w 0x69c0fe421d834e 0x73c3844227812a 0x88c2a8422982aa 0x8ae1d2822a8447))) (q (q (w 0x5260ad814900dd 0x8bc119850d035d 0x49c165801882b7 0x20f4165815a824f) (w 0x7740de81830322 0x9e40ae8067024e 0xbe063802f0216 0xbc0e1804102b9)) (q (w 0xbe13c810b018e 0x332033c3f30475 0x42c0b581f50182 0x1ca4174804104f2) (w 0xbe01782208083 0x10401781090e49 0xbc13c81b0805f 0x10613980e4805f)))))) (q (q (q (q (q (w 0x3a2060c56701a9 0x22a063c2730372 0x40c05780d58646 0x16140e240e583da) (w 0x139c26a8010824f 0x8e011840482b7 0x170a096c12d0809 0x4dc033415d815a)) (q (w 0x4c4126805482d7 0x19dc02885248263 0x4c6098842f083a 0x5a43d0815d03b1) (w 0x94c139867b107a 0x6e336801b04e6 0x112056c0ad03b1 0x11608f810d015e))) (q (q (w 0x19ec1d0825f0261 0x6e00d86790ce2 0x6e00d85270d0d 0x19c400d855b0d09) (w 0x4c60df89488037 0x69200dc0170035 0x6a0aec3a106b6 0x52c102418381ce)) (q (w 0x1f603e82e48323 0xb920c1c18300a9 0x170a0c8c2e70322 0x1c344798021010a) (w 0xb2c05f80170cda 0x2160c1801b0d0e 0x6c042826f00a9 0x1adc16982588037)))) (q (q (q (w 0x3fc2a040558786 0xe840df83be810b 0x47c0a080d4817f 0x8e411f4141821a) (w 0x6960df87828307 0x15ea0d7c2030a9d 0x1c20d8c03705f6 0x10a02ec05d0216)) (q (w 0xccc10a40438b0a 0x1be407f85ec80e3 0x6f40aa837e837b 0x18b40138712837b) (w 0x436086823283b3 0x4c004801105e5 0x24f4097804283db 0x7440de404382da))) (q (q (w 0x2240b38692825f 0x1a7c34e869b0a4e 0x5b62ad85670aca 0x6129800104a9) (w 0x59a0dec7c90035 0x155c31b41f58ac6 0x80e31c85510a4e 0x18e410182cb008d)) (q (w 0x11e316863903ea 0x18e4316855902cd 0x3842ad862083eb 0x11c31a810303ea) (w 0x2bc0cc40e18c72 0x2d403e82668333 0x159c01d41f584de 0x188431c85270c5a))))) (q (q (q (q (w 0x38431b85270f76 0x18e402386350206 0x11e26e815e8077 0x96a070c07f0445) (w 0x1e8400a415f8436 0x11dc0a740158f4e 0x9fc4db8014829f 0x1e34154815e802b)) (q (w 0x9c38c82710f4e 0x5c34d80150c6a 0xb2c0e040158d92 0x1514294822882bf) (w 0x57c3a242038a7e 0x241a00ac01504ea 0x1ec165870d00fa 0x1c6401386c904de))) (q (q (w 0x9bc0e3874480fb 0x23fa0afc0270d92 0x57c38c4035806a 0x1c9203ec07d0e86) (w 0x150411484b704ba 0x1c643a280dd0406 0x1d120e3c56702bf 0x1b2403e8635007e)) (q (w 0x37c3a2403f838e 0x1b2206fc6350e4a 0x1f401f80df0722 0x1f60cb801a807f) (w 0x6a06fc4e30035 0x134c00d419789ca 0x80e275801a838f 0x78a0f3c1eb03cd)))) (q (q (q (w 0x7ac0ce41e383d6 0x67e0f5819e833b 0x13c202bc0570035 0x7ac279420583d6) (w 0x88e26c801a8437 0x6a029c0530035 0x82c00d42298f96 0x8be0f588f48417)) (q (w 0x6a119c1eb1149 0x58c00d42398b2a 0x53e0a7801a82c7 0x6a027c1eb009d) (w 0x7ac002423b9316 0x1660f58058800b 0x6a012c0250035 0x65400d41818302))) (q (q (w 0x7ae0f8801a832b 0xef200dc1ab0035 0x8ea0d5c36f06e6 0x73c18141f18a52) (w 0x7c42a089d3010a 0x8fe03e822a8477 0x906008800903e5 0x8fe114823f04b1)) (q (w 0x4c12042478786 0x5600a86668483 0x93631280270dd1 0x93e31b80270e35) (w 0x24201ec4cd0079 0x2460bc813d056a 0x19ac287806b0401 0x1c7400b869f0252)))))))) (q (q (q (q (q (q (q (w 0x96e2c2825682f3 0x1b320bcc20102f2 0x81c046825d91e6 0x4a4335803710aa) (w 0x4a445c866a840f 0x23ca12fc0170d3e 0x1142c286cd0066 0x81c2b386f50e52)) (q (w 0x97c2e785750b22 0x1ec3a3806b0e3a 0x4a433581790a1e 0x972019c0170d3e) (w 0x43436740458ace 0x2e42c280a50e52 0x1d1c035871d008a 0x19ac2878033099a))) (q (q (w 0x5e400b869f0252 0x1cec28780748067 0x1c72019c2010066 0x19ac287806b004a) (w 0xcc00b869f0252 0x4f412d40258402 0x96012806d0ca6 0x9438e806b03b5)) (q (w 0x952012c2010a1e 0x6da019c1bd0136 0x8440a4404581be 0x29405c81f280d7) (w 0x1ee2c289d280eb 0x37e060828d0d99 0x9bc4b981bb11e5 0x940248638821b)))) (q (q (q (w 0x20ea024c747117e 0x4f60608639004a 0x6020bcc15503d5 0x171c11d418184fa) (w 0x1f42c285d3014a 0x9bc07388f3037a 0x1240c08639004a 0x171c042407d8d9a)) (q (w 0x1c7402480dd00da 0x12609e86cd0312 0x67c05e81690395 0x39c4798021009e) (w 0x1f4366812904de 0x1261d78049027a 0x13e02480df0e39 0x13c31c80250b8d))) (q (q (w 0x804024871d00ca 0x942e3825a8093 0x37c31c404f8402 0x11fa027c71d009e) (w 0x14fc20384c50f6a 0x12437a82fb0a82 0x5ec100804f01ba 0x196094866b0e76)) (q (w 0xddc3f983b3039d 0x7c42a089d3014e 0x37403281810c72 0x80409e86cd009e) (w 0x19ac39d80490dea 0x171c0e740498252 0x150403d817d06ee 0x18e401280490b0a))))) (q (q (q (q (w 0x940868048804b 0x12406086cc8093 0x1fca012c201004a 0x2ac3f9404982a2) (w 0x660128018809f 0x14fa012c14d0fe5 0x5540e789010106 0x5fc01e40658c1e)) (q (w 0x1b60838018807b 0x1fca03dc28b0fe5 0x8bc364407d816e 0x43c0974083842e) (w 0x3c0d781fe810b 0x3e27081550a32 0x1f02053c1d90d81 0x78a055c4d10342))) (q (q (w 0x17c072811f134e 0x2ac28c80d30036 0x13040c284fb09a2 0x93435c405f83d2) (w 0x13ec02f854c8157 0x55435e405f8a4e 0x149c04440b7839e 0x22407987c08113)) (q (w 0x2f4270820c817b 0x17c044816702ee 0x5dc0e780e08113 0x38205ec0890a4e) (w 0x262060c0890a4e 0x17c00980090022 0x9c32f405f817a 0x40c00740998cae)))) (q (q (q (w 0x17c0aa81650182 0x1a42007c5270112 0x13f404f405f802e 0x27e06386c08113) (w 0x1462007c00f0031 0x93c36540bd822e 0x31e0b380188183 0x7e2042c0850fe5)) (q (w 0x10843f940d3807e 0x8f402d819081bb 0x4843f9405b84de 0x38611f83be81bf) (w 0x14fa072c1830a29 0x159406940e7878e 0x43600b816c820f 0xea04bc357012d))) (q (q (w 0x4a607c8121804e 0x159c39c800f0e6d 0x62097c55b0aca 0x3c0af413d82ee) (w 0xc409580d4829b 0x36016800c81ab 0x402015c1050055 0xbc02e4101856e)) (q (w 0x4ae15d817080bb 0x620a8c5330031 0x14c400c415f8a5e 0x5a616a801882cf) (w 0x62081c1030031 0x45400c416d8596 0x5c62268018822b 0x620bbc2d90031)))))) (q (q (q (q (q (w 0x44400c417f85ae 0x6060c280188223 0x620c1c5530031 0x154400c41858a9e) (w 0x662a680188313 0x1fca07ec0fd0fe5 0x2a43f94191886a 0x28605087f28153)) (q (w 0x1fca059c0b30fe5 0x14c3f9405780ae 0x6be0e887f280a7 0x1fca0abc1570fe5) (w 0x50c3f940ff81fe 0x5160a287f28287 0x58208dc11b0fe5 0x43c1244161821e))) (q (q (w 0x6de0e3801a821f 0x8b403f814500dd 0x6f606e86bc8377 0x28605980a10bfd) (w 0x840cf80db0bfd 0x22c06383228043 0x22e02881110032 0x68a059c1910379)) (q (w 0x61206dc3a10356 0x2bc10e419182d2 0x155c3648103033f 0x6fc06383d28347) (w 0x9d40e041ab8742 0x7944e380e4837b 0x161402184db005a 0x4d40964043801e)))) (q (q (q (w 0x13841c9851881cb 0x4d60b68184825b 0x18a0e0c5850206 0x59c0af81cb83da) (w 0x5b40c441d18a3e 0x76e1fb806c83b3 0xd1a04fc0a9013d 0x1af20f2c16702be)) (q (w 0x1b40e541e98482 0x4dc0a3406d83a2 0x42400c81850342 0x12c40d385b2828f) (w 0x72e06380188343 0x12e40a381eb8cc2 0x31c0d24147896e 0xdcc0a3821a834b))) (q (q (w 0x6942f84147801e 0x7b400480130022 0xdcc0a381f1838e 0xdcc0f841478392) (w 0x156c36041f18392 0x22a4349805b03e7 0x101c00c80c70466 0x86c25b84b9098a)) (q (w 0x7c415d800f06e6 0x1c9a0a3c1470092 0x12e425b81f18396 0xdcc0e481470df2) (w 0xbec4a14147801e 0x1314203820181f2 0x57c0e64147828e 0x72c37541cd82ce))))) (q (q (q (q (w 0xdcc0a381cd0206 0x7940e58720828f 0x51e0818373028e 0x31c0c1816d03d1) (w 0x40c0ed820d039b 0x51e1b98147099e 0x1e40c184bf03d1 0x8dc19e834101e6)) (q (w 0x7b400980110a36 0xdcc26784ad01de 0x612008c147034e 0x16c349407982fe) (w 0x101c0d086610202 0x1c840078727028e 0xdcc10681c70022 0x76c007872703e6))) (q (q (w 0x59c0af81cc8023 0x40c1b980110396 0x16e01380f88023 0x2240b7819103c5) (w 0x67c0c2808b0986 0x1be44e3805102be 0x4400781590392 0x5ec0f786368113)) (q (w 0x42400386690372 0x145410982250b16 0x7341b388dd0102 0x72c0c1816702be) (w 0x67c3798727018e 0x22438d8011080e 0x1c9a044c103001e 0x1e9c03a408b8372)))) (q (q (q (w 0x7c06f40ef84aa 0x1f402480e0803f 0x4060b682ea81e7 0xc8a084c1030309) (w 0x6220a3c0630396 0x4400e416f818e 0x67e06380cc803b 0x2f6037820b0179)) (q (w 0x1b120d0c9c7036d 0x1b140fa812f02da 0x5b40fa412f825e 0x7360b681dc838f) (w 0x1241238095003d 0x76200fc07d01e6 0x5c34b41d9827a 0x2514073412f825e))) (q (q (w 0x52608a814881cf 0x156c00b809f0d15 0x6460a88190813f 0x15020edc0650d95) (w 0x41a07fc58501fe 0x41e04f81db075e 0x1b6c07982570d39 0x13e024804f01b2)) (q (w 0x366042815f03e1 0x12c045827301e9 0x36406f805300ae 0x3c05480250206) (w 0x2140c081a08097 0x6cc0d381fd000e 0x41c007869d0096 0x9400b804f01f2))))))) (q (q (q (q (q (w 0xe34365404b813e 0x1c9a027c0ff013e 0x22c007822d018e 0x4bc027800f0112) (w 0x96025809f004a 0x1af2025c0550179 0x45c0db801b032e 0x50c10a806f027a)) (q (w 0x89c0d38095028a 0x72c360401b8092 0x55c0f4815f138e 0x48c136404f835e) (w 0x3f4043806f02fe 0x14c02b82290bfe 0x60a029c0df0236 0x15636080c702fe))) (q (q (w 0x14c0a2814300de 0xbec4388103011a 0x6d43604053809e 0x1ae40d3804f03fa) (w 0x2bc28d405780a6 0x50c105806f022e 0x1ae40d38057028a 0x594009405380a6)) (q (w 0x72c0a7823502ce 0x40c0a0811f018e 0x5d402782590142 0x45c02a404f80a6) (w 0x13c0a2814300de 0x5140a1804a809f 0x7c11f804b835a 0x12403e80e10036)))) (q (q (q (w 0x5c345804f01f2 0x3fc09786cb11be 0x96c1c6855b0037 0x9400d812101f2) (w 0x8fc04a804a809f 0x12403e80e1003e 0x3e412d804f0652 0x6e012801b0242)) (q (w 0xcc42d385b7070d 0x16442d78029006a 0x173c2e688d10822 0xdc17d847f0402) (w 0x78200fc4cd02f6 0x2bc36081b5018e 0x3e4081801f0d72 0x2fc360401f8a1e))) (q (q (w 0x12400b868b00fa 0x188446f801f0053 0x6e012812f0036 0x6e00d80ff0d95) (w 0xc2a00fc56503f1 0x12400f807d017e 0x9401d802701f2 0x2fc393401f8036)) (q (w 0x7c007869d00fa 0x5c01380f90092 0x9400d855b0076 0x1f405f86608037) (w 0x5c04c86550092 0x6e012801b0c36 0x2dc36081110395 0x1ac0c4401f8b0a))))) (q (q (w 0x161406381cb045a 0x3a408f809a804b 0x1340dc8273107a 0x4e442a40358d82) (w 0x2041c2857d000e 0x68c35c40078362 0x14840e54007800e 0x30c18e810307b2)) (w 0x15f42d580d70bae 0xde06380370102 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,959372286095695936),(1,1031440325292630162),(2,810740302977589293),(3,21559624827383723969814025522607495009300866342932),(4,128657491853445),(5,2150123604822501335320604474130436),(6,132506923606224),(7,16980516960),(8,132507057758304),(9,128657491853475),(10,16107044904),(11,53),(12,16779165918),(13,1026926279431815196),(14,9298226491620458233901),(15,1139532214645293120),(16,564558693031939445246201954349),(17,9224389972431117967570),(18,9335043411976740085856),(19,5704785945),(20,959372280189157404),(21,1031442525657964640),(22,16175145189),(23,1384601),(24,1876195),(25,7084378486151974486060),(26,105563384709184),(27,40047354341178281330269658645597986836),(28,15168430299),(29,1245208),(30,4612140928722553643037),(31,131955623895152),(32,972877035583226004),(33,139104396026056),(34,16980516908),(35,8892402627798036660429),(38,12886376512),(40,1925347),(44,1080961228623568941),(45,14227611673),(46,125907504660649),(47,128657491853492),(48,137454121836691),(49,130857454813382),(50,1139516265283977260),(51,1004424227301081185),(52,1085498365368934566),(54,72846562335930364844408928),(55,11678236816),(56,67103500528892385185800288),(57,76473450488743443911147548),(58,959366237305086017),(60,16779165871),(61,12147957788),(63,999920078052008032),(65,1080969466973888553),(71,139103590523081),(72,29319144589005041095122969),(75,8892375604550803562701),(76,954868685393428505),(77,7084364964907732607040),(81,139103053717600),(83,117661972824216),(85,954873085051469896),(86,12147957893),(87,16175145161),(89,9335106465118758109212),(90,106115624247462),(91,9335106465118758371392),(93,137454121869525),(96,1135023667216056444),(99,14967038048),(101,8892235966570250403998),(102,1753268),(103,7084364968756828586048),(104,963857191877664914),(105,16107864176),(106,71939535839743625263366240),(109,71637267518375069864337608),(110,139103053766684),(113,8449568162993879294098),(114,9224362949183414722711),(115,1139548158973313124),(117,55617118570335098304102545),(118,138551350927424),(119,959367887847759937),(120,9335106465120168443968),(123,14295670937),(124,1736788),(125,1139548160517578848),(127,16979329052),(128,106115221553312),(129,1974511),(130,15638241481),(132,16779190462),(133,1384615),(134,1474625),(135,8154442781860312129565),(136,1958123),(137,3514709),(138,1958063),(140,14430052551),(142,968391030222299284),(143,1368227),(144,10201243713),(145,1433767),(146,125908511432870),(147,16980418770),(148,14228324417),(149,4612140928723895820317),(150,9335137999662871871633),(151,1867876),(152,990910129817288800),(154,16779165889),(157,15973810339),(158,14967070816),(159,267425576998862690459324809241),(163,9224444021124607049824),(164,131402445299808),(165,106113677910112),(166,139102448910432),(167,1058437182904361004),(168,2056379),(169,129757741654180),(170,139103053652064),(171,121509792972828),(172,121510330736736),(173,1139541013222342803),(174,534855084593257325570175549588),(175,2056427),(176,7084274890716094791709),(177,12148088876),(179,2056411),(180,1564859),(181,1004424227301351521),(182,1581247),(183,137453383434336),(184,14967070935),(187,1564831),(188,1139548158436311084),(190,16980467941),(191,1564847),(193,15973728446),(194,16779165886),(195,1139548160517644384),(196,16779034814),(198,132506923491529),(199,12752019606),(200,1949883),(201,8892330561406831796320),(202,16980418604),(204,1085498367248359625),(206,6641584561993418833965),(207,14966751328),(210,118211795796064),(211,132505178546272),(212,106114550341728),(213,118211795402848),(215,121510732496924),(217,119310501748832),(218,119311441666144),(220,119311441272928),(221,8191345279403995955228),(222,12953567401),(223,119311441764448),(224,16980517057),(226,16779092178),(227,1581237),(228,121510733455456),(229,137454927143008),(230,12953493673),(231,139103053766752),(232,138004683096268),(235,12349366422),(236,137453651894368),(238,12752167081),(239,12148088982),(243,1053944579064422445),(244,128657491853504),(245,1126030760001404968),(251,137449826304132),(253,99516809420948),(255,122607426191521),(256,954822501409194057),(257,130307497500716),(258,8855504637150434525229),(260,131403519107230),(263,12148088980),(266,999920078052524128),(268,959379432719794325),(271,122060287959187),(272,14362869873),(273,139104127639596),(274,12819243169),(277,117112149655684),(278,999920078052130912),(280,8855468579212129091696),(282,999920077515260000),(283,108312768168068),(284,125906430894124),(289,1531279404348055581),(290,106115020128404),(293,977398781112287329),(296,1085498367449604297),(301,16980287584),(330,137454658732236),(340,8855396521617889861744),(377,109412279795844),(388,16912908412),(390,1053968221517553861),(401,14362935495),(446,1080978823225868432),(456,16913399873),(470,981902380739747986),(473,30528955996465789566951449),(542,3579051196402905620505),(706,2072827),(720,3383611),(744,1053962173263708200),(767,864780198695960640),(769,1134996176338190460),(780,118210252177567),(840,1053962173263806516),(862,1053962173263904832),(871,137454121836757),(892,1135035763589218428),(900,1080992568060772464),(976,101167217713299),(979,101167217844387),(1054,118209849376921),(1059,118209849376915),(1074,118210252177561),(1075,9224335911641188335767),(1082,12148088996),(1109,963871486468358293),(1116,1603340847750160425),(1135,131954281259072),(1150,9335119974268373172288),(1182,139104396026076),(1209,125906430894243),(1225,990909029164441747),(1251,16175194347),(1253,9335137999664684048585),(1257,16980590797),(1261,138551350796352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369359 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x6d410a8011000d 0x31c01b86b9034e 0x24c2ab86c90d82 0x271c0e54007882a) (w 0x1fc0b0401182be 0x7240728037845a 0x64c00881e902ce 0x31c0d583a1037e)) (q (w 0x3e446f86c10023 0x6c01a8621000e 0x44405b4007825e 0x1b040dc81cb004a) (w 0x4cc01b40358b0a 0x62408883d7016e 0x31c0e58119036a 0xec09f86b90d82))) (q (q (w 0x20c0bd8585006a 0x3c36480650996 0x4c403880da806b 0x1b0406381a5037e) (w 0xd407c81870146 0x6c00386cb0b0a 0x4443484007825e 0x940e58155039e)) (q (w 0x156c00b869d0b0a 0x9600380cd0372 0xf4a01ac55b000d 0x40c0e585210192) (w 0x34c39380c70372 0x1c01a8565029a 0x1c07c80270076 0xdc07b8024806f)))) (q (q (q (w 0x1264c980d0804b 0x15943a180110e4d 0x1c01b801b04b6 0x1742003c025006a) (w 0x195a008c1cf0446 0x150200dc0070ab6 0x161429f81790022 0x46003801b0cd2)) (q (w 0x274c10284b703d5 0x19a400785850a7e 0x1e00880070036 0x4600381630099) (w 0x7435e89c70a29 0x6e00881af02ae 0x1a41e6817f0375 0x77c0ee8103080e))) (q (q (w 0x5c100868b0216 0x85200ec0c7099a 0x12c40d381b50036 0x1b04063801d0d72) (w 0x1b2c0088007025e 0x186200dc0ed0d92 0x3fc00d401d82ee 0x87c067401b8052)) (q (w 0x4ac35c81b50196 0x1b2436080c7003a 0xf434582710aae 0x7400f86ca803b) (w 0x4bc008801b01f2 0x8940e1401f800e 0x211c11a80cf00ee 0x12dc102810b06d2))))) (q (q (q (q (w 0x1a2c138801f0a7a 0x8440bb806f002e 0x1b0406381cb0312 0x743658585001e) (w 0x44003812f01f2 0x9c400040118036 0x60088007009a 0x3e4013802f0075)) (q (w 0x3ba008c0070002 0x156c000401b84e2 0x7400d869c803b 0x440008007002e) (w 0x572000c01104b6 0x4440c24007837e 0x71c0cf401182be 0x40c34d401b8002))) (q (q (w 0x5b40c181c7002e 0x6e2ab801b0002 0x6c00081c70611 0xb940a582088037) (w 0x5bc066401d85ce 0x6c000858502da 0x61200fc00104de 0x40b68585003a)) (q (w 0x1a2a000c01f0036 0x200dc017021a 0x159c000401d93b6 0x1b0200ec01d003f) (w 0x9613980b1023a 0x1b242a080730a7d 0x1ec02640278b0a 0x9cc01940298c42)))) (q (q (q (w 0x2a019c04d0c42 0x90c0e981d505fe 0x44c14382890762 0xa8c2e285cd0b42) (w 0x61435082bd1172 0x158c36481030322 0x103435a85f70b0a 0x26c0ff80ea8017)) (q (w 0x32408781d7025a 0x5dc03383f300de 0x40c03c81850032 0x1b2429e82730b0a) (w 0xebc00584c50996 0xa4019804d0b0a 0x7409780010c42 0x4dc36780668017))) (q (q (w 0x161400880510032 0x2c01280f88053 0x1b02005c621009a 0x40c0cc402582e2) (w 0x2e00f800a8067 0xd608180af1395 0x40c084816b0031 0xf62b18000806f)) (q (w 0xf42b380450d91 0x7a201ec01d0002 0x63401a801902e2 0xecc35c86c10206) (w 0x9e3648585004e 0x23f408180250031 0xa2012c6c90b0a 0x9429e80f1138e)))))) (q (q (q (q (q (w 0x1614364802701f2 0x4bc00585630ace 0x195a005c01d0002 0x2e00580010ace) (w 0x83c43a87a70041 0x1a2c01e800b04e2 0x4d2005c01f002e 0x5b40de401d83a2)) (q (w 0x7042b1869a803f 0x842ac869c8043 0x5c00580010043 0x40e3800a8003) (w 0x2e03a85fe8003 0x8a012c4790001 0x59c09e81c90746 0xc8c1d280e28047))) (q (q (w 0x74403186cf0a4a 0xc40168103012e 0x40c00e40278002 0x4018802d012e) (w 0xa60b381d8803b 0x7401ac5570d35 0x156c34e401d8d3a 0x200ec01d0d16)) (q (w 0x139c000403d891e 0x12e1018000808b 0x2027c18b0001 0x123400040518336) (w 0x15626a800080a7 0x202bc93d0001 0xc34000406592e6 0x1a6128800080cf)))) (q (q (q (w 0x2001c0030001 0x494000402d805a 0x1be082800080d7 0x2038c1530001) (w 0xc400040738462 0x1d604780008063 0x203bc1950001 0xac000400d801a)) (q (w 0x11e02380008057 0x203cc17d0001 0x56c000407d824e 0x17602e80008103) (w 0x2041c2390001 0x94073408581aa 0x21e0e28000804b 0x1ca000c0430001))) (q (q (w 0x1c2412281591326 0x442ab80670552 0x99c01385590052 0x5b405a811f04de) (w 0x1c0244043803a 0x8640ac8059048a 0x6a437c80670202 0x99c2b180110052)) (q (w 0x48c0e680270e86 0x20c0b680b5023e 0x314301400784de 0x99c08f8007015a) (w 0x9bc021816d016a 0x2940054007803a 0x7a4025803c8017 0x57c033403d80ce))))) (q (q (q (q (w 0x2a021c0870786 0x5640f4400b8172 0x8ac043804302be 0x1564011825900a2) (w 0x2ea005c00b0062 0xf2011c03102ce 0x9c402e403d829e 0x5a4433818e8087)) (q (w 0x21408a81e702a2 0x4c03381590262 0xc402781730046 0x1b3c0424049823e) (w 0x1564024815f0222 0x8c027811f007a 0x2e07b800b0062 0x2c36580270721))) (q (q (w 0x1e00b801d000e 0x1bc400a80910d35 0x158c2c280248017 0x15414a4015800e) (w 0x5412d401d808a 0x161400e4007800e 0x7603c80b2802b 0x1e42a080dd0d21)) (q (w 0x8e2c289d30b0a 0xfc019803700ad 0x962c280070062 0x51a013c3a700f9) (w 0x742019c0310206 0xcc0188103008e 0x1a4006806c8067 0x40c0168033034e)))) (q (q (q (w 0x11407d400d8062 0x52400c40338b0a 0x16140e7813d045a 0x156400680348033) (w 0x186a01ac309002e 0x219406640378132 0x22aa01ec16d04ee 0x10c107827100d6)) (q (w 0x4844ed40438216 0xd40e3800701f2 0x11e2ab803e808b 0x71c02280c1001a) (w 0x1e82006c007006a 0xbcc031404584e6 0xc4081802d0276 0x1c0568045008e))) (q (q (w 0x1140328602805b 0x3401680ad04e6 0x8dc029400d806a 0xeac040402d833a) (w 0x16002807d00e2 0x2600980090059 0x4e00680170045 0x2200bc0170041)) (q (w 0x5b400880170052 0x1bc03a8077000a 0x16006801f0062 0x2a004c0770019) (w 0xcc02f400b8ac6 0x5b4008800b0052 0x70400980050012 0x4a4026800d0076))))))) (q (q (q (q (w 0x1600d803d000e 0x1502004c02f0085 0xec02d8585003a 0x342b180248017) (w 0x9841eb4011800a 0x4640b780c7036a 0x1c2c280a700d6 0x10406280028027)) (q (w 0x641d6401783f6 0x6cc0158017013a 0x71c00380110026 0x140068585010e) (w 0x71c03d800a8023 0x10f4055400b800e 0x4e07c803b006e 0x6612987a10005))) (q (q (w 0x5c00180610495 0x2c009803103f6 0x161404380090022 0x1c0068005038e) (w 0x47c41e82208007 0xfc001809d03ee 0x4c13980ad0002 0x2400381c70b0a)) (q (w 0x3400280110016 0x85403f837c8003 0x54013803907de 0x4400780330a7a) (w 0x3401880070b0a 0x72c05340038002 0x16c00180b70222 0x1c2c281c70076)))) (w 0x6002800d0002 0x161404382730031 0x680050002 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h44 h59 h60 h64 h89 h91 h94 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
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
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u64 (R u60 (R u59 Z3057 59) 60) 64)
  have u28 := (R u64 (R u60 (R u59 Z3059 59) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369359 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1161 71),(R u101 Z2320 101),Z3920⟩,⟨(R u71 Z370 71),Z1437,(R (R (R Z2565 u49 49) u52 52) u58 58),(R Z4012 u51 51)⟩,⟨Z629,Z1749,Z2839,Z4120⟩,⟨Z891,(R u101 (R u71 Z1999 71) 101),Z3436,Z891⟩⟩,⟨⟨(R u65 Z69 65),Z1206,Z2365,Z3945⟩,⟨Z472,Z1507,Z2674,Z4050⟩,⟨(R Z704 u94 94),Z1799,(R u121 Z2940 121),(R Z4141 u43 43)⟩,⟨Z914,(R u121 Z2093 121),Z3589,Z914⟩⟩,⟨⟨Z184,Z1231,Z2381,Z3966⟩,⟨Z491,Z1581,(R u101 Z2745 101),(R Z4071 u43 43)⟩,⟨Z782,Z1867,(R (R (R Z3207 u94 94) u122 122) u128 128),(R (R Z4161 u51 51) u63 63)⟩,⟨Z1011,(R Z2167 u122 122),Z3756,Z1011⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u91 Z1384 91),Z2479,(R Z3991 u43 43)⟩,⟨Z575,Z1649,Z2793,Z4096⟩,⟨Z805,(R u101 (R Z1904 u69 69) 101),(R u64 Z3280 64),Z805⟩,⟨Z1067,Z2254,Z3876,Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1169 71),Z2335,Z3925⟩,⟨(R u65 Z431 65),(R (R Z1470 u25 25) u61 61),(R Z2588 u122 122),Z4018⟩,⟨(R Z646 u69 69),Z1753,Z2850,Z4125⟩,⟨Z897,Z2048,Z3469,Z897⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1215,Z2369,Z3950⟩,⟨Z478,Z1511,Z2680,(R Z4057 u43 43)⟩,⟨(R u71 Z739 71),Z1818,(R u121 Z3136 121),(R (R Z4146 u43 43) u63 63)⟩,⟨Z947,(R u121 Z2106 121),Z3645,Z947⟩⟩,⟨⟨Z189,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2415,(R Z3972 u43 43)⟩,⟨(R u91 Z529 91),(R u91 Z1585 91),Z2764,Z4075⟩,⟨Z791,(R u37 Z1873 37),Z3253,Z791⟩,⟨Z1020,Z2201,Z3778,Z1020⟩⟩,⟨⟨(R u71 Z327 71),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z2486 u128 128),Z3997⟩,⟨Z586,(R (R Z1656 u94 94) u128 128),Z2797,Z4105⟩,⟨(R u65 Z840 65),(R u101 Z1934 101),Z3319,(R u65 Z840 65)⟩,⟨(R Z1075 u69 69),Z2262,Z3896,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1175 71),Z2346,Z3932⟩,⟨Z452,(R (R Z1496 u89 89) u94 94),(R Z2593 u122 122),Z4024⟩,⟨Z675,Z1758,(R Z2882 u52 52),(R Z4131 u63 63)⟩,⟨Z904,Z2052,Z3515,Z904⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1221,Z2373,Z3954⟩,⟨Z482,Z1515,Z2692,Z4063⟩,⟨(R u71 Z746 71),(R (R Z1844 u44 44) u52 52),(R u121 Z3143 121),Z4151⟩,⟨(R u91 Z961 91),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3660,(R u91 Z961 91)⟩⟩,⟨⟨Z285,Z1328,Z2427,Z3978⟩,⟨Z541,(R u91 Z1590 91),Z2781,Z4083⟩,⟨Z797,(R u101 Z1889 101),(R (R Z3260 u123 123) u128 128),Z797⟩,⟨Z1025,(R Z2217 u123 123),Z3829,Z1025⟩⟩,⟨⟨(R u7 Z342 7),(R u91 Z1422 91),(R u121 Z2523 121),Z4002⟩,⟨Z596,(R u101 (R u65 Z1692 65) 101),Z2802,Z4110⟩,⟨(R u65 Z856 65),(R u101 Z1938 101),Z3335,(R u65 Z856 65)⟩,⟨Z1103,(R Z2274 u124 124),Z3902,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1194,Z2358,Z3939⟩,⟨Z459,Z1503,(R Z2642 u123 123),(R Z4029 u51 51)⟩,⟨(R Z699 u94 94),Z1762,(R Z2909 u128 128),Z4136⟩,⟨Z908,Z2056,Z3566,Z908⟩⟩,⟨⟨Z178,Z1225,Z2377,(R Z3959 u63 63)⟩,⟨Z486,Z1519,(R u101 Z2734 101),Z4067⟩,⟨Z758,Z1854,Z3158,Z4156⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),Z3708,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z293,(R (R (R Z1339 u89 89) u94 94) u122 122),(R u64 Z2449 64),Z3986⟩,⟨(R (R Z571 u28 28) u44 44),(R u91 Z1598 91),Z2788,Z4089⟩,⟨Z801,(R u101 Z1895 101),(R u64 (R u60 Z3276 60) 64),Z801⟩,⟨Z1054,(R Z2222 u123 123),Z3866,Z1054⟩⟩,⟨⟨(R u71 Z366 71),(R u91 Z1428 91),Z2541,Z4008⟩,⟨Z605,Z1712,Z2833,Z4115⟩,⟨Z875,(R u37 (R u7 Z1962 7) 37),Z3384,Z875⟩,⟨(R Z1126 u94 94),(R u101 Z2311 101),Z3910,(R Z1126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1163 71),(R u101 Z2322 101),Z3922⟩,⟨Z386,(R Z1446 u124 124),(R (R Z2567 u52 52) u58 58),Z4013⟩,⟨Z631,Z1750,Z2841,Z4121⟩,⟨Z892,(R u101 (R u71 Z2000 71) 101),Z3437,Z892⟩⟩,⟨⟨(R u65 Z70 65),Z1210,Z2366,Z3947⟩,⟨Z473,Z1508,Z2676,Z4052⟩,⟨(R u7 Z710 7),Z1813,(R u121 Z2942 121),(R (R Z4142 u43 43) u51 51)⟩,⟨Z915,(R u121 Z2096 121),Z3615,Z915⟩⟩,⟨⟨Z185,Z1288,Z2409,Z3967⟩,⟨Z493,Z1582,Z2748,Z4072⟩,⟨Z787,Z1868,(R (R Z3209 u94 94) u122 122),Z4163⟩,⟨Z1017,(R Z2168 u122 122),Z3763,Z1017⟩⟩,⟨⟨(R u71 Z319 71),(R u91 (R Z1388 u89 89) 91),(R Z2482 u128 128),Z3992⟩,⟨Z578,(R Z1653 u94 94),Z2794,Z4100⟩,⟨Z806,Z1905,(R u64 (R u60 Z3281 60) 64),Z806⟩,⟨(R Z1070 u69 69),Z2256,Z3877,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1171 71),Z2341,Z3926⟩,⟨(R Z436 u89 89),Z1489,(R Z2589 u122 122),Z4019⟩,⟨(R Z647 u69 69),Z1754,Z2855,Z4128⟩,⟨Z899,Z2049,Z3509,Z899⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1217,Z2370,Z3951⟩,⟨Z479,Z1512,Z2683,Z4058⟩,⟨(R u71 Z740 71),(R (R Z1839 u44 44) u52 52),(R u121 Z3137 121),Z4147⟩,⟨(R u91 Z948 91),(R u121 Z2109 121),Z3653,(R u91 Z948 91)⟩⟩,⟨⟨Z190,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2418,Z3973⟩,⟨(R u91 Z531 91),(R u91 Z1586 91),Z2766,Z4077⟩,⟨Z794,(R u37 Z1879 37),Z3257,Z794⟩,⟨Z1021,Z2203,Z3780,Z1021⟩⟩,⟨⟨(R u71 Z328 71),(R (R u91 Z1392 91) u123 123),(R Z2487 u128 128),(R Z3998 u63 63)⟩,⟨Z593,(R Z1657 u128 128),Z2798,(R Z4106 u43 43)⟩,⟨(R u65 Z843 65),(R u101 Z1935 101),Z3321,(R u65 Z843 65)⟩,⟨Z1076,Z2267,Z3897,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1182,Z2347,Z3936⟩,⟨Z453,(R (R Z1498 u89 89) u94 94),Z2627,(R Z4026 u43 43)⟩,⟨Z678,Z1759,Z2892,(R Z4132 u43 43)⟩,⟨Z905,Z2053,Z3534,Z905⟩⟩,⟨⟨Z141,Z1222,Z2374,(R Z3955 u51 51)⟩,⟨Z483,Z1516,(R Z2695 u124 124),(R Z4064 u63 63)⟩,⟨(R u71 Z748 71),Z1845,(R u121 Z3144 121),(R Z4152 u63 63)⟩,⟨Z966,(R (R Z2139 u41 41) u44 44),Z3663,Z966⟩⟩,⟨⟨Z287,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2430,(R Z3979 u63 63)⟩,⟨Z546,(R u91 Z1591 91),Z2783,Z4086⟩,⟨Z798,(R u101 Z1890 101),(R (R Z3262 u123 123) u128 128),Z798⟩,⟨Z1028,(R Z2219 u123 123),Z3830,Z1028⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1423 91),(R u121 Z2525 121),Z4004⟩,⟨Z597,(R u101 (R u65 Z1698 65) 101),Z2804,Z4112⟩,⟨(R Z859 u89 89),(R u101 Z1939 101),Z3337,(R Z859 u89 89)⟩,⟨Z1109,(R u101 Z2304 101),Z3904,Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1195,Z2359,Z3940⟩,⟨Z467,Z1504,(R Z2644 u123 123),Z4030⟩,⟨(R Z701 u94 94),Z1763,(R Z2910 u128 128),Z4138⟩,⟨Z910,Z2057,Z3568,Z910⟩⟩,⟨⟨Z179,Z1226,Z2378,Z3961⟩,⟨Z487,Z1520,(R u101 Z2738 101),Z4068⟩,⟨Z770,Z1858,(R (R Z3183 u58 58) u61 61),(R Z4157 u63 63)⟩,⟨(R (R Z994 u28 28) u52 52),Z2150,Z3712,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1340 u94 94) u122 122),Z2462,Z3988⟩,⟨(R (R Z572 u28 28) u44 44),Z1603,Z2790,Z4090⟩,⟨Z802,(R u101 Z1898 101),(R u64 (R u60 Z3277 60) 64),Z802⟩,⟨Z1056,Z2250,Z3868,Z1056⟩⟩,⟨⟨(R u71 Z367 71),Z1431,(R (R (R Z2562 u49 49) u52 52) u58 58),(R Z4009 u43 43)⟩,⟨Z609,Z1726,Z2834,(R Z4116 u43 43)⟩,⟨Z877,(R u37 (R u7 Z1971 7) 37),Z3388,Z877⟩,⟨(R Z1127 u94 94),(R u101 Z2313 101),Z3914,(R Z1127 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1165 71),Z2325,(R Z3923 u43 43)⟩,⟨(R u65 Z415 65),Z1447,Z2577,Z4015⟩,⟨Z632,Z1751,Z2843,(R Z4123 u51 51)⟩,⟨Z894,Z2011,Z3439,Z894⟩⟩,⟨⟨(R u65 Z71 65),Z1212,Z2367,Z3948⟩,⟨Z476,Z1509,Z2677,Z4055⟩,⟨(R u71 Z733 71),Z1814,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z4143 u43 43)⟩,⟨Z917,(R u121 Z2100 121),Z3616,Z917⟩⟩,⟨⟨Z186,(R (R Z1309 u25 25) u28 28),Z2411,Z3969⟩,⟨(R u91 Z522 91),Z1583,Z2753,Z4073⟩,⟨Z788,Z1869,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4164 u63 63)⟩,⟨Z1018,(R Z2169 u122 122),Z3775,Z1018⟩⟩,⟨⟨(R u71 Z320 71),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z2484 u128 128),(R Z3994 u51 51)⟩,⟨Z584,(R (R Z1654 u94 94) u128 128),Z2795,(R Z4102 u63 63)⟩,⟨Z809,(R u101 Z1932 101),(R u64 (R u60 Z3282 60) 64),Z809⟩,⟨(R Z1072 u69 69),Z2258,Z3879,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1172 71),Z2342,Z3928⟩,⟨Z440,(R (R Z1494 u89 89) u94 94),(R Z2591 u122 122),Z4021⟩,⟨(R Z651 u69 69),Z1755,Z2856,Z4129⟩,⟨Z901,Z2050,Z3510,Z901⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1219,Z2371,(R Z3952 u43 43)⟩,⟨Z480,Z1513,Z2685,(R Z4060 u51 51)⟩,⟨(R u71 Z742 71),(R (R Z1842 u44 44) u52 52),(R u121 Z3138 121),(R Z4148 u51 51)⟩,⟨(R u91 Z952 91),Z2112,Z3656,(R u91 Z952 91)⟩⟩,⟨⟨Z261,(R (R Z1313 u25 25) u58 58),Z2420,(R Z3975 u51 51)⟩,⟨(R u91 Z535 91),Z1588,Z2771,(R Z4078 u63 63)⟩,⟨Z795,(R u37 Z1880 37),(R (R Z3258 u123 123) u128 128),Z795⟩,⟨Z1022,Z2205,Z3782,Z1022⟩⟩,⟨⟨(R u71 Z330 71),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u121 Z2516 121),Z3999⟩,⟨Z594,(R (R Z1658 u94 94) u128 128),Z2799,Z4107⟩,⟨(R u65 Z847 65),(R u101 Z1936 101),Z3331,(R u65 Z847 65)⟩,⟨Z1098,(R Z2270 u124 124),Z3898,Z1098⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1183,Z2348,(R Z3937 u63 63)⟩,⟨Z455,Z1501,Z2632,Z4027⟩,⟨Z679,Z1760,(R Z2906 u128 128),Z4133⟩,⟨Z906,Z2054,Z3550,Z906⟩⟩,⟨⟨Z158,Z1223,Z2375,Z3956⟩,⟨Z484,Z1517,(R Z2699 u124 124),Z4065⟩,⟨(R u71 Z749 71),Z1846,(R u121 Z3149 121),(R Z4153 u51 51)⟩,⟨Z970,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3665,Z970⟩⟩,⟨⟨Z288,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2432,Z3981⟩,⟨(R (R Z569 u28 28) u44 44),(R u91 Z1592 91),Z2784,(R Z4087 u43 43)⟩,⟨Z799,(R u101 Z1891 101),(R Z3263 u123 123),Z799⟩,⟨Z1032,(R Z2220 u123 123),Z3854,Z1032⟩⟩,⟨⟨(R u71 Z364 71),(R u91 Z1425 91),(R u121 Z2529 121),Z4006⟩,⟨Z598,(R u101 (R u65 Z1703 65) 101),Z2805,(R Z4113 u63 63)⟩,⟨Z864,(R u101 Z1940 101),Z3339,Z864⟩,⟨(R Z1123 u94 94),(R u101 Z2307 101),Z3908,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1197,Z2361,Z3941⟩,⟨Z469,Z1505,(R Z2645 u123 123),Z4032⟩,⟨(R Z702 u94 94),Z1765,(R Z2911 u128 128),(R Z4139 u63 63)⟩,⟨Z911,Z2059,Z3569,Z911⟩⟩,⟨⟨Z180,Z1227,Z2379,Z3964⟩,⟨Z488,Z1553,(R u101 Z2740 101),Z4069⟩,⟨Z771,Z1865,(R (R Z3205 u122 122) u128 128),(R Z4158 u51 51)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2164 u122 122),Z3713,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u7 Z315 7),(R u91 Z1372 91),Z2463,Z3989⟩,⟨Z573,Z1606,Z2791,Z4092⟩,⟨Z803,(R u101 Z1899 101),(R u64 Z3278 64),Z803⟩,⟨Z1058,Z2251,Z3873,Z1058⟩⟩,⟨⟨(R u71 Z368 71),Z1432,(R (R (R Z2563 u49 49) u52 52) u58 58),Z4010⟩,⟨Z626,Z1729,Z2836,(R Z4117 u43 43)⟩,⟨Z879,(R u101 (R u71 Z1988 71) 101),Z3433,Z879⟩,⟨(R Z1128 u94 94),(R u101 Z2316 101),Z3916,(R Z1128 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1167 71),Z2329,(R Z3924 u43 43)⟩,⟨(R u65 Z424 65),(R (R Z1469 u25 25) u61 61),Z2586,(R Z4016 u63 63)⟩,⟨Z635,Z1752,Z2847,Z4124⟩,⟨Z895,Z2035,Z3458,Z895⟩⟩,⟨⟨Z87,Z1213,Z2368,Z3949⟩,⟨Z477,Z1510,Z2679,Z4056⟩,⟨(R u71 Z736 71),Z1817,(R u121 Z3132 121),(R Z4145 u43 43)⟩,⟨(R u91 Z945 91),(R u121 Z2102 121),Z3620,(R u91 Z945 91)⟩⟩,⟨⟨Z188,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2414,Z3970⟩,⟨(R u91 Z525 91),(R u91 Z1584 91),Z2758,(R Z4074 u51 51)⟩,⟨Z790,Z1870,Z3251,(R Z4167 u63 63)⟩,⟨Z1019,Z2198,Z3776,Z1019⟩⟩,⟨⟨(R u71 Z321 71),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z2485 u128 128),Z3995⟩,⟨Z585,(R (R Z1655 u94 94) u128 128),Z2796,Z4103⟩,⟨Z811,(R u101 Z1933 101),(R u64 (R u60 Z3283 60) 64),Z811⟩,⟨(R Z1073 u69 69),Z2260,Z3881,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1174 71),Z2345,(R Z3930 u51 51)⟩,⟨Z444,(R (R Z1495 u89 89) u94 94),(R Z2592 u122 122),Z4023⟩,⟨Z652,Z1756,Z2859,(R Z4130 u63 63)⟩,⟨Z902,Z2051,Z3512,Z902⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1220,Z2372,Z3953⟩,⟨Z481,Z1514,Z2689,Z4061⟩,⟨(R u71 Z745 71),(R (R Z1843 u44 44) u52 52),(R u121 Z3142 121),Z4149⟩,⟨(R u91 Z958 91),Z2117,Z3658,(R u91 Z958 91)⟩⟩,⟨⟨Z264,(R (R Z1314 u28 28) u58 58),Z2424,Z3976⟩,⟨(R u91 Z538 91),Z1589,Z2780,Z4080⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),(R (R Z3259 u123 123) u128 128),Z796⟩,⟨Z1023,Z2214,Z3783,Z1023⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u91 Z1421 91),(R u121 Z2519 121),Z4001⟩,⟨Z595,(R u37 (R u1 Z1672 1) 37),Z2801,(R Z4109 u51 51)⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),Z3333,(R u65 Z849 65)⟩,⟨Z1102,(R Z2273 u124 124),Z3900,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1193,Z2356,(R Z3938 u63 63)⟩,⟨Z456,Z1502,(R Z2641 u123 123),Z4028⟩,⟨Z682,Z1761,(R Z2907 u128 128),(R Z4135 u51 51)⟩,⟨Z907,Z2055,Z3564,Z907⟩⟩,⟨⟨Z161,Z1224,Z2376,Z3958⟩,⟨Z485,Z1518,(R u101 Z2729 101),Z4066⟩,⟨(R u71 Z751 71),Z1850,(R u121 Z3150 121),Z4154⟩,⟨(R Z991 u28 28),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3691,(R Z991 u28 28)⟩⟩,⟨⟨Z290,(R (R Z1338 u89 89) u122 122),Z2435,Z3984⟩,⟨(R (R Z570 u28 28) u44 44),(R u91 Z1597 91),Z2786,(R Z4088 u43 43)⟩,⟨Z800,(R u101 Z1892 101),(R u64 (R u60 Z3275 60) 64),Z800⟩,⟨Z1051,(R Z2221 u123 123),Z3861,Z1051⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1426 91),(R u121 Z2532 121),Z4007⟩,⟨Z602,(R u101 (R u65 Z1704 65) 101),Z2806,Z4114⟩,⟨Z868,Z1957,Z3382,Z868⟩,⟨(R Z1124 u94 94),(R u101 Z2310 101),Z3909,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1200,Z2362,Z3944⟩,⟨Z470,Z1506,(R Z2646 u123 123),(R Z4033 u63 63)⟩,⟨(R Z703 u94 94),(R (R Z1791 u43 43) u51 51),(R u121 Z2939 121),(R Z4140 u43 43)⟩,⟨Z913,Z2060,Z3570,Z913⟩⟩,⟨⟨Z183,Z1228,Z2380,Z3965⟩,⟨Z490,(R u91 Z1580 91),(R u101 Z2742 101),Z4070⟩,⟨Z777,Z1866,(R (R (R Z3206 u94 94) u122 122) u128 128),(R Z4160 u51 51)⟩,⟨Z1000,(R Z2166 u122 122),Z3715,Z1000⟩⟩,⟨⟨(R u7 Z316 7),(R u91 Z1373 91),Z2465,Z3990⟩,⟨Z574,(R Z1627 u28 28),Z2792,(R Z4094 u51 51)⟩,⟨Z804,(R u101 Z1901 101),(R u64 Z3279 64),Z804⟩,⟨Z1060,Z2253,Z3875,Z1060⟩⟩,⟨⟨(R u71 Z369 71),Z1434,(R (R Z2564 u49 49) u52 52),Z4011⟩,⟨Z628,Z1732,Z2837,Z4118⟩,⟨Z882,(R u101 (R u71 Z1997 71) 101),Z3434,Z882⟩,⟨(R u7 Z1135 7),(R u101 Z2317 101),Z3919,(R u7 Z1135 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
