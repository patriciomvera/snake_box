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
private def s2368755 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138548935098396) (lf 155653) (lf 155653)) (lf 89462576903014139050622984) (lf 101553310987325458780586000) (lf 1711438235534458972)) (node (node (lf 385041) (lf 109964048269376) (lf 385041) (lf 385041)) (lf 97318524526761) (lf 53332555702301) (lf 3326221)) (node (node (lf 10330428896601853558792) (lf 1884374) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723839311925) (lf 9445746396616225063072) (lf 3457353)) (node (lf 35736342700049) (lf 8412634141899923931268) (lf 68727060930661) (lf 11275395112))) (node (node (node (lf 11074117765) (lf 131952670539816) (lf 11074117765) (lf 11074117765)) (lf 10994736874783114616866) (lf 186923151433748) (lf 1153061708313116862)) (node (node (lf 5436219409) (lf 1753155) (lf 5436219409) (lf 5436219409)) (lf 7084346957107568115856) (lf 123709890863261) (lf 3424537)) (node (node (lf 10604478619) (lf 138554572243056) (lf 10604478619) (lf 10604478619)) (lf 140200686117023) (lf 129757741613220) (lf 3195229)) (node (lf 106113677893777) (lf 12101532530700077006856) (lf 139104396091621) (lf 14228185172))) (node (node (node (lf 22541666164741) (lf 17047060524) (lf 22541666164741) (lf 22541666164741)) (lf 3288719403) (lf 999917878962077846) (lf 141304359002305)) (node (node (lf 29139004465171) (lf 14362935368) (lf 29139004465171) (lf 29139004465171)) (lf 104465954029718) (lf 140202833862875) (lf 3309863)) (node (lf 990878240020267148) (lf 96718788228420168508112928) (lf 57731139051561) (lf 3244397)) (node (lf 55528357404707) (lf 1794243) (lf 1648378493627121710) (lf 92369177608216))) (node (node (node (lf 110511187435657) (lf 12885426234) (lf 110511187435657) (lf 110511187435657)) (lf 8781505959783715651750) (lf 6376104027) (lf 3227907)) (node (node (lf 116558434312324) (lf 1884367) (lf 116558434312324) (lf 116558434312324)) (lf 105565532782744) (lf 12986944728738600452128) (lf 3277119)) (node (lf 10671579287) (lf 1613893) (lf 1080992018976014504) (lf 3506553)) (node (lf 125905424130181) (lf 14832738445) (lf 111225344864161882050265136) (lf 138548666662936)))) (node (node (node (node (lf 1597573) (lf 11274764328) (lf 1597573) (lf 1597573)) (lf 89464347826477860678565896) (lf 132505178579145) (lf 14020102025498287898684)) (node (node (lf 1302673) (lf 14362869824) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 105181121531399715726917660) (lf 3260687)) (node (node (lf 88520954912905) (lf 125359358771296) (lf 88520954912905) (lf 88520954912905)) (lf 33538661785629) (lf 57731139018789) (lf 3244363)) (node (lf 87045020344130017658339344) (lf 127008023060679) (lf 68727060930605) (lf 475143))) (node (node (node (lf 13221798021) (lf 11543199788) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 121510599237829) (lf 8658067569)) (node (node (lf 11879456905) (lf 15301640259) (lf 11879456905) (lf 11879456905)) (lf 1387141674337476644) (lf 139103053717661) (lf 3195163)) (node (lf 33537319477269) (lf 1581121) (lf 131407143297191) (lf 3318163)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 139104396091565) (lf 15033491552))) (node (node (node (lf 40134926016521) (lf 1597492) (lf 40134926016521) (lf 40134926016521)) (lf 4228243499) (lf 119311441764505) (lf 141304224686305)) (node (node (lf 29138736029701) (lf 131954818023496) (lf 29138736029701) (lf 29138736029701)) (lf 4362543157) (lf 140202699612375) (lf 3326251)) (node (lf 2214846487) (lf 141300197630113) (lf 7047028777) (lf 3342703)) (node (lf 55528357437477) (lf 1679437) (lf 132507192058031) (lf 105563317338136))) (node (node (node (lf 7379382255801213173892) (lf 647226) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695688745) (lf 14832853147) (lf 3326211)) (node (node (lf 1252017190627065862) (lf 16913129596) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1414164371814563866) (lf 123710025212121) (lf 3440961)) (node (lf 14966841503) (lf 55531042021381) (lf 7449960491) (lf 3375485)) (node (lf 1368103) (lf 778319) (lf 9445818464107210014928) (lf 10469408796)))) (node (node (node (node (lf 4630585349) (lf 109962437656616) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 132505178546321) (lf 16980476124)) (node (node (lf 927837191354318982) (lf 131954281152576) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 123709890977949) (lf 3178773)) (node (node (lf 7969822186296669536392) (lf 17047486560) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1564735) (lf 13134568226422339960868) (lf 3211601)) (node (lf 106113677910173) (lf 1646665) (lf 110016382146554406048989228) (lf 1597447))) (node (node (node (lf 188423) (lf 13892943916) (lf 188423) (lf 188423)) (lf 90671650296583557193433100) (lf 120960574849172) (lf 70926889525313)) (node (node (lf 14027202705) (lf 16107044931) (lf 14027202705) (lf 14027202705)) (lf 11363464596172608667668) (lf 9298167940976811344028) (lf 3211553)) (node (lf 86322065875085) (lf 35738356162593) (lf 1071984270166769830) (lf 3490145)) (node (lf 8264866511433774596240) (lf 745549) (lf 130307497500845) (lf 1884295))) (node (node (node (lf 79791760605864921497911300) (lf 14227767348) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449600047) (lf 123709622493385) (lf 1157564759124345056)) (node (node (lf 46732801122309) (lf 14228774996) (lf 46732801122309) (lf 46732801122309)) (lf 35737953443865) (lf 9371954918371161129118) (lf 3375413)) (node (lf 6375596059) (lf 1153027620231053472) (lf 132506789404873) (lf 3482023)) (node (lf 55528894341157) (lf 7315496973) (lf 140203773452463) (lf 10201194520))) (node (node (node (lf 9887797121270329483268) (lf 15033172026) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695672361) (lf 53332555817045) (lf 3482023)) (node (node (lf 963857191877664902) (lf 123159530176596) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723839311931) (lf 141302345474265) (lf 3178821)) (node (lf 35736342749213) (lf 117111747322053) (lf 16040943787) (lf 3473789)) (node (lf 15503532199) (lf 1827023) (lf 9445818464106941382832) (lf 109961632350236)))) (node (node (node (node (lf 4630814725) (lf 14362673192) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 1744981) (lf 140203773386943)) (node (node (lf 3288473609) (lf 13423370312) (lf 3288473609) (lf 3288473609)) (lf 106114751733905) (lf 123709890928845) (lf 3227927)) (node (node (lf 32437539397651) (lf 17047519332) (lf 32437539397651) (lf 32437539397651)) (lf 12953575599) (lf 129757943210180) (lf 3490133)) (node (lf 123708011454623) (lf 12101532530700077023300) (lf 132507057873069) (lf 13422878792))) (node (node (node (lf 1237127) (lf 125355869110316) (lf 1237127) (lf 1237127)) (lf 792728653582860428) (lf 122609976533143) (lf 8657838145)) (node (node (lf 1220629) (lf 2080835) (lf 1220629) (lf 1220629)) (lf 1564839) (lf 1826911) (lf 3227941)) (node (lf 720662262378037388) (lf 96718788228421268288241712) (lf 62129454227529) (lf 3457381)) (node (lf 1351717) (lf 1679555) (lf 9298240007368015970476) (lf 16912539772))) (node (node (node (lf 92919001325701) (lf 1884212) (lf 92919001325701) (lf 92919001325701)) (lf 16040452267) (lf 1008925627905638600) (lf 1157563658807279808)) (node (node (lf 117108525703317) (lf 15034081376) (lf 117108525703317) (lf 117108525703317)) (lf 12953526441) (lf 53332689952801) (lf 3506485)) (node (lf 10805829787) (lf 565315) (lf 132506789388457) (lf 3408249)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 62129856716849) (lf 123155503644696))) (node (node (node (lf 95118293049477) (lf 16912449594) (lf 95118293049477) (lf 95118293049477)) (lf 62125695639569) (lf 53332555767885) (lf 3211529)) (node (node (lf 31337759301641) (lf 138552693194836) (lf 31337759301641) (lf 31337759301641)) (lf 68723570860077) (lf 8302034753247350751392) (lf 3211591)) (node (lf 35736342732825) (lf 125907571875973) (lf 68727060930667) (lf 10200743943)) (node (lf 26940786647049) (lf 62128917192781) (lf 860217) (lf 123155772080156))))) (node (node (node (node (node (lf 286739) (lf 17046929436) (lf 286739) (lf 286739)) (lf 89464347826477860678582308) (lf 101553901283135817486237712) (lf 1711438235534458940)) (node (node (lf 253959) (lf 12885549120) (lf 253959) (lf 253959)) (lf 106114751783085) (lf 68725987057693) (lf 3162383)) (node (node (lf 10330428900450345598984) (lf 16107880560) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35738221912093) (lf 1876069) (lf 3490121)) (node (lf 53328528744465) (lf 8412670172895966150788) (lf 62129722662989) (lf 11543830572))) (node (node (node (lf 13221601413) (lf 138549740404776) (lf 13221601413) (lf 13221601413)) (lf 11678351531) (lf 186922681532436) (lf 1153061708313116862)) (node (node (lf 82209907429036952849055752) (lf 1753283) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827497320592) (lf 139103322218653) (lf 3473689)) (node (node (lf 14631010459) (lf 17047617648) (lf 14631010459) (lf 14631010459)) (lf 17114325167) (lf 1062977070777794724) (lf 3244381)) (node (lf 123705863938193) (lf 114912455614661) (lf 132507057823949) (lf 1753095))) (node (node (node (lf 40133852209157) (lf 475188) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 122060220711062) (lf 141304358904033)) (node (node (lf 46732801122323) (lf 123158724870216) (lf 46732801122323) (lf 46732801122323)) (lf 1515577) (lf 140202833862871) (lf 3457321)) (node (lf 990879889489035404) (lf 141300197744825) (lf 7584161865) (lf 3309933)) (node (lf 55528894275619) (lf 1925315) (lf 132507192090855) (lf 94568200896536))) (node (node (node (lf 110512261177481) (lf 548922) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 6241869851) (lf 3252619)) (node (node (lf 116558702747780) (lf 16107044943) (lf 116558702747780) (lf 116558702747780)) (lf 1414164371881812010) (lf 12987084341976450695200) (lf 3326271)) (node (lf 12819095707) (lf 55531042054213) (lf 1925227) (lf 3539321)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 111225898279995991730552880) (lf 17046896664)))) (node (node (node (node (lf 13020217476) (lf 105564391079976) (lf 13020217476) (lf 13020217476)) (lf 97318121824393) (lf 132506252353741) (lf 140754468831452)) (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 105181121517887267174711324) (lf 3293455)) (node (node (lf 6789122479188201341064) (lf 15436873824) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570810925) (lf 59930162274341) (lf 3293515)) (node (lf 87046200935750735069642768) (lf 7896134315035445444742) (lf 62129722466349) (lf 1105978))) (node (node (node (lf 7231862348606289805445) (lf 105564659515436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 59926403964965) (lf 120960776315076) (lf 8658067553)) (node (node (lf 14026940553) (lf 15302418532) (lf 14026940553) (lf 14026940553)) (lf 1387141674337476628) (lf 139103053652125) (lf 3391773)) (node (lf 85835946946058649289785356) (lf 35738356260913) (lf 130857454854342) (lf 3342687)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 132507057627309) (lf 15301640199))) (node (node (node (lf 40134926082057) (lf 13422362676) (lf 40134926082057) (lf 40134926082057)) (lf 7449468971) (lf 123709622509769) (lf 141304224686273)) (node (node (lf 46730922074117) (lf 138551887888456) (lf 46730922074117) (lf 46730922074117)) (lf 31339638497305) (lf 140202699612319) (lf 3522861)) (node (lf 4228128799) (lf 869299194036617376) (lf 132506789404901) (lf 3408241)) (node (lf 29139809902597) (lf 6241755205) (lf 140203907735727) (lf 10201096216))) (node (node (node (lf 7379454313395251101828) (lf 1695802) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446959) (lf 14967070875) (lf 3350935)) (node (node (lf 10671562903) (lf 2080847) (lf 10671562903) (lf 10671562903)) (lf 35738222026805) (lf 123710025212113) (lf 3506497)) (node (lf 8191210140627843104918) (lf 97926090784102505085681668) (lf 1630363545496281130) (lf 3391869)) (node (lf 1324083581831888902) (lf 909391) (lf 9445818464107210014896) (lf 10469457948)))) (node (node (node (node (lf 2483134469) (lf 11274936360) (lf 2483134469) (lf 2483134469)) (lf 8560081976655523119240) (lf 132506252353681) (lf 140754468831452)) (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 139103053766869) (lf 3277077)) (node (node (lf 7969822190145161576584) (lf 15436906596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738356244527) (lf 1603338648727093284) (lf 3391829)) (node (lf 123705863954589) (lf 44535120437257) (lf 110016824868412175078228012) (lf 1105987))) (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (lf 90673421238059478307651620) (lf 990910679573102740) (lf 70926889394241)) (node (node (lf 7674638256168252833928) (lf 16107724912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1564857) (lf 9298167940976811278492) (lf 3277089)) (node (lf 121506572230805) (lf 35738221944865) (lf 130857387475110) (lf 3514795)) (node (lf 8265006124671624741008) (lf 876635) (lf 139104127393965) (lf 16107044871))) (node (node (node (lf 84122371432581) (lf 1753140) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 123709622493337) (lf 1157564759124345024)) (node (node (lf 83417800140907063963435012) (lf 1753167) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4362543145) (lf 1843297) (lf 3391797)) (node (lf 4228112407) (lf 9445602264933327044768) (lf 132506789404841) (lf 3506545)) (node (lf 55528357404677) (lf 14027432133) (lf 8855513644349823500462) (lf 13892780056))) (node (node (node (lf 95117487743109) (lf 15301640250) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446957) (lf 68725987057755) (lf 3514795)) (node (node (lf 1253401) (lf 125358553464916) (lf 1253401) (lf 1253401)) (lf 33539064504365) (lf 141302345474257) (lf 3195205)) (node (lf 35736342749209) (lf 125907840344261) (lf 130857723322538) (lf 3506557)) (node (lf 15503581351) (lf 1958095) (lf 9445818463007429755056) (lf 13892812828)))) (node (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 1400875) (lf 51132995510293) (lf 140754603065566)) (node (node (lf 5435957257) (lf 1597519) (lf 5435957257) (lf 5435957257)) (lf 132504104607913) (lf 139103322218709) (lf 3277079)) (node (node (lf 50031738724379) (lf 16108011632) (lf 50031738724379) (lf 50031738724379)) (lf 12953575583) (lf 129757943210148) (lf 3539285)) (node (lf 88521223381137) (lf 99135754491495030974873608) (lf 139104127639781) (lf 1105999))) (node (node (node (lf 1368199) (lf 15436447788) (lf 1368199) (lf 1368199)) (lf 1062946280693907620) (lf 122060287959238) (lf 70926084087873)) (node (node (lf 15944596496403) (lf 2080963) (lf 15944596496403) (lf 15944596496403)) (lf 1564823) (lf 53332690034719) (lf 3309861)) (node (lf 8117288054694580748428) (lf 96718788228421268288241696) (lf 62129454227497) (lf 3506533)) (node (lf 24741763391523) (lf 1794253) (lf 9298226494919463764140) (lf 2080775))) (node (node (node (lf 110511187370117) (lf 16107044916) (lf 110511187370117) (lf 110511187370117)) (lf 12819226791) (lf 977398781112287384) (lf 3162371)) (node (node (lf 117108257235077) (lf 15301640271) (lf 117108257235077) (lf 117108257235077)) (lf 12953526425) (lf 70925010313297) (lf 3522869)) (node (lf 10805829783) (lf 581699) (lf 128108474212521) (lf 3424633)) (node (lf 88255274414894044026257412) (lf 15906480325) (lf 62129722499121) (lf 125354526933016))) (node (node (node (lf 112711552966797) (lf 2080826) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 68725987057749) (lf 3227913)) (node (node (lf 18143619751945) (lf 17047388244) (lf 18143619751945) (lf 18143619751945)) (lf 68723570860061) (lf 9445746397716005191840) (lf 3227975)) (node (lf 53328528777241) (lf 125908377247941) (lf 62129722712109) (lf 10201653272)) (node (lf 57727649128485) (lf 62128917192777) (lf 206716776808504) (lf 125354795368476))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 94569274638376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826474012186542088) (lf 101553901350691461298487312) (lf 1711438235534327868)) (node (node (lf 9961593105864873607174) (lf 13893107776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849709) (lf 68725718556749) (lf 3211535)) (node (node (lf 10330428900450345582600) (lf 16913186940) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723839311917) (lf 59930430971973) (lf 3162443)) (node (lf 53330676293657) (lf 1630279) (lf 62129722662957) (lf 425991))) (node (node (node (lf 11074183301) (lf 17047027752) (lf 11074183301) (lf 11074183301)) (lf 15704883371) (lf 1531274456545656852) (lf 140203706269886)) (node (node (lf 10805715085) (lf 15033172035) (lf 10805715085) (lf 10805715085)) (lf 31339638464533) (lf 139103053717709) (lf 3490073)) (node (node (lf 14631026843) (lf 17047715964) (lf 14631026843) (lf 14631026843)) (lf 17114325151) (lf 131407277777063) (lf 3211615)) (node (lf 123708011454621) (lf 128107668906181) (lf 132507057823917) (lf 1753223))) (node (node (node (lf 22541666230281) (lf 12885426228) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 123709622509781) (lf 141304358904001)) (node (node (lf 29139004497941) (lf 125357748158536) (lf 29139004497941) (lf 29139004497941)) (lf 35737953542185) (lf 123710025162911) (lf 3522857)) (node (lf 1302559) (lf 141300197744817) (lf 7584161833) (lf 3285391)) (node (lf 29140078370853) (lf 1925339) (lf 140203907735787) (lf 10200973336))) (node (node (node (lf 110512261243017) (lf 1597498) (lf 110512261243017) (lf 110512261243017)) (lf 26941189365801) (lf 1558297154291458074) (lf 3260675)) (node (node (lf 1237015) (lf 16107823216) (lf 1237015) (lf 1237015)) (lf 1414164371881811994) (lf 12987084341976450596896) (lf 3350935)) (node (lf 14966579355) (lf 55530236715013) (lf 7449976939) (lf 3187075)) (node (lf 94569275629700) (lf 663631) (lf 111225898279994892218925104) (lf 92369446043676)))) (node (node (node (node (lf 1089541) (lf 11274838056) (lf 1089541) (lf 1089541)) (lf 128104447385737) (lf 132506252353737) (lf 17181941996)) (node (node (lf 1433735) (lf 125357211287616) (lf 1433735) (lf 1433735)) (lf 106114751766697) (lf 123709890978005) (lf 3326223)) (node (node (lf 7969714099905612644488) (lf 131956428636256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810909) (lf 1603340847951945796) (lf 3342667)) (node (lf 87046201075363972919820304) (lf 8486430125394151096454) (lf 68726792429645) (lf 12885426183))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (lf 33538393350181) (lf 120960776315028) (lf 8658067521)) (node (node (lf 11879587985) (lf 1884227) (lf 11879587985) (lf 11879587985)) (lf 1387139475112755220) (lf 9298167940976811344076) (lf 3522845)) (node (lf 85837127663781805736280084) (lf 35738356260897) (lf 130857454854310) (lf 3408225)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 139104127590605) (lf 15301927012))) (node (node (node (lf 79790579942186610048679940) (lf 647220) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 123709622509721) (lf 141304224555201)) (node (node (lf 46732801155093) (lf 17047289928) (lf 46732801155093) (lf 46732801155093)) (lf 3825639465) (lf 140202699579551) (lf 3309873)) (node (lf 2080595991) (lf 1153027620231119024) (lf 128108608659657) (lf 3441009)) (node (lf 55528894308389) (lf 7315497029) (lf 140203773485287) (lf 13087473688))) (node (node (node (lf 1155085) (lf 14227767354) (lf 1155085) (lf 1155085)) (lf 35737416605737) (lf 122060556427418) (lf 3416479)) (node (node (lf 14429659287) (lf 2080975) (lf 14429659287) (lf 14429659287)) (lf 35738222026797) (lf 141302345490653) (lf 3522881)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 16040960235) (lf 3416479)) (node (lf 11745435815) (lf 1712335) (lf 8892402629997261095088) (lf 105563585773596)))) (node (node (node (node (lf 2483200005) (lf 13892911144) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 8855446076609906966728) (lf 141304358887647)) (node (node (lf 1140957193) (lf 17047224384) (lf 1140957193) (lf 1140957193)) (lf 132504104607917) (lf 121510733455517) (lf 3162391)) (node (node (lf 7969822190145161560200) (lf 131956697071716) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738356244511) (lf 1603340847750348836) (lf 3424597)) (node (lf 106113677910169) (lf 57729259970569) (lf 132507057873125) (lf 1597575))) (node (node (node (lf 581639) (lf 14362705964) (lf 581639) (lf 581639)) (lf 90673421238059478307651596) (lf 122610110881991) (lf 8657969249)) (node (node (lf 1812111379) (lf 16912449603) (lf 1812111379) (lf 1812111379)) (lf 1515687) (lf 9298154428528259072156) (lf 3326241)) (node (lf 121506840682637) (lf 70922862567457) (lf 1908841) (lf 3391845)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 9298240007368016167116) (lf 16107233392))) (node (node (node (lf 92918464454789) (lf 15033172020) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 119311307448473) (lf 1157564759124213952)) (node (node (lf 83418980732527781374738436) (lf 1753295) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4362543129) (lf 53332690051153) (lf 3424565)) (node (lf 6375596055) (lf 1153027619828400288) (lf 128108608430249) (lf 3252619)) (node (lf 55528894275589) (lf 14832771277) (lf 9372026984762365821102) (lf 116558433779736))) (node (node (node (lf 95118293082253) (lf 1884218) (lf 95118293082253) (lf 95118293082253)) (lf 35737416572945) (lf 68725718605909) (lf 3547567)) (node (node (lf 13745439023113) (lf 15436775508) (lf 13745439023113) (lf 13745439023113)) (lf 33539064504349) (lf 141302345474209) (lf 3227973)) (node (lf 53328528793625) (lf 125908377215173) (lf 1941613) (lf 3539325)) (node (lf 1035923583082487942) (lf 1712209) (lf 1056873) (lf 116558702215196)))) (node (node (node (node (lf 11074084997) (lf 125355600674856) (lf 11074084997) (lf 11074084997)) (lf 32438613270563) (lf 186923151433796) (lf 140754603065534)) (node (node (lf 3288604689) (lf 14227767363) (lf 3288604689) (lf 3288604689)) (lf 132503030800529) (lf 123709890928797) (lf 3326231)) (node (node (lf 10404368998033204142098) (lf 16913318012) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 17114341567) (lf 1062977070777794724) (lf 3391835)) (node (lf 106113677893785) (lf 12101532526851584983048) (lf 130307900350637) (lf 1695879))) (node (node (node (lf 1630343) (lf 131952938975276) (lf 1630343) (lf 1630343)) (lf 1062946280693907596) (lf 122060287959190) (lf 141304359002353)) (node (node (lf 29138736029715) (lf 13422420040) (lf 29138736029715) (lf 29138736029715)) (lf 1368215) (lf 1576312102422429726) (lf 3211559)) (node (lf 990879889489084564) (lf 96718788228421268288176160) (lf 7047258185) (lf 3539301)) (node (lf 29139809902627) (lf 1925325) (lf 1957999) (lf 2080903))) (node (node (node (lf 110512261111941) (lf 16912449588) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 1008925627771322520) (lf 3187075)) (node (node (lf 117108525670533) (lf 15302516836) (lf 117108525670533) (lf 117108525670533)) (lf 12416524441) (lf 53332555735073) (lf 3359035)) (node (lf 12819112095) (lf 1614019) (lf 132506789159081) (lf 3449251)) (node (lf 95119098552453) (lf 13758931085) (lf 111225898279995991999184976) (lf 15436283928))) (node (node (node (lf 139271) (lf 12885450816) (lf 139271) (lf 139271)) (lf 91882494582086001678942224) (lf 53332555767837) (lf 3326217)) (node (node (lf 84626873552489231146975240) (lf 15034138720) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35738221977645) (lf 9445746397716005126304) (lf 3342663)) (node (lf 35736342732817) (lf 125908377182341) (lf 68726792478821) (lf 10470088732)) (node (lf 57727112224777) (lf 53331750363153) (lf 2072701) (lf 15436316700))))) (node (node (node (node (node (lf 1106053) (lf 11274715176) (lf 1106053) (lf 1106053)) (lf 89464347826477860678582280) (lf 123709085556937) (lf 1711436585126035516)) (node (node (lf 1187975) (lf 116561118134336) (lf 1187975) (lf 1187975)) (lf 106114751783081) (lf 68725718556701) (lf 3244303)) (node (node (lf 88520954929289) (lf 2080982) (lf 88520954929289) (lf 88520954929289)) (lf 68723839311901) (lf 59930430971941) (lf 3195211)) (node (lf 53330676293649) (lf 1468216364241534982) (lf 68727060930637) (lf 1105972))) (node (node (node (lf 13221666949) (lf 11543150636) (lf 13221666949) (lf 13221666949)) (lf 15704899755) (lf 1531274456545656852) (lf 2105473)) (node (node (lf 10805715081) (lf 15033983072) (lf 10805715081) (lf 10805715081)) (lf 33538661720085) (lf 121510330736797) (lf 3522841)) (node (lf 1286173) (lf 1144019871287591070) (lf 128108608413863) (lf 3277151)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 139104396091597) (lf 15033171975))) (node (node (node (lf 40133852274697) (lf 548916) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 119311441764553) (lf 141304358772929)) (node (node (lf 46731190542357) (lf 15436677192) (lf 46731190542357) (lf 46731190542357)) (lf 35737953542169) (lf 140202833862815) (lf 3309867)) (node (lf 2214846491) (lf 141300197695665) (lf 62129453998121) (lf 3309935)) (node (lf 24741763391493) (lf 1053962173398220994) (lf 140203907735783) (lf 10201022488))) (node (node (node (lf 6198790635083801870468) (lf 13422362682) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622121) (lf 14967087323) (lf 3293443)) (node (node (lf 17044108140563) (lf 16912449615) (lf 17044108140563) (lf 17044108140563)) (lf 1414163272302936090) (lf 12987084341976316379168) (lf 3408193)) (node (lf 14966579351) (lf 55531042086981) (lf 7315742763) (lf 3219847)) (node (lf 125355869642884) (lf 647239) (lf 132507192107217) (lf 94568469331996)))) (node (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 123709085524113) (lf 17181941980)) (node (node (lf 1433759) (lf 15436611648) (lf 1433759) (lf 1433759)) (lf 97318390276241) (lf 139103322218715) (lf 3490065)) (node (node (lf 7969822190145161576596) (lf 138553498501216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570745373) (lf 1603340847951945764) (lf 3178833)) (node (lf 88521357631641) (lf 8486466157489704943750) (lf 68726792429613) (lf 12886007872))) (node (node (node (lf 73735) (lf 109962706092076) (lf 73735) (lf 73735)) (lf 59926672416805) (lf 118761551593620) (lf 70926889525345)) (node (node (lf 14027071633) (lf 1884355) (lf 14027071633) (lf 14027071633)) (lf 1387141674136010772) (lf 8265136760400524181660) (lf 3178785)) (node (lf 85837127663781805736280076) (lf 70922862583869) (lf 127558852591782) (lf 3440993)) (node (lf 7084274890716363292816) (lf 8560262142083443753096) (lf 139104127590573) (lf 1884167))) (node (node (node (lf 79791760533807327459983364) (lf 1695796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468967) (lf 119311441666201) (lf 141303419248833)) (node (node (lf 46732801187861) (lf 14227767375) (lf 46732801187861) (lf 46732801187861)) (lf 3825639449) (lf 8265145767599913156766) (lf 3326257)) (node (lf 4228112411) (lf 1153027620231119008) (lf 128108608659625) (lf 3457393)) (node (lf 55528088969221) (lf 7315628109) (lf 140203773485231) (lf 109961363914776))) (node (node (node (lf 9887797112474236461060) (lf 1753146) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26941055115281) (lf 1810525) (lf 3449251)) (node (node (lf 14429708439) (lf 14363033684) (lf 14429708439) (lf 14429708439)) (lf 35738222026781) (lf 123710025212065) (lf 3547567)) (node (lf 18144022470681) (lf 97926681115943859833552900) (lf 15906726059) (lf 3441021)) (node (lf 127005338443943) (lf 1695943) (lf 9445818464107209818288) (lf 13087506460)))) (node (node (node (node (lf 4630683653) (lf 116559507521576) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 8265082710607389065360) (lf 141304358756543)) (node (node (lf 2214731785) (lf 13422362691) (lf 2214731785) (lf 2214731785)) (lf 132503030833297) (lf 139103053766813) (lf 3211543)) (node (node (lf 1269787) (lf 138553766936676) (lf 1269787) (lf 1269787)) (lf 1432179320012783646) (lf 13134568226422339960868) (lf 3473749)) (node (lf 123705863954585) (lf 57729796874249) (lf 139104396091627) (lf 13422362631))) (node (node (node (lf 1122439) (lf 123156845821996) (lf 1122439) (lf 1122439)) (lf 95119232770189) (lf 122610110881943) (lf 8657969217)) (node (node (lf 1812127763) (lf 16913031292) (lf 1812127763) (lf 1812127763)) (lf 12416508055) (lf 9298167940976408625308) (lf 3178789)) (node (lf 121506572181645) (lf 96716463925156082222497824) (lf 7584161893) (lf 3424613)) (node (lf 2885984291) (lf 1695949) (lf 8855504637150434525356) (lf 16912449543))) (node (node (node (lf 110510650499205) (lf 15301640244) (lf 110510650499205) (lf 110510650499205)) (lf 16040468655) (lf 123709622395033) (lf 1157564758318907584)) (node (node (lf 86321931657349) (lf 15033172047) (lf 86321931657349) (lf 86321931657349)) (lf 3825541145) (lf 53332690051105) (lf 3473717)) (node (lf 6375858207) (lf 1597507) (lf 132506789388489) (lf 3375481)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 1974385) (lf 14362542104))) (node (node (node (lf 112711552868493) (lf 16107044922) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446953) (lf 68725718605853) (lf 3178761)) (node (node (lf 18143619768329) (lf 131955623329876) (lf 18143619768329) (lf 18143619768329)) (lf 68723570860085) (lf 9445746397716005191888) (lf 3342661)) (node (lf 53330676293663) (lf 117111478853765) (lf 62129722712165) (lf 3383707)) (node (lf 1384489) (lf 53331750395977) (lf 1056825) (lf 14362574876)))) (node (node (node (node (lf 13221568645) (lf 15436415016) (lf 13221568645) (lf 13221568645)) (lf 58827831877675) (lf 1531274456545656852) (lf 140754602934462)) (node (node (lf 5436088337) (lf 14228676692) (lf 5436088337) (lf 5436088337)) (lf 132504104607889) (lf 139103322218701) (lf 3408153)) (node (node (lf 120407194837147) (lf 2080998) (lf 120407194837147) (lf 120407194837147)) (lf 140200686117039) (lf 127558718357668) (lf 3440987)) (node (lf 123705863938201) (lf 12101532530700077023240) (lf 139104127639725) (lf 14227767303))) (node (node (node (lf 1122313) (lf 138550008840236) (lf 1122313) (lf 1122313)) (lf 1062946280693858444) (lf 118761685827734) (lf 141304359002337)) (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 12819161239) (lf 123710025195735) (lf 3227943)) (node (lf 990879889489084556) (lf 96718788228421268019740704) (lf 7047258153) (lf 3359083)) (node (lf 55528088969251) (lf 1794255) (lf 62129856929839) (lf 85772107743256))) (node (node (node (lf 92919001391241) (lf 2080820) (lf 92919001391241) (lf 92919001391241)) (lf 16040583343) (lf 1794139) (lf 3195139)) (node (node (lf 85772108734596) (lf 1884239) (lf 85772108734596) (lf 85772108734596)) (lf 106115288604825) (lf 12987084341976450695248) (lf 3391803)) (node (lf 14966595743) (lf 1630403) (lf 1080992019110232232) (lf 3473785)) (node (lf 125905692598437) (lf 15906611405) (lf 111225898279995991999184944) (lf 131951596797976))) (node (node (node (lf 253969) (lf 13087801408) (lf 253969) (lf 253969)) (lf 91882494649641645491191824) (lf 68725987057741) (lf 3195149)) (node (node (lf 10330428900450345598996) (lf 15302574180) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35738221977629) (lf 9445746397715736690848) (lf 3408201)) (node (lf 53330676293661) (lf 7822338331541218279556) (lf 68726792478765) (lf 11274616839)) (node (lf 57727649128457) (lf 62128917192721) (lf 68726792364093) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246a493c2730671 0x10aa494c9130a6e 0x1204273492b86ea 0xf0c005448187f2) (w 0x24b61b1841c8787 0x154c497c1f1042d 0x231c0f888109263 0x6941a849338a7e)) (q (w 0x68c0c98090926b 0x24de3b686d28327 0x1db43ac49398eb2 0x1b5249ec76b1277) (w 0x126c305493f8cde 0x19843aa87089283 0x1c4a4a1c005076a 0x12941e349458eda))) (q (q (w 0x19d437649478926 0x25263a887388ddb 0x2536287894b8dae 0x198600286630cc1) (w 0x21432f87670d09 0x1d743744663800a 0x104c27e494f8eb6 0x254e3b6876a92a3)) (q (w 0xcec30289558dce 0x89c11e4957830a 0x256e339871892b3 0xaa24aec93f0edd) (w 0x15d4303495f839a 0x6640d6809092c3 0x258e14a8350835b 0xaa24b2c1d10551)))) (q (q (q (w 0x19ac3464967838a 0x1a3637e866b810a 0x14434187650ced 0x6a40484969810a) (w 0x25b6243860492d7 0x10724b7c95b0db1 0x1b5438a82a90a12 0x25c6302876f0cde)) (q (w 0x1b4c4b9c76d0d3d 0x25de33a86da92eb 0x12441e349798556 0x12a4308497b8942) (w 0x25fe0bc834092fb 0x1d6a4c0c54f0a59 0xb4419f49838eba 0x261e4a9874a930b))) (q (q (w 0x26263b5876d0e59 0x1ccc398498b89c6 0xd02375c6eb0e63 0x126c216498d92aa) (w 0x2646254860e931f 0x1834307859f128d 0x264e24e842c928f 0x1c1a4cac361085d)) (q (w 0x2141da86850ece 0x1a563b28694932f 0x222a4ccc29b0be1 0x1e2c005499b8c7e) (w 0x1d7439b499d90ca 0x26862068500933f 0x268e3d088d10121 0x1d6244fc89f0015))))) (q (q (q (q (w 0x24dc37349a5928a 0x77c2ad8212934f 0x26ae2d7860c9353 0x26b6415829b1079) (w 0x26b414682911121 0x1aa63b386a8935b 0xe2429746978d2e 0x26c64a7833e935f)) (q (w 0x26ce273866f0e5d 0xeb41d583d30705 0x26d62d4860c8707 0x1d2c4dbc76d0e69) (w 0x26e614380908e97 0x1ab249dc93b0e69 0x19c436b46ad8cea 0xa1c0f682169377))) (q (q (w 0x9540ae8090937b 0x26fe399877282bb 0x7b44e0c3190581 0x1ce43a887169387) (w 0xd2c18e8650938b 0x252c28949c786aa 0xeaa4e5c2ad1393 0x18724e6c35d06be)) (q (w 0x19341aa49cf863a 0x274e3a8877093a3 0x10fa4eac94f0681 0x19c43af49d78712) (w 0x276e2e3861c93b3 0x1f5a4eec1f10429 0x182a4efc7dd0712 0x17ca4f0c3db07b2)))) (q (q (q (w 0xac24f1c2910b52 0x1aaa4f2c341134e 0xe2440c46ab8eda 0x16bc28d49e7903e) (w 0x27ae4d3834093d3 0x1f8210cc1df0431 0x25bc21149ed8602 0xc7c190809093df)) (q (w 0xbf4175882893e3 0x18e431b890c93e7 0x1f9c31f894693eb 0x251e3fc88011006) (w 0x27de20684570a01 0x2424fcc4070a01 0x12a421649fb8502 0x187a4ffc0d913fb))) (q (q (w 0x280e31f8a018986 0x281644685a11121 0xed2503c4c70c3d 0x190430647078e0e) (w 0x282e1ba85189413 0x28360d2864f06a5 0x10924e8c1ab13a1 0x109636c86730e32)) (q (w 0x1dbc339c75d0e29 0x109621282ae941f 0x28460ce819f1115 0x17ea212c47b0849) (w 0x252c1544a138a92 0x14f448c4a158a26 0x3341554a178bf6 0xe7404d83989433)))))) (q (q (q (q (q (w 0x286e3ae876e8137 0xbdc157895d0c05 0x287e2358624943b 0x28861c785550715) (w 0x288e13d83ff0bc9 0x275a512c2eb0551 0x1c141da4a2781da 0x95c04847058cba)) (q (w 0xc7430f4a29815a 0x189c31b87ed1457 0x200c3fb84c30bf6 0x28be2088090945b) (w 0xa2e14f828b0121 0x1ffc32185c70c35 0x1ff44018a2d0986 0xc744ed4a2d8fee))) (q (q (w 0x18d43f687ff1463 0x1fe42fd86390c4e 0x28b640187fd145a 0x171c519c1f10a59) (w 0x1f943fe8803146b 0x28de51685350a92 0x171c51cc3890a55 0x200c3fe87f71477)) (q (w 0x36c2174a3d8a6a 0x28dc51e87f0947f 0x7c42974a37945a 0x1fc43fb8a3d8712) (w 0x15142a187e50ffa 0x1ffa516ca2d0a6a 0x242516ca2d146e 0x12fc21d42898512)))) (q (q (q (w 0x29062cb85e8946f 0xa2c19084c70c45 0xe2a521c5c70be2 0x171c295861b0986) (w 0x7841be851e948b 0x29262a6851e948f 0x78c0054a4b86ea 0x196c3b28690949b)) (q (w 0x24206ac00501aa 0x852348c15f015a 0x24f43014a4f83c2 0x1a243a286e094a3) (w 0x1002370c085062e 0x1abc387818b0096 0x93404286830cba 0x197604f82030412))) (q (q (w 0x69c14c82df06a5 0xf7c2b783c694a7 0x295e18582a894ab 0xaa252cc4930861) (w 0x29765168a5b9272 0x18cc0c2898d0c05 0x29862a7821094bf 0x14ba531c9390555)) (q (w 0xe7a532c3890a9a 0x17ea533c54707f6 0x6c0054a698c56 0x29ae076810f0226) (w 0x8424b5c19712d5 0xb04005834503c2 0xf6c00f837e94db 0x78410a851b0a3e))))) (q (q (q (q (w 0xbcc4b34a6f948e 0x1134315891094e3 0x19bc3b7860694e7 0x1ccc352466f8daa) (w 0x3fc53bc76114eb 0x29dc0804a798bf6 0x49253dc04b0bf6 0xbb419c4a7d82c2)) (q (w 0x298e53185fa94ff 0x184a540ca27123d 0x15d43094a838b66 0x2a1e2878a8588de) (w 0x2892540c44f1501 0x3342114a899392 0x2a360dc82ac9517 0x2a3e2fd89391449))) (q (q (w 0x412548c94d0551 0x2a560bd8a938096 0x2a5e23e8363083d 0x80a54cc18501fd) (w 0x14e428b4a9b83d2 0x3b421f4a9d86c6 0x2a864b98712953f 0x144a39ac7350a25)) (q (w 0x108c38b86710e72 0x1d6433687348e2f 0x2a8e0bc833a8e6b 0x2a8a384c7090769) (w 0xfec2734aa585de 0x19b43898420954f 0x2aa60638a948cdb 0x2aae16989d51425)))) (q (q (q (w 0x143a556c54b0a35 0x11f42104aaf8aea 0x27564ea85fa9563 0x2752559c63902fe) (w 0x19c43614ab58c6e 0x27664ec86c28ce3 0x144a55bc63514c5 0x9b45554ab986c2)) (q (w 0x2af605c8a629577 0x1bfa55fc9750209 0x1a140424ac1926e 0x9cc16a8ab48d0b) (w 0x19d633a86a6956b 0xab4353c9390bf5 0x1a863ae86a09587 0x1ce2562c5810c05))) (q (q (w 0x5ec273473993a6 0xa4c141809093a7 0x180c4c385e4958f 0x283e50784209593) (w 0x110a361c9bb0d85 0xab24ddc0e50972 0xb1c15846d38da6 0x2b3623d89109597)) (q (w 0x1082567c2f70555 0x2a341084ad188f6 0x29e439985350db2 0xd3407f86270d4a) (w 0x7b44e1831901ca 0x33408246a5859e 0x1cbc2734a8d859e 0x17ec4d9875a95a7))))))) (q (q (q (q (q (q (w 0x180a4d9c63507f6 0xbdc3024ad585e2 0x2b6652885fa95af 0xe7a56dc5370b02) (w 0x11442194add87fa 0xbac1554adf893a 0x2b8e2ba861095c3 0x2b9608289750555)) (q (w 0x414369c9730da5 0x73429d820892e7 0x2ba60668ae495cf 0x2b92386c70d0769) (w 0xc0444a4aeb818a 0x200c17f889495db 0x2bc6241860495df 0x1082579c4a90861))) (q (q (w 0x2bde1558af592de 0x29c00d810900d1 0x2be6146834c8213 0x14aa4e1c2d91385) (w 0xc9430e4afb8b8e 0x19ee3aa867a95fb 0x2bfe3ad875d0e99 0x1237ac7550de9)) (q (w 0x50a32dc7650cb6 0xaba580c0750336 0xafc10b4b0385ee 0xa740cd805f0216) (w 0x2c1619283230122 0x10f2583c1e10a35 0x1812584c0e50972 0x2c3636a8b0b9436)))) (q (q (q (w 0x2c463158b0f8556 0xaac23780cd15e9 0xc2c0668b13859e 0x2c5e3c58090962b) (w 0xb6c07681f114d9 0x151447e89091036 0x17ec29a89711216 0x243431387a9114e)) (q (w 0x2c660f88a6494db 0x1dac3b6875914d9 0x189c48685890c12 0x293a536c46f0616) (w 0x3b41c58a4f80ba 0x7c4160852f0016 0x7c41604b1b8a9e 0x23f448580ed163b))) (q (q (w 0xb0c166881b063a 0x133a536c64514da 0x3b4075861f08ce 0x6541a744cf8582) (w 0x294c26781ed0122 0x12c258fc2df063a 0x1462258c4b70776 0x29b41a744b78aae)) (q (w 0x17f420c84b1033a 0xf5420b4a6d863a 0x172c2f585ef0aae 0xb6c5364b218122) (w 0x29b658a888b0fb2 0xc2c1668b0d12cd 0x2c341544b238c56 0xfec2f24b0d8c56))))) (q (q (q (q (w 0x42c105834a964b 0xc740ce80eb0582 0x17c4708090964f 0xb04085803b03e2) (w 0x143c47f4b299386 0x240c48085891636 0xe407688a311aa 0x12c40ce8b271652)) (q (w 0x12b2593c31d0bfa 0x16e61ef85b9078a 0x1dbc3ae87150839 0x2cae2c486091653) (w 0x7c07684590229 0x1534292837f0582 0xde4107855e965b 0x95c12e800b003e))) (q (q (w 0x189459685d3011a 0x109405c851b063a 0xefc233852106c2 0x16e425683c50782) (w 0x1064258819d0452 0xc2c58682c30bfa 0xf64290408d88de 0x106411485b9011a)) (q (w 0x74085408d8bfa 0xec00580d7084b 0x78440c455f8582 0x157c01c80ed0016) (w 0xee41e084ac965b 0x2c8c59684b08773 0x17f420c83b908de 0x12c40ce831d011a)))) (q (q (q (w 0x2c3416185fd0832 0x236237830b14da 0x208440e85890a1d 0x1cdc15780b9164e) (w 0x1dbc377875d0db6 0x2c8c31586050eea 0x11bc1858b0d0586 0x163c2c48914964f)) (q (w 0x2342fc8b26965b 0x29b41858419161a 0x19410a408d88de 0x24a42a181f1118a) (w 0x1082593c9150a6a 0x1db43ac85fb054a 0x1dbc3ae87150ed6 0x182416f8b27054b))) (q (q (w 0x18ac1858b2d103a 0x2c9e0e881b91646 0x1822585cb0b0eb5 0x21da4dfc719137e) (w 0xa9456b86090b12 0x1812596c30b0a6a 0x842597c62b054a 0x2c6c2e9825704ba)) (q (w 0x189459588210f6a 0x12b41e283bf08ce 0x2cb4291836107b2 0x6e459382db063a) (w 0x2c8c315830b011a 0x16e41dc846f14da 0x2362fe84190452 0x14d429183610839)))))) (q (q (q (q (q (w 0x6e40e882a50fb6 0x1dbc3ae87150c56 0x148c0f0800a84af 0x2c9e3bd841d06c2) (w 0x1f72595c5370a1d 0x2cac3ed8b270a9e 0x1d7438a873704ae 0x1f042c486090ede)) (q (w 0x2c54185808d0fbe 0x11bc5368b230c56 0x106411485b90772 0x153c28c408d8bfa) (w 0x2c9e20e888f06c2 0x202a596c1170271 0x1d7438a8b23164e 0x18ac2c486090ede))) (q (q (w 0x7445954b278616 0x1d7439b8b27111a 0x22442c486090ede 0x8a423785b9011a) (w 0x1064536862b0616 0x28d4447408d8bfa 0x1d7439b850f0a6a 0x7442c786090ede)) (q (w 0x18ac185880b111a 0x17e42874a359646 0x2c9e3ae87370bf3 0x163c58686090ede) (w 0x2cc6315830b03a2 0x20743d688dd163d 0x19142378b231662 0xb0c18e834c963f)))) (q (q (q (w 0x1f6c14d81d1161a 0x28d43228b1f0f82 0x29b45918b150616 0x188251ac08d08de) (w 0x172c2d184ad08ce 0xa6c0488b21063e 0x6743e0877b0fa6 0x191425881a10322)) (q (w 0xc7416c83528c43 0x2c7e32287c10536 0x2c861f983ed0be1 0x2cc616f829b06a9) (w 0xc74599c2db069d 0x19143108b1f166b 0x17f420c846f1646 0x2c06b810a8c43))) (q (q (w 0x82e07582c10416 0x1e3c4428b1b111d 0x35c0054b1b85ba 0x221458d8b05163f) (w 0x202c16e85590f1e 0x23451a86210f92 0x12c45368b230772 0x2c5423784190bfa)) (q (w 0x188602f80b2811b 0x24401c80370225 0x28d627f83f1098e 0x29b620789f10c3d) (w 0x2222582c29906a9 0xb743c7887f14d6 0x13c427a87c9166f 0xc940484b398c8e))))) (q (q (q (q (w 0x1640054b3b8646 0x130c076843c967b 0x22245a0c44d167f 0x13ac2748a349687) (w 0x294c1a982870c3e 0xb745a181ab063a 0x26e614c89b8946b 0x187c27784c706a6)) (q (w 0x1dec3e9831d05b2 0x2c5459c8a350f92 0x130c3eb4a35811a 0x191c18e8b398c3e) (w 0x23458a87c9168b 0x191c0d58b34968f 0x2d262a5888e966b 0x2d2e30f84c31111))) (q (q (w 0x2d360468b47166a 0x17a25a7c5c7111d 0x22342098b4f1692 0x18a42ba858f1122) (w 0x1d743b786050c0e 0x2cec4308a710daa 0x2214185846f169a 0x2cd440582cd0f1e)) (q (w 0x2d2651a808d168e 0x1dd437786db12cd 0x190c44885890c12 0x202c1668b490c4e) (w 0xc2c2378b47166a 0x1e62046ca35011a 0x207a51ac7810a92 0xd7c1d34b358a92)))) (q (q (q (w 0x2cd44634b4786ba 0xd7c1f78a44966b 0x152c2968afb0076 0x14c2522c5c70c8e) (w 0x20725a4c03b007a 0xaa25a6c1d1038a 0x29b427f4b518cde 0x2a536c6470986)) (q (w 0xb6c076811300b6 0x2425a9c4570356 0x2d4a5aac31b0632 0x241c04687bd1176) (w 0x3941604b53811a 0xf541d34b578622 0x2d4c44a4b5987b2 0x2d4e0468b150fc6))) (q (q (w 0x2cac0f88a650fb5 0x1cdc3e087d704ae 0x1624304876f0eba 0x95e591830b0c52) (w 0x2d6425684670875 0x241c39bc44f0712 0x23448f82570aaa 0x10641148b530b72)) (q (w 0x20942378b150bfa 0x2444237808d1646 0x209212bc08d16a6 0x674166810b167a) (w 0x3b42a188030bf6 0x233405c80cf05b6 0x22ec3de87e3120e 0x1db43ac8421112a)))))))) (q (q (q (q (q (q (q (w 0x1dbc3ae87150ed6 0xc2c31485890c12 0x2cae2a188c68b73 0x2c5423782570b71) (w 0x95e0468923011a 0x16e60ce81ab0961 0x17cc1ef856d078d 0xb344b34b538be2)) (q (w 0x113c16d8a6a96b7 0x1ef43f189070b72 0x29ae20c85fd1176 0x29cc16d80ed021d) (w 0x6ac57b89070172 0xc2c166862b1222 0x25863b7896094e7 0x6ac5398b311049))) (q (q (w 0x189c31589110fc6 0x2cf44984a7388de 0xa6c3de88bb123e 0x1bbc36d8b5a9663) (w 0xc2c1668a130ec6 0x2cc6598882496b7 0x1f8c4668b5b05b6 0x147a535ca7314d6)) (q (w 0x2c2af8a73803e 0x95c53588948abf 0x1472046cb15011a 0x1d4310425783be) (w 0x29ae1c4843a8a3b 0x27c4048828306a1 0x29b62258a6c962b 0x2d6e2e285990bdd)))) (q (q (q (w 0x2d762a885c70be1 0x2196432897b0fd5 0x2cc1f080750969 0x2d1e5a38b5287c3) (w 0xd525a9c5ab0bdd 0xefc2564b5f8c9e 0x286c56b4b61876e 0x2d8e0e688389437)) (q (w 0xbdc56b82a51619 0x1d143444b658a8a 0x2d9e01f810c8d13 0x4525b4c7050de1) (w 0x119c27f834301c6 0x2cc1f0807500e6 0x115c2dc840f00c2 0xedc1df84b480e7))) (q (q (w 0xede1c484408687 0xefe2378ad710f5 0x2b3a1f0ca6d10dd 0x1d6436d8a2d019e) (w 0x1dac3ba876d0dde 0x1e2c1f044b595ae 0xfc41f684fe87c3 0xfd42de85e294db)) (q (w 0x2db60678b0e96d7 0x173430e4b6f861a 0x1a0c3b286ae96e3 0x626042818916e7) (w 0x2125bac5bd0a65 0x16f42ee4b7396e6 0x171c2f54b778c4a 0x2dee1c28a6696f3))))) (q (q (q (q (w 0x25625b3cb670411 0x27c418f8b7d80ea 0x2d6a5bfc97b1176 0xbdc3f54b5b8826) (w 0x16942914b81861a 0x22345c2c3611707 0x6e429a8971083a 0x1d6417b8b0d0bf6)) (q (w 0x1d7438a876b0eda 0x25c63158ad70ede 0x26b459e8931111d 0xb3c16687c91016) (w 0x11bc43089710586 0x17f420c83b9011a 0x2e1e448888b0f1e 0x223c3e487371101))) (q (q (w 0x33429a85431112 0x10642fe8b110bf6 0x1dac3b6875905ee 0x222c315846f15ae) (w 0x174c2aa892e8e6f 0x105425c83c50c36 0xfd41ea84df095a 0x2cec03a819b0c42)) (q (w 0x2d8459e846f0646 0x22545b084cf0772 0x1964445862b0f1e 0x10560f885fd0bae) (w 0x2c06b80590215 0xa3c048818f01d6 0x202c44784150502 0xb0c16782cd0f92)))) (q (q (q (w 0x1dac3b6872d0e6e 0x18ac5c3886115ae 0xee4237878f1116 0x10562fe841916c2) (w 0x2452256caf50559 0x33425644cf839a 0x8e42348a54895b 0x2e40dc8139047e)) (q (w 0x21ec17b8b11161a 0x2d540d080751222 0x2d841dc846f063a 0x1a92396c5fd0832) (w 0x5b416c87e3019a 0x33458846a58c8a 0x21ec3f1873785ee 0x1cdc3ef492f9222))) (q (q (w 0x191457ac90d10ee 0xd441a582db125e 0xf541ef85ee970f 0x2e262e5861c87ab) (w 0x24bc0488af50c8a 0x2e1c2dc81a10322 0x17f420c8b6108de 0x14c25c3c4150e5a)) (q (w 0x1ec429a8b8b8b8e 0x2b5c58687bd054a 0x1e2c3da862b05ee 0x2e3601d803d0f52) (w 0x42c29a855f1229 0x3ac05c82a5039a 0x2bd45888b0d05b6 0x18ac17b8ad70322)))))) (q (q (q (q (q (w 0x21dc410809116aa 0xa341418293121a 0x11bc5c68b87052a 0x17f420c8b610772) (w 0xb0c598455f882a 0x17f418e8651059a 0x2d540d083550fc6 0xb0c1678b61063a)) (q (w 0x24257ac5fd0832 0x6443ef87c10d4a 0xd2c1a685b90342 0xb3c1668b6115ea) (w 0x1a962fe84190586 0x1ed43c089310f61 0xb0c16686a5006e 0x2082352c55f082a))) (q (q (w 0xb343528295051a 0x1f022afc4150abe 0x1a9631487c716ca 0x1d643b6871315a1) (w 0xbdc40485450bf6 0x18a435280cd161e 0x1c4e2a28a628d4b 0x2cc617b8b0d819a)) (q (w 0x1a9443887d91036 0x18a416c82db16cb 0x9642338624970f 0x77411f823914aa) (w 0x2445b282598016 0x4d40d081910ca2 0x2e1c1a5834d0b72 0x2d841dc846f0e5a)))) (q (q (q (w 0x175c20a85fd0832 0xb02396c55f0c52 0x2e1c3de8b8d863a 0x11bc39680390076) (w 0x242396c55f082a 0x64432887c104b2 0xd342dc81350342 0x2d841dc8af50696)) (q (w 0x175c20a85fd0832 0xb3416782c30abe 0x16e44e341358e5a 0xb0c16781350ef6) (w 0x105420c85fd0e5a 0x1f6a09ac55f0bae 0x110a12cc7c1039a 0x59422c86250a52))) (q (q (w 0x42c087813900b6 0x2c0fa807901ae 0x2d9402dc0eb0582 0x17f45c3834f0ca2) (w 0x64431485d70832 0x16c328834e82cb 0x2445aa816480b7 0x10645b083b908de)) (q (w 0xa4c141828d0bfa 0x1dbc56b878a82cb 0x15142fd875b0eba 0x18a423781650f02) (w 0x16e402d4165851a 0x1e043e0809116aa 0x59416182cf059a 0x4d414682830526))))) (q (q (q (q (w 0x2d8420a855f0bae 0x16e20c85fd0772 0x4d63218b5b1675 0xaa410d81b90475) (w 0x1bbc36e86db05c6 0x2b5c3b487750eee 0x596237886105ee 0x25ec3c781351129)) (q (w 0x2d421dcc88510fe 0x1d417b82390372 0x295444a8b3b10c2 0x124423781650aea) (w 0xc44442887f0f1e 0x16c1dc88910c52 0x22542e2861c82cb 0x286c36a43b98c4e))) (q (q (w 0x220458c880a882b 0x150c2a2888f1112 0xbdc56d85fb111a 0x2b5c3b5876d0eb2) (w 0x1734447455f8c52 0x225444484c30c4a 0x1cb6442887f12f6 0x22220b2c05b02ca)) (q (w 0x67c3b5cb37089a 0xb3c16687c91016 0x22520b2c05b02ca 0x1e3c44289c79676) (w 0x22442af88609437 0x5942378a1b052e 0x202c14789c694ab 0x1e3c52a8af5859a)))) (q (q (q (w 0x16c3968165110a 0xd54327892282cb 0x8f2396c31d05b2 0x1d420985ef0ae2) (w 0x2d54327859914ab 0x21ac3c5887710ca 0x169411d4b19824e 0x86c06681b904b2)) (q (w 0x1b6c1718acf0552 0x1dd43bb86ef0dba 0x2d5259bc2f70ed2 0x1ef43278b7f14aa) (w 0x181c2ba88ed063a 0x193c1aa82db166e 0x1cb418e831108de 0x248c58c82f7034a))) (q (q (w 0xc7443d472d863a 0x3b446a8b5494ab 0x2c6608a810f006e 0x2cde16d835509e2) (w 0x2d6e3e9877b16a9 0x33409c8075166e 0xb9456781170172 0x1ddc37786dd0db6)) (q (w 0xbdc56b87690eea 0x11bc396862914aa 0x2d52396c311034a 0x1e2c3e388090a3a) (w 0x6e450e451d90d6 0x8f411c80b90aea 0x2c645ad423d8272 0x86c11e8075026e))))))) (q (q (q (q (q (q (w 0x1b7417282e3022e 0xbdc56b87690eee 0x189c27984f10a3a 0xb0c16782cd06aa) (w 0x69423783110e5a 0x2b3c06687e2826f 0x2b5c3ba86ef0db6 0xb0c16d887b047b)) (q (w 0x24d41a586270c8e 0x4de0d2846f026e 0x2d52279c86b162d 0x147618e87bd11da) (w 0x3ac0b58133021d 0x1cb6323887a8267 0x4dc149851d069e 0x281c43d4a1d834a))) (q (q (w 0x147450e83470122 0x1e2c09b82830526 0x4cc048434790d6 0x191c27884ed0f7a) (w 0x4ce0d282db069e 0x1f8a278ca071245 0x1b6c56780cd1672 0x18a456b87750dde)) (q (w 0x1ed42788090943b 0x191c11e44f1943a 0x1f0211ec4f10c4e 0x8f4278c2cf059a) (w 0x188a099c46f0266 0xfcc1f888ed0c8e 0xa4c28e83470266 0x4dc14a828d0506)))) (q (q (q (w 0x12c202dc05b02ca 0x17f402d84190ed6 0x4de1678af68267 0x1e3c4b583231129) (w 0x8f65a785ee82cb 0x1dbc20986070aea 0x224444a875d1676 0xaac31386290daa)) (q (w 0x4cc40582cd16de 0x11bc58987c902ca 0x17f420c83430962 0x1fb4067830d0f1e) (w 0xa3c50d416580b6 0x18a4587434782ca 0x286c14b86079122 0x5941a3880b059a))) (q (q (w 0x1fb4067830d08de 0x283c302416580b6 0xc340678b12868f 0x83a52ac7ed143b) (w 0xb04005810703ba 0xb74099896b03da 0xd0c2588a550f92 0x1e3c43f85fd0832)) (q (w 0x2d2a083c05b02ca 0x106425881338c86 0x181c02d81650bfa 0x1fb418680cf112a) (w 0x202c166846f00b6 0x25ac3b54107820e 0x10641a184b10502 0x41c02d878f0bfa))))) (q (q (q (q (w 0x22540998606820f 0x41c40582cd0267 0x5942fe84190962 0x16c3f6830d019e) (w 0xb3c099410788de 0x33c0b281070f92 0x12c423787ed061a 0x41e2fe841900b6)) (q (w 0x248a099c2db16bd 0xa9415741658c52 0x200c46680cf0a86 0x1dd437786db1246) (w 0x1cc0998165077e 0x10642dc84b108de 0x1ce5c0831d0bfa 0x1c01b80e30215))) (q (q (w 0x1cc5aa40e38072 0x16e416d80e30686 0x12d2039c4190bfa 0x4ce412887b059a) (w 0x16e416d80730695 0x4da039c5fd0832 0x2e0418e87e3019a 0x13d41a6413788de)) (q (w 0x106425882d90696 0xabe03981370bfa 0x2e0425a8b6d0fd5 0x11bc15784f1077f) (w 0x33457b42af80e6 0x2e0423787e309eb 0x1efc0678af68c0f 0x119c30f4a559702)))) (q (q (q (w 0x2e0427a8a549627 0x189c1a982c308de 0x29560398137055e 0x187c3f182cf0c0d) (w 0xabc3138a5509de 0x10642588073026e 0x11bc09940738bfa 0x38c0488a0702ca)) (q (w 0xa4c28e834305b6 0xa3414185b9052a 0x10642fe84b100e6 0x5ac23481228267) (w 0x244075813309da 0x16e416d80e30a3a 0x17f420c83430962 0x38e03982930506))) (q (q (w 0x2e0431484f50fbd 0xa3407184f1077e 0x16c0838073052a 0xc74420405b88de) (w 0x3ac59e810a80e7 0xb6c14c82870122 0x17f42dc8b3281c7 0x20a2083c0730832)) (q (w 0x20dc588812385ee 0x3341678351034a 0x11bc03981070f86 0x17ec33687588267) (w 0xb3c0918b0e826f 0x41c091c7c3019a 0x171457e416b88de 0x20f4420897b0516)))))) (q (q (q (q (q (w 0x20b43158629106e 0x4cc0b588310f06 0x5ae32288408267 0x10642dc82db0695) (w 0x2102039c0730bfa 0x1cc09142af8c8e 0x1ce099862708de 0x20a2071cb1f01c5)) (q (w 0x1d6c3ae876f15ae 0x5ac41e85450bf6 0x38c40282cd0c4e 0x11bc03981330692) (w 0x48c41687831062 0x1ce099846f0c4e 0x23402d81071055 0x1cc50e87e681c7))) (q (q (w 0x41e046805b1056 0x41c3e182af01c5 0x16c41580730962 0x16e20c85fd011a) (w 0x242039ca651101 0x223a046c297050a 0x121c5b740e383e2 0x2db2091c7ed020f)) (q (w 0x157c4484133890e 0xf1a0b5c47b12e2 0x2544260861916a6 0x104c19381350c86) (w 0x202a157c08b0112 0xd0e2a283278ed6 0x1514405434994c6 0x1d641a185fa877f)))) (q (q (q (w 0x45c17286df0eda 0x1d41a480b90276 0x271a1a1c31110c2 0x4ee05c813b00ea) (w 0x22521a4c4c30879 0x5ac44584699686 0x121c25a44b190c2 0x4ec56844ed8fda)) (q (w 0x16c18882e5022e 0x1b7417b878f110a 0x1d7438a87690eee 0x4ee23d8ad70ede) (w 0x2c6c44644f59116 0x2c0c2138b2f0a12 0x109e23d82f710fe 0x222459e80ed0215))) (q (q (w 0x1c5427a84270172 0x1dbc377875d0db6 0x222c23d8ad70eea 0xb0c430878f10fe) (w 0x109e25882cd1016 0x202c16180e30421 0x109a071c535059a 0x12c4166880b0ed6)) (q (w 0x6e407182a4884f 0x1dd437786db1606 0x1fb424380cf15ae 0x12c4430842701c7) (w 0x5ac50884ec854b 0x222407682c0884f 0x63c04881ed1436 0x38c3c788850336))))) (q (q (q (q (w 0x109c166880b0586 0x2cea071c861054a 0x130430f42a5855e 0x21fc1dc83c7055f) (w 0x18ac4458627110a 0xee644a86291122 0x2ca258c0530015 0x172c04884b100ee)) (q (w 0x16ac27e85ef098e 0x21fc15283b90816 0x222c313878f110a 0x225431488910c56) (w 0xee42058b528963 0x6a44b58b3b0b96 0x222c44888950962 0x38c313862b0c52))) (q (q (w 0x38e3c7888500b6 0x3341868487161d 0x146444644b1859e 0x2a2c2ba83610a0a) (w 0x1ccc3b787190c06 0x1b5436c85350eba 0x218417b8acf14c6 0x38c3e482cf019a)) (q (w 0x24403b83e289db 0x131c22d85cb074a 0x14042f785f30986 0xee420585ab09fa) (w 0x222c4488895054a 0x13b4313862b0c52 0x221443f805b0832 0x258203bc0e30f1e)))) (q (q (q (w 0x1b5424389590eba 0x68c17b8acf0fda 0x2cec1918861014a 0x2963c78885026a) (w 0xee42d5840b0479 0x222c4488895014a 0x13b4313862b0c52 0x1f2406682cf00ee)) (q (w 0x4ec430407781c6 0x2341a18890814b 0x1e3c44283251676 0x2244586880a81c7) (w 0x38c046828f0f92 0x16c44a83251676 0xbdc03b878f110a 0x38e052888b10c2))) (q (q (w 0xb3c16683270f91 0x296052888b01c6 0x121c4308af50969 0x1e3c44280a50fda) (w 0x190c4fb40a580ee 0x2234526852281c7 0x108c2ba83610a0a 0x1ccc3b787190c06)) (q (w 0x14d436a86d90eba 0x1f240668a630556 0x21fc0b5888b08d2 0x4d643082f70f1e) (w 0x24209dcb1d111d 0x202c140828f0416 0xb0c16782cd0f92 0x1e3c442887f026a))))))))) (q (q (q (q (q (q (q (q (w 0x4ea09ac0a500ee 0xa3c09dc09101d6 0xb0c166880b0502 0x1fb425887c90246) (w 0x1e3c44280a5026a 0x109c43040a580ee 0x2b40ae4135814a 0xa041df889082bb)) (q (w 0x298c4458193050a 0x33443082f702d6 0x1e3c44281350f92 0x27ea09ac0a500ee) (w 0xb343e4880b031e 0x1e3c4428135059e 0x4d603b80a5015a 0xb3440582810275))) (q (q (w 0x12c43e481230586 0x2b40ae81350fda 0x1dc3c78885014a 0x23459d8a06814b) (w 0x222c4488895052e 0x294313862b0c52 0x1de442878f00ee 0x1892052c7770db9)) (q (w 0x151448a40ad8972 0xf0400541238a7e 0x4fc06b8125026b 0xc6c5aa80751602) (w 0x1dc02d82db0696 0xd2c18e88ec8277 0x4ee03b813b05b6 0x8e202ac055041d)))) (q (q (q (w 0x197c002416b844e 0x8f61c4886e8417 0x2e1a142cacd125d 0x21c443b82a588f6) (w 0x1f6415287de864f 0x206c2a2890c854b 0x33457b8a6308f6 0xb6419382f7054a)) (q (w 0xc741a8834b0c8a 0xa1609d8077050a 0x254409f846b0249 0xd4418d8b5500ea) (w 0xf140b542a58c9e 0x50c0708125004a 0xc6c5aa8075027e 0x2cc449140e18632))) (q (q (w 0xa9443d87e3104a 0xb6414283510c8e 0x16c09d80e10696 0x1892092c0770832) (w 0xfc4476816b863a 0x1dc092828587e6 0xd2c3e980e0824b 0x4ec09282c3059e)) (q (w 0x49603b805b0832 0x178c09dc5bd0c49 0xc9e3448084854b 0x1efa1a1c6470fc5) (w 0x191c1a980cd05b6 0x1b6c3fc831d159e 0x12d4377847b1006 0x4cc51687eb0ec6))))) (q (q (q (q (w 0x17c5aa41339702 0xc743238352874b 0x83c0ee800a8773 0x1fbc59e87fd03e2) (w 0xb3c16187bf0fca 0x2b5a099c133059a 0x33c1a343bf941e 0x4ce5c08133090e)) (q (w 0xf0618e864506a5 0x4ca1f1c40f0121 0x13f203bc077024a 0x131c092c62316d6) (w 0x11ec35241338c8e 0x4ce4f88132884f 0xe32084c0370211 0xd7c1c5438d86be))) (q (q (w 0xe3e1af838e8717 0xe0222dc3f30ba9 0xfc4268438186ba 0x12c61f985d288d3) (w 0x3c20fac03b03e9 0xfb420b40f18072 0x1a601b806887db 0x1aa033c03700cd)) (q (w 0xd741bf406b806e 0x105e1f8869086ff 0x3a225ac3f31451 0xf9420240e98062) (w 0x10061f28400880b 0x1321c3c035070d 0xbc027404d805e 0x1460178050809f)))) (q (q (q (w 0xdba1b5c35906d5 0xfa425e436f86b2 0x13461f585c0897b 0x100a1b6c35906d9) (w 0xcc0f5440387ca 0x13b629e893283d7 0x289227ac2d91379 0xd7c51045098592)) (q (w 0x16ae43588648abf 0x288a12bc54f04ad 0xbc4b445b98c76 0xe0e4e683828b83) (w 0x26ca2e9c2d714f5 0x18a456d45d58a86 0x197e3f789468c0f 0x29ba336c6471485))) (q (q (w 0x2c845a346898012 0x19761f2865c8d23 0x12334c6690009 0x199c00246658cca) (w 0x199e3438084800b 0x212341c6830109 0x1a3c05140858d16 0xed638583b48147)) (q (w 0x1192343c71d08c9 0x1cfc2b544658e3e 0x1d44380456b8eee 0x1a3e3a8874e8d17) (w 0x28a352c7330e05 0x1db434340a38e66 0x1b2e37786ca8d0f 0x1a0a362c6ef0d89)))))) (q (q (q (q (q (w 0x1d9c33f46838eca 0x1b563b386f28cff 0x82a36dc7670e41 0x1d9c383420b8ece) (w 0x1b7e3aa86fa8dbb 0x1ae234cc7550d31 0x1d5435f46b98eaa 0x19963a286648d7f)) (q (w 0x212002c7290009 0x1ca41da40858e52 0x19f6372867c876b 0x1a72340c6e50d01) (w 0x1b9435a469d8dca 0x1b2637286c88d6b 0x1b8a367c6e50d9d 0x1b9433446e38dca))) (q (q (w 0xd761ae800a8cd3 0x2a1abc3570015 0x1e44005435f86be 0x1bbe44d800a8dcb) (w 0x2a379c8990015 0x203c00546fb905a 0x1c0e45d800a8e03 0x2a383c8ab0015)) (q (w 0x22bc005470b8fde 0x1c66451800a8e2b 0x2a38ec8490015 0x1f34005471f90fe) (w 0x1ca645b800a8e43 0x2a399c8a70015 0x241e3400b9166 0xf1e3ca83c68013)))) (q (q (q (w 0xd6e1f3835b070d 0xe2a1c3c3ef0719 0xfbc1c7438b87de 0xd5e3c98356871b) (w 0x1b921afc03d06bd 0x1e6c377402d805a 0xf1e3ce83c6871f 0x1bca2afc3ef0abd)) (q (w 0x1e0c37d46e58f32 0x1bce3c087008ddf 0x1c1a37dc7bd0e05 0x1df438547018f5a) (w 0x1c1e3d887148e07 0x227a385c7a50e31 0x1e1c38e47158f42 0x1c763c7871e8e33))) (q (q (w 0x1ca238fc77b0e41 0x1ea439947218f72 0x2e3da800a8e53 0x197a2e9c5490ba5) (w 0xb24544465f8fe6 0xf8643583e08e67 0x76232ec14b0cb9 0x198435b87090b1a)) (q (w 0x7343fd41d98cb6 0xf6c21846b78fca 0x193c1a843db87be 0x185c27c473f852a) (w 0xe3c33147458a02 0x17342b9474f86ae 0x9ac2bc89968ae7 0x235c3d386628ea3))))) (q (q (q (q (w 0x20343314755914a 0x14fc40d475b9026 0x1734295475d9212 0xf9c346835a8ecb) (w 0x1a3613885e487cf 0x1d9e1fd86a115a5 0x2aa23b4c04b14cd 0x1d9e0bd847d0ece)) (q (w 0x139a3b5c26d14fd 0xfec54983a10836 0x1cc43b6c04b0a8e 0x1df61fc89968eef) (w 0x1c72351c68b0d45 0x2438c47818012 0x1bbe00486ee8f07 0x1e3e418883d0b4e))) (q (q (w 0x8223c8c0410409 0x4123c9c04b0a8e 0x184a3cac0450306 0x244ce47998b52) (w 0x15041b185128f37 0xd841c283988f3b 0x15d42de85190a56 0x1a2c34785e50bc6)) (q (w 0x1ea639884e68f43 0x1c323d8c3f509f9 0x116a3dac47108f2 0x1f36295852f04ba) (w 0x1f9e47f81c91069 0x1d4a3f7c0c71561 0x11a421d47538e62 0x1d2c2ef480f81de)))) (q (q (q (w 0x25143f7474b8a1e 0x6140bc87f8905b 0x7260e4850e9093 0x1bfa3c1c84f0f05) (w 0x25bc3f746ff936e 0x203e407843e90cb 0x27aa43fc9a70675 0x2b9a44ccae105d6)) (q (w 0xbc080489b8096 0x7145b1489f8062 0x1c0e00487029147 0x1e02453c9a70671) (w 0xc6c5634781910a 0xab2455c355069e 0x16f430e48af92ee 0x2438a48b38622))) (q (q (w 0x22ee4d382a8916f 0xdce1b9854d0a31 0x1082497c5770bbd 0x15dc287493388e2) (w 0x256634786d6928f 0x1bca35fc6bf03d5 0x7a45ba49618012 0x258640a896092d3)) (q (w 0x251c28b83670db9 0x9e41ff80a286cf 0x2dcc0c640a3808a 0x108c1e5836c92e3) (w 0x25ee34186f10842 0x2b82051c1830145 0x118421049b3819a 0x5cc0aa80fe937b))))))) (q (q (q (q (q (q (w 0x27362d78610938f 0x22324fbc8411232 0x27dc320882b139a 0x27ee53882ad039a) (w 0x281e42f86411089 0x283e320864b1245 0x283c44a863d1121 0x1d642fd85451423)) (q (w 0x27ee50389fb126e 0x61457481ff1131 0xc4c19c4a1b85d6 0x3a40804a1d84ce) (w 0x1a6c1b680010082 0x227c34183270de2 0x235c32488e28003 0x5cc18a833a9443))) (q (q (w 0x287451080011447 0x1b9c21183cb1436 0x15242a28a7512b6 0x2bdc36c89370a7e) (w 0xb5c1758ae114c6 0x4fc2de8a1e9437 0x16cc03c85df0f06 0x184438c85750b3e)) (q (w 0x209c3f4833f0622 0xbb417786ed0d1e 0x17ec4ea87630ebe 0x216c0c2854504ee) (w 0x217c31f863d10aa 0x29d40824a1f85ae 0x286c36c80450302 0xb5c4fd8a1f15c2)))) (q (q (q (w 0x286e03c871893f7 0x27541768143104e 0x216c0c2854504ee 0x1fa431f863d10aa) (w 0x334063885f140e 0x27ee16b89fb0172 0x108a503c2630405 0xf2c2114a1f86b2)) (q (w 0x11e426f4a218842 0x641044a2987f2 0x93c2f14a438082 0x12c526c3fb040e) (w 0x1d7c34787630d8a 0xf3420f4a5584d2 0x29be1fc84790bca 0x29ee1f283e909c9))) (q (q (w 0x944101850b0bbd 0x139253fc269049a 0x260c2fd4a89897a 0x9dc4d885fa9563) (w 0x16bc48a49b18a8a 0x1d1e3a384d0959b 0x5cc4d84ad3810a 0x178a56dc2d7062a)) (q (w 0x24321f5c3e507d6 0x244257ac63f0c7a 0x2c0657a89230c92 0x24424cdc99b1129) (w 0x138a581c6410c9a 0xbc0814b0d8976 0x5dc4d8402f8062 0x81a588c2d3062a))))) (q (q (q (q (w 0x199a58bc203001e 0x2b843e246bf8d7e 0x15142fd876312ee 0x1a1258cc7c905a6) (w 0x27540de820b030e 0x142406180d1143a 0x2c4458c87c505d6 0x17ec3b186ed12ee)) (q (w 0x1f7c16982770a8a 0x18fc31e87c90fb2 0x1de43e587e30c82 0xd9c3424b198fa2) (w 0x27ee4fd8b189637 0x21cc12881cd1635 0x1e242ba85af0bbe 0x54c308886910c6))) (q (q (w 0x27cc53c87951266 0x26dc3478843019a 0x1d643af8675128a 0x26c44ea85fb0ec6) (w 0x21dc0c2854504ee 0x21ec31f863d10e2 0x41258cc7c705ae 0x29e258dc0450302)) (q (w 0x143a58fc17502a6 0x190443d41bf837e 0x2c64597c8611643 0x9dc41549fb93f6) (w 0x7341564b1984e2 0x2cce18e83509663 0x209c2d9859f0f05 0x9dc0c289d4966f)))) (q (q (q (w 0x1b9a59cc54505ae 0x168441c482d905a 0x103427e4839907a 0x2b362d48acc967b) (w 0x2d0e42d85a110ad 0x23742d380090e01 0x240054b47922a 0x16842d68b4b91ca)) (q (w 0x16a42d98b4a969f 0x1e042d3889096a7 0x2d1e5a78b4696b7 0x183a5afc5a10c15) (w 0x117c45b49fb93f6 0x189425c84e30916 0x1a141fc85bd0db6 0x167c2dc85e50bbe))) (q (q (w 0x1a3c30885750b66 0x20cc18883130e62 0xbbc4d887610ebe 0x61458885fb05da) (w 0x23c447b82771672 0x190431f863d110e 0xb5c46788d10f3e 0x22de46888b69623)) (q (w 0x23464368b1111f5 0x151447b863d11f5 0x27ec3ea860f11a2 0x23a4004872091a3) (w 0x2fc0738a7893f7 0x243c32389249623 0x2d8605b82e69673 0x251c1b385830db9)))))) (q (q (q (q (q (w 0x160e25e8a2886cf 0x29224a3c3e70ed1 0x28a6211891d06c2 0x24740dc8a9b14c9) (w 0x177a514ca29120a 0x28a446545bf8b7e 0x251c4bd4a2994aa 0x1d843528759128a)) (q (w 0x1b1447387b71452 0xab40e689170396 0x1d8c33a879512ee 0x17ec3ac8945019a) (w 0x2ce4449494785ae 0x25ec1f38a669453 0x1edc4a3826903f2 0x25143b086a511ce))) (q (q (w 0x73451487950eb2 0x25dc4d982ad0396 0x17ec3b18675019a 0x159c2ef497b85ae) (w 0x29bc38482e90ad2 0x29e40fc8661029a 0x5d458f8a8d1622 0x6f4514893312f6)) (q (w 0x3344d982ad0396 0x239c45a87b710ba 0x19d43ab80a510f2 0x1d644a2876312ee) (w 0x23e42fd875f0d1e 0x15a646887e105ae 0x2492473c1eb040d 0x21744d988930c8a)))) (q (q (q (w 0xb5c2fd876312ee 0x21e42b489210fc2 0x81a2b4c8d111f2 0x19844bdc209036a) (w 0x2bec1c489049453 0x14d42a488cb124a 0x292648e85451242 0x21722b4c8d10ad2)) (q (w 0x17ec3b189771366 0x29be3f0887905ae 0x130c4a88b3b0c45 0x8c41e8806e9537) (w 0x6ee0dd821d0466 0x8c64688a6f11f1 0x4921e8c94710b9 0x1a3c1e8890f0986))) (q (q (w 0x241416b85fb0ebe 0x29c442e4125863a 0x4940a28ac7107e 0x23a418e835104c6) (w 0x17ec3b189770f72 0x4cc58a412585ae 0x23e409289248267 0x49649088930fc2)) (q (w 0x29c441f82951665 0x1d8c4bb892510ba 0x224c3f082d70bf6 0x234443c8231024a) (w 0x4964688a490ad2 0x1d8c4bb89b3100d 0x2092118c7c10bf6 0x8c41e8c80b0c82))))) (q (q (q (q (w 0x18f441242319046 0x8c416a83d08ad3 0x8c640b87c11046 0x8c6118860f1045) (w 0x6144f282731009 0x146440d81b90b5e 0x20941b0863f0a3e 0xbac36c895b1516)) (q (w 0x207440380cd1366 0x14d441188210a6e 0x208c1e888230ad2 0x15a622584fa87a3) (w 0x183a468c31d1401 0x205c411823107a2 0x8c609288090f82 0x8c41e8c2cf100d))) (q (q (w 0x265a118c1250f82 0x76a4a3c89f143e 0xcc0da86670d72 0x32c07d82070412) (w 0x15e423a83eb128e 0x180c30285890b0e 0x25144a9868f143a 0x60437686c50cea)) (q (w 0x27543b187590ebe 0xb5c2fd860715b6 0x146a0dac2f104ee 0xdb421141db8a9a) (w 0x107c020836c8d73 0xdb24f2ca93020a 0x1bc435c4a439486 0x54c0a682e88d73)))) (q (q (q (w 0x1ae638286b8829b 0x287c4998b6913c9 0x29261ac841c93cb 0x9a452a86f11485) (w 0x1d8c36289970e0a 0xf941f484de94df 0x107c4998a6e87d3 0x29243b18675113e)) (q (w 0x1cc41f48759128a 0x161c3004a498ec2 0x2922588c48515b7 0x19d43ca89e502ea) (w 0xfa43ac89450ec6 0x1ae21f4c7610e62 0x189235cc041143e 0x24622b8c4b90ae2))) (q (q (w 0x279648a89090c86 0x1c3c0258405073d 0xc54341800107ce 0x2c6c44f82e30846) (w 0x6041a0400185ae 0x2442524c2750e1f 0xed43a14b158c8a 0x1b3413f45918b22)) (q (w 0x193c58a427f810a 0x2c5632188fa8e87 0x211258fc64511f5 0x2112599c2f105ee) (w 0x25dc5998a19036a 0x6d616b85fb0ec6 0x2ce642a864710bd 0x2d963008b6388f6)))))))) (q (q (q (q (q (q (q (w 0x17ec3ac89530af2 0x2da617b81b505ae 0x17ec3ac895316c9 0x2d9617b81b505ae) (w 0x1bc40ba876d06d9 0x1d8c33a870514de 0x1db63b087310d4a 0x1e0c25c85cd0c49)) (q (w 0x21643b6845f08ca 0x1d644a28983083a 0x32c42688470f0a 0x27c416b85fb07d2) (w 0x1d403d81170146 0x2e40a1813d00da 0x1d8426983e90ca2 0x1e1c2eb82d70bf6))) (q (q (w 0x16042ff8b39109e 0x209c3f48b6916ca 0x17f417c82f705f6 0x17ec3ac89531622) (w 0x1812036c1b505ae 0x6d40368a1916c6 0x1d644a9876312ee 0x217a036c2d70bf6)) (q (w 0xbdc599885b0c8a 0x190c42f407b80da 0x181442d847b10aa 0x254c036807b1432) (w 0x17ec3b1875912ee 0x6f4105406d85ae 0x288c154868500f7 0x9d413386ed12ee)))) (q (q (q (w 0x27543b180bd0192 0xb5c0c285fb14c6 0x11962bc8ad88147 0x23da328c2f705ae) (w 0x28c4788651162a 0xbdc467889d0f3e 0x119458f88f68147 0xbdc16b80a3110e)) (q (w 0x2f4064807a8147 0x292456782a90d0a 0x1bb44bb8a1d1446 0x1d8c2fd446585ee) (w 0x119644384650ca3 0xb9c17282490441 0x1984363870908c6 0x3240de83cf000a))) (q (q (w 0xaa456b8603017a 0x25dc4a98a71159e 0x1d5c3b18759014a 0x28c2fd824985ee) (w 0x1e7c44e88cf10a2 0x1b611882d700da 0x1f8c2bc86430fbd 0x11d433487d90e1a)) (q (w 0x3440de847b079e 0x142456b86030186 0x25dc4a987c5159e 0xbc42fd87630eb2) (w 0x1de43e587c905a6 0xd0c3ec40a38fa2 0x1d644a98ad708f6 0x28c3e284f10bf6))))) (q (q (q (q (w 0x1b6118806d0faa 0x21c2051c251132d 0x191443d43438e5a 0x1b1e08b813c88c7) (w 0x1d8c4bb83011431 0xd0a396c2d70bf6 0xb5c2318877084e 0x210c3e3872d10c2)) (q (w 0x1b6118806d10da 0x21a1c4c30ad1 0x171c54d4001814a 0x2fc08e82e688c7) (w 0xcc35f40018002 0x41454986b88ad3 0x6ec33046b985ae 0x99435c80bf0196))) (q (q (w 0x1a04384866b031a 0xb920ddc70d0d6a 0x1ae40a58147828e 0xb9c0a782e284cb) (w 0x2fc0658661043a 0x186a0a7c70904ca 0x9a42df421d8b8a 0x174c0a48a9284cb)) (q (w 0x1bc40c6836d05ae 0x1b7438286b90d62 0x52408045bf943e 0x1ae42df8041031a) (w 0x287c36e86b105ae 0xbec4b640418846 0x20c0c6802e8b7f 0x93c12382028107)))) (q (q (q (w 0x71c5b08660831b 0x25ec10481010456 0x1ae4020809d008a 0x1b143ab80a50e12) (w 0x287c3b18675113e 0xb5c2fd8759128a 0x71e37b836c8083 0xb5c041814f0375)) (q (w 0x28a2041c6dd0d62 0x20c03e804504de 0x258a03ec2d70e12 0x15fc17188330622) (w 0x51c19d40838ace 0xa4c0994147862a 0x554271414f84c6 0x15f400041bb8292))) (q (q (w 0x1a144cb86a90ace 0x12145248a1d1446 0x2134422847b08ea 0x18143018785108e) (w 0x254c3528a190b7e 0x1bb433a8977128a 0x1d8c3ac8761014a 0xb5c0da85fb0eae)) (q (w 0x119442840019666 0x43cf889d119e 0x286c0a1400185ae 0x15e42c083e90172) (w 0x2c44413847b0c02 0x24d20dac75912a6 0x53e42f831d029e 0x1d7c34781b510aa)))))) (q (q (q (q (q (w 0x213c3c382f9104e 0x254c2df82f70fd2 0x6d616b85fb0eb2 0x216c14a80e106a1) (w 0x1e1c42787e9036a 0x417c82f7104e 0x1d644a985bf00da 0x38611882d70bf6)) (q (w 0x1a3c2c4814f104d 0x213c3c386030ebe 0x11ec42a85bf0fd2 0x28643ac89530c0a) (w 0xb5c2fd876312ee 0x1cfc18e885e829f 0x2fc065807c836b 0x2942c7857f0082))) (q (q (w 0x19d436286cb0eae 0x180c2df89450ec6 0x1814242847508f6 0xb5c2fd875912a6) (w 0x1040da88268083 0x11ec42a814f10b6 0x28643028847109a 0x1d644bb895301c2)) (q (w 0xca416b85fb0ec6 0x106118806d0002 0x254c03ec5790c05 0x17ec17b87590492) (w 0x233c44e879f05ae 0x254c041860281c3 0x1d5c3ac8249014a 0xbdc07088f70bf6)))) (q (q (q (w 0x1e7c44e88cf10a2 0x1b416b80010082 0x118c3ef40018462 0x1f8c3eb87dd0af2) (w 0x121433087d90e12 0x3440de847b08ea 0xaa456b86030186 0x1d644bb8953159e)) (q (w 0x13c417b85fb0ec6 0x1de43e887d30f8a 0x43bd87d50f96 0x21ba000c06d0462) (w 0xd6c1cf40418986 0x21cc53288668107 0x21c4099887a81c3 0xa541498877084e))) (q (q (w 0xc2c414807704c6 0x1d7c347886b0f16 0x1cb443082d70bf6 0xb5c50c40778f8e) (w 0x25dc42180770267 0x1f1c16b85fb0ec6 0x8c4036800110da 0x1b63218a9a8003)) (q (w 0x23f44618a3b1215 0x23fa0a7c64300ef 0x244c3ae891908c6 0x23f20dac8dd0f5a) (w 0xa82115c8c30712 0x17a42f5841304a6 0x2bea124c5c70a5a 0x1802127c7e313be))))) (q (q (q (q (w 0xe2447742539652 0x23d445f88fb15f6 0x27940da426f91ee 0x1304004835e836b) (w 0xfbc54d88c1167a 0x2bec5a485a30b2a 0x2402124c5c70492 0x924149cb350686)) (q (w 0xd72124c53500ee 0xeb41d382a1803e 0x241c206844b0712 0xfa648f87bd119a) (w 0x1f742a4824f0f9d 0x93e2a287df0a6a 0x180c1b085750a31 0x24fc4ad876f1516))) (q (q (w 0xbdc56784278db2 0x118e42d8915019a 0xfbc2068a9b1181 0x171c57d8b490bd2) (w 0x1dc12485a50526 0x24420a7c535029e 0x14d40a7824987d2 0x11ec39b414f836a)) (q (w 0x217c51d88528527 0xa4e149884b10b2 0x53a232ca451669 0x14d42a484630526) (w 0x53e29f854505ae 0xfc448087a50cd9 0x19142068b3d0686 0x92429a807708ca)))) (q (q (q (w 0xa4c0da814f0a6a 0x14fc29a82d708c6 0x9bc12785450a92 0x15142a485350462) (w 0x8f457d414f8002 0x219c43a887710f6 0x14d42a48545029e 0x11ec4ab40018002)) (q (w 0x6d613b897e829f 0x8f62c482711591 0x4ca124c58f0391 0x2df2099c2f7082a) (w 0x19cc496424f8b8a 0x9be23d86050ede 0x180c149c95d0551 0x118e2c081cd082b))) (q (q (w 0x119630189870bb9 0x163c4a487710c05 0x1a3c2f244f18492 0x16fe2e7861c8aff) (w 0x10ea336c98d0c11 0xfd42f646818986 0x31417a82aa8bdb 0x123426084fa8d53)) (q (w 0x140426383e28d6b 0x102c28043e389f6 0x9c1c046b98932 0x3fc58484e28e5b) (w 0x272a39bca750e62 0x27bc156473f839a 0x1cfe165873e8edb 0x1db2144c29d0511))))))) (q (q (q (q (q (w 0x2a2a3b6c00f0022 0x24dc4a282ad0032 0x3243b681050d3e 0x96c12e861c8033) (w 0xcec4d38a1884b7 0xb1c574425d858e 0xbc4421476d830a 0x5dc19d47718602)) (q (w 0x1e96252879a8ef7 0x1e4a3d6c1e30785 0x183244fc2d104ee 0x124c3d249358b42) (w 0x1834307859f10d6 0x255e012851e8f4b 0x107239fc0cd0e7d 0x1e4a4aec50d138a))) (q (q (w 0x684582498d84e2 0x279618f84b093bf 0x183a4c2c1851309 0x16142ef4a1b8926) (w 0x269e4d382aa943f 0x28a61fd85470bc5 0x4423bec3ff0ef9 0x291606d842f003e)) (q (w 0x2b8a537c03f073d 0xd8c4394a9b8952 0x2ba61fd84e495b3 0x852582c3631515) (w 0xaa2584c01b004a 0x2d5c0814b1592ee 0x2c7e37686750676 0x180a4c5c98b0c09)))) (q (q (q (w 0x27bc15847518ea2 0x76c28c81b906c2 0x2ca61b1873e93df 0x2e1259cc0cd161d) (w 0x57c30f4b3d8372 0x82c05e82aa96af 0x11bc2164b618d0a 0x2b2a5b2c0b916c7)) (q (w 0xb1c0628179157e 0x9d40c38340957f 0xf3c23987089597 0x18125b4c6050c06) (w 0x6e41084b6b88e6 0x2dbe06c843296db 0x41237fc6ff0a19 0x11ec2714b738172))) (q (q (w 0xdc43cd4b75830a 0x2dfe0dc851e96fb 0x2d961558b650c09 0x2e160c286330681) (w 0x3d407b887f0555 0xc74020862281eb 0x218431588710c4e 0x21d42e3887b0c5a)) (q (w 0x106314887710f6 0x186a07bc5c715f9 0x2bea43fc4c30c86 0x279430d4afd8a96) (w 0x21d24f2c4671626 0x2c4e0d080910ba2 0x21ac3c58ac706a2 0x2e3e0b68a78970f))))) (q (q (q (q (w 0x2c4a5c8c60f10f1 0x2c4e435878b0322 0xd4456384cd10dd 0x2e044148b131727) (w 0x187c435878b0616 0x21ca589c9cf063a 0x7140e688291356 0xd345ab84b4972b)) (q (w 0x21e225ac31d069e 0x2c4e4218b951626 0xc2c5c08b871051 0x2e1e0af8843063a) (w 0x27945cac4ab0f35 0x172c2e785d11722 0x273c43581a10122 0xc7430f815f0f16))) (q (q (w 0x11f4256415f90f2 0xc2441487a510da 0x1f1c161815f0fd6 0x2e1c43c884305b6) (w 0x12d416c88091626 0x273c18e861f0f16 0x1e6c2d9882882bf 0x184c3f585cf0612)) (q (w 0x130427781a5035a 0x21c22e7c86b0f16 0x2e1c43c85cf02be 0x273c421831d0c3e) (w 0x57c5c9861e82bf 0x57e435878b063a 0x173e5ae80f7145d 0x279632289f10c39)))) (q (q (q (w 0x382517c1910121 0x2e52070c5430a6e 0x2022589c86b092e 0x3862a280e103e2) (w 0x219c0f885491011 0x171c29a8a390a5a 0x21bc43d80e110ee 0x170c29640e190ea)) (q (w 0x2e462e18a38970f 0x21fa517c1a1145d 0x21ec4388b938b8e 0x21ea5cac5fb0c72) (w 0x73428b4b979462 0x2e6e2a585189733 0x19825cec1d104f9 0x2e544374b9f8386))) (w 0xb9590ea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742254984565988786217),(2,14942159955973048942596),(4,1053962173398220933),(5,16107208816),(12,3136198723248962347013),(22,1081351),(23,1261038684137005063),(32,8658067514),(38,9740061028098951421956),(39,9740205143287027277828),(40,9740205152083120300036),(42,55617081717386495296413829),(45,995364242830393397),(51,756688309946753156),(52,900803498022609028),(53,900812294115631236),(54,5172611207969499804212784996286598),(57,69823915659910077955506240),(59,9408924972660449607752),(61,973040820109872077192202076164),(62,14020102025498623565884),(65,12102532343011962593288),(66,14942214005766452543494),(70,8892258482369632387206),(77,12101532526851584983057),(81,18445188599786478742658567536663199750),(82,3383611),(86,140203706007647),(106,1703885825068828578298268649308164),(112,860218),(113,77077913344507013819007129),(116,152834129715218),(120,117658348617879),(122,2596309380213084979247300273692681),(123,1153061708514517151),(131,4722929479556069236765),(132,109961968525449),(145,131956697014313),(146,66498742218951369312665641),(153,316950432383504055505919483929),(154,14697939076),(155,4722834907814131335188),(157,140202632265839),(163,792376530542142374160386949151),(166,1414162721406181399),(167,2596457943596822524249325722599449),(174,927846538478362758),(175,9445881489758752317498),(178,139654083911805),(181,140203706269889),(196,1582186419313723367543556622385158),(198,89464606297072073175277604),(201,8301962670360853979270),(214,8301962680807086891142),(218,6490688019973144344103117733994521),(221,12987084341976315977751),(223,13134568226422339739683),(227,15052993565896005427204),(228,13134568226422339772457),(236,11419197076555677939049360733958707010131013451780),(237,1062976521022021796),(245,161631296610338),(250,126455515512999),(261,14499438098204019703812),(268,70126146975193351178231944),(270,1153061708514549982),(277,1040454672580345928),(280,66498742254984565988786300),(286,316950433158352886539982577705),(292,13134644787616005070889),(295,5172611208272136889305138092810385),(297,4722929492202869137476),(299,8707903660212067082409),(300,8412471985915394564120),(301,140754602549415),(302,316938342129080146992182853657),(306,911162558709718158708312498217),(311,38690238368603455361720380),(319,2271823013599736708748040867020806),(322,1695937),(324,8892258482369363951750),(325,8892258491165993844870),(329,1715904447135522852),(336,13221568646),(338,7464558150666243587835597542785072),(343,1153061707440677054),(403,14794640053176776130566),(417,77380661308244735919988896),(419,4722929483406306148372),(420,1148541614534877334),(427,1081411),(429,2670663),(430,13221544068),(431,1630340),(435,65305546110558776927524043133746167844),(437,11953868503918762827780),(438,11953940561512800755716),(439,11953940565911115702276),(441,1062976521022054601),(447,954875284611965060),(448,1026932878649892996),(449,574473094970082794893887996036),(451,126457260597382),(453,117661167575174),(454,126458200121478),(455,1081423),(466,62266801013646302213382278),(474,14942340130748496445506),(475,8523395679932774949014),(476,9408852893623251239072),(479,38690238328064459900624916),(480,9408924951217289167008),(481,15771680900),(483,128657491853447),(488,92362802266137),(490,9445818464106203160752),(493,130306423758996),(496,9408852898021901598778),(497,42540468436705755677301152665625165958),(499,319780864324141062),(500,1144046812074352712),(501,13577380161131920351280),(502,1008921229187940496),(512,12396644407632368042000),(513,12396716465226405969936),(514,12396716473473078755344),(522,38690238400108309841879076),(523,1004400035360940166),(530,55616675848477329274863749),(531,6267839040922320679864330430619673),(557,1144046262788374702),(561,316950433158339364745715818537),(562,316950433158379923533862666300),(564,1144037465621479582),(576,106390195001530326393815069),(598,3394583746320766631961),(600,1080995317913796782),(602,9445881515048862941318),(603,1085497267937943748),(606,192420910940190),(615,8855464037671833509925),(616,201218077835310),(630,109962370818149),(632,38690238382116451589136425),(633,95668115996730),(634,1044941228167471240),(644,1387144423317872676),(654,12953575568),(687,1049456374277546118),(692,2877899262524307783696),(693,1860047126492176426),(696,1148547110347825247),(697,1148547663124029610),(703,128453091209503357958488112),(705,7140274777202683384149301371969566),(712,2271899778577775274351287710793772),(725,1053966022694354972),(732,111225344855152483302383633),(735,1153061708111528111),(736,193140408490553001469529890820),(743,5192928280801167127866192440967302),(745,4722695268184109531156),(746,4169401060404647886880),(758,8892402629997260832849),(764,1603340847750258724),(771,563012082606768184),(784,62870636635070971071570060),(808,237503102386232),(813,14351864145614343290884),(814,27038940060053916451888348754959870716608491257862),(815,7859015605118302519324),(816,14647012050793696116740),(817,1582191371073917402547305542893572),(818,14794586003383372529668),(819,14610172612439680614406),(820,15089733908562725355524),(821,15089787958356128956422),(822,2596457946921626782605488106635296),(823,1391681011582730300),(824,3481897),(825,3449173),(826,3547417),(829,3252489),(830,3350793),(831,3219725),(832,1148541614534877382),(833,14351918195407746891782),(834,14462598659850004201478),(835,1878052727834763290),(836,70126147047255342994210949),(837,3481929),(838,911162558709718157057434427433),(839,3481969),(840,5192893615759615162255549444726960),(842,3186967),(843,2318615),(844,3252503),(846,3350807),(848,3449113),(849,2695449),(850,3514697),(851,169883137278008),(852,11363460092572981239833),(853,3416349),(854,3547421),(858,77380661308244186231382176),(859,8412471988114417819676),(860,77380144799408472895103136),(863,23575750758599129364037638),(865,2531625),(866,3547433),(867,990879889489035291),(868,3350827),(869,3547437),(871,3350833),(873,1265542285173751828),(874,3219781),(877,3219805),(878,14499618272979467206722),(879,3252551),(880,23576378033472625478598662),(881,3350847),(882,13422854216),(885,2892097),(886,3547457),(887,8634058124478226202668),(889,11275370536),(890,3252549),(893,2080900),(895,1481743658012942404),(896,15301902436),(897,8634058124478226071580),(898,14352044320389790793794),(899,1884292),(900,14610298737421724516418),(901,1753220),(902,15053020595190753755202),(903,792320313167218020418461048849),(905,38689795462075559474176020),(906,14228160596),(907,3837377677627759034388),(908,1081396),(910,12885983296),(911,10201628696),(912,16912515196),(916,15033466976),(918,1026932878649893013),(920,3514721),(921,31435797858563760620740644),(922,1697914240901873700),(923,71284232806793408543302124807869636628),(924,3121509),(927,31435797935126603150729241),(929,141303418986592),(930,77077323026176458423263392),(931,222108798763054),(933,316946806270231605805601652772),(935,326830074272779675706626981892),(936,284361451966149516482463929779633638140810216113045510),(937,3023201),(938,554626153516774707917492453380),(941,3407558715987607596069618431606788),(942,1026943871617933408),(946,1148547113166889158),(947,2596428233035879711148225352409113),(948,99136086609449551411879961),(949,792320313167227029267520266281),(950,29319587364914252795289608),(952,8389140541),(955,4783956342075795215828566948312419358090723353),(957,792320314347832162433349648415),(958,18777495616067495222860172620810403846),(960,1053962173263904832),(961,128657491853364),(967,76473302901278404743397420),(968,732891937394475107832152924165),(969,732894658104826098746225098777),(970,84628386293598462681448465),(972,1153060609002799277),(973,1053962173398220858),(974,13134536690777708634148),(976,70619943367099216811447177170851012656),(978,1153060607123365946),(980,15827882929327587328032),(982,1058471818124632198),(984,9445746397716004733009),(986,123314344747336099095494722),(998,9372026982013452738758),(1011,1026938374327705637),(1015,1531277205324406809),(1031,9371954915622247915718),(1046,1445708812404367385),(1052,9335119948974236925996),(1060,1008892082800304153),(1074,1391665616875921433),(1087,1148550412104376535),(1100,316932297278594119515404238868),(1101,6003873047657843363565381251047449),(1103,89464679944441726964629529),(1105,1026915276597567525),(1107,93394242224481038057799728),(1109,77378853383190530279866502),(1111,1950089428534067220),(1113,140754602025023),(1115,1053962173800874068),(1117,1445688469493293092),(1128,1153061707440644289),(1139,6004321182858131810604714710810632),(1171,792320314938127972792055300141),(1172,131956832239721),(1173,1031445275444158665),(1174,1531279404817883209),(1175,911162558709727165907567681584),(1176,8892371076208808763528),(1177,1531277205727518740),(1178,140754468872421),(1179,3416373),(1180,3088693),(1181,3088741),(1182,3121529),(1183,3449141),(1184,1153060608667295957),(1185,2150158270771006118228631549427716),(1186,3416405),(1187,31060032041904160412696564435997506873484902563856),(1188,3481957),(1189,2924853),(1190,1391671665465532452),(1191,3088705),(1192,77380144799411771899379857),(1193,3416445),(1194,3121473),(1195,1044961020785893509),(1196,3023157),(1197,3514709),(1198,3984965149814021595204),(1199,11363649245956555579433),(1200,1053962173263708200),(1201,9445818439365110898848),(1202,11363649245956555579437),(1203,11363464596172608741417),(1204,127006881472551),(1205,8301962670360853946502),(1206,14020102025496744132637),(1207,2793781),(1208,1947304459941199242945950717706246),(1209,16926916991623802107625480),(1210,2531609),(1211,3547445),(1212,1950091627758788628),(1213,89464347826477860678557704),(1214,139104060350621),(1215,792320313167218020418461081625),(1216,1071983720276500646),(1217,3449209),(1218,792320314347832162432544219161),(1219,3121521),(1220,3121505),(1221,38690238350587408054452256),(1222,732894658104826097096957657113),(1223,1139534415280119956),(1224,140754468642973),(1225,1013428677709635732),(1226,118761551200325),(1227,2150158270771006118235229424582662),(1228,77380144857964063808299177),(1229,1157564205340819520),(1230,1081402),(1231,3449189),(1232,77380144799410672119652512),(1233,954858789118541908),(1234,3088725),(1235,1445688469493293076),(1236,69218419556783805007446152),(1237,140754468774061),(1238,797230050293841964),(1239,1044962121573015718),(1240,38689795484596856347238432),(1241,93090424349585392206782489),(1242,140754468872365),(1243,3416421),(1244,7600927850414539522182),(1245,118210788319255),(1246,1531276106215890964),(1247,12581255987748942872636),(1248,869295894897672342),(1249,106114617516182),(1250,2924885),(1251,84628312547162811229478932),(1252,1391669466240679972),(1253,31435797858558812415623188),(1254,139103590645933),(1255,140754603065537),(1256,9335065917328413032601),(1257,106390194929469983778119705),(1258,38689463443202430063738912),(1259,1040450275608436886),(1260,3088681),(1261,1153061708514517182),(1262,8560329682881567031432),(1263,9445602261633785372817),(1264,140754468577477),(1265,77380587593332631719485609),(1266,77077913403046111856427142),(1267,110514274631720),(1268,1139538264442904740),(1269,93394242224479938277670944),(1270,9297843596031196307480),(1271,39216931966680582007193245152889446420),(1272,9408767325230800699526),(1273,94562362564661),(1274,131956428775489),(1275,1144053408337788972),(1276,77379554481080115515695264),(1277,1135035763589218428),(1278,1139529467276009620),(1279,1139529467276009625),(1280,1153061707440644286),(1281,1148557008301646014),(1282,9335119959969353203776),(1283,89467041267289802433413156),(1284,140204713017537),(1285,1062977070777934025),(1286,72846082535913771110891677),(1287,141304224292976),(1288,141304223629376),(1289,1693423833534890025),(1290,31435797858561011640344612),(1291,13873095583087851020344),(1292,11363577188362517651481),(1293,140754468692181),(1294,792320313167218022068265541673),(1295,911162558709727164258098479149),(1296,186922681606164),(1297,792320313167218022068265410585),(1298,11363487115820214427684),(1299,1040450275608436889),(1300,911162558709727160407928733737),(1301,140754602934465),(1302,206718655463452),(1303,7600927848764735201414),(1304,1153061708514517185),(1305,130857454854313),(1306,109962438172777),(1307,1013430327178879174),(1308,1071984270166909129),(1309,9408924972660920344777),(1310,1044962121573015721),(1311,972894630654976133),(1312,77380587593335932066791632),(1313,441055131074998500295708946842028263940121),(1314,7969952807728494854277),(1315,1044961021926908037),(1316,792320313167218020417991286801),(1317,1040457422299799716),(1318,4103740032122009151548026718882931403208859656),(1319,70126147051758942621581445),(1320,1697927436652347452),(1321,9445602264932320223377),(1322,62642465729599312453209239311551373337),(1323,11363757330148387823652),(1324,1139531116543770772),(1325,1697890048626040868),(1326,5755654397764904976412),(1327,309517654397435780977037541401),(1328,69823915520289693616095396),(1329,4722834890219999109140),(1330,1040457422434017446),(1331,99136086609449551411879944),(1332,1693422186348159032),(1333,1040453574210543817),(1334,1153045214162182304),(1335,12101681162682389569606),(1336,11363460092572981370921),(1337,1044961018638311557),(1338,3514649),(1339,3088665),(1340,38689463402654638174027796),(1341,1585337444088799264),(1342,14631002263),(1343,500944828139893695257475036274429081804841),(1344,139652406780057),(1345,1153060607593390253),(1346,140754467790941),(1347,107603843818135622947414052),(1348,871615573388927375098662617118),(1349,1531270607113986073),(1350,10330559516384881221640),(1351,38689463443201880307965988),(1352,32644834507258870775586852),(1353,84627500849882925092773908),(1354,693275741144415467583658205204),(1355,102762421346442267177754644),(1356,84628386334139105665007636),(1357,139102516387949),(1358,107598567396306945705582628),(1359,118761685827737),(1360,2793753),(1361,792320313167227029817275949081),(1362,792320313167227029267520135193),(1363,106390195001530327400783904),(1364,693275741587213894793495289881),(1365,38688319745069859534610464),(1366,1085497268072390820),(1367,1603411766451937316),(1368,231455788433464),(1369,31435650271097623081779229),(1370,34155991619647569920262169),(1371,34155991763762758734487572),(1372,1603389776219381796),(1373,38688319745069859333283872),(1374,5497706251896381440053),(1375,19647258416737142641467400),(1376,2695477),(1377,4722834888020774387732),(1378,14020102025498623516732),(1379,7600927850414807957638),(1380,316950433158370914133973893168),(1381,792320314347832161333569462289),(1382,1139541009463378020),(1383,11363757331797856657428),(1384,1531292599292960788),(1385,33551602555355647738773510),(1386,14020102025498287677499),(1387,14020102025497213886517),(1388,1026867449184165946),(1389,14020102025498623443021),(1390,99135754568056224639754248),(1391,8301994210404001357972),(1392,11363487115820214427668),(1393,16980344941),(1394,18135953568264067204939784),(1395,732894659137843769623208861704),(1396,106390195001530327535001632),(1397,18135953568264067473416200),(1398,1144019866857480245),(1399,1144019868937855029),(1400,14020102025497549439005),(1401,1139527816867717268),(1402,1157565308946219104),(1403,3394583748519991353364),(1404,9445602264933327020201),(1405,1148550411701772486),(1406,1148550411634647238),(1407,3088753),(1408,141304223629408),(1409,141304224292960),(1410,12544240880419003080729),(1411,1062977070777573509),(1412,8560118005452541960325),(1413,1697927436652216380),(1414,106390194929469984516341791),(1415,38690238328050715803951124),(1416,14020102025498623385677),(1417,1139539363417530426),(1418,1950091627758788644),(1419,89464347826477860678582277),(1420,864785694038827049),(1421,84627205701977745270145041),(1422,1040435979876638870),(1423,71948197646260424595597459180367323144),(1424,141304224292922),(1425,4612122918172334858281),(1426,911162558709718157058575507504),(1427,1896074823529340964),(1428,31435797935129351929798681),(1429,126457259892841),(1430,720662261975318555),(1431,141304223236154),(1432,11363649243757330898964),(1433,105561505374267),(1434,126457260343401),(1435,1139541012482785324),(1436,316950432383504056055876722713),(1437,1148531167496110214),(1438,8892375604547245613093),(1439,1148541614534877337),(1440,140202833797273),(1441,1139541005369638964),(1442,1148541612990857240),(1443,9335119983066211024996),(1444,130857454854279),(1445,1080992568060772464),(1446,1026913077574344741),(1447,9335119983066950090864),(1448,37782916774041237798166564),(1449,9335119983066211524720),(1450,927847638929375366),(1451,1153061705091391647),(1452,8560284664479895593158),(1453,76473302901278406085574720),(1454,77380661380308376802107568),(1455,1153060609002873052),(1456,28134776337527139082765767498737989666581273165828),(1457,118761551200349),(1458,7708078285741687704044144859480117),(1459,402930214835841725045671472385083341873188),(1460,8032775076166156768013487872426044),(1461,14020102025497549692988),(1462,8560118009301034123301),(1463,8117540287062857719961),(1464,1153061708111863998),(1465,10330847748410300375048),(1466,871548477895258300936568184857),(1467,7464558150666243587835597811417168),(1468,77380661380311127192035504),(1469,99139259521501017833545736),(1470,70730204187251927902887994),(1471,127558718357541),(1472,85770296074293),(1473,8892375604548789969060),(1474,792319407653467450361688490009),(1475,1085496718383702182),(1476,1153061708514181295),(1477,9408924972660920205478),(1478,1148524020200947862),(1479,48663987074376843177148436),(1480,8892389116999288676553),(1481,1148550411634614487),(1482,13873036968118746300472),(1483,1153054011261722682),(1484,107598382910851808959569961),(1485,1085497268072390852),(1486,6166129848606240254904414861828112),(1487,982954919004746136508650536964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2368755,get4 s2368755 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2368755 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276a5cec1cd1739 0xd6c1cd4ba18c7a 0x16a41488b788737 0x21e443b887b0aa6) (w 0xa46313862d0c6e 0x21ea5bcc2c913a9 0x1f1c5d1c86f1682 0x20a41488b7902f2)) (q (w 0x21c40e6880903a2 0xbfc164853d1566 0xbfc164897896f3 0xbfc1554ba58ca2) (w 0x2e961648ba4974f 0x83c5d4c0591339 0x2eae0dc81f105ba 0x21d440487c704c6))) (q (q (w 0xa445bc8ba5018a 0x2024433853d10ea 0x2de60e88829039a 0x17ec5ca863710ed) (w 0x199a5d2ca5b172b 0x139c27180a102ae 0xb245d24bad848a 0x2de4433853d05fe)) (q (w 0x2e9624d860e96f3 0x2e41b089c90561 0xdaa4e4c42d0856 0x2ebe289850f079a) (w 0x2ec617f82c90551 0x454088815b0511 0x19416e81f1042e 0x2e406287c708aa)))) (q (q (q (w 0x14d45bc886b0f16 0x21dc43a853f1012 0x289c43741158a6e 0x3ac089415b88aa) (w 0x56c43a4bb385ba 0xe9c51b8b7c976b 0x114443583891722 0x1b825bec86f081a)) (q (w 0x2afc12281530132 0x18e419d834101fe 0x1f1c0bc8b7d10e2 0x21d443b8115176a) (w 0x1e2443485350a6e 0x29d45bc82ff0592 0x2ec449f86e90db2 0x56e0ad87c6822b))) (q (q (w 0x2df649b87591729 0x4561648bb1022a 0x84a340c3890d01 0x98c572803f03e2) (w 0x3140bc89a70682 0x15540dc82ff0592 0x20a443a829116f2 0x4540e6880903a2)) (q (w 0xa4616e89dc822b 0x2de443a811502b5 0x155451e886e822b 0x2df4158415b96f2) (w 0x56c404853f039a 0x21b406782ff0592 0x218208ac875022a 0x6ac43d811507c2))))) (q (q (q (q (w 0x143a0adc11510c2 0x17ea158c5fb1276 0x24ee18683e194b6 0x1bc41b549dd859a) (w 0x33c1564b798cb6 0x2cba5bec76312ee 0x7344ee8879022a 0x1e944144b2f8a7e)) (q (w 0x2cbc1548bb18612 0x1d8c4bb8b7d10da 0x7344ee8879059a 0x2ae421549dd8a7e) (w 0x14fc4ee85fa965f 0xc7c2e749dd859a 0x21d407b89db0516 0x189c31a887710f6))) (q (q (w 0x1e2c0ad887113ba 0x56e08a886110d6 0x33c4eec3630e2d 0x263a5bec1cd0a7e) (w 0x18a4438887908a6 0x171c06d88770c6a 0x21ec31389cf133a 0x21b408a886110ea)) (q (w 0x20240ad886716fa 0x73429f83e0931f 0x2ec25dbc2cd176b 0x4544308bb71642) (w 0x56c4338b7d10da 0x56c49d887882b7 0x734166853f131e 0x22bc3b1415b9012)))) (q (q (q (w 0x24ee29f8ac2915f 0x31440481cd059a 0x21d20adc15b0f8e 0x189c31a8877172e) (w 0x21bc468887a931f 0x2c8623786129587 0x189c4c78ac310e1 0x56e08a886102b6)) (q (w 0x454430864d0c1d 0x263c2378420931f 0x74441487a510da 0x1d644a280c5115e) (w 0x1e9608a88610c9a 0x22be16f828d13a1 0x22bc414830912c9 0x21843b1897702b6))) (q (q (w 0x1e943e348af822a 0xc3415447a5915e 0x11de23b8604915f 0x180c2c6857d0e12) (w 0x75415580c10cc2 0xc3402088af0386 0x25dc4a987a510f2 0x218c43487630eb2)) (q (w 0x1042fd40c18f12 0xa6c5ae887a8083 0x21d443b840d0c9e 0x10429e853710ce) (w 0x56c08a886110f2 0x193456140c18182 0x30608a88610182 0xa1c0488ba91765)))))) (q (q (q (q (q (w 0x1e96435878b0532 0x21ea457c44d10dd 0x6ac45787a50772 0x30416182cf0f8e) (w 0x3060ad811510c2 0x2d742e3841113c9 0x21dc14d887b0c8a 0x14f429b886710ea)) (q (w 0x454430886b0f16 0xe9416043b982b6 0x1f1c07681f11262 0x10416182cf10de) (w 0x1e2c302876f1306 0x120c315830d10d6 0xb3c0628b0e874b 0x1e2e241862b061a))) (q (q (w 0x21c41dc83a510e9 0x56c08a88610182 0x17e45d58874874b 0x1dbc4cf89830082) (w 0xe9443b85810c12 0x120c315830d02b6 0x21c43c587c70772 0x2c9c52b40418182)) (q (w 0x744304866f0ede 0xa3443b88290b02 0x18ac24180410536 0x56c08a8861061a) (w 0x2e32020c0c110e2 0x21bc43d81f101da 0xb3c3e383a590ea 0x56c08a88610586)))) (q (q (q (w 0x3b4224843e8773 0x1e9607582c08bf3 0xa641438b550122 0x14dc53148af85be) (w 0x1f1c4ed80c510ee 0xb641d28641063a 0x21841dc887510f6 0x10443c815b022a)) (q (w 0x21e4320815e82b7 0xc24414804110f6 0x1060ad811510c2 0x21dc43d86271461) (w 0x30443880410c6a 0x10643a811510c2 0x7442fd893914ad 0x4562be86028183))) (q (q (w 0x37a0adc4511341 0xe4221415f8012 0xe9609a870b06be 0xee62aa83890a61) (w 0xce22bec6351221 0xc0449cc277058a 0x1c0e3f9870292cb 0x14ba3f9c9370551)) (q (w 0xcea4c7c1e106be 0x120c4c549a1858e 0x33c06287d493a3 0x844054821493b7) (w 0x18cc31d892093cb 0x976175825c94af 0x2424561c5411651 0x1f64478881b164f))))) (q (q (q (q (w 0x11ec3024b298456 0x43c00d811296fb 0x2e5e0358112971b 0x10e06480430209) (w 0x2ea60c282d11525 0xb8c0db82410cc5 0x15aa198c1870662 0xd4a2b5c77d0bb2)) (q (w 0x198e04889f116ae 0x27c61f983f10c35 0x85a18fc31f1711 0x20ea5abc0370076) (w 0x20d25c4c88f04e6 0x183a5d5c88904e6 0x26fc2104bb188de 0x18024dfc0c7090e))) (q (q (w 0xbe44134bb3930e 0xbcc41f4bb785ee 0x85a5dbcbb710ba 0xa8a5dcc211003a) (w 0x1822151c21113ca 0x5ec24184e71312 0x10b41ec83809313 0x1ce430443d9885e)) (q (w 0x10b41b0846f0a1a 0x18bc4c44bbb885e 0x7c1074bbd87f6 0xff61fe83a0803f) (w 0x147a5dfc11516d1 0x271454e4bc186c2 0x2a5e0638a96938b 0xd341a78287145d)))) (q (q (q (w 0x2f1625586129787 0x8564f280690429 0x2796045806909e9 0x8421c5c03d0715) (w 0x7b414389e5003a 0xaf4221428789ea 0x27961b0839889eb 0x14ba5e3c59b0c19)) (q (w 0x277c5aa4bc98a9e 0x37457949df9786 0x2f2e06e87189787 0x26ba527c55b149d) (w 0x2f3e0f88bcd8aaa 0x1525e8c1dd00a9 0x7c45e440558532 0x2f4e2cf86128533))) (q (q (w 0x2ce20dac2d10369 0x2ce6319847b0602 0x144a2b5c5db0ad5 0x18320eac36503aa) (w 0xdd42174bd58b3e 0x2f66055806697af 0x40a035c0a700d5 0xaa2351c39f0d46)) (q (w 0x2f6e10186c38d86 0x2bbe0d5819f15dd 0x24925eec46f0839 0x2f7e18082fd13ee) (w 0x2f8647680090df5 0xd0418981870ccd 0xf41c34be38672 0xe3601e838c870f))))))) (q (q (q (q (q (q (w 0x1e6a2afc03d0abd 0x20c4377479b90d6 0x20c656688388ddf 0x2d3a41ccb031335) (w 0x167c5a9499b8b36 0x2d3e2d08b9a959b 0xf425a9c5511721 0x2b343c743d185ae)) (q (w 0xd601a83e68f1f 0x2f4218fc645063d 0xb4458d43e7851e 0x29261688a489637) (w 0x2bc25bac63316e9 0xb641434b9185f6 0x263e2a7898e850f 0x1a225cdc44f144d))) (q (q (w 0x1dfc3ad4689949e 0x26c616989b08eb7 0x2de2527c2ff157d 0xb644ef435986b2) (w 0x1d3e016874e93bf 0xf8a52ac54714a9 0x18cc0a743e394da 0x1df61f2877c829f)) (q (w 0x3d2536c53b14fd 0x29ec5d640f581f2 0x198e4f8866281f3 0x15aa4f7c54d13dd) (w 0x9ec3a843e587ca 0xfbc1f985308ad7 0x26ce16389b28ea3 0x26c2354c2cf0d51)))) (q (q (q (w 0x18c42b549b18c6e 0xb7c02f810a8ad7 0x143c0e8884094ff 0x182a55fc5750b52) (w 0x1a943bb4b798926 0x1dde3b187610cea 0x1d1624e84510e89 0x19825d6c67d0df9)) (q (w 0x17ea5e8c1cb037a 0xc043f94be585a6 0x2f9e23989968fe7 0x2fa60e682d10551) (w 0x11cc4cb831510d9 0x45430186050b1a 0x99c5f4893f0ede 0x1fcc3738b851492))) (q (q (w 0xb4444e88cf0f3e 0xb460e683010c66 0x2fa62c6847f0c11 0x2fae193869b01d1) (w 0x247a5f6c5970c19 0x17aa5f7c5c30b8a 0x254c3004bf18a6a 0x60c022810297e7)) (q (w 0x107e23d841e97eb 0xf5e2f883d70bd5 0x4ca5fbc37d0861 0x128c307413388f6) (w 0x7ae35e81ea97f3 0x6fc13483650416 0x26dc3c982050a2e 0x17ec3b187590d8a))))) (q (q (q (q (w 0x14321b2c5450096 0x2fee3ac8517936e 0x15142fd89d90f25 0x276605f84208f27) (w 0x2b725fec0cd0841 0xf7c3074add8092 0x3742174bff8c1a 0x15044644c0186ee)) (q (w 0x151c4624c03922a 0x2432601cc030a76 0x201a602c81b04ee 0x13e2603c85b04ee) (w 0x253c49c4c09893a 0x2084267885a929f 0x21640e68912899f 0xb4c16688449817))) (q (q (w 0x303e2a285fa981b 0x196c33b4c1185a6 0x19e05480669827 0x118a054c6311129) (w 0x25d407f4c158602 0x205c29f88f292eb 0x2a60548922982f 0x216c3ef8b391219)) (q (w 0x3343ed4c1991ee 0x22ec1a04c1b91e6 0x215c29f88069177 0x307e1fd85dc983b) (w 0x2a7429c899f0e9a 0x308632089f0953b 0xf962ef83e50bb9 0x27c23a8c75111c1)))) (q (q (q (w 0xb5419c4c238c7a 0x308e61188ec984b 0xfbc4768afd11c1 0x30a60f888e0984f) (w 0x23b2615c64511d9 0x239461589f193e2 0x308e61188e89857 0x30b62fd862713e1)) (q (w 0x1d62615cc2b1109 0x30be0e68be50fe6 0x238446e8553102a 0xb243168535184e) (w 0x309e615884f11ca 0x30ae027867b0ccd 0x23964728c271845 0x1d42611c4a30c25))) (q (q (w 0x11bc09e47519852 0xfcc29588e0984f 0x2baa472c8e507de 0x5b41184c2982f6) (w 0x2da405e8bd08463 0xd8c2c0825296d3 0xfc41f9862484a7 0x30ce18888ed1863)) (q (w 0xce443582eb109d 0x17ec3b186ed1866 0x239431b82770a8a 0x6741a54c3385a6) (w 0xbd45314c3585b6 0x30844764c37859a 0x3086619888511d2 0x110a619c46f15c5)))))) (q (q (q (q (q (w 0x180a1f7c3ef07e2 0xb344274c398b12 0x1ba44c18c2c9877 0x23b4312831112ca) (w 0x18a42a283f107e6 0x221461d88e51842 0xb9a142c84f050a 0x161c30442218442)) (q (w 0x20542a787509843 0x181a470c8e1050a 0x213c47088dd0592 0xa1440a48dd91ca) (w 0x21ac17888dc850b 0x1435d81d6902b 0x235407683ee83af 0xfc41f9816a87df))) (q (q (w 0x5ae4768815110a 0xfc60c3827b0681 0xea21f9c2fd124d 0x70c5b043a986c2) (w 0x213c175833a8d77 0x6142fd87630dda 0x221418888d905aa 0x1f4c3208c310c7e)) (q (w 0x21ac31388ed0a6a 0xa144f8875107de 0x195a0b5c16b11d2 0xd845bf42858aa6) (w 0x33454582ad07df 0x1d644a2876312ee 0x124c25287028ea3 0x12544fd47d38952)))) (q (q (q (w 0x205647c8801094e 0x213e47f85af1069 0x21ae41989cd11e5 0x20c441f85a51241) (w 0x23560e68b14910b 0x2366216802706b9 0x31417f89a70369 0x1b0c10442cb8596)) (q (w 0x237656188f68d87 0xade53282b7076d 0x23862a8840d074d 0x802472c17915d5) (w 0x17ac0f481b904c6 0x16542e18b870a46 0x1a5c07442018a96 0x72208ec0b7023a))) (q (q (w 0x146234bc5850a76 0x237446448e986f2 0x2b0c46348dd922a 0x2b0c47f48ed9226) (w 0x2862493c8c111de 0x11bc30849f192de 0x16044a682ac95d7 0xaa258ac1cd0a76)) (q (w 0xd840dc83a11582 0x24aa560c5190a36 0xd844e54b7f888e 0x272e215842d0172) (w 0x9fa369c6d31529 0x4040828149013a 0x406571850c813b 0x8520a4c9eb1431))))) (q (q (q (q (w 0x1cb210ac98f0d12 0x9fe215842d13c2 0x26e41a280ef0581 0x9c216434582d6) (w 0xd8457940278856 0x25be4b78b048e5b 0x10ca10ac54f0429 0xb1c54c49eb8036)) (q (w 0x70c0ec4c2d819a 0x263c53041d9822a 0x25be4b78a1894c3 0x2492618c3610865) (w 0x16042874aed95da 0x11ec1294c3b839a 0x2474180888e84a7 0x73429d8a90987b))) (q (q (w 0x15d42d489191246 0x64a61fc60d1356 0x5ac048419382d6 0x6b60b581ac8123) (w 0xa2a4b5c16b12d5 0x5ac046428b82d6 0x2cee0b58b3a811b 0x2d520aec16b02b9)) (q (w 0x5ac5634b5582d6 0x260b58008958f 0x1b2455c16b1155 0x5ac144406d82d6) (w 0x28be0b58a2e8513 0x277a2e7c16b0b9d 0x5ac0af49df82d6 0x22be0b588ae82bf)))) (q (q (q (w 0x2dfa0b5c16b1371 0x18cc57849b9893a 0x2a4165892295e3 0x73445d40a9912a) (w 0x3106490891704ee 0x52228dc5750a35 0x52649088f904ee 0x24dc4a98b690555)) (q (w 0x2e1445d85790dce 0x233c3cf889d14be 0x52460c8b3904ee 0x205a0a4c0f3030a) (w 0x5260a488231672 0x2da627384610979 0x20165a688a31009 0x2a4a451c1c5109d))) (q (q (w 0x2d3646387fd018a 0x1ba42f188b30671 0x22ce36b893f0d1e 0x2d9649b895316c9) (w 0x2eec3ba80b912f1 0x1adc4c8891692f3 0x28244874c43839a 0x311e4d58832988b)) (q (w 0x18ec0a44c4991f2 0x1702625c5d709a6 0xd04626c153048a 0x2a6400c833b07e2) (w 0x3340c2863b0eda 0x24fc37486d914ea 0x171c2964a999432 0x61431d8340989f)))))))) (q (q (q (q (q (q (q (w 0x71413686c298a3 0x31561398c5098a7 0xcea62bc63108c5 0x6e428d4c598c66) (w 0x316e18889a08a37 0x39434f80b901fd 0x31760ab8ae88d3f 0x2d9434f4c5f96c2)) (q (w 0xcec3f986e68d3f 0x205c47982d1039a 0x318631d8aa685a3 0x22fc45e8a991191) (w 0x128c40142c7858e 0x128c3fa48bd9222 0x2c144844a9991e2 0x27c647889f111e2))) (q (q (w 0x2f84184859f1081 0x2b0c47d4c639006 0xd2632c8251232 0x7142564c6782ea) (w 0x209447d884118d3 0x31b601d82c098d7 0x31be066847b15ed 0x23ea636c03918d9)) (q (w 0x221a638c92518de 0x23e2637c89318de 0x522639c9171586 0x12d44e7414994ae) (w 0x18c63188ac4896b 0x232a52bcc651199 0x23c2562c82318e6 0x25bc4654b27964e)))) (q (q (q (w 0xb42632c91711f2 0xc0459c8633030a 0x13342e5809085a3 0x172e59d861f0c3a) (w 0x31ce01c803d087d 0x15441c482bd0a5d 0x31d6483891f0cae 0x24640e6853f1395)) (q (w 0x203c2338c779256 0x241c48f83890876 0x31ee49a892298f3 0x249429f85451232) (w 0x23ec0668b3914f2 0x10fc0728c7518f2 0x18e4483891f0712 0x31d644a8911030a))) (q (q (w 0x98c29385290be1 0x275458f892307ea 0x19545768769073e 0x200c21f89fd070a) (w 0x2e406280e511f6 0x1a945d48103151a 0x12c3b187610cea 0x31d4466854917ca)) (q (w 0x61431c8907123e 0xd72293c8951222 0x14a63de8b4f06f2 0x248a32ac1cd1275) (w 0x15342948751181e 0x2ce449286551232 0x247c22388fb019a 0x11a249dc639120e))))) (q (q (q (q (w 0x122c074845f028a 0x12e436d869d09c6 0xd6c22186f90dfa 0xe841ce83f7070a) (w 0x10642fe8af306c2 0x54c5b0414581ca 0x29244d08267037a 0x51457689d50552)) (q (w 0x2e406280bd1006 0x1cc45d481030086 0x1bb44bb86750d4a 0x2f9402587630ec2) (w 0x24ec466845d0a92 0x244431c81850a4e 0x23ac45c87bb01e6 0x31da0a2c907112a))) (q (q (w 0xfde483844b0936 0x2d4c470837117c1 0x2462293c44b0712 0x2a423188031372) (w 0x2bb431685271246 0x28dc44a83f7124a 0x241c48f83890896 0xfde45e8bde8153)) (q (w 0x1514165865514c6 0x1cfa34ec0cd0c6e 0x14a41b089190a7e 0x134c34e892311c2) (w 0x241c225891f0712 0x15141f489228e7f 0x2bb43168a630a6a 0x23ec066873f124a)))) (q (q (q (w 0x2a644a83910152 0x126c39fc8d90855 0x236648384450f7a 0x284c49dcb650eb1) (w 0x2494576862d163f 0x241c44a844511b2 0x23660a280a9119a 0x1a7634e8b0118f5)) (q (w 0x2494576862d14c5 0x23ec52b80cd0d3a 0x2a4466854911b2 0x2254412814509a6) (w 0x2752054c0f305c2 0xbf413681458a8a 0x282c5a7884f1206 0xb86281854d06ea))) (q (q (w 0x26dc2548ae30a1d 0x17ec06287590fee 0x23fc0e6853f0caa 0x23f431c818505c2) (w 0x57a170c9011112 0x10bc25284a90eca 0x111c1ba8b7f0a9a 0x1adc55c415f8712)) (q (w 0x27f421789b70ff6 0x17ec05c80c50eb2 0xafc298469d94f2 0x14d40918ba10b8e) (w 0x18e40c2869c91b3 0x173415e853297bf 0x7344e584a50f02 0x25d415642bd911a)))))) (q (q (q (q (q (w 0x21243fc80c512eb 0x24240e689cb0952 0x57c46c82bd17be 0x275c21d80e50992) (w 0xb8422380f30712 0x1b645d342bd8152 0x12a405c87370ffa 0xdd45bf842f08de)) (q (w 0x1ff2424c185088e 0x272c32a84a9018a 0x21244898c0b0a7e 0xaf4447890b0c72) (w 0x17a215ec2e1088e 0x18f42e385a70812 0x14dc3b2882112c2 0x57c40e869d0a6a))) (q (q (w 0x10fc21d80e50992 0x61440f8819088e 0x202c40d89e70c72 0xaf605480f3057a) (w 0xb862a485451191 0x27342ba8b25105d 0x17543f848d98c22 0xbf446c846f0952)) (q (w 0x61413b82cb13aa 0x18e42fd875f0d1e 0x1ffc1be8af2974f 0x2ea405c80c50016) (w 0x1d8c33a8ba71192 0x2f7e31c82e10bf6 0x2f7c63ac63d1269 0x1aa45e187ec97bf)))) (q (q (q (w 0x18d4509876312ee 0x1c741be8b4f1122 0x2f7e5ef888110c2 0xdf44728bc30ff1) (w 0x12c438872905d6 0x2f0e5ef888b1186 0x144c3f880b90e59 0x231416581cd0caa)) (q (w 0x17ec3ac89b71192 0xa9c4ea4bdf8246 0x1d8c3628277113e 0x1cb4289489f8bf6) (w 0x227c48a84cf0ffe 0x2f7c5d480b9018a 0x1d8c3ac8675136e 0x61431c81230bf6))) (q (q (w 0x14fc54788668e5b 0x138a44fc8c5039a 0x284c3b087311762 0x171c30d84b9113e) (w 0x18e40c2872d0c7a 0x2a6e54d83649753 0x195406280bd0fda 0x7343c6887d0c6a)) (q (w 0x22442cb8b5a9763 0x186c264860d16b7 0x2ec450888910b8e 0x2ea444688891102) (w 0x2ea605482bd1786 0x27d460287931219 0x2ec431e89909763 0x7340258a4f0ff2))))) (q (q (q (q (w 0x2ea4484888b1186 0x2ea615e80a91786 0x2d7c33a84a91699 0x246c509863d0ec6) (w 0x242c5d38639030a 0x2a459a88c7111e 0x1ff25d3cba9057a 0x1cb4527863d1322)) (q (w 0x223c4858c0b0096 0x2a45d48ba7118e 0x2e4218472d857a 0x150c2378a63149f) (w 0xdf45a788210baa 0x18e440486f305d6 0xbac4044ba7903e 0x55c0e1875a9753))) (q (q (w 0xaa41f8826b017a 0x6144ea8a631342 0x17ec3b189770dda 0x1cc45748ba90c72) (w 0x1d8c33a80430ec2 0x61431c853d0bf6 0xc445d489a08087 0x1bb402188211742)) (q (w 0x207429e85fb0ec6 0x18e40c2881f174e 0x1cb4405881b1022 0x1052021c0a9057a) (w 0x292c50581b90aea 0x2e458742bd8a9a 0xd7220ac42f08de 0x1cb601e843106fa)))) (q (q (q (w 0x12e43768c5b0c49 0x11bc302898b0eea 0xc0431981850e5a 0x1d6e17588788e5b) (w 0x9b44424ba78602 0x2e9c15e88bb04ee 0x15345258a0b0372 0x10545bf4bb18a06)) (q (w 0x30f448084471787 0x2ec61ba8bb1123a 0xdf40f188850a41 0x2aec3908277107e) (w 0x2f7e28188cb1556 0x1b941be80dd0861 0xd41ce4c058fe2 0x2684081836102a6))) (q (q (w 0x1bb433a86a50862 0x99c3b187610172 0x2aac5098a6304ea 0x301261ec5490096) (w 0x18e461e88cb0f16 0x7ec2fd4c3d830a 0x260c5c281fb8552 0x1dd43b786ed12ee)) (q (w 0x2f7c62dc6390c0a 0x2ec45d38c3d08de 0x2f625d8c639030a 0xe241d583a71802) (w 0x2f661ba854d088e 0x1c24556807d1121 0x2f40dc8bd10aea 0xaa4301847f08e6))))))) (q (q (q (q (q (q (w 0x21845998ad7159e 0x1d8c3ac897712a6 0x1fb45ec88811426 0x223c444878b0c56) (w 0x220c43e878d1126 0x1d52441c0f31762 0x292450e82a9037a 0x2943768977028e)) (q (w 0x1d5c3b180c9017a 0x21c42a48a1314c6 0x18b418082bd1186 0x220c487888b1216) (w 0xddc21947558086 0x31440a89c89107 0x14fc32a8b53088e 0x245c6208905039a))) (q (q (w 0x2ec60c286390832 0x1fcc5efc7590bf5 0x31060e68c3d8a7e 0x10b263bc63911fe) (w 0x31dc22389d70d3e 0x18e45d88c5b08de 0x7fc5c2469f830a 0x18e453189a715ca)) (q (w 0x2bec0914bb1830a 0x154457d4c5b8a6a 0x302c61e891295f7 0x1a7a61ec639123a) (w 0x284a34fcc3d174e 0x245c46581cd14b6 0x18e462088c4987b 0x54c4548b609883)))) (q (q (q (w 0x40c53d81cd037a 0x1cc44d082a9005e 0x99c37689770cea 0x2aac3b1876104ea) (w 0x324620804b1426 0x1a7c5d38c3d1762 0xf82133c639030a 0x18b461743e1839a)) (q (w 0x99c48789090eba 0x2182133c7550086 0x25dc154869f85ee 0x73429f85fb0ec6) (w 0x224c446888b0c56 0x99e021875504ce 0x2ab428c80290de5 0x18b43b786030aea))) (q (q (w 0x1cb23aac81f0602 0x1d5449f82ab0172 0x150c4108afd0b8e 0xaf440880a90a6a) (w 0x207c405862d0602 0x15ac55688208e5b 0x6e423f84730aea 0x51c15486050c06)) (q (w 0x294376897712a6 0x27543ab87630eb2 0x204c404872d0bf6 0xc04316877f101a) (w 0x1cb640f880b030a 0x1d562238c010de5 0x254c3f98b9f177d 0x1d6406480bd0fe7))))) (q (q (q (q (w 0x14f42fd89a194c6 0x1cb440e87551022 0x18b418088190fca 0x1dfc411881b0f16) (w 0x99c4058813101a 0x54c33540438086 0x3d607a8341048a 0x18443a88c0f1061)) (q (w 0x22da133c50310d6 0xe2425584970eca 0x76a396c8ef0fea 0x17ec0dc85451062) (w 0x11bc3968751095a 0x99e281854d04ce 0x20bc41887771425 0x18e443589cd0c22))) (q (q (w 0x17ea396c503030a 0x19d43ac8a8d03fa 0x12b45fe871b128a 0x99c396846f10da) (w 0xbfc17e82eb10ea 0x512133c1850c72 0xe2457e414584ee 0xd02256c8ef11ee)) (q (w 0x298c4d381ff83fe 0x61431c80cd0eda 0x18f455d8c488e5b 0x23d447b84ad117e) (w 0x18e413381450e5a 0x21ca133c5fd030a 0x10c43680cd0caa 0x33432a475585d6)))) (q (q (q (w 0x2d8647a89130eef 0x305c43681cd151d 0x99c3aa872d11e6 0x99e31c80430152) (w 0x1a942d285ed073d 0x2aac3b0883304c6 0x15240258a131576 0x152c2568385117e)) (q (w 0x1cb447a8afd0b8e 0x2a45d381491896 0x99c0c286390086 0x245c3bb88f88293) (w 0x10c133814905a2 0xe540e341498c72 0x2646168a8b01ea 0x11e41a08a7512b6))) (q (q (w 0x1db453189a70db2 0x140c5d48a1915ee 0x3343bf88130c72 0x170207ac1850032) (w 0x298c12280990a7a 0x97444c83150eda 0x3d440e880905d6 0x204c40b80cd0032)) (q (w 0x10c31c81850292 0x284449a889081eb 0x20aa0e3c5450293 0x2ff40e2846f139a) (w 0x1d644bb8945055a 0x1832133c0cd0ec6 0x17ec3138635140a 0x71e28181c704ce)))))) (q (q (q (q (q (w 0x2ff2133c545156d 0x1b5c4ad8949150e 0xab431382d18db2 0x22340e6853f0caa) (w 0x31ba0e3c0cd038e 0x202c0e388930d3e 0x3d602180f5110e 0x24320e3c2eb10e1)) (q (w 0xd845a789f50e26 0x286436c895b1516 0x17b6066890b038e 0xc8c2e781e9140d) (w 0x2e843388b490a62 0x27d436b85c70aa2 0x195446182ad0c4e 0x2c9c3ae8b29039a))) (q (q (w 0x206c07985ed1212 0x17b647880cd1216 0x15242a280771219 0x18b41808a630a6a) (w 0x222c06685ed121e 0x10c07a88f11036 0x15442f440438152 0x7403340778b8e)) (q (w 0x37a033ca4b16ba 0xe344dc842f0036 0x155c1d783a700ce 0x2002033c375081a) (w 0x3d647c89051372 0xe3647789910fed 0x28041db82bf14c9 0x18fc1c684c30896)))) (q (q (q (w 0x24044dc87fc871b 0x3d607a838d11ea 0x25dc48b8ba712bd 0x18dc2a285fb0ec6) (w 0x25046218aae871b 0xe9e31f88ef11fe 0x1d122f6c44b0d01 0x5b447a87fd07ea)) (q (w 0x16f44d885ed0bc6 0x130c500861b0622 0x3d41c6863f074e 0xb2c13b80430152) (w 0x1d7c3478759136e 0x3d631b85450bf6 0x12745d38abd0859 0x23e44828801088a))) (q (q (w 0x1e4c4518940871b 0x197a389c8c111de 0xc441f98c491322 0xe3431f87131402) (w 0xb2c13b84d30a06 0x15142fd87630dda 0x226c465438d8c6e 0x2644436465f922e)) (q (w 0x24e43c982eb0d6e 0xe9c5008311113e 0x3d41c6865f0c7e 0xb2c13b80430152) (w 0x26dc3b186c50dda 0x18dc2a285fb0eb2 0xcc12686be81eb 0x3ec0de838d840e))))) (q (q (q (q (w 0x298c52482a90296 0x3d4180896513aa 0x25dc362868f07d6 0x17ec3b1875f0dda) (w 0x3d613b86370a8a 0xe9e31f86431241 0x23bc481845100cd 0x112c24d892a8cbf)) (q (w 0x12b625688f48d7f 0x12b403386bf1241 0x19e1d3865f0896 0xe2c4808afd1205) (w 0x23d42e388f6895b 0x1afe261861b174a 0x1c4e31182bf0a59 0x11142a585c7087a))) (q (q (w 0x1afc47c891d1242 0xe9c03384ad0986 0x13dc5a4841680cf 0x171c0ad832316ba) (w 0x126c2a88ba1081a 0x23bc480890308a2 0x1144340415b8d7e 0x23e448e89050e5b)) (q (w 0x249a0adc3a702b6 0x248235fc6bf174a 0x1afc48e89051726 0x3cc1d3806702b6) (w 0x19e07a80430152 0x240c47b872d1235 0x73429f8a9082b7 0x1dc47f85750d7f)))) (q (q (q (w 0x103432189010cbe 0x7ec1a0465f82b6 0x1dbc37689771306 0x11bc0b686050eea) (w 0x130c22584f709fe 0x56c321840d0cbe 0x2c7a0adc3010c5a 0x240c47b88c9088a)) (q (w 0x197e46a876283f7 0x23042568a1311fe 0x171c2a587128e5b 0x111421d843d070e) (w 0x23d23a2c4c30c86 0x227a3a2c7451726 0xc043168445163e 0x305c1f088f28eab))) (q (q (w 0x7ec39687450eaa 0x19c316830102b6 0x10c05480f301ea 0x17941d9859280cf) (w 0x1c8c3a084010912 0x290c36a86f50e22 0x2a4c0b6812481eb 0x2a2c510846f01ea)) (q (w 0x25143478b1b17fa 0xc0417e86750d8a 0x298c3b187590ebe 0x151416586550bf6) (w 0x106407982770c6e 0x2438540f5819a 0x13040fdc5a702b7 0x1034520861b00ee))))))))) (q (q (q (q (q (q (q (q (w 0x240448185510b8e 0xeda165c3a7120a 0x19c07a891b0576 0x112c05484c309a6) (w 0xbfc3fe43e18086 0x13dc23784a315ee 0x186c1f0840d0b8e 0x130c03380cd1402)) (q (w 0xf86021844b0152 0x2484200c5511475 0xe9c16583e1123a 0x10c269806701ea) (w 0x12b449343e18152 0x11bc418860a8913 0x21dc1758af718a6 0xb8449088c90096))) (q (q (w 0x164e28183a7019a 0x24d4391cb931239 0x106424483a70b26 0x186c2e388ec8b27) (w 0x1224261859311ba 0x106405483a707c2 0x10c269806701ea 0x164e2258a6a87c3)) (q (w 0x190c48185ed1235 0x240c20680768bdb 0x7fc572472d9202 0x17b41a1872c83ff) (w 0x28d42e3806c8bdb 0x17b424482e1166a 0x180c2ba81ff02da 0x298c237893f0ede)))) (q (q (q (w 0xc0458789a71432 0x33407a83e10c5a 0x134c05480670832 0x18fc5d240678086) (w 0x1274618839c81eb 0x3143b087ed0d4a 0x15242e98a130172 0x2e4c44841ff8096)) (q (w 0x3d444981ff0c52 0xe141c480e51102 0x223c222843b087a 0x13da0ffc8890986) (w 0x28dc3c0849f080e 0x1fb21f0c3890896 0x1782203c2f517f2 0x15d42d783f51632))) (q (q (w 0x5b4347860b09fa 0x2bdc57286d708de 0x2b0c44684071432 0x15141f088810096) (w 0x171c2e6889110c2 0x223c31f861b0b7a 0x221c06688890986 0x164c44743e183fe)) (q (w 0x298a203c8890986 0x2b92244c5490d3e 0x1b4430816d1666 0x224457e85c7007a) (w 0x2b0c44684890c52 0x16c20388810096 0x221c06683e11126 0x19c447888903fe))))) (q (q (q (q (w 0x17ea01ec0430152 0x18b42a180679276 0x202c07a88230602 0x111421d89e71022) (w 0x10c05488190986 0x2e4c410406d807a 0xf440c881f00da 0x8c2036c0430152)) (q (w 0x18dc57b825d08de 0x171c404882105d6 0x18fc500861b0622 0x207c40580f31046) (w 0x10c05488190986 0xf40368817019a 0x15d428c881c8087 0x2a2c30183610a0a))) (q (q (w 0x1b6449f895b0ede 0xc045318a190a6a 0x205c06680430c5a 0xf601e880b00da) (w 0x10e14f84110d21 0x1bea036c6451461 0xe244078493004e 0x12a44e640a9888e)) (q (w 0x1aa4420880303ff 0x284c3b1897714e2 0xdf45a789230afa 0x2a4466887b0df6) (w 0x200a118c91f120e 0x195406280bd1536 0x233445c87bb0afa 0x73448f89070152)))) (q (q (q (w 0x318a118c2311232 0x183c5ff860d0926 0x2644401425d9322 0x8c4507825d1852) (w 0x247c05488cd0096 0x10c2118c9071222 0xdf406e825d88de 0xf8643d86fb15ae)) (q (w 0x195437d80b91105 0x2f644078919092a 0x3cc48f84470712 0x1e2c401862b120e) (w 0x244401e8231124a 0x122617b887a880f 0xf8448c81cd0552 0x1d8c3ac897712a6))) (q (q (w 0x200c20388cd1426 0x8c4492878b0c56 0x2a4a118c911007a 0x18021f0c79518ce) (w 0x10c41b7846f079a 0x1b541f080b90192 0xe841ad83610df2 0x15241fd8a550ed2)) (q (w 0x254c3b186750096 0x284c3b086a50eb2 0x8c447d44078c56 0x164e32089908463) (w 0x12e43b0873109bd 0x20542e686251426 0xdf406e843108de 0x2484390863507f6)))))) (q (q (q (q (q (w 0xc745ec88cb00da 0x164c487891d120a 0x1c0a2e9c0f3024e 0x16b405c80c514b2) (w 0x6e450582ad0b36 0x17b61ba8a4b0a9a 0x3140bd846f0e6d 0x24043fe844716fe)) (q (w 0x1d8c3b089770bda 0x57a2f6c6350bf6 0x242c47e8b7f0926 0x17b62a285ec82bf) (w 0x240c4cd849316fd 0xdd42a68b4f1416 0x246c2d084b68e6f 0xdd40af85ed0e6e))) (q (q (w 0x17344e7415f81e6 0x219a2f6c703096f 0x17b40628a950d52 0x1ff40bd8b4c8e07) (w 0x183c25284930e06 0x17ec3b189770cea 0x1c0e2a286410c6a 0x12943a0c5ad0c15)) (q (w 0x21dc17a8c288e8b 0x1b446487ff0096 0x16845044755807a 0xf438187551236) (w 0x1d5600487288e07 0x273c30f85cd0992 0x1d1448588fd063a 0x57c38147778c82)))) (q (q (q (w 0x99a0afc03d0eee 0x1b443c892105ea 0x243c48e8801018a 0x8c401e85d302be) (w 0x195431a890282bf 0x23fc18e80c51742 0x129459742678fee 0x26dc2f68c430ff6)) (q (w 0x17ec34e875902f6 0x174e01e85930c82 0x1ffc062817b12e9 0x13242e98635099e) (w 0x275c21d812301ca 0x99c22383890802 0x1c1a133c03d0b26 0x246c2e285d38012))) (q (q (w 0x195426484a50c6a 0x111c062861f1396 0x1ff418e89cf0a7e 0x99c4898c0b1202) (w 0x99e01e85930c82 0x1fec28785751411 0x17b601e86411886 0x31432a8a951189)) (q (w 0x1d6433a89b70bda 0x151431a85fb0ec6 0x1ffc18e8ba08bdb 0x232426786d28d3b) (w 0x190434e8a31018a 0x5ec4b946d3807a 0x302c3fe804b018a 0x99c2f686d3118e))))) (q (q (q (q (w 0x3112133c03d0b26 0x1b5c4a4850f0aea 0x1d7406281cd055a 0x164c13387f91212) (w 0x29f409c4267807a 0xf0c271807902da 0x12e4264846f102a 0xe244eb843b0866)) (q (w 0xd8409387b9088e 0x1d9440a84308273 0x232c2b08769070a 0x144c41f83610272) (w 0x26dc35287310d2e 0x19543ac87610172 0x24742eb86350bf6 0x245c29f81cd120a))) (q (q (w 0x3144004139824e 0x248431a81390caa 0x243c48e891700da 0x8c401e815f04ce) (w 0x57e17b886e8273 0x1da2133cbd9057a 0x1d8c33a8a5507c2 0x2b5a1f0c7610d4a)) (q (w 0x3014433856188de 0x1d644a98503080e 0x17b631585450bf6 0x18ac09380f304ce) (w 0xbdc43a47038272 0x231c2238b650eef 0x1d643818901080e 0x18ac28185450bf6)))) (q (q (q (w 0x97430247038272 0xdf406e825d92a6 0x2c3cac75905ee 0x1b41708a6910ee) (w 0x18ac01e80f304ce 0x31cc02185ca8017 0x13242238b7f0aae 0x10e18e86450c3e)) (q (w 0x7140b689631075 0xd72133c2ad1526 0x203e1be837b078e 0x203c21884a70ba5) (w 0x25dc33a82670172 0x231c59a8a690ec6 0x187c2e284c90086 0x246c18e8645139e))) (q (q (w 0xf4381800b1202 0x1ca2005c1390462 0x21c431485fb0f2a 0x2f64036890d05c2) (w 0x3cc005890b11fa 0x2e09c8231007a 0x1ffc5c082bd0bd9 0x1e2c31587fd00da)) (q (w 0x15143148c368087 0x1b4062890d10e2 0x2c021890b0ff2 0x2e09c8231007a) (w 0x23fc2238c010e01 0x17ec3ac89b71876 0x2312021c5450c56 0x26dc61d8043080e))))))) (q (q (q (q (q (q (w 0x2c2a285fb0eb2 0x240a021c1390c56 0x100c26f426780da 0x1b542c685ff0e22) (w 0xaa45fa8baf0a1e 0x25dc33a89b70e62 0x1d8c3ac87610192 0x39425c85fb0caa)) (q (w 0x10ec0918915099e 0x111c1c4840113ae 0x21da201c62b0722 0x1d8c4bb82a905ee) (w 0x1b460184cf0bf6 0x99c201862b007a 0x8c401e80430807 0xaa2021c1390016))) (q (q (w 0x17ec3b189770eee 0x10c4898c0b0a7e 0x10e00581390c56 0x30ec203c9b717bd) (w 0x1d74036890d0c52 0xf4021890b1212 0x10e00581390462 0x1fec3ac89b71875)) (q (w 0x18a42a2878b0bf6 0x242418684628b1b 0x1636314858d0ff2 0x2432201c4030079) (w 0x8c401e840300da 0x4e400580430b1a 0x242c3c587fc8017 0x4e4021800b0807)))) (q (q (q (w 0x173426488b68017 0x19044e7861f17fe 0x15840004043863a 0xec0f98a2f10da) (w 0x11fc300413994ca 0x1be436a836f079a 0x1da41d080c906b6 0x22fc02583fb07c2)) (q (w 0x140c02188f90272 0x1d644a988ef01e6 0x15142fd87610d4a 0x23d403688f70c6a) (w 0x173445b4043807a 0x184c5e289cf092e 0x143c47c85750c82 0x10c47981cd1876))) (q (q (w 0x15142fd8759136e 0x23d403688f70c6a 0xc246234043807a 0x1954155864111e6) (w 0x1fd43c580c511f2 0x17ec3b189770086 0x1b447b85450c6a 0xf400588f111ea)) (q (w 0x14fc462400b8462 0x100c48e40438a92 0x8c635b8a5c8273 0x27610282430139) (w 0x15f42fd42058d86 0x153449187510a8a 0x284a121c91f0a52 0x189c508836f87c2))))) (q (q (q (q (w 0x26ac2378c6a879b 0x90c46683cd0c1e 0x33420c803d0652 0x2ff2121c00b1222) (w 0x256c4a48abf1642 0x15f436c86d71246 0x14fc32a82ad0c4e 0x24941218919039a)) (q (w 0x147a121c00b019a 0xf1c00481e506ba 0x183c5ff859b092e 0xf1e32089ab1412) (w 0x25145fe846f0249 0x18d451785fb0eb2 0x299449081f30a8a 0xf1c48287b900da))) (q (q (w 0x106401e80f30a9a 0x31a2092c2430016 0x183c41d83c788de 0xf3648e86411356) (w 0x71413886350f25 0x243778b470dca 0x183c5ff859b092e 0x140c32089ab1412)) (q (w 0x248431a836e8807 0x49420188cb00da 0x2c066803d079a 0xf1c41b41258486) (w 0x243c32089ab0c1e 0x90c005803d024a 0xdbe31a8920824b 0x184c2d980090e01)))) (q (q (q (w 0xab45fe880508de 0x1d8c3ac8977128a 0x187c2e685fb0992 0x100418e89cf0246) (w 0x2c066865511fe 0xab21e3c03d0c82 0x245426782d185a2 0x18d42fa82670802)) (q (w 0x33401e8641078e 0x4941e3c2430016 0x1b41b78654879b 0xf41e6836f922e) (w 0x494121800b019a 0x19042fa82d0879b 0x24745b089131816 0xb42201c0cd0832))) (q (q (w 0x24243ae8641039a 0x33401e8561921e 0x163609282430016 0xf842e9c06d11b9) (w 0x10c32a85fb118a 0xf8431a85d287c3 0x100c0668419079a 0xf40058243024a)) (q (w 0x122463841258b1a 0xf362fe84191222 0x1d64201c0e10bf5 0x18ac5688133128a) (w 0x4ce0058125019a 0xec3148a2f0001 0x28e4532890d0ba2 0x242c47e854d0802)))))) (q (q (q (q (q (w 0x16c20c80f30266 0x2c09283cd0652 0x1b41704133807a 0x1d6450985fb118e) (w 0x16363158ad1128a 0x18a453182f710e1 0x230c0368549121a 0xf34066858d1216)) (q (w 0x2c09281330b1b 0x48c2fd4133807a 0x251447f87590802 0x18ac568865516c2) (w 0x4941e680cd0832 0x2432091c1330016 0x23f44848401162a 0xf3406681231216))) (q (q (w 0x1634099800b024a 0x48e005803d024a 0x17ec31a888503b5 0x2a3415681b903fa) (w 0x1c6c18489770cea 0x11f40bd87ef15ee 0x3342a68751145a 0x49628181230016)) (q (w 0x25142a2863517bd 0x190449a87ef1236 0x494099c91d0ffa 0xf400581230486) (w 0x183c2378bfc824b 0xb842fd8759128a 0x24820fec641126a 0x2004465806d0ece)))) (q (q (q (w 0x2aa20fec13303fa 0x1a7446487ef1542 0x1b449043cd926a 0x7f43138635079a) (w 0x2c01e81250266 0x1d52092c2430246 0x187c2e684c917fe 0x243c18e8641139e)) (q (w 0xf4092890b11fa 0x219415641258486 0xdbc09283c68267 0x90c00580cd007a) (w 0x4cc3fe41fd824a 0x1b4a099c0cd1816 0x7f456283e10c6a 0x90c0668419007a))) (q (q (w 0x2c09181250266 0xf412181250ac2 0x28b2092c00b019a 0x3343c58ad1134a) (w 0x121c1868af68267 0x49409987f903fb 0x2e00580cd0246 0x48e24d84450e7d)) (q (w 0x1f3437d859b11d1 0x241c294854d0712 0x26ac4204125923e 0x248a121c3090267) (w 0x7143618b5f04e2 0x30fc57b884108de 0x23342a4804b0486 0x3345fc8803024a))))) (q (q (q (q (w 0x2494326812311f6 0x2412121c7bd120e 0x127c3a0436f91a2 0xabc2e6815a878f) (w 0x191c480831d139e 0x191c1e388d1079b 0x90e121864706de 0xf8624d84451395)) (q (w 0xf8447d80cd05a1 0x19340e6853f120e 0x2c12189251232 0x191c3074243807a) (w 0x191c46883cd093e 0xf4121864706de 0x105401342438016 0x21ec37d82f706fa))) (q (q (w 0x298a168c907088a 0xb4447d80cd0912 0x189c32789230a8a 0xdf44ab842e86df) (w 0xb440b2854b0df6 0xb46483891f088a 0x299420781f30121 0x152c2ca8ac08803)) (q (w 0x12c2448a6302ca 0x2f8420088cd0a92 0x13ec1fa84c5097e 0x241c48f87bd0a02) (w 0x2a2c1b08200881f 0x1b5c0b2895b0ce2 0x122450c8a630db2 0x12c2a480cd123e)))) (q (q (q (w 0xad42f382608403 0x8945068ac10122 0xa2c2a5896312a2 0x47c1fa82f702ca) (w 0x11b427e887b0002 0x12c1008be1097e 0x103c22588cd0a92 0x241c48f87bd01e6)) (q (w 0x23ec02d80cd06de 0x694194824305a2 0x2100c03d0016 0x16c280840b02ca) (w 0x8960d2832911f6 0x168c54583610a31 0x1b640b2895b0a96 0x15242448a1914c6))) (q (q (w 0x804112844b119a 0xdbc483891f01e6 0xb4447d80cd007a 0x2f82100c00b0486) (w 0x17cc25f85c30b46 0xa7c20989510be2 0x2d5400081650a96 0x200c0d282010f7a)) (q (w 0x23ec066805b03fa 0xca4079836f05a2 0x247c121800b007a 0x11444fc4165920e) (w 0x2b3c43742018932 0x17ec3b18977149e 0x23bc1bd85450c52 0x280448083cd04ce)))))))) (q (q (q (q (q (q (w 0x2112c31d0c8e 0x99c3fb8629034a 0x191c0798a011202 0x89406681fd0832) (w 0x90c01e800b02ca 0x89601e8165063a 0x23441e6849911dd 0x90c194822500b6)) (q (w 0xf400581650c8e 0xd842448a1480b7 0x8220b2c0b90866 0x2334124804b013a) (w 0x2d4c53a86711292 0xab449186d90dae 0x23ac3dd8165162a 0x241c29f81cd123e))) (q (q (w 0xd941b888cc813b 0x2c5405c80bd0866 0x189c32789230b02 0x11140e688b90f76) (w 0x2a4c4664165920e 0x1ae42938a7502da 0x2c5415689230db2 0x241c22281cd123e)) (q (w 0xf4c0d28500844b 0x2e406284331006 0x11145f08165044a 0x16041b24165920e) (w 0x195449180bd044b 0x22e43dd86270c9e 0x1a8a130c8cd039a 0x13ec27b816d07ea)))) (q (q (q (w 0x394466804b04c2 0x28dc21e83850712 0x111404e8165097e 0x241c29f891f0652) (w 0x248c1b088e0813b 0x112c1c48b150e2e 0x2c47d8a57019a 0x14fc0e6891f0486)) (q (w 0x596483805b1232 0x163c466804b0409 0x19bc2938a750ce2 0xab449186d90dae) (w 0x200c062830d162a 0x27424e848d08de 0x73429f890702ca 0x1eec475891f1232))) (q (q (w 0x90c005803d0652 0x2c54133409d80b6 0x18a411241659202 0x69410088c104ce) (w 0x59406280bd0fee 0x23fc25b81cd02b6 0xabc3d188a11202 0x8063238a010c8e)) (q (w 0x23fc47780cd02c9 0x16c12182011402 0xf4005809d0c8e 0x2e01e809d063a) (w 0x1114004835f0875 0x2ffc4b0405b8932 0x206418e861f0992 0x207c4118641096e))))) (q (q (q (q (w 0x276005803d104a 0xd840b2c35b0731 0x11cc38484310dbe 0x80603e846f08fe) (w 0x2e44a986a515ae 0x17ec53187590ec2 0x203440983fb0a86 0x2c408881b0c56)) (q (w 0x2f64404809d05ee 0x2743c587e501e6 0x206403688211036 0x2c01e8825103e) (w 0x89617b8808840b 0x274066847b15ee 0x181a121c00b1036 0x1b44104225844a))) (q (q (w 0x205c102881d044a 0xf440f809d0486 0x280204ec00b104a 0x206418e809d0c8e) (w 0x2e01e800b104a 0x153c5e48a4706bd 0x276005803d83e2 0x2c1c1ae4205923e)) (q (w 0x150c49185a1169e 0x2ce449287510bf6 0x2994466820511f6 0x247c0f887bd0a9e) (w 0x225431c89070016 0x12942498be0840b 0xa1455f8b870c22 0x233429e81f10cae)))) (q (q (q (w 0x89648f89070152 0x11bc55f8c611245 0x1cc4112860f0c1a 0x14f43ac8761136e) (w 0x2c05488cd142e 0x61431c8907123e 0x24441028919112a 0x14f44d040a9924a)) (q (w 0x23ac45c87bb142e 0xc0410289190c72 0x26bc4664225912a 0x181c4918553044a) (w 0x247c0f880a90602 0x246444a89070016 0x21ea054c911040a 0x14dc531822585d6))) (q (q (w 0x28f44834243819a 0x23ec12189230aa6 0x18e410289190152 0x247c00588951222) (w 0x285c4d28b048487 0x2a447d8243119a 0x225431c82051232 0x37437d40a99222)) (q (w 0x15d4286836115e6 0x1aa440184a90c22 0x1d8c3ac8977136e 0x21ec491857d142e) (w 0xb6410a89190a7a 0x2f3c46680f303e2 0x241c48f800b0152 0x1a40538354840b)))))) (q (q (q (q (w 0x192c14d82171772 0x7c407982050aa6 0x2c0548bcf05b2 0xaa2102c907123e) (w 0x26b44bb855316da 0x181c3b180c11246 0x85448c8a170a7a 0x814492862b05ee)) (q (w 0x233419480f31222 0xb6443d8907179e 0x2a4005891f03e2 0x2c1423789f68183) (w 0x1d64179894517fa 0x15f42a185fb14c6 0x21ec4838bcf119a 0x23ec066800b123e))) (q (q (w 0x14f44ee42058182 0x84453081b91232 0x2492108c5530536 0x150c1028a6305ee) (w 0x33410889230afa 0x233443d80c111f6 0x241c05482d9179e 0x2a6005891f03e2)) (q (w 0x3060e882731175 0x1cc407f89bb15d1 0x81615586d914ea 0x3a408e80030441) (w 0x1fc04c831701fa 0x1b2436786e304fa 0x163c23986990e1a 0x2efc08a8245079e)))) (q (w 0xcec301860515e2 0x29d4374876f170a 0x1b4436c893f014a 0x61400581f70556) (w 0x1c6330602 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742254984565988786217),(1,170159794701173774466836779074495069757460),(2,14942159955973048942596),(4,128657491853445),(5,92362735263769),(12,3136198723248962347013),(15,59546385810566066260443269),(19,120960776315013),(22,1081351),(23,1261038684137005063),(26,39035750039568),(30,127008962683049),(32,55529229951005),(33,125357748199465),(38,9740061028098951421956),(39,9740205143287027277828),(40,9740205152083120300036),(42,58337459959424590292328581),(45,70730462482209603961151701),(51,534854476994108247761672929333),(52,900803498022609028),(53,900812295256481924),(54,140203907670209),(57,69823915659910077955506240),(59,77380661380311127124738249),(61,973040820109872077192202076164),(62,14020102025498623565884),(65,12102532343011962593288),(66,14942214005766452543494),(70,1085464828586475654),(72,95668115996806),(77,12101532526851584983057),(78,8523427203470227578905),(81,18445188599786478742658567536663199750),(82,3383611),(84,1144037454412947481),(86,140203706007647),(96,2596428234244067602453111794671648),(106,1703885825068828578298268649308164),(112,860218),(113,77077913344507013819007129),(116,152834129715218),(120,117658348617879),(122,140204712927445),(123,1153061708514517151),(124,8032705751522923705980877359284230),(128,13135221312140184690756),(131,4722929479556069236765),(132,109961968525449),(138,14020102025498220863548),(142,405340461017030679),(145,1139534415213011078),(146,139654957146313),(153,1153061159563993132),(154,14697939076),(155,4722834907814131335188),(156,9298194964219680956441),(157,140202632265839),(162,38689795484595756835610656),(163,792376530542142374160386949151),(164,1139536612691935296),(166,1414162721406181399),(167,309514329408709984077557989401),(173,128657491935436),(174,105015240040582),(175,117656133279797),(178,12102532343011962593348),(181,869292046204256390),(196,1582186419313723367543556622385158),(198,89464606297072073175277604),(201,1013405584475791494),(214,1013416030708703366),(218,792320314938127971691268382745),(221,12987084341976315977751),(223,13134568226422339739683),(227,1008859097451700277),(228,13134568226422339772457),(234,13134550210372683866117),(235,1338767792904755849467804898082820),(236,19083174006838495252548530000595051760014129818338998809051140),(237,1062976521022021796),(245,215507366371362),(250,126455515512999),(253,9335137999115062558934),(254,4612068855185596981268),(255,1139536614101721245),(256,2329638680313008843574838643108003643947984459251780698172),(258,2397599633746583456004452043650863702550454292),(261,14499438098204019703812),(266,69823915592351685700534424),(268,70126146975193351178231944),(270,1153061708514549982),(274,139642339303477),(277,1040454672580345928),(280,68914970526637160344756252),(286,316950433158352886539982577705),(292,13134644787616005070889),(295,5172611208272136889305138092810385),(297,38690238422648850718826569),(299,8707903660212067082409),(300,8412471985915394564120),(301,140754602549415),(302,126038375890587391148138556),(306,911162558709718158708312498217),(307,1148544912935362672),(311,38690238368603455361720380),(319,77380587534779240031101128),(323,8560190076241323565208),(324,1085464828318040198),(325,1085473624947933318),(328,8560329674634894188680),(329,1715904447135522852),(332,127008962560169),(336,13221568646),(337,4868352767089857845237123508388004),(338,7464558150666243587835597542785072),(343,1153061707440677054),(344,4722852928810784325668),(347,69823915691448472776024249),(350,4685803659364244634223829445967925),(355,39881140239588785163145766921679732761),(357,9408852905169263755376),(360,76775239167741734104268853),(368,131954817966121),(399,140203907358895),(403,14794640053176776130566),(408,234971556453909827041467599720072984241217294135508996),(417,77380661308244735919988896),(418,636366167076761719717735219334),(419,4722929483406306148372),(420,1148541614534877334),(427,1081411),(428,207996898847158477818741964804),(429,2670663),(430,13221544068),(431,1630340),(435,65305546110558776927524043133746167844),(437,11953868503918762827780),(438,11953940561512800755716),(441,1062976521022054601),(447,954875284611965060),(448,1026932878649892996),(449,574473094970082794893887996036),(451,15436677319),(453,14362935495),(454,402911603980520291103496082375683092905992),(455,1081423),(461,99143944953953997564706824),(466,14899961988),(467,1157565307067269232),(468,8560226109437932273733),(474,14942340130748496445506),(475,8523395679932774949014),(476,8781690628810659405990),(479,38690238328064459900624916),(480,9408924951217289167008),(481,15771680900),(483,1153060608197533901),(488,11274756121),(490,9445818464106203160752),(491,9445818464106941358256),(492,8412688192242478907524),(493,130306423758996),(496,5132006767729172624073967932973092),(497,5192928275965058066074050271379590),(498,309076906188503536853680909782413807514952707080437766),(499,6789181034780523896965),(500,1144046812074352712),(501,13577380161131920351280),(502,1008921229187940496),(503,127558717317157),(504,792320314938272089629398597649),(505,792320314938127972791786840109),(507,628950008204845000988415139868),(510,99135754568056224505536520),(512,571997517455021846525285482630),(513,206716776431672),(514,12396716473473078755344),(515,196271416344632),(522,4482947376886522042656472460361781),(523,1004400035360940166),(527,12544348973407935168532),(530,55616675848477329274863749),(531,6267839040922320679864330430619673),(557,1144046262788374702),(561,316950433158339364745715818537),(562,316950433158379923533862666300),(564,1144037465621479582),(571,14020102025497146785821),(576,106390195001530326393815069),(598,1148543813423792240),(600,1080995317913796782),(602,1153061705292906630),(603,1153061708111864001),(606,192420910940190),(615,1080989266169692197),(616,201218077835310),(630,109962370818149),(632,38690238382116451589136425),(633,95668115996730),(634,122060220711079),(644,1387144423317872676),(651,1878060425221546052),(653,127558717644837),(654,12953575568),(687,128107467563177),(692,2877899262524307783696),(693,4237311747681449916591401668566320081977720838),(696,1148547110347825247),(697,1148547663124029610),(702,139653010169969),(703,128453091209503357958488112),(705,7140274777202683384149301371969566),(712,2271899778577775274351287710793772),(713,1148557007496159389),(725,1053966022694354972),(732,111225344855152483302383633),(735,1153061708111528111),(736,193140408490553001469529890820),(741,9445881516149850636422),(743,633902378027486218912896761990),(746,4169401060404647886880),(764,118211795796121),(771,563012082606768184),(784,62870636635070971071570060),(792,14020088508101866037308),(808,237503102386232),(810,4722821377221892317204),(813,14351864145614343290884),(814,27038940060053916451888348754959870716608491257862),(815,13909299928128473702441),(816,14647012050793696116740),(817,633902376256387104910263582854),(818,14794586003383372529668),(819,14610172612439680614406),(820,15089733908562725355524),(821,15089787958356128956422),(822,2596457946921626782605488106635296),(823,1391681011582730300),(824,3481897),(825,3449173),(826,3547417),(829,3252489),(830,3350793),(831,3219725),(832,9408879932815349309641),(833,14351918195407746891782),(834,14462598659850004201478),(835,1878052727834763290),(836,8560320675682312306821),(837,3481929),(838,911162558709718157057434427433),(839,3481969),(840,5192893615759615162255549444726960),(842,3186967),(843,1603343596529229865),(847,864759852227338293),(848,3449113),(850,3514697),(851,169883137278008),(853,3416349),(854,3547421),(858,77380661308244186231382176),(860,77380144799408472895103136),(861,230482188799438625171626788975002548826226163200344068),(863,3984951616472734933033),(865,257509664124927370043389673480),(866,3547433),(867,990879889489035291),(869,3547437),(874,3219781),(877,3219805),(878,14499618272979467206722),(880,23576378033472625478598662),(885,2892097),(886,3547457),(889,11275370536),(890,3252549),(893,2080900),(895,1481743658012942404),(898,14352044320389790793794),(899,1884292),(900,14610298737421724516418),(901,1753220),(903,792320313167218020418461048849),(905,77380661366798129219485847),(906,14228160596),(908,1081396),(910,12885983296),(911,10201628696),(912,16912515196),(913,9408974517204221091964),(916,15033466976),(918,77380661357787080533024880),(920,3514721),(921,31435797858563760620740644),(922,1697914240901873700),(923,9335092958719332917360),(924,3121509),(929,141303418986592),(930,1153060608197435597),(931,222108798763054),(933,316946806270231605805601652772),(935,39896249300876425257156612),(936,113949818819300048618561561),(937,3023201),(938,1053965472738410592),(941,1134975280180863029),(942,1026943871617933408),(946,1148547113166889158),(948,99136086609449551411879961),(949,792320313167227029267520266281),(950,29319587364914252795289608),(952,8389140541),(955,126452226302005),(957,792320314347832162433349648415),(958,2292174757820739162940200003551238),(960,1053962173263904832),(961,128657491853364),(967,9335119983066211024940),(968,732891937394475107832152924165),(969,316946804904938326380119359513),(972,1153060609002799277),(973,128657491853370),(974,13134536690777708634148),(976,70619943367099216811447177170851012656),(978,855785095411523737),(980,15827882929327587328032),(982,1058471818124632198),(984,9445746397716004733009),(986,123314344747336099095494722),(1001,1139539363417989148),(1011,1026938374327705637),(1017,312048138983729808974376801757062848826884562415042564),(1031,1053968221517553861),(1034,9298212976966775767068),(1046,1445708812404367385),(1048,1139541005369638956),(1052,141304223498304),(1060,2821357365445203715621866617952480711254908953),(1063,1139541012214743084),(1077,9335043409769998745644),(1087,1148550412104376535),(1090,8744788083430233243692),(1100,316932297278594119515404238868),(1103,564561108927804914593438277673),(1107,93394242224481038057799728),(1109,9445602261634053832838),(1111,7121240442505805373574),(1113,420631545982476453885888639272831850840112),(1117,316932297315487607662823374880),(1118,1144053408404865052),(1128,1153061707440644289),(1132,500937685588204669487099955620987720302636),(1136,72846304040972138493558980),(1138,19647258430257287372414984),(1139,6004321182858131810604714710810632),(1172,131956832239721),(1173,1031445275444158665),(1174,1531279404817883209),(1175,911162558709727165907567681584),(1176,8892371076208808763528),(1177,1531277205727518740),(1178,140754468872421),(1179,3416373),(1180,792320314938127972792055275561),(1181,933472079474325422125449936949),(1182,3121529),(1183,3449141),(1184,1153060608667295957),(1185,2150158270771006118228631549427716),(1186,3416405),(1187,31060032041904160412696564435997506873484902563856),(1188,3481957),(1189,2924853),(1190,1391671665465532452),(1191,933445479416661324130555437097),(1193,3416445),(1194,3121473),(1196,3023157),(1197,3514709),(1198,3984965149814021595204),(1200,1053962173263708200),(1202,792320315381066004992599957545),(1203,11363464596172608741417),(1204,127006881472551),(1205,1013405584475758726),(1206,14020102025496744132637),(1207,30528513220557679190515737),(1208,1947304459941199242945950717706246),(1211,3547445),(1212,518626220663866607057530990274754606727221),(1213,89464347826477860678557704),(1214,139104060350621),(1215,792320313167218020418461081625),(1216,1071983720276500646),(1217,3449209),(1218,792320314347832162432544219161),(1219,3121521),(1220,316950432973853920605495336985),(1221,38690238350587408054452256),(1222,732894658104826097096957657113),(1223,1040457419346722981),(1225,1013428677709635732),(1226,118761551200325),(1227,2150158270771006118235229424582662),(1228,77380144857964063808299177),(1229,1139541013222342768),(1230,1081402),(1231,3449189),(1233,954858789118541908),(1235,1445688469493293076),(1236,69218419556783805007446152),(1237,140754468774061),(1240,508942496181854240),(1241,11363577191111498047513),(1242,140754468872365),(1243,3416421),(1244,8449622213886928822429),(1246,1531276106215890964),(1247,38690238400122054005465113),(1248,869295894897672342),(1249,106114617516182),(1250,103065095572752086300434468),(1251,84628312547162811229478932),(1252,4462664967279476049690038316212260),(1254,139103590645933),(1255,140754603065537),(1256,38690238350587405906739229),(1257,106390194929469983778119705),(1258,38689463443202430063738912),(1259,1040450275608436886),(1260,1531274456545304595),(1261,954846687443263509),(1263,1153027618821611654),(1264,140754468577477),(1265,77380587593332631719485609),(1266,12101951378660031799366),(1268,1139538264442904740),(1269,8117540287062857556101),(1270,9297843596031196307480),(1271,4787220663978363212632663624425492),(1272,4624944050846791250256388499611673),(1273,94562362564661),(1274,131956428775489),(1277,1135035763589218428),(1278,1139529467276009620),(1279,1139529467276009625),(1280,1153061707440644286),(1281,1148557008301646014),(1285,1062977070777934025),(1289,1693423833534890025),(1290,31435797858561011640344612),(1291,13873095583087851020344),(1292,11363577188362517651481),(1293,140754468692181),(1294,792320313167218022068265541673),(1295,911162558709727164258098479149),(1296,186922681606164),(1297,792320313167218022068265410585),(1298,11363487115820214427684),(1299,1040450275608436889),(1300,911162558709727160407928733737),(1301,140754602934465),(1303,869290396399935622),(1305,130857454854313),(1306,109962438172777),(1308,1071984270166909129),(1311,972894630654976133),(1312,77380587593335932066791632),(1314,7969952807728494854277),(1315,1044961021926908037),(1317,1040457422299799716),(1318,4103740032122009151548026718882931403208859656),(1320,1697927436652347452),(1321,9445602264932320223377),(1324,1139531116543770772),(1325,1697890048626040868),(1327,309517654397435780977037541401),(1328,8523427187535362990246),(1329,4722834890219999109140),(1330,1040457422434017446),(1331,99136086609449551411879944),(1332,1693422186348159032),(1334,61150491716295616986035162709630509097),(1335,12101681162682389569606),(1336,11363460092572981370921),(1337,1044961018638311557),(1338,3514649),(1339,3088665),(1340,38689463402654638174027796),(1341,1585337444088799264),(1342,14631002263),(1343,58336906516562834594365585),(1344,139652406780057),(1345,1153060607593390253),(1346,140754467790941),(1348,871615573388927375098662617118),(1349,1531270607113986073),(1350,10330559516384881221640),(1352,32644834507258870775586852),(1353,84627500849882925092773908),(1355,102762421346442267177754649),(1356,9335047913369357680668),(1358,2596428236965737301246493317472292),(1359,118761685827737),(1361,792320313167227029817275949081),(1362,792320313167227029267520135193),(1363,106390195001530327400783904),(1364,693275741587213894793495289881),(1366,1085497268072390820),(1368,231455788433464),(1369,31435650271097623081779229),(1370,34155991619647569920262169),(1372,1603389776219381796),(1374,5497706251896381440053),(1379,869292046472691846),(1380,316950433158370914133973893168),(1381,792320314347832161333569462289),(1382,1139541012483776624),(1384,1531292599292960788),(1385,33551602555355647738773510),(1386,14020102025498287677499),(1387,14020102025497213886517),(1388,1026867449184165946),(1389,14020102025498623443021),(1390,99135754568056224639950865),(1391,8301994210404001357972),(1392,11363487115820214427668),(1393,16980344941),(1394,18135953568264067204939784),(1395,732894659137843769623208861704),(1396,106390195001530327535001632),(1397,16980475997),(1398,1144052856702607413),(1399,9371959387881564774453),(1400,14020088499303357055005),(1401,1139527816867717268),(1402,1157565308946219104),(1403,3394583748519991353364),(1404,9445602264933327020201),(1405,1148550411634417862),(1406,1148550411634647238),(1407,3088753),(1408,141304223629408),(1409,141304224292960),(1410,12544240880419003080729),(1412,8560118005452541960325),(1413,1697927436652216380),(1414,106390194929469984516341791),(1416,14020102025498623385677),(1417,1139539363417530426),(1419,89464347826477860678582277),(1420,864785694038827049),(1422,1040435979876638870),(1424,140754468831325),(1425,4612122918172334858281),(1426,911162558709718157058575507504),(1429,126457259892841),(1430,720662261975318555),(1432,11363649243757330898964),(1433,105561505374267),(1435,1139541012482785324),(1436,37782510914149167575506969),(1437,140200551514246),(1438,8892375604547245613093),(1439,1148541614534877337),(1440,140202833797273),(1441,1139541005369638964),(1442,1148541612990857240),(1443,9335119983066211024996),(1444,130857454854279),(1445,1080992568060772464),(1447,1139543212379906244),(1448,37782916774041237798166564),(1450,106115691053190),(1451,1044936280432255111),(1452,8560284664479895593158),(1453,9335119974268373172288),(1455,1153060609002873052),(1457,118761551200349),(1458,1032507282617155844117379874869),(1459,402930214835841725045671472385083341873188),(1460,871615573388927377847441686558),(1461,14020102025497549692988),(1463,8117540287062857719961),(1464,1153061708111863998),(1465,10330847748410300375048),(1466,106390084249006641368277017),(1467,7464558150666243587835597811417168),(1468,1153060608667246805),(1469,99139259521501017833545736),(1470,14020102025497549643836),(1473,8892375604548789969060),(1474,792319407653467450361688490009),(1475,1085496718383702182),(1476,1035933478955130929),(1477,9408924972660920205478),(1478,7969822190145161576581),(1479,48663987074376843177148436),(1480,14020102025497549430813),(1481,1148550411634614487),(1482,1693410638858502200),(1483,4381495706021261492624337459609732),(1484,107598382910851808959569961),(1485,127008023060633),(1486,752701397534941437366261555216),(1487,982954919004746136508650536964),(1488,1148557009375518910),(1489,15100747834),(1492,756640475620220968),(1493,963875884917202993),(1494,2679049),(1495,881511234799957217769599303684),(1497,1661898639633383516),(1498,4722821379421116997673),(1499,138550008324155),(1500,8560118009301034123397),(1501,4381527881580474638803196443402300),(1502,309519165960682791220285775897),(1503,8032775076166156745495489735573564),(1504,127558718095429),(1505,311734541616711313258618392185379284779061),(1506,1153060608667132061),(1507,140754468823269),(1508,1040457421292904614),(1509,117108525670452),(1510,1040449724912836774),(1511,127008023060649),(1512,119988322805682997972582406),(1513,1153060608600146093),(1514,140754468823213),(1515,1031443076219478164),(1516,571997517086077953451578597528),(1517,257509664124927370043389689892),(1518,186931808477252),(1519,228707009364024),(1520,139653681987788),(1521,4415983132008337702685806902937016710415499270),(1522,1693423835615338537),(1523,170158797699037393845380075860786378047494),(1524,114852675792878126511005756),(1525,23575750718060684598444038),(1526,140754468872427),(1527,16175194347),(1528,9445818464107209556073),(1529,1878071421747167324),(1531,1031445275242299525),(1532,140754468741277),(1533,1697916440126726212),(1534,1531274456545533977),(1535,17181941965),(1539,1080956273908154417),(1540,68010268680586249578479773),(1541,126459138351141),(1542,12885368873),(1544,1693423836219318313),(1545,9777071615334374490116),(1546,316950433158339367494494887977),(1548,594278926524985054308566835256),(1549,8412670144302153113621),(1550,125355600715828),(1551,911162558709727166457323462729),(1552,114852675792884723245228092),(1553,1153060608667295901),(1554,96718788228421268288176153),(1555,720662262378037341),(1557,1582206226354241226135316910358532),(1558,84628386424216047893815318),(1561,16979435613),(1562,869299193499590809),(1564,14020102025498623180845),(1566,5111731781229148985933732606550057),(1574,1582206231492877007833734664232964),(1575,1148550411701772454),(1576,792315780876008606474164371481),(1578,792315780876008606474164346905),(1579,309519165702284251853182378025),(1580,792319407653467451461468618784),(1581,9408879934463407890473),(1582,871548477452536431621190189087),(1583,9718696866889620041254256896726978145208806103598939381510109673497346052),(1584,106389641527147772022104096),(1586,5111731784858582775924234306101273),(1590,12752191623),(1591,5111692164728896246187129850732569),(1593,14497276039),(1594,140204713058533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2368755 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181207ec1ed0121 0x111c319876f16c6 0x8862b382e68423 0x11cc3708997023a) (w 0x2bc40a98245079e 0x2e1419d86030c0a 0x29d4374876f01fe 0x1b6449f8047014a)) (q (w 0x6141558ae50da2 0x21ba08ec6330602 0x98c4d4415385d6 0x314401f88ff106a) (w 0x269c572853718aa 0x2c48081f114c6 0x16b40ad4243830a 0xdd45058a590b36))) (q (q (w 0x56c1b08a5884c3 0x15d42d9859f0a1a 0x20d43ac89b70c22 0x23fc29b80c10bf6) (w 0x3143fb84a904c2 0x2c2aa82430172 0x402121c1851202 0x2e421889b706c2)) (q (w 0x17ec531846f0eb2 0x2f242a185d511fe 0x54c121838b1182 0x241448181f1030a) (w 0x27d400588fd1202 0x3940708a788487 0x21d2130c44713ae 0x1f4c40a427d85d6)))) (q (q (q (w 0x2e421682858832 0xe242aa82610eca 0xbfc005844704fa 0x2f22130c18505d6) (w 0xc360f882e786be 0xc5e2a185371189 0x1b6c24583cb0731 0x12f42218725070a)) (q (w 0x2ba425c89c708c2 0x1cc443383fb0baa 0x1d8407286750d4a 0xc5c2fd8a790ec6) (w 0x17521b2c18510ee 0x10c43f8836f88de 0x21cc289836115e6 0xc5c2fd8759136e))) (q (q (w 0x2e4153887710f2 0x1064005803d06ca 0x9840c282ff05d6 0x21c405489f50486) (w 0x2a130c2eb10ea 0x14f44644365979e 0x14321b8c317122a 0x2ba427288c50bb6)) (q (w 0x40c63085c086f7 0x1a6c25e80e908c2 0xdec0ab83270e4e 0xbc3ac89b704f6) (w 0x1cc453d87630cea 0x9140c285fb0ec2 0x55c080891482af 0x2c0fb843106c2))))) (q (q (q (q (w 0xdc42fd8759136e 0xfec3f8437b93ea 0x11bc25484e70ffe 0x1d84398818506f6) (w 0xdee4fa83710bf6 0x232c13d81c318bd 0x29ec45a8921122e 0xbc1bd8245030a)) (q (w 0x19d4398833b0552 0x1d8c3b086ed12ee 0x2e406480c5017a 0xdc453189d50bf6) (w 0x6144fa809d06ca 0xd840ab833a86f7 0xf2e21886ed139a 0xd8401e81011211))) (q (q (w 0x26dc3fc84a915e6 0x298c3ac80b9018a 0x2f3446185430bf6 0xdec487890d03e2) (w 0x1ff2080c9f50016 0x298c05c80c513fa 0xdee22388491252 0x1d8c23783cb1711)) (q (w 0x275405c80c9017a 0x2cac10285fb0baa 0x6141bd8387118e 0x40448e890b1236) (w 0x7dc4fa824304c2 0x154c62741018016 0x21d4121c1f1040b 0xa242e7426185d6)))) (q (q (q (w 0x14c407b83230716 0x24140f8863d1742 0x3de2a985c71692 0x16a400481e70425) (w 0x17c42f583d70156 0x172c30d829d0992 0x90c054437b8c7a 0x252c28a43cb8016)) (q (w 0xd842ba81d10552 0x278c1d785f31076 0x172c14e80630822 0x15744248c731226) (w 0x18e31e800b088e 0xaac1cb87a90db1 0x1ff406288e514c6 0x61431c846f0952))) (q (q (w 0x17ec0e88a5a853b 0x244c2d4853d1076 0x231c14e8b5f0c16 0x240431e863900c6) (w 0x9841e5891d1216 0x18e054800b0202 0x132430a8bff0f01 0x15541dc843b0eca)) (q (w 0x1fb2080c4470712 0x11bc25485d502f6 0xba410d823884c3 0x48418888610262) (w 0x11b4312811702c6 0x16cc2cf87810992 0x6e411684311056 0x143c13183610b7a)))))) (q (q (q (q (q (w 0x15d42f2850d0bba 0x26dc34782610c22 0x1d5c3ac875f014a 0x22041fd85430bf6) (w 0xf444681f10202 0x222c31a888f1112 0xfec37e81648203 0x70c1b088810cd2)) (q (w 0x27f41548431088e 0x1fb44bb86a50952 0x31405e87630ec2 0x298c2fd80b90192) (w 0x21f431a81010a6e 0xf4446888b0f1a 0x223c44480a91126 0xdea080c0630016))) (q (q (w 0x154c2e38b871692 0x7c401e81011122 0x18c44788891126 0x2f22031c0a90016) (w 0x240a080c2bd0716 0x40447f8607040a 0x18b4054800b03e2 0x762098c0630602)) (q (w 0xd840ab89151162 0x8bc23784730862 0xbc301860514f6 0x254c398833b0552) (w 0x1d8437689770cea 0x32405e87630eb2 0x298c2fd89d50172 0x7dc0c2809d06e2)))) (q (q (q (w 0x2c5e783010c5a 0x181c01e8908813b 0x18c180809d121a 0xcea04ec00b0262) (w 0x254c398856b18ba 0x1d8423f84730dda 0x17544ea87630eb2 0x154c519413194d2)) (q (w 0x2a404e85c70016 0x17ec3f98758813b 0x55e180862d0a7a 0x58e22383751785) (w 0x58c4638b2b0261 0xc0431686071226 0x240446f88ad0f5e 0x1fc0508a888263))) (q (q (w 0x91407c8b9d08e6 0x1dcc37687310676 0x297c36687270eea 0x1433286610c06) (w 0xaa42fd81c30a0e 0x2f4108893f1306 0x244c00180b90192 0x1ebc180862d02c6)) (q (w 0x4c448088df115a 0x291c3834003830a 0x2f40ab89130ab2 0xc463811d0192) (w 0x237c0c281311236 0x2743d7890b115a 0x181a001c0630016 0x223410288910d3e))))) (q (q (q (q (w 0xc44781f1007a 0xe054800b00c6 0x190448282f70c0d 0x3c447f81670c3e) (w 0xb04437803d04ce 0x3cc0f8831d05b2 0x1600180a90016 0x26dc2378ab90861)) (q (w 0x1d642ea80b9054e 0x232c48b892114f2 0x189c320816d0bf6 0x18e1b8834d0696) (w 0x7c42978bb906bd 0x129400481e6813b 0x10dc053827f041e 0x187c1a981b10992))) (q (q (w 0x19042c98af9096e 0xe4077816b179e 0xb640f8831d0582 0xfc37e80828143) (w 0x6e40e1820f0cd2 0x2f44bb86a50552 0x17ec53187630ec2 0x2484006863507f6)) (q (w 0x1edc39088cb122e 0xdc403180a1116a 0xe4077816b00da 0x2f3c16c82c101ca) (w 0xf407981f1063a 0x2c0548003000a 0x29e4153850e80c7 0x21dc439816d0b02)))) (q (q (q (w 0x1d644db82f70696 0xa8421840838bf6 0x2e40dc846f041e 0x20c53182a90c0a) (w 0x1d8c3ac897712a6 0x5ac03683710bf6 0x39401c80ef042a 0xc745e782d90582)) (q (w 0x20e00580f303e2 0x254c154851b0c05 0x29e3b1875912ee 0x2a4031862b0105) (w 0x20a031c0050006 0x1b4487890d0c52 0x2f3c16c82150142 0x3cc002806303e2))) (q (q (w 0x1600180a90016 0x784004859b0a41 0x187c264870706fa 0xc7448086410e8a) (w 0x80430240638016 0x1d8405c89530d4a 0xfec5348a630eb2 0x231c46f88ad1656)) (q (w 0x240443a82f702c6 0x242c031891d0c56 0x20e00280a90006 0x15645ab8287145d) (w 0x20c48d829b0782 0x18ac43a82f702c6 0x3cc031891d0272 0xc16c89010152))))))) (q (q (q (q (q (q (w 0x18e002890b0016 0x19e429a86d5175d 0x111c1bb8051075e 0x3401f84190722) (w 0x15d459084e08107 0x13b4289850f0726 0x24c0578083118e 0x5ac331870706a6)) (q (w 0x3944e182c10076 0x29d4398894901fe 0xaac57286d90dae 0x3140bd830903a2) (w 0x1ff441d84b9099a 0x19042c98af90c3e 0xb6418e890103ee 0xa6c1a6403b8016))) (q (q (w 0xbdc303891b0c8a 0x244c01d891d10ea 0x242c18e82d900c6 0x2a40058003000a) (w 0x16175886c8007 0x54c444403b910e 0x153c3a8840280c7 0x2b6443340838016)) (q (w 0x17ec3ac89451516 0x18e4175808306e2 0x22342a787508107 0x17ec3ac8945160a) (w 0x224444086350a86 0x1fb2041c00b0106 0xdea07cc86105ea 0x171c31e8935170e)))) (q (q (q (w 0xd9404185530263 0xec00581f100c6 0x2672041c0030152 0x20c003871d05d6) (w 0x221c18088f88107 0x58e59c875a8273 0x58c4498b3310c1 0x20e04180030272)) (q (w 0x20e041827d111d 0x25dc0a386bb0551 0x9ec13580a50dda 0x21ac06487570ec6) (w 0x298c2fd8ab513aa 0x233c2ea854308de 0x18e4001879f113a 0x2f341634139830a))) (q (q (w 0x2c0f881f70272 0xc43688f711de 0x23cc53282c68273 0x2ad406081638a86) (w 0x23dc477800b03ee 0x5960c286390006 0x23dc477853702c5 0xc09c888682c7)) (q (w 0x4e60548ba10106 0xcec1ca80991899 0x298c1a0801914f6 0x18e40c2876d185a) (w 0x29d4066800b03ee 0x2a2c49f86e90e62 0x6650c86d912b6 0x14dc2a180731119))))) (q (q (q (q (w 0x2224448863514c6 0x7c409c80cd0032 0x2a45d080830016 0x14d4098816280e7) (w 0xcec37489830bf6 0x268c31c8185010e 0xc0fb888711de 0xc4400581f10106)) (q (w 0x2a40398323064a 0x641b2888880e7 0x307a043c0730106 0x15d42de86350a86) (w 0x2d3c28c852d1122 0xd84582888d0a9e 0x21c44040999516 0x1b5c4ad868f0132))) (q (q (w 0x1cc50c80190db2 0x1ce00581f10106 0x23cc2e3860711ed 0x84a043ca650772) (w 0x1d8413186a514de 0x20cc53489d503be 0x23dc0b2816307f6 0x2f2429683850b8e)) (q (w 0x2f40ab88f30a9e 0x21c45f811d0192 0x23bc467889d0f3e 0x18e40c2801911f2) (w 0x7dc0f8807318de 0x20c00180a90016 0x23d400c888e80e7 0x66001808300e6)))) (q (q (q (w 0x230a039c1c71115 0x14dc2a1890914ca 0x81448689f514c6 0x23c40f880cd00e6) (w 0x64445890b11fa 0x6600180a90016 0x20e47c82f710d9 0x2e3a04cc15f1209)) (q (w 0xd1410a834b06e2 0x20c0668099179e 0x1b425a86270c82 0xb6416080e50072) (w 0x2f607981f1063a 0x6400180a90016 0x47632084b48193 0xc7416c82c10072))) (q (q (w 0x2c0f880a90032 0x181c10a88f28263 0x23e447788f7010e 0x8541b88a62810f) (w 0x24144908bcf0c6a 0x21c0668af708f6 0x7c416c806d0262 0xc054800b01e6)) (q (w 0x27c2043c0c90032 0x2f45e788c3042a 0x21c47e81f105b2 0xc054800b01e6) (w 0x1c38340878032 0x4743bb891c817b 0x2472064c2d9017a 0x32457b847b023a)))))) (q (q (q (q (q (w 0x242c06682d9017a 0xc00c808711ea 0x2252001c00b0152 0xbac3f54019844a) (w 0x2a607c808785fe 0xc00c863f17f2 0x2f63ad88928033 0x2f4599830110c1)) (q (w 0x233200cc019017b 0x14dc2a18919024a 0x134c3138b0114c6 0x33457b846f0c1e) (w 0x64001812311f6 0xa064c9070f7a 0x3e648387bd0246 0xaa2098c5cd0a65))) (q (q (w 0x2eac0e885df12b2 0x4e62ba85b3106a 0x250447780cd14c5 0xf1c47f85370272) (w 0x16f42e6863702b6 0x187415789031112 0x18fc00c8ba11402 0x3d400141398006)) (q (w 0x230442789ee82af 0x14dc2a183f311fe 0x33431b8a63134e 0x222407b88ef1206) (w 0xc442fe80190016 0x68c363415f8272 0x29454c87f505ca 0x298c3ab80b9018a)))) (q (q (q (w 0x22fc31b85430bf6 0x268c436888711ee 0x58e00c800309a6 0x7c42a7898f0a3d) (w 0xc31f860e82cb 0x58c0668af708de 0x130c30d85c7179a 0xc94191815702be)) (q (w 0x32431f81390622 0x2c0f880190006 0xb4449d8a168193 0xc2228bcd119a) (w 0x4e6483800b03e2 0x15d428285191231 0x1dbc545860306c2 0x1b6449f853512b6))) (q (q (w 0x23ec0668a1914c6 0x2254492862d0272 0x25e209cc0c90032 0x18b429b86310b02) (w 0x57e2aa852c82af 0x57c2e381571205 0x18b408088ff08a2 0x240c2a98b8a82af)) (q (w 0x55c1c5815f8c0e 0x2414316810111fe 0x3144c988008203 0xe620abc4450172) (w 0xfd41b083a70a86 0x1274604842b09f6 0x3fc0b681791002 0xaac36c8a750d4a))))) (q (q (q (q (w 0x10f407288cb02ae 0x130c222843b070a 0x14d42fd41578006 0x1d6400581f10a5a) (w 0xc222862d16ca 0xf41b885fa82c7 0x2d943ac81630b8e 0x11145e781570c5a)) (q (w 0x2c0f880030202 0x154c30388908203 0x7c44c0852d111a 0xf4303888c82af) (w 0x224c0ab85c71122 0x32400c800b0202 0x157c29641018272 0x162448141578a66))) (q (q (w 0x260412b85c7106a 0xd842ba850511fe 0x256c3b78a8b0c06 0x286453186d9127e) (w 0x2414477862d019a 0x21fc1b841638016 0x3cc60d8a628347 0x181c06688f68363)) (q (w 0x18b40d8c1b114c6 0x260443f8c650346 0x2c0018163179a 0x7662a18a628347) (w 0x23e449080cd0c6e 0x95c41741e79196 0x180c1b085750b12 0x24fc4ad876f1516)))) (q (q (q (w 0x2c45f8a190db2 0x3ec2ed83408403 0x148c1b0839d0732 0xaa430181b90aea) (w 0x1bb44bb89530d4a 0x298c3b187590ec2 0x18b410085430bf6 0x286207dc00b0a9e)) (q (w 0xe1407d88f7084e 0x2c0f8854f1792 0xdc40d840fb8c5a 0x171c0f3862d01f6) (w 0x7c40b18bcd0346 0x18a40ec40fb8016 0x22344c085c71122 0x2f344ad8881160a))) (q (q (w 0x224c0668a190db2 0x40407d88871112 0x2c0f880c90272 0x18fc30d40c98032) (w 0x12c42cd860a81f7 0x33457b893508de 0x3ec50088f50646 0x130c00c863f01ea)) (q (w 0x324001891f1202 0x10bc52380de8203 0xe1c1ba89b90ab6 0x1c1a06fc4450876) (w 0xd842ba852303c2 0x256c3b78a8b0c06 0x298c36c893f0a6a 0x37c47a80cd1432)))))))) (q (q (q (q (q (q (q (w 0x3cc080891d0c5a 0x240426180190016 0x3244478003123e 0xd8456f87fc81bf) (w 0xaac28680b9018a 0x1dd43b78977133e 0x246c49486310b02 0x37c489888f0032)) (q (w 0x10ec1c380f5123a 0x247c48084c3088a 0x1a42080c0c90006 0x103414484f7091a) (w 0x3bc08086430aba 0x10ec639843d070e 0x2404261800b088a 0x4060648003123e))) (q (q (w 0x103419d86371235 0xd0c27b831102da 0x112c261863f1402 0x298c28286028273) (w 0x231c09c891d0c5a 0x1ba43b78b051516 0x1b6449f846f12b6 0x23d40668a1915ee)) (q (w 0x223c06f89130202 0x640648901123e 0x131c07840198006 0xc7416c8a2b0582) (w 0x181c48c40c983e2 0x248c4928a6105ee 0x134c3278839068a 0x21ec48387bd0652)))) (q (q (q (w 0x37e16c891f03e2 0xb640f88bcf0429 0xbd44ef88028203 0x25bc46641398f7a) (w 0x37c09c81011232 0xc0798907179e 0x2c00c891f10f6 0x58c07c88fa82c7)) (q (w 0x1a405584fe81f3 0x3bc0b589311772 0x6b416c81f1087a 0x1a65e78553050e) (w 0x1a435c84bf17c1 0x154c5c38287035a 0x3e449286071246 0x4e40b188fb088a))) (q (q (w 0x21ec06f81011232 0x247c48381f1179e 0xc00580f30f7a 0x191c06440698032) (w 0x191c00580f311a2 0x2e00c800300d2 0x191c00588d11201 0xe001801900d2)) (q (w 0xa005c4c90c3d 0x27b43e44003859e 0xd8c2a08a148033 0x23e448b88cb039a) (w 0x2ae17587c680d3 0x574064c025041d 0x37e02c8b8d0222 0x42a07cc54f0d11))))) (q (q (q (q (w 0xb0404e8b0902ba 0x4e602c82dd03e2 0x58e17f817f1175 0x19cc15483ef0839) (w 0x68e3ba876f12ee 0x22fc465847b0c0a 0x9dc51441ad9186 0x231462b88ca8363)) (q (w 0x1a441141d99022 0x186030809080d3 0x28520f0c1770661 0x2f9a0f3c1cd06c6) (w 0x30c03d420184a2 0x1ee15582a9002a 0x84649583750829 0x9ba109c387153d))) (q (q (w 0x6c210ac3010c66 0x19c4347820312d2 0x9dc16282a90dae 0x1acc23b818a845b) (w 0x52c2c38327132e 0x2594301807d049a 0x19c4374876f0406 0x22ec36b893f0092)) (q (w 0xb1400182a90d86 0x1c22117c30104ee 0x1da12bc07d1622 0x16845a7838b0746) (w 0x29b4615407795fa 0x22ec49c80970296 0x1b5c34786710006 0x2854154893f0dd2)))) (q (q (q (w 0x14ec13b82c50d86 0x17a405885ea812f 0x152c2d085cb04c3 0x9d45f1426f8b8e) (w 0x9d650e81470d0a 0x55a13ec4a916dd 0x7c404882878ba2 0xa861448930853b)) (q (w 0x73413b853b17b5 0xb1e3198b7c8557 0x26dc21182a70a25 0x2e7c33342cf928a) (w 0x181423a825685a3 0xc260ef89e885eb 0x17ac4f080b107d9 0x152c5a78a390bd2))) (q (q (w 0xcc6264861a8163 0x1e721a1c46f1259 0x6540484345839a 0x109428f4365834e) (w 0x107421083610172 0xfc05c810a86f7 0x1a944ad83a10846 0xe8e0f18520872f)) (q (w 0xa4c56b43a786fa 0x1324312429385ee 0x14cc21c8624875f 0xf2e26680908783) (w 0xfda1e6c1f1115d 0x22f44e643d785fe 0x298c4b380cf1082 0x284c3b1897707ae)))))) (q (q (q (q (q (w 0x48c09288fb119a 0x1ef432b865309a6 0x18dc2eb82c9120e 0x48e2818545112a) (w 0x4ca092ca81120d 0x15d430643ed92ce 0xfec3af868f0bca 0x1f8c09288cd1426)) (q (w 0x9dc31b82c90006 0x29c2fd41258a8a 0xe7a1fbc54d07df 0x28a401f8251006a) (w 0x1a94347810d12ca 0x2e40bb81870dda 0x5143b187610ebe 0x233450983fb14c6))) (q (q (w 0x494576892507ee 0xc3f1890701da 0x225413b86370592 0xfb2092c1230a8a) (w 0xf5c2fd876312ee 0x30421ebc5030592 0x18dc164854d014e 0xfde1be8a3e87db)) (q (w 0xbd2201c5f906be 0x1d64061895317a2 0x100c47d85fb14c6 0x24941f688cd045e) (w 0x48c09283d715da 0xb2447588b90f76 0x1f8c48388950c6e 0x2b9a1f6c5450006)))) (q (q (q (w 0x2e4362810d007e 0x3b42fd86550ec6 0x151400187e3120e 0x9dc1f68919081f) (w 0xfb644a86370592 0x2492209c2dd1639 0x105644a8aed058e 0x1052212c3451231)) (q (w 0x1a3c2f285750c1a 0x1d643af83fb12a6 0x23ec46686571222 0x1124227844d0bf6) (w 0x209413b854507da 0x1f8c48380ed0826 0x18dc2eb82c90006 0x49448843ed912a))) (q (q (w 0x109e1af843e824b 0x209416e8461971a 0x1f8c48380ed024a 0x2ac437441258006) (w 0xf5c57689390913 0x18dc16485450246 0x2e341734123912a 0x48c41282dd03e2)) (q (w 0x241c076812509a6 0xfb418880030fc6 0xb2413b840e8247 0x1bea092c9190c6e) (w 0x49441282dd171a 0x1f8c48380ed0246 0x1432091c8950006 0x24641b1892d150a))))) (q (q (q (q (w 0x254c1f984150266 0x1d643768945136e 0x24442a185fb0ec6 0x113447d88cd0cae) (w 0xc440918449089e 0x1f8c2eb863707da 0x225416489070006 0x2ab401486fa8247)) (q (w 0x2f92092c5a1169e 0x29c46683d78a92 0x84631c82c90422 0x21041548b3d0839) (w 0x1dbc59189770ce6 0x23ec20a847b0eea 0xb2457689250422 0x8462a58125112a))) (q (q (w 0xb9e0f8813905cd 0x2bb4492862d07dd 0x24441f48549024a 0x152c17388250422) (w 0x1f8c48380ed0f7a 0x248c44a82c90006 0x142443d42e78246 0xb242fd876312ee)) (q (w 0x24640e6853f0c72 0x4e421343e9912a 0x24441f488250aa6 0x1f8c48380ed0f7a) (w 0x275c46643e98006 0x1d7c5ca43ed920e 0xd8c3ce87331292 0x3b41f088fb07da)))) (q (q (q (w 0xb2400187e3120e 0x48c49183e9112a 0xb9c48c81cd0a7e 0xaa431686a687c3) (w 0x7341f08aed124a 0x246444a82c90a7e 0x4e437d42e785ce 0xf8607687bd0aa6)) (q (w 0x254c20a81250849 0x18e42fd8759136e 0x23ec46689110a92 0xb9c224844f089a) (w 0x48c49183e1104a 0xc3f188950592 0x3b42134123920e 0xc3f1890705cf))) (q (q (w 0x241c1af85f887db 0xb6c5c683ec87df 0x1f8c483812301da 0x78c37d43ed8006) (w 0x2b5a0f1c5af0a42 0x21040f1892508f6 0x254c1cb8a7106c2 0x1d8c3ac876112ee)) (q (w 0x3b42be83fb0bf6 0x244400187e3120e 0x29a20f1c549059a 0xbdc207c47b1616) (w 0x1524166862b084f 0x4940f189228917 0x1134488848b124a 0x112447d844f119a))))))) (q (q (q (q (q (q (w 0x48c16d887b07da 0x78e00187e3120e 0x1d6449684db0bf5 0x1cec4db895b072e) (w 0x24640e683630f3a 0x3b4166854903c6 0x112447d812305b6 0x1134488844f119a)) (q (w 0xc3f1890707da 0x29fc06486fa83c7 0xf342098b5500be 0xb6c0f1882503e2) (w 0x241c07687bd0246 0x4ca064c0030fc6 0xb340a28aed05fa 0xfba091c8950c72))) (q (q (w 0x195c091413381b6 0x5b410881239246 0x22ea0f1c9110192 0x7344918277044a) (w 0x18e40f1891907d2 0xb34064816d1222 0x9c1f741e3912a 0x241c076843d09de)) (q (w 0x18dc09289228423 0x33c0fe8a63124a 0x23342a4821111f6 0x2254166890714ca) (w 0x1ef44b581f315de 0x3240f1819f1006 0x10ca0fec0030fc6 0x3b421e84ef0266)))) (q (q (q (w 0x2a044664133920e 0xd8409988fb06c6 0x246429f81cd142a 0x241c0f18aef03fa) (w 0xb3406480030fc6 0xd940f989c08267 0x49409141e385b6 0x1d644a9841502da)) (q (w 0x23342a4863917ca 0x11344888895089e 0x78c099844911f6 0x1ef448380ed0192) (w 0x26dc21280030fc6 0x152431c8be50eb2 0x113447d88cd1222 0x22540998449089e))) (q (q (w 0x241c07680c903c6 0x48e00187e30f7a 0x30410781dd1081 0x1bec175891900b2) (w 0x248c43d8a610c6e 0x7c420983e102ba 0x48c164882505ba 0x3240b681e3112a)) (q (w 0x1f8c3de890701da 0x2af421740c18006 0xd7c3e7837d0a92 0x1f5c166843f13ae) (w 0x6e40b140c98006 0x7dc5ec8a4b0f7e 0x18e400187d7059a 0x2d944fe87e08247))))) (q (q (q (q (w 0x298c3ac87bf0172 0x48c3e78a131566 0x18e416682770a8a 0xc3e382eb0fb2) (w 0x10e415f86248247 0x171c2a58afd0a5a 0xbac06481230fbe 0x18e43eb80c10f8e)) (q (w 0x1a12064c0030fb2 0x28741f8812380f6 0x18e416682eb028e 0x1bb44bb87c7024b) (w 0x17ec3ab8763014a 0x1f2c3e882cd0a8a 0x4ce31c80030ef2 0xbac0a38a1d0245))) (q (q (w 0x1a9456e87c7059a 0x1d8405286ed12ee 0x15245f287570ec6 0x2bf451c83850f9e) (w 0x4cc3ef85c70a96 0x1f6431c80c90faa 0x1de43e587d10182 0x1482064c0030fae)) (q (w 0xdf4246805b0b3a 0x7143e1871f004e 0x1f2c3e8822f0372 0x130c2a484d30ef2) (w 0x32407a87e10c5a 0x16e00187d70182 0x171c2a586430e25 0x1f3c21e805b0fbe)))) (q (q (q (w 0x32426187d50d02 0xc3eb80c10f92 0x3041a480c880b7 0x1c7a091c0030fae) (w 0x7cc1d6809100ae 0xe242a68a650802 0x26aa01cc0ef0072 0xbf400c87c30c7e)) (q (w 0x1241cf40578f92 0x1ac41ad818b013e 0x276c04fc14b0df2 0x298c0a2893900f6) (w 0x1d8437689770d4a 0xe43e78a130ec6 0xb3431b85450246 0xc3eb87790f96))) (q (q (w 0xe620c80c909a6 0x15c01c8b930fbd 0x1f2406080c900b6 0x1f1a01cc0030fae) (w 0x1f241668977144a 0x18e42fd405b8006 0x14fc3e482cd0fb2 0x7dc12c805b0ec6)) (q (w 0x32600180390fb6 0x1f7c31b80ab012d 0xda43e7838911c2 0x1f243bc87d10f3a) (w 0x16c39e851306c2 0x1f6c29f81f704b2 0xc3eb80c90072 0x181423789c88247)))))) (q (q (q (q (q (w 0x3d43f080190c5a 0x1dd406481230faa 0x1f6c12c853f00b6 0x30400187c90072) (w 0x20d201cc2cd03ee 0xbf448287f703fe 0x1fda064c30105fe 0xdd40dc827d02c6)) (q (w 0x2362091c6391496 0x1fdc0e2868f0952 0x17ec559822d0ebe 0xb34091838b1182) (w 0x151413b88fd0c72 0x48c03389048247 0x18e401c82cd0a8a 0x2412033c0c911fa))) (q (q (w 0x19c2568737057a 0x23bc47e86390192 0x2c2033c2cd0182 0x171c31e80b18b42) (w 0x48e20180388193 0x94401f803514cd 0x61c49c8a29021a 0x1a3c05c816d02ee)) (q (w 0x298c4ea86ed0d4a 0x2f943b187610ebe 0x18e416682770a8a 0x57406488f682bb) (w 0x3b44788b9b117e 0x29c2a588f68193 0x22fc2a48be502ba 0x18e407682cd1736)))) (q (q (q (w 0x23c400280c911f2 0xe406080670246 0x2224201888680cf 0x2302033c03900ce) (w 0x213c12881db0362 0x4944b386e10372 0x25dc34789390552 0x1d8c3af80a50dda)) (q (w 0x17ec0bb81870eae 0x140c1668545028a 0x18e445088d30f46 0x240c31e80768193) (w 0x240a064c0c10192 0xd8429a85451706 0xaa420e85fb0372 0x20d44bb86731306))) (q (q (w 0xb1c59187750ede 0x18c064890508f6 0xb3444488fd0c72 0x219c0b685d48193) (w 0xa9c104803f021a 0x236423784210172 0x1d7c36289450d1e 0x15142fd87630eb2)) (q (w 0xbac17e82cd04ee 0x18f443b41238c72 0x48c44281fd8c1a 0x140c06081c71736) (w 0xbac17e830101da 0xe403380c9017a 0xfac4bd838c8247 0x1b14347803f1272))))) (q (q (q (q (w 0x1d7c05c810d0dda 0x5b40bb81870ec6 0x15140a285fb14c6 0x7fe31c82cd04ee) (w 0x28d4108c63d04dd 0x2732112c1f705c2 0x20f41b0826f97ba 0x6e44428aad0a42)) (q (w 0x25dc4a282a912ce 0x8942fd87630eb2 0xb3431c81ff1736 0x3042fe80ed0a06) (w 0x81c12681ea84fb 0xfc49c807b12f6 0x43437689770d8a 0x298c0b687630172))) (q (q (w 0x9dc2a281450bf6 0x2c20f5c2cd0c6e 0x243457a82bf8b8e 0x9f445287a703d6) (w 0x6b213ec0ed0182 0x6b616685350a92 0x6e44428aad1241 0x254c1548967058e)) (q (w 0x17ec3b1875912ee 0x106428182cd035a 0x3b40ff81ad8c72 0x29a1a4cb9b04fa) (w 0x18b448685fb0a96 0x1e9c48781eb0a92 0x2e6c1a488c3114a 0xb34076812304fa)))) (q (q (q (w 0x48e03380c90072 0x15d42d78b190bc9 0x110401f8b7a83d7 0x2e40b684b9021a) (w 0x11bc21085d509be 0x15241fd81eb0c22 0x1cc43528759128a 0x284c3af868f0ec2)) (q (w 0x43607681490c6a 0x2e6c44082cd017a 0xb34086427d8072 0x222c01c8b9b1102) (w 0x43603380c90246 0x434449862b081d 0x2e6c440854904fa 0x19c06481231116))) (q (q (w 0x21ba033c039059a 0x17ec3b18977144a 0x23fc31c853f039a 0x43603382cd11fa) (w 0xe404389ff0075 0x14cc0f482aa8247 0x30431e861511ee 0x143c2ba860d059a)) (q (w 0x73415486d71292 0xedc2fc8c5b11e6 0x3b406082cd0712 0x23cc32f8be484fb) (w 0x18e416689ff0557 0x11bc27143498086 0xe3621e84b9085a 0xaa41c681cd11e5))))))))) (q (q (q (q (q (q (q (w 0x1d8405c89770e62 0x5fc5f28a630ec6 0x9f402183490462 0x3b416681f70c72) (w 0xd2606d835e84fb 0x28541b0838d885e 0x242447881cd0bf2 0xb340fb827d0eba)) (q (w 0x43403380390246 0x305457d88f68247 0xe242fc88f311f2 0x76213ec2cd0182) (w 0x57616681f702ba 0x164405a822110e5 0x236c3d588a901aa 0x72c0de847308fe))) (q (q (w 0x259c3018605039a 0x2944bb89530552 0x30f43ab87630eb2 0xb340018be514c6) (w 0x3b40ae80430c72 0xb3415540d5824e 0x30f20aec0430c72 0x8c425c817f13a2)) (q (w 0x18e413e80d5087a 0x35607682cd03ee 0x1dbc302846f0855 0xaa450a893f06c2) (w 0x2424478862d039a 0x7dc06a875d121e 0xe409180bd059a 0x219a06ac10d00ce)))) (q (q (q (w 0x26dc43981cd0f3a 0x2e6c02185fb0eb2 0x21c431c82eb059a 0x2bec267412385d6) (w 0x17ec3b189770552 0x7dc060838918b6 0x9d443941d9859a 0x22a4330820b0443)) (q (w 0x7340de88db0f56 0x29437689770552 0x34406187570ec6 0x7640218a630bf6) (w 0x3b4166863903fe 0x27d404b890c83b3 0xda4461822b15f6 0x24240e68a1506c6))) (q (q (w 0x7643ae88d70f4e 0xb340fb80c10246 0x35408680670072 0x17ec49e82c681ab) (w 0x48e4ff80a8821b 0x137c0b685db16cd 0x1cc4287841b09c6 0x2e436289b7059e)) (q (w 0x19543b187590ec2 0x2bec44886350bf6 0x3041c483b70972 0xe444480ed059a) (w 0x19c44681cd0a7e 0x2d6a0ecc0d51116 0x224430985c70662 0x24b4313863508de))))) (q (q (q (q (w 0x1cec3ac895b1426 0x22041b1879d059e 0x304091888703b2 0x222c4448039059a) (w 0x35444681cd0a7e 0xe342fc412380ce 0xe2457d889083b3 0xd8c2fd88810c6a)) (q (w 0xd843ac81d9110e 0x48c1548a15126e 0x222401c82cd0182 0x22340e6853f1116) (w 0x29a2091c06701aa 0x2f415489370eb2 0x14fc0e681231126 0x19c06a888b111a))) (q (q (w 0x16ac3074067859a 0x173431f82eb05fe 0xbac43784c30c36 0x22ea06ac0c10c7e) (w 0x71435a863702da 0x213c0ad89031756 0xf1c03b85af0b36 0x250406a82cd0a06)) (q (w 0x48e03380c10c7e 0x15d409186bf11fd 0x30431f82cd1282 0x56a091c06701aa) (w 0x13fc18884c116e2 0x5b437483f51272 0xaa445d893f1166 0x9dc31b82cd0182)))) (q (q (q (w 0x26ac41a41ff8a8a 0x1dc48181ff038a 0x1de060863f078e 0x23041658637012d) (w 0x73450a836306d2 0x23bc03b88ff0a7e 0x3043d188d30246 0x19c06a85fd059a)) (q (w 0x19c01c80c1167e 0x14841be870a80ef 0x16c429040978b3a 0xe9206ac80f02b6) (w 0x25c06a84c107ee 0x8bc0dc81c5106a 0xaf446084ad0a92 0x1e8c26982cd0182))) (q (q (w 0x18b418088a111a6 0x7fe5da88fe8247 0x18b418082cd0246 0x9dc2a282028247) (w 0x7cc1f186431206 0x8ae5a4852d03d2 0x24e445d865d0bc5 0x171c48182770a8a)) (q (w 0x19c43d180c10b7a 0x24fc37486d70d1e 0x8aa117c2cd0552 0x284c460422b8a9a) (w 0x11bc242822f0456 0x19c43b787590c0a 0xaa436b893f126e 0x41c18084d30182)))))) (q (q (q (q (q (w 0xd7a115c2cd0c5a 0x1d942ce852306f2 0x130427c422f8a9a 0x16c4564815b07ea) (w 0x9dc2a281db0aea 0x67c31680e31206 0x12840ad40e3845e 0x38e11780e30922)) (q (w 0x30c4a9866105e9 0x15242fd8a630eb2 0x20d407188c1095a 0x6e40e281cb037a) (w 0x234c3d180c10456 0x1fdc0cf83011142 0x18b409188ef020e 0x1cb446040e3859a))) (q (q (w 0x25341b186430aea 0x30541548a151206 0x38c47f853f039a 0xc04316812311de) (w 0x38e16680c1120a 0x41e2e883230c49 0x19c0608b3f01c5 0x222203bc03900ee)) (q (w 0xe40338077167e 0x25f43fb40398182 0x9dc0e28ab3109e 0x23042568549045a) (w 0x32447784550716 0xc3eb82cd0a06 0x222447e863900c6 0x18c0ff80c10072)))) (q (q (q (w 0x222447e8639059a 0x181410081b080c7 0x1a3c2bc85871272 0x5dc0c386ed12a6) (w 0x1d8c3ac875f1592 0x29a41fd8277028a 0x115446084ad0a92 0xb3406080c911de)) (q (w 0x1e8c00187d70072 0x23f431c88a111a6 0x222403189050602 0x18c482830103fe) (w 0x222416688fd0c72 0x152416681e680c7 0x24e403d809e80cf 0x33c37689770d4a))) (q (q (w 0x284c53187630ec2 0x23fc2568637028a 0x23042a4815300ce 0x134c229845711de) (w 0x1f5c3d188a100c6 0xb3406080031112 0xc3e340638072 0x5dc569407785d6)) (q (w 0x1242ea8563031a 0x2a44338b130362 0x80c104846f0066 0xb3413b88d907d6) (w 0xce31c82eb05fa 0x108204fc83103f9 0x2364019846f054e 0x2514347809f04ee))))) (q (q (q (q (w 0x1d8c3ac875f0d8a 0x140e386390bf6 0x3041668503044a 0x113c22482eb05fa) (w 0x16031803900ee 0x227c01d879d10e5 0x1d644db844905d6 0x113c00280430bf6)) (q (w 0xb34031803900ee 0xcc0e688728067 0x21c2002c00505d6 0x2f417580050c72) (w 0xce2e387de800b 0x14d42a282251472 0x117421489cc8077 0x1f0c2d781db0a42))) (q (q (w 0x25dc15489670372 0xc01d85fb0ec6 0x140318039059a 0xd41cc403b8182) (w 0x1de290825106c2 0xfc42d783fb0362 0x27e4788833117e 0x1a14027824d040d)) (q (w 0x225c32d820b0cee 0x7ac03b40c98f2e 0xfc406483fb0362 0x26a03bc27707d6) (w 0x14841ad818b06c2 0x1ec2d786f90d62 0x22943d388371186 0x27c06780c300ee)))) (q (q (q (w 0xc0a289390296 0x1a9436286ed14c6 0x259c3af868f0ec2 0xaa40de81cb0372) (w 0xb342fd876312ee 0x23dc137883c80ef 0x22142908aad06c2 0xaa44b381b900ee)) (q (w 0x1d8c3ac8977128a 0x112422782250bf6 0x18c01c82cd0076 0x140c06085fd000a) (w 0x189c15f89f48077 0xee03180c10076 0x96429f805b0ca1 0xb340fb80030fb6))) (q (q (w 0x1ec5e8822080b7 0x22a448488f30186 0xaa40e688db0f56 0x1d8c05286ed12ee) (w 0x10c53185fb0eae 0xb3402d8449089e 0xec00280630072 0x23c403388c280ef)) (q (w 0x1f644848449089e 0x18e403b40678006 0x18c01c803b00ce 0xfc44cb403b800a) (w 0x1f7c2bc858708e6 0x51c50e86030c0a 0x29437689530a96 0x1d5c3b18759014e))))))) (q (q (q (q (q (q (w 0x1f3c2a48be50f8e 0x18c01c82cd088e 0xc3bc87cb0fa2 0xe2457d87de80ef) (w 0x1dc3ea845d0266 0x30400187d90fc2 0xec00280630072 0x1f40bb80a280ef)) (q (w 0x51449c83f10362 0x254c3b186ed059a 0x2f943af868f0eb2 0x2ab447b409f8a92) (w 0x15d4239847f013e 0xaa430186050372 0x1d8c3ac897712a6 0x1e7c45f854917ca))) (q (q (w 0x23c447c88cf113a 0x944370409f859a 0x1edc46581250362 0x1a3c16383eb116a) (w 0x24e4052897712a6 0x1d5c3b187590ebe 0x17ec2448177030e 0xb3413b8545028a)) (q (w 0x1124227809f035a 0x1401d807700c6 0x26c20240a38072 0x106c12b835b0732) (w 0x1be438883cf08ea 0x1ec301860517a2 0x25dc4a986a50552 0x1d8c3ac87610186)))) (q (q (q (w 0x1524053ca1314c6 0x22943d3890f1186 0x113c04f80a311ae 0xe416680770892) (w 0x1de01d800500c6 0x27e3168639121d 0x1a4021810d02b9 0x19c02d8449089e)) (q (w 0x1401d809f00ee 0x18c01c82cd03ee 0xba411b8b2c800b 0x86c43083110446) (w 0x1e042e685730c4a 0x148408384970956 0xd840b684b90fda 0x175426f80b90252))) (q (q (w 0x18442378421083a 0x15240a483fb03d6 0x1d644a28757014a 0x1d7c34787610e62) (w 0x2794290403b9426 0x1be41fd85af06b6 0x1ec0a481b91056 0x30401d82a912ce)) (q (w 0x221c445878d10fa 0x1d8c4bb85490892 0x220450987610d4a 0xe400187c9089e) (w 0xee166800500c6 0x26dc01d83451119 0x221c1668a130eb2 0x1f2422788810892))))) (q (q (q (q (w 0x1403180390006 0x184c4ad83428077 0x22340e6879d0e76 0x186c5ad843515fa) (w 0x18d444885c70662 0x222c060803b0c4e 0x113c4408449110e 0x18c01c80030f92)) (q (w 0x122c430403b800a 0x221c440803b1126 0x1f244458449089e 0x18c01c8003000a) (w 0x284c175894e800b 0x1f7c18886370f8e 0xb3431f8b931402 0x1f8431680a68077))) (q (q (w 0x1f3c2a4803b0032 0x1f2c3bc87c90faa 0x1134222844b0fa2 0xe4031800509a6) (w 0x1616680c10006 0xc7416d8c6d0969 0x1432080030fae 0x2438f40398182)) (q (w 0x12dc0058bff0077 0x143208003063a 0x472005c0390182 0xe618e82db18da) (w 0x2e06080050016 0x1f6403686350fbd 0x99c31a88fc80b7 0x19e17b87c680c7)))) (q (q (q (w 0x1d6405c837d04b9 0xc2fd8a630e3e 0x1de58585fa80d3 0x1f6c034840f0fa9) (w 0x1b43ef854508c6 0x1f8403387d9059a 0xc06080050016 0x28e224840280f7)) (q (w 0x20f42f28393105d 0x149431284cd158e 0xd84290851f0aea 0x6e40e282a70846) (w 0x25143478203040e 0x1d8c3ac875f0d8a 0xb3405180830bf6 0xd2c13182c103d2))) (q (q (w 0x3b45cd82e103c6 0xc7416d8c6d0132 0x304036807b0016 0x2e341af40a7800a) (w 0x32607684490bf2 0xa9c4848ad1122d 0x1b144a28203039a 0x29c2fd87630eb2)) (q (w 0x7a4166806d05c2 0x20c1a582630582 0x3b45cd81e30192 0xc7416d8c6d0132) (w 0x1ec002800b0182 0x4f408f8ac68107 0x1fdc06a819d186a 0x6e42378483012e)))))) (q (q (q (q (q (w 0x254c41a82a90c0a 0x1d6405c823d12ee 0x17ec53183fb0ec6 0xb6c63682bd1182) (w 0x151447e831d00f6 0x304133846311fe 0x2c4828083000a 0x103c4774097859a)) (q (w 0x3041338545012e 0x23f40418005059a 0xd2a04bc00b120a 0x42c01f820704c6) (w 0x298c3b180b90d8a 0x2e6c17082cd0bf6 0xb040f181e900da 0x31b4041809701da))) (q (q (w 0x14060831d05b6 0x18ac3f0407b80f6 0x18ac48240838fb2 0x78c1a7409791fa) (w 0xc7416d8c6d01da 0x20c31380050182 0x2c03d80970006 0xb6c0d5834e8017)) (q (w 0xc0058647168a 0x1600280c1063a 0xe1421a89950731 0x2e2e681310c4a) (w 0xe841ad8bad0099 0x129401d407b8732 0x1ec1b0843114b2 0x1a941f881d50016)))) (q (q (q (w 0x1d8405c86ed136e 0x298c1fd87630eb2 0x1f3c1b887db0bf6 0x1f643eb8bcf007a) (w 0x2e843ef82c903e2 0x30400287c10156 0x1e843af400b8006 0x150c1fd82730bf6)) (q (w 0x299418487cf0f86 0xfec1cd403b8a9e 0x1345e787cf06c6 0x19a432d86fd0cee) (w 0x1a941f882a90386 0x34406186ed12ee 0x17ec53187630ec2 0x1f5401d87db0a6e))) (q (q (w 0x2e843ef80ab0016 0x1f5c3bc87cb0182 0x143e081f10fb2 0x782005c2c90006) (w 0xcec15481d5016a 0x25dc4db82e50672 0x1d8c3ac80a50dda 0x29e2fd8a630eae)) (q (w 0xf43e787db0a7a 0x1de43e587d1179e 0x143e087d90fae 0x1f1c17583110592) (w 0xca055c0030016 0xaa2019c9810076 0x25dc19c833b03c2 0x34406180a50dda))))) (q (q (q (w 0x17ec53187570ec6 0xee201dc2eb0592 0x14dc3e787df0b8e 0xcc3ed803b0a7a) (w 0xc443e380ab0faa 0x1f4406082c90016 0x1f643eb87790f96 0xc00287c103e2)) (q (w 0x74454e87d48017 0x1f6c05087cf0b0a 0x2be40808bcf0f86 0x273c16c87df0b7a) (w 0x1f24320831d00da 0x1f5c3ec87c10016 0x2e06080050006 0x14dc2c281d10e95))) (q (q (w 0x16f447f8bab106a 0xa740ab80f907ce 0x104c63680eb0e16 0x20640f882dd0182) (w 0x263c1514033800a 0x7c416e854f0612 0x98c45385088143 0x155414882170372)) (q (w 0x7c416e82c900ca 0x29c46040ab85d6 0x28447f85370156 0xc44191886f05d6) (w 0xb2407b89030066 0x234c45088fd1032 0x1406088890f46 0x50c00b0bfa))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66498742254984565988786217),(1,434201),(2,15502581801),(4,128657491853445),(5,9335092955966459609141),(12,9298023787845046935576),(15,59546385810566066260443269),(19,120960776315013),(22,1081351),(23,1261038684137005063),(25,571992982765600562019140771893),(26,39035750039568),(28,140204712665241),(29,174241853795069902136974839737528361590790),(30,127008962683049),(32,55529229951005),(33,125357748199465),(38,9740061028098951421956),(39,9740205143287027277828),(40,9740205152083120300036),(42,58337459959424590292328581),(43,631418639340616485583536431128),(45,77077544405107093305040920),(48,7416374830838089588870),(49,9408879932265459097729),(51,684615866931126296),(52,4645199207636872173926937908412469),(53,900812295256481924),(54,140203907670209),(57,1008911876090208309),(59,4722929490003845677112),(61,6652887865707129181345989032804356),(62,14020102025498623565884),(65,1135030261601280024),(66,14942214005766452543494),(67,85766269542453),(70,1085464828586475654),(72,95668115996806),(75,138553499238529),(76,138552826896437),(77,12101532526851584983057),(78,1044962119492436137),(79,138553498542145),(80,76473081495311326274125877),(81,125908511531161),(82,3383611),(84,105563585749045),(85,4685734321422089749703452841697333),(86,140203706007647),(88,633901773564607953291932598487),(94,138551350501429),(96,17047543861),(111,4381473423100591276289134458617989),(112,860218),(116,152834129715218),(120,117658348617879),(122,140204712927445),(124,8523427187534893203589),(125,1148557009174143198),(126,761200156850913414),(128,8523427204578934071448),(132,109961968525449),(138,14020102025498220863548),(146,29233534382860881031547771623056040055569708818438),(154,14697939076),(155,4722834907814131335188),(156,70126220694603005678370949),(157,140202632265839),(162,38689795484595756835610656),(163,792376530542142374160386949151),(166,1414162721406181399),(167,309514329408709984077557989401),(169,117652106747957),(171,1071983719269867686),(173,128657491935436),(175,42373828132160821862637626840683348024),(177,316941968906511965433316540445),(178,127008962543785),(181,869292046204256390),(196,1582186419313723367543556622385158),(198,89464606297072073175277604),(201,1013405584475791494),(209,943380436082020581623229513781),(218,792320314938127971691268382745),(221,12987084341976315977751),(223,13134568226422339739683),(228,13134568226422339772457),(234,13134550210372683866117),(235,1338767792904755849467804898082820),(236,972895731307806873),(241,8523265045302850273414),(250,126455515512999),(253,9335137999115062558934),(258,1148550411634155686),(261,14499438098204019703812),(264,77078356138428426079625350),(265,1035946675981058201),(266,37782658542155949037592629),(268,70126146975193351178231944),(270,1153061708514549982),(289,140203907670185),(292,13134644787616005070889),(295,5172611208272136889305138092810385),(297,38690238422648850718826569),(299,65804493423953156501789388334552334396),(301,140754602549415),(304,9445818464107210014865),(306,911162558709718158708312498217),(307,1148544912935362672),(319,77380587534779240031101128),(322,1053963823134769180),(323,9408879926765283516582),(324,1085464828318040198),(325,1085473624947933318),(329,38690238328050166048137252),(332,127008962560169),(334,77077544360057903294578822),(336,72846303856298712361926790),(338,7464558150666243587835597542785072),(343,1153061707440677054),(344,4722852928810784325668),(347,69823915691448472776024249),(355,14020088499304699273276),(360,137487037547788311558150771558505498329092),(368,131954817966121),(371,118761685459076),(388,1139538264442904745),(390,127008962322564),(395,125357748265065),(399,140203907358895),(403,14794640053176776130566),(408,1153061708313092311),(419,4722929483406306148372),(420,117111344275605),(427,1081411),(428,207996898847158477818741964804),(430,13221544068),(431,1630340),(434,869290396399902854),(435,65305546110558776927524043133746167844),(437,11953868503918762827780),(438,11953940561512800755716),(439,8153969840668728033312),(440,131956697792617),(441,1062976521022054601),(445,56496895906919126270003831472390897749),(447,954875284611965060),(448,1026932878649892996),(449,574473094970082794893887996036),(451,15436677319),(453,14362935495),(455,1081423),(465,1062975419295572101),(467,1062975420436422789),(468,8560226109437932273733),(471,1148548761561784510),(474,14942340130748496445506),(475,8523395679932774949014),(479,38690238328064459900624916),(480,77077802691061419808702615),(481,15771680900),(483,1153060608197533901),(485,9408843898517953052806),(486,8523265054100017062022),(488,11274756121),(490,9445818464106203160752),(491,1693423833534963753),(492,8412688192242478907524),(493,130306423758996),(498,309076906188503536853680909782413807514952707080437766),(499,6789181034780523896965),(504,792320314938272089629398597649),(505,792320314938127972791786840109),(507,1031443076219084933),(510,99135754568056224505536520),(515,196271416344632),(521,1040435978869874838),(523,1004400035360940166),(527,12544348973407935168532),(531,316950432826279970764531105845),(557,1144046262788374702),(560,7969961814928219381910),(562,316950433158379923533862666300),(564,1144037465621479582),(571,14020102025497146785821),(576,106390195001530326393815069),(580,176480207044664),(606,192420910940190),(616,201218077835310),(632,38690238382116451589136425),(633,95668115996730),(634,122060220711079),(651,1878060425221546052),(654,12953575568),(692,2877899262524307783696),(693,4237311747681449916591401668566320081977720838),(696,1148547110347825247),(697,1148547663124029610),(703,128453091209503357958488112),(705,7140274777202683384149301371969566),(732,111225344855152483302383633),(735,1153061708111528111),(736,193140408490553001469529890820),(741,9445881516149850636422),(746,4169401060404647886880),(764,118211795796121),(771,563012082606768184),(784,62870636635070971071570060),(819,14610172612439680614406),(821,15089787958356128956422),(822,2596457946921626782605488106635296),(823,1391681011582730300),(825,3449173),(826,3547417),(829,3252489),(830,3350793),(831,3219725),(833,14351918195407746891782),(834,14462598659850004201478),(835,1878052727834763290),(837,3481929),(838,911162558709718157057434427433),(839,3481969),(842,3186967),(843,1603343596529229865),(848,3449113),(850,3514697),(853,3416349),(854,3547421),(866,3547433),(867,990879889489035291),(869,3547437),(874,3219781),(878,14499618272979467206722),(885,2892097),(886,3547457),(889,11275370536),(890,3252549),(895,1481743658012942404),(898,14352044320389790793794),(899,1884292),(900,14610298737421724516418),(901,1753220),(903,792320313167218020418461048849),(906,14228160596),(908,1081396),(910,12885983296),(913,9408974517204221091964),(916,15033466976),(920,3514721),(922,1697914240901873700),(924,3121509),(929,141303418986592),(931,222108798763054),(935,39896249300876425257156612),(937,3023201),(938,1053965472738410592),(946,1148547113166889158),(948,99136086609449551411879961),(949,792320313167227029267520266281),(952,8389140541),(957,792320314347832162433349648415),(958,2292174757820739162940200003551238),(960,1053962173263904832),(961,128657491853364),(967,9335119983066211024940),(968,732891937394475107832152924165),(969,316946804904938326380119359513),(972,1153060609002799277),(973,128657491853370),(978,855785095411523737),(982,1058471818124632198),(984,9445746397716004733009),(986,123314344747336099095494722),(1011,1026938374327705637),(1031,1053968221517553861),(1046,1445708812404367385),(1100,316932297278594119515404238868),(1109,9445602261634053832838),(1139,6004321182858131810604714710810632),(1173,1031445275444158665),(1175,911162558709727165907567681584),(1177,1531277205727518740),(1179,3416373),(1185,2150158270771006118228631549427716),(1186,3416405),(1187,31060032041904160412696564435997506873484902563856),(1193,3416445),(1194,3121473),(1198,3984965149814021595204),(1200,1053962173263708200),(1203,11363464596172608741417),(1206,14020102025496744132637),(1208,1947304459941199242945950717706246),(1211,3547445),(1213,89464347826477860678557704),(1215,792320313167218020418461081625),(1216,1071983720276500646),(1217,3449209),(1218,792320314347832162432544219161),(1219,3121521),(1220,316950432973853920605495336985),(1221,38690238350587408054452256),(1222,732894658104826097096957657113),(1227,2150158270771006118235229424582662),(1228,77380144857964063808299177),(1229,1139541013222342768),(1230,1081402),(1231,3449189),(1237,140754468774061),(1240,508942496181854240),(1241,11363577191111498047513),(1242,140754468872365),(1243,3416421),(1246,1531276106215890964),(1247,38690238400122054005465113),(1249,106114617516182),(1250,103065095572752086300434468),(1251,84628312547162811229478932),(1254,139103590645933),(1257,106390194929469983778119705),(1259,1040450275608436886),(1260,1531274456545304595),(1261,954846687443263509),(1264,140754468577477),(1269,8117540287062857556101),(1273,94562362564661),(1274,131956428775489),(1277,1135035763589218428),(1279,1139529467276009625),(1280,1153061707440644286),(1281,1148557008301646014),(1285,1062977070777934025),(1289,1693423833534890025),(1290,31435797858561011640344612),(1293,140754468692181),(1294,792320313167218022068265541673),(1295,911162558709727164258098479149),(1296,186922681606164),(1297,792320313167218022068265410585),(1298,11363487115820214427684),(1299,1040450275608436889),(1300,911162558709727160407928733737),(1301,140754602934465),(1306,109962438172777),(1308,1071984270166909129),(1312,77380587593335932066791632),(1314,7969952807728494854277),(1318,4103740032122009151548026718882931403208859656),(1320,1697927436652347452),(1321,9445602264932320223377),(1324,1139531116543770772),(1329,4722834890219999109140),(1330,1040457422434017446),(1332,1693422186348159032),(1337,1044961018638311557),(1339,3088665),(1340,38689463402654638174027796),(1341,1585337444088799264),(1342,14631002263),(1345,1153060607593390253),(1350,10330559516384881221640),(1352,32644834507258870775586852),(1353,84627500849882925092773908),(1355,102762421346442267177754649),(1359,118761685827737),(1361,792320313167227029817275949081),(1362,792320313167227029267520135193),(1363,106390195001530327400783904),(1364,693275741587213894793495289881),(1366,1085497268072390820),(1369,31435650271097623081779229),(1379,869292046472691846),(1381,792320314347832161333569462289),(1382,1139541012483776624),(1386,14020102025498287677499),(1389,14020102025498623443021),(1392,11363487115820214427668),(1393,16980344941),(1396,106390195001530327535001632),(1397,16980475997),(1403,3394583748519991353364),(1407,3088753),(1409,141304224292960),(1413,1697927436652216380),(1414,106390194929469984516341791),(1416,14020102025498623385677),(1417,1139539363417530426),(1419,89464347826477860678582277),(1425,4612122918172334858281),(1426,911162558709718157058575507504),(1429,126457259892841),(1432,11363649243757330898964),(1435,1139541012482785324),(1437,140200551514246),(1440,140202833797273),(1441,1139541005369638964),(1443,9335119983066211024996),(1445,1080992568060772464),(1448,37782916774041237798166564),(1452,8560284664479895593158),(1460,871615573388927377847441686558),(1461,14020102025497549692988),(1465,10330847748410300375048),(1466,106390084249006641368277017),(1467,7464558150666243587835597811417168),(1468,1153060608667246805),(1470,14020102025497549643836),(1473,8892375604548789969060),(1475,1085496718383702182),(1476,1035933478955130929),(1478,7969822190145161576581),(1480,14020102025497549430813),(1481,1148550411634614487),(1482,1693410638858502200),(1483,4381495706021261492624337459609732),(1484,107598382910851808959569961),(1485,127008023060633),(1488,1148557009375518910),(1489,15100747834),(1492,756640475620220968),(1497,1661898639633383516),(1499,138550008324155),(1501,4381527881580474638803196443402300),(1502,309519165960682791220285775897),(1503,8032775076166156745495489735573564),(1504,127558718095429),(1506,1153060608667132061),(1507,140754468823269),(1508,1040457421292904614),(1509,117108525670452),(1510,1040449724912836774),(1511,127008023060649),(1513,1153060608600146093),(1514,140754468823213),(1515,1031443076219478164),(1519,228707009364024),(1521,4415983132008337702685806902937016710415499270),(1522,1693423835615338537),(1524,114852675792878126511005756),(1525,23575750718060684598444038),(1526,140754468872427),(1527,16175194347),(1528,9445818464107209556073),(1529,1878071421747167324),(1531,1031445275242299525),(1532,140754468741277),(1533,1697916440126726212),(1534,1531274456545533977),(1535,17181941965),(1539,1080956273908154417),(1541,126459138351141),(1542,12885368873),(1545,9777071615334374490116),(1546,316950433158339367494494887977),(1548,594278926524985054308566835256),(1550,125355600715828),(1552,114852675792884723245228092),(1553,1153060608667295901),(1554,96718788228421268288176153),(1555,720662262378037341),(1561,16979435613),(1564,14020102025498623180845),(1575,1148550411701772454),(1578,792315780876008606474164346905),(1580,792319407653467451461468618784),(1584,106389641527147772022104096),(1590,12752191623),(1594,140204713058533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2368755 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c2ba84b916ed 0x6e41b0841b0a42 0x1a3c1f882a900f6 0x1bb44bb86a50e62) (w 0x1d8c3b0875f01a2 0x150c1fd85fb14c6 0x2ea440b8b9b1022 0x104c41080030146)) (q (w 0x140608ba101da 0x11240ec40a78592 0x1ec1b08363102e 0x1a940ea8ba907e2) (w 0x1d643b086ed136e 0x20441fd85fb0ec6 0x29c40e85371736 0x202c410881b0592))) (q (q (w 0x30400184131742 0x2c05080ed000a 0x28d41088820814f 0x205c408803b0a86) (w 0x204c06080a31736 0x326002877f101a 0x185c0bf836f04fd 0x2e6c21e87e51022)) (q (w 0xec40b844913fe 0x203440980ed0a6e 0x32440e82c90efe 0x1418880c11012) (w 0xe041598a4481ab 0x11240ec8b9b13c2 0x28e440840e381da 0x205c01d85350a7a)))) (q (q (q (w 0x20842e3863d01c6 0x2024064881d01aa 0x204c406877f1036 0x28400580051016) (w 0x32606080a70622 0x3560f880f90619 0x11242fc8a4506bd 0xf9c4ce40e381da)) (q (w 0x83a07bc82909e6 0x6dc131874f00b2 0x2d40dc80150482 0x2b84171833907e2) (w 0xbac0a382e5144a 0x1bb44bb83f301ee 0x17ec3ab8763014a 0xdc200ac2c9062e))) (q (q (w 0x20da07bc535189e 0x2cec50a83e703a2 0x1ca4484800706c6 0x30403988f11186) (w 0x164150407383e2 0xb7438a88f7000e 0xe3c01d899c820f 0x21da016c357005a)) (q (w 0x238c45887b30076 0xb400380590542 0xb240398015020e 0x30419183250622) (w 0x1ea00ac1f105ba 0x20ac1fd85850dfe 0xa8404983e71122 0x3402c83631676))))) (q (q (q (q (w 0x1c74440888d000e 0x3dc00a88871116 0x7c45cd80d501c6 0x29c19280c905ba) (w 0x1406080030142 0x30400580390016 0x16c31c87c88017 0x18e447e402d8fb2)) (q (w 0x18e440d40399112 0x154c09c405b9016 0x18d438e8891000e 0x2e6c07180730c72) (w 0x16c16e841301aa 0x17dc002803901da 0x18d440d40398bea 0x1b407684131042))) (q (q (w 0xb401c8063063a 0x30400280030016 0x294c1e5861e8017 0xa7402f82a0805b) (w 0x104c636890301d6 0x206416e80c10066 0xce00187d7000a 0xe2c5e4815f11fd)) (q (w 0xcc188886f0156 0x30444482c90602 0x25c48280030fae 0x1440c81f10016) (w 0x18841fa846480b7 0x8429a85bd0b02 0x2740ab826711fe 0x35438581a700aa)))) (q (q (q (w 0x264075829d079a 0x16c18e841318da 0x25c40c82dd03e2 0x30400187d7120a) (w 0x205a010c00b000a 0x1d640518953058e 0x150c30385fb103a 0xb1c23d81a280b7)) (q (w 0x2084051854b102e 0xc045cd881100b6 0x1400187c10592 0xe7404d804c80b7) (w 0x180c5df850b0cf6 0x254c35282a903aa 0x1d841c28977136e 0x17ec2fc87630eb2))) (q (q (w 0x207410a853d102e 0x1f045cd881100b6 0x1440688130006 0x2b202dc3010592) (w 0x1cc41bd84df0a4a 0x20743b787730ce6 0xfec23d82530c0a 0x1bcc4108811102e)) (q (w 0xbdc0368b9b01c6 0xb04636880903c6 0x16c405831d05b6 0x1f04411881b01da) (w 0x2c00280c10006 0xb1c3ea405b8042 0x17ec3ac806912a6 0x1f3c2e387df0a86)))))) (q (q (q (q (q (w 0x1f640608a651302 0xb2400580030fc2 0x181c10287de80c7 0x6416480630fb6) (w 0x30400187e10f92 0x16c0f880210016 0x94c150889080c7 0x2204443800700b2)) (q (w 0x222c449871d111a 0x2e6c07180f7002a 0xb74209832501aa 0x2c060806301da) (w 0x5602d81f10042 0xfec23285bd0781 0x1b403387df0b02 0x1f843ed87cf01ee))) (q (q (w 0x3b40808bcf0fb2 0x5418e82d90582 0x304001805b03e2 0x206a00ac0210016) (w 0xc7420988230c56 0x54041803901da 0x1406080030042 0x113421e400b8016)) (q (w 0x1f045a08818802b 0x2c00280c10006 0x114c24d827e8043 0x2e8c055838b1792) (w 0xc3eb80330622 0x840f888890c6e 0xe6060800b0c7e 0x67c25186c705c9)))) (q (q (q (w 0x33c3ab87f7014a 0x23bc53185fb0172 0x150c0a982c90072 0x2c5d180ab1182) (w 0xc3eb80330622 0xe601088890c6e 0x23fc01c86071209 0x2e8c055838b1792)) (q (w 0x7c431b80330622 0xb2400187d70042 0xce005888902a6 0xe60f885c702ad) (w 0x294c63680eb0539 0xcc18e86470826 0x1f5c16e80391206 0x8400580c10006))) (q (q (w 0xdfc15980f88067 0x3d40b2861f078e 0x7c42618bcd0c7e 0x95c33d804c8073) (w 0x106c23a839d0136 0x1d844a986a50c0a 0x298c2fd80d10eb2 0xe43f0803d0faa)) (q (w 0x1402b8bc9070a 0x150c16487cb0fa2 0xcc0608bcd0f9e 0x18dc01081f10016) (w 0x309a002c0030f92 0x10743df811702da 0x2e44ed82e50676 0x298c05286ed128a))))) (q (q (q (q (w 0xbac3ab87630eb2 0xc441b187c70bf6 0x18fc07a8a010faa 0xcc0608bcd0f9e) (w 0xc01081f10016 0x6430340398592 0x143ed80390fc2 0x2f343e785430c6e)) (q (w 0xb2401081f10066 0x28aa002c0030f92 0x143ef40198c8e 0x130c00c8b930006) (w 0x16060800b0066 0x130c00280ed0029 0x1600580c10066 0x1ff443a817f1131))) (q (q (w 0xdd421780b901b2 0x240422485f9070e 0xb2400280030fba 0x49443a400b8c72) (w 0x1d8c05286ed12ee 0x22b43d785fb0eae 0x151431c82c911be 0x1ff200ac005103e)) (q (w 0x30540b1891d13fe 0x112400589131816 0x240413b801511ea 0x18e416480030fba) (w 0x146200ac005103e 0xdd42ab883b0b4a 0x17e4005838704da 0x207c00187dd1202)))) (q (q (q (w 0x2e00280151236 0x660028c75123d 0x6e41b085351705 0x260c154841d0bf6) (w 0x1dbc41d89770ce6 0x11ec1638b230eea 0xb2400c891d017a 0x5448d881f0c72)) (q (w 0x14447800b11ea 0x25dc51288748017 0x302c29f85fb0ec6 0xb2440f800b1226) (w 0x2e002888f0c72 0xe1c03283490221 0xb7407684490bf2 0x98c10c8b88802b))) (q (q (w 0x44c05c816d1132 0x223c032855b0222 0x223c31c82c90426 0x2c07682dd10ea) (w 0x1448080030fba 0x1ec20d84de8033 0x1cc427a83f10972 0x1d8416086ed0d4a)) (q (w 0xfec18880d10ec6 0x231c01d8a630bf6 0x642278b2b070e 0xb2446f88ad0f5e) (w 0x21d417581f70c72 0x23d444780ed05ba 0xc3ee800b002a 0x84a00cc0051202))))))) (q (q (q (q (q (q (w 0xb74076811100ca 0x19cc5e0841c8043 0xb1c149876f0372 0x156463a891d08f6) (w 0x18e416480191236 0x223c48f887505d6 0x1f74005801511ea 0x6600289010006)) (q (w 0x25dc1f882d10551 0x34406187630dda 0x298c2fd83150626 0x22b43d785370076) (w 0xbac31c82c911be 0x5447a888f10ea 0x240400187dd0016 0xce00280191226))) (q (q (w 0x35c032835f0705 0x14d429e87fd118e 0x2e457b8a6308fa 0xbac31c82c90042) (w 0x5447a888f10ea 0x240400187dd0016 0x8600280191226 0x74431e89b51075)) (q (w 0x85429e8a15123a 0x8422788c706c6 0x6448980331236 0x21d4175801511ea) (w 0x247c44782c90016 0x1448080030fba 0x1514213891c8017 0x96c48d86270c82)))) (q (q (q (w 0x207c0fa82cd063e 0x38c47a88750582 0x2c48f831d05b6 0xc3ee890101da) (w 0x11ec1df4015800a 0x1904085891d0172 0xb402c83650c4e 0x38c47a80151386)) (q (w 0xb6c63688750e0e 0x3b448f800b063a 0x1448080030fba 0x1f745a089008017) (w 0x2c485891f0006 0x1642f8003800a 0x2172005cba9100d 0x209a00ac771017a))) (q (q (w 0x664f9884305da 0x110a010c35f0885 0xb4c403402d88d2 0x2a442140338592) (w 0xee2d387828073 0x2aca01bc03700c1 0xb02026c30304da 0x42a02bcc6d01fa)) (q (w 0x24202dc05f0336 0x35c02d810b031e 0x1cc43b0405b80b2 0x1860f6820e80bf) (w 0x16402d828103ba 0xbac3f44063800e 0xbbc01c406585de 0x19e345875e8073))))) (q (q (q (q (w 0x1a61ec8029085d 0xe02036caeb09c5 0x2c5c02740238046 0x3184375833c809f) (w 0x39c609407384e6 0x16cc308407b80a2 0x139a049c4ab0107 0x184204bc47907f2)) (q (w 0x16cc3c040998b5a 0xda42e081048137 0x12ac04c40a18836 0x28e3988b748133) (w 0x1a12018c03117d5 0x11d430240a78302 0x2f6183896c8157 0x182a060c273143d))) (q (q (w 0x255405e40c3893e 0x3264bd88e6817b 0x1432067c49f1505 0x5cc05340d186c6) (w 0xd8c29c850c814f 0x16c42ce878281eb 0x60413d833e81ef 0x271c4de894681f3)) (q (w 0x5e406380fe81fb 0x9ec0be83408203 0x4362a28206820f 0x8a089c30910ad) (w 0xca400a402387ba 0x45e24b89cc802b 0xe208ec447144d 0x18e41eb4039824e)))) (q (q (q (w 0x48e31d83f0823f 0x202dc00700b5 0xb5c3c9400183ee 0x4a60038138824b) (w 0x512003c00701bd 0x18ec03940df8c6e 0xe6194803880e7 0xeda06fc2d301bd)) (q (w 0x214c42c884b01da 0x14d429b81128263 0x2a43f44113904e 0x4ce2d48c228153) (w 0x2ab428c802906b9 0x2dc07f41398a96 0x4f6001885081ff 0x21720a2c55d0be1))) (q (q (w 0xe24429414785fe 0x4cc413414990b2 0x51a099c6490fd2 0x4cc42d4147860e) (w 0x128c32487988267 0x5762428c2082a7 0x8d4119801300dd 0x265c2b5870e8027)) (q (w 0x254c055807d02ba 0xb543b187590dda 0x2804429406f8c5a 0xada0afc3110c86) (w 0x215c42580d50896 0x17ec29b854310b2 0x211c3c2884d00de 0x1bc18a884280df)))))) (q (q (q (q (q (w 0x1be42d8245180e 0x215c42581490531 0x14dc2a18859100e 0x210a0b1c5fb0a8a) (w 0x57436e80a70626 0x254c1a080ab00fa 0x58c3b187590dda 0x213442984c300de)) (q (w 0x57c42d88470f0a 0xc316877105aa 0x21642e3862480df 0x210c178898b0972) (w 0x11ec31981850622 0x28a053c06f10aa 0x58c30f87610972 0x3cc0538c190cb2))) (q (q (w 0x17f418884190652 0xb5403788550c66 0x2162037c0050006 0x4421140a39742) (w 0x41425e8ae90b82 0x29e19387271266 0x242a037c06f10b9 0x32c2e0415f8c72)) (q (w 0x28c42d41658206 0x59449940a38622 0x138c4ec84bd0062 0x28428641658baa) (w 0x12f442b8ae90aee 0x11bc23887b5139a 0x209c089872b02ca 0x1cc40918c550cd6)))) (q (q (q (w 0x1bb433a8945136e 0x201c3b187590ec2 0x28c31d80df02c6 0x1e144238855030a) (w 0xc4c1888a03109a 0x2860378843062a 0x214a051c63f17f1 0x169c5e240a18142)) (q (w 0x16e461984e682cb 0xfd42bf417d87fe 0x3063a680c08303 0x12ac27185710f05) (w 0x44c005418f88de 0x21620cdc2ed0a8a 0x167c308818f0ae6 0x1d8439880930f06))) (q (q (w 0x214c501885502c6 0x16f449788568347 0x117c1d78117132e 0x25c0cd817d0346) (w 0x1d843af87310d1e 0x93a0bec85b02c6 0x16a414b861d0116 0x2b20d1c63d0b96)) (q (w 0x68c0be40ad8b7a 0x210c18983150032 0x284196832b065e 0x211c3c2884d0f0e) (w 0x1bc4298a0310aa 0x194421406f8622 0x139a037c0a100de 0xb5403740a187fe))))) (q (q (q (q (w 0xea2037c0050006 0x2ac2b5417d807e 0xcec19c817302ba 0x1514244833882e7) (w 0x1bc0a741a384ee 0x168c2ab85e8829f 0x6c60018858835b 0x1d64376895302e5)) (q (w 0x2e4c42941738ec6 0x5ca0dec1b10006 0x211c42d816300de 0xc316884d0f0a) (w 0xc42a4173837a 0x53e0b9814f037b 0x53c0b9c00310b9 0x11bc57180d0829f))) (q (q (w 0x3460c28c610a72 0x266c5a385971229 0x1d542cb890c838f 0x64c3d885e08397) (w 0xabc07d83230b7a 0x53a0eac4a30982 0x2e1a051c7e90146 0xcc460e878303e2)) (q (w 0x14d442c85c70162 0x1ba44c185fb10a6 0x59442a86390676 0x1fa40a7806f10b6) (w 0x2c60518855030a 0x1ba44c1863b02c5 0x2c431d81638676 0x1bc0518855030a)))) (q (q (q (w 0x216c0c281628147 0x189c31f863d10aa 0xc0a7806f0146 0x2f419d40a385aa) (w 0x169c06140b18c5a 0x30e2cb8572817b 0x130c090c12108d9 0x1bc058414f891e)) (q (w 0x28c39180b182f2 0x28c0588921120a 0x280c192814e82c7 0x2415d8020829f) (w 0x130c501821d029e 0x58c4808021817a 0x56a0a7c0a3024e 0x171c30d84c117da))) (q (q (w 0x49c05e8021029e 0x482010c1630146 0x17345ff8b4b091e 0x280c30d83251236) (w 0x240c05181270986 0x4aa010c1630042 0x1fc04a80e9016e 0x1bdc34a867d00a2)) (q (w 0x150c29b836d0de2 0x40408285fb0022 0x1a844c184231442 0x1b9c37486ab128a) (w 0x8431b81a30676 0x28c063817900de 0x1fe416833a8043 0x5e4037809f121e)))))))) (q (q (q (q (q (q (q (w 0xf5425740958162 0xcea04fc61908ce 0x2de0bc806f02be 0x28a05ec82d1215) (w 0x2de05180bd016e 0x1bc48689f500fd 0xcc447e407f82f2 0x27c30585a70396)) (q (w 0x2dc5d085c70c36 0xcdc19d82630c72 0x5e4093806f0832 0x28c010807f012a) (w 0x21c44d9885480ff 0x1fc373882d126e 0x215203fc0a30042 0x18dc001833b105a))) (q (q (w 0x5e4037802100fe 0x275a010c2d50146 0x247448288cb0896 0x3941ca88550c7e) (w 0x108c08081050bf6 0x20b44a286a11306 0xc19d86e70dd2 0x8431382d50162)) (q (w 0x28c063817900de 0x18f44da4021800a 0x1e3c2cb883c80ff 0x6ec0184095959a) (w 0x27e00a80208063 0x1e0c27184b90439 0xbc05340a390aa 0x29e0018826805f)))) (q (q (q (w 0x158c2cf80fd00d9 0xbac43b406d94f6 0x8a4093813302a6 0xbac42a40b18032) (w 0x2f631c80b790e2 0x1d64237894517f9 0x21dc5ca863d0f32 0x27c00c884301c2)) (q (w 0x2fc42fd40e98042 0x18740b48983011a 0x28c2e2821d0e5e 0x11bc25584970f06) (w 0x216c31e85a90f32 0x6407482eb0f0e 0x2f4010809f0162 0x28e04f80210162))) (q (q (w 0x177205ec0031085 0x1a3c2de81930f62 0xabc3af80fb0646 0x1e1c3c185fb0982) (w 0x15d405e82eb0336 0x128c0678bd30c26 0x2f631b80190c7e 0xbc00781c300f5)) (q (w 0x15d443980f5055a 0x1b45898611139a 0x21a443187891362 0x3e44db897714f2) (w 0x1d644a28675151a 0x1d843988097019a 0x1d8c376833f04d6 0x18dc03780e1172a))))) (q (q (q (q (w 0x8400c884310e2 0x63c03a8b3a801f 0x27340ef823b047e 0xbe3c385af022e) (w 0x82c1b381b70299 0x1442e0867901ce 0x29e408284230022 0x1d8c33a8757014a)) (q (w 0x17ec3ac89b7128a 0xf940a882e880f7 0x138c27381b70bb2 0x1434287841b03ae) (w 0x117c03d80bf0196 0x8a42ba859f0f06 0x294423884d0f0a 0x1a3c3ac89b70eae))) (q (q (w 0x17ec3b087310ebe 0x19e425d86dc80f7 0xc408180510b82 0x1e0c2b1806d0196) (w 0x11bc24b89d909c6 0x24c068807b0c22 0x19d4423884d1362 0x3e43ac89b7128a)) (q (w 0x9ac3b08731012e 0x17ec3b186ed067e 0x1bc01082eb0336 0x98c01788570c6e) (w 0x1d843768731067e 0x66c42a85fb0ec6 0x2c05e800f05d6 0x1bc05186371362)))) (q (q (q (w 0x2e0108019013e 0x13043af818109f9 0x5b4070879b172a 0x752007c333066a) (w 0x1e1c3c185fb15fe 0x15d400782eb0336 0x33c0588bd30c26 0xcd400c863f0946)) (q (w 0x2c0c280b70666 0x2a2005c09f0042 0x84194800b0072 0x2ef2005c00505aa) (w 0x3162007c84b0b02 0x1ce42884021830a 0xb5416987c0805f 0x202c16b87c88063))) (q (q (w 0x22c11340318062 0x1b60f7828680a3 0x1a5a037c58f0c05 0xc422407b933e) (w 0x5fc18183408127 0x74417982a8812f 0x28e00187c4813f 0x265a054c4110be1)) (q (w 0x26a058c27904d2 0xc3c3409b8b3e 0x26e04d882a816f 0xd7205ec00310a5) (w 0x69c1aa40bf86ee 0x3465c68b96819f 0xdb2070c5530139 0x26dc12440e9802e)))))) (q (q (q (q (q (w 0x1ba07ac53f17be 0xc6c0b5406f860a 0x274a07cc355069e 0x271454b40fb88fa) (w 0x40617c8c3881fb 0x1802090c5890d19 0x18f4305412b88e6 0x536224842c8267)) (q (w 0x53e1ff82790bc9 0x5462c7866f12cd 0x17a20a9c5c70361 0x18bc129415f8b2a) (w 0x5962a581b082c7 0x6c20c0c52b0361 0x14cc0d8418f8a5a 0x66e2a881b08327))) (q (q (w 0x6c20dbc54d0361 0x154c0d841bb8aaa 0x72e0f881b08387 0x6c20e8c5cd0361) (w 0x14940d841d58ba2 0x7662e481b083af 0x6c20edc3890361 0x29940d841df83e6)) (q (w 0x79e3b281b083c3 0x6c20f5c3730361 0x2e6c0d841ef9742 0x7ce5e781b083e3) (w 0x6c20abc1570361 0xf40d841298252 0x78e0f181b0807b 0x6c20fac4130361)))) (q (q (q (w 0x3540d8409d813a 0x7de1e681b081ab 0x6c208ec11d0361 0x30c0d841398272) (w 0x7f612181b08187 0x6c2070c0e10361 0x1134016406d80da 0x177a016ca9f01da)) (q (w 0xc38c41b184e2 0x806223843a83ff 0x242102c00310b5 0x2dc20b4091816e) (w 0x82605b828a840f 0x2cea046c0b70119 0x2dc1e1420b816e 0x4d605b81348423))) (q (q (w 0x2b1a109c0b706b9 0x2dc4554215816e 0x86605b8288842f 0x5aa10dc0b70f59) (w 0x2dc0f1416b816e 0x87605b836483c7 0x4e20fbc0b703ed 0x2dc05f4139816e)) (q (w 0x2de05b80f8817f 0x3e61aa829f0a39 0x82a110c1cb0581 0xcea112c61d04c2) (w 0x29620b8c31502e2 0x54c30d42278172 0x7be18881ee8457 0x3420cac1950411))))) (q (q (q (q (w 0xa0404840d181d6 0x16b40f5422d851e 0x8be5f78a4083d7 0x6f2118c4510379) (w 0x191c0de41a5834a 0x8d631f81bc8467 0x6f211bc6490379 0x13a40de423b8936)) (q (w 0x90625181bc847b 0x6f20cfc19f0379 0x190c0de4243893a 0x92624f81bc848b) (w 0x6f2126c4a10379 0x102c0de424f8932 0x95e26181bc84a7 0x6f212cc4c10379))) (q (q (w 0x13ac0de425b898e 0x98620681bc84bb 0x6f2133c4570379 0x11140de426f889a) (w 0x6ae0d581bc84eb 0x6f213dc48d0379 0x6640de427d891e 0x65e0cb81bc8333)) (q (w 0x6f20d4c1a90379 0x13dc0de427f8a02 0xa2627d81bc850f 0x12ca0dec4ff0379) (w 0x134c0d9428b89a6 0xa3e26984588367 0x2da0d6c4090359 0xbbc0b840b785b2)))) (q (q (q (w 0xa4616f80e082e3 0x186a149c23b0c1d 0xc426429784ae 0xa2405782868533) (w 0x76e0ed8200815f 0xa1a100c1b71415 0x2a4a127c253049e 0xb5c509428785ae)) (q (w 0x17e02f84e2853b 0x9fa150c5431021 0xa642e042a384a6 0xaa614c8666854f) (w 0x1a0a155c2990e11 0xa6404242ad8532 0xabe14c8684810b 0x19aa159c299064d))) (q (q (w 0xa6438242b78532 0xafe14c83b4857b 0x25c2165c299132d 0xa643da42cf8532) (w 0xb7e14c8be285a3 0x250a0c4c2990311 0xa6405842e38532 0xa6614c85688163)) (q (w 0x2c92113c361044d 0x18b403b42e58c76 0xbbe36a836a85db 0x18dc182858914a1) (w 0x57e5f7815e85e3 0x46608c80bb0259 0x2f92096c27b1255 0x22406842f38c5a))))))) (q (q (q (q (q (q (w 0xbd610c85f081a3 0x17ba02fc05f0bf5 0xc1c55142f7811a 0xeec1e285b485fb) (w 0xc0617d847685ff 0x182a184c3150ef5 0xbe4301430d8492 0xc7e12a85be862f)) (q (w 0xeaa192c2590455 0x182a193c3ad07a6 0x18bc592432b8476 0xcc613085e8865f) (w 0x2d2a199c26104fd 0x187a19ac24904fa 0x65c04843378416 0x1b400241978352))) (q (q (w 0x7d407580ed0122 0xb741a5406d8a3a 0x6a603681a703ee 0x116c08580250421) (w 0x55c0d4831d0576 0x7dc14881cb05ba 0x22e03681a70116 0x941af81350059)) (q (w 0x3b40fa810b063a 0x69c04482dd0116 0x83404e402d80da 0xb60fb82dd005a) (w 0xb4107805903fd 0xb616e81cb03ee 0x18202cc31b0f49 0x8a400c40618502)))) (q (q (q (w 0x21c031899c80db 0xb7407688430032 0x640318718810f 0x3b404382eb00ca) (w 0xb4049401985ba 0x7d200cc01900c7 0x1a032c0bd01da 0x19407682dd0572)) (q (w 0x9bc17380bd04de 0x1c1734087817a 0x2f407682dd0572 0x72c0c9400780ca) (w 0x110c032885f0c32 0x22600180bd01da 0x1ca045c0030fd1 0x1fa4413817f08fa))) (q (q (w 0x82c19183e700b6 0xc42d884b10a2 0x19418880870892 0x4a40e1801900c6) (w 0x2240e582dd06be 0x2f40768007089e 0x7a003c00310be 0x58423640198052)) (q (w 0x28a405684de803f 0x664104402987f6 0x16e3a1834f069a 0x2c32031c29b01c1) (w 0x44082406582ea 0x432008c36b002e 0x61c050404f809e 0x21e118812c80e7))))) (q (q (q (q (w 0x1ae087806b0221 0xaba044c1530449 0x10ea04ec177030e 0x163c18b40a184ea) (w 0x38623d8bf2815b 0x1fa2086c2550c39 0x165c01d410f9796 0x44614a80a68077)) (q (w 0x2144094c00b0f89 0x4d623d8600825b 0x29a0abc217014d 0x11fc56d41618746) (w 0x215c29e884a82ff 0x64e0cb81bc830f 0x4b613382310259 0x66631a877d0bb9))) (q (q (w 0x18220d3c30f137d 0x4862c48121130e 0x6a63eb800b11dd 0xd7a074c0e90839) (w 0x45c05341f58012 0x2d0c31e8088822f 0x1c01941f790b6 0x8ac12b88528417)) (q (w 0x82c3e2420d846e 0x83442d420b85aa 0x18e431b885f10ba 0x82c106c5fb0c5a) (w 0x216c0fe88068423 0xc9a0fec5430a92 0x2fc38c8b5913d6 0x111c26481e70f06)))) (q (q (q (w 0x7f442581db0292 0x84429a885f017a 0x212c0f887c4817f 0x2fc42881fd0016) (w 0x82c106885f017a 0x64e1308192817f 0x79e2f282470bb9 0x29a0fec5a5014d)) (q (w 0x101c34b420d939a 0x18dc03d80c08423 0x85e05783368183 0xaa2060c4d10181) (w 0x48c18482df04d6 0x8c613880a6844b 0x177a0d8c6350361 0x8c62ba85af0462))) (q (q (w 0x29a123cb6909c9 0x9bc14442398472 0x15b414b890284ab 0x8d4306860f066a) (w 0x774053426b9246 0xa062d780a683bb 0x29a148c5a9014d 0x8fc05342958b32)) (q (w 0x88e1148222847f 0x29a0f2c22903c9 0x1e4053428d851a 0xa5e11485b680f3) (w 0x29a14dc2290b75 0xa0c05342a98b3e 0x1d603a80a68507 0x29a046c08d014d)))))) (q (q (q (q (q (w 0x8a43f34215842a 0x86e10d80a68573 0x29a03fc07f014d 0x8b405342bb97aa) (w 0xb761d380a6845b 0x29a16fc9ab014d 0xbdc05340838106 0x8a61148bb685cf)) (q (w 0x29a030c061014d 0x240ff40a781ee 0xbae12c896081ef 0xd320cbc25f032d) (w 0x55c10e83190506 0x2143a3415785b6 0xd43b48188810b 0x3360668b308313))) (q (q (w 0x97e5b58acb0595 0x12604080490191 0x2b2040c3fb0741 0x7041ac40ad8c5a) (w 0x706287850d03a6 0x180a0e9c1550205 0xbec302428385f6 0xc662a3832e85ef)) (q (w 0x22a18dc2490105 0xfec09041a5834a 0x9c42c483188647 0x90e121808a8633) (w 0x137a06cc0d90115 0x67c04543278ea6 0xbae2d382ea833f 0x8aa192c3250009)))) (q (q (q (w 0x8dc002808905d6 0x98429a8237045e 0x14dc102853d1022 0x201c019809e8113) (w 0x2024056877512ee 0x2df2044c0891046 0x77411c409f85f2 0x7453940ad845a)) (q (w 0x8b631e8004803b 0x17bc151810d040d 0x43611b85a70492 0x8be2cb825d0265) (w 0x17bc18f822305cd 0x8dc2e28597045e 0x171430d80c304b6 0x8dc11540c3846e))) (q (q (w 0x88c11e81328447 0x88c12b825903f6 0x9f410b41338186 0x7ee099823704b2) (w 0x85e0998237042d 0x30e0fd80c301ed 0x7ee405800b102d 0x94c10b81530219)) (q (w 0x30e09980c30492 0x12086c003100d 0x31442840c38186 0x181c42e40c5818e) (w 0x5861bc81608267 0x1210bc1df031d 0x8d4002422384ae 0x8be24a808a8457))))) (q (q (q (q (w 0x22a11ac4970115 0x71c30641438286 0x8de1228004838f 0xab437880110a19) (w 0xb9418a831307f2 0x61413b89850bca 0x26dc3b186750dda 0x1d7c34785b90eb2)) (q (w 0x14dc16a86370bf6 0x2874184825e8023 0x19fc10f80128473 0x2b2c50e809d0596) (w 0x82a009c34102ee 0x1dc4163409d8592 0xc05f875912a6 0x7bc3b5421f827a))) (q (q (w 0x2c3e28007100e 0x2fc3b186ed013a 0x81442e88430c72 0x7be09e885f043e) (w 0xb44009c57b0025 0xadc04b847108f2 0x48c13983390626 0x4c165423d8612)) (q (w 0xc4c04b81230612 0x3a2009c2730672 0x4c1d989330182 0x1d242a282250dea) (w 0x9cc19c8313056e 0x18e411e83090246 0x162c1fc85e48027 0x151411e80290026)))) (q (q (q (w 0xce40038311100e 0x1b442f81ef04e6 0x1e14423809d0c72 0x1b2c376800b0f8a) (w 0x1cc43ac89450ec6 0x2fc3af868f0ec2 0x160a009c843027a 0xec43b087310c72)) (q (w 0x25c03f8204812f 0x217c009821f10ba 0xc2450e82b30e4e 0x1bb431c8acb1086) (w 0x27409e80bf0ec6 0x2d406940978f0a 0x24cc20e8687002e 0x2643c14017928a))) (q (q (w 0x6fc14c4099822e 0x158c04c88570aee 0xa402780170596 0xacc34989b7108e) (w 0x15143c282ad0cee 0x15942f240178116 0x26626e82d10bc6 0x5c25c84d90549)) (q (w 0x68c55983110132 0x81460380df0a8a 0x287415b809700fe 0x2c42f83091596) (w 0x1e14423809d0c72 0x1bb410f885d0eb2 0x1d8439887630d8a 0x4f405f875f0d1e))))))))) (q (q (q (q (q (q (q (q (w 0x5e40380131086 0x212c429844f0261 0x2c3e284b90052 0x1cc431c875f0d1e) (w 0xa600280bf0ec2 0x25e0bb8315067d 0xd84285852110ad 0x15d40c681b9083a)) (q (w 0x178c2f28565010a 0xa418889b109b2 0x2514362878500e6 0x1a3c3b087310eb2) (w 0x1d8c37680970ebe 0xa631c809d017e 0x814039c07f0009 0x4f410f885d0052))) (q (q (w 0xa642188070026 0x14fc2a281f70009 0x1cc60340858a6a 0x201c04280130052) (w 0x4ea014c21f10ba 0x301c4d885e30622 0x1354002807f040a 0x18e425c802909ae)) (q (w 0x4c05f875f0d1e 0x87c42e8807010a 0x6fc14c804e8053 0x1df415685770cee) (w 0xcb42728ae907fe 0x1792027c6390626 0x13c4d884dd15c6 0x11bc238820d10ae)))) (q (q (q (w 0x1b143c288470016 0x1d843988759136e 0x201c042875f0d1e 0x2fc3b186ed012e) (w 0x214a027c639013a 0x212c3e2808583e2 0x2c02784df07f6 0x2fc42e87610e62)) (q (w 0x1fc1028c070c72 0x217400b8029000a 0x4c421813d043e 0x4f400587c5000e) (w 0x2c05140138006 0x12940414017827a 0x13e12c80048053 0x16203fc0c304d5))) (q (q (w 0x5940af405985b6 0x25e16c80d48107 0x64a04cc62f02fd 0x14fc04440c184ce) (w 0x2062a180808113 0x542069c2d30345 0x15140d840e98616 0x48e1668b30822f)) (q (w 0x1209dc189059d 0x191400241518c82 0x54e0a9800482bf 0x120bbc31d0009) (w 0x1334002417f83aa 0x63626480048313 0x120c9c3210009 0x74400241a38996))))) (q (q (q (q (w 0x74611980048363 0x120eac25b0009 0x187400241ef8c46 0x89630f800483ef) (w 0x12119c61b0009 0x12ac04540058c4a 0x916253808a847b 0x22a129c4a90115)) (q (w 0x684045419d833a 0x37606e808a8343 0x22a06bc0d70115 0x1d4045407980f2) (w 0x6460c8808a80eb 0x22a126c24d0115 0x50404542418482 0x22e09f808a8283))) (q (q (w 0xa2a09fc127035d 0x8640a24127824e 0x2ce03a80b2828b 0x8ca0d7c4b90449) (w 0x53210cc5bd0972 0x66c19840d981b2 0x1d603a808a829b 0x22e13a82230879)) (q (w 0x2a2031c2d900c5 0x8f430940a98336 0x124c01d860c847b 0x59c00f403b8c1e) (w 0x95e0bb81f6803f 0x96e325825982a6 0x89212fc1f50301 0xf44051426b82ee)))) (q (q (q (w 0xcc606880a8517 0xa8e11b83248533 0x6ac3a180f900b5 0x16e161828b0532) (w 0x3e611b832504bd 0x7dc12e816905e9 0x16c0b4c1c30466 0x1d0c4cc405b846e)) (q (w 0x16a0e1c55d04c2 0x14741a8405b82a6 0x97e111823284bb 0x8dc0b482999032) (w 0x88c05042a58ada 0xf7c152829a8143 0x28438542a58186 0x28614a81f50012))) (q (q (w 0x7d613d83df054a 0x28613d83df0141 0x88c15c8b5110a5 0x16c2ba846f0466) (w 0xf7c14d856d046e 0x28418782338186 0x2412050c1f50486 0x2844fd856d04be)) (q (w 0x30c11b83df04f6 0x21441b1895c8143 0x2842ba846f0006 0x54c12f88c08143) (w 0x2042050c2370142 0x14f4021815302d2 0x23fa021c2370142 0x54c021823704be)))))) (q (q (q (q (q (w 0x165415180f68087 0x3da021c3df0086 0x214a050c3df0b2a 0x11bc0e1881901d2) (w 0x30c482804300b6 0x56c14a80a111fe 0x5e412140e987be 0xc443eb81a90676)) (q (w 0x23c0ea81ef0182 0x8cc40c408f846e 0x1dd4376808f028a 0x222431683050c12) (w 0x24140ad829501d2 0x15d423780c30142 0x98411b805b07be 0x97c11b83250086))) (q (q (w 0x50a021c153046e 0x57c0fb40238046 0xa140a1405b82a6 0x97c1c5408f81ba) (w 0x19c14e40a18302 0x19e02586350102 0x9c218812d0045 0x3740b6824317ee)) (q (w 0x4f417e833b0042 0x1d8c376820b0016 0x86001862d017e 0x214a011c15303ed) (w 0x1814237802704ea 0x18b405f875912a6 0x2c09e800310ba 0xb2c02383fc804f)))) (q (q (q (w 0xddc08a884b030e 0x2fdc218885706c2 0x9c5c88b6b01ba 0x2b54302846f079e) (w 0x4f442183131446 0x1e14423820b0016 0x1d644a987630dda 0x18b405f87610d4a)) (q (w 0x54001885d0042 0x25fa010c0030e32 0x1d8c376820b0606 0xa5a013c003017e) (w 0xcac5fb856d07b6 0x7fc11580dd03ee 0x3094013823b0622 0x175c31b827318aa))) (q (q (w 0x1bb4105800b027a 0xc01080bf0ec6 0x8b4011402780da 0x61431c833b0622) (w 0x1b401382050186 0x2fc3b186ed0416 0x4f2011c0030042 0x84001800b0076)) (q (w 0x2b2013c021045a 0x5040ac81b300a2 0x1c6406e8079011e 0xaa41158011100e) (w 0x83430888570aea 0x2c09e80f304a6 0x210c01085fd0f0a 0xca401382050046))))) (q (q (q (q (w 0xfec12340118006 0x2dcc218403b9096 0xec1c88377054e 0x1cc433a800b027a) (w 0x8ac0da81790ec2 0x5c415b872b0042 0xc4c3c28039020e 0x445528719001a)) (q (w 0x210c05f87630dda 0x82c01382050c6e 0x158c0cc403b8006 0x242ed85d90236) (w 0x129424984e7025e 0x34038803b08de 0x1204089867f0e32 0x8ac1a08807055e))) (q (q (w 0x6d408381710626 0x440bc8aa50072 0x211c105800b027a 0x1d8c35686ed0f0a) (w 0x1d7c34787610e62 0x8c4218021017e 0xc01382050c6e 0x138c18881ae801b)) (q (w 0x8ec1298185154a 0x82c005813d08de 0x1d8439887630dda 0x18dc4218021017e) (w 0x340018027040a 0x36010800d0c1e 0x16a008c2230449 0x5ec02f40218a3a)))) (q (q (q (w 0x8b430640238c6a 0xf141de81270b2e 0xee0d08090804f 0x4ea023c209019d) (w 0x1a9431a8aa70306 0x13c13540518e62 0x85403a825c80b7 0xd3202fc1a308d6)) (q (w 0xb6405b817f040e 0x1b60bb825704d6 0x71a038c00310ad 0xb641a540759436) (w 0x3b40454081851a 0x57c0548020811f 0xd8c5fd82f28153 0x1604001853f1096))) (q (q (w 0x88c09840b780e2 0xe4400180bf817a 0x81405b80c184ce 0xbc56a40b78126) (w 0x2a44425884306c6 0xbe31685fd002a 0x1d644a98ad51085 0x18b401781cd05e6)) (q (w 0xbca017c0710a7e 0xc42583630e6a 0x88c12a40cf8a7e 0x251420e846f017a) (w 0x33c28582f30eb2 0x1c429f819f005e 0x2cc048402f846e 0x23417381d9006e))))))) (q (q (q (q (q (q (w 0x9fc0de804303aa 0x8dc017826704c2 0x434049819f016e 0xde04780bc805f) (w 0x1ba017c02f027a 0x18b42fd875912a6 0x24c017806f8112 0x904307402f80e2)) (q (w 0xbc42e80898456 0x8ac149402f8006 0x28a059c85d011b 0xbe0178093001a) (w 0x208a05bc00d0f89 0x303401740cf811a 0x3a6133833281bb 0xbc06e80331015))) (q (q (w 0xa240cb8224805f 0x376115822304be 0x4fa083cbef04bd 0x9ec00f8289015e) (w 0x9d4127810701ee 0x220200fc2230116 0x14fc176408b83b6 0x1c409e8307090e)) (q (w 0x9f40d88782815f 0x217406e825f0492 0x2f413780af0006 0x82a057c093005e) (w 0x14fc03b40dd858a 0x189c06e813d090e 0x8ac0b9822b028e 0x24c01780dd015e)))) (q (q (q (w 0x5b407440af80e2 0x15d402182630cda 0x54c0cd814d0be2 0x2bc051404384c2) (w 0x2be049813d0016 0x37430340e9806e 0x7c05e4107860e 0x41e0838205046e)) (q (w 0x3a408380030165 0xbc0388093015e 0x9f41548960815f 0x3a601986068167) (w 0x10c4084107860e 0x18b401980768087 0x1dc29e804280ef 0x1c40198107040a))) (q (q (w 0x10e243862d060e 0x10c11b81070409 0x23c40c404380e2 0x202c0178043027a) (w 0x2cc3074043815e 0x208c115860d0636 0x2062021c0af0086 0x1c40748205003e)) (q (w 0xc1c02187c103f6 0x7e057880b005e 0x7c11b86070409 0xbc0198071060e) (w 0x7ec06780af1016 0x7e05780430f82 0x2bc405803300dd 0xa62017c071003e))))) (q (q (q (q (w 0x18345ff82970ada 0xbc41180c30456 0x28a00fc01f015e 0x4f4005802f800e) (w 0x28c01b801f0126 0xd3a00fc093001a 0x7440d582db02ee 0x10e02787828067)) (q (w 0x95a027c1b103ed 0x104421406f8b7a 0x1c429b82048083 0x5dc00880bc80ef) (w 0x7da00fc01f03a2 0x4c422408f82fe 0x4c00f40af8006 0x3b423040b38126))) (q (q (w 0x214c08e884a8187 0xc2416540cf823e 0x4545f48b6b143a 0x254c00a88431596) (w 0x33c3b187590dda 0x1c400188470f0a 0x28c06e801f0c66 0x4340b980930166)) (q (w 0x3a4006809281d3 0x183c11a809481d3 0x106405940958c1a 0x94c06c80bc8167) (w 0xe455940d98146 0x14fc00f80dd04ee 0x9c3c1410780e2 0x182c0018027894a)))) (q (q (q (w 0x814148822d16f2 0x24c00f80d9020e 0x2ce07480b3027a 0x3a400f80d90025) (w 0x14fc55940d98126 0x1c406e80d90606 0x24c059826d003e 0x1d8c4bb80cc8167)) (q (w 0x211429f86350bf6 0x2cc0798031027a 0x48a066c071003e 0x25dc29f8b99044e) (w 0x21143ac89b70ec6 0x94c30885750136 0x175425c808a81b3 0x5ec07980310046))) (q (q (w 0x55413c80348117 0x2ba408185e503ce 0x220402583fb0ed2 0x26c0c6888903b6) (w 0x22c23786110aea 0x33406c817b1112 0x1a943b1867501d2 0x1d7c34787610e62)) (q (w 0x3cc01886350bf6 0x2cc00f80710a7e 0x2242045c0b3001a 0x9c04a407380e6) (w 0xa441168b790c16 0xc005813d040a 0x3a400f808b00e6 0x18d410840278166)))))) (q (q (q (q (q (w 0x26dc2ba81c880e7 0x17ec12987590c22 0x2c31c804d027a 0x14fc01880270126) (w 0x7c03880b301e6 0xaa005c10d01d2 0x6603c81dd0032 0xfec57482190bb9)) (q (w 0x34017800a804f 0x5441a7400b8126 0x64c023851c8057 0xd340ca834e805f) (w 0xaa017c15f005e 0xae0ce82c302ee 0xc60a8806d100d 0x1cc16b802b0f89))) (q (q (w 0x96c42d80770062 0xc005801f00e2 0xc60af82588057 0xb440340478016) (w 0x1ce0808842809b 0x18ac2fd875912a6 0x5fc21b80048117 0x6c04888511776)) (q (w 0x5ac107805502c6 0x7cc07781b91096 0x1dbc05e899f0a1e 0x210c38c8229062e) (w 0xb0c0bb81cb0582 0x11c42d80770116 0x1c42c7800b100e 0xc015885d0c56)))) (q (q (q (w 0x8a4278401b803e 0x210c29f885d0c56 0x7c038802b0036 0x5240be401b8006) (w 0x3ec28b810507ea 0x19d43ac817b018e 0x17ec3b087310ec6 0x29e405d81c08057)) (q (w 0x22e2fd8759136e 0x3940bb82d90441 0x212c0dd802b0116 0x1cc43478481004e) (w 0x17ec0bd87610ebe 0x161431a804d0f8a 0x54412d885b00ee 0x1e14005801f00e2))) (q (q (w 0x9e00188070036 0xc3c031813310b5 0x1c4403802710ba 0x9e00d80030016) (w 0x1ec3a6806f022d 0x54412d885b0b0a 0xbe16d802e8057 0xac42e862b01e9)) (q (w 0x1c4005801f004e 0x3f442840278006 0x6e401280691096 0x3c402a843703e6) (w 0xb0438c81670122 0x5dc0e5826b011e 0x216c2c2802d0f8a 0x7c038815104b6))))) (q (q (q (q (w 0xb0c00d80030016 0xb40054025804e 0x702026c003100e 0x4645de83f9034e) (w 0x18c020885b00ee 0x1343e2898902f6 0x1dd43b786ad133e 0x18ac18784830c12)) (q (w 0x201c012885d0b1e 0x1e14038800b003e 0x212a012c01b0006 0x216c09083fb010a) (w 0xbc315830f0906 0xb5c3e2802b10ba 0x6c01380250a7e 0x2c00f80710006))) (q (q (w 0x17c0d1803a8037 0x54400d8156804b 0x8f43c140278016 0x8d4012402b966e) (w 0xc015402582a2 0x9ac027808f004a 0x6c005815102ee 0x8c102402582e6)) (q (w 0xf4425c825b00ee 0x11f4051806d04d6 0x4f400f800b02a2 0x960b98025004e) (w 0xaec0148a1b01ed 0x9e00d800b02a2 0x6605c803f0031 0x96012802702e5)))) (q (q (q (w 0x2a013c0db0e31 0x95a014c0a305b6 0xd4c10e802b83b2 0xee0af811102ee) (w 0x21440b181f11095 0xec42d885301c6 0x1c401480030f8a 0x9400d800b003e)) (q (w 0x68401580908053 0x4440bb83510322 0xac2015c85b02be 0xee2c0862b0a6e) (w 0x29e408180190e31 0x24402b81ed01ca 0x2040b681910342 0x1d8c33a817705b2))) (q (q (w 0xac29b862b0bf6 0x50200cc807051a 0x4242da8a7d07be 0x1842b782ff00ba) (w 0x1e40ee80ad047e 0x68404880570e32 0xb0c0bb80810322 0x17f4403828d0032)) (q (w 0xa4001802b0bae 0x7c005801b004a 0xbbc286401980e2 0x13740f3803f855e) (w 0x2d407f404d8306 0xb8c125825105d2 0xfc13482650bbe 0x29401d81cf009a)))))))) (q (q (q (q (q (q (w 0x3843b186750eae 0x53c09589b7037e 0x180404c875f0d1e 0x17ec3ac89530b02) (w 0xee315853705ae 0x179427281f903a5 0x111c05e403f82ea 0x39c53c80b90866)) (q (w 0x73c286836106b2 0x11bc01d81750562 0x6fc07080990c02 0x17ec3ac8953136e) (w 0x1604315853705ae 0x384428884b1086 0x160416b85fb0eb2 0x14dc3158785108e))) (q (q (w 0xfc287403b8056 0x26dc3b186750b02 0x1a3c3b087310eb2 0x18ac16b85fb0ebe) (w 0x79c01a83fb0a6e 0x53c01d83fb0ed2 0x1d843af86a50d1e 0x160400c82d70bf6)) (q (w 0x6c005802b0a6e 0xc315802900e2 0x2f2005c01f004a 0x10417d800f03e6) (w 0x1c4403804710b6 0x7c00580030052 0xbdc421400f804a 0x14fc2fd875912a6)))) (q (q (q (w 0x2c241800f05ae 0x7c01480030c56 0x322005c071004a 0x1af4157804504f2) (w 0x6616d80e2801f 0x80200dc5030015 0x7e0058087014e 0x2c22a802717ad)) (q (w 0xa604b800a804b 0xae23782f70485 0x8bc01ac10f0861 0x2c1ba8201014e) (w 0x1e0c10d85208077 0x2c1178245014e 0x212c0338361006a 0x18a43e28b910076))) (q (q (w 0xee0e8805a806b 0x2c2015c02b0861 0xc04092816f0af2 0x43c0dc82870506) (w 0x29c1e485210172 0xec3c1880f0056 0x74400f804f1096 0x19d43c28843006a)) (q (w 0x17ec3ac89530ec6 0x216c31488070a8a 0x1f1401483d10062 0x254c039800b02ee) (w 0x18a42a285fb0eb2 0x1f141e8803110b6 0x4e200fc029100e 0x214a015c00b03fa))))) (q (q (q (q (w 0x6642e801f0032 0x8e200fc0b71089 0x210c00a85870af2 0x1bb44a9868f05ca) (w 0x47c3b187590ebe 0x27442e862d0f0a 0xdc1028549108a 0x94425802b180e)) (q (w 0x211400f8007100e 0x11545eb40158032 0xad403540258016 0xe2c076844907ee) (w 0x6040c78027004a 0x96005816502a6 0x81417880cf006d 0x1c4038015004a))) (q (q (w 0x217400c8845003e 0x660fe800a802b 0x2a00fc5230015 0x6c1b640258b5a) (w 0xae28f800a804f 0x2a01ac37b0015 0x6b4005403787ee 0x1060b2800a807f)) (q (w 0x2a022c1e10015 0x14640054047836e 0x1560f5800a809b 0x2a02bc2df0015) (w 0x2f1c005405b8106 0x17e100800a80bb 0x2a030c0d50015 0xa04005406385ba)))) (q (q (q (w 0x1a6118800a80cf 0x2a01ec03d0015 0x74005406b82c2 0x6e00d80748017) (w 0x263200ec2e10541 0x74102406d838a 0x560018014803b 0x6a02bc15100ad)) (q (w 0x18c38c401b82a2 0x34422406380ce 0x540018846801b 0x1a402f884a802b) (w 0x17ec3af868f1452 0x18d413885450b7a 0x6c40383d104ae 0x34031803d02a2))) (q (q (w 0x5404680150146 0xdc1af400d8006 0x2f400685f90892 0x212c5548806801b) (w 0x17aa00ac8510f8a 0x1040af80190222 0xa7c010401982a6 0x1e0a00dc1530152)) (q (w 0x2ffc02e860f046a 0xc642c48bb28043 0xf60948844806f 0x1760a982370141) (w 0x98401f805b01f1 0x54c020823700ba 0x96012830c807f 0xc44112804f0085)))))) (q (q (q (q (q (w 0x211431b830301a6 0x1841454041900e 0x3409e40438586 0x9c0f4879080b7) (w 0x7c37a80450372 0x24cc1b082ab10a6 0x211c0238391083e 0x1d644a287630d8a)) (q (w 0x3a02ec62b0bf6 0xaf4101806504d2 0x7c37886d50372 0x1141b0802703d2) (w 0x17406580bd083a 0x2c4409a85750af2 0x1b144a289530e62 0x17ec3b187590ec2))) (q (q (w 0x1f14403885b0a8a 0x11c1c888470f0a 0x11ec31580290036 0x934000400f8006) (w 0x201c42d87830c52 0xc000c1a5001a 0x3c01d81d1009e 0x6c014828b00b6)) (q (w 0x9a4526400f82ee 0x216c2ea817500a2 0x12c3c283290032 0x34428847b0c56) (w 0x1a3c3b186c50ec2 0x7e2a48a690ebe 0x254c00f809f1085 0x21443158a690eb2)))) (q (q (q (w 0x200fc549001a 0xec01f81d1009e 0x1f144258807003e 0x10c001802902ee) (w 0x151409b4001801e 0xa442d828b100e 0x3406288510036 0x29dc509400f8f8a)) (q (w 0xa44258807002a 0x121c315800f0086 0x214a00ac00d10a2 0x5dc00a81d10022) (w 0x85a000c0010006 0x40b9401182fe 0x4f4001803c8003 0x30a000c00d0002))) (q (q (w 0xb6c00ac0bd089e 0x1c6200dc001033a 0x7e076826f171a 0x42c00281d70015) (w 0x1c6414780d70312 0x85402c80eb01a2 0xb6c016800d0696 0x18ac01b8177033a)) (q (w 0x201c425885b08f6 0xb4006885110ba 0xc00080310036 0xc00f80bc8017) (w 0x416d819d0016 0x4410e80148017 0x12008c2db008e 0x14c0eb80910312))))) (q (q (q (q (w 0x1c6408581df006a 0x19cc05c81e30582 0x2f43b7834701da 0x216c17d86290c0a) (w 0x5dc16d80191086 0x160068851090e 0xc3c315832310b5 0x15240028033005e)) (q (w 0x201c24380111096 0xb4006885110ba 0x16000800b0006 0x87c1c8812d017d) (w 0x1240c5400b801a 0xaf415f86af0d82 0x1f4055815d0296 0x1bb42a2833901be))) (q (q (w 0x1d644a987630d8a 0x212c3b8862d1426 0x201c42380f30016 0x87c01f8c07013a) (w 0xfc1028007001a 0x4f442e8845043e 0x40028003001a 0x212c5858a128017)) (q (w 0x18b40a3809d0182 0x21144038487043e 0x1c006813d10ba 0x4002800b0006) (w 0x794109802a8003 0x1b447b40058012 0x2642888bf102e 0x40a880030041)))) (q (q (w 0x13403582128017 0x3a00ac04700ce 0x16c23e885b0c6a 0xc005800104b6) (w 0x3c01d8004801f 0x540bb8151009e 0x4014804700aa 0x3e02b8000800b)) (q (w 0x11f43b186c50011 0x81431a80230bf6 0x9407b4009803a 0x9ac25c80090076) (w 0x3c0bb8151009e 0x96c145800b000a 0x4051800d0052 0x1600680170126))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,252),(1,53),(2,152),(3,1384601),(5,1581084),(6,213),(8,13490462873),(9,14227873857),(18,140754468577376),(28,4362575901),(29,14698422368),(32,5192801996105494020153159908171805),(39,17181794494),(43,16980123692),(51,16980484140),(63,16979460192),(68,16979329052),(87,14228652129),(105,4722875425365827223593),(168,17249050817),(216,1958123),(277,17249050720),(299,17181819073),(301,16980517057),(309,17181688001),(318,139103053766752),(403,13614273640482575450192),(961,128657491853364),(1300,911162558709727160407928733737),(1409,141304224292960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2368755 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x16f425c83271451 0xfec0a8825704d6 0x212c23e82710c6a 0xc428880710b6) (w 0x6c401d87828013 0x24581802504ae 0x1c12d801100ae 0x40058003001a)) (q (w 0x2bc0444009800a 0x2e000800d0012 0x34c3c18311009d 0x94305803904fa) (w 0x4c03f86370456 0x340038845100e 0x4005800300ce 0x102007c009000a))) (q (w 0x4c03f822b004a 0x2c001800d108a 0x140038009001e 0x2) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  intro h44 h59 h60 h89 h91 h94 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1274 89) 91) 121)
  have u81 := (R u121 (R u91 (R u89 Z1276 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have good : Claims4 f s2368755 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3978,(R u1 Z5 1),(R u1 Z5 1)⟩,Z991,Z2033,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R u7 Z305 7),Z4067,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1209,Z2344,Z3380⟩,⟨⟨(R Z570 u44 44),(R (R Z4142 u43 43) u51 51),(R Z570 u44 44),(R Z570 u44 44)⟩,Z1513,Z2487,Z3656⟩,⟨Z775,Z1761,Z2764,Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3995,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1046 u5 5),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z3261 u125 125)⟩,⟨⟨(R u7 Z344 7),(R Z4087 u43 43),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1229,Z2370,Z3434⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u93 93),Z4163,(R (R (R Z646 u69 69) u73 73) u93 93),(R (R (R Z646 u69 69) u73 73) u93 93)⟩,Z1589,(R (R Z2592 u113 113) u122 122),Z3743⟩,⟨Z798,(R Z1844 u44 44),Z2790,Z3922⟩⟩,⟨⟨⟨Z155,(R Z4016 u63 63),Z155,Z155⟩,(R u7 Z1132 7),(R Z2221 u123 123),Z3294⟩,⟨⟨Z446,(R Z4106 u43 43),Z446,Z446⟩,(R (R u91 Z1392 91) u123 123),Z2411,Z3505⟩,⟨(R Z703 u94 94),Z1632,Z2663,Z3813⟩,⟨Z871,(R u101 Z1898 101),(R (R Z2832 u51 51) u63 63),Z3940⟩⟩,⟨⟨⟨Z185,(R Z4050 u93 93),Z185,Z185⟩,Z1177,(R u37 Z2278 37),Z3321⟩,⟨⟨(R (R Z490 u73 73) u90 90),(R Z4123 u51 51),(R (R Z490 u73 73) u90 90),(R (R Z490 u73 73) u90 90)⟩,(R (R Z1446 u90 90) u124 124),(R Z2457 u44 44),Z3610⟩,⟨(R u71 Z742 71),Z1712,(R Z2699 u124 124),Z3863⟩,⟨Z906,(R u101 Z1940 101),Z2882,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3983 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,Z996,Z2049,(R Z3184 u58 58)⟩,⟨⟨(R u71 Z320 71),(R Z4071 u43 43),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1215,Z2353,Z3386⟩,⟨⟨Z583,Z4147,Z583,Z583⟩,Z1517,Z2557,Z3665⟩,⟨Z779,Z1799,Z2768,(R Z3907 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4001 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z2154,(R u60 Z3275 60)⟩,⟨⟨(R u71 Z366 71),Z4091,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1310 u25 25) u58 58),Z2374,Z3443⟩,⟨Z664,Z1606,Z2639,Z3756⟩,⟨Z802,Z1867,Z2794,Z3926⟩⟩,⟨⟨⟨Z160,(R Z4021 u90 90),Z160,Z160⟩,(R u7 Z1143 7),Z2253,Z3304⟩,⟨⟨Z454,Z4110,Z454,Z454⟩,(R u60 Z1407 60),Z2420,Z3525⟩,⟨(R u7 Z710 7),Z1652,(R u60 Z2667 60),Z3825⟩,⟨Z877,Z1905,Z2839,Z3945⟩⟩,⟨⟨⟨Z189,(R Z4054 u93 93),Z189,Z189⟩,Z1189,(R u101 Z2311 101),Z3327⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4129,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R (R Z1473 u25 25) u61 61),Z2462,Z3616⟩,⟨(R u71 Z751 71),Z1732,(R u37 Z2716 37),Z3873⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z2906,(R Z3962 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3987,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,Z2056,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4075,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1221,Z2359,Z3412⟩,⟨⟨Z596,(R Z4152 u63 63),Z596,Z596⟩,Z1553,(R Z2564 u49 49),Z3690⟩,⟨Z787,Z1818,Z2776,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4007,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1097,(R (R Z2168 u105 105) u122 122),Z3279⟩,⟨⟨(R u71 Z370 71),Z4095,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1314 u58 58),Z2378,Z3470⟩,⟨Z683,Z1614,(R Z2645 u123 123),Z3762⟩,⟨Z806,(R u37 Z1875 37),Z2798,(R Z3930 u51 51)⟩⟩,⟨⟨⟨Z164,(R Z4025 u90 90),Z164,Z164⟩,(R u7 Z1149 7),Z2260,(R Z3311 u124 124)⟩,⟨⟨Z460,Z4115,Z460,Z460⟩,Z1411,Z2432,Z3563⟩,⟨(R u7 Z720 7),(R Z1656 u94 94),Z2679,Z3830⟩,⟨Z882,(R u37 Z1915 37),Z2850,Z3949⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4058 u93 93),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1195,Z2330,Z3335⟩,⟨⟨(R Z541 u73 73),Z4133,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1504,Z2473,Z3632⟩,⟨Z761,Z1749,(R u101 Z2742 101),Z3877⟩,⟨(R u91 Z952 91),(R u101 (R u71 Z1999 71) 101),Z2910,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3991 u43 43),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,Z2117,Z3257⟩,⟨⟨(R u7 Z340 7),Z4080,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1225,Z2366,Z3425⟩,⟨⟨Z605,(R Z4157 u63 63),Z605,Z605⟩,(R u91 Z1584 91),(R (R Z2588 u113 113) u122 122),Z3713⟩,⟨Z794,(R Z1839 u44 44),Z2783,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4011,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1123 u94 94),Z2214,(R u60 Z3283 60)⟩,⟨⟨Z440,(R Z4101 u63 63),Z440,Z440⟩,(R u91 (R u89 Z1378 89) 91),Z2382,Z3491⟩,⟨(R Z699 u94 94),Z1628,Z2659,Z3780⟩,⟨Z864,(R u101 Z1890 101),Z2803,Z3936⟩⟩,⟨⟨⟨Z181,(R (R Z4029 u51 51) u90 90),Z181,Z181⟩,(R u71 Z1171 71),(R Z2270 u124 124),(R Z3316 u124 124)⟩,⟨⟨Z479,Z4119,Z479,Z479⟩,(R u91 Z1425 91),Z2444,Z3569⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1666 1) 37),Z2686,Z3859⟩,⟨Z887,(R u101 Z1936 101),Z2869,Z3953⟩⟩,⟨⟨⟨Z290,(R Z4063 u93 93),Z290,Z290⟩,Z1201,Z2340,Z3352⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,Z1509,Z2483,Z3644⟩,⟨Z770,Z1754,Z2755,Z3895⟩,⟨Z982,Z2025,(R u60 (R u59 Z3061 59) 60),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3979 u63 63),(R u1 Z15 1),(R u1 Z15 1)⟩,Z992,Z2034,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R u7 Z311 7),Z4068,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1210,Z2345,Z3382⟩,⟨⟨(R Z571 u44 44),(R Z4143 u43 43),(R Z571 u44 44),(R Z571 u44 44)⟩,Z1514,Z2541,Z3658⟩,⟨Z776,Z1763,Z2765,Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3997,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1070 u69 69) u81 81) u93 93),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3262 u123 123)⟩,⟨⟨Z360,(R Z4088 u43 43),Z360,Z360⟩,Z1232,Z2371,Z3436⟩,⟨⟨(R (R (R Z650 u69 69) u73 73) u93 93),(R Z4164 u63 63),(R (R (R Z650 u69 69) u73 73) u93 93),(R (R (R Z650 u69 69) u73 73) u93 93)⟩,(R u91 Z1597 91),(R Z2593 u122 122),Z3745⟩,⟨Z799,Z1845,Z2791,(R Z3923 u43 43)⟩⟩,⟨⟨⟨Z156,(R (R Z4018 u90 90) u93 93),Z156,Z156⟩,(R u7 Z1135 7),(R (R Z2222 u105 105) u123 123),Z3298⟩,⟨⟨Z450,Z4107,Z450,Z450⟩,Z1394,Z2414,Z3512⟩,⟨(R Z704 u94 94),Z1639,(R u60 Z2664 60),Z3816⟩,⟨Z873,(R u101 Z1899 101),Z2833,Z3941⟩⟩,⟨⟨⟨Z186,(R Z4051 u93 93),Z186,Z186⟩,Z1182,(R u37 Z2285 37),Z3322⟩,⟨⟨(R (R Z491 u73 73) u90 90),Z4124,(R (R Z491 u73 73) u90 90),(R (R Z491 u73 73) u90 90)⟩,(R (R Z1469 u25 25) u61 61),(R Z2458 u44 44),Z3612⟩,⟨(R u71 Z745 71),Z1726,Z2700,Z3864⟩,⟨Z909,Z1957,Z2884,(R Z3959 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3984,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1002,Z2051,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z321 71),Z4072,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1217,Z2354,Z3388⟩,⟨⟨Z593,(R Z4148 u51 51),Z593,Z593⟩,Z1518,Z2560,Z3668⟩,⟨Z780,Z1813,Z2769,(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z87,Z4002,Z87,Z87⟩,Z1083,(R (R Z2164 u105 105) u122 122),(R u60 Z3276 60)⟩,⟨⟨(R u71 Z367 71),Z4092,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1311 u25 25) u58 58),Z2375,Z3452⟩,⟨Z673,Z1608,(R (R Z2641 u113 113) u123 123),Z3757⟩,⟨Z803,Z1868,Z2795,Z3927⟩⟩,⟨⟨⟨Z161,(R Z4022 u90 90),Z161,Z161⟩,(R u7 Z1145 7),Z2254,Z3305⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,Z1408,Z2424,Z3534⟩,⟨(R u7 Z713 7),(R Z1653 u94 94),Z2674,Z3827⟩,⟨Z878,(R u37 Z1910 37),Z2841,Z3946⟩⟩,⟨⟨⟨Z190,(R Z4055 u93 93),Z190,Z190⟩,Z1191,(R u101 Z2317 101),Z3328⟩,⟨⟨(R u91 Z525 91),(R Z4130 u63 63),(R u91 Z525 91),(R u91 Z525 91)⟩,Z1501,Z2463,Z3618⟩,⟨Z754,Z1734,(R (R Z2722 u49 49) u61 61),Z3874⟩,⟨(R (R Z943 u27 27) u51 51),(R u37 (R u7 Z1974 7) 37),Z2907,(R Z3964 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3988,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1019,Z2057,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z334,Z4077,Z334,Z334⟩,Z1222,Z2361,Z3417⟩,⟨⟨Z597,(R Z4153 u51 51),Z597,Z597⟩,Z1555,(R (R Z2565 u49 49) u58 58),Z3708⟩,⟨Z788,Z1831,Z2778,Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4008,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1098,(R Z2169 u122 122),Z3280⟩,⟨⟨Z386,Z4096,Z386,Z386⟩,(R u91 (R u89 Z1368 89) 91),Z2379,Z3472⟩,⟨Z685,Z1620,(R (R Z2646 u113 113) u123 123),Z3763⟩,⟨Z809,(R u37 Z1885 37),Z2799,Z3931⟩⟩,⟨⟨⟨Z178,(R (R Z4026 u43 43) u90 90),Z178,Z178⟩,(R u71 Z1161 71),Z2262,(R Z3312 u124 124)⟩,⟨⟨Z461,(R Z4116 u43 43),Z461,Z461⟩,(R u60 Z1412 60),Z2435,Z3564⟩,⟨(R u7 Z722 7),Z1657,Z2680,Z3831⟩,⟨Z883,(R u101 Z1932 101),Z2855,Z3950⟩⟩,⟨⟨⟨Z285,(R Z4059 u93 93),Z285,Z285⟩,Z1197,Z2332,Z3337⟩,⟨⟨Z546,Z4134,Z546,Z546⟩,Z1505,Z2475,Z3633⟩,⟨Z764,Z1750,(R (R Z2748 u113 113) u125 125),Z3878⟩,⟨(R u91 Z961 91),(R u101 (R u71 Z2000 71) 101),Z2911,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3992,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,Z2135,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z341 7),Z4083,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1226,Z2367,Z3427⟩,⟨⟨Z609,(R Z4158 u51 51),Z609,Z609⟩,(R u91 Z1585 91),(R (R Z2589 u113 113) u122 122),Z3715⟩,⟨Z795,Z1841,Z2784,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4012 u51 51),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1124 u94 94),(R (R Z2217 u105 105) u123 123),Z3284⟩,⟨⟨Z441,(R Z4102 u63 63),Z441,Z441⟩,(R u91 (R u89 Z1379 89) 91),Z2386,Z3495⟩,⟨Z700,Z1629,Z2660,Z3782⟩,⟨Z865,(R u101 Z1891 101),Z2804,(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z182,(R Z4030 u90 90),Z182,Z182⟩,(R u71 Z1172 71),(R Z2273 u124 124),Z3317⟩,⟨⟨Z481,Z4120,Z481,Z481⟩,(R u91 Z1426 91),Z2449,Z3570⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),Z2689,Z3860⟩,⟨Z889,(R u101 Z1937 101),Z2875,Z3954⟩⟩,⟨⟨⟨Z293,(R (R Z4064 u63 63) u93 93),Z293,Z293⟩,Z1202,Z2341,Z3353⟩,⟨⟨Z557,(R Z4139 u63 63),Z557,Z557⟩,Z1510,Z2484,Z3645⟩,⟨Z771,Z1755,Z2757,Z3896⟩,⟨Z983,Z2028,(R u60 (R (R Z3078 u44 44) u58 58) 60),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3980,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z994,Z2035,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4069,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1212,Z2346,Z3384⟩,⟨⟨(R Z572 u44 44),(R Z4145 u43 43),(R Z572 u44 44),(R Z572 u44 44)⟩,Z1515,Z2553,Z3661⟩,⟨Z777,Z1765,Z2766,(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3998 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1074 u69 69) u81 81) u93 93),(R (R Z2142 u41 41) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z362 71),Z4089,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1302,Z2372,Z3437⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u93 93),(R Z4167 u63 63),(R (R (R Z651 u69 69) u73 73) u93 93),(R (R (R Z651 u69 69) u73 73) u93 93)⟩,(R u91 Z1598 91),Z2627,Z3752⟩,⟨Z800,Z1858,Z2792,(R Z3924 u43 43)⟩⟩,⟨⟨⟨Z158,(R Z4019 u90 90),Z158,Z158⟩,(R u7 Z1137 7),Z2250,Z3299⟩,⟨⟨Z452,Z4108,Z452,Z452⟩,Z1405,Z2415,Z3515⟩,⟨Z705,Z1641,(R u60 Z2665 60),Z3823⟩,⟨Z875,(R u101 Z1901 101),Z2834,(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z187,(R Z4052 u93 93),Z187,Z187⟩,Z1183,(R (R Z2299 u41 41) u61 61),Z3323⟩,⟨⟨Z493,Z4125,Z493,Z493⟩,(R (R Z1470 u25 25) u61 61),(R Z2460 u44 44),Z3613⟩,⟨(R u71 Z746 71),Z1728,(R u37 Z2703 37),Z3866⟩,⟨(R (R Z911 u81 81) u90 90),(R u37 (R u7 Z1962 7) 37),Z2885,Z3960⟩⟩⟩,⟨⟨⟨⟨Z35,Z3985,Z35,Z35⟩,Z1012,Z2054,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z328 71),Z4073,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1219,Z2356,Z3390⟩,⟨⟨Z594,Z4149,Z594,Z594⟩,Z1519,(R (R Z2562 u49 49) u58 58),Z3670⟩,⟨Z782,Z1814,Z2770,Z3909⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,Z1087,(R (R Z2166 u105 105) u122 122),(R u60 Z3277 60)⟩,⟨⟨(R u71 Z368 71),(R Z4093 u51 51),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1312 u25 25) u58 58),Z2376,Z3458⟩,⟨Z675,Z1609,(R (R Z2642 u113 113) u123 123),Z3759⟩,⟨Z804,Z1869,Z2796,Z3928⟩⟩,⟨⟨⟨Z162,(R Z4023 u90 90),Z162,Z162⟩,(R u7 Z1146 7),Z2256,Z3306⟩,⟨⟨Z456,(R Z4113 u63 63),Z456,Z456⟩,(R u60 Z1409 60),Z2427,Z3550⟩,⟨(R u7 Z716 7),(R Z1654 u94 94),Z2676,Z3828⟩,⟨Z879,(R u37 Z1911 37),Z2843,Z3947⟩⟩,⟨⟨⟨Z247,(R Z4056 u93 93),Z247,Z247⟩,Z1193,(R (R Z2325 u105 105) u125 125),Z3331⟩,⟨⟨(R u91 Z529 91),(R Z4131 u63 63),(R u91 Z529 91),(R u91 Z529 91)⟩,Z1502,Z2464,Z3619⟩,⟨Z758,Z1735,(R u101 Z2729 101),Z3875⟩,⟨(R u91 Z948 91),(R u101 (R u71 Z1988 71) 101),Z2908,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3989,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,Z2058,Z3245⟩,⟨⟨(R u7 Z335 7),(R Z4078 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1223,Z2362,Z3422⟩,⟨⟨Z598,Z4154,Z598,Z598⟩,Z1556,(R (R Z2566 u49 49) u58 58),Z3710⟩,⟨Z790,Z1834,Z2780,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4009 u43 43),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1100,Z2201,(R u60 Z3281 60)⟩,⟨⟨(R u1 Z392 1),Z4099,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u91 (R u89 Z1369 89) 91),Z2380,Z3475⟩,⟨Z693,Z1622,Z2647,Z3776⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),Z2800,Z3932⟩⟩,⟨⟨⟨Z179,(R Z4027 u90 90),Z179,Z179⟩,(R u71 Z1163 71),Z2264,(R Z3313 u124 124)⟩,⟨⟨Z462,(R Z4117 u43 43),Z462,Z462⟩,(R u60 Z1413 60),Z2437,Z3566⟩,⟨(R u7 Z723 7),(R Z1658 u94 94),Z2683,Z3854⟩,⟨Z884,(R u101 Z1933 101),Z2856,Z3951⟩⟩,⟨⟨⟨Z287,(R (R Z4060 u51 51) u93 93),Z287,Z287⟩,Z1199,Z2335,Z3339⟩,⟨⟨Z548,(R Z4135 u51 51),Z548,Z548⟩,Z1506,Z2477,Z3635⟩,⟨Z765,Z1752,Z2753,Z3879⟩,⟨(R Z966 u81 81),Z2011,(R u60 (R u59 Z3057 59) 60),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3993,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1028,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z342 7),Z4085,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1227,Z2368,Z3430⟩,⟨⟨(R Z621 u5 5),(R Z4160 u51 51),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u91 Z1586 91),(R Z2590 u113 113),Z3735⟩,⟨Z796,(R Z1842 u44 44),Z2786,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4013,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1126 u94 94),(R (R Z2219 u105 105) u123 123),Z3292⟩,⟨⟨Z443,Z4103,Z443,Z443⟩,(R u91 (R u89 Z1381 89) 91),(R (R Z2408 u43 43) u63 63),Z3500⟩,⟨(R Z701 u94 94),Z1630,(R u60 Z2661 60),Z3783⟩,⟨Z866,(R u101 Z1892 101),Z2806,(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z183,(R Z4032 u90 90),Z183,Z183⟩,(R u71 Z1174 71),(R Z2275 u124 124),Z3318⟩,⟨⟨Z484,Z4121,Z484,Z484⟩,(R u91 Z1428 91),Z2450,Z3589⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),Z2692,Z3861⟩,⟨Z902,(R u101 Z1938 101),Z2880,(R Z3955 u51 51)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4065,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1205,Z2342,Z3359⟩,⟨⟨Z567,(R Z4140 u43 43),Z567,Z567⟩,Z1511,Z2485,Z3651⟩,⟨Z772,Z1758,Z2758,Z3898⟩,⟨Z986,Z2029,Z3158,(R Z3975 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3981 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,Z2048,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z319 71),Z4070,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1213,Z2348,Z3385⟩,⟨⟨Z577,(R (R Z4146 u43 43) u63 63),Z577,Z577⟩,Z1516,Z2554,Z3663⟩,⟨Z778,(R (R Z1791 u43 43) u51 51),Z2767,(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3999 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R Z2143 u44 44) u58 58),Z3264⟩,⟨⟨(R u71 Z365 71),Z4090,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1305,Z2373,Z3439⟩,⟨Z652,(R Z1603 u93 93),Z2630,Z3754⟩,⟨Z801,Z1865,Z2793,Z3925⟩⟩,⟨⟨⟨Z159,(R Z4020 u90 90),Z159,Z159⟩,(R u7 Z1139 7),Z2251,Z3300⟩,⟨⟨Z453,(R Z4109 u51 51),Z453,Z453⟩,Z1406,Z2418,Z3524⟩,⟨(R u7 Z707 7),Z1650,Z2666,Z3824⟩,⟨Z876,(R u101 (R Z1904 u69 69) 101),Z2837,(R Z3944 u93 93)⟩⟩,⟨⟨⟨Z188,(R Z4053 u93 93),Z188,Z188⟩,Z1187,(R u101 Z2304 101),Z3325⟩,⟨⟨Z494,Z4128,Z494,Z494⟩,(R (R Z1472 u25 25) u61 61),(R Z2461 u44 44),Z3615⟩,⟨(R u71 Z749 71),Z1729,(R u37 Z2710 37),Z3868⟩,⟨(R (R Z915 u81 81) u90 90),(R u37 (R u7 Z1971 7) 37),Z2888,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3986,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1017,Z2055,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z330 71),(R Z4074 u51 51),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1220,Z2358,Z3397⟩,⟨⟨Z595,Z4151,Z595,Z595⟩,Z1520,(R (R Z2563 u49 49) u58 58),Z3689⟩,⟨Z785,Z1817,Z2771,Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1089,(R (R Z2167 u105 105) u122 122),Z3278⟩,⟨⟨(R u71 Z369 71),(R Z4094 u51 51),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1313 u25 25) u58 58),Z2377,Z3469⟩,⟨Z676,Z1610,(R (R Z2644 u113 113) u123 123),Z3760⟩,⟨Z805,Z1870,Z2797,(R Z3929 u51 51)⟩⟩,⟨⟨⟨Z163,(R Z4024 u90 90),Z163,Z163⟩,(R u7 Z1148 7),Z2258,Z3310⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,(R u60 Z1410 60),Z2430,Z3551⟩,⟨(R u7 Z719 7),(R Z1655 u94 94),Z2677,Z3829⟩,⟨Z880,(R u37 Z1913 37),Z2847,Z3948⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4057 u43 43) u93 93),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1194,Z2329,Z3333⟩,⟨⟨(R u91 Z538 91),(R Z4132 u43 43),(R u91 Z538 91),(R u91 Z538 91)⟩,Z1503,Z2465,Z3620⟩,⟨Z759,Z1737,(R u101 Z2736 101),Z3876⟩,⟨Z950,(R u101 (R u71 Z1997 71) 101),Z2909,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,Z2059,Z3247⟩,⟨⟨(R u7 Z339 7),Z4079,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1224,Z2365,Z3424⟩,⟨⟨Z599,Z4156,Z599,Z599⟩,(R (R Z1579 u27 27) u63 63),(R Z2567 u58 58),Z3712⟩,⟨Z791,Z1837,Z2781,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4010,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1108,Z2203,(R u60 Z3282 60)⟩,⟨⟨(R u1 Z398 1),Z4100,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1375 91),Z2381,Z3488⟩,⟨Z696,Z1627,(R u60 Z2658 60),Z3778⟩,⟨(R u1 Z817 1),(R u101 Z1889 101),Z2802,Z3935⟩⟩,⟨⟨⟨Z180,(R Z4028 u90 90),Z180,Z180⟩,(R u71 Z1165 71),Z2267,(R Z3315 u124 124)⟩,⟨⟨Z477,Z4118,Z477,Z477⟩,(R u60 Z1414 60),Z2439,Z3568⟩,⟨(R u7 Z725 7),Z1659,Z2685,Z3858⟩,⟨Z885,(R u101 Z1934 101),Z2859,(R Z3952 u43 43)⟩⟩,⟨⟨⟨Z289,(R Z4061 u93 93),Z289,Z289⟩,Z1200,Z2339,Z3351⟩,⟨⟨Z551,Z4136,Z551,Z551⟩,Z1507,Z2482,Z3641⟩,⟨Z768,Z1753,Z2754,Z3881⟩,⟨Z970,Z2022,(R u60 (R u59 Z3059 59) 60),(R Z3972 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3994 u51 51),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1032,(R (R Z2139 u41 41) u44 44),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z343 7),Z4086,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1228,Z2369,Z3433⟩,⟨⟨Z629,(R (R Z4161 u51 51) u63 63),Z629,Z629⟩,Z1588,(R (R Z2591 u113 113) u122 122),Z3737⟩,⟨Z797,(R Z1843 u44 44),Z2788,Z3921⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,(R Z1128 u94 94),(R (R Z2220 u105 105) u123 123),Z3293⟩,⟨⟨Z444,Z4105,Z444,Z444⟩,(R u91 Z1384 91),Z2409,Z3501⟩,⟨(R Z702 u94 94),Z1631,(R u60 Z2662 60),Z3801⟩,⟨Z868,(R u101 Z1895 101),Z2810,Z3939⟩⟩,⟨⟨⟨Z184,(R (R Z4033 u63 63) u90 90),Z184,Z184⟩,(R u71 Z1175 71),Z2276,Z3319⟩,⟨⟨(R (R Z487 u73 73) u90 90),(R Z4122 u51 51),(R (R Z487 u73 73) u90 90),(R (R Z487 u73 73) u90 90)⟩,Z1437,(R Z2456 u44 44),Z3591⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),(R Z2698 u124 124),Z3862⟩,⟨Z903,(R u101 Z1939 101),Z2881,Z3956⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4066,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1206,Z2343,Z3373⟩,⟨⟨(R Z569 u44 44),(R Z4141 u43 43),(R Z569 u44 44),(R Z569 u44 44)⟩,Z1512,Z2486,Z3653⟩,⟨Z774,Z1760,Z2762,Z3899⟩,⟨Z989,Z2031,Z3178,Z3976⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
