import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 170428463505446) (lf 1843297) (lf 3457393)) (node (lf 1220629) (lf 11732696719070832476190) (lf 9150666052579048063144) (lf 126455112319016)) (node (lf 14966579355) (lf 1794243) (lf 1126035161941164210) (lf 16107724912)) (node (lf 57727112241161) (lf 48934106603545) (lf 3211535) (lf 57727112241161))) (node (node (lf 13221666949) (lf 16711590041) (lf 1013430876934635680) (lf 3539327)) (node (lf 117110136316053) (lf 106115691421857) (lf 139104127639781) (lf 13087703092)) (node (lf 123705863938193) (lf 778319) (lf 16577650871) (lf 2031823)) (node (lf 90673421238059478307651620) (lf 15101272217) (lf 3522857) (lf 90673421238059478307651620))) (node (node (lf 6198790635083801870468) (lf 33539064504365) (lf 1062977070777794724) (lf 94568200896536)) (node (lf 118209782145171) (lf 15369674949) (lf 69826572574823) (lf 116560447045686)) (node (lf 24741763391493) (lf 8855446076609906966672) (lf 139105067180253) (lf 139652339056726)) (node (lf 26941055115281) (lf 68725987057749) (lf 3391803) (lf 26941055115281))) (node (node (lf 1187857) (lf 106115557138605) (lf 62129454227497) (lf 12886179868)) (node (lf 32437539397651) (lf 14027366537) (lf 111225898279994892218925104) (lf 139650460008506)) (node (lf 8412526040113757855906) (lf 990910679573217428) (lf 1148555360443678910) (lf 8412526040113757855906)) (node (lf 12148170899) (lf 139103053652125) (lf 3318163) (lf 12148170899)))) (node (node (node (lf 1597573) (lf 12819292327) (lf 106389051217826615441096736) (lf 3449251)) (node (lf 29139004497941) (lf 140200686117051) (lf 15906726115) (lf 98967589650476)) (node (lf 1318945) (lf 1679437) (lf 827477) (lf 17047249022)) (node (lf 10920940892388331913224) (lf 14564384981) (lf 3326223) (lf 10920940892388331913224))) (node (node (lf 581639) (lf 16711491737) (lf 15772475619) (lf 12483354682)) (node (lf 117110136283269) (lf 12953559201) (lf 132507057823949) (lf 117659824472116)) (node (lf 123708011454617) (lf 1827023) (lf 136905708339416) (lf 17047347326)) (node (lf 130304812884133) (lf 14967087323) (lf 3391797) (lf 130304812884133))) (node (node (lf 918828891648401540) (lf 68723570860061) (lf 13208364209916567142438) (lf 10201194520)) (node (lf 1253401) (lf 117111747289221) (lf 132507192058031) (lf 12886425658)) (node (lf 125905424130211) (lf 14430134419) (lf 139104999932092) (lf 131956697071716)) (node (lf 132503030849709) (lf 123709890978005) (lf 3227975) (lf 132503030849709))) (node (node (lf 10805715081) (lf 139101174472861) (lf 15638257893) (lf 116558702215196)) (node (lf 120409073868947) (lf 972891882010476680) (lf 1085498367650955440) (lf 14228652116)) (node (lf 1368103) (lf 1540282755513507910) (lf 70927023841393) (lf 1368103)) (node (lf 12550824099) (lf 53332690034775) (lf 3514795) (lf 12550824099)))) (node (node (node (lf 1597587) (lf 12953510041) (lf 106390194929469984315408416) (lf 3416479)) (node (lf 46732801187861) (lf 140200551866551) (lf 1941613) (lf 116559775957036)) (node (lf 10625756950164884652048) (lf 15906513101) (lf 16712130791) (lf 14362992726)) (node (lf 32438747504683) (lf 136904298930391) (lf 3473689) (lf 32438747504683))) (node (node (lf 1630343) (lf 1414164371881811994) (lf 13134568226422339960868) (lf 14228185172)) (node (lf 1237015) (lf 1614019) (lf 139104127590605) (lf 131953475846196)) (node (lf 11476967587) (lf 62128917192721) (lf 16980598971) (lf 126458065109076)) (node (lf 16040468655) (lf 14967070931) (lf 3522869) (lf 16040468655))) (node (node (lf 1302673) (lf 106115557187765) (lf 8781695141208057757862) (lf 125354526933016)) (node (lf 10330573015638421454856) (lf 12027664488512300269574) (lf 8855513644349823500462) (lf 116560715481146)) (node (lf 125905692598437) (lf 119311307530437) (lf 1720445434923434078) (lf 131956831289446)) (node (lf 132503030833297) (lf 139103053766813) (lf 3244363) (lf 132503030833297))) (node (node (lf 7674638256168252833928) (lf 7084401006900703232156) (lf 136905372803301) (lf 94569274638376)) (node (lf 103914386137229) (lf 1044953874766004360) (lf 2023635) (lf 15436611686)) (node (lf 56628003282983) (lf 1540282755446259734) (lf 3187075) (lf 56628003282983)) (node (lf 1387141674136010772) (lf 69825498701855) (lf 3424615) (lf 1387141674136010772)))) (node (node (node (lf 11074084997) (lf 12953493673) (lf 1013431976714764496) (lf 3539325)) (node (lf 117110136283283) (lf 140200551833759) (lf 68727060930605) (lf 139649520484396)) (node (lf 123705863954585) (lf 14832738445) (lf 17114783959) (lf 15436734566)) (node (lf 129205167038635) (lf 16711885013) (lf 3359011) (lf 129205167038635))) (node (node (lf 11342520453) (lf 9224227824150619963546) (lf 1062977070778040516) (lf 2031623)) (node (lf 47830836387863) (lf 1613893) (lf 8855504637150434525356) (lf 102266795671606)) (node (lf 8338730055520019054755) (lf 132505178579089) (lf 16846250171) (lf 139652204838996)) (node (lf 12819226791) (lf 16846119067) (lf 3473719) (lf 12819226791))) (node (node (lf 1433735) (lf 103916399665309) (lf 1908841) (lf 139648178307096)) (node (lf 10268876937) (lf 14564253893) (lf 62129856946257) (lf 126456320278586)) (node (lf 125906229502117) (lf 121510599237781) (lf 1720444884026638398) (lf 138554572243056)) (node (lf 8855234388183685070992) (lf 139103322218701) (lf 3424599) (lf 8855234388183685070992))) (node (node (lf 14161191059) (lf 34638576148511) (lf 15638241449) (lf 11274936360)) (node (lf 4228128799) (lf 1794253) (lf 2056371) (lf 17047224446)) (node (lf 8486322024707362447494) (lf 9076770979996205891734) (lf 3350935) (lf 8486322024707362447494)) (node (lf 12685058197) (lf 140202699612319) (lf 3285391) (lf 12685058197))))) (node (node (node (node (lf 1106053) (lf 170428463505430) (lf 53332690018385) (lf 3482023)) (node (lf 15944596496403) (lf 106115691405495) (lf 1925227) (lf 131952670539816)) (node (lf 12819095703) (lf 1925315) (lf 1024101) (lf 2031683)) (node (lf 10920940892388331929636) (lf 53332287348761) (lf 3244303) (lf 10920940892388331929636))) (node (node (lf 13221798021) (lf 12953395353) (lf 15504023779) (lf 10470088732)) (node (lf 99516339626117) (lf 12953575601) (lf 130307900350637) (lf 12080242740)) (node (lf 123708011454621) (lf 909391) (lf 9372063017957162926262) (lf 16912449615)) (node (lf 90673421238059478307602444) (lf 136904298930329) (lf 3375405) (lf 90673421238059478307602444))) (node (node (lf 1155085) (lf 33539064504349) (lf 1892455) (lf 98966247473176)) (node (lf 6715326495144419672198) (lf 14295801989) (lf 110621361578709332567638062) (lf 125356540198966)) (node (lf 55528357437477) (lf 14430150867) (lf 139104127525053) (lf 125359358771296)) (node (lf 62125695672361) (lf 53332555767837) (lf 3277119) (lf 62125695672361))) (node (node (lf 2214731785) (lf 106115557138589) (lf 1621357445551800420) (lf 13087506460)) (node (lf 102814874558611) (lf 15637979273) (lf 132507192107217) (lf 1597632)) (node (lf 8412490009117514285188) (lf 972894631594852500) (lf 1148555360443547838) (lf 8412490009117514285188)) (node (lf 12550856883) (lf 8265136760400524181660) (lf 3375457) (lf 12550856883)))) (node (node (node (lf 1204359) (lf 12953510069) (lf 106390194929471084095537184) (lf 3219847)) (node (lf 46731190542357) (lf 140200686117047) (lf 16846266603) (lf 12886310956)) (node (lf 53328528793625) (lf 7315529805) (lf 827445) (lf 14227767375)) (node (lf 15637749925) (lf 136903762043093) (lf 3375385) (lf 15637749925))) (node (node (lf 1122439) (lf 864791196094234776) (lf 15504007331) (lf 1572999)) (node (lf 6641530511650192507012) (lf 12953460897) (lf 132507057823917) (lf 123157382692916)) (node (lf 123708011454609) (lf 1958095) (lf 17114833147) (lf 117661971955796)) (node (lf 8707709974640019669132) (lf 14832853203) (lf 3424565) (lf 8707709974640019669132))) (node (node (lf 918828892453707908) (lf 33538661785629) (lf 131407277777095) (lf 13892780056)) (node (lf 10330320810210796666888) (lf 125908377182341) (lf 140203907735727) (lf 13087752250)) (node (lf 99517413499043) (lf 14698569875) (lf 1139548160517701820) (lf 16644866148)) (node (lf 132504104607919) (lf 139103322218715) (lf 3342663) (lf 132504104607919))) (node (node (lf 11879456905) (lf 139100905971885) (lf 136905372803303) (lf 125354795368476)) (node (lf 837756402579759250) (lf 1044949476048404616) (lf 1085497268139327664) (lf 14362869846)) (node (lf 30239321546787) (lf 1540282755513507862) (lf 70927023841377) (lf 30239321546787)) (node (lf 12550824083) (lf 69825498701915) (lf 3539297) (lf 12550824083)))) (node (node (node (lf 1597603) (lf 16711688375) (lf 123710025212121) (lf 3441021)) (node (lf 99516071190675) (lf 140200551866543) (lf 62129722712109) (lf 125355869110316)) (node (lf 106113677910173) (lf 14832738501) (lf 16712130775) (lf 15034081376)) (node (lf 32438613270563) (lf 16711885015) (lf 3490073) (lf 32438613270563))) (node (node (lf 1122313) (lf 7010609527555859234970) (lf 130307497681061) (lf 15033491552)) (node (lf 30238247673875) (lf 1630403) (lf 139104127590573) (lf 16644472884)) (node (lf 12013838499) (lf 12396716465226540220432) (lf 17114816747) (lf 131955623329876)) (node (lf 11745452199) (lf 16846151899) (lf 3359031) (lf 11745452199))) (node (node (lf 1433745) (lf 106115557187741) (lf 9076843046387410583718) (lf 131951596797976)) (node (lf 10330573015638421438472) (lf 12027736546106338197510) (lf 9372026984762365821102) (lf 117660227125306)) (node (lf 125906229469349) (lf 121510330785941) (lf 1720445434923434046) (lf 16644882534)) (node (lf 132504104607913) (lf 123709890928845) (lf 3178833) (lf 132504104607913))) (node (node (lf 10134659219) (lf 9298023808193998979228) (lf 16175145189) (lf 98967321215016)) (node (lf 6936696433977169445004) (lf 12175328519692063703106) (lf 2023603) (lf 16107700336)) (node (lf 56628540153895) (lf 9076798002144061571270) (lf 3195139) (lf 56628540153895)) (node (lf 12148170917) (lf 140202833862875) (lf 3457383) (lf 12148170917)))) (node (node (node (lf 13221568645) (lf 12953493657) (lf 1013431976714764448) (lf 3359103)) (node (lf 117108525703317) (lf 7084410014100092207262) (lf 68726792233005) (lf 100067638165556)) (node (lf 123708011454623) (lf 8707854109071898083468) (lf 17114783927) (lf 16107044943)) (node (lf 1053937981860438178) (lf 14564368537) (lf 3375401) (lf 1053937981860438178))) (node (node (lf 10268844169) (lf 9224218816401005428890) (lf 1062977070778040484) (lf 2031751)) (node (lf 47832447000599) (lf 14295867589) (lf 9298240007368015970476) (lf 12886392886)) (node (lf 1351717) (lf 16175079633) (lf 16846119099) (lf 125358687682646)) (node (lf 16040452263) (lf 9224371956933029675162) (lf 3506487) (lf 16040452263))) (node (node (lf 1695903) (lf 139100906021045) (lf 62129454243941) (lf 94568469331996)) (node (lf 7969714099905612644488) (lf 15637995717) (lf 111225898279995991999184944) (lf 131953878499386)) (node (lf 125905692565637) (lf 119311307415701) (lf 140204578824383) (lf 16913465468)) (node (lf 12282405043) (lf 139103053717709) (lf 3473751) (lf 12282405043))) (node (node (lf 10403111059) (lf 69823216705591) (lf 16712081641) (lf 13892911144)) (node (lf 6375612447) (lf 1925325) (lf 1859795) (lf 14228676692)) (node (lf 1384489) (lf 9076798002144061472918) (lf 3449251) (lf 1384489)) (node (lf 12148056213) (lf 8265145767599913156766) (lf 3309935) (lf 12148056213))))) (node (node (node (node (lf 1204357) (lf 170427993604118) (lf 53332555735073) (lf 3539313)) (node (lf 46730922074131) (lf 106115691405487) (lf 7449976939) (lf 16644374568)) (node (lf 14966579351) (lf 1925339) (lf 1024085) (lf 2031811)) (node (lf 10920940888539839889416) (lf 53332287332377) (lf 3260687) (lf 10920940888539839889416))) (node (node (lf 188423) (lf 16711688361) (lf 15772459235) (lf 11543830572)) (node (lf 117108525670533) (lf 12953575585) (lf 139104127639725) (lf 13893009460)) (node (lf 106113677861009) (lf 1712335) (lf 16712130793) (lf 16913129596)) (node (lf 103915728511141) (lf 16711884953) (lf 3522861) (lf 103915728511141))) (node (node (lf 24740957921293) (lf 33539064438813) (lf 1612349146718330950) (lf 102264782405656)) (node (lf 7896026205551489900678) (lf 15369543813) (lf 132507192090855) (lf 16644489270)) (node (lf 55528894308389) (lf 14698586323) (lf 139105000063196) (lf 16644833376)) (node (lf 62125695639569) (lf 53332555702301) (lf 3350935) (lf 62125695639569))) (node (node (lf 5435957257) (lf 139101174472885) (lf 132506789404901) (lf 10469629980)) (node (lf 120409073885339) (lf 15638143185) (lf 1085498367919587536) (lf 1572943)) (node (lf 8412526040113556504708) (lf 990909030104334484) (lf 1148555359906676926) (lf 8412526040113556504708)) (node (lf 12282388643) (lf 9298167940976811278492) (lf 3440993) (lf 12282388643)))) (node (node (node (lf 1335431) (lf 16711606453) (lf 106390194929471084095471648) (lf 3375485)) (node (lf 46730922074117) (lf 140200686117039) (lf 15906726059) (lf 13087637548)) (node (lf 53328528777241) (lf 14027432133) (lf 696373) (lf 14228774996)) (node (lf 11879653513) (lf 119311441764505) (lf 3408153) (lf 11879653513))) (node (node (lf 1237127) (lf 1116992775226982552) (lf 15772442787) (lf 1597575)) (node (lf 7822122132367603810436) (lf 869299194305052832) (lf 139104396091597) (lf 125356405981236)) (node (lf 1306066984232058915) (lf 1712209) (lf 16980599019) (lf 123159530176596)) (node (lf 7449485359) (lf 16846135515) (lf 3473717) (lf 7449485359))) (node (node (lf 9961593105864873607174) (lf 68723570810909) (lf 9076870068535266394310) (lf 116558433779736)) (node (lf 10330573015638421454868) (lf 8412670172895966150788) (lf 140203773485287) (lf 12482895930)) (node (lf 125905692565667) (lf 8043744303020015894674) (lf 139104060407996) (lf 138553766936676)) (node (lf 106114751766673) (lf 139103053766869) (lf 3162443) (lf 106114751766673))) (node (node (lf 14026940553) (lf 139100905971869) (lf 16175145191) (lf 16644276252)) (node (lf 981871590655615122) (lf 1044953874094915720) (lf 2056439) (lf 15033958496)) (node (lf 56627600613411) (lf 1540279456911376406) (lf 70927023743073) (lf 56627600613411)) (node (lf 6863008549520194945170) (lf 69825498701911) (lf 3457381) (lf 6863008549520194945170)))) (node (node (node (lf 873787397950718084) (lf 16711606441) (lf 123710025212113) (lf 3473789)) (node (lf 117108257235091) (lf 140200551866527) (lf 68726792478765) (lf 16644407340)) (node (lf 123705863954589) (lf 15906480325) (lf 16712130743) (lf 15301640271)) (node (lf 58827831877675) (lf 15101272277) (lf 3522841) (lf 58827831877675))) (node (node (lf 22541666164741) (lf 9224227824150620029098) (lf 130307766132901) (lf 15301927012)) (node (lf 47830433718291) (lf 1728707) (lf 130307497500845) (lf 138550545711156)) (node (lf 11476983971) (lf 15101206733) (lf 17114816731) (lf 16644735060)) (node (lf 12819226795) (lf 14967070875) (lf 3408183) (lf 12819226795))) (node (node (lf 1695889) (lf 139101174472891) (lf 9076870068535266164902) (lf 16644243480)) (node (lf 88520954912905) (lf 15503909063) (lf 9372022478413690945710) (lf 123157785346106)) (node (lf 125905424130181) (lf 117112149942421) (lf 1720445434923302974) (lf 139653412798566)) (node (lf 132504104607889) (lf 139103322218709) (lf 3359063) (lf 132504104607889))) (node (node (lf 10403094675) (lf 1564735) (lf 16712016101) (lf 102265856147496)) (node (lf 8117414157133615939732) (lf 1695949) (lf 2056419) (lf 2031808)) (node (lf 127005875298467) (lf 8191327264458147414166) (lf 3227907) (lf 127005875298467)) (node (lf 99517816152213) (lf 140202833862871) (lf 3539303) (lf 99517816152213)))) (node (node (node (lf 11074117765) (lf 16711688373) (lf 1013431976714698912) (lf 3383707)) (node (lf 99516071190661) (lf 9371810785588483047582) (lf 132507057873125) (lf 102266661453876)) (node (lf 106113677893785) (lf 663631) (lf 16577781975) (lf 16107823216)) (node (lf 1053944579064430763) (lf 136903762026649) (lf 3408169) (lf 1053944579064430763))) (node (node (lf 11342585993) (lf 9224227823600260169882) (lf 1044961022799544484) (lf 16912539772)) (node (lf 87421443301523) (lf 15369609413) (lf 9298226494919463764140) (lf 12214460470)) (node (lf 24741763391523) (lf 15101206673) (lf 2072701) (lf 16644751446)) (node (lf 16040583343) (lf 1810525) (lf 3522871) (lf 16040583343))) (node (node (lf 1695919) (lf 139100906021037) (lf 57731273498665) (lf 98966515908636)) (node (lf 1269787) (lf 14564335815) (lf 111225344864161882050265136) (lf 16644522042)) (node (lf 125906229436549) (lf 121510330671253) (lf 140203773386943) (lf 17047683198)) (node (lf 12550840499) (lf 121510330736797) (lf 3490135) (lf 12550840499))) (node (node (lf 14161240211) (lf 69823216672815) (lf 136905372803241) (lf 116559507521576)) (node (lf 14966595743) (lf 1794255) (lf 1859763) (lf 15033983072)) (node (lf 57727112241189) (lf 1777753) (lf 3482023) (lf 57727112241189)) (node (lf 846776247694688404) (lf 9371954918371161129118) (lf 3375473) (lf 846776247694688404))))) (node (node (node (node (lf 1335429) (lf 1396149973036613654) (lf 106390194929471084095537232) (lf 3252619)) (node (lf 15944596496389) (lf 106115691405471) (lf 16040960235) (lf 139649252048936)) (node (lf 14966841503) (lf 1053962173398220994) (lf 1024053) (lf 16913031292)) (node (lf 10920940892388331929608) (lf 123709622509781) (lf 3293455) (lf 10920940892388331929608))) (node (node (lf 319495) (lf 16711688345) (lf 15369789603) (lf 12080701492)) (node (lf 117110136348821) (lf 12953559217) (lf 139104396091621) (lf 116560312827956)) (node (lf 123705863905425) (lf 1695943) (lf 16712130777) (lf 17046683727)) (node (lf 103915460010125) (lf 1794139) (lf 3375413) (lf 103915460010125))) (node (node (lf 24740957888517) (lf 68723570860077) (lf 1612349146718330918) (lf 12886147096)) (node (lf 7896026205551422750854) (lf 125908377247941) (lf 140203907735783) (lf 139650191573046)) (node (lf 55528894341157) (lf 14295916691) (lf 139105000063164) (lf 126459138850916)) (node (lf 106114751783085) (lf 68725987057693) (lf 3547567) (lf 106114751783085))) (node (node (lf 9731940489) (lf 139101174472877) (lf 136904835916005) (lf 13892812828)) (node (lf 102815008776339) (lf 1044953874766020804) (lf 1085498367919587504) (lf 1695936)) (node (lf 8412526040113757855876) (lf 990910679573102740) (lf 1148553160883421374) (lf 8412526040113757855876)) (node (lf 12282388627) (lf 1826911) (lf 3490145) (lf 12282388627)))) (node (node (node (lf 1335443) (lf 12953510057) (lf 106390194929471083827036192) (lf 3391869)) (node (lf 46732801155093) (lf 140200686117023) (lf 16040943787) (lf 13892943916)) (node (lf 53328528744465) (lf 14832771277) (lf 17114800375) (lf 14362001487)) (node (lf 1400875) (lf 15101272279) (lf 3424537) (lf 1400875))) (node (node (lf 1368199) (lf 1414164371881812010) (lf 1876069) (lf 1695879)) (node (lf 7822230218758660702340) (lf 581699) (lf 132507057627309) (lf 126455917625396)) (node (lf 11208532131) (lf 62128917192781) (lf 16980599003) (lf 125358553464916)) (node (lf 12819243183) (lf 14832853147) (lf 3506485) (lf 12819243183))) (node (node (lf 1187975) (lf 68723570745373) (lf 9076870068535266394278) (lf 117657945423896)) (node (lf 10330573011789929414664) (lf 1630279) (lf 140203773452463) (lf 13893058618)) (node (lf 125906229436579) (lf 1744981) (lf 2089087) (lf 139653278580836)) (node (lf 132504104607917) (lf 121510733455517) (lf 3195211) (lf 132504104607917))) (node (node (lf 14027202705) (lf 139100905906333) (lf 16712016103) (lf 139648446742556)) (node (lf 1286173) (lf 1044953874766020744) (lf 2023651) (lf 15302393956)) (node (lf 30239724216359) (lf 12617996333166656798742) (lf 70926889525345) (lf 30239724216359)) (node (lf 1482805) (lf 53332690001951) (lf 3359079) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 16711606425) (lf 123710025212065) (lf 3506557)) (node (lf 117108525670547) (lf 140200551833775) (lf 62129722662957) (lf 138550008840236)) (node (lf 106113677910169) (lf 15906611405) (lf 17114783975) (lf 15302516836)) (node (lf 102815948431523) (lf 136904298930389) (lf 3326241) (lf 102815948431523))) (node (node (lf 22541666230281) (lf 9224227824150620029082) (lf 130307497435301) (lf 16107233392)) (node (lf 30238650343447) (lf 1859779) (lf 139104127393965) (lf 139650057355316)) (node (lf 12013854883) (lf 16174948557) (lf 17114816699) (lf 138552693194836)) (node (lf 16040452267) (lf 14698569883) (lf 3424567) (lf 16040452267))) (node (node (lf 1302663) (lf 103916399665325) (lf 9076870067985174806694) (lf 138548666662936)) (node (lf 10805780629) (lf 8486466157489704943750) (lf 1974385) (lf 125356808634426)) (node (lf 99517413499013) (lf 121510599237829) (lf 14093889002892771967038) (lf 16644964464)) (node (lf 7084346957107568115856) (lf 123709890928797) (lf 3408215) (lf 7084346957107568115856))) (node (node (lf 12013707411) (lf 34638576148527) (lf 136904835899561) (lf 12886278184)) (node (lf 8117414157133615890572) (lf 1679555) (lf 2056403) (lf 16913006716)) (node (lf 6715398561535624495238) (lf 9076798002144061571222) (lf 3252619) (lf 6715398561535624495238)) (node (lf 12685058213) (lf 140202833862815) (lf 3228009) (lf 12685058213)))) (node (node (node (lf 11074183301) (lf 16711590057) (lf 1013431976446263456) (lf 3441023)) (node (lf 117108257235077) (lf 12953575613) (lf 139104396091627) (lf 12886376500)) (node (lf 106113677893777) (lf 647239) (lf 16577781943) (lf 2031695)) (node (lf 1417261) (lf 16711950553) (lf 3457321) (lf 1417261))) (node (node (lf 11342651529) (lf 1548349) (lf 1062975421309026468) (lf 17046757502)) (node (lf 118207768879251) (lf 13758931077) (lf 1957999) (lf 13893025846)) (node (lf 29140078370853) (lf 16174948497) (lf 14020102025498287898684) (lf 138552827412566)) (node (lf 8781505959783715651750) (lf 53332555816989) (lf 3359035) (lf 8781505959783715651750))) (node (node (lf 927837191354318982) (lf 139100906021021) (lf 62129454243881) (lf 102265050841116)) (node (lf 32437673631771) (lf 14564253833) (lf 111225898279995991998988336) (lf 138550948364346)) (node (lf 6641602578041397330052) (lf 990910679573217476) (lf 1148555360443678942) (lf 139654889193596)) (node (lf 12148170915) (lf 139103053717661) (lf 3539287) (lf 12148170915))) (node (node (lf 7748434236364146507923) (lf 69823216672799) (lf 16712016041) (lf 125355600674856)) (node (lf 10671579287) (lf 1925327) (lf 1728691) (lf 15302418532)) (node (lf 57727649128487) (lf 53332287348821) (lf 3547567) (lf 57727649128487)) (node (lf 1499191) (lf 9371950412022486253726) (lf 3408241) (lf 1499191))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18c437d45f38c4617ca2f4c6350bd1178631f85e08b8b18942e244c38a5e130a183c62f060d0ace01882b282f30c9c0bc42d7864e0b5a169c31f05a50b4618f82d085a70abc16942d1855e0b42183c62d060d004e009830680130024183401180220c1a00ac7010029182e37e80148c0f1c1c00a46038e0a0052300c6e3002917de35080148be7198c00a45e98dfe00522f0c70900291716346801486030c0400a42b38566005215ac2b500290bde17b801485630ac400a42b7856e00522cbc5c50b2d01362f0804c8b93181c2fb45c78c0e1722000c60b000116862e385a08b4b171c2d245c18c2217022eec5e90bb9166630186008b0f180c2f9412d8c3a1664096404d8b0e01322c1c5830099159e41a85668c13009430445d5856217523d8c32b0fed1e7e15b879e8f571ec43d547dd8702210a3dcc3d31035155e2b6855685070a0c41944c3868a1f721a0c32309850cce18e833285a700a416942d180520b420bcc2b30f7101060158040818f0c941a0402d805a031a061c02d0185031601680c4805f00bc0bc44d1865613420bbc02f02ed0ff619483fc869b0ad41a644d38656134a1ffc32907fd0fee19483fa85af0acc16b44d5865613520dbc1b71059212619e805e908f130422348458a3a0b54226484381760daa2b9c4ef087d00062b980008b7f18742df4841884e04e20e4c1d10392017a41fc197046920f629c82348ff30eb41d485628b0b12ac22044f9899a15821bdc329064a107a1bac37509e20dea140c2810b0a013211cc4c70ff21762119c23909f208ca41dc1450d251fb636a86e107da1b4a2b3c56710750b3615882cc871f11b426384e886ef14641fa838f0fda158a05fc2750469012e05f8376803b0074025483b89d213ac18b8487060d20e61d583a906e520de189830f05cd051e0a3813f0cfd159e15882b305cd0a6614b829900bd15962b384ed0ac920d6195832509d120ce0f18253046d06160198184906311cc21c482f81620f9c1bb482d891e066a1f4c3e906d1176628b84c7089915ee05d810d06d6102c2bd85d8905712b42a2482987160dda413c7710b3520960ee825703f9208e278835e90430d0c1c483608fbb0f341dd476d86c613fc0fe4609816e02cc2bb41cd8176080a0e3c1cd038e017a2cac10d0821163e304858e8aff15fc2ca45818b0201322e8c52b0ba21ce438487290fba0aec29587090e52174439c875d0a5a1db427b839906bd207e2c680d2903b089437c481b89ee1084186835e83b30764156459f88de14a22bec57d0b3d206610e875c902f05640fe4815843a1be22e8c52b102a1d72179c5d105e5205629586f9043a14ac28686b690270e7c408c4750a510626133854c828305040c4427782de09dc10045938bd2164a407c2c508791dde08c8776901b108c28e82d508d2114a3edc173040117e622e8173030517563ed854706261f722e1c3cd1019059e30e85d482c3058400381668b0b16142fc85c2901b0d141b2480b84ca1522404c423058211a421e480782aa0b2c21e4805893e1392401c4c508521132400c34506bd1ffe24e87fd884a10e23fdc09f06c51fe627a85608f8314ac3e041cb83aa072c02f45cd867e017a2b8c5710b9a0bca2abc4c107da155a3fbc48709a606f40db82348fb715342a4849f095a1f6a3fac27b04051fce19d841e8fe30b0421c4295884e10ea149c293052a017a3f7c6ef094e1bca3f6c4f706ed1fae04d83df06860d823d7c2850f5d1fa61f685548fcf0e6c04d80da8fcb11ec29447e38a5615223f0c4fb06c11f7e19a84208fbb14b43edc52f060d1f661ef82690a911f5e146828f00bd1e562b783c1082117be3ca85ee8fab143c29447d38a1a1f4628387368f9f1acc3e6c50d0e691f2e3df86a70a121ab23e4c4230871052e0a581fc8f8f0564259843a8f8b0c5418985448f8714ac2a247c1898e15823dfc50b0f7b143439747bb85aa14741bc47b98a22144c16b47b789de10ea3dac2c108791ece00a87b185620acc17647af850e017a3d6c325064e0bba3d5c2ef05da0c34166457b8af617923cfc4fb084e1e7c1b146cb81321b2a3d4c2270d091e9e25985468df71bec00a47a58452088c37a47a38c621c3402f47a1874a0e6c39a479f812a0052365c34700fd18a636586290029074e0e984e88f3b144423385288f370c4c2a647998ede166a3cbc10101d91e5630e85fc8f2703342d9c5b30c3a162a2e7c04d05e6160430585ce86a313ec1a8843c8f2311c4294478f87be15223c6c52b0a8d1e2e1ea83608bcf17a42f345ff8c1e17fa3c4c4db0aa21e1e30d85fc8be318242f845bd8afe16f230dc61d0c351e1629885008f070fb4205478187be152a3bfc61f0b6f18242db477d8c3e18242ec44dd89220cb426e477b82e6111a2d8c57f0b6116a61a183728b1b16a4308858c8ef302541a383608eef049c02f4589814e07f22bcc5cb009a15e42c44775878e102a3b9c4ab02b210ea307c6110c1d1dc630e85ee8edf18742d94163800a003c0b14577800201342b9860b0b0115d600085770ae917b630185ec8edb0f341ed830685230a2c14882708ed7000417985750c0e17423b4c3d50a891d9e13285468b5715ec2d541218c2216a208ac121022a017a181c30300291d9605d83c587060db2197c32f078a10423b1c3bf07d2102a3b0c2c106bd) (q (ReplayFast.packedGroup 6 0x1b761a1835e8db710a428046d5879a0d82367c2c30ff50c362388439061a1ae627584e503621352346c47b031119d629783cd0a91167e28883990b3d19162f7844486b70a3426841898a261fda04ec1bd09a1024e45786dd0d3a142c36b84750d3a142c36b850d0da2141c36f86dd0126191436a86db0cea1ae4346809d11620d1429781890a0201dc31482cb003e10f20c4c50d0da21b741cc88c2813b1a7428586d70a1a1b4428386df0d722314346887306b6057c04e842510860624364409d8d1a1ae428686d10a161b5c439862900ee01e428386df0dba024c32286d50db619d436784390a020b1c297852d0df9024e35c868d01261a7428686d1013e025431440938d721a3404e80930c511b5636e86cf0daa1b44282850d0a121b7c34e86d708e222e445f46d5918a1b7435c868d0dc21a74283850b0dbe1b5c23884a70daa21cc1ad815f04ce1b221adc6e10d3a142c36b86dd0d1a10ec220835b118521ce165801f08811b8635c868d013202a431446b98dba1ae4456869d0a1611d436b46d98ede1dc443946d58a8e153429688428d731b2435c8645044e1b7235cc6b90db91b4e1b5885b01991ae636a86db0cea14a40648007001e1a341cc88ad015d19d646286750a1e145428885130dc21ae436c86d30fe702ec3f6c45f02e6130410288a3088d1b5636a87ed0dbe0324003800f0d1a1b3c3f986d1015e14240fc88bf0dad1fce36a87ed0dbe1a341ad88ad0d3a142c36b8427094e10e23f6c68d0a0a141c28186d10d3a1b5c1ad8427029e10f236ac6d511921ae429488c50cea1a34040850f0a22144c36c86d302e602ec10285bb0b261774066836b0fda04241f387f28dab1b5436e48c98a2a14a236ac37d0192001c007868d0daa1b44456869d0156141c28586df0dae0f7c21382c10ec210e41a288b0918f109c0a787b48dab0e141c086d507221b4a462c6dd044a1b22461c4ef0a51210e36783cd10852306287852b0a0122ce08680cc8d1b22cc36886dd0a1a1a3245fc4a70a8e175427a8438917b0c4c22048bb890e151a459c6dd11661b5c285868c9173099436448b3858222bc34e85070dbe1b742e188b1116622de23a8438916b05340ad83029167170c36784fb084a210c1b248b18d9e128425886fc915f1b74456c21d0d91210e1ed86fc8fdb1b4c3f6884291570e6c1b14253847a08d412980ec9153144c1c585a8907f07a441f48a783d6038c11b4579839a22443ee42d1888e11140b8857905a122960b987db0892228e2c385b89093106c21083f71091034e1e483f3083502e601a808701a502d605c80b50aed1c160a185f90e0a166a450c0a11049227e160843d113b13ec1b1465f84c6197a439c173088e12fc43982008bff17fc26d489b8b1e179244cc3ed0aa1225e2888453089a22560dd81768723144c1c885288b0b05642c2489386760e7c21048918bba16ea060c0c106921eea447c1e103be180a3cac3850662043c3ca488d84f61fa43bf81cc911711bc357488984f6221e3ed877f109d22161a581e10a0109e62118772816f02dc13c488384f6154a085c10b016e0342440c42308d210ea0a0c87f0aea00d40a0487f827a05ac0c1487d884e10fa13cc2790405181e39280130012004430346118e1a184243dc4a70a8921e6296852f0d8d212e296852f002b005442548778d8e12b43794015894e12c438e80130012004400a484b8e921c5c25680130012212a43ac52d0a5e20ca30ec61d0d1521ce13a856090e30994136866090df0ad415b850090db0c74190840e90a31474234885090d712cc2a5486986460c842a84867897e113a432c4c10aa120c615e883090c70af423484388f13117c26087888f0f1e1c26d48618a5a12842a546118012184241dc26d0a9120b610986c28d8f1b9c41645f3801217ca2e9c50f0a2a1b1a2b8c13f10750cce19985710ba5217e109869e90bb12c425088338d4a20ca42dc1670b1521660e1868a90af108c233843a90ab003c00380ac90a7113422981bb09a5214616a8423101a11340dd84d302ee121c097843a8efb09a407b43698aa21df41b4484f8982154a2e3c5830b8e0b4a426c39310211bf600486fc8e131c842a6849f095a1a8429785488d43002435047018e421c24380460981a6033401b8608825b064c09646fb8e1a099c38486fa8b8b00242e2484b802217a241ac6a50a9a152424f84ad0a5e20ce0098011001217da416c01300220024300461d8a9214bc2a684b7094a1b9c38480130c39206e23787f7872614a2384c5490a9a14b429784b700111c1e288859e8b8b004400985c48e0b1dbc3ed47018a921534296852f096e1a8237fc7db0f32060a37ec013002218a22f9c013002217ca37dc5490a9a14b429784b70c23004c30846e38a1e158a350c0130022180a0c8c1910aed1a36364821d0d39198e40a86b68c7b1bcc10e86b08c6f144423585288c6b05bc10040ff8a2e1334226407b81fe01ec016463389ee0d82318c4250a010a0e072853b050518be18b831506c9039e29d8625046d02f60f58347017a039c03f4627875e14ec31381e9047518b627f83648c4f14ec180862503d608ea228c45109de1152312c0e90601184600886108c470ac41b2461d8022180200ac6370029182e319860a8c0f18f430346038c76180a300c62b0c0117de31385f68c23) (ReplayFast.packedGroup 6 0x151a00ac7210dce089400a867a81870e6444f4015802a1c8202ec0e9046d016e0b987fa80ab053c0ae83470569005637389170dce244c00a83990a1a1c3200ac6e704260e8c00a86bf00aa144428987190fe61c4202ac3a30d7e01540bd832706520dcc38881350e3211bc2bd40558192015413a83a30dce05ec19382fd00ba016c19584fb09fe13c427b82130d7e09ec04980c30e2204d438c845702ee032c0078252826b02ec3f68014819704d40bb40c3864e016c194834880ab1b9c193805b06520154289822701960dcc1ba82130185032e1c9805580aa192c11386e680ab1c4402a871307461b9c48d83ed002a07342bc85b70e1a187c2cf85570e31015638886e705fa0bfc192832905ea015432589190d7e073405d85bb0b260e7c20f8109024617cc044850b01961c5c01984750f590e8e3948145119e14ac283872486930dd4061c3490185005639080150e3a0c94195847b09c901561d1805486f7006c02041d3827e07c20e7c1591049005600a872080ab04a41bd40158e3a0bf417f80550e2e0054303891d0a0e1a9202ac1d30e3a073c23d8054923b0874373405582f6017402a8325065613a40eb821d0a161a922bdc32700ba0cac288844d0af610ac0bb41cf8e3a0c9419586e7039e11ec274491b84261afa48cc2130dcd074e33d81d30e39244e113864a83a7244c192832b03a61b9a48bc21d0d4924560598204922711f439049118b8216d2487c47f0a51243628286e892171bbc484c50b0d3d241e113874a815f089c05749058ad21be2417c82f0aa9240e3a589018a061d6a47fc6f711fb140c37747518dee1a0e283869e8d03128c25a801288b7116c340874708be1d22340c45d08c21d4222dc67f0d06116c34048fb8d6a23e6285874c91ef0aec1ee835e91eb14ac479c547062e1522100c27b040116362c681f091e30e643b048ef8ba2202a476c50f10e5239e165862c91cb053c0fe45fb821e00dc068404d809a17ea468c227044a1152459c14510e522761ae8438907b123441e4867893e151a025c3490095181e254849d0c0d218e0b48866847b14e4246823c909b051429448498fe20b041cd889c90630f342a241c5806e0712186c4a906190d6e29a835a902b05e43f240e78016039a3c5c3430f1515ee193832b08a1071619881c48aef0e142bd435b860a0d6a05ac0270aed009601280b48b230dec42442398a2e08e229dc4690b21115623d845481cf14ec07347558846218a3a0c4a91061173625385cc8d1f144c42640ff885203fa2e2c68f0b891a8639086a0817b025405e462983ba18a236fc0310dbd05e6018817885af00c416b419b8e5200240cd466384ca22fa0a2c50f0cc6143c0a2850d0e71051628781450d6e1d04293c50b0e9d05160a284f10152149c16183628e83051427882cb0d0e007c2f0c39906c5051628785e10e9e0514343c4ef0a4a1ed22f0c50f11a20a120a2c50f028a20542f0463f833208ea2f0c74f050b142c35b4145850a143c0a284f1029a178404b839910390a1628782850c7e05e434388e7073211d416082e705da1a6603680408d0f0a1446881608cdf12942a345d38ade14fa2b9c0bb070622ca0a2c2850a1e234435b866f11da1a1c477875f0ba616d40908755010207c409d8145027e1d043a78699096615ca3aac50f11a21adc1cc84f106c61d0628582c10e9d174e28785d30a221d5428987410d0e05cc10280bb0cb3239432c48ef8a1e234428386b691db143c331823f0a1e13b4126824b0ebe1a642a48547094a0f341ed819a91d7202c37c48e9892214fa473c50f11cb089c37c48d18a1e205240ec2c106c50a16287881c83371ca400980110bc104c639a83430e7903a6142823b0262066a073c0e903d6003c002830501ce234411d48e3814a180a3fec2c108f21ff2470c52d0942151a37dc6fb0d21237e13485490a8e23761e8885c89ab13ac26a84e891af0bec46b48db8016000c00686008bdf17bc26d48d984f61fa246bc30507c5235629881dd04b608da469c36106be026415848d1836a066a265c28d09961582467c32b0652157a26ac48709a915ee1e1857a919b116c22348cb81360e6c1b3478b870e1e2a462c3f30a6a158a461c01b0599199e0f282b281230244044864c8be7199c2f948b98e42128425886a091631c84256849f0d4122be0da81b90271224e259878c8777004c449434b869601d41dd48ad8022002405548938022002418381ed10dd0fae161876c877f0efc1f5840a909f145c42747c18a56019428b87c103960a341c7484f899e0a342b045cd88ca1f2213cc46504f1047e1f084ad0a95044e08f811300bd03ce07a80f3063201222c8c423101a2254422438f871e01942e6435b87521fe41ad855e80cb131c28b855f020e1582031c06500c6103a270c34307160d8207cc0bb0afe16f406880f90399071608781c501a213842cc85908aef05bc0b585769037144440d446b8a1e11ac11c462983be078431445d982e622b44274455873e0cec17382ef00360104034806b1126107c1d485668473131c11c85d908aa10ac0dc8176915b1dfc10347878f0e154a000c085011a0002451c4f106c521ce1cc87e48eeb04343ba484388b6130422247fb88b6211a3fbc5110a511e4e3c982028dfb0de41b9810500e6030a370c5bb0bba0daa36fc39305ad))) (q (q (ReplayFast.packedGroup 6 0x12a615e84a88f070e0c3c1495b81761cf24a3c099126d0a5614a8937128e180a09ac0bb070604d2390c39908ea005a036c34906be0aec390401785820bb4173806d0082006400b889e92b313ec215892e92ab087c22a40f1858e0c6c0788364826b04d40e64953891a08ea44ec4f70a5a14bc44e434d872e0d324a7c4a10c2125063b787f4903f207c0f844a9895211022c4c1dd0b1124f605480990c0524ce29c86308b1309642c444eb895210e2257c4af09d524be1a488d2924f0254493492b858211e42abc7b50aae227a492c09f0e19008e01182b0869b0f541a6481387aa204c27888f0913b0b1c1af434d8f2213b443d41d78a2a075a03ec07d069921be004801310dd18d63b786349127039c49b48878a561f622aac27b0aa9205622e877a8b8f00a42e346cf87361b3a3c7c5310f1d0e8e23283a28fd315ac3f4460b84ce224a28fc3d50c1513e628b84f882eb147c0ba40e98a6203a20d9c39f1029032e0d980ca90eb096c49241d78a3e1d4a0d8c1b103ad171625885c4861b0bec1864863863e0c8c190836888ab0e7c40a845490b7055c41242cd8f8a0b323c2c3d90a89154e3b7861b0402218c2a94295829e0a521f0c3e10f0921261b6883590b6033a08fc835023d20be23f81888fd711d421d47af896e1b1a3c2c4b10a950dd61f0837480c7018c068476d817624f236dc4b70a95085e10b86f880ab0b0402a88088dab0b043b6805580aa0d8a2abc09f0f3d10b621287ae84870d1436a42178dea08a4025c04b0dd907ae1108682830b08843a8404b8dea24cc02580d98a0e1bda05ec8110ddd012e37a89330486012c37a82170d76250449780bd04f61b2406c8511129e061404a892a830b14441b086db079a0f6c0f586c681b3085c35d892f12821bd40258243017a09ec36486770de20b5c0b980d9012a027c300850b0a621bbc2138785030a1bcc3f78471113a21ea0c2c6f108be111c16084750d0e166c176813b0309036649789410486255a05ec6bb0cee036431b86f30ada144405e41eb885a07ac367860081b31bac37882d70aae1bcc23d87eb01b2142c4aa82ec8fd7142c42442438dea24cc37a892f0486250a270c59f0de1090e2788810817b250c33b86bb017a221c3ce86f0817b1e44379404b92821bd410b86bb125e0d0c28982210d3e1fac121827b0d92012c04a809f12b61802025c513068613841e683db0d8e10b43678601017a0ff402547eb8a2615b443a42438cee085c49789410dea088434f87eb0a260d0c35d89590102025404f860112ba090c41785a70a1607c4377813b027e109c34584b312a525761a1895b8f0a109c4a14959925e250437a82210d3e0d0c4abc3630a16255616086ee92a7215c21d86f108e2221c379482f8ede186c4178202885b10b43c24951862a12e24a7c42b0f09253623a87f08f0b07a43c2494b8a0e1d6a4a4c50d0d3d251e1628440888f130422349458a0a1bda2abc5570c4216f43ed49438a161bba4a0c6f5126624fe28686e8927b04d410148758fca1bca2aac2010efe155241ac8751069047e08f85490a8e0f4424f8832927705cc100493983fa24de0a7815d0c05182e1e6860a926b11c42bd47c788d2108c3e3493384421a7a43ac3e110e904be229844d025e2252498c1dd0f0924be1d286f4853b014414e491b923607f201dc03b0e6924b61bf8734888f1dc4223492b813e1802494c03f058211e41764927813e180a492c25d0d111b6e36d83610ae30f342b8434d876e0d32424c6f30dde1fbc4244923858211cc173492187da0daa424c4731091247e282875a8c470ad4311491d869e1f3a01dc5090e9500ae015803a9237053c0ae8600923309bc35f45c7863e171a10bc2170de91b6e29686da82eb10ac0ba4917813202a4437491384ce1e9a47bc5330a6a004a471c4a3087d13e629984f8919f075427541258596056c21f4117824a045c02f449d8952127435047c18f8219b245fc1550292180a456c4b509461a821c6c38d0fd513960048011002617a2037c4e500de139a0bac17508a500ee01d805e90ef0f242b347fb812e238a3ebc4a50d411f061e883e10d411ebe250843e8f5b14cc318460b87b6182a3c7c25f046d1dde1a1838911ed199e1ed83cd0335079e0f386668e530f4c1ca87de8c17004400480130c151c96004815e858f0b2c1638721860e1c76008801305611c661ed84b10f851c5e21385008e270f3c1ee86a08e23152447983cd0d411c3616183668dcf1bcc24f8876822b04542c846bf8ba21e3a352c29f0ac51a060c4872a8cf704bc0bb46718a56157a331c4c7089d192e13787a68ae30f6c3634147828e15c4338432786860c9a00ac0150cc5181e00a86808be7005445643bb802a0eea1c7c015071d044e00a81128bab00543e0457b802a22fa004c0150011004600a8010838f00540e34013802a004a14cc01505310a4e00a82928af300543eb41c9802a07220e5c015039512ae00a85d488df00543bb43b3802a1eba02fc01500bd045600a81148747108c25587f086eb0f4436342438cc2090c049420f841e1a121a4c35f00420d82107c20f0de90cae1e683db0d410ca61d98500864f0e243b043258a5a14bc350406980d2010217fc7530e7a20343a542fd85820d9a17ac7350cda0f7c3ad425387be0f341ed85f2826b0fb437040e984aa) (ReplayFast.packedGroup 6 0x9661ca85d107aa0cec20c887b07e61d3c142839507aa0cec20c83f30ba223aa0d8c24306c213c419c40d98982191426d406b88ea01ac27d84250ae223c2035c2c10fe21ed4250804b0ae20d9a01cc13f0305006e00d867700721a7c110820d01b2191a01cc0390362096401cc1ef00361bcc11583a508f600e200dc6f3043e1e9423e869f00d6006a127c0890ae506a625287ae831b11cc2bd40d98de61aec0bd847b007203641be839307320e7c37886eb0dd21bb428881a90bbe15fc039850d0d3e2514379818d1006131416e88048473142437741b1841a093a0d4c6bb01760db43ee82cf07da08e437c418d8cc221c41ba840c81b306a406c869f041a1aec0b982210c8e00e41cc839f07261ba437686eb031a085c33081b11289085e05d80730b1607ae3b7820483630dd441d418d88861bcc28286f70a5621e429786e7031906a606c869f041a1aec0b98039035214b429985390dee1be4364827b040216dc30f839f07261bb43f486ea8353036434f80390de606a424f85470a8a09b41cc839f11ad06a601c86f7034b0e64486418d866e1ae206cc03900d70e6449f403980721bdc0f5801a80731f5437980d90dde1e7429484ef061a13b401c81b3003608a44ae887b0fde15ec36387b70676159c1778805034a01ac0d840d980360884484403980361f5410b401b84e61bcc00d833b007221cc0d9845509e20bbc1b0818d10ed00e6379801b12aa093a00dc6470de61bb400d80390d3e083410f86370d1a14a442686bb0cee1bc437582d709e20fb40b980bb05da0bbc19680d90dd2258c3ee40d9870602ec1f6827303520d843778971077a1bcc1ef82430cc21b9c08684ab0812096c2f189410d9100e613986f3127e21cc278895680371c1c379801b0faa10d200dc0390dda006c34f82730de601040c6852909e224fc1b1836105c2159c12180d880731bb400d8039119208aa00dc64704e61bcc106821f0c6e1a34294884d0d761bac27984f10a1e0fb405d8383086a010400d801906c607f4374836b0a0a177c37b857f00e621c2139c6f304e611ec1ff84370d3e08844aa820d043e07e431b868d0a52213432386ed0d761bac16b850f06ba010421ac06b00a60cfc26a435d81760fb404086f305da10d4053835d0cc2103408685730dee163c2b583c70bca1e0a21ac3830dd210d43d544378de624fc02588730d0e250a1ffc399049e0e6437486f307fe1bbc0fc8935128910d6369810d0a0a1bdc438857a87ff0e6421b42738042007c13986f707fe10d405484378a121ba221ac2730dee007c010890907ff1bcc37787ef08e21102139c5050dd202a434142598de61454439424f927e1a7a0a5c1df029501d603a8236842b096433041a9843e088406b418b8932093c29f4165867e13a20a8c51d068614040ef892e81fb106407e83fe81ef0fb41b740bd84c6029c07b409d817a027446240bd87e619c203cc2c107aa0e543b4876106ce128425883450be501ce045857280971bd403989730dde035c02586f912e61bbc3a881fb003e025404d839d0c022134213814d026610d405e8272809725cc377875103f6007c0258079012a026c300814d04e501e64b986ef00e6035a025c9730dde01cc06b854f12e61bbc039839d009601e421b8435081614a206bc3990e4205e440840bd8ba223041a9854480f30e5c1ea85450a5a14bc06b87b90d8d01ce039814912e901ce00f8601012e1d440fd80730dee09cc0a888fc80e71bd40408751047e07ec34f813b03e2169c30d876f003e180404a864700f201cc0b281a50352097436480bd0de622cc23e821509ce1aec25f827b0ab207341f386eb0a2620a205ec0810ea208fc0fd869f027607c42d880970cc2062c05e808103e216bc2c980970cc20254323854509da14a41c58397042a22a20b2c6f501021d4411f81fb0d3e04ec0f885b1003e180404b866100f2059413884770a6225dc37988f1017b0d641ea80bd109925de253854506ba0d6421c84ef0f21198e28b8662916722cc37948a98dda1aec2b986ea8ea325d445481fb0ea125d6377897383f62422454c8a90a92151c47983cd09421b1a4b8c5030ded18fe03a80770c7d100e0a285110a2a1bc420186ba915314b429786c707b612c42a6486585f20c1425c48438a62152225ec2f9060a12f2206c54d0a9214bc373440b89e20f541af413d838604f2201c7710982117c3bd40bd8dda153c10b8647021a17ac2b683bd0f061bac2898359077a17d42f586ed0ada04342058403017a1032201c6210dda15b4201859f10ca1bc2205c51306b20ef42fa85eb0dda15b420580bd87ce22a416782d50de2210c05e496f813220924b6c6ef0d16050c33b496b8a2e04ba104c15d12d5067614b8209027212340ce496b829e0ad24b4c20d0c050d06404814f02ba0aca026c323009a0d0247cc50711f11f5e25b87d692cf19bc38844eb858e13aa433c8670e21259618b84ba92c7177c2de820483db04cc0f649618c0e10fa3c9c0bb0f251e1625f881487ff0ec41ff44ad895a1e121fcc3f90ac511fe1cf87d508fe08aa437c3d9096e1f0a257c7c509621f2219cc307002221ba09ec4610286060a096c13d02da04b20e8c33903a212ba3cbc3b50f2d028e051815d03f9064e0c9822e92bf129c2a349538a72254a31fc5390c7d257629783cb10f5)) (q (ReplayFast.packedGroup 6 0xb8c25684870955135613d84d48bcb24fc1cc86f5127e01ac4a140db85820e6c06d416185ae10a410981608a4f02a442d43f98a6a0fe21d9c41905aa1bf21c7c141030e00dc2c1430f88e61ed2138c1cb071d0556189830f05e100fe160803f0a4e09c40a4815505960ecc1a1809506c517560b48306856f109c15b45cd85420b5c27c43518582227c1a883648b6f0b5c28045ab88be12640e184c10ad21e1a2cfc34704120d421a0c341013201520d8c6ed0e8a06c410e86aa8a3f0b842af442b8712113a0d8c1b10e890fe612d83f900bd0a4e28f806c85230b0423e425f89421ff2069c39b01a5079621581d703ca1402083c25f0f0101be2b0855f09ce01bc0838291035e0a4c14d459189421f0a2c7c25b0ac500e60e180388af30e9426741b1836214343964567857a22da2abc4a1084a25320d8c5570dda06c428587428aaf089c37640af803e02aa003c007001e087405745538c7a1d5a031c3ed026a02ec13e827f06de018c2e3453b86861064280409f843a1d5a001c003013d08a6001822881fb000c07e4209800608220a8c00302a1035600180d48047000c01140d38006034a268c00309a1149e001892a8a47000c49740558006015228ec0030da9045e00181168a2f000c48b45158006234a1c7c003071d044e001811288e3000c2384511800622d2221c0030c49071e00181c68563000c15842b780060ada180c00306010ece00187b28607000c18142b580060ad217bc0030c4d0a6600182f68527000c14c429180060a4a12dc0030af1072600181c88397000c0e5424580060eca06dc0030f3d017e001805e80b3091406d405785ae10a421e404f8496074a018c26907be1f64425854c801b0e241b9400b84b6210a001c29111b6000c006800b0062110c2f4403180060034005863b11b6089c02c8057009e00c439087a3043a14342fb4443801a002c001863b0a1608742fb409d8886027221ac443086905864b5816082a305440b043418682058227cc66302c112be257816089ab154c0b044d192b20582267c70702c1015602a8160825f04bc0b044cd8f8e0582264c4f902c105d60ba816087470e8c0b0445b8886116a263c84f02c109e613c816086b7110c1ad44c588861b7a1c7c38f02c1130e4228160895b214c0b044ab8f920582240c53b02c111fe2cf816088fb17340b0406580ca0582235c46b02c111de3fb816088e317540b0446f912e0582060c0c102c111b63aa816088d322040b0446790ae058207fc0ff02c1119631b816088af21440b0445590360582229c80902c111464068160889f1eec0b0444d8f3a058216ac2d502c1112e26481608883133c0b04437899a0582215c42b02c110c622581608853119c0b044238a2e058220cc51d02c110362888160881711a40b043ff88da0582017c443005d0dd622184d086bb115c0b0435588a205821a5c44f02c10c1e229816085c711340b042e1898e058216dc42902c10b5e21181608597110c16b42b988861202150c46502c10a5e221852285230034001800b0c02089431d410f82b210944714063821e018a142c5070d650276182809c84e7099c3374271873624a212cc26710d508f616d86fc844714c412a854882c30584357850b0e8e088c3a9409f8102027c0f8879f0b5610e430988e884530b041cd855684471bc40b086af0a1a1cc411381b1844a035a0b0c1610de1067623987f0832307843654161843a1d4a0a3c27d0c6904a605d892081fb0d141aa80fc824f218416585c30011046604d877c818711d406141158c0e21f207ec4fb068e258415a40ed87ba0aec46540eb80361bd2070c3c70ade062a06fc70910ce14b419540db846208bc06f80e10321035616182bb0e39034e49584791252201c0a482b280f3252c359402d872a17441ea80790f16090c1b0836709fe13c41a382bb0362034c3b4854904e6121c2af856107ee0354075802d01b60c1c14682a10c76164206dc39507aa0d9c1618361068e180437a800d072a0f541b382c106c213fc3f087d508fe03b417180db02c222bc23740ed845211fa075c28b05220a5c315811481ab0f541ca836109e20d9c15d84ff03621da4243855f07ee1584246824304e6152416183470fc2202c12d80d512d207dc0ce40d584b60e541ea836705860d841a384ff0fc20a6c02c81b90c4607dc09c40d3872a0f5403c836705821d3c2e888eb050901e612c83d5072a174406980eb00f21adc3b480d504da128429340d587aa0e543e287df066a0d7c36e80fc80f302041ea83950ed21524139807901361de4094827101da09b43e287df066a102c36e812701aa0ba4178803105ae112c149856081db088c08c812701da051a111c42108360cf43cb8147828e18ac1494147890e1584279823c82530f541ca876904e6152411f822702521ca413684a1090e0a7c11184f90ac2116c20582b90d6612440a381f10b5a17b4218874a80f30f543b4854905c20c1c443807906931acc186c50b0e950c1e1ca850f05520a7c3948561090e09b2170c69f0dea204c4a1427387aa21bc252826c84bb06a434540eb87aa17440fc854881a70f541ca83450ec20d2418282f904b217443b48549097209ac12e891904ce1be41f980d309860d2c055811901d509661ea83950ba21da4256849f04b209b618380130012004415882b506bd) (ReplayFast.packedGroup 6 0xcf402f462b868e0b0c15a46278642189619d83d6842b189412882148c4b197c364462387361d8203ac07700e910ee16b843a8c3f026405482988c2710a416b834a891f11ec426428788f21ed203fc0e3114e017411d807f050e123c26180c48c230d342a244c787a220ea122c245046909c626382708a3f147c03283f48c130f2c1c586108c0f0e2c2a245f782b211a22f8c26b0f1917b620c82d5107104ae2f686e88237046c095805e8bdb087439a431b863621ea2f4c2650636257a232c2250cfa084c360846502e6089c32685ed0e7217a42fb837d07261cac1f680bb0be117de2f487e50bda089c112846504261b04326867d0a261cac39c85f387da02ec1c181730be31b8410245e988ca089411385ed013a17a40bc8525086b0cec1bdc2e705de10d41bd45e98bd21e44285872e88cb119404e846506fa084c36085ed0e7217c413d82270c9a11543b6872a8be317a40f786d10be21cdc12a89350f9517c628385e88bdb17a4112867d0fa6089c326850f0bda1a3423882130e561b0405d8173040a16ec2c9850b049e1cbc3348269031917b623d809d0a5117a610e86a6812311d410986c10d02193408680910706093c05d87930b1609d40b385070e6e02ac1b583e707da1b8c39c45cf87960e2c363459185ae0b042c08453082e0e8c3a087ff0771160e19d84018256046c2004581868a0f243b04567828a14020edc1db03ae140228fc4230a3d1346055886107c20042172c2c1063a170c008400d88320d0c006415189a20542163c9490dd2069e1cc806a815702ac0d3831b05ca054c112893f058d0e3e10e867685cb069c1c7814f05c90e3e0d38567029a0b9618d82e5034e14bc29684f508ea0e3c21c80110045159e0d3852f0a5a0e3c1dc4559844e190a1c7c31b05ca13d42b3431b86361bd2016c02d071d01660168058866700b41994555805a1daa05ac02d01690a060168280804b00b401242d1805a0b422a0c02d0b9d13ae016858085e700b41794449805a160a1d8c02d0c110c6e055831b0f9d0016002800f02bd0c6e18d8459034e05640a9813b0ba214c404986850d2a102c239875703860ec420fc20b0d890ec613d81730dfd0c6e13281a7029e0b94297852d09ea10e4011879b00210b96296852f034e12c4008800900261804172885d043a24da172c1a70a5e14b425880110012004c30084b303de057c11288b8834f14bc29684f5034e0b9425880110026002415883b085cb069c27a87ea834f14bc27a88b9034e0c92163c69f044a1aca0d3c2bd087d03c60a78099053102ae296852f058e13d420f84eb0a5a14bc16384f5087e0c6c27b81a7001e053c00983db113a0d941cd82e5015603c42a6431b8a5e14b427b801f00120f6c1b241a78a5e13dc296847509ea0b1c21f8449064a0f6c14c889d06ca0b9404c831b02be069c2a644eb8a5e11d445c444988f214b429782c709ea107e21c8541113a0e6420f444581de02aa210c61b11b1107e29788b88773004c39243b188ea10f2194c3b106510ede1db83b90a01100e201801a883b135c075441b867a04ac0d8441788160c841a082c108a6015417682e702a605740508698882b102c16b87f0801b0b54006441387161532016c6e5005a1a8c10e871e836706cc203c34d0a91100602f81cb089613a2078c3dd01e103662b480d887fb0be4275403f873600fa08cc11d023106ce19081b287f70e6c49243e588020f921f1c40107c5031e20080c687ef10041fe43f588020fea0d8c41f03610fce20e81b087b3106c0d843d7884206c2095c12b0361046e08d81b087970f2c0d843c9879206c21c3c38703610e861d081b0867b0cf40d8433b867606c21eac41703610f4e20a81b0873f0fdc0d8439787e606c21cac3f503610e461e981b087170f640d84335866a06c21bbc3d703610dbe20981b0869b0f540d84323872e06c2091c12303610c861ca81b0863f0c5c45e431d89421fc2149c4b108d906ce27b852d0a5e0a4a0c4c41905aa0c1a016c71f005a11fc18e40b1870602c204ec39f036100b604e86e5005a06240d8871f071619240d98383080d06ce33c864904261af40b9840706420c7c05d896306dd0626112871e816302ec1b7402d805a0e7c38f402d8c9200b438f8323063e1b9410986bd016206241c8822508b219e40b984490be2187c43485690e3606cc4684189844a192438780bb06420c7c33c817312c60dc2058c2130d7a0c8c18f8727109a1164112867902e6229422482750bea16f410280b101760ddc387402d805a027604e871e805b00b438f86490716062438786e50702089438580d706990e2e38f8475069900b6016831d8a1a1c2a016c71f005a051438f839910220d3204ec2270dc900b6391809d005a06c438f856d0e360e6438f850b0e2a129c3c884ef033900b638f832106460f5401686e50446084c36686bd04f6156431085bd0fb60e2a04ec71f0e460c740d884450e4e051404e834d8a161c5204ec3d5072e0d3438c8591013a09b2222c3d50e3e0c84372822304261b3435e855502e60e2e1128678863b0c741c585e2880f0624387431d863a1c8a1c5c7710c36111438f8459073221a4426431d90da1c7c2858715063a199408686e5044e192218ec321063a101c1de871f0dca09a43ec86bf113a218c1c5870e888b0c7c19184448957)))) (q (q (q (ReplayFast.packedGroup 6 0x732085c0bb06e101960b9800b08b2108c0b482d706960c1c167842f05fe019405d8703088210dc2b185370a5614d4049875b0d420c242368311062e12d410180590b6a16ec12385c10b261774117819507e602ec0c0816f004e0e0c08583e90bf61502032c0bb084615742ad82030b7617741e281cb06fa0db2005c00b02e609040b4845908c21d5c27c84f500ca09c437a408f8176023c037c3811091002e0bd81ff02d205cc22c82410016118423f85090e65002e211854f09f211ac170806f0d1a123c27a8579008e15842af82dd00ca147c32284e9054607240d7822b097a002c14d424182e61d2c23f86ef043a1f2a037c4f909ea01ba111c5130dd507a612780890b1905262308148835702ac3d3419384ae2094293896f06b2064c0cb82f707ca0c5c18c81aa83cb088432341558626055421882e882db047c359416182da211a09ec2d7095504de206842908cd049e13f80b50409047e00386b70d3e04f408f83990726027432186a70d520fb409386ad10be1a6c28280bb0fba1ad42ef857f0b7a01cc3fa865d0126088c46e80e8824f04f41cc85090d4d001e003869e823f0e9409e4007800e156207fc26907c5001e09e809d07320e4c35386a9023e217c34d8007059e1d942ef857f0b7a1a6c05d869f00e619740f484c901fe141435a40ff8a1e09a409387e2800f1a6c44586a70d3e143c07f87cb044a0b5c0f28161060e11bc22082bd02d2001c009813711ee085c1db8501065219741d5856302260a7c07a412791ea1fe4419411f87260e6434f84c5044a1aa4353869f0ce6049c25f82130d3602ec0b982170cba047c35882050b72161c46686ad0a0a1ad429588de824f1aa435387cb0a1e1a7c33980c904261a6c05d8173040a16ec2ee81270a0a0f9c33886b482c308940b041e984ea080a0b0c16100ad079616b84290cbd047e09e869f0732089c32182250ce6047c28286a6823f047c04e813c823f1ad409e839907261a9c354869f08e2084c34d8173042e1974134811e83a70f6c415413d827a1a7a0e8c1d100b105262f78814827b04f423d852904261a6c1128673044e190c23d8513081a143c0a281790d520dec2f9833a827b1ac4109869b044e089432186730292117c09e86ad08ea2134260868f0d5202ec2e285b90b0e1dea016c4c108be05cc24c81c30b56136c13e827f0bfa18143b785a1122a00b209ec2250ce61ac40a4845f04261a6c0b982270c86140c35a81d303ca1adc2e881e900b204f436c859a83d3099c13988f50a920d6c41941e5885e05cc02d85f50b7a168449d813d0126016443a8531044609cc4798833079a1f2a0e9c513028a1fcc35441cb8836163a0a4c88b08ed049e32187210fba1a9a08ec56d113104661338058820f091c02c409b8a9209cc12940318dde1cbc3a680310cd501ee1c385a880df019421182e109ce072c037406789ee14b429780d506c901760a4864080930ad402c82bb06021bd40248655020e195413481b3110e037c31d875d07be019c39e830d01560b0422983e110c2049c35087fb068a04cc0f286c5111a024c072805c80cf0f7c1c4877710420d0c1da832503ca1fea031c3830b4e16bc0b385930bce018a024c3010dea09a415a83df071a026c08c811d01da0fec108804900ce03d403d87e6820f09a406f8757110e1d7426081b30c760f7c08380930482142c3a580ab05820f8419381270e7a020444c888d0c421b142d881d3041d041e134888707be14c4083850b0e960b041f088b9064e049c1a28283052e07a43fd430185760ad41ef85e50fb213dc296852f00db0e6403642bb856a0f7c15d839906021a7c053863310750c061ef826904460894109821d023e1afc32d844b0d3a19cc34d86b1060211fa15dc2b507be1acc05384d106ca0aec192883a89a313dc41d42b58dd209a415a812b0f950ad6055865b07c2151c1e8894e824f0f7c09388610b860d9426880130569165610786c4889f13d416d854711e612e21fac0ab0a8d0f661e38594876302e41d843b586860ecc121844e85870b0c054836282030ed408083f4867b046c1ec83d7073e0cf22c1c34d0b06189a227c419089d16061a1838706c1096e190858083b3096c0ec41e9884e07a42804663841207f232fc42305c5112e203854d09ee14b44a8835e837f112c0df465b815615222dbc0ab0b6d113e1a18389089d0fce08d83f28c9312442e9462b8c560d9a320c427050d12b619d8321082e0b2c491444f85aa113c32085a881870e6406181f70a39119e16b82e3095a04bc24384668c8304141fb405980b2192434b45c582e6081202cc68b0d2a016432043018ada222202cc0590d2a089434a864106021a542e2865b0cbe032406b850d0121171605582690a8e15241e885c48cbf1a5404e86630cbe1a4a331c68b0c921a5c33184ed0cca17141e5880b0d1214342c086908ccb192434b868b0c22151c34882650a1a1a22331c6950a52197c23a86928b8b12842e2465f8d2a1a2c10e8689085e0162324c6950d16087428386888c8308743444303879a2002180c6410d2a089c34540598a161a4a023c09d099d0116023804500b10bc610c868485330bc41c482ca83270c0c180829907ca09b202cc19300b119161d483f48c7b249c39a463b8eae15b43ae435188f20d4231bc3910ec118d61a382b4867b) (ReplayFast.packedGroup 6 0x1620d2c26100b1068e2988234816b17ec05a8127824e081a0d0c1bd06e906560d58058831f02ac489403f88f200fa026c1c3038201320c0c26b0be215241e581a881b713ec36780da822b045402c417f857e0b320bec1df11c905be10e865482d709ac02c416984b201620acc33b07fe10020aac491093210fc0a6c15900b1046e0ae840b101d044e1908760821f043c02c410990d6016207fc4ed09e613bc206853b0e7903e6260856d0ee2186c2a8845f09820cc41f683f105a1023e16d8419090e0b541ae40158a5a22ea000c0150002023c048c21d023d023e07f808f000203e40648015021214343e980910cd202ac32580488213023c3df40ff802a027400a8173081a03ce22c852881471194399408f81fe0052000c015003603e40648173002a1034000818102d207fc0bd84d708c21bbc3098137059e1be422886eb0176044c374808f0702212408f836d0102022c2ef86610afe16f406887f502121b2410a81dd039e246c051800f01c606dc079823300a60a72089c399068208aa07cc01501f203fe0b9847e81f303fc00a80f90ca6042e113801a81f3042c07f8173002a00040b4817b08c2044c08d80f9044e194207cc40d0c2612fc11381ff026e0b3c2b6864d08ae03e4327411b844e194408bc09d0899044e0b980150af2191a085c0150002196207fc01509ae006c00a821d02e6005408f847f0a1a119207cc3ed06fe0da2076c21b0de902f613d82470fea2444118406f8102029c037873480ab140c3a54015802a1d2c48080150e9611843ab80550d661bd4132808581be00ea02ac0150619009e1e5838b0d41005622c817305ae015417c8305002a14f40138085033e12ec3f88044810b0164142815908a614140954027802a0154013825b008b141439a404384a2224a013c4d700021d7400a8055074e05cc16b842f0dea1c0c0bf817d08b205a4013856b050a1dcc02c80850126091c022866d01da03e42d1860d0342068c29f818f00860ef41e08735017a0a9415581bf022503e630d84d511b2106439e40ed85ae11643b9805909ae10bc38180ec808b15ac1e3804501db125424d82f30b92118a022c24704f614fc30686190b7e169402281a2810b094407389370a0a114c39a401580aa0c1437a84590eb6021400a831b06561f3a042c42f0eb60154000875d0dea06040b9816905fe021439a80f9058a03fc31d83ed125a1f3c13284cd0436223c076865503fa02ec3ee8081106903fe3ad80ab01fe1bd207cc173000201540b4842f05fe021439a875b01561bd407c80ff8796202c48e40f98eb6116416b8439096610f439a863b123a03b63ad875d0dea099410d89370caa039c4468092810b1d6c055830505ae1d7437a8459069e096c1a2832b0f6a0b0431d825906ca188c02c804901021954031866d009e019202ac45902e603b403f80550eb622e420a407f85ae12743f84055810a00043ae80ed085e05cc0b482ff050a105445682c105ae11643da856b0a7a0d3c37a81ff029e057449b8635127a223c02a83650c5e1e844b283e50caa122c131888d00fd03b639a8505010a1bd422c81730eb602ac0768757063615ec25780fe81db1d6c45c845902e602ac217808500021d7437a81690ada0bfc14987cf04ca086c14a854b0caa0f8c09a888d04ea229c0494085810a1cd448e86f501da03e4083c265123d03e628283f50eb503b645c891e80ff01fc049408d84361952042c173082e1054038c6b3001722e44a5400582ba223a001c14d00b10006005800100060014030c21d0057141c08f4005800605cc0d284ce800705cc22c842302d20b5c1a58437060e0b3c0c080030dee14ac3ea84af08fe0b1c1be86c708a204ac0f284c70dd6198405d808b1091000e0b98459084605a416b834b086e0c1c16781ff02f611fc113821d023e001429584af00060076009800900220aca002c18102e605a439b8657011e114439f400388460b5c1a5844107f20c1c305853505f20874211844d05ae0b7c16c82dd087a0014001854904d20aa4153801d00e1000e29a854f07561fe42b3828903d900060b98459084605a400582d7069610dc2e686f500021954001802b0eb6086c3e783450656188a015c4590a7a141417c82d70e6a1e8420a87b5068a12ec40e814d0c79000e0b98459084605a400582d706961bd42e68757000219540158437060e05f435082bd05261d6c2b78061010a1cd420a80ed06820c5c33686b305fa0f1c1268002810b0a4c48f406185261d6c32a85050f4100ae2208117086e108c1d0833d00c21a8419a815503620e7c01540618a6a0e5c0e5400182d2002c21781730b9a0bfc37a870308b2108c16b834b088210dc18382cf030205ac0b7802702f602ec000811b020e1cd4047838110920db404680850d66022c2ef85750cda03e4224826300c20fe40ec88ad0bed041e20a832104b60cf418b86a0800305a4005842f02e60bfc22c842305ae0c1c16780010ec901964a386b2800305a4005842f02e617343ab82ff07061bd403280bb0e06116421182d7069612fc2a7818102fe05ac0b780270bbe175c2ed857f01f2183c2cc80d1019e17ec2758281021a00043368735110e10543da875b092215bc28384df0d6610140ac81070ba501960328169001610bc0b982ff08b2108c16b8307059e0f9c08585df0b7a)) (q (ReplayFast.packedGroup 6 0x1d6c084804300aa15ac1608453082a095c248849d03b60a12021c0f300921d6c3ab84610e96114c20a804309ee122c05782f90392053415640af8d4218bc00f80f10559010e079875708c21d2c0218049015e1d6a06fc21b050902be22982d7015e14041a38209050902be16b82850236223a03bc1330ff601da024c04301e60d3c22c80df0eae11843a582c105ae114c20a80ab063a06ac45c832b00920d142e186230a0201de03b81f5015d037e14880f30dea019606f82650691010e07986f508b20194021874b08c21d5c02a875b04f6037a0a7c33f119d02d610d816c810f0f1c2b583ed070602ec14d81350eea021c041827f0bc617ac3b7857f016903fe2c1890080871054021841700c7096c0384043882a114c16081d70d8a03fc27884ef0dea0d3c084814f0eb611f418e81ab117218ec19580490b86188c0ab80810caa22340318093009e010c0b6414f882a124422982c103ae1b1407f84f109e614f42b582ad043605340a781db0caa24f424e888d026a0d94049827504a6094441e406589de03cc37a845908ba117c3a587570fe2129c3ad84ef0f6a13c40df881d0a0e01920dfc389052e082c14240f382f6001c0c280f302f21034390845a81e70e640794125837e0492123c2470125076e1a282d702ba053c021888f127a024c1b28247077a0eb429f850103b6183407f84210d890ab6283816c85570f440ab42a7858a0ac2152c3cf02ad0a8e286816c853b1cac05d86c085031074140852f0796202c003831b06910a0600386f50502127c29687670c220a0e00387ce8503001c45886a1000e0e2c18d874b082609ee13282618a1605b2114c34d0c1107661e586a0839f073c37940a7814e055a050c0a1103a0764114422386860e2440e40758582096c03a417f85ce0bbc0bf88c283f30e3c342419b8782174a0c2c19b0a12089c377818504420b1a0cdc22303360e740fc850b044e0982138c1730072166c3b8877a84c31bdc03586ee8447088408f41f98442089c341419b844e1ba2084c1f90d6e141c3af850b0e9e02ac28687390eba04242a285570ccd04260fc86b70a0e1d7c28687390a161d3c111875d0a8612c4250819b068a23c2069c0ab0211025616080d3012a0d1c455425d849601240ab423d86ee055a111c0ab0a92238433341598642056431241238246055a0fcc8190df1055e0ab866c838f071c15641e183be1c5a0ecc3470411072e31a88aa83030d0c215415782ae089c33041578cc2087408f81570a1619ac06b850d0cd1055e1128660822b001c06f407580060452018c1e1013208ba003c4d70036018400380ef03960d3c0c084d703b200c2003c1cb044a01d406b821d023e01d40fc80070a161942003c157039611fc111821d023e1a34003823d0a161cea11ec0bb049e16cc2e242238426087408f850b0d8507e633581d9843a142c08f41cb89ae07060518195843a143408f415782ae06061128075043a047c26b80d70295055e112821d023e142c33f414b8a1a028a003c14b08f60274023800702f214a20a5c4d7044a006a003c075000e027421a410b8046047a03ac4d70215001e26b801b11da119410e850d000d008e10e802302562514011812b00ea065411c40fd83c2180427e8475101d01d60b589448047008c0d2816b0dee01d406188fc80eb07e4011c0750a1e03f40118359043a052c0c040238046055c14085e082af008c27f85e08297070403a4023829603f41ab821d004607f40f081570c01070613881c10ae1008e03a821d0a1e053401186ef03c209ec4b840fd81fa01d4287814b04c1064e316828106c903f603a87e301520e6410e86f703f623f407e876080eb01d40b5821d0c3a087403a816b079a0f6c12e88790a8d01d610e8075029a23fa03ac075050616240ec81cb03260874106866101021be400d81e50dee241435d83c707320a6c37582230a520d0c11e835e853704343c1889b0ae50a0e10e86f70036024c37c8905041a1aec10f8677111211fa0abc0a902ae0faa140c14b050207f213dc16b0a5609c43f188f5079a070419c42618732148c27f84f70c6a145c386419f8c560d820c0c19f0ded01d610e80750a9e09842e8818084c30984095821d04f61bda140c1570c6909ee10e832300ea143c0cf4261843a25120d4c52d04c101d610e821f041a1be400d81e50cee1aec13d86f70ad20a0427784f309da103429282231112140c05d80930dde17640d4814d045e10f413a82c500ea08ac3004281843a09ec37b809d033d09ee0b5861d0b9e14b40e08546833f204447e418f82e6085a02cc18f00b106060c080588087067c02141938326016213cc19f10c909ce0cf844e8093067c024409b81360162138c5f100b109be36d8058824b049402c426b8a4e0162133c19f077103f607e805884c309cc02c425984f2016212bc3a300b1094e0cf8964849b18fc02c4163833e058a0a5c14b00b109060cf896c8467259c02c42318fae0162117c81700b108ae41f805881cf067c07342038a2201620f6c58500b107664508058839f067c42c41c7838e01620e6c70100b106de0cf81b68397209402c4199833201620e4c19f097507062528058837f128c02c41bd833e12e20cbc19700b106c6137805882bf067c0af41af896e01620d5c4b300b106a612b805882af055c02c415b82b6) (ReplayFast.packedGroup 6 0x1ed4025836706c60eac18b815680af003c374839909de2042010c475001e1ba4160839904b6008417382cb064e088c1c8804b0d8e109421e4021801e1ba412d847505820e6419a86c7084a1ed402588a31021003e4a4821f0cee006c011800f004221c437b8117047e12640cd81e50c2e179c3ca860d02ce1dbc10a8385013a083422a86bb0dd609dc05b80bb0b8e0db2010c117013a08e416b8429001e10340f2844d041a11540fb86bb0dd6015c10b82d90ba9003e106807303f6087c11c8073013a0d3c214843b00ae008418a82d7085210340118221000e133c16c846f05c6003c24380ad03b60722039c07301fa08e2039c1f300e6246c11c4117813a011a039c21f041a0274206802302c610a416b812f059e045c00781e50d76027424086eb0eca177c2bf807303e9027606781e5013a008c00d800702f6073c22f81870dd6083435d817902e602ec0c78183048207d60ed894481fb07f40be80fc831f166c3b785c4830f1a3c11c4179831e1aea04ec0cf0036117c0118007039e07d4260809d041a1aec0b985090dde11d440881790806166c2fe8183030e04ec01987b709ba0bba0fac09d028a204411c41a1821206840d541db815621c432d88f311c20aac36340ef81de0f8a0abc0ef07c902b607780ac81eb03d40ab41b18362055a052c0a502ad07661ef815683a309a40ab41c184c6055a04bc09702ad06fe1ee815681cb03940ab40e381c6055a0dcc54f052d06d62a783f6835b153c26941098abe04220d5c5630211065e2b08108832b15940844191873e04220bac437021105a6147810882bf0a34084415d851204220acc28b0211053e17081088297108c084413d8a6a042209bc533021104ce28c8108824f146c08441258a6e0422026c1ad0099026e08c809a823713fc33141118df61ba2083c2d70235040e212831c81f718d428a40f1884a0492005c3cb0015033e10f838e819702ac0b440c5800e17a2060c02301d9028e05186e88143187c317409581b6025203bc6350a0101461cb810880330f6c137400b8a5e202a000c00100a205b400c875708be0b0416b842308a6002c1a285350a0201242e1894a809304cc1a7863d00ed002e028816d00321d5c22f800b08290066028845902f60b043ff80c101420b5c21380490d420cdc25480af0032057c0e880408093014402440c181b602860ce84a70eb60a14028c0a1000211640bd80c1018a0674028849c818b0304000845902f613bc27a84fb09fa109c212851705820d9437a80c5063e07f435083a90d49031627a84ef09960b0421282d702ba10cc0a783f900821a8419b80ae80a3231c49e82c1068a0d941d783a90a6a088c0ce830f126e057444281910a36108c06280510206010405784e30ac9030600084590eae117c22988c705ae108c08d8415126e053431a893d111e18bc17287ad0391028622c834f0f42028205fc2fb07f901f612d832105820cec23989230ffe00741fe84fb0c6d01be1ca810880c702240274043832e08ea000c00100c6010c01d4063800e018c037816d00fa010c0a5407d8002010c230872f054601be003821d00c7000437984610ddd0006021845901e201f437a873501821b14000806302b214340b6810702f61bd43628655027a065416b811b111e02ec39a8381021204dc49b860303fa020442a80ef00de0b3c16982e306aa172c27680cb0b2e02fc2dd85930bba033c06687dd006e03ec1f68110817f080405f820680df02ec1c0870306da01bc2ef8037006a16f448a8126826f195436280bb070205ec007817502ee04da0bac2d70236223c32a86c501760e04084805302ea06e40da81aa82eb1b1405d838102f605d4065813786aa0b3c09b417585ae046c4478109123e02ac1498767034605d445c8093111a0f2c40541ab86960d5427682cf048a0db404985df0b7a08020cac2d70236223c3628735021212fc48f80ab052609943b387b102ea024c100877f110503fe447893701fd02fe05f8092827b0b5c217873d05fe130c0dd813c82b301f402181590f9d05d631d865b11c207620acc07d01d904f6269848702f619ec21d406380fa018c37a413792c60db2060c07d018103fe420860281ef247c39a40f3841605b2060c0430e6a1bd410582a280fb03c422c817b000e103403e82d50726115c09e817501820a9a03ec0f1008e03cc37581850c8e010c37480070de603c420682d7021215b428286f701ee047c08d83ed041a1aec4468577026a024c314815704ea24c403e878e81ef07bc16340f381e205ec02380f3032a010c0c2864d0e560e0c003810902f6084c3608137053a00041678205112203da079c0070426115a078c45f01e203ac02181c081e3117c3ab80eb00c7018c2f4875b00860112031c7cf0087116407986f50086117422f874b0eae0b043ff80630eb60cac18d40638212018c14240af85320baa031c2c10ffe05ec10d85e9118e19543ad893d04460b2c39e84ad002e167c1b2806300e31c4c0ab40638e06021c20f404982da252c1e6831a808703cc37a80430092096c1e4874b08c205643ab404981e6012402183210dea11640bd80630eae11843a58415002e0d040384063864205ec031404980860c8407986f508b205ec02480638b2203fc3a5404981e6010c37a875708c21d2c20a821b00c5010e07986f50092))) (q (q (ReplayFast.packedGroup 6 0x19c010817500561cdc08881a9045100ae03381750e6a001c011802a80cf019c010407d81f602a40cf406780da140c00380670336042a033c75b02320d340e64015812e005202bc83900ae0dca01dc0910041001e0cd816d028a01b42818021031e107c0528009000e00843ad818f04ca00ec0d9856d00da026c23081c30c721c0c0338497013e024c298807d04361cf432a83ed070602ec0868135038a09f413f84490b8e020c2ef80b0813f07fc0528009000e00843ad818f04ca00ec0d9856d016a1954446809e814b002400380210eb6063c132803b036615b404d81c300da125c2608149083d026e04d8020813f016c39e4067835e019a039c4c300e606240dd81ac80cf00840c7821d0042063c0e0812b014e0d3c3ad82f500ce0542003c18f01d6001c04f409b85e2063a003c1af000e03ac0c7816b04ca05d4047c757022a1cd2042c0a7037e0b240c9404b8e6a1cf40988389076500560528602801301b428180150012008c3ad85d1002a008c025803a802305cc0d0821701d100263e588fb002a00842e881190352026c00c8675001200440428445046617440d481190cea0064009801100120ac431a85e0810b005401081190ba2089c11940518a1a1cda00ac06d0a060052013c4f7027a04dc35080d5037e0d9200ac18f0042009c0a1816f09ae03bc0bd818f010a052c01080150ba21d9c132827311e60144405820b037a065c084816902be191429d81df02ee023a013c17f0042063c0a1816f09ae063c01080150ba20994013417f8042063c042812b069e11fc17a88ef0eb505d6284806c82df01b4281818f010a00840b58065013d05ae3ad80070eb1054629e82f50a9102160368021031e02142818143843a1d6a042c021031e099410585d103de02d4036816f01de02140288553038605140a186c4828b08740104143828605cc38285f904ea166c0cb876f028a04cc4ad8204810b021401040ef8042063c10c81f881d304cc39e404b82d6008c119402791e6151c0778548802b008403681b5034e0a042e88021002a084c0b2820b01d2012c15480270f96184424381bd06220c841eb4027834e0d34013404b834e00842e8816501d20a0402840278042069c0ac804b02ea009a025c021034e174407e83d306de05640a8828105720b2c025405180a2151a074c021034e17440ac818101fa04640c882310a9900560d382810ba200840e780b5038e00540ca81ab028a08b4132876700a323cc0744015834e00842e881cf02a202d41408015028a052c11682b905960994405840706de0f4c0bf401580a2071c0d380210ba2073c05a8197002a09941168021034e09940cd811e802b0a042a4838b002a076c074876683b7151c24383ba838f069c01085d1039e04642a48191035605140d48026832306441ea81c681d3121c0de4015802a03a447981bc839f069c2e88021053e101c0c7821d007505460998150836b142c10c816c82eb052c09b8175032d02d6010819b0169069e0d38902835f140c03641a7804208740c7419b8a1601b2095c06d0f961424095418f84c201b20a0c02301821952036c06d028223e4356406d80da1bba039c489090e130a036c06d044a1d2a036c74b105a19fc0cd874b000e01cc13c89070ca206bc0c7806d0e5e069c0e841af800e0504356845b08fe1ef2036c67f0ca2063c39781a703b2152427b852d00d9069e003874902821ab403185ad0afa069c23f419b8232066a0d3c1730071066e0398141035206bc27286750f9501ce3a5822702821f2c328874b01d21b5c0cd852d0a8e06a400387490c2211fc10986c300e615b4444888d0cfe20bc39d40738732084c361847f000e1d240a086ad028a21340398459053e19fc0cb84bf04e1066e0cd84e5031e1cbc1ed854509ee01b43a5419b831a1cbc0c7c1410a1a1ab20c6c52f1061060602880fc828306043a540838b4215fc43f814101060ec20c3c125032a065c09981008303087437740ef84f203ba0bcc137035505960ac8127032d045e0a5814f00be033c08b416388e60b040f6415180de06aa08bc14f032d0416071823680fb0e240a885ed0019012e41b804a80f701bc099807a80ab01f414080070eb6001c02a405f82d2057c02f40fd824e05640d540cf829613d409e8137003a0b8a063c13d026e1a82061c2470eb502de14f8196810b021413280070691016e1c4805a80cb02dc148800700c902de0428265050502160c680070109012e17388c305dd00360c0804b00190276178816c80d70ffc0b2403d83c6095411b4021801e1bd200dc2ed05ce00f4063400f80361bdc341801b0dee23f404e800f0dd2030c01080a68037003c3748399001e1ba4035801b121502b60b380bb07da0e0c1b5409d801e1384374401b801e1ba40d3801a80b70d0c0c0800d0766041412181b480371bbc011809d001e1ba400d800708fe083435d80ad0dd620bc0678241039e016c41385f8815b083435d81e50176003c374820d0d7611fc04e801b0fda033a04ec09d0d76051400786e907322044106890a813b027433b85d1028a003c37480070bca05b401181cf015a1bbc120847f0e0a17e413a859b032e1dc43c240ad8bca05b4110809d001e035c374409d801e1ba40a280738732243a02bc379009704140da4021801e1ba41cc806b058211d40108057129a) (ReplayFast.packedGroup 6 0xef4021804d050a0b0c04c8007004607e402d84c108be0454028805d8316070c2ff4051821e1a82026c5690ead010e1908343027a03bc03d806f0266106c00e805f02f100c60188227006202440268051000a010c018404d80c200c2021c033010a0b2a019c225014100c63ad80df0eb601140268079008600ac32a86850e7a107c0028383021a1c0c00c83c702e602ec04380310ade1d5c03b82050b76164c2f380d1006602bc1968337067e1024063805f07ce06ac0ca84ef09c60382018c0050e06021c05d81730706043400083c70062024c12482050b6a16e42dd860f0b0e164c2f3853f0ef617ec1ec87630616121426c8332806300140b983c704a204940ae805d0eae00c40c581eb0c1900c6018826b0456180a02ec14100ee04dc0ee8251024a057411a8237036e061a026c21900f1010e3ad8285041601140028285005600641a1808f02620e241618099000e008c3628685127a223c04e80dd01621d5c18b856f02ae0c141d783ad04a614040d281331112010c0494023804603aa015c02b044e00ac1128047816a0874060402b805601e407b8321047a029c05f402b8056086c03c402b923e1cd4002801900f2082c0e080a7013604c41be804706ca0ef40df82a505ea1a8431c865505e21b14015873d0096120c00081730176017406182050b6a16e42dd860f0afa161c2ee877b02520dac1f7804d030604ec06e80670c921d5a02ec0050382029c023820b03ba029429c81fd037202740ae8104808f0d1c081403b89de005627a84fd00960ce2007c05d002a01c400c80e906ca0d1c08440058076003c01d821d023e143401d8095043a047c02c840d044a084c039824b08aa001402385790c9a1cac33e86c1027e07a204ac03b012a003c10e803a81831f4c08f40958076047c28680050fa100ee37a80c1041600ea032c1d100ca042a01dc03b0dea0254060800b8156002c046876680db02ac03686068077025401d80c10dea052c05580d50ece202c04683ab110a04ac0838602813f21c4055880b00cb03c43e0403b8dea025406082190d8a086c32a80650eae15b40028735019200ec39e83ed111a04d42bb809304ea235407280e3011a027a060c0050f9d02563ad8005008901ce06b80c90156074407885490556007400980f2807700ec06a80c900e500ee20c80d501920b5409780ce800b00140c2803b01da001201dc005012a050c01d800500320e6c06480c101ae039c181826681a707640d880d282871bd402c803a81e70354183889505c500ee381803a800b11fc381800503ae03cc01d40fb815607640e8854a80b701543ab40058e06001402d814b01e61d6a07ac0ab03a20542079c01901ea030404683450b86012407d40ad81560994078871080b700ec0a1803b00b6006407a80c9026e023449e85c280b700ec079834f02da097432a86c5003203d4060805b011a04ec39e85c3015a02042d381f082870d3407a80ef0642035c03fc07f04d903ce02c86f4800b1c0c29e8507000900ee4a5800580761bd40798004800f0adc003414182c6001a09ec637000d03fe07f8006800300040034137918e001a018c031000d025604a80068263088c003407580ea001a095c1e1000d048e0ad80068237097c00340db81b6001a08bc203000d016602c80068007000c003410f821e001a08ac155000d044e08980068197032c00340d381a6001a088c81d000d041e08380068217196c0034109917e001a081c11b000d017602e800681f716dc00340f5882a001a078c8e1000d02ae0558006818b031400340ef84b6001a075c287000d03a61a8800681cf040c003403f807e001a070c19d000d0376187800681af0a4c00340d585ae001a067c469000d032620580068183114c00340bf85fa001a05ec209000d02d606b8006816321f400340a59266001a00bc017000d02863908006813f0a54003409d926e001a04dc51d000d025e2168006811f0c9c003408d9172001a042c68f000d020e318800680ff1284003407788e6001a036c4b1000d01ae21c800680cf10fc003404b884a001a013c4a7000d008e0a9800680330b04003400d88f2001a002c02102da02343ad86f5013a05b40068023000e00643ab8417000e052c00082d70ade009c24c81c301c218542cc841508a6102c463810709b6001431a84bf0a0202840674027800e05342294023800e003420b86c501920d3c043804b000e1b1404382230e79003600381c1014e05f400680070296029c16b8453020e009c0028076801b001c0e0802b014e1b14006823d0246160407a873d01ba02ec05e809303ba038c49c400d8d8a15ac011800d000e00ac26b80a702fa07740fe8937068e038c20a80a112a60722015c007014e05f4018822f0c0603c4473808500cd008e2b580a70d8a1d5c011800d81262234006873c8047001c150825903ba07f449b80e700fd006600382d7054202fc0a7811703aa01aa006c007001a0a941934007800e01b4010820b04c1001e003812a8013093c056858a800f063c004802102ea00ac003802305e206943628019035e1d6c047856d1112024c29882328033001c01186c50282002401081a502ea00ac0d7875b011e15b4041873d111a04d4049827504d614c40ee88d503460064115844303321a82041c0090056001c060805a80cf0a94350402b800e)) (q (ReplayFast.packedGroup 5 0xe4138859b0b3a12fc3b781210fb6013c13a80811146065a005c16d0eae00343e6400382da1b143e680050012001c00c803f0736036c006868506061d5c000808d0982019c13881230006004a004c0070012002c00487cf000e01b405580ef06420d3403f86108013001400380ab001209940628655002a1cd4007809f0ece202c10580f1011a1b1410c83a900221a12007c20b000a001c06287570ada130400a8735070a1c0c31c86c5013e04341e1808b002e0864342845f001e070c2c5859b0bc617f405c80cd10fe0efc19784db0166124c2aa401780b2001a00ac0ad000d00263e78005000e0024032805901560034381865502da1d5c086824b0112005439e8383002e1b142ca815901fa000409f80630202207c2d385af0b5a00f401a80370b2615f404980cd007204b40b88024802f0e0c044824b021a02ec12781e90f26162c09d813f04ea059c342836b01d60f9c27781aa802b00640558343011e04c4099832b012e0124041400980121f3a007c00508be04342b6877101f2051c0b0841111360ec2004c005000e0034004800f0eae15b431c873d0caa05b410783ed0706005408680170f06103c1de80f90196169c0314017800a13042f1861b02390056002820f01a603ec0e184910f11003e00c80ab0686023c098852107120f341ed8057002a00742808097003e079a004c005001a0024003800f0eae130439e865502da1b14342817308be09c422380d30b16093a007c005001a002400c8007011e04c43ab84c10ada003c22c832b02da1b143428097111209c40498119049a045a007c08f07b60f341c480e7003a005a006c019000e01dc01140098032001c006811b0046006c0bd873d0caa05b42ca8009001d006e08d800d0032023c1c483cd07b6007400d40238156009c0e9806b031a00ea003c007044a089c02340078eb6037c0034013924e072a003c045000a00c400c80ef0642001c16582850432008c0098391018e1a840258029015202641a9893d111e02740958067024e123424380ff005e014c4578041032a0f4c174402980960064088809b11460d1c05e8067090e02da009c219064203bc00c8113104602fc03e84fb09fe13dc1a380bd015202c4014802b066a004a015c2e900d20f5a014c005091a121c09c8165032e057c0174023800a008c00382cb00620c841428219002e116402a80ef003200ac0268029077a0e443ab84c100a2126402e4029800a00c402a804d0046001c1658321050a086400b84590032044c03e84fb00ea016c08a81c301b200a41578655005a107a011c2f10509001e002803106420154077801900560d0c0478131027a) (ReplayFast.packedGroup 2 0x42000410e8001023e14340028001000e021416582270066000c02c82130c9a1b0414e82250cfa05cc22f85c50f3200e2001c0010a1a028a000c00904360024108816d0006002c3e78005000e0164362800901560d3c00c803f073603d43d4800102e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h58 h60 h92 h100 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2435,Z3829⟩,⟨Z440,(R Z1577 u32 32),Z2695,Z3994⟩,⟨(R u71 Z746 71),(R u101 Z1898 101),(R (R u121 Z2945 121) u122 122),Z4096⟩,⟨Z980,Z2227,Z3384,Z980⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1436 92),(R Z2487 u128 128),Z3886⟩,⟨Z482,Z1635,Z2784,Z4021⟩,⟨Z799,(R u37 (R u7 Z1973 7) 37),(R u121 Z3041 121),(R Z4127 u60 60)⟩,⟨Z1098,(R u100 Z2267 100),Z3515,Z1098⟩⟩,⟨⟨Z188,Z1505,(R Z2593 u122 122),Z3941⟩,⟨Z535,(R u100 Z1752 100),Z2811,Z4041⟩,⟨Z876,Z2061,Z3192,Z4146⟩,⟨Z1194,Z2341,Z3591,Z1194⟩⟩,⟨⟨Z334,Z1537,Z2660,(R Z3965 u32 32)⟩,⟨Z605,(R u100 Z1857 100),Z2885,Z4064⟩,⟨Z912,(R Z2166 u122 122),(R Z3259 u128 128),Z912⟩,⟨(R u121 Z1271 121),Z2375,Z3756,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1372 92),Z2457,Z3861⟩,⟨Z452,Z1583,(R u101 Z2732 101),Z3999⟩,⟨Z758,Z1905,(R u58 (R u57 Z2954 57) 58),Z4102⟩,⟨(R Z996 u28 28),(R u100 Z2251 100),Z3390,(R Z996 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 Z1440 92),(R u121 Z2525 121),Z3908⟩,⟨Z486,(R u92 Z1644 92),Z2791,Z4026⟩,⟨Z803,(R u101 (R u71 Z1999 71) 101),(R (R Z3099 u122 122) u128 128),Z4131⟩,⟨Z1120,(R u101 Z2304 101),Z3564,Z1120⟩⟩,⟨⟨(R Z296 u69 69),Z1510,(R Z2619 u59 59),Z3949⟩,⟨Z546,Z1756,Z2839,(R Z4050 u32 32)⟩,⟨Z894,(R u121 Z2106 121),(R (R Z3207 u122 122) u128 128),Z4154⟩,⟨Z1212,Z2356,Z3645,Z1212⟩⟩,⟨⟨(R u71 Z365 71),Z1542,(R u100 Z2676 100),Z3971⟩,⟨Z644,(R u100 Z1866 100),(R Z2910 u128 128),(R Z4070 u32 32)⟩,⟨Z917,(R (R Z2191 u41 41) u59 59),Z3266,Z917⟩,⟨(R u121 Z1279 121),Z2383,Z3763,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1426 92),Z2461,Z3875⟩,⟨Z459,Z1592,Z2753,Z4008⟩,⟨(R Z782 u32 32),(R u101 Z1934 101),(R u121 Z3027 121),Z4117⟩,⟨Z1025,Z2255,Z3436,Z1025⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1470 u25 25) u61 61),(R Z2564 u49 49),Z3922⟩,⟨Z493,(R u101 (R u65 Z1692 65) 101),Z2796,Z4030⟩,⟨(R u65 Z843 65),Z2031,(R u121 Z3138 121),Z4135⟩,⟨(R u71 Z1165 71),(R u101 Z2313 101),Z3570,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1527,Z2643,Z3954⟩,⟨(R Z571 u28 28),(R Z1787 u36 36),Z2855,Z4056⟩,⟨Z903,Z2145,(R (R Z3232 u59 59) u61 61),Z4158⟩,⟨Z1224,Z2365,Z3665,Z1224⟩⟩,⟨⟨Z386,Z1547,Z2684,Z3980⟩,⟨Z695,(R u100 Z1870 100),(R u121 Z2937 121),(R Z4074 u32 32)⟩,⟨Z924,(R (R Z2196 u41 41) u59 59),Z3318,Z924⟩,⟨(R (R Z1309 u25 25) u28 28),Z2392,Z3787,(R (R Z1309 u25 25) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u92 Z1431 92),(R Z2482 u128 128),Z3879⟩,⟨Z476,Z1598,Z2768,Z4016⟩,⟨Z791,(R u101 Z1940 101),(R u121 Z3037 121),Z4123⟩,⟨Z1058,(R u100 Z2263 100),Z3477,Z1058⟩⟩,⟨⟨(R u100 Z183 100),Z1497,(R Z2588 u122 122),(R Z3933 u60 60)⟩,⟨Z500,Z1712,Z2802,Z4034⟩,⟨Z859,Z2053,(R u121 Z3149 121),Z4139⟩,⟨(R u71 Z1172 71),(R u101 Z2322 101),Z3577,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1532,Z2647,Z3959⟩,⟨(R u92 Z586 92),(R u100 Z1846 100),Z2862,Z4060⟩,⟨Z908,Z2156,(R (R Z3237 u59 59) u61 61),Z4163⟩,⟨Z1231,Z2369,Z3719,Z1231⟩⟩,⟨⟨(R u65 Z422 65),Z1565,(R u100 Z2689 100),Z3988⟩,⟨(R u7 Z713 7),(R u101 Z1891 101),(R u121 Z2941 121),(R Z4078 u32 32)⟩,⟨Z968,Z2220,Z3328,Z968⟩,⟨(R u92 Z1326 92),Z2424,Z3823,(R u92 Z1326 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2440,Z3830⟩,⟨Z441,Z1580,Z2700,Z3995⟩,⟨(R u71 Z748 71),(R u101 Z1899 101),(R u58 (R u57 Z2951 57) 58),(R Z4097 u60 60)⟩,⟨(R Z992 u28 28),Z2230,Z3385,(R Z992 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1437 92),(R u121 Z2516 121),Z3898⟩,⟨Z483,(R u92 Z1637 92),Z2786,Z4023⟩,⟨Z800,(R u37 (R u7 Z1974 7) 37),Z3050,Z4128⟩,⟨Z1102,Z2268,Z3527,Z1102⟩⟩,⟨⟨Z247,Z1506,Z2594,Z3942⟩,⟨Z540,(R u100 Z1753 100),Z2830,Z4044⟩,⟨Z877,(R u121 Z2093 121),Z3204,Z4147⟩,⟨Z1195,Z2342,Z3610,Z1195⟩⟩,⟨⟨(R u7 Z339 7),Z1538,(R (R Z2668 u36 36) u60 60),Z3967⟩,⟨Z631,(R u100 Z1860 100),Z2888,(R Z4066 u32 32)⟩,⟨Z913,(R Z2167 u122 122),(R Z3260 u128 128),Z913⟩,⟨(R u121 Z1274 121),Z2377,Z3758,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 Z1421 92),Z2458,Z3868⟩,⟨Z453,Z1586,(R u101 Z2734 101),(R Z4002 u32 32)⟩,⟨Z765,(R u37 Z1908 37),(R u58 (R u57 Z2955 57) 58),Z4114⟩,⟨(R u92 Z1011 92),Z2252,Z3432,(R u92 Z1011 92)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 Z1441 92),(R u121 Z2529 121),(R Z3910 u32 32)⟩,⟨Z487,(R u92 Z1649 92),Z2792,Z4027⟩,⟨Z804,(R u101 (R u71 Z2000 71) 101),(R u121 Z3132 121),Z4132⟩,⟨Z1127,(R u101 Z2307 101),Z3566,Z1127⟩⟩,⟨⟨(R Z298 u69 69),Z1517,Z2626,Z3950⟩,⟨(R Z567 u28 28),Z1758,Z2841,Z4052⟩,⟨Z895,(R u121 Z2109 121),(R Z3209 u122 122),(R Z4155 u60 60)⟩,⟨Z1217,Z2358,Z3651,Z1217⟩⟩,⟨⟨(R u71 Z366 71),Z1544,Z2678,Z3974⟩,⟨(R Z646 u69 69),(R u100 Z1867 100),(R Z2911 u128 128),(R Z4071 u32 32)⟩,⟨Z919,(R (R Z2193 u41 41) u59 59),Z3267,Z919⟩,⟨(R u121 Z1280 121),Z2385,Z3764,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u92 Z1427 92),Z2462,Z3876⟩,⟨Z469,Z1594,Z2757,Z4011⟩,⟨Z787,(R u101 Z1936 101),(R u121 Z3028 121),Z4119⟩,⟨Z1028,(R u100 Z2257 100),Z3437,Z1028⟩⟩,⟨⟨Z141,Z1494,Z2574,Z3926⟩,⟨Z496,(R u101 (R u65 Z1698 65) 101),Z2797,(R Z4031 u60 60)⟩,⟨(R u65 Z845 65),(R Z2034 u36 36),(R u121 Z3142 121),Z4136⟩,⟨(R u71 Z1167 71),(R u101 Z2316 101),Z3572,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1529,Z2644,Z3956⟩,⟨(R Z572 u28 28),(R Z1788 u36 36),Z2856,Z4057⟩,⟨Z905,Z2150,(R (R Z3233 u59 59) u61 61),(R Z4159 u60 60)⟩,⟨Z1226,Z2366,Z3689,Z1226⟩⟩,⟨⟨(R u65 Z415 65),Z1552,(R u100 Z2685 100),Z3981⟩,⟨Z699,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),(R Z4075 u32 32)⟩,⟨Z926,Z2217,Z3319,Z926⟩,⟨(R u92 Z1316 92),Z2411,Z3789,(R u92 Z1316 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u92 Z1432 92),(R Z2484 u128 128),Z3880⟩,⟨Z479,Z1600,Z2773,Z4017⟩,⟨Z794,Z1957,(R u121 Z3038 121),Z4124⟩,⟨(R Z1072 u69 69),(R u100 Z2264 100),Z3508,(R Z1072 u69 69)⟩⟩,⟨⟨(R u100 Z185 100),Z1498,(R Z2589 u122 122),(R Z3934 u60 60)⟩,⟨Z503,(R u100 Z1749 100),Z2803,(R Z4035 u32 32)⟩,⟨Z864,(R u100 Z2054 100),(R u121 Z3150 121),Z4141⟩,⟨(R u71 Z1174 71),Z2325,Z3578,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z331 71),Z1533,Z2648,Z3961⟩,⟨Z594,(R u100 Z1847 100),Z2881,Z4061⟩,⟨Z909,Z2158,Z3252,(R Z4165 u60 60)⟩,⟨(R u121 Z1265 121),Z2372,Z3721,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z424 65),Z1566,(R u100 Z2690 100),Z3989⟩,⟨(R u7 Z714 7),(R u101 Z1892 101),(R u121 Z2942 121),Z4086⟩,⟨Z970,Z2221,Z3333,Z970⟩,⟨(R u92 Z1328 92),Z2430,Z3824,(R u92 Z1328 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2450,Z3832⟩,⟨Z444,Z1581,(R u37 Z2703 37),(R Z3996 u60 60)⟩,⟨(R u71 Z749 71),(R u101 Z1901 101),(R u58 (R u57 Z2952 57) 58),(R Z4098 u60 60)⟩,⟨(R Z994 u28 28),Z2236,Z3386,(R Z994 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u92 Z1438 92),(R u121 Z2519 121),Z3902⟩,⟨Z484,(R u92 Z1638 92),Z2788,Z4024⟩,⟨Z801,(R u101 (R u71 Z1988 71) 101),(R u92 Z3087 92),Z4129⟩,⟨Z1113,(R u100 Z2269 100),Z3534,Z1113⟩⟩,⟨⟨Z261,Z1508,(R (R Z2615 u49 49) u59 59),Z3944⟩,⟨Z544,(R u100 Z1754 100),Z2833,(R Z4047 u60 60)⟩,⟨Z879,(R u121 Z2096 121),(R (R Z3205 u122 122) u128 128),(R Z4150 u60 60)⟩,⟨Z1201,Z2344,Z3613,Z1201⟩⟩,⟨⟨(R u7 Z341 7),Z1539,Z2674,Z3969⟩,⟨Z635,(R u100 Z1861 100),(R Z2906 u128 128),(R Z4068 u32 32)⟩,⟨Z915,(R Z2168 u122 122),(R Z3261 u128 128),Z915⟩,⟨(R u121 Z1276 121),Z2379,Z3760,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1424 92),Z2459,Z3873⟩,⟨Z455,Z1588,(R u101 Z2736 101),Z4004⟩,⟨Z771,(R u101 Z1932 101),(R u58 (R u57 Z2956 57) 58),Z4115⟩,⟨(R u92 Z1013 92),Z2253,Z3433,(R u92 Z1013 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 Z1444 92),(R u121 Z2532 121),Z3914⟩,⟨Z488,(R Z1656 u128 128),Z2793,Z4028⟩,⟨(R (R Z833 u25 25) u49 49),Z2011,(R u121 Z3136 121),Z4133⟩,⟨(R u7 Z1139 7),(R u101 Z2310 101),Z3568,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1519,Z2641,Z3951⟩,⟨(R Z569 u28 28),Z1763,Z2843,Z4054⟩,⟨Z897,Z2112,(R (R Z3210 u122 122) u128 128),Z4156⟩,⟨Z1222,Z2361,Z3661,Z1222⟩⟩,⟨⟨(R u71 Z367 71),Z1545,(R u100 Z2679 100),(R Z3977 u60 60)⟩,⟨(R Z647 u69 69),(R u100 Z1868 100),(R u121 Z2935 121),(R Z4072 u32 32)⟩,⟨Z921,(R (R Z2194 u41 41) u59 59),Z3272,Z921⟩,⟨Z1282,Z2388,Z3780,Z1282⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1429 92),Z2463,Z3877⟩,⟨Z470,Z1595,Z2762,(R Z4014 u60 60)⟩,⟨Z788,(R u101 Z1937 101),(R u121 Z3029 121),Z4120⟩,⟨Z1032,(R u100 Z2260 100),Z3439,Z1032⟩⟩,⟨⟨Z155,Z1495,Z2580,Z3928⟩,⟨Z497,(R u101 (R u65 Z1703 65) 101),Z2798,Z4032⟩,⟨(R u65 Z849 65),(R u100 Z2048 100),(R u121 Z3143 121),(R Z4137 u60 60)⟩,⟨(R u71 Z1169 71),(R u101 Z2317 101),Z3574,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z322 71),Z1530,Z2645,(R Z3957 u60 60)⟩,⟨Z583,(R u100 Z1799 100),Z2858,Z4058⟩,⟨Z906,Z2152,(R (R Z3234 u59 59) u61 61),Z4161⟩,⟨Z1228,Z2367,Z3716,Z1228⟩⟩,⟨⟨(R u65 Z418 65),Z1553,(R u100 Z2687 100),Z3983⟩,⟨Z701,(R u101 Z1889 101),(R u121 Z2939 121),(R (R Z4076 u32 32) u60 60)⟩,⟨Z958,Z2218,Z3321,Z958⟩,⟨Z1322,Z2414,Z3792,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u92 Z1433 92),(R Z2485 u128 128),Z3881⟩,⟨Z480,Z1604,Z2780,Z4018⟩,⟨Z796,(R u37 (R u7 Z1962 7) 37),(R u121 Z3039 121),Z4125⟩,⟨(R Z1073 u69 69),Z2265,Z3509,(R Z1073 u69 69)⟩⟩,⟨⟨(R u100 Z186 100),Z1499,(R Z2591 u122 122),Z3936⟩,⟨Z520,(R u100 Z1750 100),Z2804,Z4039⟩,⟨Z865,(R u100 Z2055 100),Z3158,(R Z4144 u60 60)⟩,⟨(R u71 Z1175 71),Z2329,Z3579,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z332 71),Z1535,Z2651,Z3962⟩,⟨Z599,(R u100 Z1849 100),Z2882,(R Z4062 u60 60)⟩,⟨Z910,Z2161,Z3257,(R Z4166 u60 60)⟩,⟨(R u121 Z1268 121),Z2373,Z3722,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z431 65),Z1571,Z2691,Z3990⟩,⟨(R u71 Z740 71),(R u101 Z1895 101),(R u121 Z2943 121),Z4090⟩,⟨Z974,Z2223,Z3335,Z974⟩,⟨(R Z1339 u122 122),Z2432,Z3826,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1366 u28 28) u59 59),Z2456,Z3854⟩,⟨Z451,Z1582,(R u101 Z2729 101),Z3998⟩,⟨(R u71 Z751 71),(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2953 57) 58),Z4100⟩,⟨(R Z995 u28 28),Z2250,Z3388,(R Z995 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 Z1439 92),(R u121 Z2523 121),Z3904⟩,⟨Z485,(R u92 Z1643 92),Z2790,Z4025⟩,⟨Z802,(R u101 (R u71 Z1997 71) 101),(R u92 Z3088 92),Z4130⟩,⟨Z1119,Z2276,Z3563,Z1119⟩⟩,⟨⟨Z264,Z1509,(R (R Z2616 u49 49) u59 59),(R Z3945 u32 32)⟩,⟨Z545,Z1755,Z2837,Z4049⟩,⟨Z882,(R u121 Z2100 121),(R (R Z3206 u122 122) u128 128),Z4153⟩,⟨Z1210,Z2345,Z3620,Z1210⟩⟩,⟨⟨(R u71 Z361 71),Z1541,Z2675,Z3970⟩,⟨Z637,(R u100 Z1865 100),(R Z2907 u128 128),(R Z4069 u32 32)⟩,⟨Z916,(R Z2169 u122 122),(R Z3262 u128 128),Z916⟩,⟨(R u121 Z1277 121),Z2382,Z3762,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 Z1425 92),Z2460,Z3874⟩,⟨Z456,Z1589,(R u101 Z2742 101),Z4007⟩,⟨Z776,(R u101 Z1933 101),(R u121 Z3026 121),Z4116⟩,⟨Z1023,(R u100 Z2254 100),Z3434,Z1023⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1469 u25 25) u61 61),Z2541,Z3920⟩,⟨Z490,(R u37 (R u1 Z1672 1) 37),Z2795,Z4029⟩,⟨(R u65 Z840 65),Z2025,(R u121 Z3137 121),Z4134⟩,⟨(R u71 Z1163 71),(R u101 Z2311 101),Z3569,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z319 71),Z1520,Z2642,Z3952⟩,⟨(R Z570 u28 28),Z1765,Z2850,Z4055⟩,⟨Z899,Z2117,Z3211,Z4157⟩,⟨Z1223,Z2362,Z3663,Z1223⟩⟩,⟨⟨(R u71 Z370 71),Z1546,(R u100 Z2681 100),Z3979⟩,⟨Z652,(R u100 Z1869 100),(R u121 Z2936 121),(R Z4073 u32 32)⟩,⟨Z922,(R Z2195 u59 59),Z3278,Z922⟩,⟨Z1288,Z2389,Z3784,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z1430 92),Z2465,Z3878⟩,⟨Z473,Z1597,Z2766,Z4015⟩,⟨Z790,(R u101 Z1939 101),(R u121 Z3036 121),Z4121⟩,⟨Z1054,Z2261,Z3475,Z1054⟩⟩,⟨⟨Z158,Z1496,Z2586,Z3932⟩,⟨Z499,(R u101 (R u65 Z1704 65) 101),Z2799,Z4033⟩,⟨(R u65 Z851 65),(R u100 Z2049 100),(R u121 Z3144 121),Z4138⟩,⟨(R u71 Z1171 71),(R u101 Z2320 101),Z3575,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1531,Z2646,Z3958⟩,⟨(R u92 Z584 92),Z1817,Z2859,Z4059⟩,⟨Z907,Z2154,(R Z3236 u59 59),(R Z4162 u60 60)⟩,⟨Z1229,Z2368,Z3718,Z1229⟩⟩,⟨⟨(R u65 Z421 65),Z1564,Z2688,(R Z3984 u32 32)⟩,⟨Z704,(R u101 Z1890 101),(R u121 Z2940 121),(R Z4077 u32 32)⟩,⟨Z964,Z2219,Z3322,Z964⟩,⟨(R u92 Z1325 92),Z2418,Z3795,(R u92 Z1325 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u92 Z1435 92),(R Z2486 u128 128),Z3883⟩,⟨Z481,(R u92 Z1633 92),Z2781,(R Z4019 u32 32)⟩,⟨Z798,(R u37 (R u7 Z1971 7) 37),(R u121 Z3040 121),(R Z4126 u60 60)⟩,⟨Z1076,(R u100 Z2266 100),Z3512,Z1076⟩⟩,⟨⟨(R u100 Z187 100),Z1500,(R Z2592 u122 122),Z3938⟩,⟨Z523,(R u100 Z1751 100),Z2806,Z4040⟩,⟨Z875,(R u100 Z2056 100),(R Z3182 u61 61),Z4145⟩,⟨Z1177,Z2333,Z3589,Z1177⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1536,Z2654,Z3964⟩,⟨Z602,(R u100 Z1853 100),Z2883,Z4063⟩,⟨Z911,(R Z2164 u122 122),(R Z3258 u128 128),Z4167⟩,⟨(R u121 Z1270 121),Z2374,Z3724,(R u121 Z1270 121)⟩⟩,⟨⟨Z436,Z1572,(R u100 Z2693 100),Z3993⟩,⟨(R u71 Z742 71),(R u101 Z1896 101),(R u121 Z2944 121),Z4092⟩,⟨Z977,Z2224,Z3339,Z977⟩,⟨Z1341,Z2434,Z3827,Z1341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
