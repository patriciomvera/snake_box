import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 69826438225983) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 138550545711156) (lf 15235063971) (lf 15235063971)) (lf 680003) (lf 1013431976714764496)) (node (node (lf 918828891648401540) (lf 3359011) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879653543) (lf 16644833376) (lf 11879653543) (lf 11879653543)) (lf 15906513101) (lf 15638257893)) (node (node (lf 117108525670533) (lf 3359067) (lf 117108525670533) (lf 117108525670533)) (lf 16040452263) (lf 990910679573102740) (lf 139104127393965)) (node (node (lf 88521223397517) (lf 1491079) (lf 88521223397517) (lf 88521223397517)) (lf 12953493657) (lf 68725718556701) (lf 2056439))) (node (node (node (lf 4630585349) (lf 70927023841393) (lf 4630585349) (lf 4630585349)) (node (lf 55528088969221) (lf 17047142526) (lf 55528088969221) (lf 55528088969221)) (lf 15369543813) (lf 15772475619)) (node (node (lf 10805715085) (lf 3522861) (lf 10805715085) (lf 10805715085)) (lf 96218878664867) (lf 1958095) (lf 9150666052579048063144)) (node (node (lf 118208171532435) (lf 3424613) (lf 118208171532435) (lf 118208171532435)) (lf 97318390276241) (lf 48934106603545) (lf 140203907735787)) (node (node (lf 2214846487) (lf 92369177608216) (lf 2214846487) (lf 2214846487)) (lf 138001260044443) (lf 121510330736797) (lf 16712130791))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 15436611686) (lf 125906229436549) (lf 125906229436549)) (lf 15637995657) (lf 1062977070778040516)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (lf 90673421238057828838834188) (lf 8855446076609906966672) (lf 62129722712165)) (node (node (lf 10805780631) (lf 3375473) (lf 10805780631) (lf 10805780631)) (lf 12148170915) (lf 16711950553) (lf 62129856946257)) (node (node (lf 12819095703) (lf 13892812828) (lf 12819095703) (lf 12819095703)) (lf 68723570745373) (lf 123710025195679) (lf 8389615707))) (node (node (node (lf 6198790635083801870468) (lf 3227927) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 2031695) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1794243) (lf 135805726941383)) (node (node (lf 46730922074117) (lf 3178833) (lf 46730922074117) (lf 46730922074117)) (lf 4228259887) (lf 51133264076869) (lf 110016824881924623630434348)) (node (node (lf 87421711769747) (lf 3473789) (lf 87421711769747) (lf 87421711769747)) (lf 99517816152213) (lf 16846119067) (lf 1085498367919587504)) (node (node (lf 106113677893777) (lf 102266124582956) (lf 106113677893777) (lf 106113677893777)) (lf 105015911309487) (lf 53332690051105) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 115457138711704186097745982) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1491011) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1728707) (lf 1013431976446263456)) (node (node (lf 1433759) (lf 3227943) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 131956697071716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13758931085) (lf 16712016103)) (node (node (lf 7822230220957885309074) (lf 3318163) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 26941189365801) (lf 103367511432038939215151126) (lf 1957999)) (node (node (lf 121506572230797) (lf 1105987) (lf 121506572230797) (lf 121506572230797)) (lf 16711688345) (lf 139103322218715) (lf 2056419))) (node (node (node (lf 78582687194285503361908741) (lf 3162371) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 88255274378863047984037892) (lf 116560715481146) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377182341) (lf 1876069)) (node (node (lf 14026940553) (lf 3424565) (lf 14026940553) (lf 14026940553)) (lf 129205167038635) (lf 12396644407632502292496) (lf 7449960491)) (node (node (lf 7895918115861830975622) (lf 3359079) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030833297) (lf 14564384981) (lf 140203907735727)) (node (node (lf 4228112411) (lf 13087473688) (lf 4228112411) (lf 4228112411)) (lf 1126004372998013082) (lf 8265136760400524181660) (lf 17114783959))) (node (node (node (lf 1237127) (lf 3178765) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 17047224446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14564237449) (lf 1062977070777794724)) (node (node (lf 7748434236364146507923) (lf 3342661) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130304007577771) (lf 5704933395) (lf 68726792478765)) (node (node (lf 14563877013) (lf 3482023) (lf 14563877013) (lf 14563877013)) (lf 12282388627) (lf 1794139) (lf 62129722499121)) (node (node (lf 1318945) (lf 12215189544) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 140202699612375) (lf 8523833403))) (node (node (node (lf 42334217805837) (lf 3408153) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 125358553464916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1679437) (lf 8781695141208057757862)) (node (node (lf 46732801187861) (lf 3277139) (lf 46732801187861) (lf 46732801187861)) (lf 7449468971) (lf 12544200348022960848916) (lf 139104127639781)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (lf 12819292327) (lf 68725987057755) (lf 1085497268139327664)) (node (node (lf 123708011454617) (lf 116559775957036) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866527) (lf 70925010313249) (lf 14020102025499227553852)))) (node (node (node (node (lf 1335431) (lf 140204578693311) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 14228570196) (lf 55528088969251) (lf 55528088969251)) (lf 55531042021381) (lf 7181475939)) (node (node (lf 3288473613) (lf 3457321) (lf 3288473613) (lf 3288473613)) (node (lf 58827026571307) (lf 16644882534) (lf 58827026571307) (lf 58827026571307)) (lf 8707854109071898083468) (lf 132506789388457)) (node (node (lf 17044108140563) (lf 3490145) (lf 17044108140563) (lf 17044108140563)) (lf 62125695639569) (lf 9076798002144061571270) (lf 69826572574823)) (node (node (lf 121506572181645) (lf 15033171975) (lf 121506572181645) (lf 121506572181645)) (lf 1531963) (lf 139103053766813) (lf 1859763))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 1572931) (lf 125905692565667) (lf 125905692565667)) (lf 12027736546106338197510) (lf 59930430971973)) (node (node (lf 1204243) (lf 3359035) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 14027432081) (lf 16846266603)) (node (node (lf 1253401) (lf 3178857) (lf 1253401) (lf 1253401)) (lf 8855301943827497287824) (lf 136904298930391) (lf 140203773452463)) (node (node (lf 6375858207) (lf 125354526933016) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 69825498701915) (lf 16577650871))) (node (node (node (lf 22541666164741) (lf 3211535) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628003282983) (lf 15033983072) (lf 56628003282983) (lf 56628003282983)) (lf 1044953874094915720) (lf 61029808365639)) (node (node (lf 46730922074131) (lf 3260743) (lf 46730922074131) (lf 46730922074131)) (lf 130303739076749) (lf 14698586323) (lf 68727060930637)) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 14967087323) (lf 111225344864161882050265136)) (node (node (lf 53328528777241) (lf 123156577386536) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405487) (lf 8265145767599913156766) (lf 16980599019))) (node (node (node (lf 95117487743109) (lf 3195163) (lf 95117487743109) (lf 95117487743109)) (node (lf 57727649128487) (lf 123159664394326) (lf 57727649128487) (lf 57727649128487)) (lf 6241755205) (lf 1908841)) (node (node (lf 99516339626131) (lf 3473749) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 121510330785941) (lf 132507057823949)) (node (node (lf 120409073868947) (lf 3506559) (lf 120409073868947) (lf 120409073868947)) (lf 12953510069) (lf 68725718605853) (lf 974899)) (node (node (lf 2617548835) (lf 138550008840236) (lf 2617548835) (lf 2617548835)) (lf 9371806279240076607646) (lf 106390194929471084095537184) (lf 139105067180253)))) (node (node (node (node (lf 873787397950718084) (lf 1148555360443547838) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741763391493) (lf 15436529766) (lf 24741763391493) (lf 24741763391493)) (lf 15369609413) (lf 106993846205060452603936802)) (node (node (lf 3288604689) (lf 3326251) (lf 3288604689) (lf 3288604689)) (node (lf 32438747488291) (lf 139654083887216) (lf 32438747488291) (lf 32438747488291)) (lf 909391) (lf 16712081641)) (node (node (lf 87421443301523) (lf 3309923) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849709) (lf 9076798002144061472918) (lf 69826438291503)) (node (node (lf 990879889489084556) (lf 2031751) (lf 990879889489084556) (lf 990879889489084556)) (lf 105015911276699) (lf 139103322218701) (lf 8523800679))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130181) (lf 14228652116) (lf 125905424130181) (lf 125905424130181)) (lf 14564253893) (lf 13134568224772871192612)) (node (node (lf 10134659219) (lf 3211583) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 16175079633) (lf 15772442795)) (node (node (lf 10330573015638421454868) (lf 3309933) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3557187603) (lf 136904298930389) (lf 9372026984762097385646)) (node (node (lf 14966595743) (lf 139648178307096) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 69825498701855) (lf 136905708339416))) (node (node (node (lf 9731907717) (lf 3326223) (lf 9731907717) (lf 9731907717)) (node (lf 127005338443943) (lf 2031811) (lf 127005338443943) (lf 127005338443943)) (lf 12175328519692063703106) (lf 108203214755541699262988326)) (node (node (lf 15944596496389) (lf 3244363) (lf 15944596496389) (lf 15944596496389)) (lf 1062944631225090188) (lf 14698569875) (lf 68726792429613)) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (lf 1387141674136125460) (lf 14967070931) (lf 132507192107217)) (node (node (lf 106113677910169) (lf 16644374568) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372703) (lf 1843297) (lf 17114816731))) (node (node (node (lf 95118293049477) (lf 3375389) (lf 95118293049477) (lf 95118293049477)) (node (lf 10920940892388331929636) (lf 16644751446) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 6241755149) (lf 62129454227497)) (node (node (lf 117108525703317) (lf 3408215) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 990910679573217476) (lf 132507057627309)) (node (node (lf 15944730714125) (lf 10470088732) (lf 15944730714125) (lf 15944730714125)) (lf 16711688375) (lf 68725987057741) (lf 811091)) (node (node (lf 87650737709102135901454371) (lf 13893009460) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115624206496) (lf 123710025212121) (lf 139105000063196))))) (node (node (node (node (node (lf 286739) (lf 115457138711704186634747998) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 139650057355316) (lf 11476983971) (lf 11476983971)) (lf 811075) (lf 8302034753247350751392)) (node (node (lf 9961593105864873607174) (lf 3457315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11342766217) (lf 138553498501216) (lf 11342766217) (lf 11342766217)) (lf 14027432077) (lf 136905372803303)) (node (node (lf 117110136348821) (lf 3473755) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 1761367) (lf 8855504637150434525356)) (node (node (lf 121506840682651) (lf 12483354682) (lf 121506840682651) (lf 121506840682651)) (lf 16711688373) (lf 68725718491165) (lf 2023651))) (node (node (node (lf 4630618117) (lf 70927023841377) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338053) (lf 12886425658) (lf 29140078338053) (lf 29140078338053)) (lf 125908377247941) (lf 15504007331)) (node (node (lf 14026940557) (lf 3309873) (lf 14026940557) (lf 14026940557)) (lf 102816082665643) (lf 1712209) (lf 1925227)) (node (node (lf 118209782145171) (lf 3457381) (lf 118209782145171) (lf 118209782145171)) (lf 132503030833321) (lf 53332287348761) (lf 132507192090799)) (node (node (lf 4228128799) (lf 12215058456) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 139103053717661) (lf 16712130775))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 16107700336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14564335813) (lf 1062977070778040484)) (node (node (lf 12013723795) (lf 3178821) (lf 12013723795) (lf 12013723795)) (lf 90673421238059478307602444) (lf 1728595) (lf 68727060930667)) (node (node (lf 88520954912905) (lf 3408241) (lf 88520954912905) (lf 88520954912905)) (lf 12148170899) (lf 15101272217) (lf 62129856946225)) (node (node (lf 14966579351) (lf 116558702215196) (lf 14966579351) (lf 14966579351)) (lf 11658900734477227884572) (lf 140202833862871) (lf 8389615675))) (node (node (node (lf 1155085) (lf 3277079) (lf 1155085) (lf 1155085)) (node (lf 8486285992611741450374) (lf 2031823) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1925315) (lf 131407143297191)) (node (node (lf 46732801155093) (lf 3244369) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 12544200349672429731908) (lf 132507057873125)) (node (node (lf 102815008792731) (lf 3506557) (lf 102815008792731) (lf 102815008792731)) (lf 12148056213) (lf 9224371956933029675162) (lf 8892402629997261095088)) (node (node (lf 123705863938193) (lf 12886310956) (lf 123705863938193) (lf 123705863938193)) (lf 105015911309471) (lf 53332690018385) (lf 70926889361469)))) (node (node (node (node (lf 1335429) (lf 115457138711701987074490430) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 1597622) (lf 1351717) (lf 1351717)) (lf 1859779) (lf 1013430876934635680)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 16644866148) (lf 1400875) (lf 1400875)) (lf 15906611405) (lf 136904835915945)) (node (node (lf 7822230218758660702340) (lf 3375457) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62125695688745) (lf 103367511405016791359471638) (lf 62129856929895)) (node (node (lf 88521223348365) (lf 1597575) (lf 88521223348365) (lf 88521223348365)) (lf 864791196094234776) (lf 123709890977949) (lf 2056403))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552483) (lf 125356808634426) (lf 95119098552483) (lf 95119098552483)) (lf 8412670172895966150788) (lf 57731139264581)) (node (node (lf 11879587985) (lf 3473717) (lf 11879587985) (lf 11879587985)) (lf 102816082649251) (lf 12396716465226540220432) (lf 109412288176133265261609002)) (node (node (lf 7896026202252887867526) (lf 3408231) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 132504104607913) (lf 136903762043093) (lf 140203773485287)) (node (node (lf 6375596059) (lf 116558433779736) (lf 6375596059) (lf 6375596059)) (lf 1126002723126591642) (lf 9298167940976811278492) (lf 17114783927))) (node (node (node (lf 1368199) (lf 3244301) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 14227767363) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1044953874766020804) (lf 1892455)) (node (node (lf 1220629) (lf 3162439) (lf 1220629) (lf 1220629)) (lf 130303739125925) (lf 6107619411) (lf 68727060930661)) (node (node (lf 14563942553) (lf 3539313) (lf 14563942553) (lf 14563942553)) (lf 12550824099) (lf 6376104027) (lf 70926083956785)) (node (node (lf 18144022470681) (lf 12886278184) (lf 18144022470681) (lf 18144022470681)) (lf 1432179320012783646) (lf 122610245099679) (lf 8255266875))) (node (node (node (lf 9887797112474236461060) (lf 3424537) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1384489) (lf 131955623329876) (lf 1384489) (lf 1384489)) (lf 5436448837) (lf 9076843046387410583718)) (node (node (lf 46732801122309) (lf 3375445) (lf 46732801122309) (lf 46732801122309)) (lf 4228243495) (lf 12544200349672429617172) (lf 130307900350637)) (node (node (lf 102815008776339) (lf 3408255) (lf 102815008776339) (lf 102815008776339)) (lf 12819292311) (lf 53332555816989) (lf 1007735)) (node (node (lf 123708011454609) (lf 125355869110316) (lf 123708011454609) (lf 123708011454609)) (lf 140200551833775) (lf 70925010280529) (lf 14020102025499227422780)))) (node (node (node (node (lf 1335443) (lf 140203773386943) (lf 1335443) (lf 1335443)) (node (lf 29140078338083) (lf 14362787926) (lf 29140078338083) (lf 29140078338083)) (lf 11953868503918561476612) (lf 6778806307)) (node (node (lf 5435957261) (lf 3522857) (lf 5435957261) (lf 5435957261)) (node (lf 32438613270563) (lf 138553901154406) (lf 32438613270563) (lf 32438613270563)) (lf 663631) (lf 16712016101)) (node (node (lf 47830433718291) (lf 3514795) (lf 47830433718291) (lf 47830433718291)) (lf 11216124826914795126800) (lf 8191327264458147414166) (lf 62129856897071)) (node (node (lf 720662262378037388) (lf 15033491552) (lf 720662262378037388) (lf 720662262378037388)) (lf 94905178124558541550665770) (lf 123709890928845) (lf 1728691))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 1597632) (lf 125906229436579) (lf 125906229436579)) (lf 15503909063) (lf 59930162274341)) (node (node (lf 1812127763) (lf 3440955) (lf 1812127763) (lf 1812127763)) (lf 1053944579064430763) (lf 132506252353741) (lf 15906726059)) (node (node (lf 18143619768341) (lf 3211625) (lf 18143619768341) (lf 18143619768341)) (lf 1466419) (lf 16711885015) (lf 9372026984762366017742)) (node (node (lf 10805829787) (lf 131951596797976) (lf 10805829787) (lf 10805829787)) (lf 68723570860085) (lf 53332690034719) (lf 9372063017957162926262))) (node (node (node (lf 22541666230281) (lf 3244303) (lf 22541666230281) (lf 22541666230281)) (node (lf 10846892702916925472774) (lf 15301640259) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1044953874766020744) (lf 56631493189671)) (node (node (lf 29139004465171) (lf 3342663) (lf 29139004465171) (lf 29139004465171)) (lf 792728653582860428) (lf 14295916691) (lf 68727060930605)) (node (node (lf 32437673631771) (lf 3449251) (lf 32437673631771) (lf 32437673631771)) (lf 33538661834789) (lf 14832853203) (lf 111225898279995991730552880)) (node (node (lf 53328528744465) (lf 125355600674856) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405471) (lf 9371954918371161129118) (lf 16980599003))) (node (node (node (lf 95118293082253) (lf 3244315) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241161) (lf 125358687682646) (lf 57727112241161) (lf 57727112241161)) (lf 7315497029) (lf 62129454243941)) (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 117112149942421) (lf 132507057823917)) (node (node (lf 981871590655615122) (lf 3539327) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711606453) (lf 53332555767885) (lf 1007715)) (node (node (lf 2885984291) (lf 12215287860) (lf 2885984291) (lf 2885984291)) (lf 12953575601) (lf 106390194929471084095471648) (lf 139105000063196)))) (node (node (node (node (lf 1089541) (lf 1148555359906676926) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 16107618416) (lf 55528357437477) (lf 55528357437477)) (lf 13758931077) (lf 15504023779)) (node (node (lf 5436088337) (lf 3391789) (lf 5436088337) (lf 5436088337)) (node (lf 10994520702001000833058) (lf 16913465468) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1712335) (lf 136905372803241)) (node (node (lf 100615582834835) (lf 3342691) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 9076798001593970114710) (lf 110620845065368920025317422)) (node (node (lf 990878240020267148) (lf 16912449543) (lf 990878240020267148) (lf 990878240020267148)) (lf 105015911211163) (lf 123709890863261) (lf 8523800663))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 14362869846) (lf 99517413499013) (lf 99517413499013)) (lf 13356277897) (lf 13134568226422339960868)) (node (node (lf 10403094675) (lf 3244351) (lf 10403094675) (lf 10403094675)) (lf 59926403964941) (lf 15101206673) (lf 16846250155)) (node (node (lf 10330573011789929414664) (lf 3162479) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959840803) (lf 123709622493337) (lf 9372022478413690945710)) (node (node (lf 10671579287) (lf 12215091228) (lf 10671579287) (lf 10671579287)) (lf 33538661785629) (lf 105784551419033653416149022) (lf 2056315))) (node (node (node (lf 10268778629) (lf 3490067) (lf 10268778629) (lf 10268778629)) (node (lf 127005338427555) (lf 16912449603) (lf 127005338427555) (lf 127005338427555)) (lf 1679555) (lf 108203214782563847118569510)) (node (node (lf 29139004497941) (lf 3260747) (lf 29139004497941) (lf 29139004497941)) (lf 1062946280693858444) (lf 8043744303020015894674) (lf 59930162339885)) (node (node (lf 50029859659795) (lf 3391869) (lf 50029859659795) (lf 50029859659795)) (lf 1387137825643986964) (lf 16846151899) (lf 132507192107185)) (node (node (lf 123708011454623) (lf 138549740404776) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117047) (lf 53332690051161) (lf 17114816699))) (node (node (node (lf 112710479093893) (lf 3440925) (lf 112710479093893) (lf 112710479093893)) (node (lf 10920940888539839889416) (lf 138552827412566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7315496973) (lf 1621357445551800420)) (node (node (lf 117108257235077) (lf 3424599) (lf 117108257235077) (lf 117108257235077)) (lf 12819226795) (lf 990910679573217428) (lf 139104127590605)) (node (node (lf 85837127663781805736280084) (lf 11543830572) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711606441) (lf 53332555702301) (lf 811059)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 1597507) (lf 123710025212113) (lf 16980476124))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 115457138711704186634747966) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 12483739706) (lf 12013854883) (lf 12013854883)) (lf 1614019) (lf 1013431976714764448)) (node (node (lf 1302673) (lf 3178789) (lf 1302673) (lf 1302673)) (node (lf 15637749927) (lf 139653010145376) (lf 15637749927) (lf 15637749927)) (lf 14832738501) (lf 16175145191)) (node (node (lf 117110136283269) (lf 3277149) (lf 117110136283269) (lf 117110136283269)) (lf 8781505959783715651750) (lf 52232641470487) (lf 9298240007368015970476)) (node (node (lf 86322065875085) (lf 1572871) (lf 86322065875085) (lf 86322065875085)) (lf 12953395353) (lf 105181121531399715726917660) (lf 2023635))) (node (node (node (lf 4630683653) (lf 70927023743073) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 13087752250) (lf 55528894341157) (lf 55528894341157)) (lf 117111747289221) (lf 15772442787)) (node (node (lf 10805715081) (lf 3375413) (lf 10805715081) (lf 10805715081)) (lf 129204361732267) (lf 62128917192781) (lf 7449976939)) (node (node (lf 118209782210711) (lf 3506533) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766673) (lf 53332287332377) (lf 140203907735783)) (node (node (lf 6375612447) (lf 12886147096) (lf 6375612447) (lf 6375612447)) (lf 1126004372998078634) (lf 139103053652125) (lf 16712130743))) (node (node (node (lf 581639) (lf 3227913) (lf 581639) (lf 581639)) (node (lf 8412526040113757855906) (lf 2031808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15638077637) (lf 1044961022799544484)) (node (node (lf 14161207443) (lf 3195205) (lf 14161207443) (lf 14161207443)) (lf 97318390292645) (lf 5839167571) (lf 68726792478821)) (node (node (lf 10268876937) (lf 3441009) (lf 10268876937) (lf 10268876937)) (lf 12550856883) (lf 16711884953) (lf 62129856716849)) (node (node (lf 14966841503) (lf 16644276252) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 123710025162911) (lf 8523833451))) (node (node (node (lf 24740957921293) (lf 3326231) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486322021408760414342) (lf 117661971955796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1925339) (lf 9076870068535266394310)) (node (node (lf 29139004465157) (lf 3293521) (lf 29139004465157) (lf 29139004465157)) (lf 3154468903) (lf 12544200349672429731860) (lf 139104396091627)) (node (node (lf 120407194837147) (lf 3539325) (lf 120407194837147) (lf 120407194837147)) (lf 99517749035156) (lf 1810525) (lf 1085498367919390896)) (node (node (lf 123708011454621) (lf 13087637548) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866551) (lf 70925010329681) (lf 68726792364093)))) (node (node (node (node (lf 1597573) (lf 115457101795695841518534718) (lf 1597573) (lf 1597573)) (node (lf 24741763391523) (lf 1491023) (lf 24741763391523) (lf 24741763391523)) (lf 1613893) (lf 1859683)) (node (node (lf 1187857) (lf 3326247) (lf 1187857) (lf 1187857)) (node (lf 25841543503907) (lf 138553766936676) (lf 25841543503907) (lf 25841543503907)) (lf 14832738445) (lf 136905372803301)) (node (node (lf 7822230220957885309060) (lf 3408225) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 26941055115281) (lf 103367511432038939215052822) (lf 69826572574827)) (node (node (lf 121506840682645) (lf 1695879) (lf 121506840682645) (lf 121506840682645)) (lf 1116992775226982552) (lf 139103053766869) (lf 2056371))) (node (node (node (lf 11074084997) (lf 3195139) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130211) (lf 126456320278586) (lf 125905424130211) (lf 125905424130211)) (lf 1630279) (lf 59930162520133)) (node (node (lf 14027202705) (lf 3506485) (lf 14027202705) (lf 14027202705)) (lf 129205167055019) (lf 15101206733) (lf 16040960235)) (node (node (lf 7896026205551489900678) (lf 3457383) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 132503030800529) (lf 119311441764505) (lf 131407411994799)) (node (node (lf 4228112407) (lf 117657945423896) (lf 4228112407) (lf 4228112407)) (lf 9224227823600260169882) (lf 1826911) (lf 16577781975))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 14228676692) (lf 1368103) (lf 1368103)) (lf 972891882010476680) (lf 57731273482311)) (node (node (lf 15944596496403) (lf 3211591) (lf 15944596496403) (lf 15944596496403)) (lf 130303739125901) (lf 102157552558725185994768402) (lf 62129722662989)) (node (node (lf 14563877001) (lf 3359091) (lf 14563877001) (lf 14563877001)) (lf 12550824083) (lf 6376087635) (lf 111225898279995991999184976)) (node (node (lf 53328528793625) (lf 116559507521576) (lf 53328528793625) (lf 53328528793625)) (lf 1432213954964602910) (lf 140202699612319) (lf 8255135803))) (node (node (node (lf 9887797121270329483268) (lf 3490073) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26940786663461) (lf 16644735060) (lf 26940786663461) (lf 26940786663461)) (lf 6241787981) (lf 9076870068535266164902)) (node (node (lf 86321931657363) (lf 3391829) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 119311307530389) (lf 139104127639725)) (node (node (lf 120407194820755) (lf 3441023) (lf 120407194820755) (lf 120407194820755)) (lf 12282290327) (lf 68725718605909) (lf 974947)) (node (node (lf 8264866511433774596240) (lf 131952938975276) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833759) (lf 106390194929471084095537232) (lf 14020088513050138345532)))) (node (node (node (node (lf 1597587) (lf 1148555360443678942) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 15033876576) (lf 55528894275619) (lf 55528894275619)) (lf 11953940561512599404548) (lf 7181492323)) (node (node (lf 2214731785) (lf 3244331) (lf 2214731785) (lf 2214731785)) (node (lf 58826892337187) (lf 16644964464) (lf 58826892337187) (lf 58826892337187)) (lf 647239) (lf 136904835899561)) (node (node (lf 47830836387863) (lf 3539297) (lf 47830836387863) (lf 47830836387863)) (lf 97318524526761) (lf 9076798002144061571222) (lf 69826572574767)) (node (node (lf 8117288054694580748428) (lf 16107044871) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124558541550665754) (lf 139103322218709) (lf 1126035161941164210))) (node (node (node (lf 13221601413) (lf 3326211) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 1572943) (lf 125905692598437) (lf 125905692598437)) (lf 8486466157489704943750) (lf 13134568226422340206628)) (node (node (lf 5570256915) (lf 3244349) (lf 5570256915) (lf 5570256915)) (lf 1053944578930204834) (lf 123709085556881) (lf 16846282987)) (node (node (lf 48929945329673) (lf 3359083) (lf 48929945329673) (lf 48929945329673)) (lf 3959857203) (lf 14564384921) (lf 8855513644349823500462)) (node (node (lf 10805829783) (lf 16644243480) (lf 10805829783) (lf 10805829783)) (lf 33539064438813) (lf 69825498701911) (lf 16712130777))) (node (node (node (lf 9739988966106397196292) (lf 3260687) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 16107044931) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1044953874766004360) (lf 108203214782563847118798918)) (node (node (lf 46731190509587) (lf 3162443) (lf 46731190509587) (lf 46731190509587)) (lf 1062946280693907620) (lf 14698602707) (lf 62129722466349)) (node (node (lf 50029859676187) (lf 3187075) (lf 50029859676187) (lf 50029859676187)) (lf 11363464594523139899412) (lf 16846135515) (lf 111225898279994892218925104)) (node (node (lf 106113677910173) (lf 126455112319016) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117051) (lf 9371954918370892693662) (lf 16980598971))) (node (node (node (lf 112710479126669) (lf 3277083) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727649128457) (lf 126458199326806) (lf 57727649128457) (lf 57727649128457)) (lf 5167947789) (lf 57731273498665)) (node (node (lf 117110136283283) (lf 3539285) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 121510599237781) (lf 139104396091597)) (node (node (lf 981886983952621714) (lf 10200743943) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953510057) (lf 68725987057749) (lf 1007699)) (node (node (lf 2886000675) (lf 12886376500) (lf 2886000675) (lf 2886000675)) (lf 12953575585) (lf 106390194929471083827036192) (lf 16980590828)))) (node (node (node (node (lf 872488965) (lf 1148553160883421374) (lf 872488965) (lf 872488965)) (node (lf 29139809902597) (lf 2031798) (lf 29139809902597) (lf 29139809902597)) (lf 15369674949) (lf 15772459235)) (node (node (lf 5436219409) (lf 3440941) (lf 5436219409) (lf 5436219409)) (node (lf 10994736874783114616866) (lf 17047683198) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1695943) (lf 16175145129)) (node (node (lf 118209782161559) (lf 3375461) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607919) (lf 1777753) (lf 110621361578709332567638062)) (node (node (lf 990879889489035404) (lf 17046757502) (lf 990879889489035404) (lf 990879889489035404)) (lf 138001528610987) (lf 139103322218653) (lf 7986798679))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 15033958496) (lf 125906229502117) (lf 125906229502117)) (lf 14564335815) (lf 130307497681061)) (node (node (lf 12013707411) (lf 3277119) (lf 12013707411) (lf 12013707411)) (lf 90673421238059478307651620) (lf 16174948497) (lf 9224444023324234498218)) (node (node (lf 10330573015638421438472) (lf 3211631) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12282405043) (lf 16711885013) (lf 1974385)) (node (node (lf 12819095707) (lf 12886179868) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 123710025195735) (lf 8523849851))) (node (node (node (lf 11342520453) (lf 3162391) (lf 11342520453) (lf 11342520453)) (node (lf 127005875298467) (lf 14228774996) (lf 127005875298467) (lf 127005875298467)) (lf 1794253) (lf 108203214782563297027211302)) (node (node (lf 46731190542357) (lf 3293515) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 1744981) (lf 68726792233005)) (node (node (lf 10404368998033204142098) (lf 3416479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 14967070875) (lf 132507191877809)) (node (node (lf 88521223381137) (lf 139649252048936) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117039) (lf 53332690051153) (lf 16846250171))) (node (node (node (lf 112711552966797) (lf 3490077) (lf 112711552966797) (lf 112711552966797)) (node (lf 10920940892388331929608) (lf 126458870415456) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 117110136316053) (lf 3490135) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 972894631594852500) (lf 139104127590573)) (node (node (lf 85837127663781805736230924) (lf 12080701492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16711606425) (lf 68725987057693) (lf 679987)) (node (node (lf 11476967587) (lf 131953475846196) (lf 11476967587) (lf 11476967587)) (lf 565315) (lf 123710025212065) (lf 2089087))))) (node (node (node (node (node (lf 1106053) (lf 115457138711704186634616894) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1573046) (lf 15235080355) (lf 15235080355)) (lf 1630403) (lf 1013431976714698912)) (node (node (lf 1433745) (lf 3211559) (lf 1433745) (lf 1433745)) (node (lf 15637749925) (lf 126459138850916) (lf 15637749925) (lf 15637749925)) (lf 15906480325) (lf 132506789404841)) (node (node (lf 6641530511650192507012) (lf 3211615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1450033) (lf 103367511432038939215151174) (lf 9298226494919463764140)) (node (node (lf 121506572230805) (lf 1572999) (lf 121506572230805) (lf 121506572230805)) (lf 16711688361) (lf 123709890978005) (lf 2023603))) (node (node (node (lf 4630814725) (lf 70926889525345) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 13893058618) (lf 55528894275589) (lf 55528894275589)) (lf 125907840311429) (lf 8634112179769926238370)) (node (node (lf 11879456905) (lf 3391797) (lf 11879456905) (lf 11879456905)) (lf 102815948431523) (lf 62128917192721) (lf 7449960547)) (node (node (lf 6715326495144419672198) (lf 3539301) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132504104607917) (lf 123709622509781) (lf 132507192058031)) (node (node (lf 2080595991) (lf 10201096216) (lf 2080595991) (lf 2080595991)) (lf 1126004372998078618) (lf 9298167940976811344076) (lf 17114783975))) (node (node (node (lf 1122439) (lf 3326217) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 16913006716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14027366537) (lf 1062975421309026468)) (node (node (lf 14161240211) (lf 3227973) (lf 14161240211) (lf 14161240211)) (lf 97318390292621) (lf 6107603027) (lf 59930565189677)) (node (node (lf 119307280490633) (lf 3457393) (lf 119307280490633) (lf 119307280490633)) (lf 12282388643) (lf 9150593986187843240088) (lf 62129722695761)) (node (node (lf 8191210140627843104918) (lf 98967321215016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 140202833862815) (lf 8523833435))) (node (node (node (lf 24740957888517) (lf 3375385) (lf 24740957888517) (lf 24740957888517)) (node (lf 8486322024707362447494) (lf 123159530176596) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1053962173398220994) (lf 9076870068535266394278)) (node (node (lf 46731190509573) (lf 3342673) (lf 46731190509573) (lf 46731190509573)) (lf 4228243499) (lf 12544182333624451366932) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 3359103) (lf 102814874558611) (lf 102814874558611)) (lf 12282388647) (lf 53332555817045) (lf 1085498367650955440)) (node (node (lf 106113677861009) (lf 13892943916) (lf 106113677861009) (lf 106113677861009)) (lf 140200551866543) (lf 70925010313305) (lf 14020102025499227553884)))) (node (node (node (node (lf 1204359) (lf 140204578824415) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 1695926) (lf 29139809902627) (lf 29139809902627)) (lf 55531042086981) (lf 6913040483)) (node (node (lf 1140957193) (lf 3408169) (lf 1140957193) (lf 1140957193)) (node (lf 32438747504683) (lf 131956831289446) (lf 32438747504683) (lf 32438747504683)) (lf 15906480269) (lf 16175145189)) (node (node (lf 1237015) (lf 3440993) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 122610110881991) (lf 62129856929839)) (node (node (lf 121506840682637) (lf 14228185172) (lf 121506840682637) (lf 121506840682637)) (lf 1116998272785121432) (lf 121510733455517) (lf 1859795))) (node (node (node (lf 13221568645) (lf 3227907) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 16644522042) (lf 99517413499043) (lf 99517413499043)) (lf 12027664488512300269574) (lf 55531981545509)) (node (node (lf 7674638256168252833928) (lf 3522869) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167022243) (lf 16174948557) (lf 15906726115)) (node (node (lf 7896026205551422750854) (lf 3539303) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132504104607889) (lf 15101272279) (lf 140203773485231)) (node (node (lf 6375596055) (lf 123155503644696) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 53332690034775) (lf 16577781943))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 15033172035) (lf 56627600613411) (lf 56627600613411)) (lf 1044949476048404616) (lf 61029942616135)) (node (node (lf 29138736029715) (lf 3227975) (lf 29138736029715) (lf 29138736029715)) (lf 130304007577765) (lf 14430150867) (lf 62129722662957)) (node (node (lf 7969714099905612644488) (lf 3539315) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 6863008549520194945170) (lf 104576584825608357357961242) (lf 111225898279995991999184944)) (node (node (lf 18143888220177) (lf 117659019165736) (lf 18143888220177) (lf 18143888220177)) (lf 106115691405495) (lf 140202699579551) (lf 17114833147))) (node (node (node (lf 86321394720901) (lf 3522841) (lf 86321394720901) (lf 86321394720901)) (node (lf 26940786663433) (lf 138552693194836) (lf 26940786663433) (lf 26940786663433)) (lf 5436448781) (lf 9076870067985174806694)) (node (node (lf 117108257235091) (lf 3424597) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 121510330785989) (lf 139104396091621)) (node (node (lf 120409073901723) (lf 3473791) (lf 120409073901723) (lf 120409073901723)) (lf 9076653868811560468630) (lf 51133398294557) (lf 974931)) (node (node (lf 1335331) (lf 16644407340) (lf 1335331) (lf 1335331)) (lf 9371810785588483047582) (lf 106389051217826615441096736) (lf 14020102025498287898684)))) (node (node (node (node (lf 1597603) (lf 1148555360443678910) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 15302312036) (lf 29140078370853) (lf 29140078370853)) (lf 14295867589) (lf 6913024035)) (node (node (lf 5435957257) (lf 3309867) (lf 5435957257) (lf 5435957257)) (node (lf 58827831877675) (lf 138554572243056) (lf 58827831877675) (lf 58827831877675)) (lf 778319) (lf 15638241449)) (node (node (lf 10256777031044682629126) (lf 3228003) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 106114751783085) (lf 9076770979996205891734) (lf 61030076833839)) (node (node (lf 990879889489084564) (lf 2031623) (lf 990879889489084564) (lf 990879889489084564)) (lf 94905178115550791936065562) (lf 123709890928797) (lf 2023543))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 1695936) (lf 125906229469349) (lf 125906229469349)) (lf 14027382981) (lf 13134550210374361710628)) (node (node (lf 82814444134824463330082835) (lf 3277117) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1053944579064422562) (lf 132505178579089) (lf 16040943787)) (node (node (lf 10330320810210796666888) (lf 3391851) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187619) (lf 15101272277) (lf 9372026984762365821102)) (node (node (lf 12819112095) (lf 138548666662936) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 53332690001951) (lf 16712016089))) (node (node (node (lf 9740061023700435124228) (lf 3293455) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127004935774371) (lf 2031683) (lf 127004935774371) (lf 127004935774371)) (lf 876621) (lf 108203214782563847118798886)) (node (node (lf 46732801122323) (lf 3195211) (lf 46732801122323) (lf 46732801122323)) (lf 1062946280693907596) (lf 14430134419) (lf 68726792429645)) (node (node (lf 32437539397651) (lf 3219847) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136125476) (lf 14832853147) (lf 132507192107241)) (node (node (lf 123705863954589) (lf 131952670539816) (lf 123705863954589) (lf 123705863954589)) (lf 106115691372719) (lf 9371950412022486253726) (lf 17114816747))) (node (node (node (lf 112711552868493) (lf 3326235) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920688686960707141640) (lf 131955757547606) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7315628109) (lf 62129454243881)) (node (node (lf 86321931657349) (lf 3359063) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 121510330671253) (lf 139104396091565)) (node (node (lf 1286173) (lf 10201653272) (lf 1286173) (lf 1286173)) (lf 12953510041) (lf 53332555767837) (lf 1007667)) (node (node (lf 6644097059) (lf 13087703092) (lf 6644097059) (lf 6644097059)) (lf 12953460897) (lf 106390194929469984315408416) (lf 16980590812)))) (node (node (node (node (lf 2483101701) (lf 9408965512754617893054) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 16912924796) (lf 55528894308389) (lf 55528894308389)) (lf 14295801989) (lf 15369789603)) (node (node (lf 9731940489) (lf 3457325) (lf 9731940489) (lf 9731940489)) (node (lf 10994736881380318601250) (lf 139654889193596) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1827023) (lf 16712016041)) (node (node (lf 100615985488019) (lf 3391845) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766697) (lf 53332287348821) (lf 132507192090855)) (node (node (lf 1302559) (lf 85772107743256) (lf 1302559) (lf 1302559)) (lf 138001528610971) (lf 139103053717709) (lf 17114800375))) (node (node (node (lf 73735) (lf 3522821) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 15302393956) (lf 125905692565637) (lf 125905692565637)) (lf 15638077639) (lf 130307497435301)) (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (lf 90673421184014633310388236) (lf 132506252353681) (lf 1941613)) (node (node (lf 10268893333) (lf 3285391) (lf 10268893333) (lf 10268893333)) (lf 12550840499) (lf 14564368537) (lf 62129856946281)) (node (node (lf 14966579355) (lf 13087506460) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 140202833862875) (lf 8389615723))) (node (node (node (lf 11342585993) (lf 3211543) (lf 11342585993) (lf 11342585993)) (node (lf 127005875364007) (lf 15033172047) (lf 127005875364007) (lf 127005875364007)) (lf 1925325) (lf 131407143526599)) (node (node (lf 29138736029701) (lf 3342667) (lf 29138736029701) (lf 29138736029701)) (lf 3288719399) (lf 51132995625029) (lf 110016382146554406048989228)) (node (node (lf 10404369013426501148690) (lf 3441021) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1387141674136010772) (lf 14698569883) (lf 1085498367919587536)) (node (node (lf 106113677893785) (lf 12215222316) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117023) (lf 70925010329693) (lf 16846119099))) (node (node (node (lf 918820095555379332) (lf 3522845) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10920940892388331913224) (lf 131956428636256) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 99516339626117) (lf 3539287) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 990909030104334484) (lf 130307497500845)) (node (node (lf 88521223397525) (lf 1490951) (lf 88521223397525) (lf 88521223397525)) (lf 12953493673) (lf 68725718556749) (lf 13651140118577370775602)) (node (node (lf 12013838499) (lf 16644472884) (lf 12013838499) (lf 12013838499)) (lf 581699) (lf 123710025179297) (lf 69827243663423))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x314619a83b306b9313e03981dd033920a64aa88290009231e4a888c6908b25444224c4d8f4e1c943324c4b8f4e188c3ca4c498dea1fca0a1c0a50056050c0304c4786b2311657484e4988715f43f548df91be1162577c35915de04da620c52501c630fa576c21f0cf209fa453c52501c615d409e8aed114d30fe09e8aef06b130f63c284f89877133c29484fa974b30bc5d287ea98730ecc5ad4c3789fa1e4c1b24c358eee1dec3f68c33924618d2618c6150c2e2ac2617c57509c930b63ba84e491db0ecc56548a7914e23b4615c35b18531df42724b418b5a146a448cb411121309e3f68c25974a1392611c5330a2930863f48b070ea9307e34a8644983b0c9418b808a983707442fb4b538fce248e5a9892292a71a34321486f8d961fa2435c95310d52106420886e90a321440414355866a087c1aa8c1995de04f260bc60f0ca9305655b835c982706fc0ba4c118d121ee2607c07d05b120ee41d8890981b0bc41594c0b890211fc3fd4c098cfa190a46cc8d908b1301e57688ec98031f3c6008a48980b183c3678634980718dc3bc84e698031f3c54e8bff86f228825fec54117f71a4c3dc4bf981c6139a5fbc4190c812fd6195876891b7108c3234219843209fa419c4591066236a5f9c24d0cb12fc603e82da97df1e2c20b852909f12fb617c8203056d21b6489886c97d710843224839915222ac41c883b12be248c3f687730c692f9e1d78be697d30aa416c4be7866a2b7a5f2c61b0f5a10cc340866a97c718d43b987e896f306ec0b94b7796ee1fd42428b7891ab1294253845900d623544aa884897af16345eb4be181c60d7a47bc96911ed092e1a283cf074d0916122800b04952f7e1de835697bb02ec2ab817297b7215449f88bc97b302ac0454bd789a213fa5eac61b083a1a043224bd38dca1d7a5e8c71f0c4219925e7c5bd09aa1442575caeb1161259e4b3896911490c6e18d808a979b1b8c30e8640979703ec27e4bc98f12205a5b1c7cf16c52f1e197831d01152f1625e808a978702ac17b808a9783105446a8955118520ae41588d508b1047608e84330a2d2efe38885b510112ef630786349777255c4164bb9874e157440f4bb78f7a1fa25dac33507660d745d9cacd0fd12ec64a9895e975f1ab439b830305fa0e925bbc7fb0fee1b9437a8b7690171314284480990161dac4044bad8f920e4a5d5c7710eee201a5d4cab706ad2e9e4ff821f15152e964af88ef92a623ba5d1c7770fd52e8643e808b02c60f8c1d3487d854621f25cfc41d0c812e76263856d09d12e6e388874c97331e243fc4b978866146a5cac61f0c852e4e46b845890fb0f841d2483d907a21f25c8ca05075e277a5c7c3e707d2022a5c6ca0707ca29225c5ca3f0dde290a5c4c5c30f522062421c84311620e525c3c2a707552e1607c8b838b46133c27d4b4587a22d125b6c5b5100d06de1d383ab036e2db218ac31501152e0629f80f9029d2dfe34c87b896fb1f3c3fb4b7b895a182a5bcc7d116ef1f4c2334b7587ba0f7c0454b7395d2139a5b8c79f0f712dbe574835c96db0bec0454b6b8c3619025b4c22f06c92d9e24384850fe52d963e787f296c71c9440b48d1927e23425b0c7db07592d7e21987ad0a2d2d763de86d90fd12d6e3e187ea96b31e843d1843496af1e0c3214b558f020e9a59fc2c3167e1fa25a9c94912c12d4620e8644969f0f6c3d58816969b00645a5c405080e11425a4c35b168f2adc31b4b4587a6022a5a1c2f5036e022a5a0c83b115521fe420887e967f258444fc949113d2cf64a1891f92ba247a59dc6f70fe92ce626884fa966f114c228847d08552cd61df857d02f92c8e3c7861f164613f2599c4c509cd2cc63d48514965f0efc2c087ec90e3255c438489b92ba226a596cb2d1151289607a8a24965b254c44e4b09961223b24f6c9ed063e0c8c52149ed93c60cac4f64b2b8dfa1fd2526ca4d00312ca61c489ca964f12e43054b258a8a14fc5364b2381de0062512c4d3019124864a98920930728944c1801896430cac3b34b1f8f4219fc3dc485d92aa217258ecaff12152c6e24287fa9633187c3224b17837e05ca58ac08308b221444ab88d69627165c27d4b118b461fda587c7cf0fe92c362ca84fa9223244c4884b0b8be2256e4ad8b0992ba2432583cac712852c163a7880316072bfc4a04b01923a2bfe4b48966925324a432b4afd837603040934afb8e221d3a57cc5b50be12bde2d6880295eb168c3fc4af392da23ee4a988fa915f21044574af1899e1442577c8a715db25744344aeb92d22562574c8f311592b9e2c087ea929b25343bf4ae582060d92571c07305b521664698837810620dc42c4ae18afa17c256fc21706ad2b7603980ae95b70ef456cc22506ad046608c80c895af076c0f5808a95a71a345694ad5881a139a569c6f30c852b4610f8356959f0cd43f68359159b2abc4af48f3907a23ca565c33506b12b2616d82d703fa0ada563c95d12b52b1625f8606958713643ca4ac1923a2afe4b48928957b0014041882d12ae214255dc17d02f601b40ab884b10630014417c831105d2ae631a8ab791562ad64a48922956725744764ab1800a1164417895111b12abe41c88a8955b1f0c3f44aab92ba229a554c39b05ad2a9e0f181d701152a960f283f8954707f4158846388c600622bdc4a50af617da550c41d09f1) (ReplayFast.packedGroup 6 0x32644c7a11821125600a80170929319e332878f0a21318e3fb87fb0fa21f4c3808b6098b310cc22649838fee1fec3e887d30e02005c00a8982893b005c00a849c98631fdc3fd87d10fa61c04442c01711092ed660087f697271e7c40c4b61802e00544844b55851e2af252fc6bf0ff52966187875494a31afc31a4a4f8d5a1cda526c7a10d061ee2519c7a70e561992097c1bb018204ba505c07305a527de3c584fa9323293c52f89911579279639586210d7926fe1538873002d26a61a68c970029264e25d80ae931f1f7c2b1498d8c3a1e524c5c34507ca2d824c4c34d069611824bec1690fbe092a4bdc337067220c24bcc7df02de092a4bbc969193a0b5c24484fe92d3122c24384fe92bb1f7c45f83a687c7058c1f183a292af0d141f289558fb60e9218bc317064a25224a8c6111299253e3c38b5492932d140458163074519b62ab87df0cda251e1a583aa92771e2c27e49378f2613fa336c7df08c222fc1a683aa8cd319a43c1866c917f05c42304885802a22fa114c8291062221446c86d7045124d616b82d30dce1bcc00b800d048d24b651b82a9001a28dc15382a91233005448049178f862ed200cc9930031244e4bb891692132664489490393022422480c987120523f64be8900917f263c526449d92f223f224ac97b117d119e4c68466880f013420343fb93120fea030c49d00c110d624e843488631254218442f892a10ba218c3ff086110be1ff842e88cf262c2334017802e119a006c00d08cd005600a84668033294400c491793520062489ca59003124265058018920728cc00c490193ee006247ec9bf003122fe4f2801888c3118400c4407880e00621fdc3fb00311026204801888b7116c00c4405880a0062205c40b0031001645f8004913322fc44c488d917e223243bc8bf10ed219645f8864909b22fc4264847917e211a22cc90908b1020e484808291cb2424472485792a2215a444c951111121864a88860919f254446748e992ae2e4a416c957105923164ab88c4907f255441f48cb92aa24ea460c955119500a646080289127230444948a19182228242dc95d10b502de48980b691bb244c47e484f9292213a441c949128d22064a4892c8d5725a4355485392d2214a0fcc96903f11dfe4a7877e8d5724d4355485b926e1aaa30cc9190c31215e48b86188a9f240c2a748539202153a266c8e90999116646e845883f322040fc484f910607e205bc85b016d020e42b8082907f213c041483590a6020a014c83f0051001641a800497872f0c6444be998c6319a46ac49311a92e861a28ba091af126446b4bb9880630c25bbc40516ed2ebe2508bae96971f7c5dc4b2388162c8a59bcb4b166d2efe4128bbe97870c9c6404b598dda2fa243ec34510f90956021825484a7010c12944cd8802133230cc4030c311c7624c871c8957124c255441587fa105238dc4990e3516ee24b85ba88270ff42094057807e015a02ac03f00a910c60228430885f011421744a9892612a208bc041022d1cd62508c58898312845e14061880e2d62023c04700c1126e24d84c082530124094412f809204ba093c049024d04b6024812c84cf012c13342638096098a2e9c4a10e690986025826084d3012c134449f893e174a26dc40909b51cce25087328e6f128439b473989421ce2313c40b0c4d175e24f85d68ba3127c2e845d5893e175221ac40708691cee250873a84cb012c132412b809204aa62bc2fd18ad050e023814297bb061c5ee4afd80922bf265ccc2d0fd532de2e18604996b1eb4219866490ab21540414bbb800a2eec42f45198b021462659c339066e08744184cb1900a1d3c18588030e9e06c4188893f927e0f2a416c82d000932be0a280ae995b0e5445288b192d222c25a1c0ab168532ae30f820899531dec31a4ca78ef60d6a4a6c96912990c661948319011532960ae83969237001430c8835117e246a651c2a7074921ce3ee83a4905f0014417887291af116438d88d712ae24f2650c5ad0a21327e2aa8551103130a66148358993b122c24682d6933b0124025899d0f560dba64dcc250fd532661a28c978fba0aa41d24c958e42205a649c47f09161d92648c0a70079323e379864899171f7435686b31916205a634cc6910362dd419784bf0ec932266448c80991b08143ca4c8b8f0e0e92644c7db07aa0c745e3816307460e9c3c3834b18ae205a643c087010a0fc228cc3bf01d222a2289c5130f0a1462626c7bd0fd52f065e0845897b720ac461493f97b6020a42ac93f10a92f263f3820b0d7e0b6a1d4c725179231321d1c3a90f1a0e8a56ec32703c22b72642c21f13d5320e216844e98eb15542ab83a695bb12f456e4c6798ce31d2215c405085532061ea83f898ff1a143928766925325a44944c7d96ea022c18b83f898f710cc288489186b6224413c4c798d7e192263bc4c509c931d63b3876909161ab42334c738aa615442884c71890a11fc2254af78e122bda637c3d907ae022a636cc3510720d5a635c225042e274a634c5fb0b8e2f1c3b24c67880a101c2254c6587d60fb4045481d81960d6240dc81d0f02206a631c4a109361d9a630c76d0c69317e1a283a68a1713142854c5d8d1e19025d8c7710ede311a454c35911522ec43f54c5b821e16b428a4c598c36187439d4c578d6e0ac262ac22b054e0b4a629c2a70411)) (q (ReplayFast.packedGroup 6 0x353e028802704fd241625285730bd911c6272847109cd161641989050b09353620083fd09cd33a63d6868119d1352e37e87f89a531f240d28d2902713526263854b09c9351e26385670b62214a6a2c4c509922eee5dd81169a531f240d78d289a8720fc42888c3105a132427284e708e210520d2c1a3034a201a6a0c499092e200a69fc4010806253269ec7c90b7234a269dc7c9078e1c544024d399a5e18ec20788e897332e643234d3782fa13ac031840d007934d636688d89a670de44e5427584ea349e50f8a9b1a430de45234afb86f2287a24ac88904a909d613a8a2f1a3e125466c488d978e0fe224acbb5136a29b44468d210929222e3888799100512564ff87fb0d7e0cd40718a630fee318c3e887d313de12545b08217075e22ac23486fb1076227c4418a8b15da0af433c805305262bec3aa8d2709522394445488d911a34861878c96911b1fec35f8a6d136a149439e89ff066a038c530899714ae22346318d210fa227bc24a8a8b174e1c0c1d788ad115619e4234886d11e620ec44f827f199e34b40288111105534c605d810a9a5f1b0430886349a5b131c2b384e49a571c34360874e911b29b44da85250f9227fc19a80e314c2265c52b87f90d7e34845458ba70cf20d6c45288ad11562bfc43688f3156a333c6018635081e1db43bc860f0c22184c272856711be2234693830b19a220dc694c3c9100d349e1ad88ab11061d3c4488d2585da0952690c6bf14da26d429287c913fe0cd40718a6314c2265c52b8a2d0dfa1bec4f78b61042e0ebc1878be70a92229445688ab022222c443688f3113e271466782c3057a018c149828f033a06640a880bb072a042c1e4801b107e20d442488310992342a62ec41918b9347e50e8d1586e22912688c4190d021902582c6770e222c12642c79b14f1302e581874e945b1f4437487f884eb09d44c8ca1106f228e2442c00d110909d667389f9132209d46058a2c990718dc4938925115e23cc1ad877d17f1302e34c8a2a8eff0de450b42759a22345c68f8c0b190609d2088c21717c222ac44f88ad13d60b0c15e806900ce044213ac21717c222ac55a889f115a23cc43688af01c6281c4c28a31146a288c51f87a5066a1ee428e85410a6628f451d8ccf098a33ec5fc84e50822103c2b3877f10560c2413a86350c22184c46c88df106220dc08981cd027109d61848ccf066a085c13a82710c560d5409d81cd022620d44188293109d1dfe35f862d0fe61eec600879b0efd20ae16182bd00d60a5c41588489817302c641c3791a0a286a605ca430dde1fea602c175032928b634c8a4294570de450d49919a22345467380e31a22320c6428d211156220c55a883b114a302c33889911456278436786350d12183c5164991990a19c44c8868906f2277c50b8c051431348e1bc8a189323264451f4d2186be0d6c5c883351a39320e6888c829a2b0c3c68b4c838d26302a57dc7fb0fee1afc57d8c009817038c68b82171a2a347c5f088a5115623dc57f883b1a2e0c3c10b873d0ff61fdc3c687810fa230043dc87030a3a15042998c0b090e320c1bc8d211445320e50b8a1514262bb42da84c50f36013c64185069a430cd45038a3f147a28ec33c8cf70b6a1e6c44883c510160934087836e9a3f345c1d78b911a3b0de45114d159a3a1fcc3c487d10c82106468a4d1d8df61ba468a87f68223038c19a8293051e0a5c46c88df106220dc2648157022202da68dc4151a33231c4254d1793c60de44ef4d158fa633fc1bc8cc9946e3322689c6891481264657f821f066a28d451889850ce2038c4488aed00a2014c3448a410c1e094412786350d7e1b3436087f30f763004388879919e61d4c401894d0792128c2d68cd10992181c4c84d118ff624643fb86ed0e021f4c1bc8cfe893b003424e4d0f8f3e1e945104c85842e3212686c041007e04ea685cbf9004611d40354cfd99fa145a684c42d0e121992440c8cf12f610bc1ad8655110222aa683c60f0cea18d2682c7fb1a071fdc37286f50fa633fa4fcc9f91a060de44fa4d0386e627e64f98383140d23f637d86e913f223f2680c21b0c6933fe5078017001a00544814b3d967a1d3a67ec125093e144267dc52501ba15dc2724cf9861e278a67bc7c916d933d630d867f0c8533ce3e48ce099e31e243c5866b06da145a025c67f0c3614cc2198be50cca012c1b6825f04ba2d7c39b84d708c61ab4677c4210c8133b65b68a1299d7199433583010e6d33a6219861b17ca1994180873704c21ab40fd864299cf33944d14af390062bcc2834ce586f22692671c5670ae6237a5b6c79b16d933863cc87111009337e22187b899bb14cc5fd4cdb8de61a343b04cd9952a335e53187fb0dca1bd45b08cd58fa61fda669c6f70ff52d860068b6098c7298c6314c9794c627bc631cc9718c533462d885b91629333e02981d302793336149861703f130c6028827a93d70c3403282c293cf297464b8c30892b038c5f3835b13ce087c3fd87f713d61f443e986fb001a1252665c4c909c923f600b8015001a23f2664c017002a00344804cc7948214cc633c4330d12319a48cc7f70fa61fec38086ed146e325c00b8918998b1a243334a2781fe03c44844983944e260a661c0e306b133063448cbf8a661ee265ec7891029260e64b89829977129458a4c978fee1fec3e887d30e02) (ReplayFast.packedGroup 6 0x14942908a70935f26ac4d7851f135906ee0dd81289cf303e429f8500961b149c5864e778b7e1f6440c4e75805e10aa65cc8ad155e23cc4af8cb89ce716046cc4e71868e101a542ca851506208453f4e6f8012004c1234e6d81d2036c4d54b0b8afa2c2a621c3bf148d27063de8c42893b270424e4cad866a1f0c6568bde97b3298c37486fb16c106ce0d98bd89cd7298c37a86e516c139a617d82ff0411399e1da8394869f005c1a74e6593be085c4e4434f802a0034233834f1aa12c9e29b8b269cc730b43f34e61843e0ce4067835a9cbf1efc36287e89cbb15ac2d885f09b0718446c14e5b8e22195a72cc7a71cb12d8e3e78e470f4e2d8c5e383dd178920a641488c30825396639883dd102d395e31b863508e6104a5a3c4fb09f2032c2068b4706bd222644488349cab0b8c16f86569ca7034c1ac4e518cfa2daa727c21f0c7539362d28c489c9307847244e4b8e3e188465a432386462fc2724c1d501152f1663f8bc51c8f1c943d38815038a205a04ac097012a17d2517cd1d145d39163b987ec83e307c41ab4e43899e14ac27d4e418f7e1b243f44e378ce638da71fc1c3024d33063d08cc09a3b34745024e3d881a013c2284e3b8a4a15d42f84e398a8212e42258453005e011c05280a7184218242a88be8963b201c58e85f09817302c4024e3799c21c446054e3595fe36c2719caff19c138c63c284fc9c5f15a43e087ea9c5b1fac3f484770ad223622d7c5b70b5e2c52715c0df12f538a629e8b7e9c4f214441a882d12f6033c1ac4e258d96087c576888f1556247c654cca906ad388e365821f177938863b987e6988b038c622896512be22bc4778c28988b038c5d187eb19861dd46224e1f90422eda70ec679043e09e270dc61b1aea1904105840d16e60d7a70cc6c30f7e1fa270bc7150e1a2c52659c35f19660d625d2c4c50aea2e9270ac4c501c630ba585cb0b0fd5256e4ad87ea95c307445704e138fce256c2f64c178ce61e643888c169be31a646f84b198d1a2c62708c3470f5e09741b74e0f8a2e14440e18e0d8172049a65dc74519761f144024b09961217c2424c83f109201aa703c7c51c0d382e26285069a6b1b0469a4e09899e13e2703c7c7162938162c684fa9c071f1c4014bcb883e2f2a65dc4a7197511f6346864108fa1da43af82f70e75380634c8cbe9bff1da43af82f70e69341e10f8d069bfb1b3c3a74c118fa616343fb49e18f4214f46084983930627825cdc78b0fe904364128b9a82130424004810c9bf71f443fa4cbf8f4632fa6fcc52b0f7137de26284e50a0e2acc47c48dd91ba22b2641c0e3190537d64a688a49be710a401b86489be315043dc4def8f4a1ee26f6c61f04662d426f5c4cf0f2937a63cf87cf0f29379e0e8813896ef1bbc3fa8b770f1219026f2c4850c91378e2ca87f69bc31a4c3204ddf846208fc2314ddd8f2613ea6edc7d10f29376629f84fc984b28143e18a1e877303742c08c250771375e5118373114537563d1852b15e1374e466842e9ba312bc248432d85f20cb2010c0df004204f44348aab15660d6c0138bf89b9b089c1ad4021803e00846e64ca38696328a6e7c34d02ce0e9a196c20305610c6e196831a9907087c641877b0ef237365b9835a9a43348450f4dcb885e233c46c4c83843e320a42cc6570caa094442c4c5b90da244409c8c5b0be1216642c842e9b9312e422a4dc78b0e16fc3024dc5927612144fb40d980a2036409e4d898d8e36226e1c3470692101255ec11502262af26e0c7290b862b5c3044dbf883a19146dec78f09f936ee3de87110f32200c581cb030e9936e65db8db7960e1d3a435c86b121d36d619383f89b67369436c8ab512c21fa26d8c79b0b6a200a6d7c6cb043e36b63f48dab959a0d5a684c79b11ee2bfc2838d09100536a61d98d591b4f2b3461c4da58db234026d1c7a10cd61994180c30104c136863d185310f71367e11e8c8e984312e42a0860a94071b4c1878c208267131429085750fce25644af896311ee23bc48884e50266038c50140ff937603fc4814d9d8246135c5af4b338a422cca6c8c5250aea36443f34d9b86860d044844d998a4231da0e5c153039605ea6cbc4330cca19ac67e830108ca1cda099c575098a1e6c2da8c2f0a1204cc2f84d958a4a30ba6c9c4d906861e526c8c95f11de13aa6c7c4b90a5e182a6c6c43314e1362e1928ae29b1318446804d87806e118a0d0c1a1035e17c2573c2ed05c609e21dcc7c307722b9a387c30b0e1d361639087d71029360e46c8613106132963be84c91949360630e86469ae3170c6b84d7f8d0a35f63d7862304ba199a6bdc39505ce0a72451c3b313e90c4e45183128dbf1b7c22c89389af3124c24b85ec9a9f353c20a4d77827a13ac02884148423184c1084d758c361a043214d739a1a353458a4d718a5e18125cbc7ad172d35be38586548433014410c4d6d8c3e102a6b5c42f0cb135a630f86469acf0144110827e84fb09fc0f8827c9a73095413e470f8e1e1d3a52ecd2f1a721b34474488594ba22126b2c6ef0fe5358e3e887d319913586186827e9abf332437a8a429abb014c0e7813c9ab712e430349199232278a6acc3351985084610886349a93352427284710b09355e416883110a21c3c46c4d5588da11ac2754d53922217d26a8c40908161e52319c30b05d60bbc13c86330e9d))) (q (q (ReplayFast.packedGroup 6 0x39945f04dfb915a22ac4798ab51b3237ec5094eff8aca287477f8a151e03162c2cd8cfe9dff277c1de8823189a259445783871cca0d7a634cab3185530365e182b308be119435986b718d2169a159c2b3181a0bec1fc42499dc6092277ecadd143d3bee4f98e6513be032c2b28ef918a21cd450b88ad0d7e23cc77d8a1d0d1a3bf43248641006e08041214efd9422032c2b2840d09d2131466e8a129df713dc77a861d0c8231e63468a1c849327cc1ce89df030e032c2b2824918f228442d1810101e613dc77a8a1f120618944a38a051df2285c37186469df30ef436c82250e69251e3ee894698f30e744ef818d019615944c08a0f15ba287c1de8a1d070e0e2473289a306be22b455788f312be366450987a318f2285c36c87350fda28143de8ef79786288263cc68d0f72147427284eb0eea103463c87ec9bf737ec50b861d0d1a3bce37186429bf71b646838e4b14312b762c885a515ba37ec67f42498196061c1ce8037049228747798edc9deb16842c78cfe9de708040098037070e0e24122810b0d1a3bc627b86409dbb00dc1218c23870e2872124c20b13e6277c2b289810d7e122c56e8a1f077a1cd4502866d19fe1f7437183ab03fe092256ec48b1db91cd63e18ef2873b06440658565064e2b741ce8a050e6a1afc37b8a1f184a308c169820b1de227cc1d98ef398a22b343f64ef181e208bc4814c238dee287c35f818d05163b942b2833507661fb44ac8db511620f141c94735873a2b74193818d03220b5c16d81fd120603c450e8db505f60e1c15b82470d6e336a1cecadd064e06340c88981141e2f0c61182d705b60a9c48180f1017e0d3450e82a305520a9c6da839d070e091c66d873b0e6a1e843ca4c239442260435f86f709161b9c50f8cff0f7a19b42a8858f0aa6162c1538a11142a240c41180ed01e202e44d18133142628743d18c2295bb0c9c0c681911302283c005803700560b6c16986e71b6a0bec15b8add16893bbe3ef8eed82d20e9a775ce8710361ea42e848738d6621ca774c1e100de067276fcedf1dcf287c50283b31dcb27cc771c38314393b7e77186f50dca33fc3e98ede9dc71fec755859119fe1f447264ee18faa1fd43ea86f50dca33fc76fc5910fed39363fb87f51c9a3b762c886e519fd3b6e37287f490ab215443181169db3183c4e489df0cea36ca76bc07305ad3b5610e820f10613b4e3d386690cca1e243118b4f1cb20982629c34b0c4608ac6294b37808e2cda759c389148d3a260b4819a9c4b0aa4373871f0d79386e2bb80e9098a147c6234dc18fba1acc1d6498f82d2263a6dec78f0c81353668787b89a8b36f43204cbb8b1a1fca249c4931975125e6a684969a8319e4712447d8de211f2250c4a11b8132962638ca496ff0ffc7594b0d8802351208ec7b1023923860308b7e907f003c7444499899e2c3204dc57510461ef43f5895915fe36c428f88f7098a1e6c2da850712be23bc271896312222db4177880b035a126402085f10bda026c41a88cf086211ac41f88e10e2212aa658cd41196132ee4128cba9a8735346a14d498d02386a088c3bb02212bde3d68af6892f125c6a44d978f62365a6abc4991aad012e3d7804a960f209c5834ca58eea3292319c6790c65385e24c8e168b5f125c2d74abd80822af2582c799160936e64108db895e71e6c5794cd1892e3342759c4971d653a464108e909d5b1e3c7564ba58a3e2e92711c6771c4520a61fe88289a8b01046a24cfd8f6233f2678c7b119e126fe1a589be823b14d408e4e37904238da191c6f906450ea63d383a89c2b149470a4e398d3238e24aec98912b9333619d8ccc9d131f7c7444cdb864e336a604c61b1811351e3e38d469a23186c6884c5d8de23172753c7b11d4d392e3428e4a9ca31bbc7284cdd8f4633724f2c7d713c928ce3108a3296c3298c5b04061809a018221ac04d0869264e03989929adf131c26480051add3b4610182629adf234c46f842f1add3b3e29e84fc9d9b1a4c5a84ecb85520eaa764c0a9008d3b1e37687f49d8b1afc3f74ec38f0a3b0620e84fc9d7f29b42678a789d7b078c25a80750c1605340574ebb80e2002401d802d058a0b2c1d380af0922060c0b94eb987a20eac0fe82b09d1305c41a68013001211944ae8e8907553ade1a489089d6b04044844b0396062022759c5b50b62372a758c6970c812b563e886e90fe927a6306877915aa19124f3c9e713d13abe45789149d5b13e427d80390172102a755c5a50ff53aa611286cf1cfd3a9e26b81230a353a960b3819a9d471ef441188029cfb1da473e876695832b0432a4ea18fb60f9440b4e9f904e28f274ec4db0f2930563678225182a39fa74dc3bd044a0d7274ccd8312993a5e11a89e29973149419a8cb893e30ebc4f841bb818206ea65cc0e30aea32e2583c6cb0aea1d3c58387e695ef10cc65a8af70a213a56240849a9c6f1ef43658e369d27147c2ba85b50f7a257c487896d0fce17b43a08db09d231b2c6dc4e8f8aca1fda746c487085532e665c835c9d1713ec27c80f508093a2617d82b09d0f0f74742c729102d3a0e3658e7e9d0316e44034e7f8c1e19cc31a4745904e1ef42da8e7f1b621d143a18e129cff25ac4b88ac712221f9c3a485ec9cf71e6473d4e7d8d5a1cea73dc71112b22afc533c60f0ce6195a4d7c9af1cf6299c2918a649cf7) (ReplayFast.packedGroup 6 0x287c4ef86290db203dc38386ad0ece19c431a860f18fe286207bc7650ed21c943388bbd143103c60c68d0480f7063403d8d05143d01ee772831d140a277c1db8a0f130203c45ba8a210f920fcc1e2807b0196063419a88ed114a22c41ca8151033200c4040845f091e120c3b287691b021cec3418a1c81e301ec0c683f901e2004c0058ee301ee2c9c42140f793be01ec18e8a0507f203c40c68a0f13022f1c00580f7143e30941958ee313e605d450b861f1cca004c0b281990102122424783cd1087042c3aec38914390f3607c838d0d1a19020b2ca1501960edc1af8aaf12be22b447988a511620cd45078981178e05440c28165037e32b41cb8297051e0f345108823189a287448b85750d1a1afc5cf8a10879b283c4c08bc7033e283450487fd10362b741e6875b0eba33fc45c8469092223a42068423173a28420bac3f9065627245078981178e032c0c6821b0db222340318199037e05d448b88ab156a341c50c8d5b142a208c4218a20911b1b641fc832b1392086c1db830701960b0c44e8aaf11da3b9207bc7fb17fa1bd467f808102ca0662078c32b141e26045e3830713be01ec18e8a0501960634076838313e639940788b9106be285c455889f01ee240c0808031142206640b28c21142a03fc50f87fb17fa1bd467f40ff8aea3be207bc07b13be063400480bb0332018c04082c3091e1b647558a1e81e31a340788903048602ec0cc80810912123c32440f1806e00e4018864903321b8c378816519fd03b60bb80ed120603fc07b838c81db03b4078838c863b01ec4ef818d1302283c5a28ee1143e223450b831d07f139360b481989bf715d4275431d978e0c740b18949033200c4040845f0912123c158861f03fa191a446ca0f1302032c77286d9168a0ef4112835f1156227c1fc8307063a0af4145894882eb0cd474d41618db2086c59f407b831a065c4c08a0f00f62d140b1888c80f705d40c6819d091e3aac50f89df140a0edc502818d033a05d4241848f00f61224031819713be37ec0b081bd12060fe4183832b139228741c189f317ce3994455889f05861b6450b868d0c3e19026fdc981141e2f1c04583f91b030c0c3b24175831a065c0a8819d13be26045078081001236045e383f9078a2d1450281751dbe15847268a1f143a0e0c1c389f31cca32b26c0c18d033a00d4019819700c6058c0b281bd1dbe33fc50289df07f20c1c19589c917fa287c50e838313e6399419a8adf1156227c16186bf0db2360450b4bfd8dca1fea56ec7211035210e392881a85670bf41d14249900e0bbc401418f8fba0f4415683a4831b3b941598efd0aca284450e82490d320e244d18f01142a2b74292818d13be0ef462288231a9906361248f01142a3bf40c78a11143a15940c6838913460c9c4218db495bb09247808a151dfa063c5088a1d0aca063434c838913460e1c56e83f917fa210e6fd8a05076636a44218823144137ee4c08a0f168a01cc0c98aa90aae122c67f4bfd93be0ef45fe4add864e2b7464ac3bd13bd210e1e2818f1dfa28740c683891346038c3f08981141e2f0c5ba8a05184a01cc19a88ed032622940a8884297fb038c50e85651cca2f8445688f31b3232fc5094add943a1ed407185651302283c5e3832707e6277c7328eff17c228844568bc3193e23cc5028cff1b323be4242848b1426285c2e786410f122062124c18f1dfa28741248add0d322ff2606c38913452ff622f87e108ca169c5088a1d070e27241a885650712268c071854117fa12e450b8be9043e0c9c5f089df048a37ea56ec45f1dfa1f8423285a7143a01841c483871c710ace0c78efd0b2e3bd450a8249143a2b7458c88230f7a0acc19583271c521e0c3d08a191db2285c34686e3173d2c664c08a0f1442343c5ba87d719292b7677e8597142a0cbc1598823073b343c71442b3831e0e1c4e483f9078a3bf477a82490b2e28543f085651302283c142895915fe0acc5e18a210f7a2db450987a31c510ace4b288af12b222c45028c25066a2f9c1c9835713be0a2c10586e705a90a164c08a0f1872313477b8a048493260450783b3077a28144ef83271b6a1b9c1548ed71689063e77e8981141e39240ea8bc703ca28541598183031e07843f08565073a117c23285a70d76281419a8c390766259445783f50e460d5c14282a50d660924732428584161c8c18282d313be39941128285142e18745a846bb968a0ab41d1439d9dfa26045078e4903aa2f1c0f28a150566077c4d181830392159477a8a110a4a038c50e839d0d7e1ae448685f709461a643b3830305fa0e8c50283b318891ae65598ac71cc50e7677e8ef5142228740ef89a303ca28542928981141e39240ea8bc70566060c0c78565073a13de34c8760873b0c0c17e82d707462e4462242b390462874510879f07ba1ca47438c9f0fae324c67f42498d3a1d820c6c981141e06341ce824909ee2f0c15986b30d761ae43fa8a1e8d7309240c6839d09ee283c4c08bc305661ae43598ee313e62e4450289df019615943f08ef91df6303450b86911de113de77189f3073a2b7450f8a2101963bfc50e846508be287c77189f304920e744ef80cb0aca3b742d3810101e613dc48181fd055e2c645028ef9142d3b761248ee313e60e744ef83bd019615942cb8a11070e0e244e48efb134628141578edd1bf6)) (q (ReplayFast.packedGroup 6 0x1fd424587f68d772aac5638ba306b11a462c6859f19fd176e072897a8bab1bf43e987f889ef05a43ef8989170d120e0cc807318f911f629e8aa0879b038c27240d181a2332a1ccc31106163342142c7410e2a17dc2f681d319a10a0e3e385b110061d042f6418d905a062e443825481ef0f544aa40a387a20e8a037c711167900f603783f500de079450a8a0f130207545e381e11c92063405189df19a6287c01e882314422874394879f1d0e2c643ec80f719fd00f60c6806f03be07944c08a0f1c9207545e3803d0506028c4ef8285041628146698c251dc627cc19a8a1f06ae2abc4af88a515fe28544d18cb90fd2284435f8a1d063a288427b870905fa36c416b8a130316390a18ec79f1c510a166698ee68147063403781df03ca26045078e4903aa2f1c01e82831346287415c820b140a0b7450a8a0f141a25fc5048383070e27cc4e48245066a0ebc34680a316ee1d8450f8c250e121ca43938bdf1442286445288ad155e208c3cc8aff10da257c03d87e91c8230e469e8ea31b62284436e8569162a176c5098ccf0196390a141c06f007a28140f28a15141e26040ea8bc71c92063477189f3066a0a0c4ef8b91143a0e1c4e48e6501461fec50f8c2517be22ac5578ab512be0a141cc831d142d0e6636c8d070fd228644118e5914410c76346864916ae337c3b442858f120a1436c8953142d0a163c587e90fda208c2ba8a2114221ca43b28761088a1edc27c40a3940a0cd450a86bf1a06287c6128bdf155e257c3f487ed104615d468780a2850700f45028ee313e60cd40c68cd3143e30941d98a1d031a334c50f806f03ca2854507898103aa2f1c724838713920a0c50b821f06ae22ac5578ab512be0a1435f8d070fda28642ba87a101450a1616a82fd09ed0a0e66d86f305fa0b5203dc5751b5100f64c08a0f00de392401e894f02ca288403d8a1c82cb1f6c743407b80de26045078e4903aa2f1c03d838313e60e1c732803d07460aac0f086bb13be079450a81df134607240c687fd02ca33fc3ef895d036e3b841998793143e2f7c4c78823115a16b42ea89111c7628440808e4282cb01bc507898103aa2f1c724807b007a0e8c1558c5701ef1a64078c76709021d8201ec06f1302283c72481d5178e01ec4ef81e5142a06340b4803d0ff6287c07b8a210f7a28744118383070e27cc1de81650ec21a3434180f082cb28843de872305fa1c9c67f8a191db2285c23e87890f220e9207bc7290fb63baa01ec06f0302059c0b4817f1302283c72481d5178e01ec4ef81e5142a077c0e4818d01ee33fc37886f5090e287c50e8a1713be268c1c1838713e6399412283bd02ca0a0c01e890305560e943c487bb0fb60824510825b10463b6450c42839346013c4538a1102eb14f42804165869624dc4818a11007a013c45340f78d7e1f7443986e50dc60ccc3c3833f143e285c74389f3044a28841de882301db36ac5db407b85460e8c0b4818101da0b5a037c06f1b6a01ec0378327031a26045078b4500e60664554816901db1be43738cfe80f706340378cd3143e0c9c4c08a0f140a309477189f3066a0ecc03d819d032e01cc0a883f9078a06f41ca808b11660c0c5578a1d06ae0e1c66d89c9043e285a03dca1d141e01bc0c68cd3143e28146128ee313e60cd41d980cb11da01ec0398981064e0fe45ba8a21114a0f14557895f15fe03b46108a1481db208c5b68285142615d43d180a39c52284203dc8a5116206640a88395078a36d2037c18d1302283c4ef807b065e01bc0cb8151014628845e183f9140a0f140768a1f143a0edc1c38383139227cc10b8cac81e3286476c8a1681db06345da40a380f60634037819d00ea065c19787fd0146287c5fe83f919fe05a464340a38ffa01ec0c6806f033a028c0cb808501da2b14305855d0bae14c450e40ed8f7a1ff403d818d00de067403a8197065e277c506897f141228544118a1d070e0fe44e483c5190e0e6c1cf839907060e240b489f3134633fc1de8e650d4603b44b9896b02ca22bc56380df15be25ec71640ed877a208c3de8b6d02ea284c4b28e43115e2f84508406f9dc603c450f89f301ee28843de89df077a032c03d832f031a28344bf8a0907f20f14643806f033202ec0b4839b073e0e6407684b7097e33fc50a86a3104605940ba8965115e0d7c6118e6482eb1ef44118b6d14262d743f48c4d142e1afc2ba861d0d7a284438484cf100a1e5c3ca4165877a25cc4b588af158e0d7c1ac8e2d044625ea076c9f301960cbc0578165028a00ac50b810b120603b41c6853d1c521e1455040ed8c3e08b4141820880df27cc07b807b065e0fe46438a2101e2287c4ef83bd0196021c0c6898100ea01bc0c2809f0146059450b817501da1afc3718bb719fe259441f87df131222bc4818eb907560d7c1018e650d220a22076c7650ed21a3433e86910e7603b4157894682eb0cbc1fc8c87144202144118a15143a2b1430583890a7214c4085883f0bad05961de822506be2abc4af8b5d104628546108a1c81ef03c450f89df077a032c03d832f031a26045078bc307f2281461283c5066a23b445288ab155e22c455a895f072a05440cc80750146059450b822501ed05960ba8cff02ca1afc63c876882cb05943f641758dc61c843b241658fb205944098c790ecd05962b1860709a228542ba8a1081ef) (ReplayFast.packedGroup 6 0x188c0098aa50712042c0c9839f175e1d124e3c389152926e63ae89a292eb0e6400881890016004c15383ef062e0b4c11784f714fa1f84279819d02160b5c4ba848112ef0fe46578b4492eb0e6400881890016004c15383ef062e0b4c11784f714fa1f84279819d02160ddc16b825b0c46005c3568a1d0e8b1e8466244f3993a169a1ccc011001613dc153831704ae0fbc169822f126a2c9c0c482d71d1a1afc12d834b01ee188c53e87e103ca077c72481e11d2a011c1e88305194626fc1d187090f021eec23489af139e0e640dd836f0e890e66281839912ee2a021ccc2d304160b5c35f8399139a271c4f289a087330b4c10582d70d7e28044ba89b1137226ac4d386790aea2c1c3f3895912be2bfc4908d2f09e60e643b68802940329a450089fe94d327945008a6c93cb038c2ba85250fce25944af88af11de30aa4e7c7e1135e29ac53f89b3026629dc5008a94935f2aa45388a988e8b26bc50a89cf0e8a29a44d8813314e5273e4e689a10266273a3a2c9e5136626e44d689ab0cf215d43a28b0693cb27945084a718fc2209c54249e58266284a115c0130d12199c33586ad08661cdc1818e1106fa04a2100c011054e0fbc53e82d7062e08ac54782a712ae082c10082d714860c1c4f28a710d1235f24f2c957151219e436587dd19321af41e2870914921d3c3de89431816247c6304955854e0fbc16b8011001613dc00b89bf13ca2552547c2a700220fbc16b8317140d2a3650084db18952a264108a4884570a9c0088317045608bc341831907c61ee42a2838a94fb004400584f714fa2b1454d8afb0022002c27b8a7d158a291a541c67900de341a53ec011054e0fbc16b83171416291a53dcabf15fe305c445842d194129d63ee87db0e6d29c617b873694171f543fa4a018a6631624bbcd8d0d1219aa4b7c0e313690fbe008800b09ee01f41f789be84af095c6294321862e272a18ac01118aa0c8418a44f385ae0b4c35f820b0c69062615384f31946004400584f7137e1e2c0c48a0112de25da500c189054e0e8c0bf8a45054e0e8c0b18011183a0fe24fec26b071925be18b8a4489e7062427949538b4212423daca8b152a1b2c54d44f3888a2912140c281149111161e78a1c85031ef4670896b123e3a0c51f41898696254c1538011001613dc3da8add15ca14f40c4878f0f160e941d58a0b078a0fbc0de8b2705022e1c1058b4305ae1afc4f084f3030605fc280840d0f720fd44fe84450bae28ec300896f151e27724fecb8f07ca07741c544f3854e0d2c29e81890f160e9427983d513a30f9450344f38022002c27b834b12a62b74572853d03121e2c15383a514160eac0de83ef164e1e3c1408b8704162d0c16b84f315120f142eb8a8d13fa27444e789d313b6275c4ee89d510462c4c5808e8293fb14f4008800b09ee0d2c4a98add15ca06243c582a7074a282c1d581bd07de2c9c5c38b4305ae13cc54485d7151a1afc1e28a01079e082c51089fd14e229ec53b8a7510461ef45418ce093fb27f45548a1b0f7a2a0c5898ce114f92a0e4b5891f14323a0c50b49fd93fa2a0a500ca0114752a362cb8602951302a45fe4a01878a25be4b78a83153e27f65008a97151a2a4c5df8b011a0d25be5218e9f147a27d45248a3f14822c6458944f38a7a06241a582a70f160e941f784f300222b941d581bd16860b5c35f8b8703f61ed43c78281001613dc59383c512a6282c56e8ba30946120400b86ad176a1144337867117fa264c4b78957079e28ec5238a431d3e28f45248a410b6a1c44581496f878a25bc1ea8a0692df3084510896f15062a5c53d8a930b6a1c444128b0292df2aa45098a150f7a2db44b5896f123e220c50c810d13fa341c5444c2193a2273c4ed89d713ba27542da88271b752ff629e8b8f1d2a175c2cb8604977b274c4eb89dd1c6e27525dac43f0cce10d25a1c53d16860bd404580a7015a13cc5d1c455089a1a2421a4b878a7a06243c7834b054e1e2c1d283ef05020eac0de8ae512a600441698e6904122d0c18b808b014e2e1a279c4f309de06725c3c369025e2e041c54281854e0d2c1158c5505020822593c23111720b6258ccb011c45282e1a582a7074a0eac0de83ef0022002c27b8319141624d246dc2310dfe236a589c7bd16d92b96267852b031122e637588b887df0a9c008800b09ee0d2c03e8073002e2d145c78625128e1f740de8ba107de39a418182d10d79282e1538011001613dc1a5822b18aa282c03e80170c4a251c73481bd01152b76008800b09ee1f542d187f9158b1c0437680168f6b1e143da8188926b0b5c37c893492a708bc57248b98dfe005a0c4c2a70022002c27b834b0f6e005c4df8625128e1f741e281bd0f2a1e943cf87a30bae22e44aa818912ba0b5c10586ed0dce31540c48953081a1e8c3d0879f1a1e1e945628597162605fc3024ac5950e0b5c35f8a1f0f7a2aa450b863b123a2bfc6768a14951f2a1c56241898312061427d495585ea2552543cadd151e2a1c33b8a88951f19d433c8a8e95bb274c4eb867313a92b164e889cf13a6275c4ea863b16022efa554c82315092576153834b002239a41698955862e0fba4a9c4f9030e13f245cc41d0c3e08c427c86470b421bac00b488d928e005a421c6cb0c751ede20b85a109f1096e0fd820304b6282c4a4474186f228f2391c7cf0e0f)))) (q (q (q (ReplayFast.packedGroup 6 0x1dac3b883a11502365441188f511de22bc4af8bc906b50e8612d83cf193225f45b0807d015a07942cd819d033202ec4848007006e00ac1d04a0f84b60f3c64c897d16c201f405685650aea2a040f2819d033202ec0b18909000e00dc0158c1d07430b4c16d83a1090202bc5d049dd81c61e6c53c8799152209ac098876f0ee21e5c66188ad11e6365454089dd10422a544dfc4330a5e1a1472584b9179e26fc5b08453083612145bd8a01814a011a4eec76f01c61dc466188ad11e636545408aaf12be1f843cd8a79148a1dac28c8bb7189a27142b281e513ba363c3da49dd93ba29143b780e30ee2330c45688f31b2a2a043b58519138a0794557895f189a15945db86bf143a1e6c53c8799152218a44bb8d8f1b3a1a0412e8a9512121b4c21089ef047e19224eec76f01c61dc466188ad11e63654540879b0a5e29e24eac8610162045a4e9c6891b411d063a08a148933126401c8d9d0866105c4848bcf16c20d1c3118dda939f0d1451749bf8d0a12e4225488d952229e450e8ebf14da2d7c219888d00922bc467e855b0aa21e5427c84fb0072370a4d7c6f31811264e3ea87f892ef2a4453c8be51515257620e850092ab2a4453c8a1d1d7e29b4294888d1b2d251e53689c50b462a6a236c5f108da17d224ec5a30b1a167c24e49418eda395a446c6230f1e10cc2948b5f15e233f402485511d5922263e287c71b96305a421c00511a519be06780df000918962ba8c448bb714f46df44f78da21fba279c6d30fd111062ed835e887f222412a43ef8eea222a1f1ce1d042209521cfced511b10c86119824109a6102218ac61303f10bde4168715031500be017804685b3085c1af425b94c6096c507428184c60dba12dc379146d051e0a3802b008d095e10f8ba91a0d08be1bd81dd870e281a0a2c69f0f710476367811c827f14e46a6411d9d5219cc59e40f78d1232d2056c1dd0022002c27b82a707de2c9c53e80ad08be0d2c07b895707c60c5412d8a870e66095c0a283c519461e2409f83070502047411782d906e6082435f824d14860c8417b8941157e2a4454e8a8b0f32299a1ccc1ad02710c863a782f795221c4454e411d94fa0a9c07b895700220fbc05683e304b6117c3998145050204fc183800b09ee2c9c18a811d06410a065448a4280df01bc73f411d947e29045248a43023a27d209fc011054e0fbc05680f707c6096c12b83c519461eec3c0845f12ae1ccc0a28a7d03120d2c1698c9d03f608bc1b7830501160a0409f819d189e2a9c15382d3045e082c16b86bf147227d44d289e5147904fe0058013027e042a140c7e10022002c00989af1d7a2a9c085819c84b70c6437c82d684af0fbc15380f707c60c544ab80ad08be29f4008800b09ee2c9c399814504ae08bc14082d284af095c12d4281860e28fc5208a491c6e290a12bc20b05a6110412b4145879e051212dca410502290a07bc0ad08be0624008800b054e0fbc1a58013140e0c5c07b82d705a6327437c8481045e1ccc0a28b4503c206744bb810a828b0a9c1f78011062e0b4c11781fb015a0b5c2408c9d0312002c009830512923924057819d028a042a12bc30706322ef208ec6cb150502b6008800b09ee0a9c1f78017137e18944a387dd02c602b416b86bd062e0c6417a811d087e1ce208ec0ad054e004400584f7002e251c0b1811d12a902b61f782a70022002c27b8017128e058c18a89bf078a29f4593834b05ee02b44e989cb062e03dc12d82d313ba275410587bd10420e7c74140ad87de0a9c0088399045e0b4c18b834b054e004400584f7002e18941cc822f041226fc1f782d31cd2251c0b183150dce1f7459381890856095c05380ad06d225741338a450696004c546439987de0a9c008800b09ee2c9c1cc844184160b4c18b8a3f043e27d21ccc2f70022002c27b89bf078a29f415383ef164e0e640ee8a41050210fe4ab8a0685032a24140439985ee004400584f70d7e0fbc15389bf078a29f4593834b01ee096c1e78398873f38cc48e4399942e0e6473f8a188733247450c8aff14421ef44108ce085ef004400584f7002e1b9c4df8a43079e286a167c67904421044421425785a608241798330845722ac5578ab512be2f8a0eec25b140e047612b86230312004400584f7054e0d2c00983e304ba1ebc08e831903ba27643a2868905ee19ac53a820188663a720eec2a70022002c27b83ef164e096c51f82a70696188c12e82090f5e0474167820104b6291208ec011001613dc153834b0c460974104822f04ae0fbc49a82d70f5e0f8c4ab825b04560774219866f175e1e2c08e838e83bb0e6421f834b054e188c12e8209045e1ebc1f1818907de004400584f70026136c3ca844107c20e7c045819b03ba042a220c0131c220504094443f854e004400584f7193a060c4464399854e0fbc16b87af04ba188c53e87e10312004400584f70732327427980170fba1ab45d08d7d0cde11044c943998022002c27b82a70696188c12e8209045e095c1f7893505ae1ebc1f189570312004c0cc819d02160e641f0839f01162ebc6be866f028a10fc0574399827e384212dc18907de0a9c008800b09ee004c18b82d3045e0e6412d83cf06ee26fc0858c9d0339096e12d8a1c92eb34bc419425b86960a9c1f78011001613dc0c48257062e0b4c117893512ea0e6416b825b01ee) (ReplayFast.packedGroup 6 0x96c5c74b1984b62dd2583c25b17850c6612d83189607096c5e34ad784b62b5a0dbc25b036d2b9612d8ba09573096c5a2408b84b6022a553c61b0de62e7a54fcab906ad24d61a887cf0fb6228e51788a3148d061e11781868e470dec50344838b22332218bc1dd1491061e3918187062e325450f4317830e1c8c18b8a2f0766287a18bc18703ba0c5c3ed8a20862f04c41a88187071607745538483030e1c8c54f8a1f077e26ec09883510716260412d807d1b9e1e5c40c88171946117c4818317054639245e18c810ba6307416482c502c633d40cc85a116050c5e12d807d08ba0d441d1831705a624d464e8163047e2b94581c9c91436285c50880e3141d2a7e0c38a9e890704c41a8818707161c8c0ee8483154f0f5451044838f2e2a7c40c8aa70aba327c2e683a30546287c1df89bb1302096c7248482954f287c1df89bb1302096c4d48ca31206003403c82a919160c5c16b41878e460de455381871603291c1de89e2954f375c523418784b61c8c1bc8aa503ba29243cb83450fb60f944ab80ad133a0e9c6e78ba102d2058c6a8807107422a9c0c38485091611fc75d8c9115c52a9e12d87970e460de455280ad03ba0d1452483e5133a1f6c1d381690742373c6a88ba100e2058c43e8c990ede1dc440b881915ca272c5238a3901c62c04581835b115a23cc6ca8aa714792c0e12d820b043e2b8c51f831919ea174a580c6ff0df228fc5078a42954f2a9c25a819d00721242572c1011c862aa429c85d095bb1bfc2134aa9820210942804427847e109c3244aa5988626f2391c72315522e440ee813106a21c8c1c58c010fea1c1c3fb8a9f07aa322c5524aa984b6077409883510e460e2c60087f50e0e1fdc3cb86ed153e2aa4517834f076216444dd4aa987aa2a963cb8c9f19fd2a7e0ee8a209533096c63a8015001a119c6a8472383ba1e5c1bc8a490f9e1c8c3fb87f51532332437686b313c6255c1d78a2e9533327c2c883e5152726f4547c3b1145d0e8612d8c99135200346a841dd83ba28741d08a8d950a2762544c4f9007213ea542c375148929d606580db1706271224cc58d0b3e2d820eec3a1093207744e449d386f6272a24cc3a106f634ca1d0c79b0742274c53c852914ea274c24c8a950f360e8453c879915221e5c541ce4b0d0a10cc5788c710aa22d8253ac9d30f2e0e843cc8a910f3629e450e84dd1d7e126454a85291c9636742198b5f15e2012427d84f90072105c6e1890916c2188c4aac55b0f29126612d895513a62a2c1a88ba70f360e8426e8ebf143a29143b6876b0ee219e424c8821141e1b2c6d780cb01b618d41d983bd138a248451789ef12fa257c1e780ad0fce32642b28b6100fa3a94484842509fd12664e9879b07421e643fe8797093122363b6877109f229d427d44999536137475f8a1d14f22a44294888d0b2a126427c4a7f8c421f747124a7d8a56133c3b687711c8613e453ac0cb081a2d22539c3b31b5d274e3cc83a1137f27844d7ca1906f229024aac3a10f321dac4df8a910c36274c5178955076629cc2b28a75152a19f44d78aaf12be1fb435f8b9e935f1dc45f3835713de082c4d74a7594e615944e98a2f12aa0ecc3cc89bf15220e843b8882118722594457835704162f52539c79b074213744df8ebf14f225de2948aa092ab1e6c4df8a79074213743cc87fd0f2e2a6c4aa85950a5222324aac9bf143a1e6c3cc8a91074218a43cb8a73152a25544bb8a8094e739446b2842314e31f443e98b6092ab17643cc89bf15221a0439e8799137e0e8426e879b0ffa1e5c4aa49d38f3226fc548861b0f360e8426e8ebf143a29e43b587710f2e0d143ca87d50fba1f7c54d8b6108462fbc2b285930b42122c54089c50c820efc06d867d06b22a54557895f104a1faa4dfc799137e29041d0879b13a628ea534c24d115620ec13d49bf8f2e1e643cd89bf0741274e2958b1e937f0de450c8a130cfe37e21d0c799074226fc4e94a6786f22842507c76d0ee2087c33c86cb15720d6a4e9ca0f07421e6c3cc87fd0ede1db43b88a41140e28ec51c80e314ce28fc10f867906b622b445586890a6610cc4e988f3156a33c451e8d950c6a149452386bf079a15943fc4a678e7a012a507c3a10f361e645078a41147614cc5268a42941f0e843cc89bf9a461e6c4df83a093bb2ba41ad49bf99820de450943a18f361e643fe876f0ee21e5c5488a7914da038c1d08a9b137e2a0429289dd13de085c1ad88ad115623cc55a83cd17f215942068a0f15163364531c76d14c5283e30d8a2d1ca210cc3408cea93bb29b41d08a9b0f322a441a88a0f14da0e8454d89bf15021494071876f0ee20d6c45688f313ba0f3251bc6790c6926fe1d08a9b137e28dc4f749bf81c61dc410b835b07422a6c50e879b14f21e64548879711562ad44df8977951629e45488977086614bc340825d179e36744848bd908422daa4dfc26b02621db43cb89bf152a298e36786791a0128de63185990b122d843e88ec6941f082c5d386fd1ae927762b28c628743038c50e8799152229141a8876f0ed61dc44ee83b3077e0ef451789c513de0f3c4be8c9916c2283c1d08327152a208451b8a811b2a23d447788af12be0d6c3f38ba70d7e344251bc25b00fa02b40f2859b033a066405d81631212001c60e43a1943a283c1e78c9912fa2d8403e80e30ede)) (q (ReplayFast.packedGroup 6 0x14dc27c41dd8f2e061c50e83db1cee1e745488a6d03ba2d3c72c88190e562d84211859316f617fc56b84f90f2626725bdca6d0b2614dc5bd4bc38ede1dc45e142cb80ee2f145de82cb030e0d4454d8a8b174e1f3c5f787cf030e1dc43cb879d152228741ed8b4f128239dc3958a9516c216645f18a6d01c60d6c4558ab514c6325a5f1c18718390b2e0c381dd153a2a6c3e78be314da0b2c2908bef94f22e245e3c3db14390b2e071818703ba2a743e782ca978716041df8c4680330054006801700312e8e0068242961f15e43f34a75895617b2211c429084628662338977802a005c20249418e4a2d3a446c72b169d01de0c381dd153a2a0403b80e30a4a22343b787710f9e1f6c54d8a2f0aea0ecc623488d8a4a038c0c38bc506a21dbc3b8888d174e0d6c45688f31b2a0f347478a9a911b149407181dd030e2a743b787710f2e0b2c54d85751b2a311c47a88ef077a22bc4af89ef06b6082c4a083bf0766209c4e28a2f152a0f540b28ca3111925060ee8187153a1dac3b88da90a3228bc4e283d51946373c3f389090d7e001c6c58ae514390b2e1658e8f17610b2e3fb8b0f16562f644f785910776271203bc187150229b403b82ca911b373c6da8909000e2dd218bc61f0f2901de0c38a6d099e295c53081dd153a2f141a8876d0ee21e5c294804d14ea2a6c18b8a9512ee2a2c5d38ba3152219d403b87db0fae1f644468a2f16c215942d083b308d237144e2825706ae032c0e886c5115a22ac41e8ab5166a05ec5e1863680ef07740c38a9d143a0f6c53684cf0a521e5c0268a75062e2a544bb8a8b0cea0d445d38a9b0eda1dc45a78a1917de2064390808d097a095c1ab85c916c21afc36b86d9115a22ac20b89ef107a2ad403b8637092216844e280db03a22cd4011806d1a3225025d1c4330e4a1a1476949778f2e133c294804d0d1e25dc50e83db193e22a450c87890fae2d8e62e8b6091530cbc25e8be8862f061c54d81dd153a0d443b6876b0e7a209c4548a8b174e1ed45078679062e032c06d863507660ef44e28921145e27bc4af83d503121f9c2b285010fb6373c20f8404915322a420e83bf07660ef427e89c5145e27bc08080f30312242253ac797099e14a402681dd030e2a741a887710f9e2f1c53a8a8b174e0d6c4558ab517462a545b18a910cea28744468b4f0b3e16343908b6097471db433c8ba30c690b2e0c38bc514f230841654bef877e0ecc1de89c5145e27bc0c4897d1932373c5b089091553168455442cb830e2a6c0ee8a9d14f228741ed879d15222a041658a950e4a1a145a7881b0f121e2c3ed87d70fb217445178b61037206fc62e84af01e22a2c5f7832712d2122c24789ef0196066477c857d13890b2e0c38a9b03ba2a741ed83510eda1dac3b8873d104e0b2c5458ba70f6a36bc50786790c6a0efc1d983bd019624844e28a2f13de257c3ed818904960d146e7887d0fce058c4ce89090aca3ba404542cb9152186c5ea868107660ef45cf8a2f13de0b2c4ab4c2183ba061c54e8bc5183b28743ce8a910f9e2d3c3958c0b8fee1c1c2c68b6097ff1bbc3fa4bfd84560d5a5f7c7250d0a1d7a5f1c7cf1bc52f6e20f8500979f0d1c75b48a989ba1dac3b8841d179e2a443ce8a791d7e14a44bb84fd0aca032c4544bcf8ed61dc4340861b17aa2e7c10586bf1b591b9652186e51abd2f2637a84af0ebd2f1e3cb84cf0a52013420e897709fa167c2c68b6117b218744c68a1d0c8e0d1c1a48d86978b061c5224bbd830e077454e404d8092013428b4a19967a206440b85cf0e52022a18bc76b0ee20c5a50ac81902d2058c2e84317904e36ba117c5511029061e1178bbd0a3a061c3b787711432038c66188ad11e628546178316942b2f1450a8bbc862f28640718bbd0a3a1dc40c3876f188e15945e2831716fa287a50ac541142928665e28a1914212f161bc8bbd0a3a0c5c0c3876f0ee22f140718cc3188e22b42b288f30a8228f46178b7d148d2f161bc8a1914712ef65e289c9178a07746a6867114320c5c0c3876d0ee22ef45088a171986087c4558ab50d3218d45da86bf0d962f1a5e2c1dd1a9a19c450c8317030e1db43b883791472272c66188ab156a2ef451f821f0c6a1a2434c86bf176a2f245878a46943308bc29e8a19139629f61bc89c89433286453e4bb59456290a53ec1dd1a9a29f434c8a1a94fb1e5c1bc8e29148528665da8a1903ba353433881870ee22ef45e28bc906f2285c10f86cb06ae29f42b2883897931dc451f8a410d96095a5e2cbbd03ba35343388317030e1db43b88bc5142e087c1ab88ab156a18d435f8bc7961e287a5e2cbb5177a0c5c0c3877106f226bc51f8a471746095a5e1c02302b22f6c4a04bbd8f2e2fea5d0c59f199128665de8379174228625deca3b0f3a29025dac1dd0d1235325d7ceaf0bdd2e8e35f8b0e909f093c42743a987521c941b4866897431e745094b918f9e2c42277c78f09de191a5c7c6bf0da63a5c67a4b879c7e14425c1c37914910c5e0ee8bff062d096e2678976815b096c0564ac584b62b1245cc25b11712c9e12d8b268313096c0c441b384b606ca1a7c25b069d2dde12d8bc496eb096c7244b6384b62d8a5a4c25b16ed0c6e12d831a801b096c006401584b600524d4c25b13512d1612d8c1c9293096c4a4401784b6005a5a1c25b18dd2cf612d8c64963f) (ReplayFast.packedGroup 6 0x42a6c6cae506522b8a236c5251a86000c08b85b5166611b420a4d8b80a204f2603c0e30efa25ec0288411027a301c5fc4d87999e389a6c0ce9908292d665ac84629ae316447264d6d98ea16a242dcab31a5a2aac3ea820f06b615942b983330eee1dec4bd87f9074a236435f828b0e1a216a1d0c7d51a6602b43d2834519320e9c0b483a09abf103c2754d5b8b72385a6a4c61d0c8534ce2d28c698e021fe2107caab18d1007e00f80e3043e014c1078d4299430ce46504d2392f60d5a68dc7c70b62201a200c40107fa292c5fc89a69a0b1a4c3248643084235b2642c78b0fbe1f746424321883a0c845ea4c37883a30dc190c32109f9340e07d8b228a17142c4668430830f18740c34cfd95b62b345ae4ced89a2381232ec8010cb921de0ae887719c52dce075841116e633b2678c0eb082233b457484ea9943035c6504ced81d6373208ec7110239248e36586790fce248c7274cdf97f628fa66dc9e114812aa64c6834d120106260c487930f1613442698409074a2aa4154800c837b0e940de83aa99b3121c3814ccb8d262e7a5e2cbc5140d33162c883bb137932e6210864898df1c446374cb78fea16443724caf9012201c3e38e16837b06f40b94ac3869a2b0a656c34d02ce3b2c00a4b598faa352c2c885a500f208fc5ac800c87c719e43678ea907c532862648c4699371f245174c818442320264ac23304822422648c0970bed00662c6801899171a345a44c87881a18343204c85884613fa421c84308610276335866503f60c0204cc09901393206208863698ff1aa46684c7d844a0d7a63cc373148931de28f8a6c98df2afc57f86570ee6222a1f7c3ef0a11319620e869708a1314e34e8c5298c703ec4844a9f8eee1dcc54f4c61948e278c5808db298b323cc4b84c53897a114a5d0c58d1741313e0d685089897157c26d444188820ce4729430d8afa1aea04ac30d012930ce30786751b4930a620e868f089530966e28b609597288c5498aca813b02742fa4c218faa080e1a2820284a720b44438252983b026c54d4bc38b022f0a5d2c0e91c361ddc5d24c058de60c6416d4bef95562acc61442f985f23b4204ac09504fd080e1018bee8a1b0104022850c84070dbc10183a497df0dbc1d282f904c52f8e2bb80e918ed110676a8440978f16d4705444188820d5a5e2c37d1489235e12488d710052c2e3de8b0a978703a43de85190efa326a5dec7af04be0f841b74bb195d20d7a3cec6230f392e26016803b089d2e1607a81051aa12dee6428a9c8dab1b5440c44b596561fd43fb86e913be12d41dd89ba901f003400b880e887f010c21f43a188ce0e825a7c6eb0c8d25064ce89b48ee312f463f404d9282013450e46d58b9e022a034c6d500d20b0a026c9410ee20134598c37713692b5e1978768950b30cc3f44a51876628ba514c429141f08fc323499d86ee28720ecc1e703b2022a4a0c77107120134489c37913451b9e4f786f90dce2d82451c6f10dc62d82446c4a11389204637f86eb16c114b62968b84901f005448947b78d1a35323b8c771140d1e7612e866a8f2f36dc3f44771948a01341be89a48edb03cc75a476b8dda2d822ffc3511145130653783b3145112d62c885a519fd12ce5428a1c894316442d28b60830f1ba4323404d978a01340c3849186ea2872165c7d7131900662cf801883bb0f941a2836e81870e9c0dd836e80ef133c29487b680eb0d24738404d830e27645e28077059601345de80c3030e0d445458ba7178e061c4cc85650f2e39dc03a8a790b862e2440d87db0fae28bc5b083b30b2611fc53680e31762283c28e84a11529030e5e28bbd01860f6c0c38a1c818701dc5de8bc50f2e39dc02682cb030e0d445458ba700ea29e42e18b890fae2d8429781dc80eb1e5c73b81870f3a2a4450e807501b627140f280c316c2038c5bd40c38fae223203aca1d0f3a2a444cc87971cee1db43b88a0f06b62a54455872512822ad440d87d70b8e2d8458184b301e21d943388a50809b2f1403b8bbd0596061c3b78771009a038c4cc80750fb61f5c3ec8a2f16c20ecc061881107ba2c6456b84b50c0e18242b2851d188d030e1658bc500ee2ef402680e300ea1f6c51788ed155e257c1d987d7030e1f645b0878b0f1226643b580c315221e7450e8a790b86206c2978b3103ba04942b2847f18ba1fb43048a950ba61b4c26082fd193a27ba0eec4ad0c01030e1658bc500ee2ef402680e300ea1f6c51783b30fae061c3ec8b6113321dbc3b880c30b86206c3988ad703ba159423f8c470a3a18220eec9990b86206c3988ad71ae1030e1658bc500ee2ef402680e300ea1f6c51788ed115a23cc1d987d7030e1f645b0878906a21dbc53c85211b322ccc50e8bc30aca10344e281e50d0212b46a486450c0e1bfc24785c7101e35f41218009006e301203ac187178e061c4cc804d01c618a43b787710f2e2e2473b8819102e29e42e3879d0a422a445e18e590e4a1cac4e2808b152a2d842cd808d00ea12d4234841909221afc37f89ef077a085c5ef830f115a22ac479889f17f20b0c0118d1b00d501360c3813106a21e5c53681dd14f23afc293804d0fae1f645b084230b263822026c5270b862cc40268b8907b60f7c1ea83dd024e2b5c0618cb71b8e26342c9834e83bb061c5368797143a0f6c73b81dd0f161f5c5b084230b26))) (q (q (ReplayFast.packedGroup 6 0x320c20888250ace15cc2b283c501c626145188a3507221f544c9885b0d7e223c4a1896b0c6608744558ab5116e2974187888707c508761ad877712f632c438688d8836728e45e28a3d104a012c2bb89bd0ace15cc2b280210fc2269429280e3130a28c451a835103ea288c13a87c9066a0ebc1e383c903920d6c4f188a5115a1bf457f886d0366333c09c823f0462385c41a89011b6227520faca2d078a1f544c986fb199205a41d38345140d012e0108bc51472291410e8b1d178a26940718a3d17c222b44798d991476149427287790986034427588a51162083c4b5890d10d224ac4128a450e7a0f144c28a3506a2333c1418bf9147e26f41e18a231a760f24503883710a220d446988c910e2218465281170276014420a8d43085e012c48281f50cba290210eca45163a28e44d280e3147a1494107890d10d220945228ccf050628fc10e89bd03a217c42da82ad99ba28ea141c0e30a4a083c4348ccf12d6250c486888f104a26145188a350cf2320c208840f0c660ab447a88f1115e2ad41ad8d2f0ef625ec51b828311b10ab6522852501c626145188a351a5a30ac2728d99115a22ac2618a3b156a1e8c2998a5d18b60734428421d9472269452280e3041e25ac43483c50fc2261451a82ad14460cd41d78d3b07920d6c4f18835115a1bf443088f309d603446cc840d022e04e40e48275043a120a156c9a501c60d443ea8dcf078623d4457835b0666281c1d283a7074205a4156848319920ade37d87f8855b261c37482b7055a341401d8aa287871f5413584eb081a0adc24187f90df633240b483a706630d141c542b78dd2087630e8de08043008410e8097948a2c74521820b043e28fc5c5868d16ae192432187b9088637fa02bc5250bee04f404b8d550956015c42388e6843b2f1451e8021134a28e439e8825148a0cc415b88250a4a038c4c28a31146a2fbc434896b12ea23d44578cc30eee0cdc5d58a07100a16e41bd8715139608746c34331948a28f4412873d178a008451c83c3056f15942bb89bd01562c720d9c9870ff21f4c3e88cc900fa303c5f882f1056e004c005810b033a06cc0cd40ab84161f84135821f042e28fc4f18d4b0dfa28b42ea87d5199209d46078bf105e202ac19843c3978a269451e8b1d104a082c3f0852501c6261451a821f042e28fc4f186fd19ea2904388880d09d60f0c2068391030e2e6454984838b4a120a406c7110cee209447588f5157e2bfc4208bbf19c2202466787730b7221621e1c2170a4a038c4c28a3109ca03446cc84c30eea3b5451d8805116a25c45fc83c2804328e45e289a5147a14940718a31146a29140108825109a2f8445288ad11622bfc43688f31a5a31ec2b285e90aee177c09c8c0714461f2419a8bad072a203435481a7016621da63dcbc5134a21345f088ad11e6290c5e0c0e31b32380451d484d909a1f543e987d115261b947558cc8909b290c3fb8b3b0fea278c66286e480432f144d28a3d147229140108be1114a22b44588aff109a290c58e886d0a4a038c4c28a31199e2f042b28573180e288c3e48335175a201c40282e918fd301e3ea87f69783038c292886d199e23cc6968985146a13940688d9909861df43ba8a3b100e20142dc8bf91782288c1ca8bad02ba0ba4438885097831f545e04bf98f4607442998c5a9783322c3fa8a3f0d7e095c6608a40909b291458e8a3d178a26940718a4517c222b44528aff11e625d42bb85730aca149469688ab156a227c4368985146228d46678bf90ee61dd43e487c51446338c4c9884d0d7e342c51b8a3f0dfa278c67c82c2804329140108b1d8e46272a4bac5251b3228ec3d18c068bc3272c15fc723148900865e289a5147a28e4522852501c600845218699197e28ec2da82bf06b622944568aff11e62db46cc87bb1d1d0afe19a8bab144625ac3ea8e8f041d00865e289a5147a28e4522852501c626145188a35163a1e944ba83bb075e26f451182bf06b6229445688ab15fe21b44798ab5199e34b460385650ae6264c35f8bf90eea2f0401081cd0bc232ba5fcc8051ab6201a5e0c7730eea1f1451b8bc117f1301e2728d9909861dd451d880719c214cc2d68c7b14810afe51c8b1d068a1f5418782b9178a269451e8a450f4a149407183510ef6301c44d891f041e15944c986bf146e28fc51686fb199205a441f83a707560f8414582b1057e002c031810b0335301e3bb896b175620145b68ce10b5a1c246638a3a963b09ac5e28ae586a20e2a4bac73d178a269451e8a450a4a038c4c28a3112ea288c3e4833506b622944568aff10da23cc69e8cf319ee20146678d2d1c2e290451d857309d6103c0258a3e92eb29143d2852501c628d41c887d5068a2b941ad88a5115a22ac57f886d11e62ad46678d2d116e139427584c30eea1e54402880719c21c5438685b9148235cc30d840f147d22de4f187e1146228d42b285770ae6352c1e18a3f116e19e44ba4ae5868a1f5452287a513c614940718987180e2b944de81d10aee2c7410788691ab9301e3ea839113c61f844c389851462023458e81c903a226f41e18d33015a01cc45a8d7112f632b400d8d50963b1f541c889e30fc214944c28a31163a15942bb8d4b078628fc60388b4963b0ce419b87770a4a038c1078b1d10d224344b585b10b7204f42fb880500a212946ab4d8f8172) (ReplayFast.packedGroup 6 0x15946cc48b7818e312a45ac00d002e35423b7c4c50edd0c8e187832290ef208c43b48718a5221c2099c03f0265229e28f8be28f5f147c3d740ab9af202aa3b7c76f1add2206026888080df19cc03743238cea0c8a43bc3bf161521c63d68a8290c31e646374133811e04ca42dc3bf178521561df8ba4908f100c6c14229800e08a2406c82313811ebe3cd8bc68e6b0ecc39a479d90423a4a38cc53f17951c5e02f8c528dbf19f455346b990462c4a357c61f11b501260248eac843b1ec410e40198b2a006234fc345177907763d581dc8d371ebc3ce465d8ef213a2319c7af1521035e06b833986720d62318c049024a022a317c6f7141517de35786268bc31c0467f45d58a82238471c44ab8d7e2eda13ec27d1a7111ee566835e88db32b43ee8014884f2d9c21543ff885a2fca1f1c3ff080619521e1c56d0fd50e8638886731d210e7e36983538e2236e2191c21b0d9e01ba173c60f0cea3402170c23317290ade51389c4850b010442a428381c2362a114c23f1809087626b81230a29085614582bc83eb32742468c93035b0bf456441918b4a0ada099c01d1091015e3fb87d51305012e20183fd0c72294a014c2fd0e75007e5e289a5146a28c44c28a3d130e28e40718525003e291c4118575188a2a9458085ff077a00a4105835300960f140998a43148a064451f821f042a089c4e589ed0646015c35f82d505b624b403c87df02d226241d340578aea1ef441185251b221f9c35c862f081e25644af8869121a25344778057035a131c26481d3105a001442888df05de0b9c3554191815a1a3437986430f121e4430e83a71b9e05a44808427199104ce5e289a5147a28e400f802900960f142928a47104615d4622820b0bfe2a943de8351148a07d44e58191147e1b2c0998a3b0d3e32fa0c8ca39130e28f44d2869503221afc32187891b9e34120fac575104626145188a3506a2087c51f81910d861b440fa88ef1d260ab20fac52501c608720c8c7bd104604cc156404b8a4a291c4118575188a0d4c1058aa50bfe2c0405683bd01c626145188a3506a207d45218a450506272c4f68323009628fc10a822703221afc36282d505b624b403c8549120202c411441918aea1ef44118525130a28c451a81331b221f9c35c8a3b0c5e103c4ac895f10d224344b587a3129a23bc02b8805100e14cc26184c70992074c0e685ad0a220014416843311be214438b8a4080970c8c34d80ad130e1bcc647864305aa0b6c571804b0f1e1e44151892d00f2022c0e081c50736263c202819101910a0e10585ff16022a944c3821f147e1a3437986430f12363450341f5841615d43de88230a4a038c52281f50d7e1b0c36882830d96272c51f8695171e1924520840d19c231642754283948a082c29280e3130a28c451a821f147e33d4520880d043b34b4068839e83eb15d43de88230a4a1f9c35c895f12d623bc4ba409781c614942ba820f121a074c64888a680971a6c11a864306461e243c8861d1dda3322014c5e1178a26940718a3d0a4a291c2ba820f12d6243444788690f7a208c4f28a45188a0ecc4c28a31146a333c0148097035a012c51f86c50dae02ac17082eb049209dc13c85b100a218c446c84eb12f62772055c83719a2239c53a404b934a038c292820f12d6012c05541ad904616e40d18e3a80970bbc02540ab934a038c292820f10d2333c4c28a35127d025e52387bd147a208c4c28a31178a269436186d10d960a1451f804b9b620ab2014c0e30a4a15d41078869199e25ac52287bd1046279462283bd130a28c451a8805100e2db438486a50b5a16c42dc8a3b0f46012c01486d719a214cc38c8c67148100a635280e3041e223c36f847308f613ac47a88af06b60cdc19c802912f620b441a893315ce1c6433d402980a200a2025c6d11c2d007e025801f012d00861758656803f012c0108bc5147a29140d68a23140e20941e383c913a6288c19a8a39134a14940718985146a02ac4de8a931596074461f88ad11e6007a055c21f147e082c10b89e30dfa1cf405584830c3a06ce3498642835b0f140d68b1d0faa082c4c3821f042e28fc4f186fd1a961a4c6828649069a10646b641ad8faa28f4412873d078a373c58e8987043e085c0558a3f13c6120c0568b58816f1c04664404b8bc2012c52180210fc22f1451e8a39134a14940718985146228d40d689bd016e288c3e48335078e0f241ad88a5115a21b44798911199e34b452288371192239c5e085650ae606cc2f48139027a01447008a3b098a2ccc0898d808367269451c8525199e290c13a81c9095638042fa85b5147506b652180e30aee29144268e0117c228ec45681a991e6366205bc7d5009632dc603404b948a2c745e289a5147228f40d98be11156220c55a883b115a2444479886d104a012c2bb89bd0ace15cc2b280210fc214940718985146228d466780b7144609d419a83c70792072441b8851106a30fc09c88c910c20144236867914b902de5e289a501c628f4292886d199e23cc4128985146228d44c981f50d7e28fc33c8a37190634bc108877b0ef210443198d7311b220c40d481ad016d06ce5228b1d147228f402585670ae600845e289a50a4a038c51a81b3147e19e464184df043a288c3e48335078e0f241ad88a5115a253443688f30c22333c6b9421d978a269451e85250cf2)) (q (ReplayFast.packedGroup 6 0x323a4abc373140d21de1a08b6890eb02ec1d347ef8c3e2b4a345c1d110ed19b6188830b1629189636983c10fdd175625e876689eb1f743ca41ab87920e540d5880688ef39043f7857911b10f1e38589ec873b0cd411283af06ad0e3e55c887281472dd415180a286c71b645ae896512be22bc4908b6d06ad0be61d989f0857f0d141f283a683bb262c17c81dc855f0d443ed879f102e1d5c19886bf0e4a2904394872110321cf44d289cb130e0e9c1d2855d037e1b94664850f0de212dc2458a3f194a2c041588d070026249c50388af04060d7c5f081290196390c51c42878a4a189200fc04d18021f3c00f422b855e0e92100c0130c4608020aec0e301b628e42d189bc81df14f458e806117f502ce1b189f501de28fc1158a43006e082c15f8245048e39bc143838f1506291c0f782b91396032c4c28a35146205dc07c80ad134a288c2ff8c51114a2abc4588aff12be05744118c4d1cbe245c23b80b282bb28f42ea8a44816701343de833505d234f42b4883308b2237c43a8897053a20dc1cb805303a605740598aee85d30f1c1c982e910090e3e5e28ac5020d0a1e1158a43073a2912077c2bf0456290c5228c8b196e0d8c4fa80cb04160d7c557895f0456290c5228c8b148e32dc14380ef071e14f42ea847d192228f42b28a49104631321c7c41d0f1e13446de8c5d0dc63322077c41d050e08ac521836313ea00dc065820b130e03bc29f8b23120231745cf81fd0d7e1bbc3718a471992134455085650cda1cd451142878456290c3468a44845708ac143869314890a1e1158287045a07fc0fe861f00262e7c35f838f195e0d8c4fa80cb0416291c65b835f155e257c522847d027e1e2c2688bb7122e29245118957037a03e41c5438f84560a1c30f8b9f0d7e0d8c4fa80cb041615946578a47196e0d7c557895f0fde04fc5224287871e278c115836313ea00dc065820b0486240414380bf01e626f41dd835f115e291429e847d0d1613d21c7c22b06c600dc11a8231120203bc1c7838b0a7a1e945fd422b857e08aa27aca470b2a13d45b88a48845728fc1b189f5006e032c1058245048e39bc662835f150622ac55a89cb0cf20d8c4fa820b01f202b41c78ac5148e08ac7418d12998b0d8c4fa8037150602b456285fe95073314522468b81960d8c4fa820b06be2abc4af8037050e08d4116813f13c6240436980bf017a03cc48b8bb70fd21fbc4de8a231492343c3dd857d15061e543458a3c995f32bc3fb87f50e0e16343748cc8958b168c58887fb0fa62b12115ca470bfe1b2c09f822a998b041c65fc37d140d04fe74f8821027d32f605d80bd173113d62d184f5137932e63d28a06996f0d8c4fa8037154a2c040798231120132be3e887d31992167c37d87fa97830d7449089e18ef628da497c45d08ca1c0a444c52b1c11178e1878bc089eb28f45e289a503a22454412856515f228ec3d184f50aca24bc48a8a3d104a074465b85e3195e17ca2f1ca3b12e624bc51e8825146a28c42f184a513c233745208a3f1112222a65bc7a309ea15944978915147a20942f88caf8b5a375421684331482305c66f4cad9c8238b2652ca3f13c6086c4e54c9f848208cc20443ed97aa08cc120840685031eac04483ed036a0a02649c21f04fd2eae3d587db1756262a648c7fd0f6d31fe3758d488d171ff409f85390d161a543134c7b993e3a223b5c7010ed5302e7638c0a94a7108c5294c6f98722b344764c679db6302a631c48b0e092d064bd8b4098b71f3c6b24b4186b2033c109419b89862d02050c19b0142065a62cce210c69306626a85c90a2929363f38773146d1a0e251874c8a1f022c58f8e8486d31a0c5268c190e4a143c1b4881a98a7037473947318f56022c59e8731102d2f8e3d583e517c515ce2b98d5e98970cd45024c4580be113a5cac7c3172930fe2e688188d071a0c1d44c19949a1a0c39286690cce143c65e4c0f8de21a3c3af4c05866a311a5f1c34517c52fe62b28b7c97e71bd42d28b6497c7205c3fb8c9f17b71c1c3fa86ad17852f2e35b82fd0ba52f0e2338bc2840f004c10387950ab2136a5e3c4c709c92f0e00a88b4978319e410d8278841b08341278ccc977b15dc0bd46f9837e15742e844b7896e0ca437c439983460e62408c81113dd2c5e2ae8b169757315c40b47c18d6e0cb227bc57f09ed0f0e3e083c2974b0cec1498bac97331f747654b95866a37d447649df815a277a111c22306bd084e418897b04262f7a553c419154d2e3e34e876696db1dec31c4af98a462be25b3c42d08992d6627f861f0ed921c64388a9085c30b8464a8cb912112d5e2518d52963b14f434980a894332a2427c841714310246048817c81531074228844b0152011c016802b1b7d2c4e40680db08f52c2e3de886e95c71f240a985b91756399a345c7a10d161ee2478c78b0fa21f4c4784acb81b62b2660c835e954f1bc43244aa3820a03d44844a938dba1b2446f4a838fba263253ac34519323bbc5b04a538de21902513c7df0f2927b630a865493ab013400f49c1938213ea4e9c10103391be637c8768938313e454480f30809152e2a584cb0a0d263e30e8ef2930703bc631497596a2340c6df497181f62f6a496c61b0cfa3024320869b120b00ec20248f1884613e2473c6d30fdd18ce3d286328cb30114021865891c3069c059828491b7) (q (ReplayFast.packedGroup 6 0x199c4bb466b8cd625da332c66512ed1cce32587328e4b1c944bb46618cc225da39cc64b0e71189e32586268c4318844bb461b8c3625da21ac64b08691cee325873a84cb192c13246a18c961a8233ec67d12ed1ece32587b290870f543ed884295832b6455b8ea895231b8c3af499987f20c7c1c649818ada2f1a008c23d0c3a2d3a007c0df1b99001e0088007001e24044c083791331088e1de8222817702ec2444363844a0d8a542c6d9107230d456f4a838fb6205c40c8a8318ae0e941d1834d162d2a0e009834b162e0e9a526c3c51ddd13ce3e184f294930c0c39d4a4187b6206251ec791131200e45074a25879e0d141d24a15894e0c443aa496392c6249452649f191e630b24f6c57516b5275619a83b306ad274e5748c5081ff0ef407f49af877e2c4a36ac7a916321b524c7ce2b06bd028e5ba80a30546060416b4987866a0e5a111ccad1682037c1114977935e2a4207dc0cb01f60d7c5918aaf0c82257c7624975883a14fc4ba414d889e053422549358d1e2e7a1a1c343144923263698a5891330c3c10c484d805a02ba279c3b709e5210e3d48816902715dc60d42f1858a0bc415843a991de0ea23a2c3c915c51bc61ca8aeb0fd117ae03c89d2885328b42148bd70019179607c819c8bb71b8c378800c86631a4c2ed4175917235a20aec6cf0cf20c3c4d2804d05722614518815d1a022474493892115fe22bc44989451cc22f9c2f18219144605d43bb8337105a221c19885e5148e209c63045e59492281c3ea8be286631b3c33c88250646349465841758d9e19e40ae8d01124e085c4d288af17ce288c15c85e510860d6a0aec5d90d9e19e44d2821705721dec52285e50662229448e881306b618ec4ea80cb02ba10340ba45e5948e2c044138bfc866323dc3078a410c261de430686cf0cf20c3c4d2804d130a28c465c8331115620ec44185e30432093434487450cd61c24219874f0ea228ec2f585e50a110cc63bd89a5042e2f9c198835a908705746034813934a085c4528adb06b6291c0ae8b7c8a131424283811310851fbe0e88aca8ee3168420b8e788673033c19c47318fbe3322389c01f1489142e089850a891315746094035806a122421546e5809a0cd43e4894c8d1b085c187835d165a0b0a32dc57d104e18922b1ccd718ce1f4424c41538f920e545d6815302ae2d52095c0b90255143e625835689071e4c5e1447d883e105c4bb44678d5a0fba05bc0b713c5110e209829f113223221f7c467002e003400a8405081213e21b4c6db058611d431d43298f3623dc57f83ee86332ff454f877b15090afe38982510cb50a0634982810f1e18745d0847c850310745cf8b510dd202cc5d0850082db1bfc3758cc88293085c13c401f93161c8c4e58a4302da0df44d281491472007c2b18a3c829305240b6c3510e46290c1c585450d3227b207fc82319f902de37680b6814f1a3c5a4401f94861a644f680a70a662aac5598a3b0262176426e837313ea385400f8a46814f03fc52088f9140e13742ec87a114860dcc4fa89d50e4a3a8451182bf1ab222b447980a70f9e0da45238e151475029e52184dd06e627d44ea872501c601343d089ed0a3a261c72388150e6216b40b68a3b098a141c5998771097a10b420680a7089d05b63d08368823f120c3fb40ff9316290c07f821f147e27c43c8820b042e278c346898f0fde1bcc325826b13da261c2a0853d0a8a3414221841913aa2b943b48cc906520c6459e8281023e17340b681c681ff09ac07f433182ba0abe6038a2281ff0d444f680ff1486261c29e85450a8214cc51c89d5134a28f451d80e30f3e285442685ff154a0abc49a8a470662143c70a8085065201cc25e86e50ba231ec4098766942b28e44d280e3147628f44ea8be1115a23cc70a8d9917f2291a4f8c20b042e2b4c4f1450f963e143c40c81bf074d27b66f78a0693a3013430786751582341a07fc0ff1317255c4fa45f7814e021c25e8e7c8753243c57c40ff948603fc2fb83a913a917de5218563997237c21d4ccb91c510afe42685fe81ff290c34c8b7114861a6407f80cb0a3a14f42a285410a66269451d895713ea042c08489d5002602fc05e80bb0ac616b41d488f5115e281c00f8a4711da288c3ed82be803f27544d28a39109a007c5f18d5914450ea64fa89d5147201342628a3d148638541e68a470aca334c6f48b6518b6301c4f18a07171617dc51183a9073a10b445288f71c15158e4ea879f1472131451e8a431b0a1b9470a83cd148e159400f8bf30ac63322372c79f11ea22bc3728a2311da35644268a468dcb1f6c4e88818855f213458040ff81fe28f401c802b1486150434c8dc881ff255c5e280ff148e27d42ec82af0202262c4ea86e50b222df2157c2af0211262e080801f0fe903fe07f8a39055f281c0a4ca430f4a38a207fc9570e46176426e89f513aa1ff452180cb055e1a644f18575007200dc4e5821701fe28fc4c786490c8a1edc35f86f10f12052439a800d02120e2c5118169057d03fe2ec84dd13ea27543cf80cb055e278c00580ff14461f6c503898b06fa0f940848a1517550abe5038a43006e00e43468a3f12ae27d426e85d901960dec4e5821f131628ec262851f185e23d44578c5114460df44fa80cb02120d7c15789d593aa2922157c987126a0f941578d8c93173804521468d8d1a) (ReplayFast.packedGroup 6 0x1f4437d8015001a005c48086fd06a2090c1c38bd883671f4c3e887891a0a06cc37d8015002e00342028954836734143c481b29a0b1f4c3c48bd914e210643234c7986e231e2478c23301ea116a3f8c7d10fa6108c3c487f111e21a4c5388d038b3e1fea478c7d30d262f623f8c6410fe223c429e8d02820f05dc0834d038fa62f625d1c017174533f625d844c92ab1a4c32245618ab225522afc55f0ac21e5267cc73d0e2533de25d81eb0c1133d6219852f089533ae25c85370b7a10cc59e847d089533a62a8855909f10c86340853707da1074569832108a2112c11b824101fa3b22671c6810c362e7a644c4331755303e2cc87fa803300645d2c5950fed2e56300860b037207ac5bec08b16061c9c3b34b758a8607a43054b0b876a2e92542c2171509258e36589628de31f0c3784363877a0d8a174c7c905d106ae3e481aa94e71f0c5394b07877e3222129c04304a5294e22e8a5292e301345ca416587aa05922f2c1df0bc90afe33b82be929312bc607474190422c2a00cc5370031176629f89708a8f17642a341ed8bb207b22d5c5d90b5516a62ec85a88b4f17642d3449b8bb2126a24fc5d9093d17462ec85d08c1318243a046038c061d02303c6070e81181630287408c0318043a0460b8c161d020f5c1eb0e81075e0eb874083b7076c3a045bd8b7a1d022c5c58b0e8116262c487408b0f161c3a041e983d21d02293c5270e8114be29787408a87150c3a044bf897e1d0225dc4bb0e8112e625c87408bfb17f43a045fb8bf61d022e2c5c50e81171e2e387408b8317043a045bf8b7e1d022e1c5c30e81164e2c987408b37166c3a045998b321d02256c4ad0e81165e2cb874083c7078c3a0459d8b3a1d022fcc5f90e8114ee29d87408b2b16543a045318a621d0229cc5390e8107960f287408a6f14dc3a04843811202144a446f9960e07945ba8b7d0fb63a1c3c381e1186e1ca442186f899bf122c6f24bd38e3e2f4a666c6e9173d298637d8aea80331e2c3e887d3003128d63d684330cd528365308a3506f228322a0c5410e81331e1de8bb2998b1a3c65a8b9e884b10941234cc186660cd43ca87df145d32f63328b550d5a2d3a0c4c0ad0312270265bc9450e990e661cc8e80996b107429f8b22978b0e245e243ff8f6202e405e836f07fe145a64fc257137d321e3658679043e0c6261fccbd179631fa075ccb31daa03ac6914c3581c613145998c870dc920e661a88388dab3a1c36a4a838fb230fa0dbc7ad0866383a050c0a1036e065a0b2c165193e2a0a657c68f16a132b612e8208994b1a5c5f54b5f96062d7a64fcb75160d3246242847f08a932260748581188d31f630f840a98f7186c3ca4c6787662ab241cc83906b90fb61f680f5064131863928814950314a456247418e822a0261fcb19187e022a62dc42d0ca9006600c8a18974b2e940a94c518c4618cc1a38794988b0cd41d88356824f049c0dac1c1036a0fe261bcab9074d309e1dd8c7c98432c6440c4149861e05222a2c54516d9306e1d8835c982710646f04c09806e041a5fec387148520361df880c837b004c15380ad03791a2e2da868a97f318cc1b74bf3899e1eb43ca4a3d975a286a003c00714791b5600386d48147001c05140fb800e03ea4bac00712e92f960038c9e871f001c1c7447d800e11f2482c007120922d600388b49383001c4e0492d800e24b20c4c00703110c86003832097c7001c61b41d9800e07625c2c00717092f560038e8a96bf001c5af4b75800e2dd25e8c0071b852f2e0038dde8637001c18d4bc7800e354245fc007117d26260038988968b001c5a24405800e1012205c007081511860038460969b001c5a64463800e118a204c0070811116e003845a9293001c4a44b43800e2d0a58cc00716312c1e0038b069607001c58141b7800e06da55cc00715712c8e0038b228117001c04542f385e609825ddca1b14862eb61bc8a9482a70ed40a94a058c3619fc322495387760b62212c42512a5277e50289df137501060208bba807b281c4dd803d143506962dc81a50be12eae2948510972f036c6f34b8b8d3a12f46224b87970e145a111c7bd04452df639483dd10352dde2c080e9077e29241ae88ad155e23cc4af8c2d0fd929263bb877d184d192e3258a488053192c01445f78c9617da4bbc64b1795077632581dc840308044bb43ed87da25da5b8cbd112ed24b6496897696db32244bb4321864225da5b5c64b1841080e3258202813b02744bb469f8d3e25da34dc69b12ed03de07b89768dbf1b7c4bb4a878c962a1a53fca7f12ed2da65cb897695ef2bdc4bb4b659cb225da5afcb7712ed2d6e65a897696ab33ac4bb4b4f96d625da5a0ce1112ed2cf67258976965b30244bb4b1f9c8e25da58bcd0912ed2c4e6d1897695df36744bb4aeb9a2225da574cd7512ed2b9667a897695c735fc4bb4adf9afa25da519ca3312ed2b6e674897695b333044bb4ad397aa25da565cbe512ed2b165af897684bf097c4bb425984b225da331c66312ed097612e8976886710cc4bb47278e4e25da395c72b12ed1c7e38f89768cbf197c4bb472d8e5a25da311c62312ed19fe33f89768f4f1e9c4bb47ad8f5a25da3d0c7a112ed1a1e34389768d131a244bb46818d0225da342c68512ed099e325826684c7192c13145d38c96174a134c64b04d119a633489768ccf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24da0efca7115ea1c0c3598a251439025629185b50d9e089402683af066a0e7450e88a5115a22ac54688b115fe244441d8ab50cf20ba40d585e30422025421f409f962229146b685a30a5a03e42f281df0ee217641bb8081013e065c0978b8085b3158c54a8b91153a1c4400c8d970b46124451783af066a1f245608a8b036610740c8825b085229e40658db112e6287445782d91519124600c8b910ac6365c54a8a9d0b461f5457a849113b20c3c08e8a8b083a06445ec825b085213444be87b31b8e1db2588cd6d0b462c443c587d10fa6376e29e8a189baf35b42d18dd70a7a27cc4fa810313ee1fda4f9c379070627ca6ebcd6d0b4627fc0818dd709fe105c53887f69baf1e2c3fb40318062042a699c37914d910a62d18429145a2f5c27f8d33002e10226eaca8d1439373e6968ab084571f741a5822a836f133c0db8ced1a2d373620f810509f9372e2ae81bf0ba1361e6af86050c16171c6c34d438b2a350c6c04d178f5a345a076c61b15a62e7c10586bf01d933ae29b8cea9b931cac40f4dc78c3e0d2c3ca4cd9974a1fec3c587d119b213e20f3c1e7065e02ba6e2c1b30fed31ee0d98c7a9a2f133c2948d169b8707942cb8d80868f319c6584253868e0c5a007c6cb001d07c619c8253066e07c26ddc41d099e096c27e8565019631ba6c2cd850a01097612e86230d0a28d26dcc3e5040536ce30f8c6089eb18cc27a4d1788662b1468b8af089eb188427a4daf8c3619945aa809d0d5a2b9268bc1c3093d003e7308679123e28dc31d821110521dec00749ef8cfe2d3a3dfcd1713dd1e5e3df870b0f2d36b6262851f0b6a2c5a6d5c54116d9024e1db874112b225944af88a11242024a6d2c37f13b1368e22a852908692dbe73d87408d17148c34546fb914e03a45b746e98df61ba400a4c15866a305260dc335183536862da88609307260c5364c15875e30526ceca9d10422a6a6cbca95104a2a726cac5931541363626984089b1722bc4ea4d878976022a6c2c4d3083e10226c1c4b90c0d360629b8d7f8972182a6bec4b91af32df430347ff82de0e8a353ced51069194657f8651086236c446687c511d119463ff894d0ca21a9c21888cf11b135ce29f8aa0994b065c018819890eb02f443a42398472329238dc61b0c851a96352871a8ca32bfc47b85b50ef2141c3b986511b61197636c8d7282d70d3461b816b0115039e07384110cba3202616c32500e20b6a4f8c82713e12776292857501c627943bb89dd185927c6292857501c6087c365896313e227926bac3bd050d08861108c309ae7089418c4d7198021fd26b7c6991a99318634b8b50804f12e45f44025804e00941af4b658b2a1fca5afc827190d078e0f1808a955b2ae41d24a638b7e3182429cb6516bd21260ed85c50c1120061db8aac82a716643f9409395fe22c41db87bd10421b3c10d830f0cf2280c6d9816114c6362410883690c7636e43bd8779012634ec01181ab1c2e21240a981570ae22004429415782ae056455841ad835a0b5a6b6c99114d9356e6ad8a389acb16243fb4d5f83b607ac0454d5b870629b2585cb0b1ac9355e5338a6c97ff2c2c5ff4d55897200be22584530bee00ba298c5310f71354e0f283f8959f1f0c5674d5180be0a22050c7df02d202826a4c5890b323322190c61b083a33ac56983210dbe31745e68ba29a8712e45be4d3989721a14297843316fa33d4305845318e239d25bec1eb03b62df2675c4d10b0e2a825d5c4cf0f5a10cc5d5868519d503360ab80cd02f50cf619e86330f292a4638f8a909a6b07ac19783f898c31e9c6304d33836628b40c880149a4b10746668bd7002932263d684cf1911348e20985e1918e2362237c6ed0bc101b6237806c9a2715045fd4bb18a721ee208fc11f147214f414049e3906220d208fc11f11fb32fc4d2411f93ea047c66e8a3b11fa1bf44f18bb102621c8c4e5838b12a61e944568bfb11e6229c2a0411f91fa1ba40d9811e976323f437481b301d2047e08f89bc96371904321840d04162ec427548fd8fea06ce3c487d10fa623f458581b3070e1a546648b1b0c81304e1c189ca836706cc68982331825344e0d98d130462304e58588fd03661f4c3e887890d26304c32080151209344e0d987d30fa2304c5d14d0b86f227ca609cb0b11fa1e246094b0b8fe22912506ca0d1615088e5068222887f283421f4477941a11da682ca0d1a6919b6506866c82a728340a94585941a1612549ca0d15252ac65068ab091c328344704285941a0a12099ca0d02652ee65068e06908f2834423493f941a24fa3b7ca0d0edd21265068848957b283455e4859941a2162088ca0d02212c565068b1494bb283452e482b941a20aa4e1ca0d1ae5116650684589067283441948e9941a23a246fca0d11bd20de506883690a328344284083941a020a46cca0d11b120d65068834933f28345dc47f194e2342c68287f111fa06cc1058c010faa1e246078d11133a3aac6898e6d133e038c4e14d138f3228345178a6d136a271419a8525076215dc62281d10fde386c10788ad00a621a44b5883d18ba04e45de8a9511c2209469d496f92de29b2688c95513fd342e47e8aeb14e1341668289d89a13002400982429a0b29c447e878908323ac24aac371143923f63e887d303661bec00a800d002e24044aa88fd070632524aac1b30fa6) (ReplayFast.packedGroup 6 0xde42e386d5065605944e44027804e11161bc831d870e2722013ce010f3e3a1c0138165863a299c1c185d90f3e0de43fe873d14261edc0368a1f1676085c0b284450079009e34c879f0a82361c27180268f6f1cf43db803d143e0eec59d46f993aa28ba036c71306f21c4c1c3806d142e343c389887f0f6e30344e4821f17c222b44798e150df11ede1df803c80db343c38987b706f22884036887f9c52299a036c3790712268c07185750a3a01b45c98a2f18960ecc62384c50df33804509406d86f20e244d180e30aea25fc1c389c9141214742d68e011426366447a88ef115e210443f890f11da333c68e86f913760efc0e8844112a62cd414185ef109601b24ebc827176913265fe89d681ab132406a84e487530ea46cc40e18822038460148778d262faa11dc87704760d9217dcd8509f508ee11d8d8c85eb0bec17a82d292af0e0c4ab4d4992323524668c7d11ac122e645c8642890f121c24584f88f7f33443df41f583ea1efa114c2290f7d33666da87be89df13bc3df42b985723362497c2b9125d01de15c80768a4f149c3df42d985b21efa237c46f0f7d31a663487be835b06b43df4a2994521efa616cc2d0f7d18be31787be987f30fc3df4165857205920dec1bd0f7d2e8e15c8ba29a130ae46844d619d8e1efa003c0070f7d028e05187be94ff29fc3df46df8dbe1efa4ccc9990f7d17ae2f587be98c70ae4631416d82da1efa17cc2b905f121de43b87be9817302c3df476b8ed61efa59dcb3b0f7d31fe63f87be97332e643df4a7594ea1efa3e0c2b90f8111b623687be96030ae458040ad815a1efa56ecadd0f7d22e645c87be9947328c3df46af8d5e1efa593cb270f7d20fe15c883e865b0ae41964bcb97961efa6a5cd9f0f7d26a64d487be968b2d143df4cd399a61efa64ecc9d0f7d315662a87be98af0ae462b4c9999321efa5f8cbf10f7d21f643e87be80e701cc3df407180e21efa152c2a50f7d0b3616687be85430a843df42c5858a1efa163c2c70f7d0b2616487be85530aa43df470585721c12168c2d10f7d1bb637687be8dd71bac3df470385721c0a03cc0790f7d0a9e15387be863f0c7c3df42438572090a040c2b901010ac615c82b085af0b5c3df407d80fa1efa37fc6ff0f7d1c0638087be848b0ae412242b585720ad216ac2d50f7d0b6e16d87be8def1bdc3df46fd8dfa1efa11dc23b0f7d08fe11f87be864b0c943df4ce780a635822e9c3030ba52ff65fe8a948b6f16dc3df4ce594360df44d942a385461efa584c5770b6a2c22169c2d30f7d06260c487be99a32d141fc41898b2e06225dcc4b90d1e1da25bfc78f0e3232d20bac1750f7d2d2e35f86fd16961d3a213c41b084d0c4e041831296fb03746ae84e508e215bc4e14b4b861e1efa193c43316a907d6380832703ea334a52cc3831369234667289b4917f0c3c6fe487b8d9e296243ccce7136921862de860490b30ebc560480989721a145be42298fb60e9c5a5816f117e174c045807104511ffe35f86d30c8e08f611e87be8f9b09043408bea8eab14dc550401180221efa3a6cd4b0f7d1bce37987be83e70ec40418b15112e15ac0ac87cd02f621e443d88b1155e261c1af81f305390b8e3aa82e30e991dce33b8711094e129441288f7157e2bfc0ef82bf10c2202440182510ee61dd43e28bb90caa23a44688dd2857f19dc38884a7094a16d42dc88590c2a33445bf82be87a70f4c3ff4aad920a24dc27f878b1559378625c854316fa377e5ba85510c11375e19787629b6719c43dc4daf8712007a579c4c50f7a208c2da851f15e5369e098838c96eb12e45ba4d978fa23b6a438c7bd0db21fb2024c6230f1e14a45408871009135ae2b18a6c998f16242cc8b6098a32df43b486070b822c0a5efc6d3198e2f7a170c45d05c231443224d0b89a22a82118c2310f7d22d6760895d0f26134c268848b11692e4e3ed83d5172532f64ea8c8f959a319a628c23d0e09313e00b800d002a101a624c3bb1c350b866c982e09877369c4ea4b1f88ba186c5368b2519c62d4426887051d8208c44c144e38fb216fc2714853963e214c5224c218c46102a5c8c5650ff52c2658488a6965722bc6ac49ff866a0ec470d439f861e0e7a2dbc1b3165508d611a87be89df13440b684ee88b7116c23085a6834716dc0d185f491a316dc62746518b6a2bfc47b8db103be20243bb87750ca2141a431c5d913fd185e08b804110c6185c12788d11ad52e0630b824f1cb514c63d185309623323c3df4a0f941e1efa57ac61b19792bc65aa86ad0cc928b63d0867f1b5d21ae0e880dd102621ac09c495b8aea1f9a3b8c95b0bd9179619387be8bc7167c62445d99a1627d2296c6bf141512de25b87be8a4f1e4c3c584d509ae0e946518bc705522b7400644e399ee308224ec51f09c512464128db0888b312c37d442989721a1467a42d98fee3b1c24e422d81b6309a0f1c52715e1077e2d88e02836f13242638ab080430bbc010419183ae078a04fc78b0fa21f4c23e84fe812b08b46d940779ada1efc6eb8b11148a027c16c80191722168c03b8095036610740c88a2d08522d843b684d118a2287203bc5a30a5201dc61d84cf036e29c4628876c812b1efc54589b500322e442b18d97152a2a742d18a79012a28bc0ef87d508be105c2228491074a0e9c19681bb17f22872248c34b0eda)) (q (ReplayFast.packedGroup 6 0x10f421b84a30bda28742b28adf0eda14020e9c4171765068e2f281a30a4616d4076882314ae141c2168a1d16e21a6c5b08469095e1d8c384865112162b841c8837100fa10945f841a38a4616d441187bd132e295c47b88fb121625b440382491b621c243b184a3095e17d42f681a316c2074c2b485790d462c522b1cc4114f226ec5bd8077153619c452280fb044603b454589550db2148c2da88230f7a265c52b8562890f310403b8a9b0ce226ec52280fb044626d40768a8b10461ef44cb8a570d7e121c68b8b7b14f216d429186e712aa158e43180ff077a0d8c43f877d066e1fa42848965115e0092243c6bf0ce226ec6208a4501f601dc54d8223136a03b411982e19882347a119c82310c62e9c4d78391143a25f465e8a2e81db208c20e861b15a6338c36f88a30466134443183bd198203b2111c9bb188201dc54d882301f619c454a8679151610745698ce315ea082c35f842d08662dec53c82230f161ac417089b5090e11743ef85550e0a28bc27f823d01962ff2243c5230b6a1afc411899714ae20445b08969019600dc4788863077a1dd443f850685c3338c26e853f163e121c5b042239376310454a8679151619c407d841d15ea10cc53c8ce300ee2a6c4118a4505c220444a08ad30c36208c3de899714ae0d843ca84c309a62c5c5f288a512b2088c43143618c360ccc1b087cd1b350d865ef8862817b07fc3b680bc85c3338c569861b083a2a6c22e846509a21c141708795047e218c199898914a203b203bc0fb188213743388563152a19e4545841d0c362b4c67181b3199a1bf45ec849900ee13445eb8d730f2a02f605e83611811158e620856281f7310407d863314391ece25e8ad681f71e143c18c41148a26ec33886750cee2a2c54a841d173e2d4437986ef1146082c54d8ceb10461ecc1c08d730a7e37644318565077a03ea3d9c78316a22e7c35f826b136a1ecc05484350f6228723d9c9bb19d6082c2948a790f660dc44118863077a1a2c5db839112ca1be64be88af0df131061358027178a310403087a1163a2a1a620c53d1b652c5e2da8523162d309e3de8bde98271bac5144bdf842e2f7a601cd8b12e50ede1db8a2e8467134430d8233154613fc2aa833d14392ff648b8862864f1eb41934bb5897a375a2c8c59107212ece2d0807d1ba12d062108404944f0d145134a338b1e0e42507c421141d17ae34087ad086628cc57a4393802604a45a0429d87260e5414e81590bd52ebe06d89b484270ef419c835f01be084a5c9c57f0dae1fb2531c7d914c52e0e5c18b8b8b12335215ac25f056a0c124fdc0dd01b627ea5c1cd97004e39ac6078b6096f3184436386349493038c29084c51492311a5a3c82109932764114c0270991040e081839081fb03f4760822912e92cee26785291d812c8e20e8ceb02c9109e2258453084e39d258ccc1313b12a963bc862b09cd0c36112830c93832e2c0454859915e306a2f5c459112d165e19a885885eb03a461340d7914a256406b41898bfe06245524191871228e207cc0f9072106262cb80ad031227046c6810100f217ac280819100760bd23a6c1b30e9921862c48860953b0eec03b83909503165c1c847758efa1dd45d98358944302ec3034a17866a1f0c5ef49c5958e035a4ddc9bb144126f61df858101d220e24ddcb83153901a6187821700d1254629b88091afd24e60f283908d3318bc34c490f945e087c62243918722271247fc1151c2e194212ac30b04a920be6af8cd886830a744c3431786820c5a114c4d317c9030664c83450fb61eac43e8ca3074e36e411480c116f103ae2678a8081af035c1e184f71c3203ac46c47cb8f962542370c6e108b224e23e7c02713ae01ea1c8c39113791ede505883f0dd1003e10f800e8b63346c2d88249127d1a6637b87f50fa2009c52281f514e105d6013856282cb08c40ba41098a5e2122017cb031aa5009e39e801f0e7a0de401381770079009e084838702ca03bc1c88027070e0594084853d0d320de470089bf086a00bc2518e290f021e146a68445070617643e789a3142e284c3db81d101b6087c30786750a4616d45a3835f0aca2eba348ccd10d210e461bc89ba82130de439e810900790bae4118d7481471794051876919b212f455c41ad904601ea084c0270f9e0de41c185d914ce04240b289a31442287c0afc823077e0a1a084c16506f2268c1c185d902ca39b453387cf1916042451789ff0359042664587cf03a2299c2928165070605dc08485d91cda15dc2228387072218bc6038a0b048a31ac1dd89530916083c3f78ca1115a16a4434803f009e014441e88f30a9220fc09c8d3702f6100423081a702be07bc41741ad8f9e07442928577088a0e0c2ec838706f228bc62583b11ab230146208bef114a22b43ba877900a2014c434883d027205f40bd81cb00c62c3417585e519a21bdc34c81ad0ec10bae4588c6b05260e4c0fc82eb11c121fe41188ff11f222bc56382228f9f21fc34c85411b561f3c03087b890ff1cf41c3801e8f9f059401385411aa91e7e3798b110c82351401b8b228dab013c64946398dae103c2bf8e450c71138e1d989f8861b1b645bb41658e7a36ba013c73d004e007a036c0db0619009e1c180270f9e17640b2837900d905963fe85411add01b63fe873d00da287a013c027065e2c64581879f1032) (ReplayFast.packedGroup 6 0x2b400980090ce200a4522861b04d6031420c8aeb090e1912062c0ad0ce200a41938a790092291400a80c50fe21f743588a9b145e1c6c5a7820b081a0ddc265843b94da26d44b789d31665031633880290c36005421d80ad148a09ac0628bd90a7e1c6a21dc63304be1cb433340c5937600a430d8633015a2a54338832714f201245368a9b087a0d243ca80c5017e00541ec8a451abe11cc5748c7f06e2191435f8863087210ec1de8217029e387c4b7847a88e702b452280290c3619c419383d9002600241358473169e121e4088371048511ce54a8a45137618cc53c804914da2a6c21e8d5f06921e5445b80bf1b3a121c06284390876053c4da852109690f661a480ad0ce200a41938a7916f618cc0248a6d148a186c4dd826b0cca19ac384825f08e62a545aa84650d5a1adc35a871b0f2a082c45b853f153636743de85070b5a175c40183d912e60eb44578371145e27544314507948a26ec3198a95009229b454d843d1abe0d243ca80c50a0e12ec5a181c7011514fe1b88d090b6d141e31983490f2a02fc54a804914da29144dd8a9b1b3a10f46af84870c06147425ac4b509970dc443144b590b612ae0cb8390890f2a6c0248a6d148a15941b8824b10c628bc6d48b3088e719c430d86650e1218a439e8c5d16e219ec5b0893109b21584460879508621fc42aa8a9b15e635f2193c6330c3610cc5ad869b08e624245e784d71d4e1e542b086b516c60c9a239c61b16b610cc2108af5169e19143ac8b88815b00a4338826b004e1e8405684330a662b6c57a869b15de2d02056c029015a36aa236caeb199102b60568a3b009228e40138a4300521e8430d89bb087a291c229c98b023f0d4408f40ad815a012453340ad978a02b443c443d8aea1ef441286710a3e16d46d6890b12b217b43a3895a815b27cc0148dab0a4a26ec21288250ce2013407184530f7a0bac3e7815f087a28bc1c8840d083210840568dfb1b221014475873f069a11b457f8a4d1009114e071837908a511ae2da84c5104a1494071804d114a22b447b8b1710da23cc40587c7199e11c447f4453804e26ec1358a2d143e2b6c21681b30b6e284c25a82170f5e23741af443d8c3627bc32286bf04162792014c6770e2600a4212c02714550fb6239846b1c250e3e0138bba86c314bc2de860881f705441d140298cee00a44aa8712805319dc54a87130ce203ec4ce8863009219dc54a8a6d0e2626ec3cc8671136a25bc014843514f21314290838f06c228bc19a83b31ab225c45838c47114a19341c8856511ee141c0f285ad1b050e3e29087bd0f3215d441185b51c2a37dc475864f1c690d86290826b09720d84581832f0bca076c10b83bd17c222b44798c531b322ccc1c88565081a058c2278ca5008d0d8625c8bb90ece1afc37986e30e76085c325808916ee074e01783908053218c13589b51376074c517838d13761ef41e7832105d6057c37985e50722326453a84af00fa1d8c01482d6864314bc25c8849005e2c0c1c887690b020efc35f86f30fda2b344a941d3936a1ef41d98d59155e257c0d6852f0972212458187690d7e228c3f685bd0aca180207dcb49153502863c88cef179d01de4da8525172d01263388c41148a03ec02486750cee2a2c54a841d179a028403b8a9b09322c2a03bc41d044626ec4aa886309ba074c12d843514f230a45928537136a1a2c1c88077126a36f45ac40778de601dc45141d39376255420e826b0bee0c84023853f198a1e7c45181d319d50c8620e802b005a2c446df81d30a6d088e6d1844e83a7218c20e8bcd042e01dc4518b61126a16845bf8391135e26d2050cc41009219d45458671083a19dc54a8bcd137603ec25184b9095e2d8426880a117fe352c54d87bd104637b45518b3b1d8213fc53c851d0aca163c2da839107821dc2050c41d179a12bc5b084b910c6068c54d80770de62c4449a820b046208fc3c88cb5136a074c4d783b3072228bc2c7876d014101de43184d104d6085c1de81d3136a2dfc4ba871900ee35ca0e9c82310c6134420e89af0722163c27f80cb0eda0d7c30f8aaf173e257c25541a38b1a2c2a024cc41148a26ec338826b009214dc0d1822303a612e425684bb152a2d8433c862115162b4c67180a907da2044666820b10c62a6c6ce8a170f7a0d841c78a2e844733ac2c38a8b0cf2254454a41d39882068c4da80490a6e29144dd867104d6074c11188091b86350c1908d8117d20e4454d8a8b0aca17941e087bd0db21fb44b288af06e20b8611688628447074c0d180490a6e3104338826b152a19e4545841d15a6338c05483ed10221154684802d1212011c56f8087149d074e6208a1c83473104076404998820124076c99d148901de121855503fe1e52024c22301f63104338826b0346134403b84330a5232240248b5b146a172c393808b097a114c02c80ed00262bbc13040ed88662e1c12e890880ef068c2a48c410ce226ec52280fb00ee2a6c11189b501da2a2c39e88230f7a295c5bd8a790b6a0b844318ba704661a2c36286d70722235c4b986f91439068e2438c41136a088c03b8a9b01f629144dd867104d6345c5bd8a790ac617940e9890b121a2bfc56385e50f7a208c6d887090ec612bc5b086a30b6a03b4545873d14ae068c26588d70dae2c3a0e9c5230b6a208c570839103a62d8438f8b710ec6))) (q (q (ReplayFast.packedGroup 6 0x273c50e40c181fa19c4135841d179a08bc08d861b0c3e03045b084af154e088c0168243096e011a060c11b0c3e186c3c787830c1a03f4431822f136a107413880130ce209ac0d18a9b03ba1924105823d047e102c120839103a20efc2be80db04e60d7c53c88ad0a4621b448887ef143a2e5c02780c1044628bc25189710a0a17ba139cb3b0a5202e460c42418eda163c27f423d883a19c40ee864901fa046c30f878f0f121e0c13582431be613fc1208a1c83bb287408d861b047a147407e886303462a6c37983bd042e1afc30f878f0f121e0c11789b5083a09c4009826b048213fc065876d06be0e4445681d10afa21b441e817b159e2e5c0a88a2f021e0772120c0130aa22904522423d82361e243c1841d002633a45228a411439046e338841d179a004c1358273126a32bc5b0811b0de508be338841d179a1374009826b16fe2c944ba8273126a1e7c5b0811b847a08bc08d423d80261eac50e40fd81fa08f2117c7d909a21e540ff822f1b36090a117c7d909a200b401b822309fe1d64117423d802619c4135823d048224d415b88a2848308f4009867104d61e0c3c487910c3e2e1452283650f121e0c743841d0c3a186c120863d0f662a0c0238b61095e088a15bcded1546107426884ff0aae15443ec8b3b126a32bc64a82411b260d0c3d587a7025a02140e0804704461d6440d423d802619c454a867715a637b430d87a70f9a338c64a823d1b1a2a8c6cd89691a4a0b2c38240fd8ce2137459280fc84e7117c529427199d614dc20e84b90d1e30a45e68c4f14a61e3c6ca4043807e010c13d425f8b8626ea12ec0db12a503061f280c08477086c3098293067608440fc82710579079627d8ddd047506767778390829b1d643ab814c832f26ec54a8a630dcd057e0ce83908237004c3ec8852818b1c9c17f866880270314009804981da26d2017ca1d1a2a218a009c01310c6031468f40138262004c0628a8b0cf22a5433a804914da29144b7821f023620245c18d39153629e42628521143a00bc51789710c5610ea017c3cf19b20ef436c830d06be0e444558d53005e227c18382151085046e00980c5151619e454a8671137629140248a6d026225bc0518a9b032e18bc0af839112a622b447980c5009229b4453811a832f004c0628a8b13760124536813112de149410f804d145e1f2419a835b114a22b44798aa5129a131408dc11b14f1057e6cb8196823701240628a6d0a4a004c545821f026225bc0268679152a19d452289bb0ce2140c3d68b3d01462a6c08d825d02be28bc3e4833506b62294456886d107a23cc6678aa5129a065c1c88577172e07441d88cf1027a05ec0e58b0d04e6238414c8314832f128466b415f8faa0d141e78c070e0e2a6208dc26b018a0d441c640a39516087c411807b05d6057c4ee8a2f07221afc05140c5804e031451580130cf2009c3bf80c4819326c433c89b2818b004c5218679147d02b64118286802702b40098a1c8143366c64a80c481371b4c0f24029991e23b2009c0290c6602b4522861b009219c4009809b01422bc421680c881430c9c319871b169e0284482869b15be046c39b84650d6a0802064c0ad0136004c3388029064e18cc0248a450c3626ec0648adf0cce242400d84210f9a1914431823f005a0ddc0cb86b30659065e30d864504161afc54a8a6d14f213144cb8a57136a25bc29081e5153606cc5ec8549032e023412f8a25145d097e1878335075e30145f381110d1a11e4455889f1055065e54a86bf0c361914105896f03ca2a6c530825f0c662d0c0458367032e126c2a3845483cb0ef423d8e1e832f357c5ec85c10abe0db40e340c98ce200a430d863301362bc435f80ad152a004c0248a6d064e29e42628b7b148a265c52b89bb0cc61ab439b808907ae0bf41b8886301921914105811b121208fc1878377136a25bc094852117f21a7c1998a2f06b60ebc60288a511562abc235868d08f223dc44f895f0a960af470f8111052e161208dc3d701120ddc1c940c988422f4431f80c59956242204dc0130ce200a405683270c66291430d8629009226ec39e867b126624c446288c1119610c404d86650d3624b43ac890917122faa04dc61b18ba29e453680c9018a154c2ac811b0de61bbc54d81970c8a325443183bd013620246c141978dde2a6c210843712122b8c3848af31af1046e38d8b4f120a10dc5718c5116161c245798a9a8193228c627871b169e1c7c5718904818b18cc536861b144e28bc0648b831bc22a6c08d878d0189046e53689b50a421314319861b0c521e5419e8bcf0142218c00d86f312de0ecc60282170afe105421d40c98e7a18cc30d80c90f2a0cf405088630de61bbc17c8c1c802702b43388029064e29e4319804914da291430d862913760d241ec842d00261cf433d89311196046c26c87950192031208dc61b18ba228c00a8b4f086e2a42064c7af11f625b447c8ac70f761fc454d8af30aea208c35c82ef0d4a1f9a062c61b18ba12e45488b610ac215546bc40138692004c056867100520c9c53c8633009229b4522861b13762a5406284d90abe289c3ca8a2f0fe2155454d8d9d087a032459880cb098a265c52b852107720e4415b81e510c633041d9897111da309c06b88ad11e606644f482d1186903261a484c50192046c4da852107720e440f28196818b) (ReplayFast.packedGroup 6 0x27d43d0811f148e007c070829b904e344a070c545134a001451f895713ea1e8408f8a47050e344a00dc8b7074d001647e87231396255c4fa821f003e19e40268a31130a04c407180050d7e1b2c3668a470a5a006c511833506b622944568abf197223cc07085411b56183c1c58c8105c6300414d87f311b628ea171cabf0dca0cec1ff429b84be30042c785bd06d61c2462d851281c31c8c4e5895713ea087c0718005003e1b2c523852d14460cd41ad88ad11e6229447b801b0d9e1afc33c8a31130a14946968c8301c2341431688cf05360b8c44087111ae10b8e07185c685372b642188a3b0f5e35c2002c95713ea1c8c4e580e3043e007c33c804d146226140028a470036341c51b863b1a5e08446d58ad90ef61de4208840f0a4a28ec1ad88a5115a22ac47b886d11e6220c2438ccf1b32177c2d785dd05c5006e0718927124a22bc479835b066a288c6038565185614946a489530b39001639189cb003e255c4fa87e101c604c410f8679009a28c44c2838b0f4a006c208840f000a28ec2628521078e39841ad835f11da1ddc3bd833712f62c042ff8a37112a2474492892111ee23cc4a28d9913021f8c558870f05361aac385870d090e0f9425084098b5a163a1e3c52101c6087c33c804d114a22b445588f711e62ad44c08d07146e29742858846800b006c206813112ae1c8c1c587a513ea272c00f89f10a82038c10f8679000a341c51b8689086618343bd84510cd60d6c0278a68800b140c00d84110262255c391838b1396007c4fa821f13e21f840718a31130a24744938abf115e39841ad835f0eee0cdc2ff800511a610bc1e384091042172a204c7a50b910f1e3d2878b1b56305c12f83e50b1d006e09889570e460e2c4e5801f0cf227d410f89f10fc2038c0268a31130a320c7278521123a249c492892114762afc45788f3128a39841ad835f11da2e743bb877b0efa0cdc58085ff09d215fc3f185cb0f1e1e2c26b84d5037a102400d897b000a2ac444a88d30e1e0a6c21786ab078e1c2407b45cb8f4a150456c8a7b0b93097c1f284a10b1d171e6cc8565123116ae2de85d30b1d0c6e18d8b8e83db14242c2417782ee07b22d4c1770b510e460bb85aa80ff05dc03f417382ee05ca0c9c193072106660cc8390832b06541c841d783ae0e422cec59d0721166e2cd83908b17162c1c841d583aa0e42039c073072101e603c8390820304041c8417f82fe0e420f0c1e10721168e2d1839081e703cc1c8407d80fa0e422d0c5a1072116962d2839082d305a41c8418383060e420c2c1850721058e0b18390830306041c8416782ce0e421f8c7fd07e1127e3fe849e8b8b1ff439c45c38ffa1cca2e0c7fd0bad16fe40f89ba8b7b20544dd458f903226ea2c2c8171375158e40d89ba8ab3171c4dd454b8e5626ea2a1c5cd137514fe39789ba87cf0f9c4dd43e987d226ea1efc3df13750f761ee89ba87d70fac4dd451f8b9226ea286c5cf13750f561ea89ba87b70f6c4dd45098e5226ea283c7211375141639289ba87cb0f944dd44fb8f4e26ea27ac7d9137513b63eb89ba896f1ea44dd44b58f5626ea250c7db137512563fa87fb0aaa1f442428015001a005c20244878a1a14221ffc7790edd003e4f8800e817f02fc1ff447b8f321dca15fc799057d0fb62bc83ec8573371415c44778d861e5a036c3bf00d9100e201891a83132c040c4439f8cee0e7a239c51f161111ae292886a887b0ecc5674437904a3682205c3bd1509081e19a8a72840b081410340c18aee03021eccbab1a710f5e59e85ea80d30eec03443b987fa348a1b3c67910f50d0e33c88be867b1b3c5dd433b8f322e02193c23111710c561de865c861b149440942ff804e335a17cc7df158507d622f81f4837b0d2c0de42f1868a13d2177c67d15210b966c68bd485a3187460942cb804e1b9a15bc027114509ce0138e6a8483009c4eb41fd83fa0bc20a9ccff08de054a11ec235183d08be55589c483ff265c013899483f716fc4dd41258f6204942e2851483df26d401389b283bb295c0138a548347167c634411b876629b44b78575159d03f60bd817d00ce055a060c0dd03a205f2016c543097207a46ef4013802603f443180c1152a19dc20e861b0f4e338c569802d08ca13443ec8ceb0f2a07fc1208391017a13fc5eb8dd90aca318c54d89b5047e209c06d8c6f131228ba05ec1ff09ba260c05e402d81822a5433b8ad319c6004c3d3861b083a19c41358bd9102200b40fd86670e561c146318481023614dc22a895d0286182a08dc0c1152a19dc671881117b2004c338861b0f4e2b4c01681fb0cce1cac382848103fa07fc0f780fd061e218c54d820b0d7e1074413811b0196245c51787db1b8e13b422a804f077a295c1af88ab155e20ec44f895f04ee0af4717847705ca125208dca9517b22a6c413881102361e2c50b8a45145e0f541d2402d81822a5433b8ce310222b4c10580130f4e03f4431867104d6090c016803702361e2c0d18ce30f4e107429b88b508aa257439585fb1029068e135801301fa218c0608a950cee1e9c6718ad304162044121803702361e2c3c98b3b17b22a6c54a820b104e285c51780130cee1e9c52283d50346077440f8c57074907762e88dcb01120ac41d641a38f4e37246e58dc082372f6454d8811083a2a5476084ff0a6e318c41382cb142e)) (q (ReplayFast.packedGroup 6 0x6243b4875f05e6198c1bb85470895016e053802702ea1a145c187ad167a10cc00684af0dea051420d875f089e112c0c487690e4e013c02d851d0bca0a6c51a826106e22a3446889fb10c62e9c0e883bb15910a6e3c4879117b50a060138908818f03ac0638c8884f305a412541898d0e2fd20a2c5a50ff504fe34285d4823f01cc0cc40b783320b1c1d140b3800a291202bc1011b19007e10f8ba91c9d001605b8145000a28e408f8a3f0166015c00f878b1d81015e0598145000a28e402b850109fa134466482ad0b41015e08f8a3f000a107451c401f823e28fc0028a390502107409f80b304f2047c51f814500ae291c0028a39003e140427e856511ce0622140c11f147e02cc0028a39066225944578cbf12ae27d41408cb904f2047c51f80051472082c1ab8333131a133c21a8b1c8503047c51f80b3028a00141408a38827f001451c8057148e007c08f8a3f0d2604fa136c5871671030e026835f06b232cc3bd88d91c3211dc385895904da24a2059c0b3023e28fc0a280051472030c5198d0a8167001451c80b3023e28fc14d861d1d990a6e0028a39023e28fc664842305360ab608f80c3147d0a6e0028a390166047c51f814501f203cc08085a11202382430f8435183e2c7213cc11f147e255c4fa8057000a28e462185ff16020a6c079810112021abc13c429b80ae255c4fa8b010bfe310c08f8a3f028a001451c8ec305360ab466484230b421402156c2d10fba06f46c68aa8853728cc59c42819d861a543dc42798696070c3ee873084df0f942c2418989a60622131c0f9150214020c4cbcb09dd05761f281c502b9017e228844b00be126a08fc723003e015c52386cb0ce6255c4fa804d130a272c683891d12422bfc4af8945023e20843de8711068d047e00f8057148e1b2c4ab89f51396341c49388af043e05140028a39004e343c08f88270312095c4ea8a070666288c1f284a10b0a07164bb83a4823f272c00f8057148e1b2c4ab89f51a0e24844af8c67140e288c68786730c52001451c837d023e0c54250838b068a0f940e18c9904060e9c3138deb0375070e15381bd02d20eaa0aec4a107ca16fa0aacdcb0b7d0516002853d1471015e0028a390a7a02dc0028a390502255c4fa8057147d02de0028cdb147102362d187f680af015c4e58cb90289015e65f8057000a28e401385390b2a0ae46a44057803e057404680b700ad02360028a390b1a246202bc057003e20946b84057843e183c00f808d00ae2aac48f890f0a5a28da046c0051472168c48c808d1a0e249c45780051472168c1ce82ae811b001451c85a314bd015e447821f003e19cc0028a391462261402b87090e22343c60085bd0b0a0714503837d07ca0fac4d28a23121e022c06d8335182a0ec4456808d04ae20f435f86cd0e862d943f982791ace07442b2824f1575015e4a1888f1256087c026860f003e19cc0028a391462261432a8657085a093c1288a0700ae0df435f86c10d9a269406d81c30ea62bb46b384a3009e014c29e844d081a105c31b8d63124e2ad44578e6106b620c45588b650eee1df441a81550b6615ac2a741c39256281c1be89a5003e183c02686730cae015c36686c10d7e09444a1834312d61d24188826f038614b4026860f14622614511890f066a1f2467988a5129a222c1e4854d0cd9070e06d890d10d2001451c8a31130a30045b287f3141607442b28a23026e17cc0d781f280af001451c8a0706fa269406d801f12860d0c4b5821f009a19cc4c28d07124e22bc4878c4506b61ddc65883e500ae32645d0411f948e007c1b9837b13ea272c6218c8681c3145c063c1c3093d030e0028a390a7a0a0420e86930186031c6658b510166140427e855309160e42063c005147214f43c18bfa81871a4c0028a39083a14f467580c3089610d412d8b3b0b2602cc664861d0c89030e0028a3919d61a4c20e853d095a332430e8b51016638c45fd4005800a28fc06387831a26001451f82ad023e291c2ba895713ea007c0028a3f018e1e0c14d830311de257c61c8a230f3a140c30f87910f1203843918cbf134a35d4503887d07ca098c0614303823e291c4ab89f51c2a23f2154c241050d031e00f8723139603840028a3f12ae27d4063811f148e2c041cf8d0f140e0a6c1be89a51aea344a08fc00508a628fa063c005147e255c4fa811f140e031c5118a470f86255c4fa85ff066a001451f8693003e1e9414d82a90416190c35f87e912ca22bc1be8cc313490aa652380c712ae27d42ff8a230f4a255c4fa89d5003e001451f829b155e257c4f68d1282db2ccc2dd40c7800a28fc34980e1004e11b41a68cb905f205b421887dd05521e5435e80c7075a0c0c2e28b8c88db255c4fa84d501d2001451f849d0d260384391801f08da24043ef8989054e08c410486450c86103435f86fd148e310c2c08cb90f2a157c26183ad09d239a4477826712be387c1f244d5800a28fc24e869309aa11b43ef816913120eac153890089ab001451f8693069a059c5cc843119720be2218c16d17ee3322070c005147e255c4fa861b023e038458085ff188610c41a6834b09a910c630d867f0f4210c423687df02d20eac15384d59202127611f887688db05b41938a0f120110c630d82f902ce05b45cc846c87ff059c5cc401b80361e52171c4c5093903860028a3f12ae) (q (ReplayFast.packedGroup 6 0x360a1b6c6a90e390626045853f03110d8603e819886b30844243417f82fe022a0f6c2fd150e19e46d58a94828312840a0414f89420c6a097c605029e097c097413f89420f9c0f640f18d0a04fc0788118868f0f541d2433f87ca32620c1c193074e123403c89890b4d05fe2508ca30546078c1d1834d030606040bf8937120a0b4a038c07302be064c0b481670b4e327403882a708b502de0b180b68663343c190c3d50b1e0fe42ac8b4485fb0bf451f431b8696070a166c169023e066455c82cd07450c0e1ea858485fb1dfc54542f3828e0fe216ac3d50b1d0b1e2ce87fa85731f4c65d41fb83f604a20e9c16303a50ace2508563074a163c4bb84fa83b314dc0ec42b1968a022c0f083f8855f12842b18585096e372a156c5a100fa057a14dcc3702c6022a140c5050ece03c425f811884df0784045426189420fa412c41e389420f9c0f1425982c60e9a03fc2d705aa00cc03f423989da163a0fac3db096a161208cc4fb0a0a051c08c81e483cf097c2c7407180e2122c23f884d05b502be11f86ff1859016602c84b1015d0796282858483c70a8c1d241bf837e17020ecc103150207920dacaaf036907064b2895f115e06d64908ca8831312d41f58584825b357c1ee812c82ef0894636414d84be12dc0f14141896a09ba016c02d19f104864a98dd4805b2e0c0138a9b0d7e159439e84b90242218c0a086f3056e1a3c13883bd0aa215542ab802d14da25bc0f7843d149228bc53c852f06c233dc4248d5f15722c0c0a687670f7a0bf419083ad13b21e4411c898882832e0c0138a9b0242218c25c86bf0aca1cf40a085550aae161c2c5802d14da25bc1df81ef087a29245178a790a5e0d8412588491abe0fd41c682b3063505060138a8b17062a6c09088630972122c35f85650e7a0b2c5b08225077a1ab463681410ce227643b3867516060f644048a7902de07bc5248a6d150214dc1708609155e15644af887082df009c4ce412d8bfa04b46af414d8aca15442aa85870b1e29b425b8a4914f1052e2c38b60828f0f7c1ee808a82831a7425c8b20825b14242b14129896a0f6c2c74127804e1cf453c852103dd04860138954823313ec3c484f509da313c33240c589ea016e2768b6080730edc54d40098012141427d8c010b7a016c2a887f6806b28bc1d788628017107c006844f00562f5a004c035001210cc02d87d302ea2e0c0138039001210cc216805b0fa6009c0ba8b831ab61fdc1c08a590aca164406e8a790f36002a01ac00900b6031401a80c50fa61a143fb833f0aae154c63a8c370f2a0fcc25e865f0ecd03163e987870cc21fdc2ab8c75186e0fcc09f4035806a1bdc004843300b61f4c01381751706031419987f70b2229b453c8c4910c5031602d87d3018a02140b78c36818b0024581805b0fa6031455c813f0cbe33542a98794818b1f4c63a87f6814b00d437b80090866016c3e9846502ea2e0c013863306ee0dc40528a2512f220fc1968129068a0f3c1b740a58fa600e63fb81450b2100d602d87d30fe9002e2da8c771bed002602d87d300121fdc2ab85910fea18cc3d687850f0e11940ba80a70d0a2e0c01380350a8e109c25e8759186e19a45f6814506fe03140058b36806b016c3e980090fee16443d6878702ea2e0c0138381028a31d455c83f3027e0e0402d87d300121fdc2ab85910fea1eb43c380a7004e05d43428b830eb205342138449006a079c61b81448013016c3e9846502ea1fd43fb86f70b22155c2a9855100720cb400480a5018a289408c836d16d104665c1802706e20512062c02702ea1a145c1826105e6021c04480c507f20e8c0bb8381029605045628144814b188c64640098072016c3e987f70aa2154c0ba80a71706009c1ba82590012146c052808b0e2e0e142a340a58fa61fd437b8465065a1fdc2c883d3004e2e0c1bf814480130cac00480a5036a022a052c085070a04b2004c32b08ba31cc29a80088073016c3e987f70aa2154c3fa845d02ea029c3428b83004e19a4393875b0eb2109c01c8375070a151c5b48009824e0024090842b138100e602d87d3014e05d434287f50cd21d64213851d0cd6188c39387f70aa2154c2c88565004e2e0c01c837711a2151c0e88ea716d21184087863100b20dc422789fb081a04e44348ab309d629b201cc05b0fa6029c0ba86850fea19a43ac84270fee155c33587910dee1194311872705620eac3ad85510aa6164422e8b83004e02942308039011604641c081270a36151a08cc1190382146c0a2ca6d14f228bc4ff886282330fe40ec838c80732e24042805907e2113c1fc803903b20d941c640a5801210ac2278119010a02941f883f8823300240458047028e046202dc68503ea016c00481451b2e005425786f517921ecc3fd81890e4e1214227804706ee09843fa87890f0219aa0a2c1f500b61a146cb8015095e1bd40a287b30ff61da43af84850bca1c1c3c6828083eb07d46cb8707002d07d601386850f1a1f543e88017095e1bd40a281f50f6612543af82810d362872140c0270866198c156405b82ea1a14013828100b60a6c6cb800d095e1bd40a2841b0f661da42f287070f1a0ab650e8371014e009c0ba868517060ddc5a188d117f2151c0e889fb021e1154027813710d22aac1708a8a85370a6c2578d9700190a6e3428b83004e2f4c00686f50836) (ReplayFast.packedGroup 6 0xfe43c3894f03c20e94157829b0556315a06ac57701ba03546e740fd84c202cc00e82fd10c60ed433a80fd027e0edc18a8ea9124e2484457895f04ba196c4db43b7953615f4205413f8cea04fc68783151d5224844a28597145e128418183790e12287c1208342862b009c54b8241062904fe33a8a9b0db20ef418a8257104e0ccc19a803d152a28bc25a84a1037204fc197829a81fb0ed443182610166007417e8c01076e0ee407e8ea9124e22bc12e887881fb009c43183bb0cea183c4d981dd03fe09740e880db114a22b4455883d156a362468086bf0db6282c3f98a2f0aca083407e43b98776300433a804d0c1e26d412e81d101b6229445688ab157e20f455a8d891a023aa435f86db152a0d941ed81f50e12195c12783b9145e317c0ba8151177a29b21dcc9b504ba22b441e80db03a2265c52b83bb172203f21dbcc0101660ed443182fd076e009c6878d7104c61afc0fa8303189600d412b43b798020edc39e8597143a28bc0fa834512ee0d1a1dbcc0104e62a521dac2fd10c6089400e814b13b213243678673076a276c12083bd06310ed643182fd029613247548927115e276468780b3004e0894600826310c607d418180350a1d0ebe1208c66837312841ea813f07f2163c0dc826e8297052c05942738fea0bfc2c8827284c309840594397816605be0b789c682f30b040bc839685c7103417143ad8a1a163a1d5c3e502d20e9a1beca79004e29da1b2ca1d069f009c50d43318b3a057c5108198803b02cc0cb801c84ab047c698815e803b02cc12a8379003a02cc60081f5069e02cc00e8c0107b607ec09482f30ed61fea12ac01d1706300412a833106ca158c131c7f50e0e098a1b2c01d180209540f38b8306ca343c27d86a1086a1fdc5d285f90bf6109a1b2c331003a300412a8585069f2e0c3fb859904c61fd2198c01d0166300412a87f705e6163c6878cd1198d0bce2ac85fd0f7d098e356870284ab02cc77182fd0166007412a83d5145e098c17983b518022e0c431838d1896343c3fa87f70e0e1c0c35685bd143617e45608b6c85e730041798b8b12ae1dac3fa42f387aa30041c68d0f1aca334415ac707069d098e3ae80b284ab3004110c59d0fed079e25b81e6817701cc08f80bb02bd0076059801d032f09ac0a5c3871ba904b649c83f8810313ec276854b0b090076059812d143a0dc4059812d003a020454d814b04c628741ed84b502620bf436c89d909ba218c17088ab156a341c1108a950a0a07940a0856309da156412f8d3516060e4c15a808a829704b454d808109ba00740598263032e1afc3da85e50a6e12e43b285090a0e357c30585930295065e4ec80b3143a0dc45d38863077e036c1af88ab156a0bf46838221152a065c2f2850509721d92110c9d905fa19e452b8863174e0efc06d8c6d06be15c42c188ab10762ad472782111a5e23a444383b9044209546b342d5952a0a062f2850501e1098e024812d81660de40968a1e825f0b9c4df412d816602041bc801d025a272207dc0fb02f504b605983790706218c09680db077e0bf410f835f11562ad40138a1b1c4626fa096c0b306f23032040c01d01022a6c5368d1f13b202cc17e8863174e0efc02a80e9152a01241af88ad097223cc6298a7904be14bc300812d0c1102060598383003a02cc57d80b305fa29f443180271456299c02ac21f0cf21b2c4de403b89420b5200ec0b3127204bc00e8a8100aa040c0af85370c16377428084bb095a0d9401d808080ab007454084dd025e02cc49c82fd10c601544ec8a57132e2a6c50e8377136a075c6c08a9483af1b641de82250cf20c3c0bb81b51a8222740298051058611e4035884b118e25ec209801e80ab0bf40978225003a02cc0138d0f06f22ec433889c9143e286c1de86d900aa0c3c0da833318962274250808f842a0d1a02ac3bd0db2327a00ec0b3071604bc05982fd10c6089400e89d914ae265c54d8a6d143a0ef436c804b136a25bc5f088ad11562abc02d88f3156a257c53c8d99186618e4599856508220f1c54a868503ae2c0c140404b86ee02ca00ec0b314fa02cc5338863003a04bc0598afb004e0bf411283bd0db22f844558aaf156a257c0258c330c720de44bf8a1b15b20b3c1be401d90c604bc17e8055011e064413186790039098e59489a0832306444d5408f9d6621e202ac02719c9007618786d9077a08940e08d41036a2a7c5c9889d0586023c00e806b1096211402a412f816624e417e833115020764431812f07b60de41c283f913b20c1c5a285e5174e156454a87b50252158c303867909421c242518a2f0ea20ecc0da8944825f0764179838d150202cc49c853b01f2098c30584ab088e04ba179c0b312722a0429c86050c1615645a284bb05e50cc6059838506620e2e4ab8954870b2bec54d433185fa02cc1b988631aae038c49c833113b2295c4cb8a1d00b60f6c53c83f90a422d142f28559152a1ed409486790942320c517840f08220f1c476433190c6038c0988939004e0de450d89c912fe282419886cb043e19e45178c4b13aa1cd41d9857f003e095c2088ad906fb0f1c509405b84be12dc49c852f19ee18243028147095a162c02d858e86f71b2c1d98c8718ce27345958964866312841ea833113310dce059836f84c2244c4da4261871226720f1c26103c6022a0ebc1d70ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x4f61ef89c8825f0bf401286791ba9049e41288cd11a623a441b87c50b72222a012c713055e0092060c2ff004e09cc3e8888c804b007417e8863004a030436c87bd024e08a40978daf03de0974557895f165e26fc4c8412f84520bf43898c33124e22bc1c4825d03dd049e00e80c10f7a0bf436c8863004a0eec3898a951baa04bc093839703de0b84557895f0fda2cbc2b2895114d9049e00e8713101a049c4b2412f85fa1c4c6198927024f22bc12e89408183009417e88630e26030409380270452264419e838903de09744558ab5025d049e06081b702ed035617e82251a0e035442c892681ab034c0728335003a1f241dd82fd044a341c48e8927116208344508179106227ac1478a0d079220d2060c177004a0bf443180c1004e08a46d7833d03de09744558ab505ce098c6d540c190c600941dd82fd044a07fc0ee8713152a2e0c00485770c1e375433a82f5115a22ac41e88f3156a0b9c0738d890db605bc0f78525018233ec06a82bb0efa213a012c71307d6049c431813d078e1c4c54a8a6d004a03fe49c814e804b0ef417e86d9044a07fc0ee801d10462d744b288af11420e5c0f78e61042603fc1b1839d112a0cdc012882908ae11d416182c106120a7a093c713084a218c09e83c7049e00743898a9506ca07e449c84dd077a1ef417e86d9044a093445288ad11562abc479889f156a257c3f68565024e28bc1e7812d03a60c1c10a412791ee1c4c54a84dd05fa01340ee823b16ea0f640f7896f14f2049c6c18b33098a16b42088486849f1c4c43183c7027a0d9426e83bd05fa30cc49388af049b08941af837712dd07e600e82eb166104f6389817706ca04f41bc81b79ad62a5209ec177071e2a545c183650e2605dc1e381ff03ba218c17e8a9500120ddc33a81ef0a4a320c2078411027a0bf43078863003a28bc01a8be7066a095c45286c7041a06dc372415987f20e9c0b18b02829f2a046c0413d8faa09ca00ec0b30716007207ec4b709ea147c2c7401d90c604f40a783bf0166007417e83e516be0dcc0a780db027a0efc00e857d03a20bf405980fd07ca087c1af88ad107a05ec0a88b3511562ad445281dd03fe0d941bc8a9505b20a0441c860f0d8a1b5c31b802302b228bc250824a82b32afc026833502b2055c474824f03f20a6449e836d0cad078e0c083a282ff0404484414f86e60edc135813105fa04f407e80b3003a0fa44f886790d96209c1038a2f029e0de40f1824d07ee05fc6ab41e3904e1b2c33c821f1296250c457832b12fe15e4007414f829e12841c68a6d068a092c19f83ab03c6059c5b081e11212040415643e9876e02cc1f483eb86f200f21f4c26b01fa02cc1b98131071a2a541ed85e507f207540f0808b0a1207d427a84ed05962d84257876487cf0f141ea83db028e0fd45178c4b00e60ecc63386f112ca0544457881d03250f1e1148dd486572b1c48f8c5885b303f405982fd0cea0a02130c5090ec105fe1ea81d503c205fa126c3d507f20c1c192874f03c61c243c38132827b075c09e8d2701fa300466882d9034630440068015049a041c6058c0119a230440d18017002a00342028d8d1d9d093607e80b318020e24605413d827a349a0b9c50d02e504f613080b30656218c1f28d6d05fa087c73680fd0166300400e8577027a00241e383db11a204a404081d10a4a16b41078869111e24345cb85ef0be2043c1bc8a950e9638741268bf9179e1c1c64b855100190f1e059813d09f60bf410f80fd1802007450e8d710e021fdc2d485510b1e0f545178c4b07621bec56c8a12827b00742bb82fd043e09ac736804d01fa02cc600860f0cea0f1c4da8a1d03a2149464181f50252083c20687090b5a24ac434890d0caa04f42f7842d009e128c22786a10eae1fd21e3cc01004e343c6b887010dda0f1c3fb43e587a60f7e1bc8a8c87a7308c4e443c78b5215442d543b98b222212195c0b3070a300407e80b306071fd43fb83030b220de4237430399a222343fb426f9102236207ec0fd03af0e2c05941c18b422d820bbca9b004e2a5a0a5c1d504dd04ce250830281fb03f400e82fd10c6052c099817706562f140eb8679061e1b3c1dd8225038206d432d889d1336296c4db8069058608b403388ad115626fc4798ab514de08446c4852501a9098e01381ef045a22b44df8ad911e626444538a7682ef04cc0a5886304c62a6c00e857d05fa1b641dd80fd09f602cc0bb8679152a14140788b0307be07943dd84a10fda2b34487413382960bf443180fd01660074195826102660de40eb8a1f04820e961de8c8683af009c54b83bd004e07bc54b82a9137e29aa099c4fb14ae265c54d89b5026628bc25083d503ca2a544f881d682670ef436c89b5132e295c112811b0f860e7426e88a511562abc0eb889f156a257c54a823b10021fb428285690af217a42f380f1060e2c0c16182bd033e0a3c14b813311be19bc1aa432b81fa13ec059801d180200241958263816630040a580fd001209ac076838d04c607d218ac7e10629052e1d2886301fa052c4ec89db077a007412080b30712268414389bf1399085610a83a2876f37541dac44501650e9607e80b30012300427d801d02962764195cd7104c624bc2de858507be2b642e84315928e1fda157c37106c906e64ab8a1c81fb02cc1c580fc827f0cac1ea84a10372) (ReplayFast.packedGroup 6 0x434026821f121e0ec419a88a5115a22ac4588abf1a7e21b441e88f3156a01fc6838d27170607b400f86350422103c20887790c2200fc0208d99079a14745b68a7910c21dac54a8b9b0249010619a83b101ba15bc27084591a1a225c0ab8d7b130d00fe17e8411081e037400e87c9016600940e48d5f05ba0a741e48b7d0a421384066817b0082055c01f813680ff009400e80b3021a013419a87c905fa34fc55f88b107620d4406e826b0d7e349c5c187fb181e2e6c0f685650b12039c6cc807f025e2a5436686c1024904be1bc8cd119fd049600e87c9016600944cb8a79143a14bc0928b4507f20f141b58395158a0cec0ab407f816600940e481db1abe07ac0be8b4500fe018c15082a505b60034123410d90c6255c54d8cd1198e325a07fc163033103e63ea887c81130224059409185ca041417d4089876e009400e82fd011214ec0f483890702024454080f9023a2dd40868863145e2a544108206812302241bb818a8113022407f8a3d0112053c4318939004a2a0429b816102de0ecc517811d020203cc04883cf193204bc18d82790206050e6c68dda812300940bc408983160dc4431817f175a00940c5837110c605fc0448a2f02c20efc1db81ef05fa087c06d835f11562ad441d88ad107a229455f81ff009a14dc2f284b9028615942c3802d17d21d9433886850e12183c32a86570c6e10b4128840d089a024436a41438972087c026853704d625446c0860f0cea341c31b86bf081a1d94280870902862d9c32a40898a6e0f3c64c8379152a0224417887d04da30920c5c36502fe06e4431417f82c20efc0b740458e22247449089d115fe25140228cb082f3277c481409183960c4c0e7809082df0bf41db8161003a20846434161804a04341bc8160821b043454d4161943e165450f815b8ff6304423740898a6e0f3c64c882f01120a8c43e83a317ba04ba0a8c7dd0379053e01281d8823b27dc18d811c825f1e2c3ef8a18824f15740df411d82be1404255807902ce1012086c595192d040e079817e81cb0c6c62a87df0fba01f45b040e185461a7c1f081bb0745035607981011205034e1518304815731cc0708510813f14942ba88230f7a025c1078869121a25ac1cc80aa812716941dc408d8116020e15183a280df0bf4307801d0e22209473f806f123a248455f8aff128a305c1f186591caa077c086842f094a129c093406799da2a24083406586f202ca01ac291052a278a012c06501660e2401a802505fa019c43c838310c63aa455b822c80cf019c4df806480cf01940498dab00ca024c00e802505fa023433c830f043600d436787110c1e1e64173891d124e248455f88af1142251432c83e30ea2020c12e8191061e0eec074806913d60b0c1ae84a900ce25ec471409380ca02cc5338065016627cc01a8065003a02cc0128825011a0bf4191867901d22db41bc851d141205bc4a9408d876a0192041c86312ae019601a82fd004a1b3c00e8a57132e01943de8821078221bc4b2895f12c222844908883010613746ea821b061e19e404982110686058415e8d890c760da438a80670885020e032801d0f7a009417e80350782208443789611106257c4908965114225644cb8a570d9e29b46ea821b061e19e40498a0313d60b3c1088343057a0da45bc8715053e225444b883111ca020c22c815b1a8e12a2032c0b312aa2a6c04f8019006a265c6ea8863013e137450e83bb05fa009433c830f04362a6c00e80b30d9e20940328a2f0faa289414582bd113a226c490808d1286084472780e501a60d9c252882880cb009418782fd10c60074412811d006a0eec026867904361b3c19a80ed136a036c1708891036a1a3445588b312da019455a87451a76084421f409f806a218c1dd80251baa0c3c17e821b153602cc3678a6d01d2023444e82bd0516035450e809f006a295c4cb80e905fa0094367821b07760c3c046889d0586019c15e89eb1166007419a8c1b051e0a4c50688ab079220ec21f8e1c81ab009418782fd04361b3c43183bb14da03a4046889d057a0a2c4cb8a570166287406a809f945e1f54512408d955e2f0201ac025003a00d441082fd016602344f983bd06f20e1c64389c8811b009400e803510420bf40598dd5074a344201ac0b3006a023469085411272009439e859d058e182c3fb84ad0fa21c0a046c0b3006a24e454d859d058e1fdc6038a71095a123c1984035816602341c1808d006a040c26e8a9b128e027c18a408d806a0074012882505fa02340978323137d04be0598445011b0bf44318225006a137400e8025104a1b3c54d8947153a3754135830f0cf20c8c12281b5113a0af41458a1d025e027c046412f820203cc5e78c21195a242201ac0b3071602cc1b9812f006a299c0978025003a0dcc17e8863044a013441286cf0a4a038c0a7832319060ff4207816f06b61ddc3bd8a37123a249c492892115fe210447989450732333c6868d2d1c2e0d0a0a7c373025e0ed401ac025003a04c417e8863044a209405986cf14ae265c54d8a6d12de14940a78dd5061e320c208840f143a05bc5f0835b1cc200d4199877b066e0f3c3ea83a7146e054448e89211a8e25146958ab082df089436788ad115623cc41d8ab5110634b40a4821106862974176818a829f0bf400e8025104a0c8c6ea412f85fa009409786790769)) (q (ReplayFast.packedGroup 6 0x7c2bc85690aca00f4051801d10461ef41b7802505fa19e40ff837110c6013410f80b506f22a5406480c10d4629fc46b8c03145d0326026801f0af215a400e88230f7a0bf436287e511b2235c4b380b6818300fc17e86791ada007c012801d152a08cc1658b6108fa01f46e840b7843e263c56840b5807e35b400f801d0b5a16d4644837c81470f7c01ec03d07a5027e5b783a112ca089c16f88af03e1025e02a82ad14662d8201eca1f1dca027c0518097007902960ea81e1168a2ae404582a303c60b5a04bc36f003e007441187bd004a0bf41038a2f12fe277c06a80971426148c2da80b50aca02940ea81e1168a022c55c82a3074606040b38aad05a502d617e86790d96087c00f801d10461ef401f80cd12461f9c06780df07da257c414892104210296012853d0239028e1b7835104d6369a001c003016a0d0204fc03f1421024e01f802513ce3344049407380e62ae204bc52b099e390c27e8565081a248a020c88710a2014c188827c807f02cc020802714560bf400f83b70082255c2ec821f003a02cc412809f0aee03a404b852503a2083c1d48869121a25ac6678b97034202940518379007d029602683b11a76328414240a3803a010417e801f012e14941db867912ae1764641840f013e20940e8821f0aee03a4107890d1cba0ff44348ccf1a1a2e5c0d08e17061a25ac4a1804d145e14b43a7830b127e124a04bc09700ca010204fc0b300820de400f83b705fa19e400e88250082255c2ec821f009a025c29280e319060ff4207803f013e0cd41ad88a5115a22ac57f886d11e62ad44bf8d3b1a7a333c6968d2f1629027e0598025145e1f54181403f807e287a04bc0b3181a0102044c7f70b220ad2020c01f007e00740128a9b0082209404440598396185a024c3cf16d5010601f8a9b004a022450e80b30996007c17e804900820edc33c81d101ba15dc00e83a914f228743d885250262265c52b821f041e24ac434890d00ee0c3472e85f1021e06bc2d682bf16d210cc261805919f6297447a885f115e398408b40898d322a5202cc525124e249442088f3122204e427285f1021e066a020c01f003a00fc54d8059104a010202cc01f009214940988025003a1374059803f1536295c1db82fd143a0dc44318ba712de0164517833506b622b445588f3156a02242b98d2d152a334c052888d1a0e1a8c37040898092007c26e803f076e009400e80b3153628741b885250262218c4b782fd174e0164517833506b622b44368ccf009a229457f8d2911e619e46418089081e137c2b2856704ea07540f0808b05ba1f2c4e14089803e137401f83b705fa19e450e80490a4a04c454d801d01660094026821f12de320c107840f10d225ac6678059145e0cd46948d3b06b622b445588f3156a34b469789c280b31f5407c831b04960d141e7827902ce058c14d8c9912122d1403981e100b22d82020c0c1152900fe00f82fd076e00fc00289570bb201044f8842480830bf41db803f12ae176410f8027003e15d400e88230f7a01040f780c90d96248c4ad832b081a25644af89431242388c51b87a10d1218346d689ad0a6603dc21987090d06112a020cbc5007f02cc07689b5076e007c17e8a1d06e2218c4f88a95007e132c1db867101da26d400f80a3003900fe39e801f01da26d4292899714ae0edc2ba801d10461ef426e82fd009a06b410f896f1906025c4ee820f081e104431686c510d2223c4b5809f073216c41248ae711b216d444086850145007e0448d6d0166007c1c480ed003f0bf404480b3004a007c020803f12ae17641bc8387016e039c2b289c9043e00f44d180e30199039e49c80e707e62ae4039811f04aa057c1cd803705a5039e49c807f025902de00e8089016600fc1c3837912ae176402082fd145e312c27180b715a22abc4af874106c902de4ab85d9003a0bf411489a1168e0dea01fc0410166007c49c8025136a375450e803f079e02dc1b88863174e038c0668cd91529033600e87bd05fa208436587e712ca257c457892113c20d6a05bc0b3143a00fc1e7801f127200942b283f900ff02dc5a2403f943a37544da804105fa28bc03f8c7910c6038c476843d114a22b445586bf0d961b1436b88f3156a366401f407f945e28744da8041003a02cc00f8939004a0bf42b28c7910c6038c1d988ed155e257c3a08a950bca12e41fc860701762d0a02ac15f095601f403c816702d22d840a8890880830094059801f10f201041bc83850b3a0b1c3fb87d308dd010601280b3021a038c026893905fa295c6ea8a9b008209ac10f8b83058e28bc0f686bf0ed60cd402a835b14f2229445688ab098a148447b88f3156a2dcc3e584971a0e0d6202ac52f10c1007e05982fd00fe007c0138957070e17641bc89c900aa286a00fc07f0b0202cc012801f05fa26d46ea8a1d01ba0f3c63c8863174e01541df8a9506be20bc66c88ad0546072441e80fa80ff02cc012801f00820de450f8c070faa33442c4815280832a6c50e87d501f20f3c5128d5f07f232641648cc70ff5007e17e80b3145e0edc00f858103ae218c0748055121e10f40f788a5115a22ac35f86c50dae23cc55a8c5306ca0de401fc01d016607fc0ee82fd043e009454a8a790bca0f6425c860f0cea1d9464086e50e12131c137401f945e0edc135801d0f920bf4012887901ba) (ReplayFast.packedGroup 6 0x7fc033801f152a28bc1d98c6712b225944b08aff115e220c69d8d3d13aa0ce450a86a6849b01040e78187023a13445eb80bd03a509260c88247842a0692122c09909fa24ec0648482847f05a40cc402f93f200ba001cc7d000502be0578002847b3654001423b85a2000a11bca0f000508d611e800281430284001423387ae000a009c013000508c66898002845b1edc001400b8016100a114cb3b0005089e5918002844b0c5c001421f847e000a10dc2350005085615b800284272f2c00142119696000a103c5b7000507fe408800283f72ee400141f99452000a0f9cb27000507c6193800283df08c400141ed93de000a008c011000507ae3ff800283d31d5400141e38e9a000a0eecec10005076e374800283b3094c00141d78a4e000a04ac0950005074e63d8002839f338c00141cb95aa000a0e4cdbb000506ce0d98002837f33ac00141bd98c2000a0dcc2ef000506de58d8002836b30fc00141af979a000a0d2c9350005068e6578002833f337c00140a7814e000a0cdca610005064630d8002800f001c001418d95d2000a0c5c6810005061e5698002830b2574001417f9596000a0becae5000505960b2800282f72cb400141758bb6000a0b8c92d000505be502800282c32bac001415b990a000a0abcbe5000503be077800282a7252400141519ad2000a0a7cc7f000502a60548002826f2c740014135992a000a098cbe3000504be6328002824b061c001412384b6000a08fcadd000504765ec8002821b2e7c00140fb9be6000a07ccc5d000503de0058d7681d7002c6a740e98016215a070ccdd00050376005861881ab2c4400140cf931a000a066caa1000503263758002818f191400140c18d1e000a05bc421000502d6005841481471bfc001409f8c82000a04cc6470005025e32480028127187c001406f8c3a000a033c6f30005012e3778002808b08dc00140438832000a020c41d000500fe34b8002807b1a4c001402589ea07ea00fc4d1144d00761388002801718a4001c025007e000c525800b008a30446688017001a00f2005c0030166295c1c489a712ae176452d8a0900ce024a001c0b3007e010c699804301660de4021804b136a0104021809304d6009400e80b301462a6c1b8886302ea1a8400f803f036e20944cb800305fa07440378a79086a148c2da809f079e1f541258c991946068c24c8b610ff205c423086bf0016025c683406f803a007c41282fd012619d4059837110c6087c02680030a06133c3d8852900de1afc04c8a2f121e1f2453d88a48147010c059837110c6024c598806785fa087c001801f135e0072020c0b300860de405980431662265c02182fd004a0074059837110c6024c10f8003007e007c09889af153606dc0338a790a46010404fc04301260bf433c801d003e209401280b306e2218c00180db03a2087c026890f145e229445688ab07620cd41aa88b115fe244455a805305d234f42bd8d2f03e5026601280b3068a0f3c3ea89931932328c0d18a98812f2d5c49240678c66007405983710006007c26780eb018e10cc29480ab0246019a049c3df0165010e01f8d6d003a02cc001801f05fa06e4431804313720d944128097143e0efc6438092812f0094348815a81270bf4001801f003a0efc406809f135d011601287011a05010e4df8a1c80831f5460540038166000c52b8379141100f600a83fa80070094001803d06f2024c2d18c96807b000c01280930b46056a007c5a30ff5000e1c2803d06de007c00e82fd0f7a208c051800f00820dc40018863043e30ec02186cb16a6388a021ca2f0192010601f8d6c80070bf4051800f0cea00743cc801f10461ef401e837110c6000c3658e23040e0112001c2fd014600f41b88863043e0dbc0078675003e0074411800306320ecc5178379004a0dc400f801d152a08cc1658040800707fc012803d06e2218c00f85790ad20bf4051800f0cea00743cc860f10461ef41b786bf0d8a1f9400180c1145d000e17e88d9016e22ac41d88ad1222229457f88b108b2225c419821f007e007c012801d1a7a0cd417486e5162a000c26680530b6a09fc291809880830f3c64c8096801f00f405a800f0146007c00e88230f7a0bf401e836f06e2218c026821f18760354365867912c603343f3832b1222033c06f895f111e250c4b58921008632c41088715105a0634020827b026a069206aca2f019300941b8801f003a032435f8bbb004e08cc16540c9804a03061e78c9906f2025e0528a95012e179408182a70746061416b400f807a003c05ac03f1a65003e060801f0af2028c01e836f05fa0dc4431821f016a03244b9896b115e224c021800e81930bf405a86cb014600f41b88863043e0134060801f003a208c064870d1a5e3a8c49085dd196d032601e82fd06e2218c051836f003e007441180b5040e1b2c2bc8569106622f451783cf004a0dc4431804d003e007441187bd02620de411980c714f203842da86b904920f2c0cf82b0816b0bf4051803d06e2218c10f836f0182007c2bc8569003a208c3de80c906320ecc51780d50c2218d448e8aff06e2218c026801f003a02d4751870906f200941e78c9906e2007c00e8a9504662b8c1658b610206029415640d583fe0bf410f804d003a237c05a88d712e625ac457891f042218d43378ca6819307fc05a80c88183))) (q (q (ReplayFast.packedGroup 6 0x41208575076627b461d828712be082c4d688ef05c605ba031c00102a60644344817f000a006c68e87a1070e1ee400f85d914de13041208063041602742878439155e07b44af86bf075d018e000815315b20e1c34487a10f72007c0c8816f02fa053c21c86bf110a2c4c33583e709ea08142c74055800200bc2ec80550012268c6ba8a1e80ab000401785d90d1206440a9817f0012006c68e89a301c6287c2ba8c6e80370004344819100360d341a58405080e015200dc0010f42064400d83ff05f2005200dc0010d12064400d87dd0fbe07c4627840500ab08d4589401b80021e8418d8bc68013007c5084001948a2554522806300aa2874546800100122e0c54a830f10c6007c5368a57132e006c517807f0d7e04742a48111128101fe50e8a8d04d6015400081d3031600240d98633003e06440c687f3013e162405b8905179e080434d401b83660d1400d4009948a28741bb8055143a2a340008009152a0c3c4318217003e29b40c889b512de149403183bb04ba15dc0e887ef031622b445581b700a60144436883d11e6227c35f8077177a33ec45382bd034e2c3414688e080c705ec0004055840e0002011c939033a32640ff8b610b3601f40cc807f04420152005c3cf068a21f412582590536059c5a28071015e042a000c0ed1536218c50e8a8d04d6007c53689b500161eec0008217077a2f844568aaf11e6257c0118c53165e29e435f86d30866018c54a402390c600041de89b5003e29b450e8a8d042e2f84557895f1156227c45688f3114a23dc3dd878d01e225bc522804d14ae24e405d873d0da60c3c04d87ed057a0b0c12680c500b6159451784ad14f2008c30340018f1603c4522818b143a066c1298a95145e000401280c503fe0582011c5ad052613142908b330046121a019c3cf02b10006431801f12de23b4557895f115a23cc4528aff07661f0c19a80f1136a062c0268a6d14ae387c41086c30da2060c1e188d908b229e446384c51666253405a800101b9002e54d80f110c62874546801f12de29140c58a6d0322025c10b800b179e0d241a281db016e15942c080c7127200cc01b8195091204a404d81271529002e54d8863012e0ef44da801f14da2874546821717c222b447980f112de062c31981910f2a130c005858118a613a453c840d0852027c1198cf5095a1c12005c4c310c60ef44da801f14da2874546821717c222ac44f80f112de29144cb80bb0e7a1b4c187809b057a0b0c012824d00b628bc53c84db12e210ec14982970162008c00540bb831628743198191152a12e407c81b916c2162c2b08d78812f03c44318a1d003e25bc52289b5031629b4319819103362a540bf8bcf0f2a130c04b83bf0b02006c5178971180a03a429083db03ce29e204bc191143a18cc0c5817f179e1e5426180f110c629140cd8a95003e25bc04b8a2f12e203a41ed858f05e602ea074c863143a2a3400f896f11da2abc4af88ab1076229457f88b107660cd44da804d14da295c4cb88211c3e06ac1e184f71c320ba435f88d90cda2c540c680e900a6082c0fb827682ff02dc10f80c6812f06740e1824b03fe059c04b890881e3218c078817f0f160952078ca45136a007c5368d7505d6209c0788a9484ab29144da801f14da094c517807b035a209c16a4253943a18cc0c88a2705e207fc0b08b6082ff064450e8863003e062c4b78a6d0aea076c4da8525148a18cc3ca84c3185e23d445788ed145e006e1e781910c661e540c5801f144a006c5ad817f0f82075a0edcbcf068a02dc517809f0d7e10f20e9c633069234240e9818d09b2076a121c243080a031a127c11f001909361ed84a102820acc51281e70ab20e4c62b41278972062c5ca8d790a5e049a124c34904260262110c2db006e059c0854097816e087c04b419d868a0f3c0ce41fd83662e2c08e87f483cb06cc11041cf83fa0e8a0aacd5f02a902ee49c855901762d140a3812c833f0c9455c807e833712e42f280670ed1061e2c5859b19fd060e0c8852f15ed05ee0d987f703962232044c1b303960222039c7df02d2060c039819282ef067c2d3408f8336062c0d981cb0fee16446278017011d054e05181608233010c04b40f1831614140788153065e0462046c169059a02060f081d51572023200fc01f178a02020b8c5a303c505562508320811f064433583010cc902065228a1d06ee007a031c17b1a1205c200fc9bf003d00be120882502ed007e50e8633049a007c50e802f06a22a6c6ea8a4504d60f6c0c3808f004a020403181ce811f375410b83bd07b6004c3198191039e1afc0f28a95061e209c50b8a2f03160d142508bf302aa023c4a5874f0e120d1c1968666811f128410b88a1011d0556250854b02aa37020f2c24909ea07920c3ca1d003e18cc0c881cf03fe134427a8795179e087c0c34063830e007429b8d091746318c0c28481006e041c49c860a803f295c50e8633049a28740178a9b1baa29144da87bd049e0ef410b801f039e1afc06f882101360c3c06580db167e2a0449c806302bd037e00e8a94803f375410b83bd00261ef44cb804d0c66064441181cf0d7e2edc4ac896512c22bfc457889311062f9c1ab833906be28bc19b80df003e08545dd814905ee32c2127ca1d005e26d454d824f039e06fc0ff424f9baa004c4cb804d0c66064441181cf0d7e) (ReplayFast.packedGroup 6 0xaa4508401f800a17640038d0f007a1ee429e80e106f2090400f80610102372c01d401f800a09042ec80071a1e00f43dc853d01c20de400f83d500c1007e120837900d5001e0028afb0002001c00285d901c210d400f837900020ef43de802f069e1c4436987e912b22bfc24889ad1aea299200fc03d004e010429e8137025e017c04a805d08ba117c2d08142800f00141bc8a1f000a17640038379000200140a5801f005e009c1c3805b145e029404082a3019205a40c081f30b86099401a4007800a0de4002801f005e176400383c501c200043de834f19c2268c5088a1312d62acc70a4007800a1764017801f007e016c517826b00e60004002801f007a001c21a8057004631c42d38c750f2205fc4c44023800a007c01e8023036a0094127810b1352059c1b0402580621f7c43a402380e212ac0af816702d201e400181f1008e2d32003c005003e00f43d181d700f6001c01280230a2a15442d3849f1922047c0428046804700f40138032800f0e8c15381d700461454003851680f72bf40b18169093e1452003c07b036a001c627849f00fa03fa003c2cd0aba156c00383a680f712ac0af816700f2101a039c005003e00bc01e853300d70fe402b80619a3a016e4d1807b1421015e5a2819f02c600941d1812b058a071c2a88176807f00141bc831d000900ce05c8e0d0216021405b802b023e126c22a4025832601cc03e85a68047066425580791b1d007e01e8027008214f40118137003e017a011c001008200f421a8061111208a42d08a33020203cc00481f1080d00164ce838b0002001449c8a9b136a218c01183bd1baa085c0198a950da60c3c1cf867700b629e450e8025007e29b44b78be1149222b4455857f11e620ec44f8b330432339c16180eb1a3201aa01fc4b50a6e2a0406686050c161e4c3c58559095a12ec0c48bc28067008c43189b51baa085c1de804d1272007425c8a6d12de2f8445288ad115623cc41d89fd006628bc19a87c3007e15940168d9900ae07ea01fc00111ee265c30586070a3a14bc2d6898114f2382c40584c502262534238899f0c9a194c6184033818206741a2803f0066018c5b0405794f2042458140238002218c02689b514ae265c02b807f14da25bc54a8dd50cee27f40118a2f066a23b445688ab11e6020c3e188a51076016c1ed8a79025a13142908b33060e2534238898101d618542f04083800223b4557895f115a23cc1d983350cee01343de88211b52035c117856d0afe22c457f888f0356222c70c866d11b223a4463890701d605b2011c3cf004501fe060819a80af010429b8a81044e140402b84f8800b28741bb80048073084c122400587160012005cb0304c2022a002c001000a002c50e807f132e295c54d89b510c628bc01c8a8d0aea038c2928be7180a32845f7843d114a131c26288690d921b74549820d1562219402882830276073408b407f943a002c00284dd153626d44318a2f035a15d408d8da90d7e209c54a85e501820f6c3b083f90a12052a005c00500162a6c4da886300fe0d146ba82eb104e12841a38141152a315c155814b006501fe43183bd136a35d40568827152a04fc1c640638f1203e201fc3cf068a08ac3ee818f10e6289414d8c57176900c60b4823f006212aa005c00509ba00fc1e7819d193207fc5b080a50086002c3c4823702ca026448483f902ce073a01fc38d007e0c7c10d801f01ca053c5b087df02d2018c1e8808280c7000401f82691aa20a240b5805d121100d60f081d502962ae45a280d2800b0014536401f843600fc0518118800b2554002401b8f060022002c4b3003e2a6c4318a8d000a024c00d821700ca018c51783cf033a00d411581c080cb024c4138823152a03e40d28215096a031426881d880c72754557895f0f860ef450b87e9152a1afc0d2403582462a34002801b042e0ef40498013136a295c020819d00ca018c0658b6106be03e44558aaf152a20ec44f888312be1b4c413830f1192226470c8e2f11aa0b0a002ca8d020608a400283bd042e00d42b285a114662d840378063145e30ec41382471529018e000806f151a0d141e787dd10e6018c0d284b500d30e7c54a4035951a001410b81030452010403284ff145e1e3c2688d8d13aa00d45578a9512be209c27940058206010400285650b4228cc0ff8b6100de08ec2318099034a09241ff820b152a28bc4138c3a80cb0f3c27f815b0f0a018e000824b0376080a01ac175034900a61e78c98803f12cc1c6401b812601040f78165034602642688a33152a1afc04684ff104e28bc065802880131e243c8806f1785001627f878509fe24dc3c7878b09a236340fc823b01462f0a000c001000a00043d0868900361ee428e83830bb2081c00f838706f236ac2a28191011e0eec73680090aee06dc5f78ca10d7e21a44bf89a3071e07445cb8445042e0c3c4a98ccf01b222b4455883d11e6227c5de840109d634b403482bd034e00d2004c00106f2002200dc001000a00041c1801a806b02d401a85e0803700041bc801a80ab0744239401b8002176400d8009143e00046d5805504820efc14389a28037006c03280008037000400d80050706000200dc001000a015400d8daa80ab0e24000401b8036002450f80010bb209046ba89a28037000402a8ad90d1217640c8815302fe006c68e8063143e)) (q (ReplayFast.packedGroup 6 0x972004c001000a00240bd800714da15dc4da8525040e218c1dd804d03a227ec52b850300162a5450e83db151a03f433b821704ba04746508bef159222b4505892b10d2014441e8a2f00b22e5a005c4b7000a06cc02580c10029001e0008005001205ec10381b3000e295c4da8863152a07441dd80db001629e42918a1d1baa0f6c0948013042e09746e58ac9114a22b44558c5f00a2014c436883b145e04e40a4820d04a22af2005c0410366133c0918229096e126409280bd019d002600280090016003c53c89b510c629b44538a1d11ea2a34457825d040d002e00480050a0628743d888d110c62a34536896f04d6003c0058a95104a004400088250aee07442928a57132e11ec252886711d6242c07b807701a2230c0d0885d022d004600085770a4a0c34235890d021e2fbc0248a8e801f05ec002400b814e0012004c001000a001c50e8009152a20944cb8a5714f226d44318a8d0b6a148c00581d101b6003c57c85f50aca11ec0f188a504b9003e00086770a4616d441287111216245457f8437065221045df849104a204546ae87c9127d002e0008a8d02e2003c18786bf023a2c140ce8c9a801301040d984cf024608a43d885290b1a167c0558009189e1e54092803700e9001e0208005018206cc02585e3013e0ae400d4005800a001c005803d0a6215041c3838906f2353407783830bb2287c1a788211422216c4d185211425002e54d899d12aa00440038005003a26d44318a6d13f60efc2c0800b152a29b4431801f14f2287429084c5149212d460286d3145e0554250887c803f14bc12f84b7007633dc5178147087a03f40f386bf0da61e24062823700860594484821d1439002e0028863002226d44fd8a6d000e007403f84b90182048445688f318a629e4297825f109233dc300802d001500760008011000e00143cc87bd003e0074410899714ae26d44318a6d13f60efc626895912ca2afc57f88af19c2222c6ea81b10cee020c28c84410ef622ec01083ca803b1ef40088007000a26d454a886314da27ec03f84b9024222b455788f312be314c5978a790d7e14bc424801c803f0044002858114d9007658181fa802300040038041037e14dc00f8435004a0dfc008801d0b2603145b0806f0262041407a84f11546366c09a8225013212d435986ad0142099c0438e69008e158c2fd844c803b0dfc29b81bf008207a461e818501221e3c3c9878b09a6055c0828151003a009c2568016804f1134500860a803b000435986ad041207d42c283dd04cd00460008027003e10d40038537004a0dfc0548671003a06fc0208005005200ac2b28593152a1c4400886d3006100ae0008007004e007c21a8537004a0dfc0548671008200140f480910f1e089c06f81eb07820c3c1a940279b4a0096000801f086a001c00e81bf0082001401280270aca164c4318a95136a03145b080db00de00ac278802f01321ab40fa8a1c805f02f406784b5143900ae0008537003a06fc02081dd1c621e4c269802b0da610f451783d5038a04ca015ce3100de00e2013c0070a6e06fc020800503d230f40c2878f0f16134c083802b006e33f42268099028e12b42338584804b000400f8435000e375400e81bf000a1ef401480250aca164c4318baf004d00960008537003a06fc02081e9030a134c083802b089a12b41f7823b078201a200fc001000e14dc00e81bf008200142678123045208f42b28025005200bc6e680f50006007c58c80df0e2219dc0f58011006318941878db6802300445b0402f80521ef411480cb024615946ea802710c500a64108a94804f0efc3f58c6f12ca22bc4a98b61145e00a450e40258a6e133c11e81bf029a097c25b8cf7189e051c11c4007800e0e240128afb000d009600389f3000a001c12083bf004a0384013837910aa2842013ca65055226b2012c0010046038421a4023870e04da003c99d000d00563d98147075a002a003c9551536001c00284b3002a26d44318a6d143a0efc0568145096a128401d8dcb04950056000857d008226d443189d914f207441df80db0a461a2c50e84b507b6008c4138065152a030400a821704ba2b24456804f1222088c25184af0bde03142044015818201040d785e501aa019c10f810d0ed21d843d989090f1212bc284808b0b1e150c00a402381b615f40368c6f121a28bc57084a10b5a04a2003ca9b12aa001a00fc0450379001e0028a1d000e218c1df89b514da0a1c056882707b603f454a821501821ecc005850d0252018c0624007943a001409182290a52032c1ba8863136a37540038953042e2abc4d7895f07b6196c54a80c101fa0e4410a88a9192203ec02340078002001411480cb143a1ec44318dd5002626d452b89970a52048c0038a95104e07245178345079e31d41c88469003e12840ae83a710ea05ca00fc0010afa0efc41386bb12d60134406871112ca077c45780c2800f00041df804d0452032c29480410182019c06a80fb021a082c083860d06be26bc45283db157e02fa002c005071200140038379143e000401e854106f20e1c1c185d9069e353400f83bd073e272200fc03d0a820de41c380ef070617641a782310f0e1e0c6a6817f139225fc50489a31422038c0418a2f02f2039c1ff8186800f00141c1800506f2287c00285d9000e343c01e87b90a7a0de400f83bd1346) (q (ReplayFast.packedGroup 3 0x22b44558a1311e620ec29084c509ce38f413f40038002001c2ec800501c210d410383790712008c0078011070e04f40018e6d0aee268c12e88ad0352284a001c007000a0e1c6878207007a0de40d980890fee072c383822d0b22003400180170485004600080070bb2003c070838900160de43888825032e272400889a300aa284a008c001000e00141c4800b0cee081c10b800f03661fd43fb81cb0e0e08442b28591101e250c29280e3041d003e000800701c210d41c4802314cd002e1c78007933a001c0fe800480130064002400792aa0014103817b000e26d44318a6d13f615dc0048a79143a366454688f5115e) (ReplayFast.packedGroup 1 0xb3000e0e0c0008007000a038421a8207007a0de41c485d9000621e40f280090a8227ec0058a1107ca085c187867704ba)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h58 h60 h92 h94 h100 h122 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3231,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z4032,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2482 u128 128)⟩,⟨⟨(R Z296 u69 69),Z3477,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u92 Z1001 92),(R Z4150 u60 60),(R u92 Z1001 92),(R u92 Z1001 92)⟩,(R u101 Z1934 101),(R u100 Z2676 100)⟩,⟨⟨Z484,Z3733,Z484,Z484⟩,(R u71 Z1174 71),(R Z2169 u122 122),Z2799⟩,⟨⟨Z680,(R Z3906 u27 27),Z680,Z680⟩,(R u92 Z1432 92),Z2348,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3266,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z880,(R Z4049 u27 27),Z880,Z880⟩,(R u100 Z1754 100),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z362 71),Z3534,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1050,(R u101 (R u71 Z2000 71) 101),Z2695⟩,⟨⟨Z532,Z3778,Z532,Z532⟩,Z1220,Z2227,Z2834⟩,⟨⟨(R u7 Z710 7),Z3940,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1493,Z2373,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,(R Z4074 u32 32),Z910,Z910⟩,(R u100 Z1854 100),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z424 65),Z3620,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1101,Z2061,Z2754⟩,⟨⟨(R u92 Z578 92),Z3826,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u121 Z1270 121),(R u100 Z2266 100),Z2862⟩,⟨⟨(R u71 Z748 71),Z3970,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1520,Z2412,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z188,Z3425,Z188,Z188⟩,⟨Z964,(R Z4126 u60 60),Z964,Z964⟩,(R u101 Z1898 101),Z2637⟩,⟨⟨Z455,Z3689,Z455,Z455⟩,(R u7 Z1137 7),Z2128,Z2777⟩,⟨⟨Z626,Z3877,Z626,Z626⟩,Z1322,(R u101 Z2322 101),(R Z2907 u128 128)⟩,⟨⟨Z798,Z4001,Z798,Z798⟩,Z1590,Z2439,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3235,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z4036 u27 27),Z859,Z859⟩,(R u101 (R u65 Z1703 65) 101),(R Z2486 u128 128)⟩,⟨⟨(R u71 Z330 71),Z3501,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1019,Z4154,Z1019,Z1019⟩,(R u101 Z1938 101),(R u100 Z2681 100)⟩,⟨⟨Z489,Z3756,Z489,Z489⟩,Z1183,Z2193,Z2806⟩,⟨⟨Z687,Z3913,Z687,Z687⟩,(R u92 Z1439 92),Z2358,(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z61,Z3317,Z61,Z61⟩,⟨Z887,Z4056,Z887,Z887⟩,Z1758,Z2541⟩,⟨⟨(R u71 Z367 71),Z3566,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1058,(R Z2033 u36 36),(R u37 Z2716 37)⟩,⟨⟨Z541,Z3784,Z541,Z541⟩,Z1224,(R u100 Z2251 100),Z2841⟩,⟨⟨(R u7 Z719 7),Z3947,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1497 u94 94),Z2377,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3372,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R Z4078 u32 32),Z915,Z915⟩,(R u100 Z1859 100),(R Z2593 u122 122)⟩,⟨⟨Z436,Z3641,Z436,Z436⟩,Z1106,(R u57 Z2074 57),Z2762⟩,⟨⟨(R u92 Z588 92),Z3830,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u121 Z1277 121),Z2276,Z2875⟩,⟨⟨Z758,(R Z3982 u27 27),Z758,Z758⟩,Z1569,Z2420,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z267,Z3433,Z267,Z267⟩,⟨Z969,Z4134,Z969,Z969⟩,Z1905,Z2643⟩,⟨⟨Z459,Z3703,Z459,Z459⟩,(R u7 Z1145 7),(R Z2142 u58 58),Z2784⟩,⟨⟨Z635,Z3881,Z635,Z635⟩,(R u92 Z1372 92),Z2332,(R Z2911 u128 128)⟩,⟨⟨Z803,Z4008,Z803,Z803⟩,Z1595,Z2451,(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3253,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,(R Z4041 u27 27),Z868,Z868⟩,Z1732,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z337 7),Z3512,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1027,(R Z4159 u60 60),Z1027,Z1027⟩,Z1957,Z2686⟩,⟨⟨Z494,Z3762,Z494,Z494⟩,Z1201,Z2217,Z2811⟩,⟨⟨Z696,Z3925,Z696,Z696⟩,Z1447,Z2365,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3322,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R Z4065 u32 32),Z897,Z897⟩,(R Z1788 u36 36),Z2553⟩,⟨⟨Z387,Z3589,Z387,Z387⟩,(R Z1072 u69 69),(R u100 Z2050 100),(R u101 Z2734 101)⟩,⟨⟨Z546,Z3793,Z546,Z546⟩,Z1233,Z2255,Z2850⟩,⟨⟨(R u7 Z725 7),Z3954,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1506,Z2385,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z155,Z3384,Z155,Z155⟩,⟨Z924,Z4090,Z924,Z924⟩,(R u100 Z1868 100),Z2606⟩,⟨⟨Z444,Z3647,Z444,Z444⟩,Z1121,(R u121 Z2096 121),Z2767⟩,⟨⟨Z599,Z3854,Z599,Z599⟩,Z1288,(R u101 Z2304 101),Z2882⟩,⟨⟨Z771,Z3992,Z771,Z771⟩,Z1581,Z2430,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z285,Z3443,Z285,Z285⟩,⟨Z977,Z4140,Z977,Z977⟩,(R u37 Z1910 37),Z2647⟩,⟨⟨Z472,Z3712,Z472,Z472⟩,(R u71 Z1158 71),Z2150,Z2791⟩,⟨⟨Z644,Z3885,Z644,Z644⟩,(R u92 Z1421 92),Z2339,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z814 1),Z4015,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1605,Z2458,Z3192⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3260 u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,(R Z4045 u27 27),Z876,Z876⟩,(R u100 Z1750 100),Z2511⟩,⟨⟨(R u7 Z342 7),Z3525,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1034,Z4164,Z1034,Z1034⟩,(R u37 (R u7 Z1974 7) 37),(R u100 Z2690 100)⟩,⟨⟨Z520,Z3773,Z520,Z520⟩,Z1212,Z2221,Z2824⟩,⟨⟨(R Z702 u94 94),(R Z3934 u60 60),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1485,Z2369,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z906,(R Z4070 u32 32),Z906,Z906⟩,(R u100 Z1846 100),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z415 65),Z3608,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1076,(R u100 Z2054 100),(R u101 Z2745 101)⟩,⟨⟨(R Z569 u28 28),Z3816,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1245 57),Z2261,Z2857⟩,⟨⟨(R u71 Z740 71),Z3959,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1510,Z2392,(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3390,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z950,(R Z4098 u60 60),Z950,Z950⟩,(R u37 (R Z1888 u5 5) 37),Z2618⟩,⟨⟨Z451,Z3665,Z451,Z451⟩,(R Z1127 u94 94),(R u121 Z2109 121),Z2771⟩,⟨⟨Z609,Z3873,Z609,Z609⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2313 101),Z2888⟩,⟨⟨Z790,(R Z3996 u60 60),Z790,Z790⟩,Z1585,Z2435,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z290,Z3451,Z290,Z290⟩,⟨(R Z992 u28 28),(R Z4144 u60 60),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 Z1914 37),Z2660⟩,⟨⟨Z479,Z3718,Z479,Z479⟩,(R u71 Z1167 71),(R Z2164 u122 122),Z2795⟩,⟨⟨Z657,Z3898,Z657,Z657⟩,(R u92 Z1427 92),Z2343,(R u57 Z2926 57)⟩,⟨⟨Z833,Z4024,Z833,Z833⟩,(R (R Z1656 u94 94) u128 128),Z2462,(R (R Z3209 u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3232,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4033,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 (R u1 Z1678 1) 37),Z2483⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3483,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u92 Z1004 92),Z4151,(R u92 Z1004 92),(R u92 Z1004 92)⟩,(R u101 Z1935 101),Z2678⟩,⟨⟨Z485,Z3738,Z485,Z485⟩,(R u71 Z1175 71),Z2170,Z2802⟩,⟨⟨Z682,Z3908,Z682,Z682⟩,(R u92 Z1433 92),Z2349,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3267,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z881,(R Z4050 u32 32),Z881,Z881⟩,Z1755,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z364 71),Z3550,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1051,Z2011,Z2700⟩,⟨⟨Z535,Z3780,Z535,Z535⟩,Z1221,Z2230,Z2836⟩,⟨⟨(R u7 Z713 7),(R Z3943 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1494 u94 94),Z2374,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,(R Z4075 u32 32),Z911,Z911⟩,(R u100 Z1855 100),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z427 65),Z3632,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1102,Z2064,Z2755⟩,⟨⟨Z583,Z3827,Z583,Z583⟩,(R u121 Z1271 121),(R u100 Z2267 100),Z2863⟩,⟨⟨(R u71 Z749 71),Z3971,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1524 u32 32),Z2414,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z247,Z3427,Z247,Z247⟩,⟨Z966,(R Z4127 u60 60),Z966,Z966⟩,(R u101 Z1899 101),Z2639⟩,⟨⟨Z456,Z3691,Z456,Z456⟩,(R u7 Z1139 7),(R Z2138 u58 58),Z2780⟩,⟨⟨Z628,Z3878,Z628,Z628⟩,(R u92 Z1328 92),Z2325,Z2908⟩,⟨⟨Z799,(R Z4002 u32 32),Z799,Z799⟩,Z1591,Z2440,Z3174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3236,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R Z4037 u27 27),Z864,Z864⟩,(R u101 (R u65 Z1704 65) 101),(R Z2487 u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3505,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1023,(R Z4155 u60 60),Z1023,Z1023⟩,(R u101 Z1939 101),Z2682⟩,⟨⟨Z490,Z3758,Z490,Z490⟩,Z1189,Z2194,Z2807⟩,⟨⟨Z689,Z3914,Z689,Z689⟩,(R u92 Z1441 92),Z2359,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z891,Z4059,Z891,Z891⟩,Z1763,Z2544⟩,⟨⟨(R u71 Z368 71),Z3568,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1060,(R Z2034 u36 36),Z2722⟩,⟨⟨Z543,Z3786,Z543,Z543⟩,Z1226,Z2252,Z2843⟩,⟨⟨(R u7 Z720 7),Z3951,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1498 u94 94),Z2379,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3375,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z4085,Z916,Z916⟩,(R u100 Z1865 100),Z2594⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,Z1109,(R u57 Z2076 57),Z2764⟩,⟨⟨(R u92 Z591 92),Z3832,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u121 Z1279 121),(R u37 Z2278 37),Z2879⟩,⟨⟨Z759,(R Z3984 u32 32),Z759,Z759⟩,(R (R Z1574 u27 27) u32 32),Z2421,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3434,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z970,Z4136,Z970,Z970⟩,(R u37 Z1906 37),Z2644⟩,⟨⟨Z460,Z3707,Z460,Z460⟩,(R u7 Z1146 7),(R Z2143 u58 58),Z2786⟩,⟨⟨Z637,Z3882,Z637,Z637⟩,(R u92 Z1373 92),Z2333,(R u57 Z2919 57)⟩,⟨⟨Z804,Z4011,Z804,Z804⟩,Z1597,Z2452,(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3257,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z869,(R Z4042 u27 27),Z869,Z869⟩,(R Z1734 u36 36),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z338 7),Z3515,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1028,Z4160,Z1028,Z1028⟩,(R u37 (R u7 Z1962 7) 37),(R u100 Z2687 100)⟩,⟨⟨Z497,Z3763,Z497,Z497⟩,(R Z1206 u32 32),Z2218,Z2813⟩,⟨⟨(R Z699 u94 94),Z3926,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1469,Z2366,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3324,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,(R Z4066 u32 32),Z899,Z899⟩,(R u100 Z1799 100),Z2560⟩,⟨⟨(R u1 Z398 1),Z3593,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1073 u69 69),Z2051,(R u101 Z2736 101)⟩,⟨⟨Z547,Z3794,Z547,Z547⟩,Z1235,(R u100 Z2257 100),Z2853⟩,⟨⟨(R u71 Z733 71),Z3956,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1507,Z2386,Z3050⟩⟩,⟨⟨⟨Z158,Z3385,Z158,Z158⟩,⟨(R Z938 u27 27),Z4091,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u100 Z1869 100),Z2610⟩,⟨⟨Z446,Z3651,Z446,Z446⟩,(R Z1123 u94 94),(R u121 Z2100 121),Z2768⟩,⟨⟨Z602,Z3861,Z602,Z602⟩,Z1293,(R u101 Z2307 101),Z2884⟩,⟨⟨Z776,Z3993,Z776,Z776⟩,Z1582,Z2432,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z287,Z3445,Z287,Z287⟩,⟨Z980,Z4141,Z980,Z980⟩,(R u37 Z1911 37),Z2648⟩,⟨⟨Z473,Z3713,Z473,Z473⟩,(R u71 Z1161 71),Z2152,Z2792⟩,⟨⟨(R Z647 u69 69),Z3886,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1424 92),Z2340,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z817 1),(R Z4017 u27 27),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u92 Z1637 92),Z2459,(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3261 u128 128),Z35,Z35⟩,⟨Z877,(R Z4046 u27 27),Z877,Z877⟩,(R u100 Z1751 100),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z343 7),Z3528,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1044 u5 5),(R Z4165 u60 60),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u101 (R u71 Z1988 71) 101),Z2691⟩,⟨⟨Z522,Z3774,Z522,Z522⟩,Z1215,Z2222,Z2829⟩,⟨⟨(R Z703 u94 94),Z3935,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1487,Z2370,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,(R Z4071 u32 32),Z907,Z907⟩,(R u100 Z1848 100),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z418 65),Z3609,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1086,(R u100 Z2055 100),(R u101 Z2746 101)⟩,⟨⟨(R Z570 u28 28),Z3818,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1253 57),Z2262,Z2858⟩,⟨⟨(R u71 Z742 71),(R Z3963 u27 27),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1517,Z2404,Z3105⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3408,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z956,Z4099,Z956,Z956⟩,(R u101 Z1890 101),Z2619⟩,⟨⟨Z452,Z3666,Z452,Z452⟩,(R Z1128 u94 94),Z2112,Z2772⟩,⟨⟨Z612,Z3874,Z612,Z612⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2316 101),Z2889⟩,⟨⟨Z794,Z3997,Z794,Z794⟩,Z1586,Z2436,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z291,Z3454,Z291,Z291⟩,⟨(R Z994 u28 28),Z4145,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1915 37),(R (R Z2668 u36 36) u60 60)⟩,⟨⟨Z481,Z3719,Z481,Z481⟩,(R u71 Z1169 71),(R Z2166 u122 122),Z2796⟩,⟨⟨Z675,Z3902,Z675,Z675⟩,(R u92 Z1429 92),Z2344,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z840 65),Z4025,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1659,Z2463,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3233,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z851 65),(R Z4034 u27 27),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2484 u128 128)⟩,⟨⟨(R u71 Z320 71),Z3488,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1005 92),Z4152,(R u92 Z1005 92),(R u92 Z1005 92)⟩,(R u101 Z1936 101),(R u100 Z2679 100)⟩,⟨⟨Z486,Z3746,Z486,Z486⟩,Z1177,Z2183,Z2803⟩,⟨⟨Z683,(R Z3909 u32 32),Z683,Z683⟩,(R u92 Z1437 92),Z2353,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3272,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z4052,Z882,Z882⟩,Z1756,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z365 71),Z3563,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1053,Z2025,(R u37 Z2703 37)⟩,⟨⟨Z538,Z3782,Z538,Z538⟩,Z1222,Z2236,Z2837⟩,⟨⟨(R u7 Z714 7),(R Z3945 u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1495 u94 94),Z2375,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3353,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z912,(R (R Z4076 u32 32) u60 60),Z912,Z912⟩,(R u100 Z1856 100),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z428 65),Z3633,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1103,(R u57 Z2067 57),Z2758⟩,⟨⟨(R u92 Z586 92),Z3828,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u121 Z1274 121),(R u100 Z2269 100),Z2869⟩,⟨⟨(R u71 Z751 71),(R Z3977 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1553,Z2415,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z261,Z3430,Z261,Z261⟩,⟨Z967,Z4132,Z967,Z967⟩,(R u101 Z1901 101),Z2641⟩,⟨⟨Z457,Z3694,Z457,Z457⟩,(R u7 Z1141 7),(R Z2140 u58 58),Z2781⟩,⟨⟨Z629,Z3879,Z629,Z629⟩,(R (R Z1339 u94 94) u122 122),Z2329,(R Z2909 u128 128)⟩,⟨⟨Z800,Z4004,Z800,Z800⟩,Z1592,Z2443,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3237,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z865,(R Z4039 u27 27),Z865,Z865⟩,Z1712,Z2488⟩,⟨⟨Z334,Z3506,Z334,Z334⟩,⟨Z1024,Z4156,Z1024,Z1024⟩,(R u101 Z1940 101),Z2684⟩,⟨⟨Z492,Z3759,Z492,Z492⟩,Z1194,Z2195,Z2808⟩,⟨⟨Z691,Z3920,Z691,Z691⟩,(R u92 Z1444 92),Z2361,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,Z4060,Z894,Z894⟩,Z1765,Z2547⟩,⟨⟨(R u71 Z370 71),Z3569,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1064,(R u100 Z2048 100),(R u101 Z2729 101)⟩,⟨⟨Z544,Z3789,Z544,Z544⟩,Z1227,Z2253,Z2845⟩,⟨⟨(R u7 Z722 7),Z3952,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1499,Z2382,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z4086,Z917,Z917⟩,(R u100 Z1866 100),Z2597⟩,⟨⟨Z441,Z3644,Z441,Z441⟩,Z1112,Z2086,Z2765⟩,⟨⟨(R u92 Z592 92),Z3833,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u121 Z1280 121),(R u37 Z2287 37),Z2880⟩,⟨⟨Z765,Z3990,Z765,Z765⟩,(R (R Z1578 u27 27) u32 32),Z2424,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3437,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z971,(R Z4137 u60 60),Z971,Z971⟩,(R u37 Z1907 37),Z2645⟩,⟨⟨Z467,Z3708,Z467,Z467⟩,(R u7 Z1148 7),Z2147,Z2788⟩,⟨⟨Z638,Z3883,Z638,Z638⟩,(R u92 Z1375 92),Z2335,(R u57 Z2920 57)⟩,⟨⟨Z806,Z4013,Z806,Z806⟩,Z1598,Z2456,(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3258 u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,(R Z4043 u27 27),Z873,Z873⟩,(R Z1735 u36 36),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z339 7),Z3521,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1030,(R Z4162 u60 60),Z1030,Z1030⟩,(R u37 (R u7 Z1971 7) 37),Z2688⟩,⟨⟨Z500,Z3764,Z500,Z500⟩,Z1209,Z2219,Z2815⟩,⟨⟨Z700,Z3931,Z700,Z700⟩,Z1470,Z2367,(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z903,(R Z4068 u32 32),Z903,Z903⟩,Z1817,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z405 1),Z3601,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1074 u69 69),Z2052,(R u101 Z2740 101)⟩,⟨⟨Z561,Z3801,Z561,Z561⟩,(R u57 Z1242 57),(R u100 Z2258 100),Z2855⟩,⟨⟨(R u71 Z736 71),(R Z3957 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1508,Z2388,(R u92 Z3088 92)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3386,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z943 u27 27),Z4095,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u100 Z1870 100),Z2615⟩,⟨⟨Z447,Z3661,Z447,Z447⟩,(R Z1124 u94 94),(R u121 Z2102 121),Z2769⟩,⟨⟨Z603,Z3866,Z603,Z603⟩,(R Z1309 u28 28),(R u101 Z2310 101),Z2885⟩,⟨⟨Z787,Z3994,Z787,Z787⟩,Z1583,Z2433,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z288,Z3446,Z288,Z288⟩,⟨Z989,Z4142,Z989,Z989⟩,(R u37 Z1912 37),Z2651⟩,⟨⟨Z476,Z3715,Z476,Z476⟩,(R u71 Z1163 71),Z2156,Z2793⟩,⟨⟨(R Z651 u69 69),Z3895,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1425 92),Z2341,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z823 1),(R Z4019 u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u92 Z1638 92),Z2460,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3262 u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z878,(R (R Z4047 u27 27) u60 60),Z878,Z878⟩,(R u100 Z1752 100),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z344 7),Z3530,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1046 u5 5),(R Z4166 u60 60),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 (R u71 Z1997 71) 101),(R u100 Z2692 100)⟩,⟨⟨Z529,Z3775,Z529,Z529⟩,Z1217,Z2223,Z2830⟩,⟨⟨(R Z704 u94 94),Z3938,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1488,Z2371,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z87,Z3337,Z87,Z87⟩,⟨Z908,(R Z4072 u32 32),Z908,Z908⟩,(R u100 Z1849 100),Z2574⟩,⟨⟨(R u65 Z421 65),Z3610,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1098,(R u100 Z2056 100),Z2748⟩,⟨⟨(R Z572 u28 28),Z3820,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1265 121),(R u100 Z2263 100),Z2859⟩,⟨⟨(R u71 Z745 71),(R Z3965 u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1518,Z2409,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3422,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z958,Z4115,Z958,Z958⟩,(R u101 Z1891 101),Z2620⟩,⟨⟨Z453,Z3668,Z453,Z453⟩,Z1129,Z2117,Z2773⟩,⟨⟨(R Z621 u5 5),Z3875,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1313 u58 58),(R u101 Z2317 101),Z2895⟩,⟨⟨Z795,Z3998,Z795,Z795⟩,Z1588,Z2437,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z293,Z3456,Z293,Z293⟩,⟨(R Z995 u28 28),Z4148,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u101 Z1932 101),Z2674⟩,⟨⟨Z482,Z3722,Z482,Z482⟩,(R u71 Z1171 71),(R Z2167 u122 122),Z2797⟩,⟨⟨Z678,Z3904,Z678,Z678⟩,(R u92 Z1430 92),Z2345,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z843 65),Z4030,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2465,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3234,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R Z4035 u27 27) u32 32),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2485 u128 128)⟩,⟨⟨(R u71 Z321 71),Z3500,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1011 92),Z4153,(R u92 Z1011 92),(R u92 Z1011 92)⟩,(R u101 Z1937 101),Z2680⟩,⟨⟨Z487,Z3752,Z487,Z487⟩,Z1182,Z2191,Z2804⟩,⟨⟨Z685,(R Z3910 u32 32),Z685,Z685⟩,(R u92 Z1438 92),Z2356,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3278,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,Z4055,Z884,Z884⟩,Z1757,Z2537⟩,⟨⟨(R u71 Z366 71),Z3564,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1054,Z2031,(R u37 Z2712 37)⟩,⟨⟨Z540,Z3783,Z540,Z540⟩,Z1223,Z2250,Z2839⟩,⟨⟨(R u7 Z716 7),Z3946,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1496 u94 94),Z2376,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3359,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z914,(R Z4077 u32 32),Z914,Z914⟩,(R u100 Z1857 100),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z431 65),Z3635,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1105,(R u57 Z2070 57),Z2760⟩,⟨⟨Z587,Z3829,Z587,Z587⟩,(R u121 Z1276 121),Z2272,Z2871⟩,⟨⟨Z754,Z3981,Z754,Z754⟩,Z1568,Z2418,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z264,Z3432,Z264,Z264⟩,⟨Z968,Z4133,Z968,Z968⟩,(R u101 (R Z1904 u69 69) 101),Z2642⟩,⟨⟨Z458,Z3696,Z458,Z458⟩,(R u7 Z1143 7),(R Z2141 u58 58),Z2783⟩,⟨⟨Z631,Z3880,Z631,Z631⟩,(R u92 Z1369 92),Z2330,(R Z2910 u128 128)⟩,⟨⟨Z801,Z4007,Z801,Z801⟩,Z1594,Z2447,(R Z3179 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3251,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,(R Z4040 u27 27),Z866,Z866⟩,Z1729,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z335 7),Z3509,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1025,Z4158,Z1025,Z1025⟩,(R u101 Z1941 101),(R u100 Z2685 100)⟩,⟨⟨Z493,Z3760,Z493,Z493⟩,Z1195,Z2201,Z2810⟩,⟨⟨Z693,Z3922,Z693,Z693⟩,(R u92 Z1446 92),Z2362,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,(R Z4062 u60 60),Z895,Z895⟩,(R Z1787 u36 36),Z2551⟩,⟨⟨Z386,Z3570,Z386,Z386⟩,Z1067,(R u100 Z2049 100),(R u101 Z2732 101)⟩,⟨⟨Z545,Z3792,Z545,Z545⟩,Z1228,(R u100 Z2254 100),Z2847⟩,⟨⟨(R u7 Z723 7),Z3953,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1505,Z2383,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨Z921,Z4089,Z921,Z921⟩,(R u100 Z1867 100),Z2600⟩,⟨⟨Z443,Z3645,Z443,Z443⟩,Z1115,(R u121 Z2093 121),Z2766⟩,⟨⟨Z594,Z3841,Z594,Z594⟩,Z1282,Z2299,Z2881⟩,⟨⟨Z769,Z3991,Z769,Z769⟩,Z1580,Z2427,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z284,Z3439,Z284,Z284⟩,⟨Z976,Z4138,Z976,Z976⟩,(R u37 Z1909 37),Z2646⟩,⟨⟨Z470,Z3710,Z470,Z470⟩,(R u7 Z1149 7),Z2148,Z2790⟩,⟨⟨Z641,Z3884,Z641,Z641⟩,Z1393,Z2336,(R u57 Z2921 57)⟩,⟨⟨Z811,(R Z4014 u60 60),Z811,Z811⟩,Z1604,Z2457,(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3259 u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,(R Z4044 u27 27),Z875,Z875⟩,(R u100 Z1749 100),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z341 7),Z3524,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1032,Z4163,Z1032,Z1032⟩,(R u37 (R u7 Z1973 7) 37),(R u100 Z2689 100)⟩,⟨⟨(R Z519 u27 27),Z3769,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1210,Z2220,Z2819⟩,⟨⟨(R Z701 u94 94),(R Z3933 u60 60),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1472,Z2368,Z2999⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z905,(R Z4069 u32 32),Z905,Z905⟩,(R u100 Z1845 100),(R Z2565 u58 58)⟩,⟨⟨Z410,Z3602,Z410,Z410⟩,(R Z1075 u69 69),Z2053,(R u101 Z2742 101)⟩,⟨⟨(R Z567 u28 28),Z3803,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1244 57),(R u100 Z2260 100),Z2856⟩,⟨⟨(R u71 Z739 71),Z3958,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1509,Z2389,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3388,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z947,(R Z4097 u60 60),Z947,Z947⟩,(R u37 Z1876 37),Z2616⟩,⟨⟨Z450,Z3663,Z450,Z450⟩,(R Z1126 u94 94),(R u121 Z2106 121),Z2770⟩,⟨⟨Z605,Z3868,Z605,Z605⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),Z2886⟩,⟨⟨Z788,Z3995,Z788,Z788⟩,Z1584,Z2434,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z289,Z3449,Z289,Z289⟩,⟨(R Z991 u28 28),Z4143,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 Z1913 37),Z2654⟩,⟨⟨Z477,Z3716,Z477,Z477⟩,(R u71 Z1165 71),Z2161,Z2794⟩,⟨⟨Z652,Z3896,Z652,Z652⟩,(R u92 Z1426 92),Z2342,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z827 1),Z4021,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u92 Z1649 92),Z2461,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3263,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z879,(R Z4048 u27 27),Z879,Z879⟩,(R u100 Z1753 100),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z361 71),Z3531,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1049 u5 5),Z4167,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 (R u71 Z1999 71) 101),(R u100 Z2693 100)⟩,⟨⟨Z531,Z3776,Z531,Z531⟩,Z1219,Z2224,Z2833⟩,⟨⟨Z705,Z3939,Z705,Z705⟩,Z1489,Z2372,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3338,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z4073 u32 32),Z909,Z909⟩,(R u100 Z1850 100),Z2586⟩,⟨⟨(R u65 Z422 65),Z3613,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1099,Z2057,Z2753⟩,⟨⟨(R u92 Z575 92),Z3823,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u121 Z1268 121),(R u100 Z2264 100),Z2860⟩,⟨⟨(R u71 Z746 71),Z3967,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1519,Z2411,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3424,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z961,Z4118,Z961,Z961⟩,(R u101 Z1892 101),Z2632⟩,⟨⟨Z454,Z3670,Z454,Z454⟩,(R u7 Z1135 7),Z2122,Z2776⟩,⟨⟨(R Z625 u5 5),Z3876,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2320 101),(R Z2906 u128 128)⟩,⟨⟨Z796,(R Z4000 u27 27),Z796,Z796⟩,Z1589,Z2438,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3458,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z996 u28 28),Z4149,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u101 Z1933 101),Z2675⟩,⟨⟨Z483,Z3724,Z483,Z483⟩,(R u71 Z1172 71),(R Z2168 u122 122),Z2798⟩,⟨⟨Z679,(R Z3905 u27 27),Z679,Z679⟩,(R u92 Z1431 92),Z2346,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z845 65),(R Z4031 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2468,Z3226⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
