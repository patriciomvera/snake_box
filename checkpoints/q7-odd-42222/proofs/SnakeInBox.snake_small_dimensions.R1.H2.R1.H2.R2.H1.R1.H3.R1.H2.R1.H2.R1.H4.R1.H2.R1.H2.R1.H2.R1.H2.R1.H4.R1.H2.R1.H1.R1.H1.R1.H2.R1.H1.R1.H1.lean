import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2482633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138551887888456) (lf 155653) (lf 155653)) (lf 16040583343) (lf 14832853147) (lf 68727664902236)) (node (lf 2214731785) (lf 106115691405487) (lf 9371954918371161129118) (lf 3326235)) (node (lf 120409073885339) (lf 468414498119122952) (lf 7047274537) (lf 1695751)) (node (lf 441380254091886627) (lf 101553310987325458780586000) (lf 140203773485231) (lf 12483739706))) (node (node (node (lf 4630585349) (lf 125358553464916) (lf 4630585349) (lf 4630585349)) (lf 3288670225) (lf 53332555767837) (lf 572024230805094494)) (node (lf 3025491222364862709779) (lf 35738221944865) (lf 9445746397716005191840) (lf 3227973)) (node (lf 120957017759898) (lf 12175328519692063703106) (lf 128108608430249) (lf 85772107743256)) (node (lf 25841275035683) (lf 46734814781461) (lf 1007715) (lf 13087752250))) (node (node (node (lf 22541666164741) (lf 138553901154406) (lf 22541666164741) (lf 22541666164741)) (lf 1384601) (lf 139103053766813) (lf 141304358772929)) (node (lf 47830433718291) (lf 1859779) (lf 486445941139456068) (lf 3342673)) (node (lf 14966579355) (lf 6241755205) (lf 15772442795) (lf 139648178307096)) (node (lf 468400752277372936) (lf 531472590289027094) (lf 974951) (lf 116561118134336))) (node (node (lf 253959) (lf 4362575901) (lf 53332690034719) (lf 3227913)) (node (lf 13745371906056) (lf 8412634141899923931268) (lf 131407277777063) (lf 10201653272)) (node (lf 53330676293657) (lf 778319) (lf 8389501005) (lf 139648446742556)) (node (lf 7315365937) (lf 123709622493385) (lf 8523833451) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 14362001487) (lf 1204357) (lf 1204357)) (lf 401455) (lf 14698569883) (lf 68726725247036)) (node (lf 5436088337) (lf 105015911309471) (lf 53332555735073) (lf 3227943)) (node (lf 1286173) (lf 128106595147973) (lf 860261) (lf 14228185172)) (node (lf 11476983971) (lf 5704933395) (lf 7449976913) (lf 13423263816))) (node (node (node (lf 1155205) (lf 123159664394326) (lf 1155205) (lf 1155205)) (lf 3959840803) (lf 68725718556749) (lf 572022031244836926)) (node (lf 115459056910483) (lf 35738154827808) (lf 7181475939) (lf 3227975)) (node (lf 4228128799) (lf 1925325) (lf 7449976939) (lf 105563317338136)) (node (lf 10847144907794593103878) (lf 46734747664404) (lf 811059) (lf 116560715481146))) (node (node (lf 40134926082057) (lf 67624193466427) (lf 139103322218701) (lf 141304291655872)) (node (lf 118207768879251) (lf 46734143692805) (lf 15906676963) (lf 3244383)) (node (lf 35736342749213) (lf 7315496973) (lf 8389501035) (lf 105563585773596)) (node (lf 1400875) (lf 9076798002144061571270) (lf 7986798679) (lf 126456722931776))) (node (node (lf 1187975) (lf 1564735) (lf 69825364451415) (lf 3211535)) (node (lf 14563942553) (lf 98531217785703672605851654) (lf 9076870068535266394278) (lf 11275395112)) (node (lf 106113677910173) (lf 1827023) (lf 138554371817676) (lf 11274838056)) (node (lf 59377654775820) (lf 1008925627905638600) (lf 8255135803) (lf 15436636262)))) (node (node (node (node (lf 1335431) (lf 15301640271) (lf 1335431) (lf 1335431)) (lf 4362477609) (lf 53332555817045) (lf 140754468946156)) (node (lf 14027071633) (lf 140200551833775) (lf 53332488618016) (lf 3244331)) (node (lf 33537319477269) (lf 8560262142083443753096) (lf 7047258153) (lf 15033491552)) (node (lf 15369314467) (lf 14698586323) (lf 60480388137008) (lf 14362787926))) (node (node (node (lf 73735) (lf 139652339056726) (lf 73735) (lf 73735)) (lf 16577454263) (lf 105180088500219139439820828) (lf 9445881521099734106334)) (node (lf 15944596496389) (lf 1597507) (lf 7181459491) (lf 3195211)) (node (lf 6375596055) (lf 1925315) (lf 7181459499) (lf 10201194520)) (node (lf 127005875364007) (lf 120960776315090) (lf 2023651) (lf 126456320278586))) (node (node (lf 5167620109) (lf 137451705688218) (lf 121510330736797) (lf 3195139)) (node (lf 118209782210711) (lf 97926681079912863791333380) (lf 1062977070778040516) (lf 3211631)) (node (lf 53330676293663) (lf 15906480325) (lf 8389501029) (lf 10469629980)) (node (lf 7181131819) (lf 9076798002144061472918) (lf 16577781975) (lf 13423370312))) (node (node (lf 1433735) (lf 69823350956079) (lf 105785658223678075989245982) (lf 3326223)) (node (lf 50031738707987) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 12483354682)) (node (lf 123705863938193) (lf 5436448841) (lf 7449960495) (lf 13892911144)) (node (lf 4228243495) (lf 1008925627771322520) (lf 16980598971) (lf 17047249022)))) (node (node (node (node (lf 873787397950718084) (lf 16913129596) (lf 873787397950718084) (lf 873787397950718084)) (lf 532529) (lf 51133398294557) (lf 2089087)) (node (lf 1812111379) (lf 1581121) (lf 141302345474265) (lf 3309887)) (node (lf 3394471141484863324172) (lf 876621) (lf 7047028777) (lf 16912449543)) (node (lf 15369314437) (lf 14698569875) (lf 59380607877168) (lf 16912924796))) (node (node (node (lf 1237127) (lf 139653010145376) (lf 1237127) (lf 1237127)) (lf 1499289) (lf 139103322218715) (lf 9445881518900173848766)) (node (lf 10182728842672787832836) (lf 811075) (lf 15504007331) (lf 3342667)) (node (lf 12819112095) (lf 5436448837) (lf 16846266603) (lf 123155503644696)) (node (lf 26940786663433) (lf 1761367) (lf 1859795) (lf 13087801408))) (node (node (lf 112159850864772) (lf 35738222026781) (lf 8265136760400524181660) (lf 3326211)) (node (lf 18143619768341) (lf 125908377215173) (lf 4353927054535982596166) (lf 3252619)) (node (lf 35736342732817) (lf 15906480269) (lf 1024109) (lf 123155772080156)) (node (lf 129205167055019) (lf 119311441764505) (lf 8523849851) (lf 14228676692))) (node (node (lf 927837191354318982) (lf 11732417495893935505438) (lf 140202699612375) (lf 3227927)) (node (lf 102815008792731) (lf 44535120453641) (lf 57731273498697) (lf 1105987)) (node (lf 1335331) (lf 6510223433) (lf 69826438324327) (lf 125355600674856)) (node (lf 12819226795) (lf 4501428942933745877018) (lf 16846250171) (lf 117661166649416))))) (node (node (node (node (node (lf 286739) (lf 139651399532616) (lf 286739) (lf 286739)) (lf 1450033) (lf 14967070931) (lf 68727664902204)) (node (lf 3288473609) (lf 140200686117051) (lf 1843297) (lf 3178785)) (node (lf 120409073868947) (lf 468418346611163144) (lf 7047274569) (lf 1105999)) (node (lf 1368227) (lf 1728595) (lf 140203773452463) (lf 12886392896))) (node (node (node (lf 4630618117) (lf 126458065109076) (lf 4630618117) (lf 4630618117)) (lf 4362477585) (lf 68725987057741) (lf 572024230805094462)) (node (lf 10403111059) (lf 35738289143856) (lf 9445746396616225063072) (lf 3293509)) (node (lf 120956816408716) (lf 1695949) (lf 128108541542568) (lf 92369177608216)) (node (lf 56627600613411) (lf 51132995510293) (lf 1007699) (lf 109963645616186))) (node (node (node (lf 40133852209157) (lf 139653412798566) (lf 40133852209157) (lf 40133852209157)) (lf 105565331456152) (lf 123709890928845) (lf 141304224555201)) (node (lf 47830836387863) (lf 1613893) (lf 59380608049250) (lf 3178845)) (node (lf 12819095703) (lf 7315497029) (lf 9224444023324234498218) (lf 92369446043676)) (node (lf 57177826205704) (lf 122610110881943) (lf 974935) (lf 117660629778496))) (node (node (lf 647199) (lf 8389140541) (lf 69825498701911) (lf 3326217)) (node (lf 17593863946248) (lf 1630279) (lf 128108608413863) (lf 10469212167)) (node (lf 53330676293649) (lf 909391) (lf 139104127639781) (lf 12215189544)) (node (lf 32988570402828) (lf 123709622493337) (lf 8523833435) (lf 15301640259)))) (node (node (node (node (lf 1335429) (lf 14362992726) (lf 1335429) (lf 1335429)) (lf 35737416622121) (lf 16846119067) (lf 139105067180253)) (node (lf 5436219409) (lf 140200551866551) (lf 53332622934096) (lf 3260711)) (node (lf 18143888236565) (lf 128107668906183) (lf 7047258185) (lf 14362001415)) (node (lf 15235080355) (lf 6107619411) (lf 7449976881) (lf 1491023))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 3959840787) (lf 51132995575837) (lf 141304358953151)) (node (lf 15944596496403) (lf 17248559295) (lf 6778806307) (lf 3260743)) (node (lf 6375612447) (lf 1794255) (lf 7315742819) (lf 10201096216)) (node (lf 100617059377319) (lf 50583239688212) (lf 679987) (lf 117660227125306))) (node (node (lf 79791760533807327459983364) (lf 4501275802401721630746) (lf 123709890863261) (lf 141304157438144)) (node (lf 118209782161559) (lf 55531042086981) (lf 15369789637) (lf 3277151)) (node (lf 53328528793629) (lf 14832771277) (lf 893035) (lf 10469531676)) (node (lf 3959808043) (lf 8191327264458147414166) (lf 17114783975) (lf 138551351017536))) (node (node (lf 1302673) (lf 35738356244527) (lf 69825364418591) (lf 3244303)) (node (lf 1269787) (lf 98531217821735768159698950) (lf 8781695141208057757862) (lf 1490951)) (node (lf 123705863954589) (lf 1958095) (lf 1957999) (lf 13087604776)) (node (lf 59377654824972) (lf 1008925627905638552) (lf 17114833147) (lf 16912449603)))) (node (node (node (node (lf 1335443) (lf 15302516836) (lf 1335443) (lf 1335443)) (lf 3288670225) (lf 68725987057755) (lf 140754468946140)) (node (lf 7674638256168252833928) (lf 140200551833759) (lf 141302345490653) (lf 3309867)) (node (lf 51129505521685) (lf 647245) (lf 57731139051561) (lf 15301640199)) (node (lf 1876131) (lf 14295916691) (lf 495455339618631728) (lf 15033876576))) (node (node (node (lf 188423) (lf 125359358771296) (lf 188423) (lf 188423)) (lf 1107989974220062870) (lf 105181121531399715726917660) (lf 9445881521099734106302)) (node (lf 46731190542357) (lf 565315) (lf 15504023779) (lf 3244363)) (node (lf 6375858207) (lf 1925339) (lf 4501501009324950700074) (lf 13892780056)) (node (lf 6715398561535624495238) (lf 118761551708356) (lf 2023635) (lf 138550948364346))) (node (node (lf 9887797112474236461060) (lf 137451504222362) (lf 139103053717661) (lf 3227907)) (node (lf 7895918115861830975622) (lf 97926681115943859833552900) (lf 1892455) (lf 3285391)) (node (lf 18143888220177) (lf 13758931085) (lf 7315693645) (lf 13892812828)) (node (lf 58827831861283) (lf 9076798001593970114710) (lf 16577781943) (lf 1695811))) (node (node (lf 1433759) (lf 69823350956063) (lf 140202833862875) (lf 3178773)) (node (lf 10404224882845128286226) (lf 8486466157489704943750) (lf 1908841) (lf 12885426183)) (node (lf 123708011454621) (lf 6510223437) (lf 8523735143) (lf 116559507521576)) (node (lf 7449468967) (lf 1794139) (lf 17114816747) (lf 13422420040)))) (node (node (node (node (lf 1089541) (lf 17046683727) (lf 1089541) (lf 1089541)) (lf 401425) (lf 68725718605853) (lf 69827243663455)) (node (lf 1812127763) (lf 35738356260913) (lf 141302345441441) (lf 3350935)) (node (lf 121506840682651) (lf 745551) (lf 7047028777) (lf 16912539772)) (node (lf 1876101) (lf 8043744303020015894674) (lf 1007735) (lf 17047142526))) (node (node (node (lf 1368199) (lf 126459138850916) (lf 1368199) (lf 1368199)) (lf 12953510041) (lf 123709890977949) (lf 9408965512754617893054)) (node (lf 10182981046450943836164) (lf 1614019) (lf 8634112179769926238370) (lf 3178833)) (node (lf 14966595743) (lf 6241787981) (lf 15906726059) (lf 125354526933016)) (node (lf 57177826205734) (lf 52232641372183) (lf 137455464104146) (lf 109964048269376))) (node (node (lf 253969) (lf 68723839311931) (lf 1826911) (lf 3350935)) (node (lf 18143619768329) (lf 117111478853765) (lf 4353927054535982596134) (lf 3187075)) (node (lf 53330676293661) (lf 1695823) (lf 893005) (lf 125354795368476)) (node (lf 129205167022243) (lf 123709622509769) (lf 8389615723) (lf 14362001475))) (node (node (lf 1187857) (lf 11732696719620923834398) (lf 140202699612319) (lf 3277079)) (node (lf 120407194837147) (lf 44535120437257) (lf 57731273498665) (lf 1597575)) (node (lf 2886000675) (lf 53331750363153) (lf 69826438291503) (lf 126455112319016)) (node (lf 16040452267) (lf 14967087323) (lf 16846119099) (lf 123158724870216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767375) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719401) (lf 16846151899) (lf 68727664771132)) (node (lf 5435957257) (lf 140200686117047) (lf 53332690051105) (lf 3277089)) (node (lf 981871590655615122) (lf 468418346611146760) (lf 7047274537) (lf 1695879)) (node (lf 1400995) (lf 5839167571) (lf 1076488969238724782) (lf 1491011))) (node (node (node (lf 4630683653) (lf 138552693194836) (lf 4630683653) (lf 4630683653)) (lf 105564995961000) (lf 53332555702301) (lf 572024230804963390)) (node (lf 14161207443) (lf 35738289143840) (lf 1859683) (lf 3342661)) (node (lf 120957017759884) (lf 1679555) (lf 128108407095464) (lf 12215058456)) (node (lf 56628003282983) (lf 50583239802948) (lf 1007667) (lf 12482895930))) (node (node (node (lf 22541666230281) (lf 139654889193596) (lf 22541666230281) (lf 22541666230281)) (lf 1531963) (lf 139103322218709) (lf 141304291885280)) (node (lf 10256524826167014998022) (lf 46734412161093) (lf 57181383442500) (lf 3277149)) (node (lf 14966579351) (lf 5167947789) (lf 1941613) (lf 12215091228)) (node (lf 1384615) (lf 122609976631447) (lf 8523800679) (lf 123158187999296))) (node (node (lf 647215) (lf 68723839311901) (lf 53332690001951) (lf 3178765)) (node (lf 17593863929864) (lf 56630687899719) (lf 131407143297191) (lf 10470088732)) (node (lf 87046200935750735069642768) (lf 1712335) (lf 139104127590605) (lf 102265856147496)) (node (lf 59377654825002) (lf 119311307448473) (lf 8523833403) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 15033172047) (lf 1597573) (lf 1597573)) (lf 3288719401) (lf 9224371956933029675162) (lf 141304224653533)) (node (lf 10805715085) (lf 140200551866543) (lf 53332622934048) (lf 3309863)) (node (lf 51129505521691) (lf 7969930299079227113608) (lf 7047258153) (lf 14362402902)) (node (lf 15235113123) (lf 5839151123) (lf 7449944113) (lf 1695926))) (node (node (node (lf 1613957) (lf 126458199326806) (lf 1613957) (lf 1613957)) (lf 12819292327) (lf 68725718556701) (lf 141304358887615)) (node (lf 46730922074131) (lf 17248559265) (lf 7181492323) (lf 3342663)) (node (lf 2080595991) (lf 1925327) (lf 7449960547) (lf 13087473688)) (node (lf 127005875314855) (lf 121510599237843) (lf 549504032302579762) (lf 123157785346106))) (node (node (lf 79791760605864921497911300) (lf 4501284809600976371738) (lf 139103322218653) (lf 3162371)) (node (lf 100615985488019) (lf 55531042021381) (lf 15906709733) (lf 3318163)) (node (lf 35736342749209) (lf 15906513101) (lf 7315742821) (lf 13087506460)) (node (lf 3959775267) (lf 9076798002144061571222) (lf 17114783959) (lf 139650862661696))) (node (node (lf 1433745) (lf 35738356244511) (lf 105784551419033653416149022) (lf 3260687)) (node (lf 32437539397651) (lf 127008023060679) (lf 9076843046387410583718) (lf 1491079)) (node (lf 123705863938201) (lf 1712209) (lf 7449960551) (lf 109962437656616)) (node (lf 4228259887) (lf 977398781112287384) (lf 16980599019) (lf 16913031292)))) (node (node (node (node (lf 1597587) (lf 15436734566) (lf 1597587) (lf 1597587)) (lf 401449) (lf 53332555816989) (lf 139105000063196)) (node (lf 1204243) (lf 9371810785588751483038) (lf 141302345490641) (lf 3244351)) (node (lf 51129505521677) (lf 630851) (lf 860233) (lf 15301927012)) (node (lf 1384581) (lf 14698602707) (lf 60480387940400) (lf 15302312036))) (node (node (node (lf 319495) (lf 126458870415456) (lf 319495) (lf 319495)) (lf 1581239) (lf 105181121531399715324264476) (lf 9445881521099733975230)) (node (lf 46730922074117) (lf 581699) (lf 15772459235) (lf 3260747)) (node (lf 10805829787) (lf 1053962173398220994) (lf 16040960235) (lf 116558433779736)) (node (lf 8486285992611741450374) (lf 120960574963908) (lf 2056419) (lf 139650460008506))) (node (node (lf 112710479126669) (lf 1126004372998013082) (lf 139103053652125) (lf 3252619)) (node (lf 7896026205551422750854) (lf 117111747322053) (lf 61029808365639) (lf 3309935)) (node (lf 35736342732825) (lf 15906611405) (lf 893029) (lf 116558702215196)) (node (lf 10994736881380318601250) (lf 123709622509781) (lf 16577650871) (lf 1597519))) (node (node (lf 1695903) (lf 69823216705583) (lf 140202833862871) (lf 3195157)) (node (lf 10404368998033204142098) (lf 1646665) (lf 7047274597) (lf 12886007872)) (node (lf 7084274890716363292816) (lf 53331750395921) (lf 7449927727) (lf 117659019165736)) (node (lf 7449600047) (lf 6376104027) (lf 17114816731) (lf 13893173320)))) (node (node (node (node (lf 872488965) (lf 17047347326) (lf 872488965) (lf 872488965)) (lf 35737416572945) (lf 53332555767885) (lf 69827243663423)) (node (lf 3422740499) (lf 35738356260897) (lf 9445746397716005191888) (lf 3178821)) (node (lf 121506572230797) (lf 876623) (lf 128108608659657) (lf 17046683655)) (node (lf 125355601182852) (lf 1744981) (lf 974931) (lf 105565599039546))) (node (node (node (lf 1630343) (lf 138553766936676) (lf 1630343) (lf 1630343)) (lf 1581225) (lf 139103053766869) (lf 141304359002337)) (node (lf 1237015) (lf 1630403) (lf 1876069) (lf 3211601)) (node (lf 10671579287) (lf 7315529805) (lf 16040943843) (lf 126454038577176)) (node (lf 468400752277372936) (lf 531476438915366982) (lf 2023543) (lf 12885549120))) (node (node (lf 385041) (lf 8389107771) (lf 53332690034775) (lf 3178761)) (node (lf 18143619751945) (lf 125908377247941) (lf 4353900032388126785574) (lf 3219847)) (node (lf 35736342700049) (lf 663631) (lf 8389501029) (lf 126454307012636)) (node (lf 128654538793122) (lf 123709622509721) (lf 8389615707) (lf 14362894422))) (node (node (lf 1140957193) (lf 11732696719070832476190) (lf 140202699579551) (lf 3326231)) (node (lf 102814874558611) (lf 57729796874249) (lf 860263) (lf 13422362631)) (node (lf 3422871587) (lf 5436416017) (lf 110621361574202983892762670) (lf 138549740404776)) (node (lf 12819226791) (lf 14832853203) (lf 2072701) (lf 125357748158536))))) (node (node (node (node (node (lf 1106053) (lf 14228774996) (lf 1106053) (lf 1106053)) (lf 4362477615) (lf 14967070875) (lf 563017030879117372)) (node (lf 3288604689) (lf 105015911309487) (lf 53332689952801) (lf 3211559)) (node (lf 981886983952621714) (lf 119310502125765) (lf 57731273269289) (lf 14227767303)) (node (lf 1859747) (lf 6107603027) (lf 1144045712696787118) (lf 1597622))) (node (node (node (lf 1122437) (lf 139652204838996) (lf 1122437) (lf 1122437)) (lf 105564995911824) (lf 68725987057693) (lf 572024230268092478)) (node (lf 14161240211) (lf 35738289045536) (lf 6913040483) (lf 3211591)) (node (lf 2214846487) (lf 1794253) (lf 1925227) (lf 102264782405656)) (node (lf 10847144907794660253702) (lf 50583239802900) (lf 811091) (lf 13893058618))) (node (node (lf 40134926016521) (lf 34638710399027) (lf 123709890928797) (lf 141304291885248)) (node (lf 10256777031044682629126) (lf 55531042054213) (lf 59380608049220) (lf 3211615)) (node (lf 1318945) (lf 7315628109) (lf 7315742821) (lf 102265050841116)) (node (lf 1908905) (lf 122609976533143) (lf 8523800663) (lf 125357211287616))) (node (node (lf 9961593105864873607174) (lf 8389107741) (lf 69825498701855) (lf 3162383)) (node (lf 14563877015) (lf 98530627489893313900199942) (lf 9076870068535266394310) (lf 11274616839)) (node (lf 87046201075363972919820304) (lf 1695943) (lf 130307833233612) (lf 105564391079976)) (node (lf 59376849469452) (lf 123709622395033) (lf 8255266875) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 15034081376) (lf 1204359) (lf 1204359)) (lf 4362477615) (lf 1810525) (lf 1153060609606910172)) (node (lf 10805715081) (lf 140200551866527) (lf 53332622835744) (lf 3326247)) (node (lf 18143888187405) (lf 8560226109437932765320) (lf 7047258185) (lf 15033171975)) (node (lf 1384611) (lf 14430150867) (lf 60480388137040) (lf 14228570196))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 12819292311) (lf 68725718491165) (lf 141304358756543)) (node (lf 46731190509587) (lf 1153027620231053472) (lf 6913024035) (lf 3162443)) (node (lf 4228112407) (lf 1794243) (lf 7449960491) (lf 109961363914776)) (node (lf 127005875298467) (lf 990910679573217476) (lf 2056439) (lf 125356808634426))) (node (node (lf 1155085) (lf 137451705688234) (lf 139103053717709) (lf 3187075)) (node (lf 118209782145171) (lf 97926090784102505085681668) (lf 15906676933) (lf 3342687)) (node (lf 53328528793625) (lf 14832738501) (lf 8389501035) (lf 109961632350236)) (node (lf 7181000739) (lf 9076770979996205891734) (lf 17114783927) (lf 13422362691))) (node (node (lf 1302663) (lf 69823350956091) (lf 105785658228184424664121374) (lf 3293455)) (node (lf 50031738724379) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 12482723847)) (node (lf 106113677893777) (lf 53331750395977) (lf 8523735147) (lf 11274936360)) (node (lf 7449468971) (lf 1008925627905540248) (lf 16980599003) (lf 17046683715)))) (node (node (node (node (lf 1597603) (lf 16912449615) (lf 1597603) (lf 1597603)) (lf 4362477585) (lf 68725718605909) (lf 140754468831452)) (node (lf 1543675923) (lf 9371810785588483047582) (lf 141302345490593) (lf 3277119)) (node (lf 51131384602653) (lf 745549) (lf 860201) (lf 15436144742)) (node (lf 1876137) (lf 14430134419) (lf 60480119504944) (lf 15436529766))) (node (node (node (lf 581639) (lf 138553498501216) (lf 581639) (lf 581639)) (lf 1499305) (lf 123709890978005) (lf 9445881521099197104318)) (node (lf 46731190509573) (lf 680003) (lf 15772475619) (lf 3293515)) (node (lf 10805829783) (lf 1679437) (lf 15906726115) (lf 117657945423896)) (node (lf 1384489) (lf 120960776315076) (lf 2056403) (lf 12885450816))) (node (node (lf 112710479093893) (lf 4362575931) (lf 9298167940976811344076) (lf 3285391)) (node (lf 1253401) (lf 125907840344261) (lf 61029808365607) (lf 3342703)) (node (lf 53328528777241) (lf 14832738445) (lf 8389501005) (lf 117658213859356)) (node (lf 102816082649251) (lf 119311441764553) (lf 2056315) (lf 14227767363))) (node (node (lf 1695919) (lf 69823216705567) (lf 140202833862815) (lf 3211543)) (node (lf 87421711769747) (lf 40136939708425) (lf 7047274597) (lf 1597447)) (node (lf 8265006124671624741008) (lf 5436448785) (lf 8523735087) (lf 123156577386536)) (node (lf 11745452199) (lf 6376087579) (lf 17114816699) (lf 116561655005256)))) (node (node (node (node (lf 1409359877) (lf 123159530176596) (lf 1409359877) (lf 1409359877)) (lf 4362477609) (lf 68725987057749) (lf 69826438225983)) (node (lf 5570224147) (lf 35738356162593) (lf 8302034753247350751392) (lf 3195205)) (node (lf 87971467575436) (lf 876635) (lf 128108608659625) (lf 17046757502)) (node (lf 1368103) (lf 51132995624981) (lf 974899) (lf 12482797626))) (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 1581209) (lf 121510733455517) (lf 141304359002305)) (node (lf 17044108140563) (lf 1728707) (lf 59930162520133) (lf 3244369)) (node (lf 12819095707) (lf 5436448781) (lf 16040943787) (lf 138548666662936)) (node (lf 57177356419080) (lf 531476438915366934) (lf 1040503) (lf 13893107776))) (node (node (lf 647185) (lf 68723570860061) (lf 69825498701915) (lf 3211529)) (node (lf 17593863946260) (lf 125908377182341) (lf 4353927054535982366758) (lf 10200743943)) (node (lf 53328528744465) (lf 647239) (lf 7315693645) (lf 138548935098396)) (node (lf 128655344099490) (lf 119311441666201) (lf 8389615675) (lf 15033172035))) (node (node (lf 5435957261) (lf 106115691405495) (lf 8265145767599913156766) (lf 3195163)) (node (lf 120407060603027) (lf 468418346611163204) (lf 7047274569) (lf 13422878792)) (node (lf 6644129827) (lf 6510223377) (lf 140203773485287) (lf 139649252048936)) (node (lf 16040452263) (lf 16846135515) (lf 68726792364093) (lf 126457259802696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeba423c2190545 0x13f43cb484985b2 0x105422e848c9097 0xdcc2128490909b) (w 0x110422a8334884b 0xcc61988018909f 0x21460b8816b00f1 0x1aca429c5df0c05)) (q (w 0x1419086530db2 0xcd242bc2cb10ab 0x194a42cc43d089e 0x19a2329c0050caa) (w 0x1403386510dba 0x216e009819c8cab 0xa921ccc3990b75 0x109c246485d82c2))) (q (q (w 0x19c32d867090bf 0x1972338c6ad0cb7 0x19c02686670db6 0x19761c983b0809b) (w 0x1852430c38f0791 0x554154486388a6 0x118c24648658422 0x21a62b9859090cf)) (q (w 0x21ae259851f09d1 0x1232436c5f10b75 0xf3a437c42102b6 0x114c3094871871e) (w 0x21d622383b090e7 0xc8433486dd0d61 0x15d42b6887780ce 0x21ee0a0810490f3)))) (q (q (q (w 0x1d9a345c6d30d15 0x1f1243ec23f0482 0x1bc400c487f8c7a 0xe4c05447a18f42) (w 0x1c2440380789103 0x1f663ec80189107 0x19fa442c509098d 0x10841d5467f8dba)) (q (w 0x22261c283a8910f 0x184430b85ed10b1 0x22361c883b09117 0x18ca447c28304a1) (w 0x1312448c2850b9e 0x131a449c4a709ee 0x16bc12848958aaa 0x1396272863a912f))) (q (q (w 0x180a44cc5df0c09 0x22762ec889b8aba 0x227e17685d1079d 0x183a355c6d30d55) (w 0x98415448a18bd6 0x229625984d09147 0xcd2453c1f900f1 0xec2454c5ed0bde)) (q (w 0x17ac30948ab8b72 0x22be2ae8608915b 0x9441298139114d 0x22c62318624914f) (w 0x22ce2f885f71089 0x22d6229838f0761 0x18f423a85cd0c69 0xa341478078916f))))) (q (q (q (q (w 0x22e6298824c851f 0x1eca45dc263106d 0x1ac419048bd84ae 0x22fe131873e8d63) (w 0x1342460c5730b1d 0x103c1da48c385b2 0x3e41448250918b 0x18a42cd86268513)) (q (w 0x18a61c283be8c4f 0x231e0a084070901 0x23260418081054d 0x161c10081fb049d) (w 0x176430148cb8a6a 0xbcc29082ee919b 0x23461bf8598919f 0x1b7432848d38446))) (q (q (w 0x235e25384c291ab 0x23662b984630c4d 0x193e32786af0641 0x180a46dc1ad09d1) (w 0xe441da48dd84c6 0x19b4369869691bf 0x2386033827d0d2f 0x199246fc43d11bd)) (q (w 0xc8402986af0db6 0x180a357c37306fe 0x214a471c4c30b42 0x147427648538ab2) (w 0x239625985d105da 0x1464473c3790605 0x9a4119879a91d3 0x130a475c2110546)))) (q (q (q (w 0x181e30388ed8b42 0x1d04477c2390f35 0x382478c2a902aa 0x4f408348f38092) (w 0x96410888f091eb 0x1ad2478c5f10f6a 0x1b1432bc3210cae 0x23de12b82a28d6b)) (q (w 0xd6409248f98432 0x23f602480e491f7 0x86415448ff82ae 0x240e16383aa9203) (w 0x241626285a70751 0x129c483c5550985 0x23d605188f49213 0x70a485c16101bd))) (q (q (w 0x67c0dd490d807e 0x244628584c6921f 0x5541524913858e 0x1ace3598320922b) (w 0x225248bc2591229 0xde42484919858e 0x246628789189237 0xaa248ec0b311fd)) (q (w 0x55447e491f8422 0x146c0e149218166 0x17ac3a089238092 0x24962f5821111de) (w 0x20fc49281970efd 0x1d02492c5eb1232 0x8540e18049047e 0x1f3428a81970efe)))))) (q (q (q (q (q (w 0x17ac48c883f124a 0x249e11a879a924b 0xe141d349298bd6 0xd341a586169257) (w 0x242627b89088697 0x16442b588db0f35 0x14842da85af0432 0x249440188d71086)) (q (w 0x15542f589290f9a 0x24960ad82a891b7 0x240246dc50911b5 0x236c41f492d82aa) (w 0x1f3246dc5eb032e 0x236c3bf892911e2 0x1b6c33348f18bd6 0x2492497c0670d76))) (q (q (w 0x23c43b049318422 0x13cc0dd48f18bd6 0x67c0c1819d09a2 0xd4c02b88f511d6) (w 0x16bc092812106b2 0x22a42f885ef0b6a 0x236c3bf89290f9a 0x1fc42f6881d109e)) (q (w 0xaa2427c8f10bd6 0x24a43e6884f028e 0x17c43da82570bd6 0x87c2f589290f9a) (w 0x236c3bf89290f9a 0xd441da484f8bd6 0x22a42db888b11b7 0x1fc4427882710b2)))) (q (q (q (w 0x222e2f5881d0bda 0x2492475c5b70769 0x19a403348f18432 0x16dc16e83b48cd3) (w 0x213c41388591152 0x17ac40e85ed0fe2 0x22a60ab849090b3 0xe9a47ac45b07a5)) (q (w 0x96c30249298b46 0xeda49ac5df1267 0xec249bc44707c2 0x22d249cc38f07ae) (w 0x151430a493b87ae 0x9560ee8254927b 0x1d8235cc6b90641 0x109c302493f84c2))) (q (q (w 0xfba4a1c5df1283 0x25161da83b7071e 0x1b64330494788a6 0x252628e84e68cc3) (w 0x12350c6d90d41 0x1892326c6db0c9a 0x11741de494b8bb2 0x14fc0ee494d8716)) (q (w 0x1bc63788078929f 0x16624a8c5d90c09 0xccc22b495386f2 0x255e1c283c092ab) (w 0x18144acc5a30749 0x18e42d7863692b7 0xa4414980788c6f 0xff41fd83c88c73))))) (q (q (q (q (w 0x169c1d084c492bb 0x257e1c283a48743 0x1eb43da84630f55 0xffc200825092c3) (w 0x19b6369866c92c7 0xf4234bc69700cd 0x18ca1e5c3cb0b66 0x1b6c34143d18afe)) (q (w 0x174427846d38cce 0x1b4c03349658966 0x259e1d083a48da7 0x25a6235846910ed) (w 0x93a4b5c10504a1 0x18024b6c5f90a76 0x1e9c378496f8bb2 0x32e06583ca8de3))) (q (q (w 0xec38f85cf0465 0xfec31a49718072 0xb0c1d243ff87fe 0x25d607a824a92e7) (w 0x1802272c4e50465 0x88443b4977883e 0x25e62c785990ade 0x9e2328c6510009)) (q (w 0x164409982210d2e 0x188c2c8820d0c42 0x173c2fb863a84f3 0x1446a86768d2f) (w 0x19b6336806691ab 0x139a4bdc5290c41 0x18124bec5d105da 0x129c26d497f9252)))) (q (q (q (w 0xda446349818ae6 0x253e0fd894e918f 0xbba178c2bd05e1 0xaf417942ef857a) (w 0x11fe1b4847e85e7 0x161a25dc2c10975 0xaec170458786d6 0xe6e15f839a85c3)) (q (w 0x6ca240c3690901 0xdac2c241b38076 0x6d601d81b48b0b 0x34a06ac03901a9) (w 0xa2c34b40d38072 0x31e01980c68d2f 0xb9a1c0c35d0701 0xdc17442e7806e))) (q (q (w 0xbae01b82ea85d3 0xb3a025c0310095 0xacc16942cf8566 0x11be1b0846e85a7) (w 0x11c2236c36108d9 0xd8c2be447186c2 0xb4615982d08afb 0x3120d3c035034d)) (q (w 0xd40d440c58066 0x233e15e88ce8353 0x13246bc4f711ad 0x98c429404d8062) (w 0x232e1b588ca9307 0x1aba478c26111e1 0x196400246af86ba 0x19663358066800b))))))) (q (q (q (q (q (q (w 0x19a333c66700cd 0x1adc19040678cde 0x199e36d86668643 0x1a7a335c6dd0ce9) (w 0x1b74328466f8dba 0x19d636e86b08ca3 0x19e234fc6d90d51 0x1b6434446798db2)) (q (w 0x1a8e36686a28d13 0xc82033c6cd00cd 0x1a6c33143218d9a 0x19f634d867c8cc7) (w 0x1a3a340c69b0d01 0x1a6c002468f8d36 0xb061608018800b 0x6215dc2bb0031))) (q (q (w 0xafc00c4325864a 0xac61588018857f 0x6215ec2bd0031 0x1bdc00c432f865e) (w 0x1aa63ea80188d37 0x62358c7d10031 0x1fc400c46b78ed6 0x1b663f280188d9b)) (q (w 0x6236dc74d0031 0x1f7400c46dd8fd2 0x1d363dc80188def 0x623b5c7870031) (w 0x1fb400c472d8e5a 0x663f080188f0f 0xcd200ac0150669 0x5c19a400d801a)))) (q (q (q (w 0xcd637d8334802f 0xba2173c2b505cd 0xad417542e9856a 0xb9e1af82e685d7) (w 0xbaa174c35f05d1 0xd9c17842eb86be 0xbbe1b382ee85e3 0xac2179c36705e5)) (q (w 0xf415e42b18df2 0xbe017869a857b 0xcd234dc7030d51 0xd9c46743358e0a) (w 0x1ac637f86b08d53 0x1b3235bc6e90d6d 0x1c5436c46cd8e3e 0x1b6e37286da8db3))) (q (q (w 0x1bda36ec7170db9 0x1c243ec46e58e1a 0x1bee37a874c8def 0x1cb2382c6ed0ed5) (w 0x1c6c3c347098dc2 0x6638880188e5b 0x1bda3a6c2bb0769 0x40c197476b802a)) (q (w 0x13ac2d884ee8f0f 0x16c62db83b289d7 0x16b23dcc5510ef1 0x17dc44747d18956) (w 0xa2c2fb824e8fab 0x17ec3c382508fb3 0x1f761aa88da8f0f 0x21da3f0c4b50b75))))) (q (q (q (q (w 0x19523f2c20f0a92 0x1fa63ef880d0e1e 0x3523f6c5b70761 0x195206ac13d0146) (w 0x1dda3f8c76f0ed2 0x139a447c8330a22 0x1662467c5cb0afe 0x95c3a348db8aaa)) (q (w 0x8642cc498584c2 0xd7c33882ea930f 0x262e10a85989313 0x23a23b5c0170ed5) (w 0x5436d48e98092 0x543d0498d802e 0x54384498f802e 0xd642b34991802e))) (q (q (w 0x265610888f69327 0x524cbc37310ed 0x3437d499981fe 0xe9a4cdc017002a) (w 0x8540e1499d8712 0x268611081c2933f 0x268e0e684af0301 0x3924d2c4870b31)) (q (w 0x21da0afc04502be 0x263a4d3c45f08ce 0x61c2dd498f801a 0x196434f82e89353) (w 0x17142b986229357 0x26be2aa873a935b 0x19d2458c5c71161 0xdbc4d349b18ade)))) (q (q (q (w 0x107435c49b386f6 0x60c0d949b58822 0x239427381ff136f 0x13124dcc2ed0966) (w 0x7fc2c349bb8586 0x26b24dec4e709da 0x179445849bf8bca 0x2cc21083a69383)) (q (w 0x3400a87049387 0x1d624e2c78d002e 0x22c24e3c16102aa 0x19624e4c5e504de) (w 0x3824e5c27104e6 0x26324e6c0330062 0xe144e1498d801a 0x266e3df899a939f))) (q (q (w 0x27460cf80bd0465 0x184c2a288691115 0x9bc48b49d38c2e 0x1dae006876a93ab) (w 0x275e2f685630c29 0x6ec252819f09d1 0xa40ce49d98986 0x277625284c293b7)) (q (w 0x277e16b851d09a1 0x16424f0c2770c49 0x189a4f1c56f0a8e 0xe9a243c597090e) (w 0x130a4f2c3870822 0x18824f3c5470952 0x26fa4f4c5730b8a 0x5435b49bf84de)))))) (q (q (q (q (q (w 0x27ae3b8800d002e 0xea44f6c41d05a1 0x19d24f7c389074e 0x279c26389f18596) (w 0x279c4f8890493e7 0x9d42bb862293e3 0xdcc4d842758bca 0x19d24d8c5990b22)) (q (w 0x8544d8854b0ab6 0x179423389e093eb 0x19ec4f780c693ef 0x19a4336866f13e2) (w 0x3944f2815f0082 0xae42d649ef81be 0xd8431049f9856e 0x12b433a49fb86c6))) (q (q (w 0x27fe369816693fb 0x2806094812b0c49 0xea4501c34105a1 0x1a743288389074e) (w 0x2782502c6670cd2 0x31a4f0c5e50262 0x23561c2838911aa 0xe1c208845f07f1)) (q (w 0x28264f289f0940f 0x282e1c383f5074d 0x11b449583411111 0x37a506c6750d96) (w 0xa9a507c14d0262 0x37a508c21d02ba 0x27862f28a0113c2 0x284e3c186430f25)))) (q (q (q (w 0xb1417589fd0b59 0xc1418183890182 0x1a7c02488f306f2 0x19a432c8a050ca2) (w 0x145c4f289f9139a 0x82c13582a285d7 0x27e606380e0860b 0xb4400089fd8082)) (q (w 0x199c336869d0cf6 0x25ec33a4a15939a 0x122424282b312f2 0x27ec1d383a9083a) (w 0x14744dc497993ca 0xadc4fa497b8ba2 0x9d4334851712f2 0x27344f085e513f6))) (q (q (w 0x22224bcc5bf13ca 0x28244f7892b13da 0x199c34e86690a2e 0x39402088fd139a) (w 0xadc15983a89373 0x27ec4bc89b893db 0x9d44f689e10bca 0xe1c2d649798b7e)) (q (w 0x26e64f689f10956 0x284a50bca0b08d9 0x1044cf4a19846a 0x19d250dc651133f) (w 0x92c20c842b0a62 0xe2407683a70b5a 0x12c433a40ed93da 0x27b41d385ad0856))))) (q (q (q (q (w 0x12cc1768948943b 0x1eec2b585730f92 0x11b42ea88f30c42 0x28741c287c3018e) (w 0x28763c185bf13f6 0x3bc20c8a0b07f1 0x45c1d340ef870e 0x3b61c480ed143f)) (q (w 0x45c33a85310495 0x24ac2d6842b021a 0x10407080c7070a 0x27840768a1d0ca2) (w 0x145c07789f10f8e 0x17944e689ed13f6 0xeec26c40ed8b7e 0x3842b781a90c42))) (q (q (w 0x10433a8a15037e 0xea4328842b0592 0x16ac114822b074e 0x3bc4f880ed0b52) (w 0x145c4f681671432 0x1a3433386830cd2 0x19b433d86cb00ce 0x17944fd89cd04ea)) (q (w 0xf2a076c5bf13c2 0x1f24176830d092a 0x1f0c16184a707b6 0x30450283a90b5a) (w 0x2f44f680030712 0x26e4501410d8f76 0x31c328892b1112 0x27b411a8649021a)))) (q (q (q (w 0x199c34e86690a2e 0x436509866d0cf6 0x434114822b0ca1 0x23f4072803f0082) (w 0x19a44bc80ed01be 0x17944fd861904ea 0x16fc4f689e1139a 0x221c19c849081db)) (q (w 0x19fc33a80f5083a 0x27b404d80c70cee 0x145c0e1409b93ca 0x1140728087021b) (w 0x2832076c0ed022f 0x1924334866d0906 0x27ec30c82750ade 0x10ca0b3c5bf0bca))) (q (q (w 0xe1444483a70682 0x19b436186cb08da 0x10ca1ddca0b0cce 0xea224ac6570d8a) (w 0x59a298c3a70682 0x18943118a111416 0x27b4076829904de 0x16fc2f289cd13c2)) (q (w 0x411582ea81db 0x8542c841678006 0x19d4296852b05d7 0x27944f685ad0a62) (w 0xdcc20e848a8b53 0x3d413d824c8d87 0x2474168888684f7 0x27b432881d304f6)))))))) (q (q (q (q (q (q (q (w 0x27f433f89cd13ca 0xe1423886c30cea 0x145c50489e50b52 0x8a450d41d393da) (w 0x27b4504816703a6 0x1a64333869d0a2e 0x19ec365866900ce 0x19d20b3c9cd0cda)) (q (w 0x168c2f381d38a62 0x27944f6866902ce 0x18fc3de4167939a 0x7cc0dd427b9036) (w 0xb4234cc20d0b53 0x165c2c88379097e 0x834327869d0d32 0x14b42958590897f))) (q (q (w 0x8ac2d684bf897e 0x6ea295c20d0002 0x1040e148878342 0x12fe10684be923b) (w 0x16441bc854705a1 0x1acc34e85710b2e 0x16b411486530c9a 0x14c4295891d097e)) (q (w 0x27344f289ed0752 0x221c00244bf841a 0x27944f686b913da 0x15c42a585908a57) (w 0x1b0c020852a910f 0xe141c4847113f2 0x145c4e689e5097e 0x12fe3638677041a)))) (q (q (q (w 0x1642295c5170d31 0xb4429589798aaa 0x145c10683a9123a 0x27b4298864f0d3a) (w 0x7cc2cb452b93ca 0x83402483790382 0x12fc2d1852a9373 0xeaa25fc5171372)) (q (w 0xdcc20e85990686 0x83444384bf0cea 0x27b413d851702ce 0xb44444416793ca) (w 0x19a44f7869d1412 0x16641b183730cce 0x87c30a85450b22 0x23f44e689ed0a2e))) (q (q (w 0x12fe0b080e50082 0x14ae1c28389018d 0x26e61ae8361091d 0xa9a25fc84f097d) (w 0x12fc10589ef84d6 0xb420b3c16702c2 0x1a74105c2290fa2 0x12fe35c864f000a)) (q (w 0xb423e8c8b90b59 0x193434e88b993ce 0xea425f87d10452 0x73400244bf93da) (w 0x1f440e886b88fa3 0x27b425f85ab049a 0x1a7448382d0897f 0x168c2f383a90c9e))))) (q (q (q (q (w 0x27b428b84bf0b42 0x241e10f82a6897f 0x104246841d097d 0x4bc09880bf025a) (w 0x53c47e80df01ca 0x27944e6816700c6 0x8342d4859682cf 0x16a60f881ba897f)) (q (w 0x72c12649f1841a 0x122406f809b13e2 0x27b433a8669097e 0x26e28b89cd13ca) (w 0x279c168804911cd 0x273433389890d3a 0x12fc1068886897f 0x285204dc5170136))) (q (q (w 0x247416682c9041a 0x166c2cf85170136 0xea41d385c10b86 0x26e0b3859d0a62) (w 0x83615f82c10b75 0xb2610f82570551 0xb2225fc471091d 0x5844dc42c982c2)) (q (w 0x1ae2473c27b110f 0x1043e886a51172 0x4b412688fd01ca 0x145c06f812f017e) (w 0x14c404d8061029e 0x167c2cd859d0752 0x239c4f689e502ce 0x15141c0859880c3)))) (q (q (q (w 0x9ac33386150d76 0x273410f88fd120e 0x15c432b409b8a2e 0x4b621986c50cda) (w 0x4b40b3c93d0b21 0xe0446d412d843e 0x10ce35d869d05a2 0x247413586671246)) (q (w 0x167e1d48995043e 0x10cc33d852b11e5 0x24744e686670cda 0x3d2219c21f0a2e) (w 0x7bc35c824d0d02 0x18542a285910ae2 0x4b41d5843304d6 0x16ac2d183870712))) (q (q (w 0x213c04d81550b3e 0x145c4e6821f13da 0xcec19c83aa8137 0x1514096c59901eb) (w 0x87c427809b0c2a 0x534483409b8a2e 0xd8c2cb424d84da 0x93404d843386ba)) (q (w 0x1f3204dc517043e 0x190c41c452b90fe 0x26c29545718c7e 0x392030c0610ae2) (w 0x15c4295809b82ba 0x3b4030804502be 0x3b6230848c80c3 0x1ae432984110cb2)))))) (q (q (q (q (q (w 0x79c29787d102f6 0x49402781bb03e6 0x151437987490f6e 0x1f4436b857c82bf) (w 0x79c29388d703de 0x7be2a284bd0ace 0xa40c989990d99 0x118631f881d13ae)) (q (w 0xd6423081ef107d 0x1d840928121009e 0x57c31f871d0fde 0x15142cc859106e6) (w 0x57e28b884f0c2a 0x57c0f7c0dd0385 0x145c47380b5015a 0x16641bf80b30592))) (q (q (w 0x145c30a8545042a 0xc4071415f909e 0xa6432444618066 0x1a0630c84830b3f) (w 0x27d234ec4110919 0x19a409080eb140e 0x27ec4fb86eb0e8a 0x179411a878504ea)) (q (w 0x1f4602289a08d4b 0x120c28b86490d4a 0x6fa352c5bf0c32 0x1a940af41bf8092) (w 0x68c2be415f8166 0xe0418a83190ca2 0x199c03386bb0daa 0xd740f980310cd2)))) (q (q (q (w 0x164449181c30376 0xc5630a85450b32 0x1a963ac863d0ec1 0xd64014807b00b1) (w 0x1a940928615062a 0x145c295821f049a 0x241a18ac84f0ae2 0x9bc10f86a583de)) (q (w 0x277c00a487f8a2e 0x3fc4eb85450966 0x6740f387c91173 0x5e40e681a30df6) (w 0x9dc4d648e78f7e 0x194434386690352 0x248c0dd87bb11ce 0x494090804f0052))) (q (q (w 0x17943a487b70de6 0x21fc50c821511cf 0x9d428b85e513f6 0x9bc4ca49898b7e) (w 0x145c3e889889333 0x2b405a815f062a 0x2492030c0610166 0x95c0f5415f84b2)) (q (w 0x18540928545009e 0x87c0af87210e52 0x18fc31e87290e72 0x12520afc741109e) (w 0x282c1d383158a62 0x57e4cc815e892b 0x19a24c4c2350e49 0x26862cc89b106fe))))) (q (q (q (q (w 0x26424d8c9890e51 0x264639985ed0bde 0x186030815f1361 0x57e06f812f11c1) (w 0x14bc329869103a9 0x6ec02781e702f6 0x2b405a8747024a 0x16440fa815f0166)) (q (w 0x1bbc30a854511a6 0x241c42787a50f3e 0x1c9c28b821f02c2 0x57e3da863d0f5a) (w 0x196c36089230701 0x26a297c273043e 0x3d42974691808a 0x14be138821f0b32))) (q (q (w 0x24742aa892305a1 0x15bc33a83870752 0x16fc3cf83bb0c42 0x1bbc3d286690a2e) (w 0x17b44c783370bae 0x1e9c2a286150bde 0x27e60aa88a293e3 0x272c350852f13e2)) (q (w 0x1e94377827104e6 0x14be10f85170d22 0xeec33a85e30c49 0x3d42b785770cd2) (w 0x27c62df85990b22 0x189431185770775 0x27c42a286150bae 0x14bc483814d02aa)))) (q (q (q (w 0x145c10f86490906 0xa643d2879f0dde 0x14be34885bf0c32 0x1e840f388b90f61) (w 0x5e40bd81a3033a 0x9cc02286690ca2 0x1a940e187a303e2 0x145c10f89230376)) (q (w 0x1e943cf86ef0f4e 0x48402780290e8e 0x2b405a8747024a 0x1c9c0af852f0166) (w 0x14be09780de82bf 0x8d43c048b9829e 0x1840af879d13e3 0x57e427861280c3))) (q (q (w 0x87c4fec1610551 0x27b44f289f49407 0x17944fd81170cd2 0x16fc13a89cd13c2) (w 0x3bc4ff49f58a2e 0xe042b788fd0cea 0x17942cc859101ea 0x196c360866913da)) (q (w 0xe140e940ef939a 0x188c505846d0ade 0x74e4f689fb0c4a 0x185c2a2821501dd) (w 0x19a44fa81d304de 0x9d408b865b0d9e 0x17944fd89e1139a 0x70a077c5bf0a2e))))))) (q (q (q (q (q (q (w 0x8544738117808a 0x271447d874483a7 0x17b42f781d3046a 0x9d4309861710fe) (w 0x16fc28b85e513f6 0x3bc05980ad016a 0x170c31440ef82be 0x1140a980e483a7)) (q (w 0x128c4b083bc82a7 0xb8c176830b0f56 0x67c2d389d909e2 0x130c3d8856b0f46) (w 0x274c2c889230376 0x15943d782150a2e 0x16fc30b834b0a8a 0x17b42f7888b131e))) (q (q (w 0x184c2da85af0bd6 0x3be03080ef0f4e 0x17b4399800d1321 0x26644d8430b8bde) (w 0x184077872702be 0x1f04164881e80c3 0x1daa077c63f0c7a 0x8d43c742c9900e)) (q (w 0x11b64cc88268697 0x11b43b5c34b0f81 0x3be3d480ef0f52 0x1daa236c88b0c25) (w 0x1cd4077846d1332 0x1cb2030c0610f52 0x206400b800d002a 0x11b6497838081df)))) (q (q (q (w 0x21fe2c8859903e6 0x68c2d6822b0ca5 0x1b542be85c109ae 0x135e0f980670cb2) (w 0x36c11580f10141 0x68415386a50ca6 0x1afc35d866704d6 0x11426b85970702)) (q (w 0x248c0dd81c30082 0x17a418f8317043e 0x3c611a87988143 0x2fe05680bf01bd) (w 0x279c4f985530ce9 0x8ae0e881e48343 0x4b218fc2150a96 0x27440e0412d8ab6))) (q (q (w 0x1ae41c380a089af 0x266432d8a03025a 0x574182824d063e 0x7bc12b82150552) (w 0x1fac38c82570552 0x28610a873f102e 0x1ecc05080f10f95 0x702030c061104a)) (q (w 0x5844f740a18352 0x9b40a682a6825b 0xc7e2df89e0849b 0x1a962b5897d105d) (w 0x1ae2030c51700c1 0x168c2f385e90a62 0x23ee12b890091cf 0x1962497c4d701c5))))) (q (q (q (q (w 0x83c096496182ba 0xbec36584be825b 0x12fe010804d0cda 0x12fc4c8c2190499) (w 0xea430a854511a6 0x1b9c3b7859d0b86 0x58407289e5109e 0x222406344bf825a)) (q (w 0x13433c80010042 0x24f446949d38cb2 0x27862b684d893b3 0x1fc411484b10b59) (w 0x11c433a83850182 0xde448d848f083a 0x1b2c47389d30086 0x1dbc334866d0cb6))) (q (q (w 0x242c4f287690dce 0x2644096816101ca 0x18f43bb84bf13b2 0x26a021c77f109e) (w 0x189424183bb1192 0x9bc18f89d50c92 0x18642df85e504ea 0x1df4373876f0086)) (q (w 0x7343f840438532 0xaa40f1815d0396 0x13c10c8257049a 0x2b405a8743024a) (w 0x1c8c37380430166 0x26e11a87628087 0x1dcc021812d8ece 0x72e13788f88087)))) (q (q (q (w 0x1df409686131116 0xe542dd40438086 0xc7e0b088fa849b 0x12fe3bf863d0eee) (w 0x9bc311858d11ed 0x1df425f85bf0bca 0x15944f544bf825a 0x184c30b89d70bde)) (q (w 0x1df425f85090ef2 0x1843b280430e46 0x1f8c38988768087 0x27b443b44bf9022) (w 0x1564301458d939a 0x239e25584c29193 0x23de1ae83630b1d 0xe9247dc91d05a1))) (q (q (w 0x122a4c8c2b70566 0xe024e6c35d06c2 0x155c30049d38092 0x97446449d98852) (w 0x1ad421849ef8bbe 0x116c29f863a8863 0x27ce02483008d6b 0xaa24fac9ef0085)) (q (w 0x282610e89ff82ba 0x283638787df10ed 0x1e72508c2cd1209 0x7d443b4a1384c6) (w 0x176c2ee8429029a 0x180c30482a90546 0x87c2c88a131412 0x1c9c3d2879f0dde)))))) (q (q (q (q (q (w 0x6bc2744a138f3a 0x10a50ac5d30972 0x284e4fa87a91426 0x27c450985590085) (w 0x97430149f593ea 0xe244ba4a138bbe 0x1d2c43b49758b56 0x12ac3294a198dc6)) (q (w 0x12a42604a1b8d66 0x288609380e0943b 0x1232511c67d0d9d 0x215a512c1270262) (w 0x23943d1485791ce 0x20345064a278f5e 0x28a620f8604941b 0x21e24fac51713e9))) (q (q (w 0x16642c8837f06e6 0x33c1cb889e90f3 0x13042d383a49457 0x28be0ff81b2945b) (w 0x1882518c55d0985 0x1952519c5c708c6 0x215232ac0c30182 0x3921c6c38b071a)) (q (w 0xb9a058c0410162 0x136c26c81a50ce2 0x28d634f86b28ce3 0x6240ee4a3785ce) (w 0x28ee07e82509473 0xb9a51cc1f71471 0x7fc3194a3d8d4e 0x54415241fd83fa)))) (q (q (q (w 0x1e042ef879883ff 0xed42678614947f 0x158c2b2898e9483 0x87c4914a438f4e) (w 0x6540c787a0948b 0x29261008584948f 0x184a525c161054d 0x11fa526c5ef087a)) (q (w 0x14642cb4a4f8276 0xdfc4cb4a5186f2 0x294e16d83b2932f 0xec252ac5e30c41) (w 0x12dc2dd4a57887a 0x296e2f1887694b3 0x26b431385e1134d 0x2740624a5d8ae6))) (q (q (w 0x297e1c283bc813b 0x14a52dc5e114b5 0x122a530c6670cca 0x21dc4d08997068e) (w 0x58c2bb856f0bc6 0xa9c31388b102a2 0x26b42d084d894c7 0x299e1bc848e94cb)) (q (w 0x6be2e981af0465 0x1802534c2630545 0x13d44c04a6b8b42 0x25e04b80c49303) (w 0x217a536c2711359 0x15bc43b485f82ae 0x176c3014a6f8aee 0x83c3f2887714e3))))) (q (q (q (q (w 0x15262a48a708fcb 0x21da538c2c30769 0x1882539c27104e6 0x29d623485c70ae6) (w 0x1176232845d10ed 0x29de10e81630551 0x194253cc5dd0c09 0x123253dc0ad016a)) (q (w 0x12942604a7d883e 0x29f60b08a7c94ff 0x38a540c6c708dd 0x3ec2064a83829e) (w 0x214040848e81f7 0x2a1e22a898e950b 0x20e04180850b31 0x289e28a8509144d))) (q (q (w 0x1eaa544c5090f5d 0x145c3b24a8b91ca 0x11045434a8d832e 0x2a345444a878f4e) (w 0x289c0d687649513 0x106c53c4a278a2e 0x29e62b984da8837 0x122a50dc4a91435)) (q (w 0x117c2464a8d86f2 0x169c2604415882a 0x24a43004a8f8752 0x17c42fd80ee9523) (w 0x148417684ee9527 0x1d4c4c644ef8ba2 0x64415e84ec8ea7 0x18d20c8c4b30332)))) (q (q (q (w 0x34a0ccc4730bea 0x17144c0413d827a 0x26360fc81dc9303 0x1f0a54ac2190f81) (w 0x98c44e4a978432 0x2a662078612913b 0x18ea54dc5f104a1 0x6543664a9d929e)) (q (w 0x28c09e4a9f831e 0x4f62ac88cc8147 0xecc1d8834f05c1 0x2a8e20786089543) (w 0x2a96228843f0019 0x2a9e0c78195057d 0x7462b681d10a65 0x14ce2fb828b0c65))) (q (q (w 0xf4a554c5d90c41 0x168c1de4aab918e 0x1242556c4631162 0xf4a1bdc37b02c6) (w 0x185a557c397019e 0xf41774ab188aa 0x2ace2b1861085df 0x8262aa82090b21)) (q (w 0x28de231845f146d 0x165604480870b29 0xccc3c3898d04a5 0x40e08180130012) (w 0x94c3c3c18503b9 0xf0c18642818502 0x5436643c3878e 0xeca1e3c81d002e))))))))) (q (q (q (q (q (q (q (q (w 0x196c4da498d85b2 0x140410f81ba956b 0x1ae417389e0956f 0x6240da49e18d5a) (w 0xe2400289e09573 0x341e34005870e 0xf41784389903a 0xbce01e82f285e3)) (q (w 0x2a4a1e3c03d0d51 0x1e9c4c746a98bf2 0x233e25b88ce931f 0x2aba295c5710a55) (w 0x12cc4ef45718baa 0x27862f18a0693bf 0x268a081c5fb0205 0x97c4a149a38452))) (q (q (w 0x64628f819084bf 0x18228fc6e70fe1 0x1d4450c4061836e 0x1fc601988d48ea3) (w 0x29d21c6c2b70719 0xd8451b48d58bc6 0x269e1b089a69287 0x19524b4c36112d1)) (q (w 0xd8422e46558066 0x265e1ae899688bb 0x2ab2503c36314dd 0xd844d94a198b8e) (w 0x25d62d189749367 0x21e224ac3610929 0xd841dd48798866 0x21fe219887e8777)))) (q (q (q (w 0x1f92502c9ed1409 0x27ec13c47e58446 0x27ee2318a6284f3 0x896112806d044d) (w 0x263a113c41f12a1 0x28de2fb85f30bea 0x1fc2081c00f0205 0xad44a147f1856e)) (q (w 0x25d61c389749287 0x21fa24ac9ed0929 0x16e4268487f806a 0x7f60fe823294c7) (w 0x2a82289c5130385 0x592537c3b1154a 0x19ec06346d38da6 0x98c4a84a758cda))) (q (q (w 0x175c13186049527 0x9bc3c085f10f32 0x1e3c16a83b4954b 0x16dc552840f083e) (w 0x1e642fc85fb138a 0x2a9613787810be2 0x2ab62fd810104a1 0x1882557c0490f11)) (q (w 0x2a3a55dc62503ea 0x1abc0f34abd858e 0x2afe5358a308d5f 0xef20afc44d02bd) (w 0x171e1c284630b8e 0x275c30a85651389 0x16242454ac18be2 0x16262f1845f0c42))))) (q (q (q (q (w 0x28424cec0ad1339 0x113c4e24a11816a 0xca44aa4ac3887a 0x48c04680588653) (w 0xd5430949558242 0x154426343558c22 0x1de427a877a958b 0x1434280883a89eb)) (q (w 0x176445844f589ea 0x2b2610f8776958f 0xe02565c5f110e5 0x121c1534acd8d7a) (w 0x17e42fb8586890f 0x2b4606d81c0959f 0x21a63bf88690ef5 0x2b4e22a8441002d))) (q (q (w 0x8ca56ac21710ed 0xb1c2634ad7836a 0x16d42d784f095b3 0x196a56dc36706d6) (w 0x9a41514add82c6 0x28ec11780a895bf 0x1e1c1274ae181fa 0xcb411c82970f0f)) (q (w 0x1e1a03ac07700ea 0x1d203bc077065a 0x99c4a840758be2 0x6ca571c4270f0f) (w 0xe4c15f4ae58312 0x6a2573c1930336 0x17c430a4ae991ce 0x2bb60db824295d7)))) (q (q (q (w 0x9bc4c785f100ed 0xcb41918aef903a 0x1ccc52582690656 0x18ea578c21f101e) (w 0x2bc4579c5eb0b9e 0xdac3998a4b04d2 0x203e407821f06d2 0x2bbc1b4836b15e5)) (q (w 0x8e44074aef84d2 0x2bc64ca87a6901f 0x1d2088c111143d 0xdac1b486970532) (w 0x18a453d83ba80eb 0x239c2bb86550cd2 0x1f4c380835b0b22 0x20644078483043e))) (q (q (w 0x1e3428b8a110b7e 0x1a5c40e85f1127a 0x5740a6836b06d2 0x241c0aa8753089a) (w 0xcb457880750e66 0x1e3440783230656 0x12cc4a4435b9032 0x16442b988150ba6)) (q (w 0xd6c40986150a8a 0x87c1b3839d07da 0xdac34b881d0be2 0x1d4c226849f0a2e) (w 0xc8c195832d02aa 0x1ccc4838147101e 0x1e3440c8af100ea 0xd6e1dc836906ca)))))) (q (q (q (q (q (w 0x1fd41b3c0490385 0xfb628b83e106d7 0xd6c40583db06d5 0x113424f83ed100e) (w 0x241c0a381550ea6 0xc8c57880750e66 0xcac196836506d2 0x1e34407821f0a2e)) (q (w 0xc8c3c68aef1032 0x1d640c832b065a 0x79a195c1570919 0x8d43df432d8a8a) (w 0x103c49e407580ea 0xd9610a859686b7 0x1e32140c28104a1 0x9fc3c6407580ea))) (q (q (w 0x87c534807486d3 0xda613483690f7e 0x20521b5c26510c9 0x16440cf857315b6) (w 0x145c10a85590376 0x1dc51b881d00ea 0x1de122832306d2 0x1dc3d389ef00e9)) (q (w 0x1de10a82a280eb 0x1822191c21f14d1 0x18221b4c557085e 0xb941de43ed8aae) (w 0x1a5e2ef889a8aaf 0x1e1a03ac0750ee1 0x15644b74701885a 0x1dc611b878c8e67)))) (q (q (q (w 0xaa23c3c02d05c1 0x1e9e0b1878d8446 0x1d23dfc1611201 0x8402640758ee2) (w 0x10f422787528ee3 0x10fc07747d388a6 0x1fd6412875f08a2 0x201e246833b091d)) (q (w 0x1d12405c2d9076d 0x203e3cc878f08a6 0x130a409c1710249 0x275c4de48158a1a) (w 0x100408348198966 0x19d240ec11f024a 0x1d442849498826 0x1e603a807890a3))) (q (q (w 0xa3a453c075114d 0x1d431c428f80ea 0x5e03a80168c73 0x3200ac0750029) (w 0x1d4537400d80ea 0x1d603a8ad2937b 0x38a50fc44f1335 0x11343b04a6f825e)) (q (w 0x11343aa4ad39072 0x5c3584adb903e 0x2bc62fb85ba95df 0x2282186c03f0619) (w 0x3436e48a18aca 0xaea579c015002e 0xcd457ac015002e 0x6216ec2df05ba))))) (q (q (q (q (w 0x2bde00a800d002e 0x1b9257cc38f0b75 0x2bee0068015002e 0x16ea450c4491141) (w 0x1f4c3fa4afd872e 0xa2c1194aff873a 0x2c0e1a082fe9603 0x16ea582c44f15ed)) (q (w 0xc1c1da4b078966 0x17cc3f043078762 0x110422a89c49613 0x2c3609988e09617) (w 0xf1e27883c709d1 0x2c3e2f5863d0c61 0x2942588c5ef05b9 0x11fc31d4a51843e))) (q (q (w 0x2c5622983b69627 0x3400a80170db1 0x2c5e00a87088db3 0x18ea58cc5f71475) (w 0xf4223cc5f508f2 0x103c4b943d18be6 0x17cc2fa801692e7 0x3400b8b169637)) (q (w 0x15602a8124962f 0x2a258ec44f162d 0x275c5884b1f81fa 0xa1c1194b119482) (w 0x1e2590c5d30362 0x1232590cb210512 0x19243084b2382a2 0x240a593c563164b)))) (q (q (q (w 0x492481c2c712ce 0x17b4006845500ae 0xd4c17040578bde 0x17bc02b88eb05ba) (w 0x15e22981250bda 0x178c17483391469 0x28644af848b0bc2 0x1c2a475c4631162)) (q (w 0x259e019803712ae 0x286615a8a190fb5 0x297a4d5c35f1355 0x9cc0ff4a3588c6) (w 0x9cc04e85ac9653 0x178451988b10a5a 0x201c2088674813b 0x56432c4b2b891a))) (q (q (w 0x9944a04b2d8292 0x2cbe01683b49283 0x2cc60c9819b0df5 0x8cc12781f70369) (w 0x8cc0c4824e9667 0x58c33c89ca8313 0x24ac0e9848d012e 0x2cd64e6827308c6)) (q (w 0x27ee10f851713f5 0x1d459bc6490c25 0x1d62f8824f03b6 0x2cca498c2611261) (w 0x2043694b338312 0x2cee52d85ac9673 0x1f6c59ec4630779 0x70a59fc2b5056e))))))) (q (q (q (q (q (q (w 0xa742464a85950a 0x2cd25a1c94b1683 0x7dc55c4b45883e 0x89c20f8b429573) (w 0x2d1e13087569687 0x2d260cd81930031 0x186e2d0861b09b5 0xc023a6c2bf0e99)) (q (w 0x654372430185ca 0x65400c4b4b831e 0x118c5a14b4d831e 0x2d3e0c1820c9687) (w 0x2cda34ec45f0d39 0x98448f4b51881e 0x2d56131822696a7 0x28c625384fb1461))) (q (q (w 0x2cda542c2131509 0x2745954b578be2 0x2d66204839a813b 0x287a5adc12f077d) (w 0xe0c1de4a1f887a 0x2d7e25a854296bb 0x6460d685d30321 0x2d8626d85a113d1)) (q (w 0x2a845b1c02d0765 0x1c142f88a3a9543 0x98c0cd81930f32 0x2d96134826f0f02) (w 0x2c7a5b3c57314a1 0x2aac0544b1f872e 0x64c3828aab872e 0xb1c4494b698336)))) (q (q (q (w 0x2db63c7879516d7 0x2d9c3b98b6b0ef1 0xbd4178823916d2 0x2a407e878096cf) (w 0x64c5b5c70504ae 0x2d9c2d98b6d0336 0x2d9e11c87830472 0x1c125b7c26f0f01)) (q (w 0x93c0c28b718336 0x16bc1348b6f163e 0x1ada5b4cb6900ee 0x2aac5b9c19b0326) (w 0x110459389ea9557 0x2aac2d78b3708aa 0x2da43b982270efa 0x89c3cc4aab8472))) (q (q (w 0x2aac5b64b698f1e 0xbc45b387830472 0x8e407382f507d2 0x1e241ef87909557) (w 0x8e43cb82391556 0x1e642f88b509557 0x1bac3c78b35168a 0x8e406b88d916de)) (q (w 0x16dc05448d99556 0x1e0a555c0fd1476 0x8e43cb823911b2 0x2dac1cb870491b3) (w 0x1de03b819b0326 0x2cd631285a10989 0xa9c34c821d0cd1 0x107424286230cea))))) (q (q (q (q (w 0x131448185a10952 0x876233845f058e 0x1e2c3c286eb166a 0x1dc3ca82c70a36) (w 0x1e443c783df0f12 0x83203bc23901ce 0x2da40cd81930be2 0x12a65b786ed16ca)) (q (w 0x144c48180471569 0x12a43ca821113ce 0xf7c2e887890a36 0x1e143c5878f163e) (w 0x9c45b787910dd6 0x8e4073807704e6 0x107433a407791b2 0x17842f188eb0d4e))) (q (q (w 0x28d4458835f05d2 0x27ea254c3b91432 0x12a440287d70e0e 0x162254c4d305ea) (w 0x144e092861506b2 0xee41f484a911b1 0x19f404e44a980ee 0x26ac35386ad02c6)) (q (w 0xe143148a3505d2 0x1bac3c2878b0f1e 0xbd4254827304e2 0x1dc1dc846307d2) (w 0x2364269823901ae 0x8e43c182390ec6 0x27604486d280ef 0x11542208b2715ed)))) (q (q (q (w 0xd1c26343e9966e 0x19f6165895f0953 0x1dc356c2390f25 0x2366131879880ef) (w 0x26543c048eb96d2 0x3260648b1e9207 0xb8250ccb550ef9 0x1924439402b8056)) (q (w 0x15e1f280e900ae 0x1da439c2dd0769 0x64c5b8405780ae 0x2ad644e8794946b) (w 0x9a40738aab146a 0x1e644e48781158e 0x8e402b83d90f22 0x279c43b405780ee))) (q (q (w 0x15c3c14077950a 0x15e11c87930472 0x8e4073c9310e89 0x54456e405780ae) (w 0x2c7e13082a495bb 0x15e11c80570ec5 0x1e0a593c55b140d 0x15e02b8b378472)) (q (w 0x2d1610882610545 0x2c1202bc0570d59 0xb1c59a4b05887a 0x1e040648a350f2a) (w 0x28d25a8c6250bca 0x26543c08b678192 0x2da410e879496d3 0x1bac3c4851b16a2)))))) (q (q (q (q (q (w 0x1e443c7878b0f0a 0x1514592421d8472 0x1e5448185f111ae 0x241a481c23916d2) (w 0xb2c34c86b915ba 0x189c2f085e3166a 0x1e2c3c286eb0c4a 0x15144d24b358a22)) (q (w 0x19243088907043e 0x2cd422d83c90b6e 0xbb44bd87950a22 0x87448187970ba2) (w 0x1e443c7876300ae 0x214248421d8472 0x1ae443b840f15ba 0x240e2a2855f0c2a))) (q (q (w 0xb2c4bdc07d14c1 0x70c48184c703ce 0x1c1400d821113ce 0x7240c2851113c2) (w 0x944127879501d6 0x2dbc2f880c916ce 0x874134827304e2 0x1d143c587850dd6)) (q (w 0x8e43c8878f0ec6 0x27ea064c23911d6 0x8763c587850dd6 0x2784288867d00ed) (w 0x94451a80eb0f2a 0x9a413982711476 0x1e643c085f1043a 0x3242318b431392)))) (q (q (q (w 0x1e2c3b1878f0e8a 0x1de11c86eb0f0a 0x3260c9819b0db9 0x58c475c217054d) (w 0x16603580589207 0x8e43b1893100ed 0x152c4cb4077966e 0x4fe09f8104934b)) (q (w 0x189c31285e3140d 0x2cd62b98b6093f7 0x2d0e1d8840f12a1 0x1dc02b88b501cd) (w 0x1b414b40e78472 0x22d60ad8b1e852f 0x39e11c80e70ec5 0xe3c3cc82631685))) (q (q (w 0x2d4644e8840963f 0x1dc02b8239163d 0x8743c840e781ce 0x2aac016874c843b) (w 0xe743a2880f162a 0x93c0c286ed0bfa 0x2a6c06a89310be2 0x27243c0821d04d2)) (q (w 0x8e43b182390f22 0x356073807700ae 0x2d0a10ec6491595 0x2ad45b28a350726) (w 0x17644a08745158e 0xa92407c7990f22 0x203a4a0c15b04ca 0x15c11c80e701aa))))) (q (q (q (q (w 0x4fc129405780ee 0x15c3c14077849e 0xb0c26340578472 0x1eb42f883e881ab) (w 0x1f145a289990eb2 0x8e402b879281cf 0x63c0ca870480af 0xfa61208056827f)) (q (w 0x203e1b183610c4d 0x58c153808b0921 0x2aae2338b228117 0x142c2aa8379130d) (w 0x295e1c88a568a17 0x23ba532c57314c9 0x2b9c1d943e987d2 0x17e44394ab585b2))) (q (q (w 0x1892439c5b70bf6 0x2b1e2f1845f1682 0x1252254c3410951 0x21aa24ac5a30bc2) (w 0x2c5a0d6c5d3035a 0x281a435c4550882 0xdcc2484b1588ce 0x258c22c4b1f883a)) (q (w 0x1952591c61306aa 0x83c2434b418aee 0x2d0e02080e4841f 0x118c444880705a1) (w 0xe5028003018e 0x2b52444c4171419 0x2c543124a0d8a92 0x17c43094ad58c46)))) (q (q (q (w 0x198e33186c0962b 0x136a360c5650c29 0x2b1c4cb4b6183e2 0xa8c2cc81f30ade) (w 0x145c10f81bb090e 0x65c39141f39556 0x121c2c48b26932f 0x265c28b821f03e6)) (q (w 0x22c55586df0e56 0x269c503820e890f 0xe9416589fb08be 0x1cec28483a113ce) (w 0x2aac36f872b090e 0x14844be420f8116 0x7cc39784b30e46 0xb2c1a182c50e76))) (q (q (w 0x2b5439b856b0e7a 0x168c1c28623135a 0x83c4f283a70756 0x22e36f872b0116) (w 0xd54200896d162d 0x17c454d86110c26 0x7ce134826f0e4e 0x184c2eb890315a9)) (q (w 0x22c207841d0822 0x1b7c395864903e6 0x1c22045c3e90e72 0x5da107c18f032a) (w 0x86415342c580da 0x22c200c1610687 0x16ac0d38180890f 0x152c0f3490389b2)))))))) (q (q (q (q (q (q (q (w 0x26444d38053039e 0x2a242f8824e93f7 0x79c0e4817b0376 0xdbc19f833d009a) (w 0x1244137826913f6 0x2cc07186670cca 0x31c4858a7b016a 0x123423189cb0cf2)) (q (w 0x9c43348991133a 0x5ee0b089b904e6 0xe940e784b11205 0xbec4d982f905fa) (w 0x29ec0bd8211009a 0x31c48580e3016a 0x272c33486790d12 0x26744c8827104e6))) (q (q (w 0x187c23184911372 0x2c92026c161091a 0x69a0bdca890be2 0x6040bd81c309b2) (w 0x153416883a50b56 0x12c417381e70a8a 0x29ec34586ab039e 0x19dc33d866f0cea)) (q (w 0x39407180b5018e 0xdd410b808500fe 0x118c30f804d06f6 0x26e434e848d0922) (w 0x9cc1378991133a 0x121c0b0846104e2 0x724196404d8116 0x5ee2f8824f0c2a)))) (q (q (q (w 0x16b43b2817d0375 0x296c53d84b1046e 0x2dbc544879f0d72 0x2d41cf805302f6) (w 0x196c207826f04d2 0x9c433386650cd2 0x74530418184e6 0x23f40208002803b)) (q (w 0x37c07289b913ce 0x69e11b87648007 0x5ec5b78a890006 0x604072858d003a) (w 0x9a44e586a10cf2 0x103c138827304de 0x26e4208841d0842 0x1754119400382c2))) (q (q (w 0x5dc09287450eae 0x77423180bd00e6 0x61424780e31472 0x13c03f807d12da) (w 0x17c40bd824f0c2a 0x45c3b2418180f6 0x6045b78a89046e 0xc137826902c2)) (q (w 0x7a2001c421081e 0x93c30a81c90a8a 0x69c5b741178be2 0x2d40298117822e) (w 0x45a029c26f04d2 0x199402980e5003a 0xa6c10b82110cce 0x9a40b089b90006))))) (q (q (q (q (w 0x103c138827304de 0x1184026841d0842 0x121c045816107d2 0x1362a08a388007) (w 0x70c34c80dd0775 0x45e18a892880a7 0x17842f1810d01ba 0x223a086c6250b46)) (q (w 0x1ddc0e180e781ce 0x188c07380528303 0x4340c080dd092a 0x844153815d029a) (w 0x1f7c40685fd0eee 0x157c59d40e78e1e 0x1fa447384ab02fa 0x6ec0e183a1008a))) (q (q (w 0x640cd8833111e 0x203405a80ad030a 0x5f63bb870f0fbe 0xe1c1fc840f02f5) (w 0xb2c52d858d14c2 0x20cc44789e7120a 0x10403a80190336 0x1ddc3ef880d01ca)) (q (w 0x2a6c07e80eb046e 0x1c3c2fe83bb0eb2 0x103c01183aa80eb 0x15141a4861514c2) (w 0x1d414e81e503c6 0x93c0e4817d0d22 0x1eb454d85f101fa 0x2664134827304e2)))) (q (q (q (w 0x8dc3bb80e70422 0x1e4c3ac870f101a 0x1e4a011c0030116 0x39e3bb8075846e) (w 0x22c011815516a6 0x115436040038006 0x22e5aa873e8047 0x292a0bec26310b9)) (q (w 0x5f43be81818422 0x5f61f480030116 0x8cc2e985d51059 0x152c0228876834f) (w 0x145c4d08b1f0386 0x72412741cf8d3a 0x205c0e741e983ce 0x118413882730fd6))) (q (q (w 0x28645aa821102c2 0xfa4001817d0116 0x5f611b87988117 0x22e001808b16aa) (w 0x73e1cb80cf0799 0x29d217cc0b51685 0xa6404540338066 0x8dc3be408b8c32)) (q (w 0x4044f542fd8f32 0xcb635088fa862b 0x28242a484291111 0x9cc13888bb12a2) (w 0xc1f48739106e 0xd2604586190532 0x22c1918003106d 0xe1a482990c32)))))) (q (q (q (q (q (w 0x39a1a4c15d0cd1 0x130a001c08b0006 0x2dca045c4a709f6 0x17e44b540e7832e) (w 0x12b443b436f8666 0x164426c833d06fa 0x15cc27f88d50b2e 0x105c302437585ca)) (q (w 0xe861c28556873f 0xf3615a82b909b1 0xe842358a6d06e9 0x98c09e4375843e) (w 0x11ae0c7872c827b 0x21b403b840904a5 0xb8c1e044878be2 0x61c16044ab89e2))) (q (q (w 0x12c610c8978830f 0x2a606680f70151 0x33601880350381 0x3de022804908d9) (w 0x87c55b81c3034a 0x1240e0446d8a02 0x37407a80f689f7 0x25432945ab8062)) (q (w 0xacc15c84c08ccb 0x19ee0a689608cef 0x2bba345c12b0da5 0xe0234ec015001a) (w 0xd22331c04b0cc6 0x8e43cc4349829a 0x4f4360c73f0d57 0x1fa6139846c8da7)))) (q (q (q (w 0x16442cb833d135a 0x20b62b98501043e 0x6941a487e9054d 0x17842f184db0cea) (w 0x164419e882d0b42 0x140410f85730b2e 0x1df438c87eb102e 0xc24186d3027a)) (q (w 0x1fa60188b3889b7 0x70a444c9d101c5 0x1554476488f8fd2 0x6a42d581c091f7) (w 0x240e2aa88e70b32 0x165c28e89570d49 0x16ac06d88011356 0x20f425981c30092))) (q (q (w 0xaa44e586891206 0x1c6400184831412 0x145c10f8841102e 0x6ea352c27304e2) (w 0x1a24481c55515d2 0xa7449780451396 0x9c410f851704d2 0x25f44af882e9217)) (q (w 0x3dc2b5833b0672 0x205c38c85990b22 0x24a602488010a2e 0x66c3548a3b0e59) (w 0x24a42a289df0326 0x12cc28e82610ebe 0x124400890b107a 0x174c352829d125e))))) (q (q (q (q (w 0x9c413987b30f32 0xc241826904de 0x87c42088170e32 0x14c31246a58a2e) (w 0xc24188fb0c46 0xa9c0ae814d02aa 0x432029c517043e 0x145c0e180dd0776)) (q (w 0x5540018483021b 0x87c153815d029a 0x1c643f588170d4a 0x7bc24a46a98efa) (w 0x1aa42bb86230c4e 0x1b4c35282a702aa 0x4f43be821f0a2e 0x7be001848309b6))) (q (q (w 0xeea08bc5a3022d 0x125631186250aee 0x45e2f085e3022d 0x1cea26dc15d11d5) (w 0x37a0d6c73d035a 0x7ba352c1550166 0x14c452d41ef846e 0x4f40f787988d53)) (q (w 0x1b4e2a2859083df 0x12563128a0f0929 0xaa2354c5a30d51 0x3441b748eb82b2) (w 0xbc439b85710796 0x124c17a8375162e 0xe0422484390932 0x151419e861514b6)))) (q (q (q (w 0x134c2b985910b2e 0x17c413480030906 0x199c35d821f0e56 0x1cc436f827304e2) (w 0x10ac028811881a3 0xe1c20c83f880a3 0x4640288a068233 0x1b2c3548a170c42)) (q (w 0x43c0f140518cda 0x1cac36f805180a2 0x8ca08cc1c90e62 0x4641dc80a3121e) (w 0x174c391851701d6 0xaa40ac80d10e7a 0x9cc13880030906 0x2a6c0f9821f0212))) (q (q (w 0x145c13485f1049e 0x281c36940d18e46 0x46620784190c2a 0x12a068c26101a1) (w 0x257c4ab81c305ee 0x25e05b8113012e 0x3460f7823901a1 0x25e33c8661012d)) (q (w 0x9bc089c2390e4d 0xcf41c040d181a2 0x3420f1c5910b2e 0x145c0e040d1846e) (w 0xd4373821f03e7 0x289c3d842f78062 0x14c408c83a686df 0x14428b8385012e))))))) (q (q (q (q (q (q (w 0x9c400184830552 0x2a6c075821f04e6 0x1e143b1824f0392 0x9a413787810be2) (w 0x5643c586eb1396 0x9043b1826116a6 0x1460f780d10e4a 0x1514154809d0b31)) (q (w 0x113410f85170c2a 0x120c39887210e46 0x7bc00182390be2 0x25e028827304e2) (w 0x94401189d70629 0x14243a18779089a 0x25a068c5f10a2e 0x21443f409785ee))) (q (q (w 0x1cec0dd81c31232 0x166458b83370aca 0x2ab430a854512da 0x120c3908723089a) (w 0x242448140eb8be2 0x46613889cb0d12 0x8e407543158536 0x25c14d826904e6)) (q (w 0x9a40f7800301a2 0x25e137811300a2 0x642075c44d0c29 0x1c8439e873b1476) (w 0x8dc04b41138be2 0x4944b68992812f 0x11342f886151582 0x1d143928aad02da)))) (q (q (q (w 0x14404b87810323 0x7bc001826904de 0x25e28b872280a3 0xdd61308051108d) (w 0x275c259824d162d 0x74c39d87370046 0x4ac09385d311f6 0x15dc04e873d1402)) (q (w 0x15142c885990ae6 0x1c8439886df0c2a 0x1c8c226821f054e 0x17c400184830e42) (w 0x9360fb8ae4824f 0xf42015c3530055 0x173c58043538b96 0xfe62e6847887a3))) (q (q (w 0x2c12215c63d1141 0x17540e74479888a 0x15c62e78af0839f 0xe82330c0371355) (w 0x166c30d43a18b92 0x1a260db89f48c37 0x2c1a0e8c5e703a1 0xae450d45e78ba6)) (q (w 0x7603e801c8573 0x2cd203ec5c514c9 0xd7404e46a98b8a 0x1b2e0618a82813b) (w 0x3da272c5cf09c9 0x26e459540f78062 0x45e2ec81168da7 0x2832255c5c30955))))) (q (q (q (q (w 0x167400248a184c6 0x7462a581d0800b 0x3da00ec0310039 0xd7423640f786ba) (w 0x81e10388a088db 0x49a002c3850009 0x7bc1ba8051046e 0xa1c4eb8586824f)) (q (w 0x25c08981ad0e76 0x113409384fd0a12 0xc30c83750e42 0x964423411383de) (w 0x49e089872700a2 0xa9415180870d15 0x1b7c13a862504ae 0x49c39385e50e62))) (q (q (w 0xc24180510226 0xa5c28940878472 0x494090802901f2 0x5b422681910be2) (w 0x186414c87450e4a 0x7bc1ba80870006 0xa9c095888e8227 0x145c2f2862504ea)) (q (w 0x120c028878b0f02 0x87c1ba80870006 0x9043b240878226 0x86415182570e4e) (w 0x146089808700a2 0x1ec43d78a8b0f45 0x1462df8050810f 0x142089c5bf03dd)))) (q (q (q (w 0xcf42364127948a 0x334095c5910b2e 0x120c028821f0ae6 0x21fa0c8c2730006) (w 0x79c33e859900fe 0x69c41d85550376 0x120c10f84f50322 0x28c0e482730006)) (q (w 0x2ae402880d71536 0x6dc08985f1049e 0x4aa03fc12704d2 0x9cc00184830ae6) (w 0x4ae28b821f00a2 0xea4298832d1395 0x28ec36e41918d22 0x2cc3ae81850336))) (q (q (w 0x4ac0d383850322 0x12f428b89670866 0x35c051812700fe 0x2ae454d8051043e) (w 0x9a408985f1049e 0x15540f2407f836e 0x10cc095883b1216 0x14410f84f505ee)) (q (w 0x1fc2ea824f0392 0x44c2f881b704d2 0x3400b820c824f 0x2ab401189d7034f) (w 0xbdc095875d089a 0xe406781270d4a 0x1fc2ea8b33017a 0x1440db81130be2)))))) (q (q (q (q (q (w 0x1ec203fc2690006 0x9bc03f86ef0256 0x29e0538b5880ff 0x8cc0cf85170375) (w 0x14410f80d70146 0x44c54d807f0ba6 0x27c01940cf84d2 0x1a940a9890b0322)) (q (w 0x9cc05988651242 0x10cc0db82f704e2 0xce28b821f00a2 0x27e10f84330231) (w 0x159c2cc833701ed 0x113430a893d12da 0x4662f884830eb6 0x6ec15e819f12c9))) (q (q (w 0x21b41cb81850336 0x15ac04f81190966 0x11433386bb03c6 0x10cc01981c30092) (w 0x33c1dc851705ee 0x6dc08985f1049e 0xc2418051043e 0x134c138827304d2)) (q (w 0x21a04fc07f0ba6 0xaa437883150362 0x1840a3817102d6 0x297c0198747089a) (w 0x199c35d81e30c3e 0x70c02480450cc2 0x27c37787a50a2e 0x9bc03f84d30ba6)))) (q (q (q (w 0x35c1ce827304e2 0x14410f81130bfa 0x432019c0030906 0x16442b985770fce) (w 0x17f42f886150a8a 0x145c00184830226 0x241c0ae814d02aa 0x1440db82f7101e)) (q (w 0x35c1ce8061043e 0x241c0a381130bfa 0x6943a8406180a2 0x189c2f1861b067a) (w 0x20b429385910b2e 0x10e43ae87530ae6 0x44c030844d0892 0x145c0018483043e))) (q (q (w 0x241c0ae814d02aa 0x1440db82f7101e 0x12ac0bc8b4080c3 0x232c51c81dd0b22) (w 0x18544eb893d123a 0x1d2c2f885170c32 0x12aa03fc75b0966 0x1d4c06c853f045a)) (q (w 0x103c22484391256 0x2a6c129828700fe 0x1d6c259886d014e 0xe743ab8053070a) (w 0x5740aa80030bfa 0x6dc17b880f120e 0x1842e9821f00a2 0x18608985f10066))))) (q (q (w 0x16442bb85ab0385 0x1440a6821f0b32 0x17c4075806080ff 0x203c03f85450226) (w 0x120c28b8033120e 0x11344c240618006 0xe7403080878d12 0x51c001811301ae)) (w 0x87c01982a3120e 0x6180a2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1008876143438897217),(2,1159778962943530988709957474658654256957014020),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(14,23576857594766550171230217),(17,1139548160047816861),(21,125357748953229),(23,89070240825351),(25,55313042251835496605409321),(33,66498742336053757865033852),(37,9740205143287027277828),(38,15235113127),(40,69824693149720),(41,21104009744060770074014781397979570182),(42,990904628702060689),(43,76775054551657472173531254),(44,112160857497732),(48,64684283429735668109549609),(51,14942214005766452543494),(58,15033770080),(59,9224353924389289558162),(60,95668115996806),(62,572014334193483838),(63,2576133446147861253672043542814753),(65,59380607361033),(67,5132006766821482387412633019457577),(69,59380540940329),(75,92369178140696),(77,12953387048),(78,237708969987889299084955287558),(80,727940178934465571109608898568),(81,117658147291287),(83,117661972979867),(84,945856537733341331),(88,184665178854596613),(95,382823562593116179),(98,1252017190694215698),(99,1252047977422446610),(100,126459206320230),(101,8191327264457341984921),(102,57177826205703),(104,76472859981245209411133468),(105,963857191877664914),(106,108309143945317),(115,15369125928),(118,436899747496984607),(119,1135035763589218428),(120,16913014908),(122,46734680629268),(123,237708971094752496350132379657),(125,75566055071195379098968221),(129,14698373267),(136,382851052397142045),(137,138546988621889),(139,314473947989597450677443067924),(150,11274813480),(158,8523849793),(159,12215197842),(169,184663529318678545),(175,9445872500150610411605),(179,9335178522157537624112),(189,9335043397681209016332),(190,16912818300),(192,436884902143926297),(195,124804368744580),(196,75566940379785334338379926),(204,9445881518899301408958),(208,118780799154817694094180418),(211,75566940577960761782059142),(212,1324114368627269666),(215,1040435979809480854),(217,819750800968704162),(218,1035923583082487970),(223,468414496172720153),(229,8523358267),(231,999917878961954963),(232,58830785101883),(233,51682885672982),(241,101553827599752209413570576),(244,9224227823595561549836),(249,26391030841352),(254,633902378359595160187235066006),(255,436884902144081951),(259,2535524053240387856300673834663942),(260,60480119676975),(261,53836208575439373411277148594419032068),(262,9224480011433349791876),(263,92918934290456),(270,76776124606953677032743069),(274,12886352040),(275,572025878663045180),(277,486447587655114800),(294,100067035119783),(298,75566497657927564705153178),(303,68725986779165),(314,69826907693103),(316,21103969179244283702493935295879520262),(317,1157564200911495232),(320,1126028562656616602),(324,1126002723462045853),(327,1148522920890466438),(344,89070240825411),(348,250093812170447533423001124868),(349,887298196832829572),(350,109412279795844),(351,950348591616016516),(352,1022406185653944452),(354,8265006132368407511192),(356,1053962173800874068),(359,11953868503918762827780),(360,11953940561512800755716),(361,11953940565911115702276),(366,1053968221517553861),(368,1026932878649892996),(371,179226167279687),(372,179227241021511),(373,60480388137001),(375,14362935495),(376,15436677319),(377,15436792007),(379,11274821639),(380,382828510462550021),(382,16912449576),(384,3837386685926861209608),(386,292766965087723561),(387,990909030104375495),(389,1139548708125474840),(390,7969930299079227113481),(399,53330676506649),(400,14942340130748496445506),(401,68723839320105),(402,923326993851793540),(404,1135036313747824852),(405,436900847075696665),(407,986377388634980484),(408,1058434982672908420),(410,128657491853447),(417,4362584096),(420,118477608307068424572575750),(421,14228660308),(425,1153061708111863998),(426,140754468946125),(429,139104999022685),(434,60480119504937),(435,468414496642506777),(436,68724644610077),(437,562985690300915737),(439,7932937721838159315002),(445,436899746289295377),(448,12396644407632368042000),(452,1144042962843959422),(454,262469585527588075253608267780),(460,1126035161941237907),(461,981902380739747986),(463,563017029738209340),(464,463922444504834121),(477,20604981281222445425494349635869868038),(481,67405547480326508163293320),(483,74357719596934553090203814),(485,999917878962077846),(486,531485236149411907),(488,1148520721598955670),(500,1144037463540572278),(502,68725651382332),(508,1148548761561784510),(511,9445881518899032973502),(512,53330676531225),(522,572010485097168925),(525,68725584134173),(530,53331481591837),(533,1148557008570163405),(536,2150173130585465956269840052797468),(537,6979969072),(558,2150175607069896720337866078683142),(560,2147688455),(565,1135000024628887676),(567,12913288357932669026334),(568,12913288357382577635358),(572,1139539363417989216),(575,1008928926708973726),(576,1144037465621479582),(579,76473634906625891932274834),(586,11602052058593753929554112658041506710842209599494),(596,57181383401549),(600,60480119676993),(605,1053968771944571042),(607,564532698138107373520033136656),(619,609123930056815521866140803080),(621,35738288857105),(626,631424986422665525107220734102),(629,1071984270166769830),(631,8781690628810659405990),(637,3837251556495415623705),(645,55531847360577),(655,415961757322706005379592093700),(661,1157564200911634496),(663,283744370790965268),(664,46734747738132),(665,9445881518900173562039),(676,8389484604),(683,4353895523839958990921),(696,1148542163887808695),(702,13503584176538450182190),(706,131407344877742),(708,4686004479408149856347),(710,17614096571487847502423012084151386128),(714,60480387555345),(719,141304291655745),(724,468408999084417065),(725,15952460154805162981830930552244609033),(728,138003206545604),(739,572010484829167686),(755,1126026915805282487),(771,4612172464368527310908),(781,4686026994657910317094),(787,69826371108926),(788,531476438915391510),(795,1153061708313116862),(796,1148522920622030982),(806,14351864145614343290884),(807,14352044320389790793794),(808,14499438098204019703812),(809,14647012050793696116740),(810,1764762774112797123438590556241924),(811,14794766178158820032578),(812,14610172612439680614406),(813,15089787958356128956422),(814,120960776315027),(816,3763460089245669244944),(817,237708971094869580593655521284),(818,14647376859956772913156),(819,14351918195407746891782),(820,14462598659850004201478),(821,3219733),(822,14794640053176776130566),(823,3219781),(824,1315893708236805254329856215789287278739849222),(826,14499618272979467206722),(827,59380608049219),(828,3252503),(829,119686534126683053747281926),(831,3219739),(832,141295767789633),(836,8117522257818525302825),(839,3350823),(843,68726255222843),(844,61029875048489),(845,89070240825423),(846,1053962173263970376),(847,3252551),(848,3252549),(849,3318085),(850,382841704400756758),(852,572014334193680422),(853,16912687228),(854,15033639008),(855,17946728118701922802241240116733640708),(856,900808995714924616),(857,14610298737421724516418),(858,77078245480484178364817503),(859,756693807639068712),(860,15053020595190753755202),(864,16912449560),(865,53332622876749),(869,436896994691325960),(870,1144003375592931454),(873,118780872923781789446062112),(876,1053967671761666148),(877,729668911339962396),(882,963859390498111574),(888,837765198806908986),(891,954852191243370580),(893,864780198695960640),(896,69827377668125),(898,100066430959748),(900,729666712316706840),(918,1134996176338190460),(921,8523849820),(934,8117526748223073468548),(936,386269332112014665571836854288),(937,1053962173263609884),(949,14227767360),(952,193140409339130255956431208457),(963,125358017413317),(966,35738154696721),(976,837758600931737658),(979,53330676514833),(988,1026913082406707240),(991,53330676514841),(1000,57177356312593),(1001,1139539363417989148),(1002,140200686084250),(1004,140200283398314),(1006,130306423800013),(1008,1126035162545299666),(1010,20771013044145257318815126102156230662),(1012,237708063293524588113074257929),(1014,138003475005653),(1016,3136320309993406652420),(1018,9298212976966775767068),(1027,53332622811168),(1029,1031445275444158665),(1031,8523472958),(1033,1013430872974696588),(1034,59380406698025),(1036,628950013591906851331667361990),(1038,6862909458232288362636),(1059,4362584124),(1060,8449599696438547857609),(1061,15436529769),(1062,436899197472735261),(1063,139105066270805),(1064,1013405584475791494),(1065,8389099579),(1066,2150158270771006118228631549427716),(1067,1204384537726240818980212047056993556944175108),(1068,139105067114622),(1069,125355601059972),(1070,436884902144081945),(1071,563003286043729945),(1072,9076798002144061595846),(1073,1139548160517644445),(1074,292766963879616537),(1075,572010485164728352),(1076,76775275804466976993443880),(1077,9335106465116410019864),(1078,1139545960823275707),(1079,436900846606229533),(1080,9076770979996407218326),(1081,1130529415317070011),(1082,1013428677710069917),(1083,2150158270771006118235229424582662),(1084,2190757759855970693670736626958342),(1085,1004422574141300882),(1086,10268180520),(1087,2190757757739575665019350268755984),(1088,117108324352147),(1089,954858789118541908),(1090,7248584772),(1091,53331616079897),(1092,74355948493227878307274760),(1093,140754468954238),(1094,120960977666261),(1096,9445881521099196866743),(1097,6913040452),(1098,6980149316),(1099,135802438246554),(1100,68725651243067),(1101,68727664844860),(1102,69827377799233),(1103,8523368657784919367830),(1105,35737349390365),(1106,1062977070912282820),(1107,9224214298506116071558),(1108,436899746758762521),(1109,124809335472341),(1110,140754603188444),(1111,68726255484988),(1112,572024229395619902),(1113,138001259675772),(1114,53330676531229),(1115,9408979025751650787518),(1116,436883800551792660),(1117,1135030257842659389),(1118,1135009369000779837),(1119,1134990673343651864),(1120,572016533284118608),(1121,8707908163813708046537),(1122,117112082825309),(1123,139653010940059),(1124,8389607484),(1125,1144051760346538171),(1126,69827377856572),(1127,1148547113166889158),(1128,486445940870610961),(1129,486445940870750225),(1130,69825901322327),(1131,7248601189),(1132,138550679445565),(1133,57181383295024),(1134,68727664902209),(1135,139102919499972),(1136,311984466277949301900057903110),(1137,563009334029361212),(1138,1040457422434017446),(1139,59380608049187),(1140,436889300727308313),(1141,292766964349378577),(1142,67627213717605),(1143,17046904958),(1144,6510092317),(1145,328785314464317460),(1146,9076766473646993752159),(1147,7248609359),(1148,4362584123),(1150,328785314934104084),(1151,3578997135614385790996),(1152,4362567712),(1154,468429892288544788),(1155,35738288988192),(1156,843877),(1158,75323526217769),(1159,91816200634409),(1160,59380406493252),(1161,59380406591561),(1162,292768064666312729),(1163,292768064599203865),(1164,6778691657),(1165,53332488560672),(1166,468400752277266437),(1167,35738154770464),(1169,40135395975193),(1170,436884902009765917),(1171,17047232638),(1173,50583374045204),(1174,35738154672153),(1175,4989943235025432755127426062950408),(1176,53330676359197),(1177,563017029805154363),(1178,68725651284027),(1179,1013427027637207197),(1180,120960709206217),(1181,1139528917520556189),(1182,139104999932013),(1183,1144000075715321917),(1184,563003284097843229),(1185,38387305919409498479984711),(1186,8265132254051312369816),(1187,76472823191347002126606488),(1188,973058653721318497155226894402),(1189,572025880072405054),(1190,531478088451285062),(1191,16040419490),(1192,69827377725500),(1193,486445940870815792),(1194,990904078744895620),(1195,531472590490353686),(1196,67626139820100),(1197,563000536661000252),(1198,9076793500193768792262),(1199,50583374045252),(1201,121510733267131),(1203,117655663714311),(1204,2576128491667288936085706539925510),(1206,130307900031163),(1207,69827377856604),(1208,104465886666878),(1209,121509256011858),(1210,698223874893051050564908204060),(1211,563017030879158357),(1212,60480119676976),(1213,1582216129874555527190265345392644),(1214,8781695141208057897161),(1215,563000536660934676),(1216,69825901404198),(1217,8389140539),(1218,102265050898493),(1219,59380607877185),(1220,12953255960),(1221,59380607877161),(1222,1031443076219551945),(1223,1053962173263855674),(1224,6174711875),(1226,35738289135657),(1227,125904282255384),(1228,69823350923305),(1229,1053962173263904832),(1230,50583239335955),(1231,57177356312581),(1232,172881389083390622154782520503118493630470),(1233,56628808564771),(1234,269900248336117315810002976774),(1235,2576128492272046993798200480104454),(1236,137455463973027),(1238,69827176489022),(1239,125354527006744),(1240,10201071640),(1242,123314344747336099095494722),(1243,100067236446375),(1244,6510207008),(1245,108308875485282),(1246,70730573135648049870733469),(1247,69825901109307),(1248,572010484828979259),(1249,436895898602283033),(1250,128657491853494),(1251,1008892082800304153),(1252,572010484829003835),(1253,119688341966159519812812806),(1254,6510313551),(1255,436896998315237401),(1257,831924723608161131886698168329),(1258,571992890763616281),(1259,139103993372892),(1260,68727664713805),(1261,125355601182861),(1262,124801818361957),(1263,1062976521022054601),(1264,572010485097603098),(1265,572015983528288304),(1266,53332421550100),(1267,7181500517),(1268,69827176489054),(1269,1053962173263708200),(1270,5704802324),(1271,1024059),(1272,12953534522),(1273,3837251568591855493145),(1275,572022030372134943),(1276,35737349365785),(1278,436884902009765913),(1279,292766964349345809),(1280,572024230804463647),(1281,436884902009708569),(1282,136127071398036826470888273034426607255556),(1283,314470320990737138909272211462),(1284,292766963879583761),(1285,52232909922324),(1288,468429892288192517),(1289,8389492795),(1290,1071984270166646947),(1294,486447590608248900),(1295,9335106465120168443968),(1296,148635831811342344),(1297,2875671),(1298,53332488216599),(1300,563017030140862524),(1301,8523368657784315240595),(1302,3984965149814021595204),(1303,1076460377775333538),(1304,68726389776425),(1305,572024230268117079),(1306,15369420946),(1307,140204578537530),(1308,15704875175),(1309,1126004372997906579),(1310,215510050996295),(1311,138550948839547),(1312,9335178527112722817234),(1313,9335119980317432561722),(1314,40136536825881),(1315,102265923977274),(1316,131407344877759),(1317,436884902143983641),(1318,140754468692181),(1319,1008928926708973729),(1320,495449290224181289),(1321,972894631594893445),(1322,572022031244836955),(1323,139102919524565),(1324,1126035162545316050),(1325,2576170576490284032236265043787782),(1326,21103583761458660083450233115375697926),(1327,531476438915391558),(1329,1062977070777917636),(1331,53332622778400),(1332,68723839320112),(1333,68726725304412),(1334,572024229798092847),(1335,283744370790965256),(1336,120960574963781),(1337,21103644591356310488466182758950109190),(1339,436884902009708561),(1340,4686004476659773489190),(1341,118780098020886115820675078),(1342,4612122919273994133529),(1343,1022376496021151812),(1344,14462814860124271362078),(1346,468427693869047825),(1347,9335106465118356217914),(1348,12483108922),(1350,53332622934089),(1351,3984965149813551693844),(1352,563009333223923732),(1353,69827377725505),(1354,116561118134321),(1355,117660629778481),(1356,140754468946013),(1357,139100973129882),(1358,77078245480477031539237026),(1359,139649319321726),(1360,1026939476592181448),(1361,121504424362044),(1362,75867511591660569632448575),(1363,116009819324550),(1364,572025880072536158),(1366,120409275457693),(1367,900819983783895049),(1368,1153060608667132061),(1369,1153060609606901989),(1370,1031443076219478150),(1371,56629211242534),(1373,572024230804963375),(1374,3984965149813551734804),(1375,563009334029361244),(1376,9335083946572611281078),(1377,1139539363417989302),(1378,68726456885316),(1380,1008898681950707761),(1381,1153060607123480733),(1382,14462679743887837822992),(1383,138004749836462),(1384,31433842382079912317231127),(1385,9372085521654668328988),(1387,609136019573621938838140371094),(1388,486445941139349577),(1389,9335047913369357680668),(1390,123616244075262640916799494),(1391,105007723020336),(1392,9224317895593143017619),(1393,69827377766429),(1395,125908377297030),(1397,139104060407995),(1398,105565331324969),(1401,1053968771273293926),(1402,8634058123378244501636),(1403,1053965472738410592),(1404,1126035161941205205),(1405,1053962173935091798),(1406,1126035161941205139),(1407,1053963823134769180),(1409,3837341646082565283910),(1412,1148553160682152146),(1413,1139539363417735325),(1414,311989604766107510881617313798),(1415,9408979023553500029150),(1416,9335083946572275925189),(1417,5172633493308538213648956292317342),(1418,140754468700347),(1419,1053962173263577112),(1420,1148522371134759059),(1421,140204578537635),(1422,76473192162267170082062360),(1423,53332018831392),(1424,619039842008679410905312788614),(1425,633901773896586285775943327900),(1428,572010483352567839),(1430,119686534126683053747314694),(1431,120960574963845),(1432,125906967478336),(1433,619044377066954497796020174998),(1435,12886155328),(1438,4686004472810408919110),(1439,963840147165290563),(1442,35738288988189),(1443,963856087936147517),(1444,125909114962016),(1445,117659086766166),(1446,123156644905056),(1447,9224480014182128861316),(1448,9298194910889743523905),(1449,35736879628317),(1451,9372085523310244790459),(1453,4353854987594686259231),(1454,950324398870159430),(1455,9224444023324234522794),(1456,35667370430758769427734575),(1457,118761551708293),(1463,837769594772398143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482633,get4 s2482633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76c3ad819b0db5 0x73c03b875300a6 0x124c22684490872 0x17c430886150932) (w 0x15140aa81130bfa 0x203c0db82f700fe 0x145c0198051120e 0x21c03080030906)) (q (w 0xcc48381470546 0x44c06b839d0006 0x90c2df8051043e 0x14406b8299036e) (w 0x8644fc80508067 0x151410c886880a7 0x1d0c27e844d0c2a 0x1862f886190ef6))) (q (q (w 0x8642b9844d02cd 0x17c442587970e8a 0xcc0298061046e 0x18608985bf0006) (w 0x1dc203bc21913f1 0x3845478abd02ba 0x25ec071407f81be 0x2d4092814702f6)) (q (w 0x8cc3bc80bd00fe 0x28e419b802306b2 0x15144b6821913d6 0x113455685d30c2a) (w 0x1b9c3a180d10ec6 0x1fe2f8824f0ede 0x8dc3a28a3b027d 0x9a4139827100fe)))) (q (q (q (w 0x16fc02880030066 0x14c03081130be2 0x17f408b849480ff 0x203c00184830226) (w 0x21e02885bf09b6 0xa407e81790d6d 0x53409281210a3e 0x2854121409f828e)) (q (w 0x3f42c886b709e6 0x49409085770052 0x8641538147013e 0x232c04380ad016a) (w 0x1d0c22686150a8a 0x186414c86e70ed2 0x17c4001803301ae 0x136c02980610226))) (q (q (w 0x18602885bf00fe 0x1d1407e844d0241 0xd0c0a38237027e 0x14c03f85bf0006) (w 0x2402030c0610226 0x51c1a1407f84c2 0x1d94226826f0086 0x17f406b839d0e86)) (q (w 0x14400180330226 0xce02980610b7e 0x1e02028c23716dd 0x8dc151805384ae) (w 0x184019821900a2 0x14634786d68067 0xde01b803509b9 0x21da030c19508d5))))) (q (q (q (q (w 0xb415d408787ea 0x15cc27f84d8813f 0x33e16f83b6815b 0xef2075c2631135) (w 0x27aa086c3f50716 0x14043b6411388a2 0x12b426c411789fe 0x49e2fd85ba8233)) (q (w 0x382095c02b0769 0x17e43f040e189ae 0x15842a786b882d7 0x5ee1a3843082f3) (w 0x94a0bcc41302f1 0xa2406941918a76 0x6b62db83931666 0x1e3a0f7c40f1525))) (q (q (w 0xa1e39a822d8472 0x1c38442978066 0x9844234315801e 0xcde1208772865b) (w 0xd1e12082630ef9 0x6421bac2631179 0xae426241918bf2 0xe2e2ee839e8573)) (q (w 0x28e21cfc42907d9 0x6342dd43ed8a7e 0x18cc127839b129e 0x10a62fb8aad1476) (w 0x156225805500f1 0x11ae3ed870b10ed 0x240414f855903c9 0x796134824f0392)))) (q (q (q (w 0x794236c5d71191 0x36c28b80e083cb 0x98c0f240db81b2 0x5c428805481c3) (w 0x21ea02ac1d703b6 0x170c52f41d7880e 0x8644ff887683cb 0x12561c58549073e)) (q (w 0x12664c180e10f01 0x12ae22d864b0c69 0x1e7c3d286ef0929 0x38c4ce80c689af) (w 0x165c2c880850bfe 0xee423a863b0ad6 0x1e405e81fc89b7 0x18d422d847703a6))) (q (q (w 0x6ac11941fd8b9e 0x1a2403c80bd0eca 0x125c249847703a6 0x6ae2e7839d08b6) (w 0x3944af80b505a1 0x2141be85ff0aa2 0x15ac2cb859106ee 0x1eac0fe81ab0c76)) (q (w 0x88c26b8a8909b6 0x57434a86a10cf2 0x35c470827d00f6 0x173c134803312e2) (w 0x3843d286ef0932 0x4a41ba890081cb 0xdba0d5c0e10bfa 0x15642c8422389fa)))))) (q (q (q (q (q (w 0x1d921b7c22304fb 0x24ac11b840f0d12 0x1b1c23781d301b2 0xe2c2a4839f0cea) (w 0xdbc3d582a9028e 0x1e94019839d01ae 0x7b41ba84830f3e 0x17f40d580e503ea)) (q (w 0x29f2072c49901c2 0xa6407287ad0956 0x173c07085fd04d2 0x1252072c9830932) (w 0x96c3f7881b0e3a 0x9ac13680330f6a 0x38401980e50f6a 0x6ae44d877881cb))) (q (q (w 0x17f41ba846d01c9 0x202423540e181c2 0x4bc09981d281cb 0xdbe094852e825f) (w 0xdde2f585f70f65 0x93c29d843915f5 0x18f41aa86110c26 0x6144a7446b905e)) (q (w 0x11d431d846d849e 0xddc134846b0b9a 0x2d34121449381c2 0x24040b089c71632) (w 0x124c134829901ae 0x125e54b82a8892b 0x126641481610532 0x16a2255c91f0eed)))) (q (q (q (w 0x1c3c3bb88e10a2e 0x5740b0829f101a 0xcc11b8901029a 0x2072249c4950926) (w 0x1efc3d6449582ee 0x124c3d987ab116e 0x124e070837704d2 0x1df428b836703c5)) (q (w 0xa7c33386bb046e 0x18ec2b5890102ba 0x1c64134883708ea 0x20bc2e68799102e) (w 0x9b413587bf01c2 0x112c41b43678926 0x5540b080430ebe 0x8dc3be891f028e))) (q (q (w 0xd9c2fa85f301de 0x3841ce80d70f32 0x268a1b3c493048a 0x14340dd44d78346) (w 0x137600a81a689b7 0x22dc27ac7bf0f25 0xe9a27fc033109e 0x7340e1897501ba)) (q (w 0x267433f891d0ca2 0x7361c383a681bb 0x10c28b840f01b9 0x20341a482370eee) (w 0x58414f87df0e1e 0x13fc480814702aa 0x914070839d01ae 0x213c45b826d04d6))))) (q (q (q (q (w 0xd9c24982690066 0x124e31e815e81bb 0x125a24cc0330932 0x37424c875702aa) (w 0x1e6206ec29906ce 0x145c568436781c2 0xbf40cf821f123e 0x1eca24bc0bd0466)) (q (w 0x5fc125449988da 0x11bc2f483f70b5a 0xeec53d86cf0452 0x1e320bfc6690cb6) (w 0x9ac0bf422982ba 0x18ea0bfc0e10066 0x9a40bf83770932 0x173c3f588170e32))) (q (q (w 0x1efc114845b01c2 0x4bc24b86a503a6 0x9a42e183670b9e 0x92e06e838501c2) (w 0x62c2dd84030735 0x2c2a0c5c1b50026 0x6d630986110a6a 0x1d121ddc33509b9)) (q (w 0xfde019815f125a 0x100e29f81fb0b09 0x1d1422d81b50c6d 0x58454c89c3091a) (w 0xcc42783850f26 0x7720dac26907ee 0x14fc0fd886d031a 0x7ee54d824f014e)))) (q (q (q (w 0x13d21fbc9c71201 0xeea0dac1b50c7a 0x2b2406d446f8a6a 0x1b4a06dc7770956) (w 0x1efc06d445d88ba 0x1eb206dc269046e 0x7ec3df836102fe 0x255c22d82b50c76)) (q (w 0x259c11480db03a6 0xe740848493025e 0x170c42783850772 0x6d413480330b9e) (w 0xd54237861081b7 0x5fe319861307fe 0x62e11982370315 0x10ac10c84db0eb5))) (q (q (w 0xd4c49683bb0e86 0x8cc0c58237033e 0x116c03681d3017a 0x18f40cc863503fa) (w 0x173c42783b9073a 0x36c1fb803312e2 0x12c2036c269036a 0x1b412540db8a12)) (q (w 0xb14092406d81ba 0x18cc236837481bb 0x9a4070882f0b9a 0x12ec2dd418b80da) (w 0x9ac13680f6836b 0x164419e846d0f66 0x18ec2b5892f0b2e 0x145c325848308ea))))))) (q (q (q (q (q (q (w 0xa641b382370efa 0xa7414d80e104d2 0x20bc036818b0b9a 0x9843af418b81c2) (w 0x7f62fb837483a7 0x15c20c5c06d0316 0x28c0538233009a 0x1362e7824f04a2)) (q (w 0xe7406b836706ea 0x62c03683b904d2 0x1eaa0c5c06d03fa 0x57c235875704b2) (w 0x8a6427863d116e 0x2bb2125cb4d0eed 0x1642162c29901ae 0x1d8a1a9c8e103ea))) (q (q (w 0x35c58c8aed027e 0x16ea1b3c2690532 0x1ebc1cb855513ba 0x35c1218197148e) (w 0xfde019884f0532 0xdfc469835b0921 0x1eac54483f686b7 0x1dd21fbc18b06ce)) (q (w 0x1eac58c82c51696 0xfde13483f70b9a 0x130c1e284a510d9 0x253c419863b0aaa) (w 0x640cf819b0466 0x2c6412781850376 0x173c11b87770a2e 0x1de21ffc84f078b)))) (q (q (q (w 0x11ae28b850901ce 0x25b401480dd03b9 0x103c0c28615041a 0xd6c4708133091a) (w 0x35c23584611372 0x93c4b885cf0532 0x213c11b82891632 0xeea06ec2690066)) (q (w 0x103c22a848d0d6a 0x11ac2c885450c2a 0x8dc1ff80dd03ea 0x384114829d0536) (w 0x62c427824f0b9e 0xfdc5568b190066 0x2c4a06ec26900da 0xa2406e81fb83f6))) (q (q (w 0x8a4427839d155a 0x9a4070806d0316 0x3761fb85cf0066 0x1ebc2b583f91485) (w 0x18542a282b90b22 0x123420784110746 0x9a409980bf1172 0xfe658f86ef0f4a)) (q (w 0xd6c1fc85a911c1 0x8dc111876505f2 0x1eac3d687a50dde 0xa7414d83f701ba) (w 0x1b40c58229109e 0x95c019826901c2 0x9843a240dd80da 0x11c2111c06d01ba))))) (q (q (q (q (w 0x27944ce80c71446 0xfde1308758818f 0xcc13480e10452 0x8cc26783c287f3) (w 0x253c51c875b0c76 0x18540c2896d0572 0xdb420784110746 0x2fc45c848f091a)) (q (w 0x93c2d488e10266 0xbe43718b1f1372 0x24bc024874f007e 0x8dc3a185cf0a2e) (w 0x145c1ad8269109e 0x213c11b829b0e86 0x1b414e818b0066 0x62c06e83f904c2))) (q (q (w 0x31a01fc22300da 0x108443780df1172 0xfc3d687470166 0xcc0708229053a) (w 0x9a4036818b01ba 0x1b45a3806d04ae 0xb14125403f81ba 0x2ab407c81fb0b9e)) (q (w 0x213c1ce8a9b1632 0x31e01984930772 0x31c06ec2570f59 0x31e019849304d2) (w 0x2b5a0fdcaad03f5 0x15fc2c08013014a 0x7ea111c3bb0736 0x1b207cca9b01f2)))) (q (q (q (w 0x88c2dd405380a6 0x116c31d82370a7a 0x11542208a87091a 0x16442a28615081e) (w 0x2a241ad88e103ea 0x26e44b3812f0536 0x124c07c85c3053a 0xe74134884f0772)) (q (w 0xe7407c805304ae 0x213c06384930772 0x62c01f803304d2 0x173c1b3405380da) (w 0x14c2e7878100a6 0xd6c22e866883f7 0x16b43cb884b095a 0x924123826b0f0a))) (q (q (w 0x14c2e785cb03f6 0x259c06389b9163e 0xee414e85c3025e 0x62c427803f070a) (w 0x1d4a029c03300da 0x24ac059874712da 0x18441aa840f0872 0x213c1fb863d0c26)) (q (w 0x9144c240c78066 0x15040ee40c7818e 0xf442b8818903ee 0x28c05387450b9e) (w 0x35c3a38a9b049e 0xee4019884f073a 0x9a406383851386 0xfc036805304ae)))))) (q (q (q (q (q (w 0x25b41c4403f8316 0xd54308843900a7 0x14c308406d8c26 0x2a6c591810106aa) (w 0xcc01f879a80a7 0x4be12c892c818f 0x9a4427806d0f6a 0x384422815f0ec2)) (q (w 0x1dfa036c03f0066 0x31c48f815f846e 0xfc036883902c2 0x14c3da82570066) (w 0x213c1ce826900da 0xcc01f80e1108a 0x1b6569861480a7 0x213c036886502bd))) (q (q (w 0xfc01980e1108a 0x120c324415f818e 0xa6401f815f0313 0x984036415f80a6) (w 0x12340f88b0c8317 0x1ec41f85110376 0x76436680790336 0x93c51d828903b6)) (q (w 0x206c38e8269048a 0x14a03dc40f0e3e 0x57c0c584830b3e 0xfc0708845109e) (w 0x3441a9415f8066 0xa7c0218839048a 0x51c0a6815d02c2 0x1e6c11b877f123e)))) (q (q (q (w 0x1c74134839d01ae 0x57c30685451036 0xcc070884500a6 0x70a068c92d007e) (w 0x210c1ed82ed061a 0x145c522808b1006 0xd341a8883f0c92 0x2ab44b683890046)) (q (w 0x151442782690532 0xa6c02980e1108a 0x14e01f80331062 0x14c0aec2570f69) (w 0x57c06382370efe 0x24fc0688033007e 0x14e0688033007e 0x57e0518a390465))) (q (q (w 0x62e128824f12da 0x1b422a807b0711 0x2ab411b877f0c2a 0x20fa03dc2690ec2) (w 0xe2442180230116 0x15140c5896d0ba6 0x1dfc1348aad00f6 0x31c0ae8761046e)) (q (w 0x384422884f01ae 0x34414e829b0772 0x98401f803300a6 0x14e423803f81a2) (w 0xc3a03dc2370dd1 0x8cc31d84e509c2 0xa2c12140c78b9e 0x38623e863a81a3))))) (q (q (q (q (w 0x3e62e7828b01f1 0xbf20c5c2630e35 0x6dc02981f784c6 0x186131806083f7) (w 0x253c31d84750099 0x1f641448aad00aa 0x62c14c82430516 0x136029839d01ae)) (q (w 0x35c02685cf0485 0x482026c1fb0532 0x7720fdc123011a 0xa3414781fb0652) (w 0x18407e8a3b04a6 0x14c0c5839d031e 0x88e325863280c3 0xa2c3ec8185129e))) (q (q (w 0xa6406b80610486 0x1842e788d880c3 0x130a026c04d00a6 0x1341ba406183c2) (w 0x98c029404d80a6 0x14c02681d30453 0xd0a026c05303fa 0x124c3c941d3807e)) (q (w 0xcc02681d302c2 0x74c0aa874483fb 0xf1407c41fd83fa 0x74c0b082a1138e) (w 0x173c1ce817f0c7a 0x213c0fe80530516 0x37207cc033009a 0x14c24981d302c2)))) (q (q (q (w 0x13607c8033009a 0x261206ec47b01f5 0x13602980f9009a 0x3e609080fd153d) (w 0x90a07dc6990b55 0x864153814701f2 0xfc14c80d7089a 0x1340198229108a)) (q (w 0x3e4200883881f3 0x3e60268033007e 0x16642c880fb0385 0x15144838517029a) (w 0x206c01f848300da 0x1dfc10888b30212 0x8a442280f9046e 0x20e2036c033009a))) (q (q (w 0x1dfc01f806d0302 0xcc02680f9046e 0x1340298033127e 0x134029803302ba) (w 0x1360ee8252807f 0x69a029c33b0861 0x8c4eb8aad1476 0x1b62f585cf0516)) (q (w 0xeea07cc8f514cd 0xadc1e040fb8722 0xf5443a414d856a 0x4a4537415d871e) (w 0xe4c1c8810682ff 0xb8426585ba834f 0x6d20e9c3270bea 0x6d623f84050666)))))))) (q (q (q (q (q (q (q (w 0x18ea0fecb2f0339 0x8bc2f985bb0a7a 0x8a62e78881002a 0x130c16188c514d5) (w 0x1ee4284822f958a 0x17cc52c42478ef2 0x44e21f81128493 0xaea123c24705f9)) (q (w 0x5dc03481fb01fe 0x247a06ec3bb01ba 0x28dc4cd80ef04b6 0xb416a80dd0bea) (w 0x3be1248147076a 0xeec2eb8933146d 0x10fc2288aff1336 0x42412380ef081e))) (q (q (w 0x92411b8239046a 0xfbc4de40ef8b9e 0x1f7401680dc81ff 0x17ac2298615076a) (w 0x173c12480ff01de 0x7f206ec239046a 0x2a415d40ef846e 0x8a415d40a980de)) (q (w 0x2a40bb81b500d2 0x8e411a85cf005a 0x114421f811b01ba 0xa4c09b8ad68153) (w 0xc3a07fc5cf00e6 0xbcc07780a90a46 0x3fc0bb8091011e 0x8dc06e8239046a)))) (q (q (q (w 0x2a41f78aa08153 0xdd415240a98472 0x1f1c12e869681bb 0x37407fc7cb0f3a) (w 0x6d6428894701bb 0x51c11a8007005a 0xa4414582690472 0x67400881b483fb)) (q (w 0x8e411b8147046a 0x7f4148828b04d2 0x48c42d8106836b 0xac170832708a2) (w 0xa2c11b81fd036a 0xf5c05441b58526 0x1f1a0fec9370766 0x8a63e5879d0d2e))) (q (q (w 0xaf2123c13701a5 0x48a124c1930336 0x37422988df020e 0x4e41458639011a) (w 0xf411a814704d2 0x293c272408d8492 0x6bc0fe85b70722 0x24dc1798249011a)) (q (w 0x7f2046c0e9048e 0x23c0d780c70b6e 0x31e11b85230122 0x11fc1c883fb0769) (w 0x23c048830f018e 0x91c49b823502ee 0x2a2046c08d01d2 0x114c325408f8306))))) (q (q (q (q (w 0x48c0c189da818f 0x23c2db8635018e 0x4dc09a813b0466 0x8dc49b85cf046a) (w 0x4de0638634811f 0xedc2d8839108fe 0x8d4047808d0766 0xeda046c9370b9e)) (q (w 0x23e49b8235018e 0x173c1d689a90151 0x31e0d381fa8153 0x3a40bb80a9076a) (w 0xa4c1458235011e 0x6d4111408f926e 0x14f42a087d9103a 0x3401485f30b76))) (q (q (w 0x111c22985cf046a 0x26a2054c451087e 0x1ac05441399636 0xe3c1d983d70012) (w 0x38424a406b805a 0x15043ec806b0c72 0x8d41c785bb0a7a 0x2411c84470b9e)) (q (w 0x342f98029000e 0x4da035c451087e 0x24d43d040a9888e 0x1c8a070c72d0df6) (w 0x2b240b08727132a 0x3fc06e83750546 0x9a411c823708a6 0x111c23f80a90516)))) (q (q (q (w 0x37611a85cf087e 0x2cc407389950f41 0x66c0c987e10726 0x2a4134828b01ba) (w 0x11442e782350776 0x37621f844708fe 0x266c58b825b1405 0x28dc57f811315ee)) (q (w 0x10fc11a81090be6 0x111c11c823708a2 0x8cc0148b4e8227 0x5040a2811f1102) (w 0x1bc14980a90276 0x173c11a811301ba 0x2bfc499899a8153 0x4242eb85f3146e))) (q (q (w 0x376228843f081e 0x150403587d901c1 0x3741dd85bb0fc2 0x10fc229840f046a) (w 0x1144054838f0272 0x1f840ce406b8b9e 0x1ac00480150be6 0x8dc054838f0272)) (q (w 0x1ae228843f0b9e 0x18142ef88af0f5d 0x376501873e8153 0x1df2070c23905fa) (w 0x2a6054883701ba 0x170c41580eb105d 0x280c39b40dd8b36 0xd7c04340eb9052)))))) (q (q (q (q (q (w 0x2f41e0814d077e 0x4a40cf81f10466 0x12a40dd803104d2 0x247c0e182a30102) (w 0x20ca018c5110422 0x3ac018873b1406 0x1df42ef81aa8063 0x38441b40818eca)) (q (w 0x20405480310a92 0x8e411b822901ba 0x1f2c12e879c8063 0xc6018808186ea) (w 0xa240c2847f1539 0x173c018828b049e 0x8d41c185b70722 0xb6c11b819c8063))) (q (q (w 0x1ac1da83b107de 0xb5409c82390062 0x1ac1da83b107de 0xc62e782390062) (w 0x28ec4b8802d030d 0x186414585f70ae2 0x1eea043c06b076a 0x2a63b387291246)) (q (w 0xc41c7806b01dd 0x49409a810681bb 0x2c17083270246 0xac04380dd0026) (w 0xe3c1da83b107ae 0x238a005c06b0062 0x37628880318aba 0x8dc42987af0eca)))) (q (q (q (w 0x24dc161889481c3 0x144410889231002 0x38441e877d0e7e 0x2c11c82370452) (w 0x204a070c2350102 0x28c3a68b210052 0x21c4b881ad00aa 0x94451d8289155a)) (q (w 0x38414585f7049e 0x173c30c800b02ba 0x2e11c823700d6 0x83202ac193057d) (w 0x173c2db83930336 0xb7c0e982dc810f 0x21c1da8b0905b2 0xc8a043c06b0b9e))) (q (q (w 0x1ec4b886f504d2 0x2c30c80870e36 0xc8c3bd4087846a 0xc02070c8410f92) (w 0x64c04340eb8092 0x3ec520400b8016 0x159a043c02313ae 0x17ac0438615064e)) (q (w 0x232077c5cf00d6 0x2514092808d811e 0xd441ac838f0726 0x18f430a82390fba) (w 0x1ac2f580870c26 0x3bc1dd408f8b9e 0x162077c5eb0b9e 0x48409281a70052))))) (q (q (q (q (w 0x18f4046894480b3 0xe4c1c780870c26 0x16ec29d87d900b2 0x8e407785cf0a6e) (w 0x1ac04785eb0c2a 0xa4c0638638811b 0x67400881830466 0x164123808d005a)) (q (w 0x16ec3ec838f0726 0x23c07785370a76 0x173c2f58615010e 0xb611c823700d6) (w 0x66c02a40598016 0x217c4dc8b0c80ab 0x109c4a8846104be 0x27f410b816103da))) (q (q (w 0x7b452d406b84ca 0x136a046c6210c4e 0x7e4128408f842a 0x16d425a81df03ba) (w 0x3be0ed824e818f 0x2c3a07dc5091589 0x56c451410788e6 0x4662b681188227)) (q (w 0x662091c43d1639 0x272083c1071492 0x2762c885990aea 0x2be209ac0330e69) (w 0x162c46641378ba2 0x17642df86230546 0x4ee2fc85ba8273 0x536137825b0271)))) (q (q (q (w 0x18220aec6a10d7d 0x13ea0bbc55904ce 0x69426f41878a0e 0x1a8c34641998aea) (w 0xeba0d3c1a9059e 0x3400a82bb057e 0x2bd20d5c335002e 0x23aa0d6c2db05aa)) (q (w 0x106c1b488770fca 0x109c0bb41af8a92 0xe7c1c586b2836b 0xba459e41d38a92) (w 0x90c00586a70f9a 0x2afc1a084130cea 0x28c42ae89e7098e 0x1ef43db87c70a22))) (q (q (w 0xe3c3e185c30706 0x2cc43e581b7166e 0x2cc20efc39305ea 0x12a44a441ed8726) (w 0x84c1028abf0cd2 0x1f1c054855d13ce 0x146c02486cb03da 0xe3c3e181df0f76)) (q (w 0x1f2c37987bd0f6e 0x2a60db8b370e52 0x77e3e3855d045d 0x204207887315c1) (w 0x2c3e688cd12de 0x64c0cd86fb0486 0x6dc3e585590f96 0x1f1c28881de83db))))))) (q (q (q (q (q (q (w 0x1f2c59b80a903da 0x77e2ac87ca8153 0x34659880d11631 0x3443e3851110ad) (w 0x2a444ce83a5016a 0x177c2ed85dd0f3a 0x25bc3e689770b46 0x1bcc3de87b70e52)) (q (w 0x2a43e0841f036e 0x2afa054c1df0f96 0x2cdc05440b58a22 0x144413280308153) (w 0x7c43f440d19076 0xa8c0dd81c30252 0x18140bc860283bf 0x1774244805282f3))) (q (q (w 0x152430186090b32 0x237c00640538ab2 0x131a0f6c9d705be 0x34442041f18a8a) (w 0x7ee11c873c83f3 0x23c43ae41fd807e 0x2502102c82300b2 0xfc102406b80d6)) (q (w 0x1dea102c8430e7a 0x812109c261123e 0x2d4a102c7c90472 0x1dec1f4873d02c2) (w 0x1f242418619046e 0x1ec2111c2050b7e 0x1d74229899916ae 0x16fc00188230446)))) (q (q (q (w 0x1f2410286190906 0x1f22111c2370ef6 0x8141118841027a 0x98c06e883a840b) (w 0x1f2411b80c90ef6 0x55411b82128447 0x24dc2a280d48427 0x1ec428887ff15d6)) (q (w 0x8444cc883b1246 0x1d7411b80c90ef6 0x88c42084450426 0x1f244218205106a) (w 0x5545a940c983f6 0x32401988228427 0x1d72064c8430f92 0xec443a844503f2))) (q (q (w 0xed43ee82e083f3 0x21043d8844515d6 0x7e41f080d113aa 0x492111c03f1046) (w 0xd445a886170936 0x111c1da82e10056 0x7e41f082230eba 0x7e641d803f1046)) (q (w 0x7e4111c2370ef5 0x244218205106a 0x7ec01f88230726 0x1ffa0fcc0c90f92) (w 0xec41f082111246 0xe4c1028835088a 0x208c06482370ef6 0x8a63e481fb007e))))) (q (q (q (q (w 0x103c3ae88731475 0x9a448f895102aa 0x5343d880e104c6 0x1dec3e4803f1046) (w 0x7e411b82291082 0x32642180c903f6 0xec41d9843705b9 0x219439e40e19612)) (q (w 0x9942e780e107c6 0x20d438b8ae70ef6 0x32402c875d040a 0x38642082370f92) (w 0x183c2b1810715e5 0x111431e85eb0856 0x173c102883501c2 0x18f445640e18192))) (q (q (w 0x3241028835088a 0x21040688222820f 0x1643ae80e1020e 0x208a064c0c90f92) (w 0x8d43e480c903fa 0x34621088a88193 0x822070c14b0919 0x10b40bb41078aee)) (q (w 0x53613388cc8297 0x7e621685591521 0x25da064c0c90f2d 0x15644c541fb8ab2) (w 0x1774209860083fb 0xedc1618884840b 0xe3c1ec83b08413 0x281c04685908447)))) (q (q (q (w 0x38621080e0811b 0x75e00981d704a1 0x18d40eb894f049d 0xaa20ebc5f70c66) (w 0x1442be41df83be 0x8a611a86ec80a3 0x118c38d85d913d1 0x18544b681dc845f)) (q (w 0x1c41278867081e 0xec1e8871f0b5e 0x5842ea870d0072 0x1c00780190df6) (w 0x324114822f0022 0x1bc41e8871f0ba6 0xec037806900e2 0x1c00780190072))) (q (q (w 0x1bb42ea870d0022 0x1b8411d83e88033 0x1c437883d10032 0xe401d806f00d2) (w 0x1b8200cc6ed0b7a 0x84c36d422f8472 0x84e0088007001e 0xed437f82c301d5)) (q (w 0x84c223887507c2 0x220c11b86e90a0a 0x1c00786fb007e 0x1c403780690022) (w 0x8bc2e980c90b66 0x6411a85d50e1a 0xcc37b40198dda 0x4448a831481d7)))))) (q (q (q (q (q (w 0x1bb411880188427 0x1bec2fe818a8033 0xe401d823304fe 0x62e008800f000e) (w 0x62c4a8817b1199 0xfc37c87030212 0x15e431284691162 0x9fc37d85bf0c46)) (q (w 0x1764008800f000e 0xf4438f823304d2 0x84a0bdc0390076 0x26ec38a418b84ca) (w 0x12942dc84b3076a 0x1c5c27584f109e6 0x62c36d844702f6 0x22c431187110ad6))) (q (q (w 0xf418a803f1106 0x9a4038806f00d2 0x1bec2ec870d0b7e 0x3c003823304fe) (w 0xec1e8871f0022 0x6720bdc2390072 0x114c2f881b7010e 0x1bec18a803f1106)) (q (w 0x1bc008800f000e 0x8e403d806900e2 0xe401d823304fe 0x1ea043c17b0e36) (w 0x21c36d8155120e 0x1bec1348239062a 0x3c003823304fe 0x1ee01c803b0022)))) (q (q (q (w 0x231c24083330099 0x21c41c783d507a6 0x8e418a803f1106 0x1bc034803d0be2) (w 0x8cc13f86fb00e2 0xf44008800f000e 0x13603d80390076 0xe3c1e9845b1295)) (q (w 0x8e418a803f1106 0x16fc03d804d0e36 0x8cc134827f0df6 0x1bc41e8871f0032) (w 0x440038039001e 0x1bc034803d0076 0x1bb200cc6ed00e2 0x245c36d403d8472))) (q (q (w 0x8cc13482950016 0xf418a803f1106 0x1c01c800f0532 0x1bc034803b0022) (w 0x6412286ed00e2 0x2c11486f48017 0x1bdc01f822e8017 0x1b6c1348916807b)) (q (w 0xe418a802d0466 0x1bec00c86ed0076 0x1c00786cd0016 0xf437682390022) (w 0x1c00786fb0dda 0xa54119400b8022 0xec01c800b0c32 0x914376807100de))))) (q (q (q (q (w 0x1ba2005c2290032 0x1bec1378237132a 0x1c7c008800f000e 0x6400585cf0452) (w 0x97430240078dda 0x14242cb400b8bbe 0x462a88abe801f 0x32200cc4d305e1)) (q (w 0x12dc064402d8966 0xee27380c88073 0x32201ec4ed0191 0x13c4064404d89d2) (w 0x1be269858480d3 0x322038c51d0191 0x1484064407b8ba6 0x5562e880c8810f))) (q (q (w 0x3220bdc5cb0191 0x15fc064418b8972 0x8a62c180c88427 0x322117c2ed0191) (w 0x6c4064423189c6 0x8ee44f80c88363 0x322123c8e50191 0x28540644249919e)) (q (w 0x9664ef80c88497 0x32212dca2b0191 0x25f4064425f914a 0xa3e27780c884ff) (w 0x322148c8190191 0x179c0644293878e 0xa762698b32852b 0x100a064c1370191)))) (q (q (q (w 0x11e40d5413789a6 0x1d3214fc48307c6 0x17ac36689c908f2 0xcc443687a1041a) (w 0xfc37b82bf0582 0x103c3a642a1800e 0x1bdc0f7874c856f 0x7be003872d007e)) (q (w 0x1c01f82b70ded 0x1c142ea886c856f 0x219c4ea86e5131e 0x1d3423c87d302c2) (w 0xc941978331056e 0xfc37b82bf0582 0x1c120f7c00703de 0x832150c2a10b9e))) (q (q (w 0x17ac15086e50b9a 0x1c12150c6cd000e 0x1b3415f82c10ae2 0xcc4192832f131e) (w 0x103c49a42b7800e 0xfc37b874d056e 0xa8215bc00703de 0x7be15b872d03de)) (q (w 0xcbc198829f01d5 0x16fc30c83e9064a 0x1c14c81ef0e12 0xa7e1eb83c881d7) (w 0xa862338a010919 0x1e215bc41f0c11 0x1c4534079800e 0xafe00382be8573))))))))) (q (q (q (q (q (q (q (q (w 0xcba162c0070661 0x1c16042d5800e 0xaee00382ba8583 0x2a9a106c0070419) (w 0x1c55a42df800e 0x1b6003806c85c3 0x6b204fc007013d 0x1c02a41ad800e)) (q (w 0x15603d8232800f 0xc1c1618a7f0079 0xbc62e7853285db 0xec2179c07b0b75) (w 0x78426342f988f2 0x8ee1eb823a83c3 0x1fe3ac89c700fd 0x2d4a183c2990485))) (q (q (w 0x1eb410e8759138e 0xc39c881f1332 0x20dc41c85bf00ae 0xe03a87770532) (w 0x16439c803f103d 0x1e4c001807f0472 0xc11c87388007 0x44415140038f26)) (q (w 0x8d43c94057854e 0xe001807f8f8a 0xb12088c02d0b75 0x10b430441db83b6) (w 0xb161f282e0843b 0x1fa186c2151245 0xc3e3568739007e 0xce4167815d0701)))) (q (q (q (w 0xe4c55183b482bb 0x3744198b4905b2 0x1fec187881f0ab2 0x1ab439c82151246) (w 0x22ec03f430f8006 0xc2fe8777061e 0x2ca4103400380ea 0x1d64a884130846)) (q (w 0x1fe1af836309b1 0xd7427c82c705fd 0xd8c554420786be 0x124181430f86c2) (w 0x2732192c51b062b 0x17b417c4327883e 0x3434d43298b6e 0x962197c017002a))) (q (q (w 0x188440d43318aca 0xd841b185d70bd6 0xd062b188c2866b 0xa1a1c3e10005) (w 0x5cc001434d8c86 0xd46320800282e7 0xa1a9c63d0005 0xf8c001435b888a)) (q (w 0xda6226800286cf 0xa0b8c1710005 0x111c001416d82da 0xe6e22480028713) (w 0xa1d1c44b0005 0x11d400143ad8886 0xee62398002875f 0xa1e1c4770005))))) (q (q (q (q (w 0xf6c00143c587ce 0xf4e1ee8002878f 0xa1edc49b0005 0x10dc00143d587aa) (w 0xf8621c800287bb 0xa1f1c43b0005 0x127400143e78946 0xfbe250800287d3)) (q (w 0x11fa001c49f0005 0x120c24043f78906 0xffe241845687f3 0xfaa201c48308b1) (w 0x120c1f843eb8906 0x106e241864487e3 0xca2211c35b15b5 0x171405643298686))) (q (q (w 0x10ae1318a02815b 0x155a0ccc5010331 0xd0c17c44378b92 0x10e613187be85f3) (w 0x232214c42903ad 0x65c25f408d91ee 0x145c284876f0877 0x194031805f11ee)) (q (w 0x10f618e831b0626 0x10f42a283350c29 0x9ee14c827b0b7e 0x9ec21fc40f1399) (w 0xd6c309427b869a 0x18442a2843c8887 0xcba21ec27b0bda 0x1116309835507c2)))) (q (q (q (w 0xcd644585bf0669 0x10f613d843d088a 0x10f419a843f0c25 0x221c398427b84f6) (w 0xeca19ac3e50686 0x122c1ad443d835a 0xef41c183b1081e 0xcd41b0835f06ba)) (q (w 0x10f221fc27b0f7a 0x10f6117838f0492 0x10f440485c3087d 0x9ec3de833514ae) (w 0xd7c0f2443d9036 0xd8c25841e586c2 0xcc4408843f8a12 0x8bc1ca8249065e))) (q (q (w 0x18c02f81e501ca 0xc7418d831300ca 0x1ef2222c27b0f7a 0xb4408827b087e) (w 0x201422285eb0b76 0x204221ec81b087a 0x10fe3b7821f001e 0x1ef2222c1e51011)) (q (w 0xd6a223c27b0066 0x51452b83b107f2 0x8bc1c783cf10c2 0x111c40283350c32) (w 0xf3e13d87bd087a 0x221c1ad8b5d0761 0x11262df836106be 0x112439882390f15)))))) (q (q (q (q (q (w 0x1ef42238805066a 0x10f41e7880904f6 0xf3e03d878a866b 0xcd40438071087d) (w 0x1ef41b1835d079e 0x864219408784f6 0xcd604387f30a2a 0xd7411f83150e61)) (q (w 0x1fcc0cb876f06be 0x65c3b78519010e 0x21c3f983350f7a 0xc4c18d8063097e) (w 0xc5618e805f00ca 0xd8c1ae85550b1d 0xc5404387f30a1e 0x7960f28804810f))) (q (q (w 0x165a18ac39b0c2d 0xd8c1ae84fd0432 0x21e043827b0f7a 0x2461f7809107d1) (w 0x188213dc22f053d 0xd8c2ec829f8b7e 0x206a19ac81706c2 0xb4461430f861e)) (q (w 0xd0c17043cf80e2 0xfa628a87f285c3 0x1424408443385c2 0x15642c744338866) (w 0x21c40b836306ba 0x64c34d44338866 0xd7c1ae8324887b 0x205c1d7830e864b)))) (q (q (q (w 0x1fe253807e861f 0xd742a885090b1d 0x10fe043881706c6 0x1fcc17f82d907d1) (w 0xd7c1ae82c305b2 0xe3c1de880885ff 0x122c20783b50706 0x10cc1b0835f06ba)) (q (w 0x13dc03f42ff85fe 0xd7e21f881080ff 0x109c4e642ff85fe 0x1643a88087102e) (w 0xbfc2df881b0f16 0xc4c032806300be 0xbfe219831d0636 0x205c17f83271009))) (q (q (w 0xbfc0f24361810e 0xe5416b832e83cb 0xebc2a283c914c6 0x145c193858f078e) (w 0x205c1b1835d0492 0xbfc4028071010e 0x794072822f02aa 0x19403183130636)) (q (w 0x206a072c31d00be 0x39604380e5066a 0x39607281970edd 0x7f20f2c19b0879) (w 0x146c043881706ba 0x3943f981970ede 0x1fc40840e586be 0x73c07285c103ca))))) (q (q (q (q (w 0x10ea03fc78b078e 0xbfc40280e5040e 0x194189831b00c6 0x32a02fc31d00be) (w 0xc94398878b07a6 0x1fcc00c805f0ede 0x21c18780e500fe 0x201422280e50b82)) (q (w 0x46202fc36105fe 0x1b1c34f867505ce 0x16ea031c05f0d92 0x15a032c4090816) (w 0x340754057870a 0x1fe4cd8015002e 0x16442cb845f1349 0x8544f4827513ee))) (q (q (w 0x27ac01782b10ae6 0x17c42eb8015131e 0x17140cb85ef0bda 0x113c1da402f90b2) (w 0xb74279802f010f 0x16dc2f682f900e2 0x21c00640cb8bde 0x3962f785ed0b6e)) (q (w 0xb7407281930195 0x52065c5ed0bde 0x32c0c986b1010e 0x17bc16e85b701ca) (w 0x140401740cb8bda 0xaf4358829105f2 0x3940c9801513d6 0x32c26885650c16)))) (q (q (q (w 0x17ac2d785b70b6a 0x65c2f685ef05ba 0x8fc186830a805f 0x5c4f580eb0df6) (w 0xbc0cb8859002a 0x17b42f782dd01ca 0x17bc16e85b7010e 0xab4021402f8bda)) (q (w 0x13f417580e68197 0x3415e82910ae6 0x13343058015002e 0x17b42d785450aca) (w 0x39642c85eb0bde 0x8fc1a780cb0c2d 0x17f4268809f002a 0x17bc2f685f10b6a))) (q (q (w 0x64c0cb80e5005e 0x796017834a839f 0x156c2a589a701ed 0x16442cb81a5008a) (w 0x8540dd81c3019a 0x27a409980f78ae6 0x1e143c48071135a 0x262427985d7046a)) (q (w 0x65c04d8859047e 0xc343924133839e 0x73e0998235047e 0x2ac2103c34d0629) (w 0x3443a184550196 0x8fc391820706f2 0x79409981cf13d6 0x17b42f885fd032e))))))) (q (q (q (q (q (q (w 0x32e072802f0bde 0x2382068c5150ed9 0x17c32c413380be 0x79602f86b2839f) (w 0x19a103c05f0ccd 0x17c334406780be 0xa4602f866c8493 0x19d2158c05f0cb5)) (q (w 0x17c32b42d780be 0xbe602f864e85cf 0x163217fc05f0641 0x17c0d0430b80be) (w 0xc3e02f84308343 0x272a189c05f10ed 0x17c502431580be 0xc7602f89a08637))) (q (q (w 0x1952190c05f0ce1 0x17c1c6432580be 0xcbe02f8a5c864f 0x1219ac05f1369) (w 0x17c596400580be 0xd7602f8adc869f 0x721afc05f14b5 0x17c33d401d80be)) (q (w 0xd2602f834886c3 0x21521b1c05f14e5 0x17c0d7438d80be 0x74e02f81d2835f) (w 0x14a0efc05f03bd 0x17c0bc405380be 0x17e02f807482f3 0x17c401989990f51)))) (q (q (q (w 0x1dca03ac859005e 0xbc03a81970066 0x9dc07b402f90b2 0x8e439489ad13d2) (w 0x175c28287b70f06 0x32c2f8879d10b2 0x65c3b34075805e 0x1d6065802f00ea)) (q (w 0x1fc12c830d0f75 0x3942f685ef10b2 0x39459b872881cb 0x32c03a81970ece) (w 0x145c0ef402f805e 0x209a03ac21104c6 0x7bc51d828b12a2 0x20840cd82430326))) (q (q (w 0x6dc14c826301ba 0xb242fc80d7081e 0x2094525836881cb 0x9a43b9821101ca) (w 0x1cd416485f91476 0x1844399882481cb 0x1f043ea82ab104e 0x6440cb840f01ca)) (q (w 0x64c37b80fd1476 0x8b416485f90336 0x166419f801c81cb 0xa8c13681c303d6) (w 0x145c1088257060a 0x14c0fa81ae81ef 0xaa409485590b22 0x22ac064419184c6))))) (q (q (q (q (w 0x6be01786128193 0x9661c980d50769 0x9de16786a103c9 0x9ee0aa838f04f5) (w 0xb641a088df0029 0xcfe18687628557 0xcfa1a0c30d0ecd 0x1df219fc197046a)) (q (w 0xe4c21c83b51622 0x7bc48d8773081e 0xd0401f8a4502c2 0x65c0cd8193067e) (w 0x275c0118014867f 0xf841644341805e 0xf262118612872b 0xf4e2e683af0c69))) (q (q (w 0xe520edc1db0591 0x17ac1a9861306aa 0xfa61a983c8872b 0x24e049836d0915) (w 0x17c44eb80230591 0xa4402282968813 0x189455d81c304e6 0x84428b85bf0e0e)) (q (w 0x2bac16781f0808b 0x247449183150d42 0x1b1421a8a850c4a 0x10244108297008a) (w 0x1c1c10889990f52 0x103c28b81090b7e 0x178c18b83f3104a 0x154405a404587ea)))) (q (q (q (w 0x7c6145878e816b 0xa460aa822f12b9 0x1daa0ffc26d03fd 0x8fc18ac735063e) (w 0x90407b87728813 0x2d4c19b40f78aaa 0x10243e080f702b6 0xa1a07bc821062a)) (q (w 0x222c1e4412f825e 0x4bc0e589ef104a 0x572097c0f70f82 0x1664041802105f6) (w 0x155410a81c3098e 0x8f43b9815d8a12 0x3de41080f7025e 0x1d5404680450919))) (q (q (w 0x5841b9861f04e6 0x227452588f111a6 0x209c2df829702ba 0x16642c8856b05e2) (w 0x1f0454a82370ee6 0x14242aa87070fae 0x8d407b87a91042 0xb8c03440458f1e)) (q (w 0xe6c307408d833e 0xf841cd82c881ef 0xa5e2528068825f 0x1ea2171c02f0c21) (w 0x2b3c12742f193de 0x1ea413481b107da 0x292c038824704fe 0x1cd41f883eb063e)))))) (q (q (q (q (q (w 0x854016878f0472 0xfc448782468363 0x8fc1f542fb8a2e 0xc5602281b10f82) (w 0x151441280cb0c21 0x1fdc1bc859903fa 0x1f0418a82fb07be 0x11410a85170362)) (q (w 0x6c60cb87728197 0x184a065c0450196 0x65c02242fb8882 0x1cd421c876a862b) (w 0x14e02982a8866f 0xc421efc02f1565 0x16641b6890d099e 0xc462a2851700e2))) (q (q (w 0x151418889530fed 0x32c022802f0c22 0xc543b98517042a 0xc4610a89528197) (w 0xcda1f5c5590a2e 0xcde0658825047e 0x1f0413189fd050d 0x32c4128215066e)) (q (w 0x112065c3150ee6 0xf84309428785c6 0xa1c2b182c9062b 0x112143c045005e) (w 0xe6c1434337835e 0x532143c0cb066e 0xa1c412814d8ab2 0x158c1ca42878eaa)))) (q (q (q (w 0x75a171c04505c6 0x180c2ef87a903e2 0x5ec3aa82670ab2 0x20920ebc287104e) (w 0xa1c41381d705c6 0xbc1e441d78196 0xf4c21441f18212 0x20944f787a90506)) (q (w 0x11406581d703e2 0x98c029428782f6 0x1f5c14387c1152a 0x75c0f888250212) (w 0x6c2029c0450196 0x14e02280530a2e 0x7c4412813d0ed5 0x6c602280cb03ae))) (q (q (w 0x209a143c2631199 0x14e02981b18362 0xe8c1f180e505e1 0x23743e040e5904a) (w 0x14c2eb88250ab2 0x11406581d703e2 0x1a242fb81b085c7 0x5cc11f81970ee6)) (q (w 0x7c4072805305c6 0x14e02280cb03ae 0xb2417d81130ea9 0xd543088563025e) (w 0x2a54022802f0c26 0x29a2022c34b0f82 0x11441280cb8322 0x13f41a587c1152a))))) (q (q (q (q (w 0x11638387d700a6 0x1e6a029c35b0c1d 0x15f42c940e5846e 0x226044848a825f) (w 0x6c62d084d51465 0x1c8a044c0890919 0x75e43e8729047a 0xba40f8c69f03c9)) (q (w 0x6c62d681b10a5a 0x1c22054c0a90e91 0x6c2164c19b0326 0x178416b41b18c3a) (w 0x6c41748a330d4e 0xd9c1ad865c8363 0xe4c16d82be85c7 0xbc61458aac85b7))) (q (q (w 0x2a0217dc393057d 0xcde2988a0b05ae 0xeda1a5c2c31125 0xd9c171835b013e) (w 0x15942b18014872b 0xf4e1a986128793 0x2a02032c0650819 0xf0421b82d70186)) (q (w 0x4ea061c2e5021a 0x186c313413b8072 0x15ec0d2827114da 0xec416d83b68783) (w 0xf8e1ad834305b7 0x34c051807304a9 0x156051805480e7 0x6fa088c02f0221)))) (q (q (q (w 0x17740f241bf8a36 0x129c2be41e58bb6 0x1e1a12ac4c1143a 0x3b21f6c3b50fba) (w 0xda41e940ed829e 0xca4017812a87a7 0xe4c16f43f18b6e 0x102e27e88788813)) (q (w 0x10361c783d50761 0x506203814107ed 0xed2077c5f901dd 0xbc3d743f78812) (w 0x5c15f44078be2 0x275c46f83b50682 0x8c267845303da 0x236a0f6c02f10c6))) (q (q (w 0x156c2c742bf842a 0x69e1b981a68683 0x1c92204c0d507ed 0x6b41da4429847e) (w 0x10c62db85ed0bde 0x1a10dc21b11a1 0x7d45b044338726 0x10d620883a483eb)) (q (w 0x58e0a881630491 0x1c9221bc45f14a9 0xb5a21dc7630482 0x1cda21ec54d0abe) (w 0x218221fc73507aa 0x68c53c43d587aa 0x2241244445895e 0x162410244479576)))))))) (q (q (q (q (q (q (w 0x6c41de42058826 0x10dc31385a50b46 0x2e20d8c4631466 0x2e6495895f004a) (w 0x742209c46516b5 0x2abc3b141d1895a 0xb060c582c08893 0xaf2225c03f0e75)) (q (w 0xaf600b800d002a 0x2122226c5190e5d 0x250c0cc444f8722 0x119c19084ad134e) (w 0xde41bf837308c6 0x28f20ccc5010ae6 0xd7c26c82d70826 0x6942d085a30bc2))) (q (q (w 0x66435486270c42 0xde41bf8373086e 0x18520ccc5010ae6 0xf7c091432186b6) (w 0x4f439f41af835e 0x6240d7813486bf 0xc3a0d7c6190532 0xd8c31243f587ea)) (q (w 0x16fc1b8837d12d2 0x1c8c12c820e86e3 0x4d41ad839d02ba 0xbca12cc5550a12) (w 0x1cec392802d0866 0x261a1bec13504b2 0x1684138854506e2 0x464056807d15d6)))) (q (q (q (w 0x23544df82e50e4e 0x10fc397851506fa 0x16fc36f872b0686 0x1f609a835b073a) (w 0x14542c8857306f9 0x1fc10c844f0e5e 0xa642a285630aca 0x4d41ad82590e76)) (q (w 0x26544cb407d80fa 0x1f4575872704de 0x4d41ad82590e76 0x17c40e5872680fb) (w 0x4e203ec35f00fa 0xd7415440ad84e2 0x2b42ec805f02f2 0x1c840c48aca80bf))) (q (q (w 0xa6412b82610e4e 0x1cfc03e81350c32 0x62403e40ad827a 0x1c8a09cc6190532) (w 0x56e03e815b16a6 0x56e0ad82370e49 0x17c409a88630e42 0x22d20bcc13d0e7e)) (q (w 0x48c390896d04d2 0x5e409c8b151596 0x4f439f807d026a 0x1cfc0d7807c8247) (w 0x4ac0924139827a 0x1cdc0a3838f1276 0x1c8422989c1054a 0x1c9c137813902b6))))) (q (q (q (q (w 0x4f439f80ad0246 0x79a056c13500fa 0x13c0e48197135e 0xa2c08f82530486) (w 0x17dc14c8b1901fa 0x48e10c80ad0e82 0x131c34c83450039 0x155425881c903ce)) (q (w 0x25c39d87d90386 0x83c16487230486 0xa9c0a381510246 0x2b43a082990432) (w 0x7647c87270e42 0x2c5a091c2350e51 0x1ca2095c3e10736 0xd4c1a6874100fa))) (q (q (w 0x1f603e89b0826b 0x1cda09cc8910e49 0x56e2e6805780ae 0x56c31883af00ad) (w 0x18cc2e7872480af 0x1844309812b0a6a 0x4d403e87411116 0x56c134805682b7)) (q (w 0x14d409c87290432 0xf4c09587350e42 0x1d0430886130886 0x15e09a807d1116) (w 0x1f6484857d0961 0x1cec58480a50591 0x6ec0cf823300fa 0x10c36b886b0a4e)))) (q (q (q (w 0x95c48f814706ba 0x87c04b85fd0dbe 0x91413482370e46 0x1d0402c801d04d6) (w 0x10e02b8721015a 0x47422d80270125 0x18ec03c840f0236 0x14fc0ec8aeb0e12)) (q (w 0x17ac02b853b01de 0x8bc14b40279632 0x15ac39789090986 0x16444a9873b01a6) (w 0x28e449e806d07a2 0x2a6c112802710d6 0x1c9c3ec82891632 0x1c8400e82690086))) (q (q (w 0x1d042f580570532 0x1c8c10f8097015a 0x24c402b401d846e 0x48c00e82370e46) (w 0x9e10a8978803b 0xbaa021c0ad0e51 0x1064185406d8a8a 0x2cc0a983a70a62)) (q (w 0x258c4b686d880fb 0x24e58a83550c22 0x264329820b01e5 0x19bc33f80250216) (w 0x2a34044848d039e 0xa8422389e5086a 0x16fc310857713c2 0xe1c22f85e3062e)))))) (q (q (q (q (q (w 0x25e15d83b28113 0x130a037c20100dd 0x37204cc3a70b4e 0x112c3e340a584c6) (w 0x340f7870881a7 0x34c410400d802a 0x3ce01f872481df 0x266a085c7830f1e)) (q (w 0x184c1aa83df07c2 0x3600b800c8237 0x476397803f0fed 0x48e39f803f1049) (w 0x247a095c2fb0769 0x2ac06f413584c6 0x4c423840ab8182 0xcbc0bf83128183))) (q (q (w 0x8840dc85470aa6 0x10dc0d2800f1182 0x17042b989810332 0x24243ad400f89ee) (w 0x4e611a87448263 0x1d2401f82390e41 0xada0adc7450272 0x15f42ca41798ab2)) (q (w 0x1a1436a816500ba 0xadc17382ff0252 0xe7c2a48a690552 0x156413182190716) (w 0x14240cb875a82ff 0x6e61c7823a835f 0xc8c10885170321 0x14a416782548393)))) (q (q (q (w 0xb842be875b0632 0x124020874f03c6 0x19bc36a86bb0386 0x28241a48067040e) (w 0x9b411c872113fa 0xa8c182874504de 0x56c3aa86e3123e 0x1d0a020c21f0a2e)) (q (w 0x95c0208745046e 0x1d0c0d781908083 0x1d2c37181c914d2 0x1d120c8c21902b6) (w 0x62c0c2848700f6 0x1d1c0c8875f0026 0x131a009c7490082 0x142c34c88e7034e))) (q (q (w 0x12c42aa82bf02ba 0x56c00d819b0eb6 0x6e10c85170376 0xbec01682f30e89) (w 0x1d543a1801b033a 0x8dc3a2401b82b6 0x1d7c2f880130036 0x1d2402087470322)) (q (w 0x6e02381c28027 0x106017815b07d1 0x1043b0857302cd 0xbc21184fd0432) (w 0x1063a4801302b6 0x434187833b1605 0x32e10c80ca808f 0x1d2c371810d89fa))))) (q (q (q (q (w 0x1043af801302b6 0x2ec1b740418e92 0x194c32681cf0ce6 0x1c843e88a4b123a) (w 0x6940d180950472 0x64c0cd81bb0db6 0x1040ad874b0dc6 0x1d0c10880130a0a)) (q (w 0x4c43a282370e92 0x16ea009c1390026 0x1440d440418866 0x23c34c89e711ce) (w 0x235c2c880518aaa 0x2ee10a85550a22 0x4c60de80830701 0x20fc07280bb0efd))) (q (q (w 0x56e0b980128273 0x1574133842d0c0d 0x4a0b9c51102cf 0xfc41381ed00ee) (w 0x249c3a081390f9a 0x10ac3a0413991de 0x1dfc09c884511de 0x249c3e6418b81ca)) (q (w 0x8fc3e6418b8316 0x1f3401f81c88323 0x1c743a0879b046a 0x1dfc09c88450fde) (w 0x1d442241a781ca 0x69c06b818b0272 0x69c0c880e50efe 0x8e41b5874080eb)))) (w 0x1d449387cd0f36 0x3943bf8139108a 0xeb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8191345279406278180960),(2,141574580437442747645184675799298725691396),(3,15369658514),(5,8389361723),(6,1053962173263577153),(7,314467903545020854865445986310),(8,68726456885340),(9,1277980),(10,128657491853459),(11,128657491853475),(12,13423403111),(13,468414496642506769),(14,1139545957937119256),(17,1139548160047816861),(19,60480119676969),(21,125357748953229),(22,15369789542),(23,16980599013),(24,68726456885308),(25,8523522113),(27,531481937547378695),(28,15772442726),(29,9076870068534930620518),(30,9076843043636752203878),(31,5704785945),(32,1126035162142621909),(33,105563317854232),(34,17181605972),(35,160630891567235416268080725106097421565980),(37,9740205143287027277828),(38,9076870068534930358374),(40,4649079463314895708201),(41,9445872513899808071776),(42,64684541936380672153419878),(43,139098422247448),(44,140202028228765),(47,38388006895668355786047494),(48,468429893160902705),(49,7119417956166879413181154668904514),(50,75566940541934164860690642),(51,1823983139865886726),(52,9076870065234516426854),(53,563003284097572889),(54,130299510718505),(55,131407344558183),(56,128108474212454),(57,5071181821535845118348337049952402),(58,2080894),(59,4362313753),(60,11678236816),(61,16577388646),(62,262468981027640645361804222489),(63,9335106463470297022591),(64,138551351525437),(65,59380607361033),(67,1139527817807634628),(68,38386973855495975151878150),(69,59380540940329),(70,9076870065228073197607),(71,6778331174),(72,9445732885817342435424),(73,77380587633862828134719588),(75,7969952822022749962372),(76,3984965149814021595156),(77,12953387048),(78,17946687568739808141420639915704778758),(79,13221773458),(80,727940178934465571109608898568),(81,117658147291287),(82,68726255263785),(83,117661972979867),(84,9298023757608678400028),(85,391830761713639443),(86,83571407069208),(88,184665178854596613),(90,68726255484969),(92,83419276146178874316881938),(93,8456544297),(95,382823562593116179),(96,12913288357382577635351),(97,1405107578398976210923414680222523375261073433),(98,1252017190694215698),(99,1031449120714539162),(100,9224362947534483267686),(101,4612154438972552519686),(102,57177826205703),(103,1031445275444158597),(104,109962437926952),(105,1026926278358106197),(106,108309143945317),(109,7382802497),(110,68726255222825),(112,436900846605951005),(115,15369125928),(117,9334782164709875376193),(118,436899747496976409),(119,1026937276159164516),(120,16913014908),(121,100065759371329),(122,46734680629268),(123,9445872513899808006240),(124,609131486839735687722622853152),(125,8389435460),(127,1135032463309357120),(129,14698373267),(131,69825968513071),(133,116561118937240),(134,4612149935372925149190),(136,1139545961024602214),(137,53330676416541),(139,109962437927015),(140,531483586881970246),(141,77380587633863378024005696),(142,954873082366459969),(145,1135023664531472449),(147,1108009767845642427),(149,990909029164531844),(150,11274813480),(151,7423673908471319598763024400646190),(152,55829766580724206422110384212391829542),(153,38083487868848175575072774),(154,68723839148064),(155,16040419431),(157,1108014715043799142),(158,8523849793),(159,12215197842),(160,122609909063777),(165,8389304349),(166,8523849757),(169,184663529318678545),(170,16577650790),(173,106113677393948),(174,55531780341801),(175,609137229384916799150768742552),(177,14462684238689358585862),(179,563007134804647965),(181,1108014716319056059),(182,88521223381088),(184,88521223315552),(185,563005484463104029),(187,8389361693),(188,68725986992188),(189,17114783846),(190,16912818300),(191,311998672595297419729609916440),(192,436884902143926297),(195,3800358068347996520473),(196,141304291393633),(204,314472437090631394267704401926),(208,14499609271828331798594),(212,1324114368627269666),(213,8634067138275356352716),(214,1053962173867958469),(216,2576158206762257105676513871200322),(217,819750800968704162),(218,8389402653),(220,968391031363125350),(223,40134926188569),(228,4612064357084333154310),(229,8523358267),(230,50583642480660),(231,1783450743219552262),(232,7181492283),(233,1783494177620246588),(235,4295295000),(237,539805937723979224424136081492),(239,257520544789376820230125486104),(240,468429891147636785),(242,1783494180170465346),(244,9224227823595561549836),(247,729663412841750553),(248,1472735358306844738),(249,26391030841352),(250,4353900032388126728239),(251,138542827675688),(252,68725181227028),(253,68727664812117),(254,68726456713257),(255,436884902009856031),(258,572025880072429659),(260,990910679572381797),(262,1126035157645672580),(265,140203773485158),(269,59380608016401),(270,563009332753956893),(273,120960709206169),(275,572025878663045180),(276,140203772993638),(277,486447587655114800),(278,14228332628),(279,118210990497894),(280,128106460668006),(291,1031442525658071142),(292,1765436344710070278),(293,1071984266945257574),(294,100067035119783),(301,7969961824275611672678),(303,1062977070777794662),(314,69826907693103),(315,262470492258837264976979705860),(316,21103969179244283702493935295879520262),(317,999917329072070758),(318,68726859563056),(319,8781695138458540515430),(320,1126028562656616602),(323,69827377856577),(327,8781618563517892575334),(328,8154447287659701805158),(329,74357719574409954863661158),(330,1126025815018365030),(334,619044375591201458900343898215),(335,69827176546398),(341,626467786025566783977530400915),(344,1841997538375368710),(347,563009333559468092),(348,1126002721985609872),(350,128657491853511),(351,57181383295017),(352,124804368728166),(354,125908377215129),(360,11953940561512800755716),(361,11953940565911115702276),(362,120407396073604),(363,1769972933713297474),(365,990910679573143714),(366,1053968221517553861),(367,14161354898),(368,125908377215072),(369,1139527813981954144),(372,179227241021511),(373,60480388137001),(374,2743307478013859834629323960886612602345275493),(375,14362935495),(376,1148538314053574813),(377,1126024165750923366),(379,11274821639),(380,1751958535203815490),(381,117112149655684),(382,16912449576),(383,1824016129241743426),(384,3837386685926861209608),(386,292766965087723561),(387,100066833662017),(390,4899282969),(392,486445940870815785),(393,262470491963644309505084358662),(394,1153060609606770784),(397,16617074130405028361817667588107321348),(398,21103685190843581805949672556085886982),(399,53330676506649),(400,1139548160517644384),(401,68723839320105),(402,215421515808933400127878594564),(403,32039744327097051387052036),(404,1139548708729856096),(405,436900847075696665),(406,4362584093),(408,1139536613565079654),(410,15053020599040051159106),(411,2555846082366163909011790016790548),(415,125900591538201),(416,60480119504973),(417,119311307448416),(419,1134991223099465768),(421,13221290085),(422,141304224292960),(423,14610114065644726231046),(424,141304358510688),(425,141304359002208),(426,140754468946125),(429,139103053717600),(432,14610114065644726198278),(433,2576128490155725788161253572739078),(434,60480119504937),(435,119311307055200),(436,139103053258848),(442,138550947881021),(443,140204577882170),(445,436899746289295377),(448,12396644407632368042000),(452,121510330343520),(453,68725584339004),(454,262470491963644302907209203716),(458,1139527814585983072),(460,1126035161941237907),(461,139103053652064),(463,68725181620284),(464,463922444504834121),(465,121509793472608),(470,121510330736736),(471,140202699579488),(476,140202699612256),(477,1126035162478100684),(480,4685941425712683933737),(481,140202699120736),(482,119310501748832),(483,119311441666144),(484,1139541013222342803),(485,999917878962077846),(486,531485236149411907),(487,1062975420436652134),(490,9076798001594171441248),(493,141301808111712),(494,121510733455456),(495,140754468823269),(496,139103053766752),(497,1139527817203302496),(499,9445723876418527690848),(501,68725986893865),(502,8744783632613942902984),(503,9445732885817342558304),(504,9335183025764077510752),(506,262472306053471624333556727836),(507,120960574849193),(508,1144036915529629793),(511,9298154428528259072097),(512,53330676531225),(513,8154442781860312612961),(515,139105066057786),(516,8117526752068813783141),(517,267426181904570926632681062406),(518,120960709206112),(521,4353868498393568370719),(522,572010485097168925),(525,141304291885153),(530,53331481591837),(532,12953501720),(533,563003284097671193),(536,1139548709199716553),(537,15369674963),(540,68725986828313),(541,12214140952),(542,1769974583719051330),(545,1153060609606721632),(546,4686004476659773022243),(548,900819992306720777),(550,900803495404576792),(560,2147688455),(596,57181383401549),(600,60480119676993),(619,56628808589347),(661,1157564200911634496),(676,8389484604),(702,13503584176538450182190),(739,572010484829167686),(788,531476438915391510),(795,1153061708313116862),(808,14499438098204019703812),(809,14647012050793696116740),(816,3763460089245669244944),(817,237708971094869580593655521284),(818,14647376859956772913156),(821,3219733),(827,59380608049219),(828,3252503),(832,141295767789633),(846,1053962173263970376),(848,3252549),(853,16912687228),(855,17946728118701922802241240116733640708),(864,16912449560),(865,53332622876749),(891,954852191243370580),(893,864780198695960640),(896,69827377668125),(898,100066430959748),(921,8523849820),(979,53330676514833),(1000,57177356312593),(1004,140200283398314),(1006,130306423800013),(1014,138003475005653),(1016,3136320309993406652420),(1018,9298212976966775767068),(1027,53332622811168),(1029,1031445275444158665),(1034,59380406698025),(1062,436899197472735261),(1070,436884902144081945),(1072,9076798002144061595846),(1074,292766963879616537),(1075,572010485164728352),(1081,1130529415317070011),(1087,2190757757739575665019350268755984),(1092,74355948493227878307274760),(1094,120960977666261),(1097,6913040452),(1099,135802438246554),(1100,68725651243067),(1102,69827377799233),(1109,124809335472341),(1111,68726255484988),(1112,572024229395619902),(1119,1134990673343651864),(1131,7248601189),(1139,59380608049187),(1140,436889300727308313),(1142,67627213717605),(1144,6510092317),(1145,328785314464317460),(1150,328785314934104084),(1151,3578997135614385790996),(1152,4362567712),(1154,468429892288544788),(1155,35738288988192),(1156,843877),(1159,91816200634409),(1160,59380406493252),(1161,59380406591561),(1164,6778691657),(1165,53332488560672),(1166,468400752277266437),(1167,35738154770464),(1169,40135395975193),(1170,436884902009765917),(1173,50583374045204),(1176,53330676359197),(1180,120960709206217),(1190,531478088451285062),(1193,486445940870815792),(1194,990904078744895620),(1196,67626139820100),(1197,563000536661000252),(1203,117655663714311),(1206,130307900031163),(1207,69827377856604),(1209,121509256011858),(1211,563017030879158357),(1215,563000536660934676),(1217,8389140539),(1219,59380607877185),(1222,1031443076219551945),(1224,6174711875),(1226,35738289135657),(1228,69823350923305),(1229,1053962173263904832),(1230,50583239335955),(1231,57177356312581),(1235,2576128492272046993798200480104454),(1236,137455463973027),(1243,100067236446375),(1248,572010484828979259),(1250,128657491853494),(1255,436896998315237401),(1257,831924723608161131886698168329),(1259,139103993372892),(1260,68727664713805),(1265,572015983528288304),(1266,53332421550100),(1267,7181500517),(1269,1053962173263708200),(1270,5704802324),(1271,1024059),(1272,12953534522),(1273,3837251568591855493145),(1275,572022030372134943),(1278,436884902009765913),(1280,572024230804463647),(1283,314470320990737138909272211462),(1284,292766963879583761),(1288,468429892288192517),(1289,8389492795),(1295,9335106465120168443968),(1296,148635831811342344),(1298,53332488216599),(1300,563017030140862524),(1302,3984965149814021595204),(1303,1076460377775333538),(1306,15369420946),(1308,15704875175),(1311,138550948839547),(1314,40136536825881),(1317,436884902143983641),(1318,140754468692181),(1320,495449290224181289),(1321,972894631594893445),(1323,139102919524565),(1331,53332622778400),(1332,68723839320112),(1336,120960574963781),(1339,436884902009708561),(1357,139100973129882),(1362,75867511591660569632448575),(1371,56629211242534),(1376,9335083946572611281078),(1377,1139539363417989302),(1378,68726456885316),(1382,14462679743887837822992),(1388,486445941139349577),(1391,105007723020336),(1393,69827377766429),(1397,139104060407995),(1406,1126035161941205139),(1418,140754468700347),(1420,1148522371134759059),(1423,53332018831392),(1428,572010483352567839),(1435,12886155328),(1439,963840147165290563),(1442,35738288988189),(1449,35736879628317),(1455,9224444023324234522794),(1457,118761551708293),(1463,837769594772398143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a023c2e5008d 0x5b400940e58712 0xe3c1eb898c8273 0x1dcc02c801282db) (w 0xa6401f806b0486 0x1663be812d0e46 0x1da4096826300bd 0x1df402c80750dce)) (q (w 0x1e0c019878e80b3 0x4b6054876680bf 0x266a0c5c11d0f75 0x1dca0c8c3e10736) (w 0x6aa0d3c767007e 0x1f2a0d5c35b06ce 0x158c0d541af8246 0xbca029c0530aca))) (q (q (w 0x4a0d5c3910bde 0x9342a141bd8882 0x496092801283b3 0x2220f1c56f04f9) (w 0xebc03a40898822 0x3f41b4895483db 0x2600485f10046 0x1e3c11c886500ad)) (q (w 0x240098261104a 0x11414c86190312 0x2641281cb0f52 0x240cd819301d5) (w 0xcf42634009904a 0x1a0402240eb8672 0x26004882102ba 0x72e3b982370f1d)))) (q (q (q (w 0x191c02240098012 0x242fe86190532 0x80624283f48013 0x12c4103c8d700a1) (w 0x20842aa85090012 0x8ac18941cb8396 0xaa40a88a77060a 0x80610083be8417)) (q (w 0x1dca107c1970395 0x1f5c383820f0392 0x1d40228353104a 0x66c0ed420f8012) (w 0x1f641788b190046 0x20941bb80130516 0x95c13182610f52 0x260e5800900ea))) (q (q (w 0x244fe82390e69 0x8dc3b9820f0422 0x152c10540098f1e 0xac4208841d066a) (w 0x1e9c10c82a304d6 0x17bc309402383fe 0xd4c03a41cb869a 0x7fe1dc807483b7)) (q (w 0x16441bc85591001 0x16cc1d8420b8b2e 0x8861b383b6841f 0x1f02112c56316bd) (w 0xcc004422b8012 0x72e1f081ca8477 0xec2112c5ed0449 0x634063424585f6))))) (q (q (q (q (w 0x6362e28444818f 0xafa013c50d004d 0xacc13b42558a1a 0x14e017805284b3) (w 0x46a135c51705d5 0x17140cc411b805e 0x9de4f683368333 0x30a002c5a70009)) (q (w 0x17ac03a40c38b92 0xa5e2fb80748513 0x1d2150c5cf00e9 0x17cc03a42a58b9a) (w 0xaee2fa80748563 0x1d20bdc17b00e9 0xa2c03a42bf8c7e 0xb2631680748517))) (q (q (w 0x1d2167c62f00e9 0x18ac03a4285850a 0xa0e141807485cf 0x1d2114c22900e9) (w 0x84c03a428d851a 0xbae1a880748427 0x1d2178c3c300e9 0x18cc03a430b8c6e)) (q (w 0xc4e31a8074861f 0x1d218bc63100e9 0x18641fc40758c76 0xcbe30c841a8633) (w 0x4a0c4c6190311 0x40400940fd81fa 0xcd622a80128203 0x4a19bc4530025)))) (q (q (q (w 0x5a4009416f82de 0xcee1d1801282d3 0x4a19ec3690025 0x484009417182e2) (w 0x4e08f80128243 0x5d2082c1090209 0x424201411f8212 0xb9408c80c28213)) (q (w 0x4660de899a8187 0x1be18b806f0625 0x5d603481ed05dd 0xd1601c8213062e) (w 0x29e2dd80a704a1 0xd260248a2111f9 0xc6208cc3350231 0x295c18c4335828a))) (q (q (w 0x5160dc827b028a 0x1d614b828b00e9 0xa2c03a8137049d 0xd4607283b68633) (w 0x6ca1a9c3dd1119 0xc720d9c28d0516 0x155410a82750112 0x9d62df89f70a22)) (q (w 0x1afc50080bf0ca5 0x239c075838110fe 0x854047825511da 0x1f4450885551232) (w 0x1bcc047c5110b7e 0x154448840bf8f6e 0x2172075c7c7058e 0x18415342c784ae)))))) (q (q (q (q (q (w 0x1b52030c16110ba 0xcd413d406780ce 0xf5c0a241b98372 0x36006899a828b) (w 0x10c01f896f0f95 0x20f4489880084f7 0xcd60bd830e863b 0xd760f682a507a9)) (q (w 0xc5e0f682a5062d 0x221afc2630c11 0xda60568009807e 0x20f21b5c0fd0241) (w 0xac092436f8a12 0x1aac522873e86e3 0x49a1bbc17d0efa 0x3c12d81b90582))) (q (q (w 0xf5c1c785d514a6 0x20043f58719105e 0x49e13787b30f32 0x278c330894d06c5) (w 0x16fc007821f06fe 0x123c403827304e2 0x5840c0812708c6 0x572093c7eb0e32)) (q (w 0xd2c1d94181873a 0x1cfc093818084b7 0x5f43be883d0476 0x49e355837706de) (w 0x60c03483090099 0xf8c19483210a6a 0x60e0ae87ae82fb 0x8e40be88930f29)))) (q (q (q (w 0x83c45582c3035a 0xf9452b835b0442 0x62458a420f8476 0x44c4cc83370f02) (w 0xa6411c87630422 0x6b2107c20f0476 0xd0c45583b702fa 0xc1c03d81ab06b6)) (q (w 0x87c2c885731156 0xca419085170a8a 0x83c11d834306b6 0x24c3d7417d8ef2) (w 0x624134826f080e 0x5f40b08299120e 0x24e3bc820f015a 0x5f61eb838f04b5))) (q (q (w 0x16fc59f800f0ee9 0x5f4056816108c2 0x3e049820f0476 0xf5c06482910371) (w 0x5f65a983368193 0x5f40d5c1890c25 0xa6400780c90eea 0x83c05681610476)) (q (w 0x340d68086801f 0x3c2db85ed0bde 0x3e107823b0532 0x219c20784310355) (w 0x8ec14c8161001e 0x3e093820f015a 0xd6c1a182090125 0x8ec19483210a8a))))) (q (q (q (q (w 0xf8a007c127001e 0x6aa043c23b031e 0x3243c88867081e 0xa640b08401154a) (w 0x5f612080428127 0x8ec11b82990126 0xcdc49c4093810e 0xa6442e817c835b)) (q (w 0x4fe07e813e82fb 0x85c124843d11ad 0x584154813f082a 0x2dbc54d87850876) (w 0x2ca40be826904e2 0x16fc2538037036e 0x44c09f403789ee 0x9a45b7829b1536))) (q (q (w 0xdc12080ad00c2 0x21c3ca84a709ee 0x8dc093800f0126 0x1dc21d400f801e) (w 0x2a6a01bc1b7046e 0xdc11b8b6f027e 0xe5201bc269024e 0x2c5412181850312)) (q (w 0xa645b785f1049e 0x8ca030c33704d2 0x28e42d9838f00e6 0x3f40c2896d07da) (w 0x17c454d824f15d6 0x1d92039c239066e 0x2b403987a3148a 0x9a411d80610472)))) (q (q (q (w 0x1dc056406184de 0xe52039c0610472 0x93c12181851262 0x1cc3b18b6f0be2) (w 0xa64134803700c2 0xde00781270476 0x8e43c04061865a 0x5842318a6680e7)) (q (w 0xed416181e0810f 0xa9c04387ab071e 0x1cc056885d02c2 0x8ec19b87af0a1e) (w 0xfb42db81aa80e7 0x21e11d83370532 0x1fb41da80e906e1 0x10c04386150b6e))) (q (q (w 0xcdc14c8073058e 0xf6c09240738476 0x185c3f683f1010f 0xfb2049c3370642) (w 0xac04340e98b6e 0x1d92043c3b50762 0x86415182570306 0x110c043839305be)) (q (w 0xcdc1ce809301d2 0x1fe41118042810f 0x1cc3d189c1058e 0x8ec19b8299010e) (w 0x1ff4491877880e7 0x90c29a824b11ae 0x88403f82fb015a 0x49401583590052))))))) (q (q (q (q (q (q (w 0x14940c482a7028e 0xe4c1c882df0432 0x2c5457583ed0a8a 0x8ec19b829900e6) (w 0x49c007803700c2 0x14240cb883c801f 0x9a014c5170efa 0x764034402b80a2)) (q (w 0xde0bd82130562 0xc4a030c3d714a5 0x8e43ca407383da 0x24e11b8794810f) (w 0x25b454d81ad02bd 0x9a43fe87af049e 0x5844838923063e 0xa8430a861303b6))) (q (q (w 0x20f40078289066e 0x84404380ef0e76 0x24c3bc82990f2a 0x1f8c38981c8815b) (w 0x1de414c808701a6 0x1cea049c0ad0126 0x21e049808700ee 0x4a03cc16f00f1)) (q (w 0x15cc13e401381fa 0x4dc0bd409389fa 0xa5c185824f0626 0x34e0cc8596815b) (w 0x21e04382350f8d 0x1e52074c33d0c25 0xa0c1874087810e 0x49e0a0831881df)))) (q (q (q (w 0x7a209bc283049d 0xf9c001804f059e 0x95414b836d024a 0x1eec20783c501fe) (w 0x4e410a80eb016a 0xe043855d0bfa 0x8ac1b380d506a1 0x1d9c288855d0006)) (q (w 0x8440ef4003810e 0xc6131803081ab 0x21c0018509010e 0x5ec15883448007) (w 0x16640418662827f 0x131c16582cd0386 0xc72041c21f0a22 0x20a0a0c0870aaa))) (q (q (w 0x155406b814105ea 0xc3e5815d010e 0x76c0744083810e 0x20e04181418512) (w 0xc04181410ef9 0x20e02b873e8007 0x144413e855d040d 0x1f2a0a3c087042a)) (q (w 0x110a0a3c1470282 0x5720afc28903b6 0x21c0528083007e 0x1df20a3c1470006) (w 0x69c284803102be 0xc0a387670e46 0x2d40434003810e 0x51e1158003085a))))) (q (q (q (q (w 0x47a0b7c0870302 0x4ba048c3ef0122 0x1b44025805d010a 0x2bc0e6404b8cbe) (w 0x12c0d086510832 0x279c26388e70042 0x1444489808b0386 0x1bcc06b804b8aaa)) (q (w 0x164a02ec2150f6e 0x1440a981a1159a 0x22c489892b0832 0x2cc48282cb0aaa) (w 0x50c04840518a22 0xc4c10983cb0322 0x7b418b822f078e 0x1eec0bd80510f86))) (q (q (w 0x17402b89130116 0x155410a82890f6e 0x110c115405183b6 0x1f2c14481db00a2) (w 0x146043800302de 0x176132842d115d 0xc3c4958289105d 0x7ac1348115021e)) (q (w 0x15ac0bd8b45123e 0x9842aa84b111ae 0x21610f80870a22 0x1aac1448adf0625) (w 0x21415281ed04c2 0x1440018147043e 0xfc02540858456 0x1743f58719043e)))) (q (q (q (w 0x144001808503b6 0x20a025c0870456 0x8ac025803f02e6 0x12e0288003010e) (w 0x12e0258181010d 0xc115842d06bd 0x21c2ae804b0ece 0x1b9c3b480ca80a3)) (q (w 0x12c3b38509073a 0x7aa028c051010e 0x1dd44958901021e 0x159c2078535062e) (w 0x8ac30883550c26 0x76c144800304c2 0x1df42aa87670432 0x110c043804b00a2))) (q (q (w 0x1443be828903b6 0x7b405140038096 0x904001404b84a2 0x1e0c11b800280a3) (w 0x14411b80f280bb 0x21602e822b0006 0x174045c5090195 0x1cfc0438085073a)) (q (w 0x14602886df0e56 0x3942aa85090811 0x1dc0428003010e 0x2140af805d00a2) (w 0x14614b824e8007 0xbc40ff83930209 0xa5c18985bb04a2 0x8fc001405d85d6)))))) (q (q (q (q (q (w 0xa0c1428780810b 0x27c2048c55d1426 0x15ac048830f052e 0x235c0bd8a13004e) (w 0x21c001855d05d6 0xc07880030136 0x1ca013c003047a 0x14240434073854a)) (q (w 0xcf405980988123 0x184c0228555081e 0x110c048808500ae 0xa2400182eb010e) (w 0x8a419a4003804e 0x1d9c0b987ca804f 0x1e6202bc22b025a 0xc3b18057014a))) (q (q (w 0x59c0964057810e 0x1444001822b0f96 0x6ba042c767010e 0x21404380a50472) (w 0x98c15b405780ae 0x21c02b877d0aba 0x15e042822b0006 0x1294253817b0b75)) (q (w 0x14442138010810b 0x1f2c0018767010e 0x21a04cc003025a 0x1312052c099014a) (w 0x4ec04287f514e2 0x3ce14b817b073a 0x21a087c0a50d81 0x1b9c3b4839d0116)))) (q (q (q (w 0x15c04c810f0efa 0x6741c7806080af 0x94411981850146 0x20040cf82a100a2) (w 0x248c0dd824304d2 0xaa41ba82971496 0x6bc04382110a22 0x1f2c001816101ae)) (q (w 0x6fa030c0a500ae 0x162045c0491112 0xc02b80d700c2 0x18604284c280af) (w 0x1a2042c2a10039 0x5ec164828d136e 0x2a6c51c805480d3 0x146145896d00a2))) (q (q (w 0x21a02ac1271535 0x8e43b140998176 0x29604c80a38e46 0x1db446b893900a1) (w 0x261c575824306f2 0xc7c2aa83370eca 0x69c06b850911e2 0x15c04c80a50ece)) (q (w 0x28b2028c003010e 0x119431440578596 0xbb41da4099944a 0x2ee1208050814b) (w 0x1424115841f0021 0xbec0304011810e 0x3fc14b818f032a 0x155402887cb0022))))) (q (q (q (q (w 0x4604385090006 0x3ca018c5090061 0x63c0ca82fb11ae 0x1cfc091831f0f66) (w 0x142405d80110062 0x21c02880030aaa 0xa3c25282928023 0x235c0bd81c50986)) (q (w 0xde408e80db0ad6 0x292018c555130e 0x235c17d878902f6 0x6540e381c506f2) (w 0xcdc11b818f130e 0xc04885550062 0x2ec043801100a2 0x194407682488023))) (q (q (w 0x4644ce8527071a 0xc63db86f3081e 0x144030c2370f05 0xa008c01100a3) (w 0xe028801111e2 0x3ba008c909010d 0x5a403c4051852e 0x15ac13e8203055e)) (q (w 0xa5c0bd80ef004e 0x8f43b140278506 0xc052c23500f3 0x1434008802a8007) (w 0x132001c0870006 0x460bd80390426 0xae05e80d901f1 0x15a01cc23d00b1)))) (q (q (q (w 0x21a02bc41d0abe 0x198205dc003113a 0x86c2d383bd0826 0x75407086ae817b) (w 0x1a4c2bb8a07134e 0x9ac10d8255059a 0x239c4f384c705fe 0x1554044805704ea)) (q (w 0x85404380030122 0x22c405e881480af 0x118c476829f0aee 0x242404885bf0aaa) (w 0x1d9a05ec0870006 0x294001800f00c2 0x15c0a2822a81b3 0x1edc37987bb0f86))) (q (q (w 0xc484800f0f96 0x36e06c80bd010e 0x1e4402b81450f1d 0x24243c486eb0f0a) (w 0x8d405e80870006 0x6e420280c881c3 0x11403d83d710c2 0x1e644178057045e)) (q (w 0x1c643f58801065e 0x242405e80db01c2 0x15e001808701b2 0x2f6001800f166d) (w 0x2f404180bf02b9 0x15c001800f010e 0x23a007c23f01b2 0x6ec33b8035806a)))))))) (q (q (q (q (q (q (q (w 0x854007808302ba 0x21c2aa805701b2 0x21a007c0030122 0x15e0018091020e) (w 0x574047c37904a9 0x21c00780d91232 0x10c21c8060801f 0x18600780030482)) (q (w 0x2ee00780bb0ecd 0x8dc08540bd8482 0x103c0c782da817f 0xa1c3dd896f0686) (w 0x21c2aa80bd017e 0x2ec0308003001e 0x8ac11d80ea80c3 0x2b1205ec00f0006))) (q (q (w 0x25bc20783f70586 0x155405d8061017a 0xc0078091010e 0x2ee197804480c3) (w 0x2f62ec85fd12ee 0x18411e809b00c1 0xbfc20b822c80c3 0x13c0f381d50d26)) (q (w 0x103c10a8139024a 0x19dc06e825d04ce 0x2d425489e711ce 0x3c05e806100ae) (w 0xc04385550122 0x1af40d48130809f 0x1cd420b81a10d0e 0x239c33b8909042a)))) (q (q (q (w 0x15c0fe80b50952 0x24400780bd00c2 0x13c00180870aaa 0x57401a81ba8137) (w 0xc0308677042a 0xd604385550122 0xd439a8ad90135 0x2442aa80bd009e)) (q (w 0xd6043800f0006 0xb5c01086870141 0x854047820504b2 0x155447386771212) (w 0x24425480fb13ce 0x18402b800f016a 0xe7400185bf010e 0xd41ce815d006a))) (q (q (w 0x7ba001c08700c2 0x1e0a007c2b901fa 0x1f4412440358852 0x15e25e8002809f) (w 0xe2030c1970005 0x3f4073408781ae 0x284c03087650242 0x21c072815b0ab2)) (q (w 0xa0c02e40878006 0x180c2ef876480bb 0x1564133806100ba 0x21c0a6817b036a) (w 0x4aa02ec003005a 0x1e2420782d90336 0xc0c983eb0e66 0x1c4487804c810f))))) (q (q (q (q (w 0x102026c003005a 0x1e8a020c003052e 0x9ac2b58041009a 0x156410a89ef07d6) (w 0xb428b808702f6 0x11240e140418006 0x13628b8215036e 0x174001804105c2)) (q (w 0x17621580a88083 0x35c043c0610485 0x2464f7879c811f 0x55c213891b0f75) (w 0x104047406b80d6 0x15ac04681c08083 0x2004105804911d2 0x2360018215005a))) (q (q (w 0x7fc1ee839100c9 0x248c40040658576 0x1060208798811f 0x103c0bb409b8852) (w 0x2d61f587888143 0x1b7c03081c90e45 0x1d8a05ec39d0e52 0x2fe3c186eb0392)) (q (w 0x2fa064c2c50005 0x26c05e8241073a 0xa020c7990082 0x1324001409b85b2) (w 0x2fe2688002817b 0xa06cc4cf0005 0x15c16940db8aca 0x38602b82d081bb)))) (q (q (q (w 0xa073c1930005 0x133400140eb8336 0x3be2b1800281db 0xa02bc0570635) (w 0x2b0400140f393ae 0x3ee16e800281f3 0xa07fca350005 0x5ac00140cf819e)) (q (w 0x31e0638002820f 0xa003c0070005 0x91c001410f90e6 0x4764058002822b) (w 0xa038c0710005 0xb4001411f84be 0x4861988002805b 0xa091c33f0005))) (q (q (w 0xbc00141258556 0x49e2198002805f 0xa095c3df0005 0x444001412f879e) (w 0x4c61e480028223 0xa09dc16d0005 0x894001411b8236 0x14e02980028287)) (q (w 0x102001c2950005 0x8dc02c4145846a 0x2b8c215812c80b3 0x51e0218059036e) (w 0xc3ee85390ad1 0x4bc07380eb05f6 0x24609e8090825f 0x394087812705e5)))))) (q (q (q (q (q (w 0x51c048814d005a 0x1ac02e40918472 0x3ea02cc12f00b2 0x17600183b50562) (w 0x1ec03280e5024e 0xeb4006406b805a 0xbec001805d0562 0xb402c806501d6)) (q (w 0x32c394400d80f6 0x3405186df089a 0x8dc048812f073a 0x23a006c23901ce) (w 0x8e40214059843e 0x4bc11b877d00b2 0x234035405d8f96 0x1df4014873f00ee))) (q (q (w 0x1f2c02e812f046e 0x514006823900f6 0x145c068400d8082 0x10628d89f28053) (w 0x1c4090812501fd 0x1343b1405d805a 0x34030872500ba 0x49c001404d8f0a)) (q (w 0x1f3a02ec04d005e 0x10615982b50082 0x8dc01489f30ed1 0xacc15a812f0f9e) (w 0x174026800d0e56 0x3202ec23f009b 0x8e4026400d8f0a 0xea006c00d00cb)))) (q (q (q (w 0xee016803d145e 0xf609f80710021 0x184406d80ef00fd 0x340178189149a) (w 0x39c122406b80ba 0x1ac1ad8367019e 0x25a035c00d009a 0xe3c5b18afd1352)) (q (w 0xbc026802d07b2 0x1fe035817b001a 0x185407980db0775 0x3bc01b408d805e) (w 0xe44088408f805a 0x3ec09383b48123 0x904047817b0122 0x23c450f4091809a))) (q (q (w 0xbbc0478091066e 0x13403f80c90482 0x176035805d001a 0xd9c0ed835300a5) (w 0x34026806b00ba 0x7ec05d800d80ca 0x4b2026c7990bb2 0x89c0308ae304c6)) (q (w 0x7c2029c00d0456 0x1760d882e90ade 0xb40aa8afd01fd 0x1b0c091805c80cb) (w 0x1943c884630b8e 0x1bac3c287250112 0x3401785bf0f1e 0x462026c23f009a))))) (q (q (q (q (w 0x13402f405d8256 0x1a84070404d801a 0xaf400b803a80cb 0xbc0958613037a) (w 0x1ea200bc12100e2 0x29a01dca13056e 0x1fe141806b84fe 0x22620f895912ed)) (q (w 0x1e042eb856b00fd 0x15644f7897704d6 0x1e640bd802d00e2 0x1e405a800d0f1e) (w 0x5e203fc04d0f32 0xc4434e409184ce 0x5c0de802913d6 0x26a407582d4802f))) (q (q (w 0x5c084839907fa 0x184c09583550a8a 0xbc15f80610c22 0x5ec006802d00fe) (w 0x440ee4017809a 0x29c129828d0366 0x39c003839701fa 0x1e64131817880ff)) (q (w 0x3400b822b025a 0x24c43e5409780c2 0x5c11580910efa 0x24604b8061001a) (w 0x4c40468973023d 0x4441c180070732 0x25e017802d00e2 0x29c09880690c21)))) (q (q (q (w 0x83457e839905de 0x5ec006802d01d6 0x25a034c0e7005e 0x1e9c033409782f6) (w 0x265413683050afa 0x254c3c0854b04ae 0x25c3c4806914a2 0x1e0c3b182190a2e)) (q (w 0x8ac02680610dd6 0x5e048800d002e 0x4dc053824d0229 0x3401682970506) (w 0x3403f404d82f6 0x5ec01682970b76 0x1a611d876680cf 0x13c0e1805b13a5))) (q (q (w 0x15dc17c82d70d76 0x7f40f1827d082e 0x145c4ec82150e66 0x1e3c2ec8299006a) (w 0x1d8c3c286eb001a 0x18400b800d00be 0x1343c040358f32 0x1e02026c5591426)) (q (w 0x13401489ef004e 0xbac022814b05d6 0xd40308243001a 0x260c3b24027802e) (w 0x3543ce402983ae 0x156401485171426 0x1c406b80670102 0x1e7c0bf4029847e))))))) (q (q (q (q (q (q (w 0xa4013404d8f3a 0xa600b803500c2 0xbbc19d80370029 0x3b457e839906d6) (w 0xa5c0758067041a 0x39c09c817b005a 0x35c509804c806f 0x9c11f85590456)) (q (w 0xa401b800d006a 0x5c01a8061004e 0x9c11f822b0296 0x3a2013c799001a) (w 0x36c07b4029805e 0x4ac4e24035805e 0xde0e5834d006a 0x13601783990261))) (q (q (w 0x9c01b800d00bd 0x9340a14037802e 0xf411882130022 0xc52008c1db011e) (w 0x444e281db005e 0x18401b81db006a 0x222008c017004e 0x18041b981e500ca)) (q (w 0x107c2ac899f03fa 0x69c39140178a2e 0x1a0c00d8164804f 0xe2c1cf812905f2) (w 0x145c151891f0a92 0x8d402981ae8037 0xe0201bc00d0022 0xb5c35d804f00b6)))) (q (q (q (w 0x9e40f1857705f2 0x105c4f7821503fa 0x145c4ec855904f6 0xda437987b705ea) (w 0x10c11b80690bb2 0x3411a822b035e 0xc340c5403d8b7e 0x8dc034803d009f)) (q (w 0x3411a8043006e 0xde00882390022 0x4b401f88bf02f1 0x8d400681af0456) (w 0x1aa01ec011046e 0x9f414582970ad6 0xb44f782150f3a 0x8dc013851700f6))) (q (q (w 0x14e038800d0022 0x14c01f872b02fd 0xdc11a81af0456 0x1d2029c00d0022) (w 0x15ac3ce819f02ea 0x85413e89ef03e6 0x1ec01687290092 0x34013818b0a2e)) (q (w 0x6a02dc011046e 0xfc45f821f0e56 0xf4029818b00b6 0x8d411581af004e) (w 0xdc008800d046e 0x6ba00dc0110472 0x3411a822b0e02 0x1142ac821c806f))))) (q (q (q (q (w 0x3413381b505d6 0x52c1154037806e 0x4400d8037001a 0x6c11a81ae8037) (w 0x4411c8011001a 0xbc02e86128037 0x2341cc8006806f 0xbc001807b005a)) (q (w 0xe94161811e807b 0xdc01e840f0c1a 0xe0c03d801d0012 0x8ac038802f0006) (w 0x34008801b046a 0x1a01ec0110472 0xea201fc0bf009a 0x8ac03d801d0166))) (q (q (w 0xfc1618239001a 0x1ec0168071007a 0xbc0018383046a 0x9a001c0110036) (w 0x1ec11c801d009e 0xc11b800d046a 0x1c12001c0110036 0xa0c14b825101fa)) (q (w 0xbec1da840f0e66 0x8d4073809b01d6 0x340058780801b 0x26c09383b5081e) (w 0x2e11a8799046a 0xccc2fd81010501 0xab41b586f6801b 0x1bda008c04501d6)))) (q (q (q (w 0xd5c07582ad0026 0x114006801107fe 0x156401d400d81ce 0x209400687a904ba) (w 0x5c01c400b8016 0x1c9420f899105ea 0x8fc00580f1046a 0xd0c072811c8017)) (q (w 0x225c07e80fe801b 0x1e0417580510506 0x27bc2c8856b0ae6 0x2942828559042a) (w 0x2c07882350006 0xa72008c1b50017 0x4e00182a1052e 0x2a008c01101e1))) (q (q (w 0xd0c08e4017829a 0x4400580a10037 0xe7c03281d2803b 0x1140a5800a804f) (w 0x7400b801105d6 0x6641b2400b81e2 0xc2b986eb00f2 0x13f42b985c1079a)) (q (w 0x34a008c2350006 0x17040ab83cd08c2 0x5e00184fd0ae6 0xbc11a8ac30c25) (w 0x7600582bf0256 0x8d430981bd1389 0xafc095802f06aa 0xe64e78790805b)))))) (q (q (q (q (q (w 0x1cdc10a80990815 0x1844b380390e46 0xfcc1fd806f054a 0x1144c8802d0212) (w 0x4ac2a2840f003a 0x1844309823506aa 0xbc2e08011057e 0xd02008c0030016)) (q (w 0x8d44e2401d81ea 0xd3401a81cb0256 0x2e11f800b0022 0x1d8a008c0410e55) (w 0x27c1da402d80c2 0x3941b580e7024e 0x1c94186802c8073 0x8d411f800b0f12))) (q (q (w 0x73c0d186648017 0x9cc0dd87d103de 0xf04525891d01d6 0x1df4282821101ce) (w 0xc02187190fd6 0x5c4007403b8016 0x43c01c80e701d6 0x1db40238774801f)) (q (w 0xa01cc0030ed2 0x3641da403d8126 0xbc19b8615024e 0xcf40368614807f) (w 0x1f2c01780370312 0x15cc27e8215007a 0xde001800b0ece 0xec3be800d00b1)))) (q (q (q (w 0x2410c803f007a 0x2c0218061006e 0x1b40178320806f 0xee00184fd0ae6) (w 0x1af41d3841905ad 0x160018381000a 0x61c3f881a500f9 0x152c00288f30692)) (q (w 0x267c2cb8591003a 0x8ac059818d02a6 0x8543e580170076 0x13f40308767029a) (w 0x10c3db86f30ae6 0x1dc0058003006e 0x160058043006e 0x2c030803f0259))) (q (q (w 0x760058242802f 0xc0e884d70719 0x1e741458054806f 0x1f0c42680ab006e) (w 0x2c421286f30f6e 0x6d43e5802f02ae 0xde00580030542 0x23fc024802b01c5)) (q (w 0xe3c09d80190f76 0x1d9c00e82a1006e 0x1400b815700c2 0x5e001800b0e52) (w 0xc430a80bd0099 0x1944124814f163e 0x1bec0d281a3012a 0x39c07587d10376))))) (q (q (q (q (w 0x267c10a87830542 0x1843b3812d005e 0x13f437987b7000a 0x2c00b822b0e52) (w 0x304195401d8006 0x246c4f280df00c6 0x2cc4e784250842 0x5c115801d02ae)) (q (w 0x170439487b7000a 0x5e005800309fa 0x4a00ec52b0051 0xa8414580750096) (w 0x1e742b582970486 0x1f2c10a89ef04fa 0x140308767003a 0xc005801709fa))) (q (q (w 0x76295811a8027 0x1f0a014c00b000a 0x643dd835d0186 0x2c27e85c10f6e) (w 0x103c217801b0006 0x156430186090b46 0x1401487cb04ce 0x2c00980170e52)) (q (w 0x7e400e87ca8033 0x4c00c822b0166 0x2c3948005002e 0xbf200bc4390027) (w 0x22a00cc013123e 0x90c3be82a10516 0x1400c837500c2 0x41a00cc00b0026)))) (q (q (q (w 0xed412187f50542 0xc7c3d9812700c2 0x5c00c88010136 0xe740028161007e) (w 0x4ca00bc00b0026 0xc2d085df03ea 0x761ce810c8037 0x5c36f872b0026)) (q (w 0xfc39f40298006 0x4a00bc0170052 0x1e8a00bc01711e2 0x11c30240299306) (w 0x17043c28a3f0f22 0x8dc01480030a06 0x342a4840d073a 0x5c072800f06ea))) (q (q (w 0x1d92014c013007e 0x45c2e080391132 0xc94100402b8006 0x135c3028561064e) (w 0x1fe42ef8a13060a 0x247c2a486fd0f46 0x248c00185c11412 0xac0088211123a)) (q (w 0xe742a48029022e 0x3c1ba800d081a 0x4c01f801701ca 0xce406e40118006) (w 0x1a8448e83010606 0x1c6400c830506c2 0x4c10882e50a06 0x8dc3be80030092))))))))) (q (q (q (q (q (w 0x20043d9882f0f32 0xfc20683750022 0xe74072800d001e 0x4c03b8013002e) (w 0x1b7c395801c801b 0x4c00680170106 0x54400d400d8006 0x8dc39181350646)) (q (w 0x9c085850306f6 0x28a44ad897f004a 0x1cac1158005083e 0x242fe88bf0dbe) (w 0xc00985c1001a 0x4a404e400f8016 0x8642ac890114d2 0x22fc36f800309fa))) (q (q (w 0x4c00680090bfa 0x34115814b001e 0x214043400f8016 0x240078005035e) (w 0x16005800d0026 0x360eb800981ae 0x18241548489130d 0xc10c855909fa)) (q (w 0x17f40068347001f 0x98c007400d800a 0x6d400585fd0152 0x8e4002400d801a) (w 0x34008c799001f 0x2cdc002400d807e 0x44c00640138016 0x32a006c0130432)))) (q (q (q (w 0xe7417b82390f0a 0x14001806109fa 0x5e00280130d56 0xb8c1ad80070761) (w 0x140068367002e 0x14005822a800b 0x12003c179000b 0x13f4001400b885a)) (q (w 0x5e1d58004801b 0x1200cc0af0009 0x24062401b816e 0x962e08002803b) (w 0x12013c1a50005 0x15c0024029870a 0xc60e880028057 0x1201bcab70005))) (q (q (w 0x1201cc0030742 0x27400140338066 0x9dc002403b8012 0x2405c8004807b) (w 0xe26b80028013 0x5da002c0230009 0x1c17e400b8016 0x1df42ac803a8047)) (q (w 0x4a4011806105ee 0x340fb82a90546 0xbf2011c0130432 0xea011c0230016) (w 0x29a400381350252 0x8c066855904c6 0x440098219001a 0x1c0058798800f))))) (q (q (q (q (w 0x3c0164007801e 0x1e4433580088017 0x31c1538afd02c6 0xcf4308826905ce) (w 0x4c454d8253081e 0x25408180fd01f2 0x3ac01b80270e0a 0x1c073800f005e)) (q (w 0x3400980cd0066 0x5a004c00b042a 0x70c328801f0042 0x39c0758705012a) (w 0x247c0b18785019a 0x95c0018305000a 0x33400787850f02 0x2c10a800d0026))) (q (q (w 0x4c01981410012 0xf401c4005800e 0xa432980190056 0x7401e83be8013) (w 0x19e400480010036 0xc0188305069e 0x1e143c887810052 0x9415481590292)) (q (w 0xbc151826900e6 0x984492800703b6 0x2c0668033000a 0x60098219001a) (w 0x7fc17880150209 0xd40568a9b0256 0x3c000400383b6 0x249415182690006)))) (q (w 0x4c019821904c2 0x7000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h28 h44 h56 h58 h60 h64 h74 h89 h90 h94 h122 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u18 := (R u82 Z864 82)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4112,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1175 71),(R u101 Z2311 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z339 7),Z1581,Z2432,Z3449⟩,⟨Z635,(R (R Z1842 u44 44) u164 164),(R u56 Z2654 56),Z3918⟩,⟨(R (R Z833 u18 18) u145 145),Z2033,Z2847,(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 Z1201 56),Z2342,(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z410 u137 137),Z1620,Z2484,Z3635⟩,⟨(R (R Z701 u74 74) u94 94),(R u37 (R Z1888 u5 5) 37),Z2683,Z3939⟩,⟨Z918,Z2126,(R u57 Z2923 57),Z4052⟩⟩,⟨⟨⟨Z155,Z4160,Z155,Z155⟩,(R u92 (R u90 Z1434 90) 92),Z2365,Z3300⟩,⟨Z497,(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u58 58) u178 178),Z3696⟩,⟨(R u71 Z746 71),(R u37 Z1910 37),(R u101 Z2745 101),Z3959⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2194 u44 44) u171 171),(R u60 (R u57 Z3001 57) 60),Z4070⟩⟩,⟨⟨(R u7 Z311 7),(R u22 Z1514 22),Z2386,Z3353⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1761,Z2627,Z3896⟩,⟨Z777,(R u37 (R u7 Z1973 7) 37),(R u22 Z2773 22),Z3979⟩,⟨(R u22 Z1091 22),Z2260,(R u57 Z3116 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 (R u22 Z1186 22) 56),(R u101 Z2320 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z343 7),Z1591,Z2450,Z3501⟩,⟨Z652,Z1847,(R u60 (R u56 Z2658 56) 60),Z3922⟩,⟨(R u65 Z849 65),(R u57 Z2074 57),(R u56 Z2862 56),(R Z4038 u27 27)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4140,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u57 Z1253 57),Z2346,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z436 u74 74) u89 89),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2493 57),Z3645⟩,⟨(R u7 Z713 7),(R u101 Z1892 101),(R u37 Z2703 37),Z3945⟩,⟨(R Z943 u27 27),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2927 57),Z4056⟩⟩,⟨⟨Z161,Z1451,Z2369,(R (R Z3315 u120 120) u124 124)⟩,⟨Z523,Z1727,(R u82 Z2574 82),Z3753⟩,⟨Z761,(R u37 Z1915 37),(R u56 Z2755 56),Z3965⟩,⟨Z1023,Z2217,(R u57 Z3013 57),Z4074⟩⟩,⟨⟨(R u71 Z319 71),Z1553,Z2394,Z3384⟩,⟨(R u92 Z591 92),Z1788,Z2642,Z3900⟩,⟨Z787,(R u101 (R u71 Z1999 71) 101),(R (R Z2803 u86 86) u120 120),Z3985⟩,⟨(R (R u22 (R Z1101 u18 18) 22) u150 150),(R Z2270 u124 124),(R u57 Z3124 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1193 22),Z2330,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u71 Z369 71),Z1597,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3521⟩,⟨Z664,Z1870,(R u60 Z2662 60),Z3926⟩,⟨(R u82 Z894 82),(R u121 Z2096 121),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4146,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 Z1374 92),Z2351,Z3258⟩,⟨Z451,Z1659,(R u57 Z2506 57),Z3663⟩,⟨(R u7 Z723 7),(R u101 Z1899 101),(R u37 Z2719 37),Z3949⟩,⟨Z961,(R (R Z2166 u74 74) u122 122),(R u121 Z2936 121),Z4060⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z1496 u89 89) u94 94),Z2373,Z3319⟩,⟨Z538,Z1735,(R Z2588 u122 122),Z3820⟩,⟨Z768,(R u101 Z1937 101),(R u56 Z2764 56),Z3969⟩,⟨(R u22 Z1032 22),Z2221,(R u121 Z3039 121),Z4080⟩⟩,⟨⟨(R u71 Z328 71),Z1562,Z2408,Z3390⟩,⟨Z618,Z1814,Z2646,Z3908⟩,⟨Z799,(R u56 Z2023 56),(R u56 Z2810 56),Z3989⟩,⟨(R u7 Z1146 7),(R Z2275 u124 124),(R u121 Z3138 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4129,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u56 (R u22 Z1197 22) 56),Z2336,Z3211⟩,⟨(R u1 Z392 1),Z1606,Z2473,Z3611⟩,⟨(R Z677 u142 142),(R u37 Z1876 37),(R u56 Z2666 56),Z3935⟩,⟨(R u82 Z906 82),(R u121 Z2109 121),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4048 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4152,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 (R u90 Z1423 90) 92),Z2358,Z3262⟩,⟨(R Z461 u26 26),(R u37 (R u1 Z1678 1) 37),(R u121 Z2529 121),Z3670⟩,⟨(R u71 Z739 71),(R u37 Z1906 37),(R u101 Z2734 101),Z3953⟩,⟨Z976,Z2170,(R u121 Z2942 121),Z4066⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z1503,Z2377,Z3327⟩,⟨Z547,Z1752,(R Z2615 u179 179),Z3854⟩,⟨Z772,(R u101 Z1941 101),(R u56 (R u22 Z2768 22) 56),Z3973⟩,⟨Z1064,Z2253,(R u57 Z3106 57),Z4086⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1574 u27 27),Z2420,Z3425⟩,⟨Z628,Z1825,Z2650,Z3913⟩,⟨Z811,(R u56 Z2028 56),Z2817,Z3993⟩,⟨(R u71 Z1169 71),(R Z2299 u173 173),(R u121 Z3149 121),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4113,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1182,(R u101 Z2313 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z340 7),Z1583,Z2435,Z3469⟩,⟨Z644,(R (R Z1843 u44 44) u164 164),(R u60 Z2655 60),Z3919⟩,⟨(R u82 (R u65 Z840 65) 82),Z2064,Z2850,(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4135,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u56 Z1202 56),Z2343,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2487,Z3639⟩,⟨(R (R Z703 u74 74) u94 94),(R u101 Z1889 101),(R (R Z2695 u120 120) u124 124),Z3940⟩,⟨Z921,Z2135,(R u57 Z2924 57),Z4053⟩⟩,⟨⟨⟨Z156,Z4161,Z156,Z156⟩,(R (R u92 Z1445 92) u124 124),Z2366,Z3306⟩,⟨Z500,Z1712,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3742⟩,⟨(R u71 Z748 71),(R u37 Z1911 37),Z2748,Z3960⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2203,(R u60 (R u57 Z3002 57) 60),Z4071⟩⟩,⟨⟨(R u7 Z315 7),(R u22 Z1515 22),Z2388,Z3359⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1765,Z2630,Z3897⟩,⟨Z778,(R u37 (R u7 Z1974 7) 37),Z2784,(R Z3982 u27 27)⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u150 150),Z2262,(R u57 Z3117 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4117,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1187,(R u101 Z2322 101),Z3192⟩,⟨(R u7 Z344 7),Z1592,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3503⟩,⟨Z653,Z1852,(R u56 Z2659 56),Z3923⟩,⟨(R u65 Z853 65),(R u57 Z2076 57),(R u56 Z2863 56),(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4141,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1254 57),Z2347,Z3244⟩,⟨Z441,(R u92 Z1639 92),(R u57 Z2497 57),Z3647⟩,⟨(R u7 Z714 7),(R u101 Z1895 101),(R u37 Z2706 37),Z3946⟩,⟨Z948,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2928 57),Z4057⟩⟩,⟨⟨Z163,(R Z1472 u157 157),Z2370,(R (R Z3316 u120 120) u124 124)⟩,⟨Z529,Z1729,(R u82 Z2577 82),Z3754⟩,⟨Z762,(R u101 Z1933 101),(R u56 (R u22 Z2757 22) 56),Z3966⟩,⟨(R u22 Z1025 22),Z2218,(R u121 Z3036 121),Z4077⟩⟩,⟨⟨(R u71 Z320 71),Z1555,Z2401,Z3385⟩,⟨Z599,Z1791,Z2643,(R Z3905 u27 27)⟩,⟨Z788,(R u101 (R u71 Z2000 71) 101),Z2806,Z3986⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u150 150),(R Z2272 u124 124),(R u121 Z3132 121),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4121,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1194 22),Z2332,(R (R Z3207 u94 94) u122 122)⟩,⟨Z386,Z1598,Z2464,Z3524⟩,⟨Z665,(R u37 Z1873 37),Z2663,Z3927⟩,⟨(R u90 (R u82 Z899 82) 90),(R u121 Z2100 121),(R (R u56 Z2882 56) u184 184),(R Z4043 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4147,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1393 u89 89),Z2353,Z3259⟩,⟨Z453,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3665⟩,⟨(R u7 Z725 7),(R u101 Z1901 101),(R Z2722 u181 181),Z3950⟩,⟨Z964,(R (R Z2167 u74 74) u122 122),(R u121 Z2937 121),Z4063⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1498 u89 89) u94 94),Z2374,Z3321⟩,⟨Z541,Z1737,Z2594,Z3823⟩,⟨Z769,(R u101 Z1938 101),(R u56 Z2765 56),Z3970⟩,⟨Z1041,Z2222,(R u121 Z3040 121),Z4082⟩⟩,⟨⟨(R u71 Z330 71),Z1563,Z2411,Z3412⟩,⟨(R Z620 u5 5),Z1817,Z2647,Z3909⟩,⟨Z800,(R u56 Z2025 56),(R u56 Z2811 56),Z3990⟩,⟨(R u7 Z1148 7),Z2276,(R u121 Z3142 121),Z4103⟩⟩⟩,⟨⟨⟨⟨Z35,Z4130,Z35,Z35⟩,(R u56 (R u22 Z1198 22) 56),Z2339,Z3225⟩,⟨(R u1 Z398 1),Z1608,Z2480,Z3613⟩,⟨Z682,(R u37 Z1879 37),(R u60 Z2667 60),Z3936⟩,⟨(R u90 (R u82 Z910 82) 90),Z2112,(R u57 Z2919 57),(R Z4049 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4153,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 Z1426 92),Z2359,Z3263⟩,⟨(R Z465 u26 26),(R u101 (R u65 Z1692 65) 101),Z2537,Z3689⟩,⟨(R u71 Z740 71),(R u37 Z1907 37),(R u101 Z2736 101),Z3954⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2188,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4067⟩⟩,⟨⟨(R u7 Z304 7),Z1504,Z2382,Z3328⟩,⟨Z551,Z1753,(R Z2616 u179 179),Z3866⟩,⟨Z774,Z1958,(R u56 (R u22 Z2769 22) 56),Z3974⟩,⟨Z1067,Z2254,(R u57 Z3110 57),Z4087⟩⟩,⟨⟨Z334,(R Z1578 u27 27),Z2424,Z3427⟩,⟨Z629,Z1831,Z2651,Z3914⟩,⟨(R u1 Z823 1),Z2029,Z2824,Z3994⟩,⟨(R u71 Z1171 71),(R u101 Z2304 101),(R u121 Z3150 121),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4114,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z1183 22),(R u101 Z2316 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z341 7),Z1586,Z2439,Z3472⟩,⟨(R Z647 u69 69),(R (R Z1844 u44 44) u164 164),(R u60 Z2656 60),Z3920⟩,⟨(R u82 (R u65 Z843 65) 82),(R u57 Z2067 57),(R Z2855 u120 120),(R Z4036 u27 27)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1230 u86 86) u120 120),Z2344,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u65 Z428 65),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2488,Z3641⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 Z1890 101),(R (R Z2699 u120 120) u124 124),(R Z3943 u27 27)⟩,⟨Z924,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2925 57),Z4054⟩⟩,⟨⟨⟨Z158,Z4167,Z158,Z158⟩,Z1447,Z2367,(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z514 u27 27),Z1723,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3746⟩,⟨(R u71 Z749 71),(R u37 Z1912 37),Z2753,(R Z3963 u27 27)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2209,(R u57 Z3010 57),Z4072⟩⟩,⟨⟨(R u7 Z316 7),Z1516,Z2389,Z3372⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1773,Z2639,Z3898⟩,⟨Z780,(R u101 (R u71 Z1988 71) 101),Z2796,Z3983⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u150 150),Z2264,(R u57 Z3118 57),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 Z1189 56),Z2325,Z3198⟩,⟨(R u71 Z362 71),Z1594,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3505⟩,⟨Z656,Z1866,(R u56 Z2660 56),Z3924⟩,⟨(R u65 Z856 65),(R u57 Z2080 57),(R u56 Z2866 56),(R Z4040 u27 27)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4142,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u92 Z1372 92),Z2348,Z3246⟩,⟨Z444,(R u92 Z1651 92),(R u57 Z2499 57),Z3651⟩,⟨(R u7 Z716 7),(R u101 Z1896 101),(R u37 Z2712 37),Z3947⟩,⟨Z952,Z2144,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4058⟩⟩,⟨⟨Z164,(R Z1473 u157 157),Z2371,Z3317⟩,⟨Z531,Z1732,(R u82 Z2580 82),Z3756⟩,⟨Z764,(R u101 Z1934 101),(R u22 Z2760 22),Z3967⟩,⟨(R u22 Z1028 22),Z2219,(R u121 Z3037 121),Z4078⟩⟩,⟨⟨(R u71 Z321 71),Z1556,Z2404,Z3386⟩,⟨Z605,Z1799,Z2644,(R Z3906 u27 27)⟩,⟨Z797,Z2011,(R u56 Z2807 56),Z3987⟩,⟨(R u7 Z1137 7),(R Z2273 u124 124),(R u121 Z3136 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u56 (R u22 Z1195 22) 56),Z2333,(R (R Z3209 u94 94) u122 122)⟩,⟨Z387,Z1603,Z2469,Z3609⟩,⟨Z667,(R u37 Z1874 37),(R u60 (R u56 Z2664 56) 60),Z3928⟩,⟨(R u90 (R u82 Z904 82) 90),(R u121 Z2102 121),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4044 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4148,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 (R u90 Z1421 90) 92),Z2355,Z3260⟩,⟨Z455,(R u37 (R u1 Z1672 1) 37),(R u121 Z2519 121),Z3666⟩,⟨(R u71 Z733 71),(R u101 (R Z1904 u69 69) 101),(R u101 Z2729 101),Z3951⟩,⟨Z966,(R (R Z2168 u74 74) u122 122),(R u121 Z2939 121),Z4064⟩⟩,⟨⟨Z288,(R Z1499 u89 89),Z2375,Z3322⟩,⟨Z545,Z1749,Z2606,Z3824⟩,⟨Z770,(R u101 Z1939 101),(R u56 (R u22 Z2766 22) 56),Z3971⟩,⟨(R Z1049 u5 5),Z2250,(R u121 Z3041 121),Z4083⟩⟩,⟨⟨(R u71 Z331 71),Z1568,Z2414,Z3413⟩,⟨(R Z621 u5 5),Z1818,(R u56 Z2648 56),Z3910⟩,⟨Z805,Z2026,(R u56 Z2813 56),Z3991⟩,⟨(R u7 Z1149 7),(R u37 Z2278 37),(R u121 Z3143 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4131,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1199,Z2340,Z3226⟩,⟨(R u1 Z401 1),Z1609,Z2482,Z3632⟩,⟨Z687,(R u37 Z1880 37),Z2676,Z3937⟩,⟨(R (R u82 Z913 82) u86 86),Z2117,(R u57 Z2921 57),Z4050⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4156,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 (R u90 Z1431 90) 92),Z2361,Z3293⟩,⟨Z493,(R u101 (R u65 Z1698 65) 101),Z2541,Z3690⟩,⟨(R u71 Z742 71),(R u37 Z1908 37),(R u101 Z2738 101),Z3955⟩,⟨(R (R Z993 u18 18) u148 148),(R (R Z2191 u44 44) u171 171),Z2999,Z4068⟩⟩,⟨⟨(R u7 Z305 7),(R u22 Z1509 22),Z2383,Z3351⟩,⟨Z557,Z1755,(R Z2618 u179 179),Z3868⟩,⟨Z775,(R u37 (R u7 Z1962 7) 37),(R u22 Z2771 22),Z3975⟩,⟨(R (R Z1072 u69 69) u86 86),Z2256,(R u57 Z3111 57),Z4088⟩⟩,⟨⟨(R u7 Z335 7),(R Z1579 u27 27),Z2427,Z3430⟩,⟨Z631,Z1837,(R u60 (R u56 Z2652 56) 60),Z3915⟩,⟨(R u1 Z825 1),(R u56 Z2030 56),Z2832,Z3997⟩,⟨(R u71 Z1172 71),(R u101 Z2307 101),Z3158,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4115,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u22 Z1184 22),(R u101 Z2317 101),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u7 Z342 7),Z1590,Z2444,Z3500⟩,⟨(R Z651 u69 69),Z1846,Z2657,Z3921⟩,⟨(R u82 (R u65 Z847 65) 82),(R u57 Z2070 57),(R Z2856 u120 120),(R Z4037 u27 27)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4139,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R (R Z1234 u86 86) u120 120),Z2345,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z431 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3644⟩,⟨(R u7 Z710 7),(R u101 Z1891 101),Z2700,Z3944⟩,⟨(R Z942 u27 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2926 57),Z4055⟩⟩,⟨⟨Z160,Z1448,Z2368,(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z519 u27 27),Z1726,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3752⟩,⟨Z758,(R u37 Z1913 37),(R u56 Z2754 56),Z3964⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2214,(R u57 Z3011 57),Z4073⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u22 Z1520 22),Z2392,Z3382⟩,⟨(R u92 Z582 92),Z1787,Z2641,Z3899⟩,⟨Z782,(R u101 (R u71 Z1997 71) 101),(R (R Z2802 u86 86) u120 120),Z3984⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u150 150),Z2267,(R u57 Z3123 57),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u56 Z1191 56),Z2329,(R Z3205 u122 122)⟩,⟨(R u71 Z365 71),Z1595,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3506⟩,⟨Z663,Z1867,(R u60 Z2661 60),Z3925⟩,⟨(R u90 (R u82 Z892 82) 90),(R u121 Z2093 121),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4041 u27 27)⟩⟩,⟨⟨⟨Z88,Z4145,Z88,Z88⟩,(R u92 Z1373 92),Z2349,Z3247⟩,⟨Z447,(R Z1656 u94 94),(R u57 Z2503 57),Z3661⟩,⟨(R u7 Z722 7),(R u101 Z1898 101),(R u37 Z2716 37),Z3948⟩,⟨Z958,(R Z2164 u122 122),(R u121 Z2935 121),Z4059⟩⟩,⟨⟨Z247,(R (R Z1495 u89 89) u94 94),Z2372,Z3318⟩,⟨Z535,Z1734,(R u82 Z2586 82),Z3757⟩,⟨Z765,(R u101 Z1936 101),(R u22 Z2762 22),Z3968⟩,⟨(R u22 Z1030 22),Z2220,(R u121 Z3038 121),Z4079⟩⟩,⟨⟨(R u71 Z327 71),Z1557,Z2406,Z3388⟩,⟨Z609,Z1813,Z2645,Z3907⟩,⟨Z798,Z2022,(R u56 Z2808 56),Z3988⟩,⟨(R u7 Z1145 7),(R Z2274 u124 124),(R u121 Z3137 121),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4128,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u22 Z1196 22),Z2335,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u1 Z389 1),Z1604,Z2471,Z3610⟩,⟨Z668,(R u37 Z1875 37),(R u60 (R u56 Z2665 56) 60),Z3930⟩,⟨(R u90 (R u82 Z905 82) 90),(R u121 Z2106 121),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4045 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4151,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 (R u90 Z1422 90) 92),Z2356,Z3261⟩,⟨Z458,(R u37 (R u1 Z1677 1) 37),(R u121 Z2525 121),Z3668⟩,⟨(R u71 Z736 71),Z1905,(R u101 Z2732 101),Z3952⟩,⟨Z970,(R (R Z2169 u74 74) u122 122),(R u121 Z2940 121),Z4065⟩⟩,⟨⟨Z291,(R u22 Z1502 22),Z2376,Z3324⟩,⟨Z546,Z1750,Z2607,Z3825⟩,⟨Z771,(R u101 Z1940 101),(R u56 Z2767 56),Z3972⟩,⟨Z1060,Z2251,Z3105,Z4085⟩⟩,⟨⟨(R u71 Z332 71),Z1569,Z2418,Z3424⟩,⟨Z626,Z1822,(R u60 Z2649 60),Z3912⟩,⟨Z809,(R u56 Z2027 56),(R u56 Z2815 56),Z3992⟩,⟨(R u71 Z1167 71),(R u37 Z2291 37),(R u121 Z3144 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4133,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u56 Z1200 56),Z2341,Z3231⟩,⟨(R u1 Z402 1),Z1614,Z2483,Z3633⟩,⟨(R (R Z699 u74 74) u94 94),(R u37 Z1885 37),Z2677,Z3938⟩,⟨Z917,Z2124,(R u57 Z2922 57),Z4051⟩⟩,⟨⟨⟨Z141,Z4157,Z141,Z141⟩,(R u92 (R u90 Z1432 90) 92),Z2362,Z3294⟩,⟨Z494,(R u101 (R u65 Z1703 65) 101),Z2547,Z3691⟩,⟨(R u71 Z745 71),(R u37 Z1909 37),(R u101 Z2742 101),Z3958⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z3000 57) 60),Z4069⟩⟩,⟨⟨(R u7 Z306 7),Z1510,Z2385,Z3352⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1758,(R Z2619 u179 179),Z3895⟩,⟨Z776,(R u37 (R u7 Z1971 7) 37),(R u22 Z2772 22),Z3978⟩,⟨(R (R Z1074 u69 69) u86 86),Z2258,(R u57 Z3112 57),Z4089⟩⟩,⟨⟨(R u7 Z338 7),Z1580,Z2430,Z3443⟩,⟨Z632,(R (R Z1839 u44 44) u164 164),(R u56 Z2653 56),Z3916⟩,⟨(R u1 Z830 1),(R u56 Z2031 56),Z2843,Z3998⟩,⟨(R u71 Z1174 71),(R u101 Z2310 101),Z3178,Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
