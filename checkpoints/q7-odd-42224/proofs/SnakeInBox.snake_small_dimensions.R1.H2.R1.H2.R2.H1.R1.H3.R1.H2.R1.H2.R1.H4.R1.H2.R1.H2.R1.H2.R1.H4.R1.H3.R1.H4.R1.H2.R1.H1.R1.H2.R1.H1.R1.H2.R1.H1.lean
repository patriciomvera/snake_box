import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1724139 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391493) (lf 8412670172895966150788) (lf 68726792478765)) (node (node (lf 1433745) (lf 116558702215196) (lf 1433745) (lf 1433745)) (lf 8560081976655523119240) (lf 53331750363153) (lf 2023657)) (node (node (lf 117110136283269) (lf 13087752250) (lf 117110136283269) (lf 117110136283269)) (lf 11879702701) (lf 16846135515) (lf 3408153)) (node (node (lf 121506840682651) (lf 1032288) (lf 121506840682651) (lf 121506840682651)) (lf 12416622745) (lf 13134568224772871192612) (lf 3342667))) (node (node (node (lf 4630683653) (lf 12483354682) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 99135754527527676485877768) (lf 69826438291503)) (node (node (lf 10805715085) (lf 116559507521576) (lf 10805715085) (lf 10805715085)) (lf 1053937981860438178) (lf 14698569875) (lf 8523833451)) (node (node (lf 100615985488019) (lf 786496) (lf 100615985488019) (lf 100615985488019)) (lf 12282405043) (lf 68725718556749) (lf 3375401)) (node (lf 6375596059) (lf 9224227824150619963546) (lf 108203214782563847118798886) (lf 3277149))) (node (node (node (lf 1368199) (lf 1106044) (lf 1368199) (lf 1368199)) (lf 30239321546787) (lf 1925315) (lf 1007735)) (node (node (lf 7748434236364146507923) (lf 126455380754476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739125925) (lf 972894631594852500) (lf 3162371)) (node (node (lf 119307280507017) (lf 1015875) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447589) (lf 14966964382) (lf 3506485)) (node (lf 35736342732817) (lf 21475368992) (lf 15638257893) (lf 3424615))) (node (node (node (lf 92919001391241) (lf 10201333784) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707295297670) (lf 15906611405) (lf 2056403)) (node (node (lf 83418980732527781374738436) (lf 12080627764) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 5973286937) (lf 3178765)) (node (node (lf 50029859659795) (lf 15301640271) (lf 50029859659795) (lf 50029859659795)) (lf 105015642841255) (lf 6913024035) (lf 3506497)) (node (lf 2885984291) (lf 55530236715013) (lf 1908905) (lf 3506547)))) (node (node (node (node (lf 1597573) (lf 10200743943) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 927851487757353094) (lf 68726792233005)) (node (node (lf 1433759) (lf 10469998620) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 14027432081) (lf 16577798329)) (node (node (lf 30238247673875) (lf 116560715481146) (lf 30238247673875) (lf 30238247673875)) (lf 11879686289) (lf 1810525) (lf 3522841)) (node (node (lf 121508719730829) (lf 15436054630) (lf 121508719730829) (lf 121508719730829)) (lf 1414197357163462698) (lf 128108474179749) (lf 3375445))) (node (node (node (lf 11074084997) (lf 13422362631) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 7969930299079227113608) (lf 16040911023)) (node (node (lf 11879587985) (lf 11275305000) (lf 11879587985) (lf 11879587985)) (lf 26941055131685) (lf 12544200349672429731908) (lf 16846119099)) (node (node (lf 1253401) (lf 1032256) (lf 1253401) (lf 1253401)) (lf 12550856883) (lf 121510733455517) (lf 3522857)) (node (lf 12819112095) (lf 103916399665309) (lf 131407143526599) (lf 3440993))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 5436448837) (lf 1007715)) (node (node (lf 46731190509587) (lf 102266661453876) (lf 46731190509587) (lf 46731190509587)) (lf 8707655931444491223180) (lf 6375923735) (lf 3227907)) (node (node (lf 101715631349897) (lf 13422420040) (lf 101715631349897) (lf 101715631349897)) (lf 846777897163571364) (lf 53332555800609) (lf 3424567)) (node (lf 53328528744465) (lf 565315) (lf 15638257865) (lf 3178861))) (node (node (node (lf 7379382255801213173892) (lf 10201579544) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663433) (lf 663631) (lf 1728691)) (node (node (lf 99516339626131) (lf 13087719478) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 14564368585) (lf 3260687)) (node (node (lf 102815008792731) (lf 1015887) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651925142) (lf 15772475619) (lf 3211591)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 7315742819) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 11274616839) (lf 1597587) (lf 1597587)) (lf 88255274378863047984037892) (lf 57729259987013) (lf 130307900350637)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 696403) (lf 1777849)) (node (node (lf 3691192343) (lf 12483264570) (lf 3691192343) (lf 3691192343)) (lf 3691421747) (lf 68725718605909) (lf 3326235)) (node (lf 8117414157133615939724) (lf 105016045559979) (lf 1044961022799544484) (lf 3490133))) (node (node (node (lf 13221798021) (lf 14227767303) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 876635) (lf 1958065)) (node (node (lf 1204243) (lf 102266124582956) (lf 1204243) (lf 1204243)) (lf 59926672416781) (lf 12544200349672429617172) (lf 208915598884956)) (node (node (lf 10330320810210796666888) (lf 1695939) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824083) (lf 6510338139) (lf 3522861)) (node (lf 14966579351) (lf 103916332482716) (lf 9076843046387410583718) (lf 3375461))) (node (node (node (lf 40134926016521) (lf 102264782405656) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707747) (lf 7315497029) (lf 811059)) (node (node (lf 46731190542357) (lf 109963242962996) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 12618104419557378146326) (lf 3326211)) (node (node (lf 7969714099905612644488) (lf 125357748158536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 12986944728738600452128) (lf 3359035)) (node (lf 88521357631641) (lf 1614019) (lf 128108608430249) (lf 3285391))) (node (node (node (lf 24740957888517) (lf 100066027552796) (lf 24740957888517) (lf 24740957888517)) (lf 10920940888539839889416) (lf 1712335) (lf 1040503)) (node (node (lf 99516339658901) (lf 116560447045686) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622125) (lf 119311240331416) (lf 3490067)) (node (node (lf 120409073885339) (lf 14227865684) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 1876069) (lf 3457353)) (node (lf 8338730055520019054755) (lf 125908377215173) (lf 7181459499) (lf 3416479)))) (node (node (node (node (lf 1409359877) (lf 12080701492) (lf 1409359877) (lf 1409359877)) (lf 99517413499043) (lf 44535120437257) (lf 130307497500845)) (node (node (lf 3288604689) (lf 13087604776) (lf 3288604689) (lf 3288604689)) (lf 102815948431523) (lf 679955) (lf 8523849851)) (node (node (lf 84022336846697872777953286) (lf 13422362688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 53332555767837) (lf 3178785)) (node (lf 2214846491) (lf 138001260044443) (lf 61029808365639) (lf 3424599))) (node (node (node (lf 319495) (lf 15301640199) (lf 319495) (lf 319495)) (lf 8412526037914533249156) (lf 1925325) (lf 1908945)) (node (node (lf 82814444134824463330082835) (lf 13892943916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390292645) (lf 121510599237781) (lf 1720444884832141422)) (node (node (lf 10330573015638421454856) (lf 1597536) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1387137825643986964) (lf 69825498701855) (lf 3375413)) (node (lf 53328528793625) (lf 105015844126878) (lf 57731273498665) (lf 3506533))) (node (node (node (lf 92918464454789) (lf 109961363914776) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298467) (lf 14832771277) (lf 2023651)) (node (node (lf 29139004465157) (lf 12080382004) (lf 29139004465157) (lf 29139004465157)) (lf 7449468971) (lf 5973385289) (lf 3514795)) (node (node (lf 7969822190145161560200) (lf 14227767375) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396180759362289686) (lf 6913040483) (lf 3375425)) (node (lf 88521290481808) (lf 1613893) (lf 15638241481) (lf 3359091))) (node (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (lf 101716168335497) (lf 1712209) (lf 974903)) (node (node (lf 117110136316053) (lf 12214829110) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605713) (lf 6241869851) (lf 3227927)) (node (node (lf 1286173) (lf 14228111444) (lf 1286173) (lf 1286173)) (lf 12416639145) (lf 59930162274341) (lf 3195211)) (node (lf 55528088969251) (lf 117111747289221) (lf 9224444023324234498218) (lf 3539325))))) (node (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (lf 55528357437477) (lf 1630279) (lf 68726792429645)) (node (node (lf 1695889) (lf 10469769244) (lf 1695889) (lf 1695889)) (lf 8560118005452542083208) (lf 12396576851988690042896) (lf 2023641)) (node (node (lf 6641530511650192507012) (lf 109963645616186) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702697) (lf 14832853147) (lf 3424537)) (node (node (lf 103914654638229) (lf 126459138850916) (lf 103914654638229) (lf 103914654638229)) (lf 12416524441) (lf 13134568226422339960868) (lf 3178833))) (node (node (node (lf 4630814725) (lf 524295) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 119310502125765) (lf 13503516619794991923246)) (node (node (lf 10805715081) (lf 11275075624) (lf 10805715081) (lf 10805715081)) (lf 1053944578930204834) (lf 981901281160872082) (lf 8523833435)) (node (node (lf 711652314142883974) (lf 15301640256) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550840499) (lf 68725718556701) (lf 3408169)) (node (lf 6375596055) (lf 9224218816401005428890) (lf 108203214755541699262988326) (lf 3318163))) (node (node (node (lf 1630343) (lf 1032199) (lf 1630343) (lf 1630343)) (lf 56627600613411) (lf 1925339) (lf 974947)) (node (node (lf 1220629) (lf 11543740460) (lf 1220629) (lf 1220629)) (lf 130303739076749) (lf 990909030104334484) (lf 3187075)) (node (node (lf 88520954912905) (lf 1597564) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447573) (lf 53332690051153) (lf 3522869)) (node (lf 53328528777233) (lf 175926222913568) (lf 128108608659657) (lf 3457383))) (node (node (node (lf 110512261177481) (lf 125354526933016) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 14832738445) (lf 2056371)) (node (node (lf 86321931657363) (lf 102266795671606) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 53332287332425) (lf 3162383)) (node (node (lf 10404368998033204142098) (lf 15302516836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 15504023779) (lf 3522881)) (node (lf 6644129827) (lf 55531042086981) (lf 15638012073) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 10201653272) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 1035941177349128326) (lf 13429720636300764741676)) (node (node (lf 1695903) (lf 10470015004) (lf 1695903) (lf 1695903)) (lf 32438747504683) (lf 14027399313) (lf 16577667257)) (node (node (lf 1677910035) (lf 12483035194) (lf 1677910035) (lf 1677910035)) (lf 11879653521) (lf 53332555817045) (lf 3195163)) (node (node (lf 6936696433977169445004) (lf 15436071014) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1414197357163462682) (lf 130307497435301) (lf 3391829))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 8560262138234951729288) (lf 1076488969238724782)) (node (node (lf 14027071633) (lf 11275321384) (lf 14027071633) (lf 14027071633)) (lf 59926672416811) (lf 12544200349672429731860) (lf 138004414546106)) (node (node (lf 18143619768341) (lf 13422362691) (lf 18143619768341) (lf 18143619768341)) (lf 12282388643) (lf 121510330736797) (lf 3195179)) (node (lf 10671579287) (lf 103916399599773) (lf 9076870068535266394310) (lf 3490145))) (node (node (node (lf 40134925950981) (lf 94568200896536) (lf 40134925950981) (lf 40134925950981)) (lf 56628540137507) (lf 6241787981) (lf 1007699)) (node (node (lf 46732801122323) (lf 12080119860) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486540) (lf 7986733079) (lf 3252619)) (node (node (lf 119307817394313) (lf 13893173320) (lf 119307817394313) (lf 119307817394313)) (lf 846777897163571348) (lf 53332555735073) (lf 3473719)) (node (lf 53330676293657) (lf 581699) (lf 15638257833) (lf 3309933))) (node (node (node (lf 7379454313395251101828) (lf 92369446043676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920688686960707141640) (lf 647239) (lf 1126035161941164210)) (node (node (lf 117108525670547) (lf 109963377180726) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 119311307448473) (lf 3293455)) (node (node (lf 120407194837147) (lf 1695868) (lf 120407194837147) (lf 120407194837147)) (lf 9076626847213796245654) (lf 15504007331) (lf 3375433)) (node (lf 15235063971) (lf 97926681079912863791333380) (lf 7315742763) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 11275395112) (lf 1597603) (lf 1597603)) (lf 95119098552483) (lf 57729796874311) (lf 15906676941)) (node (node (lf 5435957261) (lf 102265856147496) (lf 5435957261) (lf 5435957261)) (lf 10994736881380318609451) (lf 6107603027) (lf 15638143161)) (node (node (lf 2080563219) (lf 12483280954) (lf 2080563219) (lf 2080563219)) (lf 3959857203) (lf 68725718605853) (lf 3391773)) (node (lf 8117414155484147122316) (lf 138001528627387) (lf 1062975421309026468) (lf 3539285))) (node (node (node (lf 7231862348606289805445) (lf 14228185172) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 1941737)) (node (node (lf 1543675923) (lf 11543248940) (lf 1543675923) (lf 1543675923)) (lf 11068532859376786292772) (lf 119311307530437) (lf 1711436586065690716)) (node (node (lf 84628054144109948558278664) (lf 14227767363) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1482805) (lf 69825498701915) (lf 3211569)) (node (lf 1318945) (lf 103915929829532) (lf 9076870068535266164902) (lf 3391845))) (node (node (node (lf 40134926082057) (lf 10201071640) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774371) (lf 7315628109) (lf 679987)) (node (node (lf 29138736029701) (lf 12080242740) (lf 29138736029701) (lf 29138736029701)) (lf 3288719403) (lf 12618104422856315682838) (lf 3350935)) (node (node (lf 7969822190145161576596) (lf 126457259802696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1499191) (lf 12986944728738332016672) (lf 3391803)) (node (lf 88521223381137) (lf 1630403) (lf 1908965) (lf 3309935))) (node (node (node (lf 9887797112474236461060) (lf 102265050841116) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940892388331929608) (lf 1695943) (lf 8523800631)) (node (node (lf 117108525703317) (lf 12214599734) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 1794139) (lf 3178773)) (node (node (lf 120409073868947) (lf 125358553464916) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 59930430971973) (lf 3490121)) (node (lf 1351717) (lf 117111478853765) (lf 16040960235) (lf 3441021)))) (node (node (node (node (lf 2483101701) (lf 12214255623) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 99135754527527676485877828) (lf 1957999)) (node (node (lf 5436219409) (lf 109962437656616) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 6107586579) (lf 8389615723)) (node (node (lf 87421443301523) (lf 647232) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 68725987057741) (lf 3457315)) (node (lf 2214846487) (lf 7010609527555859234970) (lf 61029808365607) (lf 3473751))) (node (node (node (lf 581639) (lf 15435874311) (lf 581639) (lf 581639)) (lf 8412526040113556504708) (lf 1794255) (lf 1908913)) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (lf 103915728511147) (lf 119311307415701) (lf 1720444884832141406)) (node (node (lf 10330573015638421438472) (lf 15301640259) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1387137825643986964) (lf 8523604059) (lf 3391797)) (node (lf 53330676293663) (lf 105015575691422) (lf 57731273269289) (lf 3539301))) (node (node (node (lf 92919001325701) (lf 10201194520) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 14832738501) (lf 2023635)) (node (node (lf 46731190509573) (lf 125356405981236) (lf 46731190509573) (lf 46731190509573)) (lf 7449468967) (lf 5973385241) (lf 3547567)) (node (node (lf 1269787) (lf 14228774996) (lf 1269787) (lf 1269787)) (lf 11437512780695877238806) (lf 7181475939) (lf 3408193)) (node (lf 88521156264080) (lf 46734412161093) (lf 15638241449) (lf 3391859))) (node (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 128104447402121) (lf 53331750395977) (lf 2023655)) (node (node (lf 99516339626117) (lf 12214845494) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 6376087635) (lf 3277079)) (node (node (lf 10478164982626875818004) (lf 15301640288) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12416639129) (lf 13134568226422340206660) (lf 3244363)) (node (lf 29140078338083) (lf 125908377182341) (lf 1941613) (lf 3359103))))) (node (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 6912811079) (lf 68726792429613)) (node (node (lf 1302663) (lf 125354795368476) (lf 1302663) (lf 1302663)) (lf 8560118009301034123400) (lf 12396644407632502292496) (lf 2023609)) (node (node (lf 1237015) (lf 12482895930) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 16846119067) (lf 3473689)) (node (node (lf 121506840682637) (lf 15301836900) (lf 121506840682637) (lf 121506840682637)) (lf 833265998702641304) (lf 130307497681061) (lf 3211601))) (node (node (node (lf 9463472261) (lf 1105984) (lf 9463472261) (lf 9463472261)) (lf 99517145063557) (lf 119310502125705) (lf 13503584176538449985582)) (node (node (lf 11879456905) (lf 125355600674856) (lf 11879456905) (lf 11879456905)) (lf 1053944579064422562) (lf 1744981) (lf 8523833403)) (node (node (lf 819742003801809030) (lf 15435874368) (lf 819742003801809030) (lf 819742003801809030)) (lf 12148170915) (lf 68725718491165) (lf 3424553)) (node (lf 10805829787) (lf 9224227823600260169882) (lf 108203214782563847118569510) (lf 3375457))) (node (node (node (lf 1122313) (lf 1106046) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 1053962173398220994) (lf 974931)) (node (node (lf 29138736029715) (lf 11543756844) (lf 29138736029715) (lf 29138736029715)) (lf 6936768500368374268044) (lf 990910679573102740) (lf 3195139)) (node (node (lf 101715094446217) (lf 1032259) (lf 101715094446217) (lf 101715094446217)) (lf 101716973625493) (lf 53332690051105) (lf 3359031)) (node (lf 53330676293661) (lf 175926222913568) (lf 128108608659625) (lf 3506535))) (node (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663461) (lf 8707854109071898083468) (lf 1859795)) (node (node (lf 99516071190675) (lf 12214337590) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 53332287332377) (lf 3211535)) (node (node (lf 10404369013426501148690) (lf 15435874383) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7010591510958326464662) (lf 15772459235) (lf 3547567)) (node (lf 87650737709102135901454371) (lf 46734412128261) (lf 1925227) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 10469212167) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 1646665) (lf 15906726117)) (node (node (lf 1695919) (lf 94569274638376) (lf 1695919) (lf 1695919)) (lf 32438613270563) (lf 941365585509941392) (lf 1908953)) (node (node (lf 30238650343447) (lf 125356808634426) (lf 30238650343447) (lf 30238650343447)) (lf 797232803100295312) (lf 68725987057755) (lf 3244315)) (node (node (lf 8117288054694580748428) (lf 1032316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1414197357163397146) (lf 1062977070778040516) (lf 3424597))) (node (node (node (lf 11074183301) (lf 1695751) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 8560262142083443769480) (lf 1958125)) (node (node (lf 14027202705) (lf 98967589650476) (lf 14027202705) (lf 14027202705)) (lf 59926403964965) (lf 12544182333624451366932) (lf 1711436586065690716)) (node (node (lf 13745439023113) (lf 13423370312) (lf 13745439023113) (lf 13745439023113)) (lf 12282388627) (lf 121510666338508) (lf 3309867)) (node (lf 12819095707) (lf 103915996946589) (lf 9076870068535266394278) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 98966247473176) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 7315529805) (lf 1007667)) (node (node (lf 15944596496389) (lf 12080144436) (lf 15944596496389) (lf 15944596496389)) (lf 8707709974640019669132) (lf 12618104422856315781190) (lf 3285391)) (node (node (lf 119309428072601) (lf 116561655005256) (lf 119309428072601) (lf 119309428072601)) (lf 828761849185206420) (lf 12986944728738600517712) (lf 3506487)) (node (lf 53330676293649) (lf 680003) (lf 15638257865) (lf 3211631))) (node (node (node (lf 7379454317793767399558) (lf 94568469331996) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 10920940892388331929636) (lf 778319) (lf 2023543)) (node (node (lf 117110136283283) (lf 12214460470) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 14564368537) (lf 3326223)) (node (node (lf 102814874558611) (lf 1032271) (lf 102814874558611) (lf 102814874558611)) (lf 9076653869361651826838) (lf 15772442787) (lf 3408201)) (node (lf 11476983971) (lf 117111747322053) (lf 7449960547) (lf 3375485)))) (node (node (node (node (lf 873787397950718084) (lf 11543830572) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063587) (lf 44535120453641) (lf 15906676909)) (node (node (lf 2214731785) (lf 11274813480) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 5704933395) (lf 135255501242552)) (node (node (lf 3691175955) (lf 548928) (lf 3691175955) (lf 3691175955)) (lf 3557187619) (lf 53332555767885) (lf 3490077)) (node (lf 8117414157133615890572) (lf 105015911211163) (lf 1062977070777794724) (lf 3359063))) (node (node (node (lf 73735) (lf 786439) (lf 73735) (lf 73735)) (lf 8412526040113757855906) (lf 1695949) (lf 1941713)) (node (node (lf 1812111379) (lf 13087637548) (lf 1812111379) (lf 1812111379)) (lf 11068532857727317475340) (lf 121510330785989) (lf 208915598770268)) (node (node (lf 10330573015638421454868) (lf 14228676692) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 169328347856932) (lf 8523620447) (lf 3244337)) (node (lf 35736342749213) (lf 105015911309487) (lf 1908841) (lf 3424613))) (node (node (node (lf 79791760605864921497911300) (lf 10201096216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 100617059377319) (lf 7315496973) (lf 13651140118577370775602)) (node (node (lf 46730922074117) (lf 13893009460) (lf 46730922074117) (lf 46730922074117)) (lf 3288719399) (lf 1777753) (lf 3449251)) (node (node (lf 7969822186296669536392) (lf 13422788680) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146124410372118) (lf 12986944727638820388896) (lf 3522875)) (node (lf 88521290514584) (lf 1728707) (lf 15638241481) (lf 3342703))) (node (node (node (lf 95117487743109) (lf 10469507100) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331913224) (lf 1827023) (lf 974951)) (node (node (lf 99516071190661) (lf 125356540198966) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605737) (lf 6376104027) (lf 3227925)) (node (node (lf 981871590655615122) (lf 126458065109076) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639157) (lf 59930430971941) (lf 3539273)) (node (lf 24741763391523) (lf 125907571875973) (lf 15772442795) (lf 3473789)))) (node (node (node (node (lf 4630585349) (lf 12214919222) (lf 4630585349) (lf 4630585349)) (lf 125906229436579) (lf 99135164195684672269221896) (lf 69826438324327)) (node (node (lf 82209907429036952849055752) (lf 11274936360) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167038635) (lf 14698586323) (lf 8389615707)) (node (node (lf 100615582834835) (lf 1695808) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 53332555702301) (lf 3178789)) (node (lf 6375612447) (lf 9224227824150620029098) (lf 61029808136231) (lf 3490135))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (lf 8412526040113757855876) (lf 1925327) (lf 1712305)) (node (node (lf 10403111059) (lf 11543511084) (lf 10403111059) (lf 10403111059)) (lf 103915460059301) (lf 990910679573217476) (lf 1720444884832075870)) (node (node (lf 119307280507029) (lf 15435874371) (lf 119307280507029) (lf 119307280507029)) (lf 169328347742228) (lf 6376087583) (lf 3424565)) (node (lf 35736342732825) (lf 175926222913568) (lf 57731139051561) (lf 3359079))) (node (node (node (lf 110511187370117) (lf 13892780056) (lf 110511187370117) (lf 110511187370117)) (lf 6715398561535624495238) (lf 15906480325) (lf 2023603)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 6510288969) (lf 3383707)) (node (node (lf 32437673631771) (lf 786511) (lf 32437673631771) (lf 32437673631771)) (lf 1396180759362191382) (lf 6778806307) (lf 3440961)) (node (lf 1335331) (lf 55530505183301) (lf 128108474212521) (lf 3424627))) (node (node (node (lf 9961593105864873607174) (lf 10469629980) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318121808009) (lf 44535388905489) (lf 2023607)) (node (node (lf 117108525670533) (lf 12482773050) (lf 117108525670533) (lf 117108525670533)) (lf 11215841098488869093392) (lf 6376087579) (lf 3326231)) (node (node (lf 10478164982626875817996) (lf 15435874400) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 101716973658265) (lf 13134568226422340206628) (lf 3260747)) (node (lf 55528894275619) (lf 7822338331541218279556) (lf 68726792478821) (lf 3383707))))) (node (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (lf 55528894308389) (lf 98531217785703672605851654) (lf 59930162339885)) (node (node (lf 1433735) (lf 126454307012636) (lf 1433735) (lf 1433735)) (lf 8560118009301034107016) (lf 14027432137) (lf 16577798361)) (node (node (lf 17044108140563) (lf 13893058618) (lf 17044108140563) (lf 17044108140563)) (lf 11879686313) (lf 9224371956933029675162) (lf 3490073)) (node (node (lf 121508719763613) (lf 15301853284) (lf 121508719763613) (lf 121508719763613)) (lf 1531963) (lf 125909316706469) (lf 3244369))) (node (node (node (lf 10000343173) (lf 1597575) (lf 10000343173) (lf 10000343173)) (lf 125906229469349) (lf 8560262142083443769540) (lf 16040943847)) (node (node (lf 14026940553) (lf 126455112319016) (lf 14026940553) (lf 14026940553)) (lf 1417261) (lf 46734814781461) (lf 16846250171)) (node (node (lf 819742003734659206) (lf 1015872) (lf 819742003734659206) (lf 819742003734659206)) (lf 12148170899) (lf 105180088500219139439820828) (lf 3457321)) (node (lf 10805829783) (lf 103916399665325) (lf 108203214782563297027211302) (lf 3408225))) (node (node (node (lf 22541666164741) (lf 85772107743256) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 1679437) (lf 974899)) (node (node (lf 29139004465171) (lf 100067638165556) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488486564) (lf 6376022039) (lf 3219847)) (node (node (lf 119307280490633) (lf 1597566) (lf 119307280490633) (lf 119307280490633)) (lf 103915996881045) (lf 53332690018337) (lf 3408183)) (node (lf 35736342700049) (lf 175926222913568) (lf 1908967) (lf 3539303))) (node (node (node (lf 6198790635083801870468) (lf 10201563160) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 22542605918217) (lf 1695823) (lf 1859763)) (node (node (lf 117108257235091) (lf 12214362166) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 53332287234073) (lf 3244303)) (node (node (lf 87421711769747) (lf 15436734566) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925158) (lf 15369789603) (lf 3178821)) (node (lf 11208532131) (lf 55531042021381) (lf 7449976939) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 10470088732) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 44535120453701) (lf 15906726061)) (node (node (lf 927837191354318982) (lf 98967321215016) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831861283) (lf 1728595) (lf 1908921)) (node (node (lf 2080579607) (lf 126456320278586) (lf 2080579607) (lf 2080579607)) (lf 1466419) (lf 53332555816989) (lf 3277083)) (node (lf 8117414157133615939732) (lf 11585104749883086422042) (lf 1062977070778040484) (lf 3473749))) (node (node (node (lf 13221666949) (lf 1695879) (lf 13221666949) (lf 13221666949)) (lf 125905692565637) (lf 8560262142083443753096) (lf 1958097)) (node (node (lf 7674638256168252833928) (lf 100067101294636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926672416805) (lf 12544200348022960848916) (lf 208915598884972)) (node (node (lf 18143619751945) (lf 1695811) (lf 18143619751945) (lf 18143619751945)) (lf 12550824099) (lf 121510666272924) (lf 3391789)) (node (lf 12819095703) (lf 103916332548268) (lf 8781695141208057757862) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 100065759117336) (lf 40133852274697) (lf 40133852274697)) (lf 88859811120685952352403462) (lf 5436448781) (lf 811091)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488437388) (lf 12618104422856315781142) (lf 3293443)) (node (node (lf 6789122479188201341064) (lf 13422559304) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 12986944728738600517664) (lf 3522871)) (node (lf 87046200935750735069642768) (lf 811075) (lf 15638257833) (lf 3244399))) (node (node (node (lf 24740957921293) (lf 98966515908636) (lf 24740957921293) (lf 24740957921293)) (lf 89464347790445215167578120) (lf 909391) (lf 8523800679)) (node (node (lf 86321931657349) (lf 13893025846) (lf 86321931657349) (lf 86321931657349)) (lf 26941189365801) (lf 14564270233) (lf 3490065)) (node (node (lf 120407060603027) (lf 1695870) (lf 120407060603027) (lf 120407060603027)) (lf 9076653868811560468630) (lf 8634112179769926238370) (lf 3424585)) (node (lf 15235113123) (lf 125907840344261) (lf 7449960491) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 12080021511) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 57729796874309) (lf 15906480301)) (node (node (lf 5435957257) (lf 11274838056) (lf 5435957257) (lf 5435957257)) (lf 129204361732267) (lf 745555) (lf 2056315)) (node (node (lf 3691241495) (lf 1597504) (lf 3691241495) (lf 3691241495)) (lf 3557187603) (lf 68725987057749) (lf 3522845)) (node (lf 1302559) (lf 138001528610971) (lf 1892455) (lf 3408215))) (node (node (node (lf 188423) (lf 1106016) (lf 188423) (lf 188423)) (lf 8412490009117514285188) (lf 1679555) (lf 1941681)) (node (node (lf 1812127763) (lf 109962706092076) (lf 1812127763) (lf 1812127763)) (lf 11068532859376786243596) (lf 121510599237829) (lf 14093884496544902529118)) (node (node (lf 10330573011789929414664) (lf 786499) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 169328347856916) (lf 6510338079) (lf 3309873)) (node (lf 35736342749209) (lf 105015911309471) (lf 57731273498697) (lf 3457381))) (node (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 14027432133) (lf 2056439)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 6510288981) (lf 3482023)) (node (node (lf 7969822190145161576584) (lf 13422805064) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396180759362289702) (lf 1859683) (lf 3350935)) (node (lf 88521290514576) (lf 1859779) (lf 15638241449) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 10469531676) (lf 95118293082253) (lf 95118293082253)) (lf 92919941079177) (lf 1958095) (lf 7986798647)) (node (node (lf 117108257235077) (lf 126456051843126) (lf 117108257235077) (lf 117108257235077)) (lf 26941055115281) (lf 6241869907) (lf 3211543)) (node (node (lf 981886983952621714) (lf 14228095060) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107875993) (lf 57731139018789) (lf 3162443)) (node (lf 29139809902627) (lf 125908377247941) (lf 16846250155) (lf 3506557)))) (node (node (node (node (lf 2483200005) (lf 12482723847) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 99135754527523827993837576) (lf 69826438324271)) (node (node (lf 9731940489) (lf 13892911144) (lf 9731940489) (lf 9731940489)) (lf 129205167022243) (lf 14295916691) (lf 8389615675)) (node (node (lf 100615985504407) (lf 14227767360) (lf 100615985504407) (lf 100615985504407)) (lf 3959840803) (lf 68725987057693) (lf 3309863)) (node (lf 2080595991) (lf 9224227824150620029082) (lf 108203214782563847118798918) (lf 3539287))) (node (node (node (lf 1237127) (lf 1015815) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 1794243) (lf 1071986469257216176)) (node (node (lf 14161207443) (lf 125355869110316) (lf 14161207443) (lf 14161207443)) (lf 95119232770189) (lf 990910679573217428) (lf 1720444884563640414)) (node (node (lf 119307817394327) (lf 15436636262) (lf 119307817394327) (lf 119307817394327)) (lf 99517816152213) (lf 8523603999) (lf 3473717)) (node (lf 53328528777241) (lf 21475369008) (lf 15638257893) (lf 3408231))) (node (node (node (lf 110512261111941) (lf 116558433779736) (lf 110512261111941) (lf 110512261111941)) (lf 8486285992611741450374) (lf 13758931085) (lf 2056419)) (node (node (lf 46732801122309) (lf 12080611380) (lf 46732801122309) (lf 46732801122309)) (lf 11879702695) (lf 6510288921) (lf 3178761)) (node (node (lf 32437539397651) (lf 1695840) (lf 32437539397651) (lf 32437539397651)) (lf 105015777091735) (lf 7181492323) (lf 3473729)) (node (lf 2617548835) (lf 55531042054213) (lf 1908937) (lf 3473779))) (node (node (node (lf 1302673) (lf 13892812828) (lf 1302673) (lf 1302673)) (lf 8560118009301034123428) (lf 53331750395921) (lf 16577781943)) (node (node (lf 117110136348821) (lf 12482797626) (lf 117110136348821) (lf 117110136348821)) (lf 97318524526761) (lf 14832853203) (lf 3375385)) (node (node (lf 10478164982626875768844) (lf 1015904) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12416622761) (lf 13134550210374361710628) (lf 3293515)) (node (lf 29140078370853) (lf 8412634141899923931268) (lf 59930565189677) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p1724139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd62534c4050b451ede53487b69687296438347038fce1c0a384c2cf11891b6e36d87088dcb1b9403e4b4193e204ea59fc0ff06952cf607984ed097d2cee3ac86dd8dba19e408889a0966f2cdc47d4b3980f60b3236bc6d70e4d1b5636a872515d92cde4c589bb863226ea59ac76307852cce12b8366936b198c32b800f017626d41b582e706d12cc61f785d90b192cbe0af8274965b1f9c3924b2b845a0d3a594c5bf0b1d057e0af87248ef71dec2194b27837a0f023d9c78b0f662c52592c7270fae1c12591c7d90f152c865278722963f15642bd4b1d8ba6261a58dc4ef0d292c6627281cb02692c5e2ef8956962b15fc32784ac962717844554b1189c60f7c25847a184a20d9a3bec7a10d9b10cc366877c961f01ec1674b0d848a0d5a585c7ad0e0d2c261b58105160f04d4582c3bd1607057c3814b018626278a57ecadd04522bf257fc32106d52bf6141858f0b22117401583fc95f719dc124835695f31a7c35789c3077d2bde01b803906b52bd633886990a6a145c579c6bb15e32a6c3584aef8afa19243574aed8b7209241364aeb849216ec1384ae98396288c3574ae781ae0cf211ec7fd0f2908d611a800704792b962ed8ae384520a0a570c0a9011d1bce00080e10d821fa43794adf8ac60fc42e1859095bb08a41fd859095b7189c2b485aa95b3039c25f4ad783660f023fdc7fb0ffa1ce256ac9b70fd92b4e181808e8eef01741f9842a8d871b0c3bb843295a30c4c19a4acf86b20d5c08a824d04961b2a566c7eb0d89174620585d108112b2e34c86ae95930c4c19d89cf0d5d076e3f387f283ab075403f81da958f124426746bf883e025c20d46bd8d7e190435e4ac58d4a0e22561c6470c9a1aea560c6490c9a2afe2bf89b106691b6628b86d8957b195c34a46d98db20cec32686530d6212bc53ac7f30f1b1f9c3c646d98e7a1d0436a86d90fe61e4453a4abb834e075a55cc67306b12ade32686b0956b2aac0478169076e0e7a555c29515552ace1f8858c956305b451c4aaf8ace163a556c77908652aae1da839c8e2b1b6438a4aa9844e0d324ffc32b13fd2a9e14c83a294d70ca40b483b714d52a9629a86ba95170e7c1d181a915150bfe17f808e954719f41b44aa184aa0ed41b24a9f8cca12fa54ec37f06960d24074899c953728243f64a99850a079c1434a9589da2a5254bc9ed09592a560798154952719f434a4a9185320b1a547c30704460a1a546c331065e0052545c2e5011d2a2610b8282950f28f41e34a858ac61632389c7f10e252a0e1e38a81947a0cf253fc21f14fb0c1c1434a7b84ae0a0a53cc6990c0a1aba53bc69f0d6126f64de857e94eb12bc539c64b0d6129c633d840a94df1a5431e867b085e10b41e8840a94db19642c74a6b86d2195c1cf4a698fae1fd2533c3f10b212996128832b06d5298e1e883d3085529864d8857e94bf1edc3eb878e94bb19741b64a5b84a20cac1b24a598f5a1fda52bc2e114ab06a40474a538dae1cfa528c47108e610b238bc6db0e2d293e3f887b2949b0a1c14281e70475292e10a834894930c941a44457885a10ac22b8400948f1b543d44a3b8cca159c51d84c08e171fac3854a4581da28e2521c32701ca0d2a50aca150f15290618388b2947f176434a4a3d933e1d6a395c7eb0e5524d649a80149477039c00a4a39893e03023dac7e70f6924064808821002928de4f983c2946b28243d24a338cce1642518c9b70e4128be2b38590945b04d43a287fd0dfd28ae03e84330dca1fac3bc4a2986ce0dac0d78122944f0f642604a258cca12cc2c84a2393860f1a510c7ad0f55287e3468589098128761c08a1b89da1a5250cc54f142f1fbc50ac7f10f4d284e3ad83c694230c9c076834a941f1ae44f9c9f30ff51f063f387c08e9f1b6c3a74a0d8a3207142a74a0b838a0f0a504c7fd0ff5281e3e087e71001281619083689407127c3354a018a6a153a4ffc32d002927f640087498fce1d224fdc4cf13f320044fbc7e70f3127d624e866a93e71ff43ac47438db61d0a4f8c73b0fb31fc438045778caa1ac43ec87fd0fd915ce2b987f30daa1cf43c683350aee12a22b9c6b10d6a19342ba857313df0cd425489ed939a1d024f5c0e7093e12fa4f4c5230d611b7e3ec865480ab01f402a86e30fd21b7a4f3c0ff069d1bb603b82ce8da701f436986ec93cb147c2a749e383fe0cd24f0c1d300ee02ba4efc20d066927760f6826093b7174c4ea49d987b212b24ebc615045a163a4eac6150b1d274e103833493a30cdc4e7c9a50fe5273636c879093970c4c19b42a5859e0b2c0f482a49393072c4e249c793860f024e2c3c10d62270e3ad89c18fe21fba4dfc4a10cd526f63d887bd8ffa1ef24ddc67705ea09241de835713731d644dbc7fd0e8926d600a825f01760daa2b7c1eb0add057e3f3875c80e305fc0bd807102be0574365c00100fa1b143f586e48d93000436586c8936715f44d8c73f135f1f5c3db49ad86220cda3b1c6db0ec526ae3ad89a98fe21e2a4d3c00108661b243f2877a934b1b5439e49a38d3e1aba4d0c74506b1267e3f8873a872b0eac1ca82ca933b085411280149337172c12b828493330dfc34a499787be12a2220c44100291b1e37286e70d8e1b2c36286f90002090408c49958cf2044426f84d09327045c29b84cf0ca60d624c8c50f0a62153a4c7c3f10979) (q (ReplayFast.packedGroup 6 0x153c523879880db063c0c584ff08c614b2012c28912ae009426e8980804b211414481a9034e022405189290d8e0094035806d000e052c0a4866d108a09f447d836d0286097a13ec66d0cee262c0a1c5c70d29009649486c70cda21141448143034a06a40d38025029607440a4888b130209f421c827b0b9e0db40eac98b0cee23ea012c929108a0a240a186c70c8e069405181b3008a21a40348029004a07543a288e116e2033c44581931302142415787ad0e0e1eac09c84cb0a9d1d161bf835083ab06cc49486c7108a0a240a180a300d200ac014874511c226040ea8187131a0dfc320834d0cd2130c4bc851713891d1602281b312521b1c32388450512050c43480a300d200ac33681a9034e2dc406780d7111625e40c384c30cd22dac384c67911f5050e0518027028601a2363c9810512028c0d988450d8e01a403681d5004e00a4015870911c20dfc1a683510cd20c8c0c38913098626344bc85170d3e2712384c0a3108a0a24363806d10d206a40d381b3008a2a8c4dd8979008a06a414489570d8e21a4051884500d2009c01581a700da2a8c3c580290e1223ec5b583790cce19a4194836d0986244c11f827b04ae14242c8898b131a261c2028a770b6e2d2a384c1b30e890abe3a087f70ec206cc2848187131a1ad41e383350bf60bb415787088f1706cc33e88fb0e8b044409c86ff0ffa2682363c28912ae06a40d381970112028c0d98045108625144b688450252052c0a181d10292222c5c088ab00d6001c00b802900561b1c47087b30d2a196432d867b0cfa1644260898b11f6261c4bc831101ba1e2a363c843128a25b45b1834d12f20c3c190851911f60f043ac87610ffa1eb43a287ab06ae0d642aa8245022a1b1c240807c8f67255c2e38b831316196c33e84c111f625e420280dd0f652e0e2da88ab12ae21142e985c7130e262c12f82070ab20db447d840504922bac2d187bd0e412e060e8888b0292050c0a581a50352069c13e85e1087326344a3884508722384551851f0d2a196c25f897901ba12444cec3370fdf27b42554439933a1a5213ec509029207440a582890112028c0d985e1170210e44c682ed04fa0c1c1e188c50eb61fc43f786b50c0a261c5368694887325bc2f08b81170a10e422c8b82970b14bc2468443170718fc315867b0d292e064c685090bf6271c35a4a9d8d3e1e0628f86b08dbb1e04219428992520114144866d0cf619f44c588fb0dba22ac1248a9d00ba260443481110366137c5bec1390dfe1ff43a2835c953b22ac4c680a30366211403381d11116260428f83c113ff1d643ad87fd0fe21d143f78725956e2bea36ec28900ca21a433e88fb0cba21144a386dd06220c6447089130e4a075236ec67d0dba23ea4cec65b0cba03044ce834c8dbb06cc5be4131866e27c409842898352069c42289470512017c36e88fb13fe2daa36ec1b30512019443481a703521b744898a9d11c22a8c5be4b7993720f0254ec72f151b2dfc47d46dd851201940ea828900ca21a40d381a900be251c4228a8d16d623ec0d9804513021c9447083110222137c09c86dd0dfd26ee27280d716e11c961d48a9c8513028c0d9884505121c9447d89bb10d2019c013802916f20e145bd891316ff0c645becb3b07812dee19183a7069d2de64dd8869036601145bb84d502222dce09c87070f5a1d841e049bb89de26ea392c1a9034e21144a3872500ba05245b947259156069c0d4872f11c2263414480a303660114422886900ce009c014802b004a1c9426a84e912f2260406b8517092204ec59184aa8e4b21a44c6898103aa06cc2ef87d9130e081c5bc872516f625e2392c4e501ae145c3924b7b834a06a40d984c50982061c3348661073e0b3c48982ed150e2b425bcc94712de183c30b8445169e035c4bc852909892d3e19e873b8e761fc4502c75b07811f6630a85948e4b04ec3ec8b4e851322ac0d481a70366011446282890e5e23840ff82f5078e1d6c3ae87f10fce1cec39289e3061e09ac11f836e8e5f0dd450242899156231417a81b3008a23ec14484d509de21a408883bd960a04e2144c8c5077a244c45588fb05ea26340d281a90112028c0d988451376019c00380290056177c1e3875b0fe21cbc39d87ef0512261c2c8865f0cce159415083a48513181410182b316b21abc14488e10d2e0c8c1d24b218ab216e45768b210af926ee0a48b76877b22ac47d82f5036626ec4c585cd077a13bc0a48694877b23ec0d983bd10d12dde2ef8694966f19ec33e8b3696eb1ff43a2835a96e727fc1b44b7182762dbe4f8833695470c3c18888fb06f22a8a5b6c31106b52dae1b4827906dd2da6240842094ab0dac1b482e714a929d65ae8a750d612d9e2608669069d2d962fd86050e112d8e1a6866909812d863db857c96bf19741d48348969313bc2f1806508551e562af8561134d1e2e20284910b6e15641ef84ad0f121e2c3c887fd0fe21eb43a287950eda1ee426886bf083e15fc08b801b159d1ece2da85d30bc2261c45582070ab20f7c1248b490f652d7628b84aa877b0c6459d83bc96b7192c2554b5986220cd25abc10d02121b2a5aac20706220ce25a9c51713012d4611f836a963f0f7c58f4b4f8e761e2c19c8a538ca612aa393ca530e4d2d3653a84aa96971fbc2ac8b498b461fc43df4b4784a228a25a2c1110cf2) (ReplayFast.packedGroup 6 0x15642dc857c97fb120c361878297f7293c3b64bcd91aa2f325fcc2030af92fde190827504e607cc11f834d06d6030c082813697eb0d9c1b581af0176048a5f9c1cb037a220a5f8c8ef0026002400887e097df057c1364bed86d60b9c0f3825e97d703a43ef4be989ca034428c84aa97cf0b9c12f4be58d4a2f5a594c56316512f8e1ba869497c30dd4190834897bf032c06f89a697bb1adc4fc84cc97b71b445ecc50b0a2a1b725ebc67115492f562ac85a2962b16f41ef8b14976f00245db4bd392720ce25e8c07d07421cb4387829117490ade02681c9027501be17b806f056d2f3e2e38924979b004c00880090fb92f2e009801100121f7a5e4c9fd0d712f1e3ad899f13c52f1606b83368fa701f43e9862297870c9410c834897831c6c3824bbf802a2ef619380e906952eee4db8afa97730bd41df4bb7802600444804bb5802600443eb4afd848a090457e4bb3848207d41384bb184920d6a5d6c5c10ac62e8e2c88b8b8b1e11741fe4ac9960604ea04ec06f0902027255dc20304e92ab6339835694df06ac05e812694c70eac03b82c493bb198425f41458502051413f49b5926e257441a86ca84f308fc1ad810502a209e40a946ed87561bb24a3c2991746004a4a1c331170a14ac0b680110d4e0e7a49fc31110ae0cdc49cc99f0e8d24d6354850692631594335492d86620cbc21f4917862a0c5c36448e988c21174261482b8d5220ac1cf48cf82d20edc1cd48b5866228e2419c5030d5220cc44cc32f074521e633484c290af0c441ac483d86220d5a419c6a9087e20ac19883a28b5f16bc32c85b2905705cc21f471d87a2130a108c36d0d921c743bd86030421209e16582c50c1e185400980090471205648e829d0012247414c829d00221f7a409c5df14dd203e00589b490170eac53147f18d3e2b223f5c6791575005641b80148fcb21043f247e390161f8a3f0c81d0fc11f7e41287de8fbb20643ee47e9906624d23edc83d0fb51f5e40787d68f8721143e147ad90261eb23d1c8150f451e76415879c8ba311cc2e84445905e11121e9c04307a51f9e23989dc8adf01042b7440b88e6102a204c47308111d5e4178756880f11ac1e58406888b209c222401380261112004c009088900460088444802b24e400a47e5928600523f1c85700291f8647480148fbf245c00a47dd919e00523edc93f00291f5e43c80148f87251c00a47ad913200523d1c8b500291e7649680148eaf24c400a443f887e00521e9c3d300290f561ea8014886f10dc00a43d187a200521ebc3d700291b463ab86d08e231d5c38846fd8eae1bf2219c7a3086501f63d1807c80031e8c00046f98fca1be237ac7e50de91d963f58aac8d8b1fac36246e38fd21b8a394c7650e511cc63b287308dd71f9c375476f8fce1dba373c7f10dcd1d4e3f8875281731eb405c409d8f5a02723bfc7ad0f391dce3d6877283cb1f5c0f247718fae1f0a38dc7d70ee119563ef86548de31f8432a46ef8fc61952375c7dd0ca91b9e3ed865488671dfc21941e58e36079205cc6f101710276377809c80fb1bac03e46e38dc601f2367c6e700f9000636780008da31b440004acf8cea2b3a5abc4dd171529be5288a6e936b00444da4afd806e2d5a55ac00915f9298e1948ab4932719e44c9477988de1de23cac3cf0f2928ee1eb8a3a88af298c22b4055806a015255dc4db17591dde27587768ba30f4c2e84aab86522aaa550c32915412ae60558aba951f0c6455c4a718bae2a3a127c039049d046601b81188c4b11bc312448388d2120a1f5c3c907d5188e237862287d30f241f444078076101a242c46909091e6623b87988e5f19f439749dd87a629c21fec3d107f901ae01e806a80cf00f40334069807a01a2246c4710919048e01f8122824f00fc0934125807e04922b7c2e313b9097e020825e84bb010412e426180820982251c3d509450ffe1e883fe8a830f5c2b7447588ea1502205c3d3081510261e984088c5711dc3154baf96b61ac25d6c4910222133a1d0c3a100f92b360008acd0ded1cf6291873c97570c5c18a82050d911b16362800097531d4c3f887fe94af0a6c16347558eca1d523fec38b0e721d463fe8750815302a452b46c18002084436087e90e392e9e491820711291b7e3fe86de86030c24180808e974b058c1c74ba38d4e0e723bcc4330c461de43f587cc9743294c19b4b9f88c2118c1654b9d8d622e6e4e7833c97332d343584b978cca19842fc4b9586520eac353829d07392e4e424820710c52e4629f853b14552e3e25384a8971b08fc14247198e3201f25c5c54d081e133238cc6e30fd21c623e8c6150446165239ec0dd0e791ba634c86b087431f44374439b8742198c1cd4b8988c214b25c3c31115f52e162808503073d2e0e485853512252e0603b818a96d71a64188873c88030f44200472795da1c9c19c44a78c9e129c2bf4b4b8bf61652571c49109552a8e23b84730b65296603680c083b71a640ed4a478c361ae24e2c3d9084d26ee02080430b651e463c88a590d692686358864b09511ece24884d08f57158c2d5405f80be2b8a39ec33703b71cf40ed86b08f33158c2b2862a8f17084c14c82c48e0f0c4c19d46c7892e14c426644cb8d321aea21cc07703a606521b6c7e90d820002157c1b30aa90a2608284d084fb13bc2f18065085d052611e876a8113))) (q (q (ReplayFast.packedGroup 6 0x240c449890d0d3210142538559121234342d180230a12147c6878873091e03cc26684c507b2099a011c4050d3219d435887ed0fee08f451084d300461532687c5090a3e12fc07988729a1b1a643e0880117ad330e33e84d51986242c34a85df09ba240a685c67d0285342607c822d16c5341e195890099870dec66188509a0b14243584d03921624444898d018d3232ea58dc3811635325e2ac8c2d98ee07cc2be8aff8f6e1ad22a5ccff0995008e12488e30486091c11f85bb0902101426e881f11fe2414082854b0396014c6498023083e1dd436d813b01a6232433e837515fd152e082824911c6091c11f848108f6101426e867510a219f41bd8c9b06d62324333854b03e607fc10388b113b624322a5c81f11fe241433e837b1222326c1b588c9061e0cd439c89a5047a1d743f986c7078206ec2a58a2b0d361ac2011c243048e10642dd848108f6101426e8675103e23fc48281cb021e324c01083e1004604ec48686ff0e0a08f43de86d70e361b1c6168a2b05ea157c45885d30b3e185430d8c9699ff27e42694cc583e6081c4648cc518ed28be2e98a2e99fb271c5654cfb996e134a671c65f0b1d28b65168856948f28245234cdd99ba30e24fdc74d0e921dfc4008ce28dc30dac08289fb0d7901ce37186e100e533e61ec858c942b28542544b51861e2d42678c6a119e133de103890c99eb12442664cf38f7a1daa678c6a3145533be327859e99db03dc260802b02a933ae0888ce989be2d1432984ce99cf193c2c04bff840e2ffa672c4df18721d6411e8a0919c7133c3258bd697bf142c28a8bde99c316c40f382e884cf16dc2ac826699bf10142cf4cdd947a0cda66dc31113a52cf60e581c510a22cf44394cd9935212aa66bc1cb0789099e3cb879b149e1c6c3b8857f083e099c2d14cd58b3e1f143e0877f100213343258c8499a71464668c491095613344d48796999f27343a64ccd81ae24fa52fca5f09512c8e0de84ab164604d2665c6df0e7133262e3890e998f0fec0168594998b03b408089009987137c4854cc1864a0dc45a34cbf837e04d265ec58f0b2a196425d8694997728245eb4cb9880a323a65bc77f0f8932ae64d8be70e5d2c962de805304ea2c9409c427382be09ca5b1c34d16c60c9c1928caa996b1ef42d14cb38ac616c2658c0530b762cbe59783c6995b242c26a8cac995f1d8c61c4cad9706153a655c3fb07a132960dd83c09357072c27280d7078226ac5ae49998bc626625a6c1b302b12b260688523169a27a2541c37f1949006e0698a83078e006c5644ad385c62b4a651c20f0671007600d801d194532a6198816d073d329e5a28c7d0fd52b4e0f682a086170c2c5694ca5843e0c8c1d383488ebf1dc43af4ca3952e0ce25f6cbed0e5d32863b8874a993f011c066813a993b193435c4c658bfe319264dc32106e60daa64cc4970932269a29ec4d109a61264364853c992f09d421082ed08f218fa64ac32b065a0f4229ec77b0a7a1b3a649c10f02161b2a089ca2b0ef614dc3648113158d324618d831d0d89323e33b85bb191e19443278afb18fa1332647c6770492168c3e387c50e9e1dfc57d8653099932361f88591191719942604c8986420dd41d6834b17c208646314aeb93c607fc39f86d715d5321e64186050feb26bc3fa86ae990b19c429a86b6980719c411e8a09099a300c35b4c8186420dd409c813b020a306e061836b18ee08fc0f9826a894f138c28b86b10fe61ed43c687ed07be16f45888c81092612a430185fd0ca6191424a84a70dba306c10486d0990718145fc42e98cf616c42d582e904b932061ef85bd0af6193c2544c7f871602dc636c389071617ac0b187110db9124e249851118da1ac263ec77f0e9931ee1a58351064e0c9411682310f452f8e33e8be298f30eb4074834e98ef0dd4190834c97d70eb45f54ae389b62b8a63ac31917ca27f45a24beb86ea0c845f0834b005a08645f54c7389ca2d724e4c517139131c651186b098df0c9c3354c6d8fe61e342544c4992ba3122635c2f515d131a62b189d698cf12542564c59988e3162632c55b17f106660cc83c098c703ec07487e898c30b6c16b826c93d31a7c4f4419983320e2a62fc2d70ef1093e1278270961b0c645864c5d863204341ac4c5b8c9e168a62ccc29185628aa62bc5c918ab19fc2b582590b59314e19287e298a30c9c3f14c4f8bce28aa3e5c60b08661f2a626c61f0d71312e42189451455312641a89371455311e17d81c7078d311644183ad11791df60dc810d0271149e3be8526833f067c1c54c43910603a407d80148b87158c2e1858e988308f42684afd86ae2bf41ac4c3f838e1b3a61ec56707ad00ce03c8032987725ac009800900221f9261cc1cb078130de48b877a986b07141e04c338a16153a01ac037006a04e2618c44b089212c2617c3d507ae19aa234c46908da154a616c047004609d2615c1b7078130a617983be984f06dc0d18134984b035c4e5419d833a1aea611c46f08da1ada610c3cd079e1b7a60fc6a5183b14e435d4c1b83f2157425386de98330f640194c178dd6200260ac0fb182708ac1a84c118696079c01680e90fc9303e3ad83be981b173434a43ef87de170c2c64c0b808a04ea5e5c91d1795302639d89ca976b00245da4c078cfa23ea602c10b0d91300e201861b0b55300613283c697ff) (ReplayFast.packedGroup 6 0x243448185df1a06244447e89130046238c339881f1126214447f89051a5e23241c08af29a5f09243398699062220f45fd87470ff2201c4cf86af0d621ae42658cdb13c6114c30e84f50f95340e681890e9a1f1de44d2875d1851340e01188e3122619cc47e89110d32207c4498851121a240c33d8b1b11922fec4038bd712152fee18887630e861d3c69783be979319cc2d885ab047e186c5e4883c96af1d741df481f90a2243448183830bc6207c58d866d15e7244c485891115e62bd4484481f96ae244448986990d622144486890309de244c3fc8763103e23f25abc90b121a240c2f18851070613bc48885171212343c32d869495e7244427686950cb6343c4898b8315e31a64579490d90a224344498d0315e115ee2bd8bfb08352cf634e86c71a421ac2089c23d0f7a1c6c4d7811295e3244c5ab838312221a6447e83c10bc21a5432d890b17ae2bc448885090a2e2cf4484481f91920e0c01188e31222207c47f8905077e0f042f081b301320bb418886730d3234e43588acb08a634ec39c8335066e07cc061827f04f21d2440084cb0d72067427a82d7189d34ee22986730d3226dc504883d09961ae40ce82db09ea313a69cc3110fda1fe44db8743107a0cd411f81f304fd34de2ed86949a07340c3ac4d358a1a34ce34e86b0991f1ac435784530a1a1dea486c8510046238c4888c8f070223f446483110d0a1a3c486890b122619cc69683c10eb21d6c4db899f1a5f0d5c13283349a5b19cc34c83111a5a0d5c13283350e72269450487f30a8934b634c87470e92270440085458d621514265490d877e008c471831112221d6c4cf89c119b60cd448681f31a5e34b432086770d5e243c698c5fb165134be0f9802311c608fc124890f0ac62ca431685ac9a5b1d644db8023107a238a695c5bd040e0f7c56084a6991f323c4284d298ba61a52647cc8f121e2d5c693c67b02852d5e276890909aa2d5c4884d258cf6170434a4d2385f607341e34c8f8046238c202890b170613746474d2193821e5a68fc5370a6228aa68ec7710f1d3456082836a9a0f030c67bc1f318ed330e30d8c84995b033c0de8b4196820cf262cc0c30a1212fa5dbc33d066a2c7e06989168d7f1b9436786c5122e031419b411387be16dc2ac8675080a2c7c2bf86c70d7e167c2d186030bfa083c0fe82db02251fbe06b87ef0ff21fcc3a1878d17411fbe06b8ab70d622f1432587ee940f17f43bd45d1922e1b7a20ec23f0b4d0526103858315821fd2011c90b11fa2edc0a4823f00462144661867d1222207c47f890503963474284850d0a2e174448480c312262e0c34c867118b2224c1bc8257153e243c4818405083a32b430e855f190a281c2d34cad8eca32b43ae83c0995b19c44fb87c1099a134c327810f0b4e1884372441d8902013c2a987a50f5208f43b784cd083a123c1ec84c298b3244c3388b83176e244468e850d0046214440f88ff120a32b462c8d150eb132b63388911195a2b2c662cd150fd932b648886990396179c6428cad100d2ede488851b1a3917460a489110ba2224c12b890f0cea331447e4bab900e132a54fc5e314e9174648985d111f929d6274869493570cf45d5833692031244410c51714e9174629a86711222008c4288cc3103e23fc48281cb153e347409d851700a6242448185df09d22f8c46488211a061ce20a4c02310a2330c33e8911103e23fc48285d1112626ac1ba86910d1e23f446481cb1a3a244c5c185090a36143428b86990ce224240a48a9f10421ce44d28a090eba1fcc48048218276014c4818821067a341c67b4a9f8d321bfc3808703141227043ae89018d6e2b2c2f38c588293208406180c501a6131454f84bf07b2123c24f849d1202240c20480530b62243c2dd8405099a052420f4901920e207c47f890507e60fb44808bb703ba17944d34d0787e20cf409d81f3008a2b7c205842a9357244468389ab1212145c68ec02310a2330c48888fd12262e0c0e58699143328643584d079a0e23f268aca090995341e48885c7121e19d4662c02310a2072c65688071a2a244a656c763078126ae2e8889300462144661867d10421a5427489030812014c4d58667061e0c84196832b0b622324683890f0b76101447e81cb16e2030c66288790a1232b2662c3d907f6107c4868775198a34663a1833493571744449802310a2014c661867d06d6041447e81cb16e5174601188510cfa244441083790bc21a5447e89131706072c2e88671119226ac4848cad0a123464683832d06d604146724d079042341c5144d19800a346468d8879145132b648889130d3232b450bca170d61346e013802d050534660158031050526ae24889aa8ba30de433e83210ba20daa68bc5db044609fa458c1bf13c9174601185d10642244433e882114520d9c09080bb18ee087c11388b1121a181468985b3121e19d44898acb0fda282468acb83099516ce2e785b29a270bac1dc45d1864219f44838821081610242e88257133210941b3836b050a34460d7830a99b333643d34d0d94421ee22d2ca070b49008e488802309da2424277890319862d5a664c0b302312d5e248890b0a2e244c5c186990ce21ac43f687f30fee08f43c6887394422d5c25440238cfa0dec34a8cc90cea19f41bd86950b6a242c6618911103e23fc48285df0bc2174c47e89131706)) (q (ReplayFast.packedGroup 6 0x262c2028c07062219b43448383115609242dd8db70e7226943de87f30b4619243584dbb87c2083c2bf4db9980e196c082811110d2039c0a984c102aa028c1f8806a9b6f19644f18335118a07cc308858e9b6b16ec5c14db3970608fc05d4d7392de004c00887c2858313944c682bd8a2e1fba15cc37f177a292c6bf87c2830315642db857c80eb01d4002803100520af415c82c1073e02bc232818102e9329e29a8ca6905705cc198800f000a110c4158d73074533be11e87bd19de13426d8c2570cfe32ca02fc5dd00bd36be05584649967171465949d98aae193c4ec85909453364c51444098086102205dc0bb00d20a0a6d6c32904aa0ed41b34027800e009c68d802f050e164416f856304c12e2e2b38b8b145d2f562db8bd4968f003c5a340bf84ae02fc2d74c978b6e325a6d5c481039a15526d4c4810aa5369e1d5816d032529a62db855914d136966ac8c8e86070a1c14183030c6e2abc1304a3394660d326d1c3dd07c2269a6d0c53517ae192c2664a35946a13326cfc36b035e0d9a35bc6990d6d36761d48d828cef19dc202811119f6167a6cdc49f1b3219a41a64d99842a08941ea49a1935227044d04d9782da22d26c6cadd07f636342b28d958a5614a40044d839b061aba1ffc4c1097e116c1ff4d93807e01041b540e9864e03a41a64d918b6e15641ef878d0f6a2c442bf80c303e60d3265bc6750c92192c2d18cb709a1363e13f802905092d1e1958b468f430cac3d04d8d95ba03f433284c29b17316c2684d8984ae0daa0d5cc03124902f605e81aa9b0f095c2d6836706d606bc6894d858cde188435c4cd984520a1a628c1c50a3233623a2c745069608541128c509b071a7c0114d81842a08943e14d6d910225c40df8d6c94970c945254d7f81f635ea6bec3a9069535ee1128744982f1a945f28319182d35be26b8d6f18ed35e630d85ae95c72b8c3ff4d778bfa180c36e4d75897e12f407683d09ae70b941504d7190c629e44254c1d8ce630743724cd999b2153a6b7c0c3120135b6338897112ee220429a851f120535ae6218c769ad314644814ac991162b240114d67875a0d42571c9c114f12a8e55184db09be25c2551c85f09ae2182200c43508e211cc20084269537178c032828685a707341c481e105a61b2a0d5c1ab024526ee06980490275266e18c8afb15aa1ac2200c02b080116a63a089a5139a1fcc5d744258a462b8a1e9c32b07a50e4e002800f047102ee13f80a50505018e03185cf0d2a109412b80590b62010c05d839280b3095c2e785a900b20e4a212c2570b9e16cc2d689bb0812199c2778a2880c7095c196836706d604740d781050016018c2e7869509aa2a8c185899b008a109454d88611242236413f81f319592a6e54d88e11196359446f4a9b953621a442988671acb14d4688c1c519cb1a645dac51f14312a6e0df80cf02661c0438189c10eba06fc1e08929124e29ee34c8780884b211c44188751116103e338853519c90e4e3188284817f18c413f4059807a095c2e78aa30b6616c432f86670ad60dac1b38c2f035e0bac02c808e80c7018c12b832106d600fc2e7869514522c6c0a0840914f616c411282150cbe30ba031c25706420d9c1b581af007e173c34a8aa3176a0a1405d85b300c6344a05dc4250811018e2e7825706420dac01f8aa3023a0d9c05d8c77043e0d2c5da8285044e07cc05f81af0d2a13541c983b50cd6023c2ab8063081216cc30d8a9b081e21a44c08987118a26344ab81bf0a3e18146168d650d69103e190836b020a3444433897f130a25540df85350ce21af43ff8805149e1dfc51084d30aa6104c207857e9a231a6468886710d7135963f987f70f6a28842c084170aa9344634c87ff100a27045108d1114f21ac428f88bc9a23218c4bd81bf0a6a279254dc88510da222c444888314f22a6c6b24bb58642095c1b38d1106d521fe43f8bb494bb28542a6436594ba0d9266ac4050ce2137429a8cd50c92193c5ee4d6591161a6464247fd86261a7c3fe833495c306945704d6380a6139c09d4d618d5230ea6afc2e505ce07c2524c21d1491295e3078a569abb0eb44f34d5b840e0c5c06283389ab31a6c2fe86ae9a672d8453c45138a2634ca503c33d066a031c06c864d062a2adc36486af0a2614945034d57841a181419a864d0d5d0fa6228836d86da1d9c1f44a7b86ee29ea6aac159034e0552530c4bf097a030c1ec8a610679354e16b82d50b41354606383369a9f0cd4328857e9a9b07f43644c698b7e31a26a5c6270ad216b26a4c097012a154a6a3cc5b099935163268b4494a726dc4d48a5306b1350e3ac8c389a831a6c30086ae971b2e341ad4d3f83960f1c3ae87030222137c09c4c738a2e13943f74a73938226a428b8a7318e534f655b835a9a770c44339869902222d1449f87470e92033c4e0880115961ac426586b909ea114c2f385269a73132c4f98c389a07178434a4ce9935e1c12667c24504821b2a62cc33718b21ac2650cccf06b52e0e33b811109c2101457984d10ca6193c1ad8ca10b452bce33b879f0f361d3c3b8835b0ca2168a51ac9f70d32243640086ba91c71d8c3cf481f8396139428b854e8047244c48886990046238c40f81110cf2242c5c18bd7100e20143a7877f19d124160e58bd702721b6c40349038d7628d42a748ff8cee044420287b2903f) (ReplayFast.packedGroup 6 0x1424294852b131a35cc36a802302da18ae14e83a287d322ac4c381f3108625144708239062207741ad8747133e293c5aa8d5b0afe15f406983e8803319ec4c582791156181c4c385b90ab217fc0f98c07049205140bc84a50cda196c09484ed01e613041ec857f0f621eec4db87430e5218ac00c82708c5708641d68381177a1f0a00cc9871156210c4a288e104720c445aa81dd06b602cc00c86f28c0f17fc33d898b180e09e44558249028a19b432d821b045a1f0c47080eb062234344c684c1097e260422d83f10a1214a44ab8d73080a36d42dd84dd10d22bcc6db8db88bff09e445588450fce19ec4c58c070bfe181c4348db51a1a255c2ec83f1084e10ac05380668c0f17fc462867b1316301c13c88ab04920514336865b09da03cc26084bf1302116c1f885090a5226344ab8d73080a16ec26e860711c20c445798aeb1b6e04140228a948c0f13b40a289810cb603cc26083f112ae137413c88ab0cf6262c2dd8405180e0924336865d043a0e043e18db906960ea4489831915e517fe46281f3130e0cee13c88ab0cf6262c603898d0c0a2c8417a892884f3196c13c862b081a0cec3fa4443835e049219dc33b03e6301c0a282790c5610343038869022219b406180ff11c20c44221433b8bfe051413c862b081a181c434867b1316261c2db8c070cda197432c8a2d01fe03ac47087c306222e0c0ee823f049a07c414c88c5041a0cea2ffcc07028a09e4315840d0c0e21a4088866d122617fc51680c301fe24fc4704a2d828a09e4315840d0c0e21a433d898b130e16dc603865b07fe1a1c3458db28bff051413c862b081a196c2ff87c301d61fd634183fe8bff07cc6038319028a09e4315840d0c0e21a410a85fe8c0f196c27680f307fd17fe470833512722d1219dc8e10b6e10142ac896d1086251406180f3067621a439c87410e7e0444270823d161626bc09b81811b76013c2ff86070a79110e22183388c57301c0a2862b01e621a408880ff11c2030c336898109be24a40e58a2c8c57255c2748279130e051432d84bf0fea20ac470898d130214244ab8c070cda24a4315820d118a0c1c34285e3153609fc1438869047e011408884df039634f409c482b8cba0dfc1a647f584f2261c0a2865b12ae13a425f898d130214240f9862b11c2087c46286050fe918ae4ab85e309d22114603866d062218ac19a838300ca1ce454a8813136e04145c6462b862221a4088833508871ce4158c9b710ad09e60a28c070cda09e406180ff01e623844348111127d09e64c086830bb6051433d898b12da210c4a28c070cda196c32c84c1097e116c1f885090a52255c4c68d73080a1794306858f03e6089c11188e1118a0c4426e8929167a0cd439c8741134a26dc11e8a210fe6264c6d586b50c122d5c1788a2a828b21143f3896f180e19ec33e866d0cb619644458981056223841888b75028a17845b784ed0706130425f845b0a1224a429781c5088632dc1ff862b00c200940a9882b02361f0c10b858f0c6e09fc5bc827890570e0c0a9898d0bc2301c4708311108a25bc33e866d0cae196418581271056163c13f85fb04f22b5435a482b91c2263442281f304460cd41d9882b134a244c3f98a76804b00940eb462b82b20c0c0aa8d550b162ae418581d70c7e02043154cb780ca056462dc42d157205525b7cc0711c20c4443480cf16de31c20a2c2b111c2222c0618145130224a40e28b4e828b07cc0618b75180e0ac447083111116260433d898b0cda0cdc39c87410f7a2c2c62d8987041a23146388869070615642f08307153605144ab823f080a16dc2d14c718222137c65f4c5b934a1fcc32c85db0b1e17ec4c6851f0d692dd615888e11156222c4c08b7512512bce1ad8af30e9613443b88c5a96eb301c33d898b049219b40e2899b96f220f236ac69f13350ac6342898d0daa222c4c0867b1316301c32e86590a3e33a446282b1069a2dd42fd8605130e089c10e85d311561f0c55982491a1a255c6dc840509ba16ec4948cb7038a0bd46384b758cba19b4603888b13021b5467488c505620d340f9851f0cf6262c32d87f5130e089c10e88ab0f86092468684c11b720fc44ab840509ba16ec57986b509a21fb43298b749a1b13a42768aff92ae26566da88688feb19ec4c58c070cb62bfc1ec84c109d213b44ab8869080a06043d887f5047a192c4ca4aff8ab22bfc2c042b1818603e4434811109be06fc28f81350e021c0c38989c10eba05fc4948cd705621ad2674c51f0cf6262c603865d074e24a448981c519d20d3406180f910d2044426f8b27160604d2674c69f043e266c45546d59116260432e898d0daa23146748a11069208643e14ce98a3e21143f3867b1316301c336865b0cba1a241bf868b070224a44558869038a092408884df1b6a255c67489870ab216e469e81350272030c02284c1069e10b41ec81f308f215fc68685549a7b1bfc38089b7138234f2674c659045a299a36ac88b130221143f3867b1316301c32c8ce90d120dfc3458381125222ac43481c505ea044426f8db5077a1b544ab8045130e299c559858b085533a64c68981111619ec4c58c070cba28441a583490f86030c07c81f3043a085443489871156044426f81bf0ab218142dc813519d215f236ac37f078e22ac3ae82030da936d61248db49b7b17ec35a4db78cf6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c445868b180e044c00c897909b6044424886888d071a2c603867b1316044c34189870cb207cc181859107b2092413088e1003225e426d8111092219b432e87230d0a0d22391c3a912260c6465084ac8d1707cc18186590d06261c2c785fb02260984470801912f2197406180d1069e222c1d683a912522634462891305ea1a7c57489808d131a1c49446838406231434286828d0f148c591468384c223840f9801912f2044c26d84910cba0d241d683a715922632181c1130cf6262c60385b50bc222ac1248b83162d0986089801912f20b044c041138cb20c0c4708113115609840f9820703fe261c4ed88c485bf2a1c19a4261980e19ec4c5811311560c0c4708311066a2eec39c4113980e0c0c470831110d2006442287e70226255c4c084ef00ca2d241ec838312f2124442284d71026263454d851703e627ba089c98d0226261c00c88690bc210341308229042e1f0c0f9897909b219ec4c58405060623842488c070cda19645ac87390e8226944e6823d0fe6134408282df07b216342fd8981003225e4248865b0cba145c5ae86b30186037434f80c1111605b401142df803221a42f0840d0226261c13081f3060623846038b590e8227344bc84d909222d4c2544261870619ec33e826105bd044e00c89790606238433d898b12da210c4a2898d13020f7c26c84910a2e12a43c481130f1d0c0e1818b170cf6262c34381f306061a0c4348381003225e4336833b16391a1e1818b1d0cf6262c603865d003225e4434838106060d3406185e1115609242da866d162e115e2ac8491080a13641ef85a31a3a12b2181c68310d20e0400c88450fce19ec4c58c070cba0c0c343834d0692030c07880f511161a2c22b892900ca1a24455468b803225e424886590b22163c1ec85fb131a148c3c884ae8d1325e44c38457008a1a2410188c5074e263448985230da91a262dc82490d1609c4489872106322eea343c30310d21a0c00c88450fce19ec4c58c0703e61a1c4c389290f7222ac34480e5005a261c2dc82490ab207cc22b804504e21c8c52787c304321ec2344c869070200644bc867b1316301c32e868906951ee6112806508ad1a262ac85b90d16244c18c868915f6222c3a383ad149e1ec64c6877d99062312345c3a7131a231430282f516411a2618c8afb0e8e27044f4898c8d0f07cc181886907021a0c42287e70cf6262c603866d0cba089c10e8231045a22ac3e188c5049224a407282f506961a1c0d983c7166e1d740118b2d075209ac0228c5a8d0f0e0434389b702a604141ae46878e421d6413583c7008a2d32181c86907021a0c00c8979092219ec4c58c070cda255c20284d9060607cc19d8987044e0874118822d11561f0c46282490b76039449482f504da1c84596823d0eba13441e383e9820a06cc0a9433b89b2101424885590b6e0f7c2bf87b10f7208f43b989cd09a2107c2568105008a030c0aa4303803225e44ab84d90cf6262c20283810922301c336865d069a030c07a82df130e16dc1ef84ad0f121e3c3de871b17aa107c11f8249008a0a0c45542df8cb22e8a130c00700b62b9414382df04c109e613c82b188ae0a0607a8225069909e603285e30cf619f41138302828b13b43fa401987d222ac19d88e104f205144c38019002e19ec4c5896d10862514603866d05021354343868b09d213b44ab8869130210142db8b83022208fc126824b0506011434482b10dfe04dc3be80c50d951a2624081c908422f0409c428187d222ac19d88e10032301c33687f510d2044414080c301fa222c15886ff18e22602140cc0700320fa445587f510d2044419d88e104f205144c3867b131619b432d84c107b20fcc01589570b6e2e0c11f893f0d120a044ca82b10f61265633d898b028a261c2db83e911560cec47085590afe083418388c4927f19ec4c58c07028a261c2db8b83047e0fa445582790bc20a0a3fac0050cfa196c07b805b070617fe67681279aaa049a1f4c145130e0cec470867b1316156400c8c070cda196c12485b9040e34341f4886901ee13041ec83f30afe255c3d884050f7a2f521f4cc070cf6262c19d88e11a1a09240a2898706220064336865b022236d41ad89570e8e0fcc4cf84c101862d5219dc279003219ec4c58c070cb61974080834d10561a2c1c088ab098221a41f983e884f3196c00c8031005a1a0c2604145803219ec4c58c070cb60fec0a28229005a22ac68684c0828b00641fd867b1316301c32d86590c0e16444ab85db0d0e22ac26080f71329006633d898b180e19b432d8659028a09e4455824900320cec4c385ff11c20c44686860712ae10146da85bb10d203cc26084bf1302116c29484dd1ae62bcc082860d0b1e1a2454a8153014601aa303c6590bb2299a2ffc33b130e006413c88ab028a19ec4c58c070cba196407f834d0d120e045338afe87d336d44ab433b803209e445581450cf6262c603865b0cba0cec43484ed01e613041ec83e911c20e041a643e98b7215641888207157d0cee33d898b04f222ac2dc8559180e0924336865b0222343419d88e10622081c1ad8747133e293c5aa857f0186289a19dc01904f222ac0a2865d1aba2314101833a803319ec4c58c0704f222ac1248145094a211433686570cb619742ff8607130e15642dc801910d204446da8d0d07d208641d68d750f86) (ReplayFast.packedGroup 6 0x25bc56588cf9a021fb244cc20717fe26c4568472794ea10221cbc3bf138629e217fc381162d0b0e1bf8a4a83d7054444c861703d505461d5800d05320b0c44c8151119e1c9a0a8c8990756003414c82c3125a0e5c054815104260bfc166816915990546006892d07560b0c14c889902a20e5c05482ed112a2244180861702d20b340c582190186223c1df8aef947a26b21cbc299072d24b644c83ab001a0a64161839b02d21c9e180839682a30a641d5800d0e4e0544577839a8e4f22641d5829905860e5e30b82ca82a322641d582990586054430b82cc82a3003405482ed04c61a1c1d58007125a0a64161815103e608641758697072e06440c58509018632645aa88cb1246249447283110e4d2d565cf88dd118e236c5aa88e0973f2f4c6074b558cde2bb43908aa594122a92577c169060122661d5800d000e24b414c82c3002622640b48c5b001a001c496860f00250d764db835586ba191c1aa4a9b8e7e26944d787f315dd07ae33d82c305320eac16681e703d5291e3ff86b88f172e7c29645ad93e204d20f5c3ab05320b0c16581eb0b8e18c42d6468785860a640068007125a0eac54d8687059a0b2c0f981e703d6086410982ed06020bac0b488cf0cae1a5c4c6839b11f2237c45480a90f1619cc0c589890186171c5aa85ad148e1ce2566c461032128c625689ed16a91e2e5768a31170d1a1e1d5800d000e24b414c82c302a22612182cacd19910b0e0068007125a0eac03d82c30d0d0bfe006878b060a0bfa537c52b08c910a621784290b9a044a0a8c21b18f20b32052c1ad01520b8404780a502a205641af8a6e85d70cbc14c83ab073a0e8c0d682c3001a001c496830105d5298e1978c8105320034003892d0756298c343839b00f605a4180878b1925298e00682c314c602a465081ad060132fe34c8bd699430a640068007125a0eac0c888990a56004a63cc61118f132664bd88a311b223cc5ee892094c70b0c1978c8105320034003892d07560bae5318c9285870a640068007125a0eac197807b00ee004c2b688990d4e06b440583bb1abe0bac16185f894c70a640068007125a0eac19782130f16298c03d80130ada22646af81ad011d324e1658617104d152e451889b1152224445388490a6a1014088854a990308646ae4c798c32004a631cbd711e5316e18082ca989730a45a44c1787e603f42604c07846600a42174bf189de10225eec3bf147a336a5b4c6410d5d01460288b6897a7267c4e08ab7066d2a9e191834a81b3036448b492d875605c4354892d154d263e274898e9783082c48b4bbb8c121dea5c8c079059d2de60f9860f058d2266353889896eb18342c74b6f8a5614a45f84b5f852a0b125abc6a902e20e7a5a9c20704212d36301851b0d692d2634c8d5915961ac45a3c6030a1a28aa58fc99f13820cf419a8b1f1b492cde1e087590eb628244cf86b90c8e0cd2598c51f038a14d426e89029647148c24884d917312c866cf836703e20b941dc4b19985e110421f86aa962f03c46be4aff8bbe29d2579c20503ee1b2238cc6130c1a30ea0e7c719039d2bae5de8a4b1afe1f92572c5590ce609242dc85a30f8e1f043a7880115932b0c57d4abf897e36541ff4abb8b7a2aea55ac67310ad2a6e30b860f18752a560b88192950f0a7430786270bf1295628c80dd0922135c4ce493582e224d2528c6650b1928b6645858c944f2acc1f884eb19151c8e006872280c719fc03149ef88e611dc2d749d98d321ac465d87ec8dc319c437049958cfa32024a3c67915e50cee33a833a927f19c460b49018792368a33bc4e10ced23fe3388da0902711b468f480f8072333a3fac67919d51f9e01b8c928f7311b45c847b18ce22f723c8c67519dd1d3626b890086db0f241b64723801e3302345c3cd19311a264b68c4a813b070c04e4687865e251a2d9cd9314a9017e02f8ab4804b028c01245a1801a2d1a249c69d0925136e002880e88031004528406386f2018a205c38315350fbe33d85b286730c9c63c43038ac60fba15cc6131661098607f8c6283db1a9c6b0412f80861f9a089c043081502561d58195031e01e40b687c280ab25bc0048d72803b07b412f40199252301c33d898b022600746da89570bbe0074089867b1316301c088801912f2136c13082490cda25b404a835d057201343a6877f0fd61d2c3b886d70e8e293c4c085370a6201544c385590b722bb42bf857d0b420bcc1f185e71895015600e8113180e19ec4c58111003225e426d8261049219b41ae82b9025e034444580c300aa238432e865913ae231459b802307521a141a542b98e9a2c2c09c81378396260204ac66d180e044c088867b13160074124835d180e044c00c897902221d345858b191301015618880d717a60d6a00ecc070226098400c897909b60444248867b131625b433688ab0572238418880d706721ce43a089b7047a2c2c1ad87eb11fe04d409b8c27049a025400e80548573301c089801912f2136c08884910cf6262c3368303044e261c2ac82b911160344343898c85730ae41d4898d12260c6434f8683968a1d3c377430386fe301c089801912f2136c1814261925200644bc8c070226136c13088e10d0622ac0f9837f060720ac061898d06060444248867b131619b4343888b16be244c18c869f168a1d1c4d486e70ab227644c34683931a)) (q (ReplayFast.packedGroup 6 0x13844a94b478a5613125a1cb290bf6043c5b48b430271280e1f88a51131d27463388a030ce2274446288ab03fe24a417a813705bd274633889d114070de438449d58446158c4ea49d194061a443478671131a24a43238981168e222c06789d119d52d1e3388c7312f2072c45583330c82191c6778987040e2d1c19a82df00462694176808307561a9c35487f300aa1abc03d852b13de08e45b24cef8cbe190432386150b1e07cc10d822f066a1f0c4d280eb0fe634144ee4ceb8c821e02501ca03199b19c40f5c6751315020e04181ea82a3020c0a84abf81062afa649c0831925029604180a485d7020c175468781061a1a531c08314c52b860418ae09517020c6c6430b81060c2a004c0830011004604180109287020c4a148278106209a009c083002502a604180a88603020c18045b3810616ca543c0831515202e041880a811f020c0474a038ce204a4199838511562a1c011868f0ce2263449488450cda26046398979168e261c2b186150b1a2ca41fd821b0f8632545014b47839619c44b6894510861904323820715a22c7c16f8739134a1d6c17982fb0ea21fcc0cc86af0d6235645a34a878d1e1a44338812906660e144558329199a255c0298671131a24a44b6894510861904323866d1302072c63984e716e225e40618c0f0ac618545168a8713ea0fdc02a4ccd8ce233344554ce998e625e2666c68f0ce22634494896d128a210c3208981039631cc4bc8a6d181f261c1038a93963e2812536c5630c2a2aca4d9c9b3066927ee33c88e493df03f41fc84c492df180c293496b897a00bc25f40ad814e02b414249678bc221fa4b1c5cf10fd076e0ed83348ad315a43538a8692bf07cc698495b8652008a4a5c615118524be30a8b28925b1a9c4c488c30ad22a1a16fc64705bd24761348138920f153c225855291df25dc444852b0a5230ea46ac32906d522e62e7867b0706286a44fc53513f521fe1bc8a9290bb0f6c254482d83fa1afa3d5c22504b91a060888ccc89b713a464644a383be1b2a23bc0fb00f2064a239c3ad08e1036606c833c88e303c466044678a121ba221ec0f9070213b450e8b63143e10ee10e8231086b127c1ea425d81ea0d42046ccd70eb226dc11e87f48117031457940838106022c42e838306f609744b388ef0702235444f891d125e119c4b58d2f12dd022e496847108ee020c347863f05da25bc4b5869912be023448e4083923a020c4b1892d08e211dc04585e10c7e0bb418388b912d60e5c4b7408b811625aa200c3df092214d420282670999022e44f892d125e119c2388477011623bc4af896f0d3209744b38d2f11aa1004340863f17ae0bb4251880684bb171c12e44018d3210044a585df14ea2c6c4ad89c910b9100604189630a6a1014572408b913e19f4607808b11aa257c4b784011296177c53a8af512b510064b7895f0106258c103892f105a119c2de8d2b12b614d426e827310ba13b434a85c712ce15642028cd50c4210d42008a18886b14d4338892f105a119c21d843d086a06cc0e681c5037621fc5a480f30fda054c11e810509a5100629a86710a1229842478a3484e714d43388d388117303c33e889f0106258c496892f105a119c23884770802252c2de808b0b8e27bc31f823f05da257c253895b143a2174029827319ad1006607867d0106177c53a84011636257c4ad84d510ba25bc28b81cb061b14d450c408b8106258c44f89670b7215646078c8712de22e460789670cde19f444f808312c624bc4168467087610f421a895f094e256c26d83ad166221fa041c92d08e211dc2e9863f12d625bc34c891d12be0bb4045808311aa0e0442e808d83960f1465d87588107022c041892d08e211dc2e9863f011a29b418682a7113e25ac4b78699123a257c17687ab12ce15c449784671a5e23bc1bd885d19ae2ba43ac875b14122704358850d0a36321430e87ca8117020c496847108ee174c31f808d14da0c34153889f12d625bc34c891d12be0bb43d589670ae224bc233808b11aa34bc477867d0d2a135457a895b14ea13b44a5885d0a6a16ec0e58ae919aa286422985e70a1a1f2a045c083125a11c423b85d30c7e0234536830d113e257c4b587ab12ce10ec045843d086a275c116865f0cce0d241d383ad120e0ee443f84730a3e1b544774a6d88ee11c449685d3123a257c4b5863f05da10d453688d506fe089c674858f10ba199c66b834d0eb6030c65e8a7312b529b62e9891d12d61eac4b3896f0cde257c57a895b0a6a29b4677838319d533be29a87ab12ce19bc34a84ed19d734e442e4a6d88ee11c449685d3123a18fc176867d14da23bc0f983bf147a2d62674c2270b1e16545368667163628741a680f507f9333e0ff833c99830c841b9834a994308b45bd4c9985ea335a63cc2bf0745316e1248354972308845c84aad86322ab2417c8e309991d5e17a89b089471d8c1df44738cfa1eac21d808d06ea2f8c190836704be003c2b381e70b2219ac1a684bb09450976239808d08ee19ec2d589ef0ad609722a0c20704e1136e417843d17c20c841ba84db0a8208ac10c8a1107aa19aa331cbff0f6a1fcc56544db8cc62f841ba822b04320d2c26d8756981f1a644b747ab88e611dc33d87aa973f0c44556492d8bf624b44b54b558eca0bc417c86e4959b0de413f49b1877e270c565492d92be) (ReplayFast.packedGroup 6 0x263434f84a69be314d45f287ff100a27043bf8ac712ee22ec53c89729bdb19fc6d98c7706e60c846c98563046216ac58c811d0e5e053c6898d8d80fe01aa03ac0750db30ddc12b867f17e2173c6c6407589aa13b403a86d911b2232c47088d710de14d40e285190a9e1e945048cbf11bd1b6603a84ed07fa13b426a86d9130225e4445849101ba146452a84ab0c9a1e343f986b113191b6627684ef0db2253c4b88de9910603746ecc97f1a9f1a6459146d989da135436c853515ea344444046d989aa13b4318c97704662222249c885046714d46f6407589da2fc427784d500ea0ff411988d91bfe23821fec9291bfa2482119c67f07fa210c4a2896d130222ac4ab89790922263428b8d2b130e158c2e085ab1b6618b45948a8503e60f6401884a904661e4c1d587431bb10ff633f859707fa24dc451894f12e225fc34c85c71b6637c445e83ab00460c4c318897b040e16f41ef8493168518c62e385630c2a16ac594861b03e61ae43fd833487fb0ff434c863115ea25644998df311760eac011831317ca201c3ff87430eaa270419a8de9158918c657a88a087fb22a4152825b00450a961d58dfb118501d62768bf109de0dec33f807511c2210c4a2896d108a2604455895712f2263469589870ac617046d985ab0c5a2ca454281f307b200c436c8c950466030c09f83fc80eb2fc4277867f00ea2364451894f124225fc34c85c71b6637c445e8d4f0cce0cb419485ab002a189c318862d0c5201e41524d4f8cfe2fc42e38db30d3213b44b884ef129e24dc1bd859709aa04fc700897b040e16f41ef81490927124c2fe86031a9e380e35c87791852057c6304d4f900e1ffc3a18a4f1a9d38062e3861516522a14117801501c60ff26f8c5c7114623641538de712f6158c6f84a3d947a2b4203ac4ed00ea37fe46b8af511bd01d627680751bfb247c6f5caf5124d21ce24887ff100a26a43bf887280eb13b403a8d0591422bd4454407589da2fc4277807500461a94189825b197e2bd440387ff12b224cc6f987430eaa27046f5425b86261a944a0883f12d225dc5f288070ec61d0c3aa83c1077e272c56880cb01be0b4a09fc13f1bb501d61bd84ed1a0a37ec29a867f0652364c26a89771186020c5c4806d0fca01d43ac823d158e041412d814d029e29ac02b808e80eb19fc1948d9301062e241df83c105da06cc03a4b8981c603bc3f2407581060ca403687e500f206540c5816902e214b45c48c9308b20b3c1ca839900ea202a6fdc5351bf32ee43ac875b1412267c56189e29a0b13b45f884ef0d322bd46f988bb010637d46828df79a021d626fac0e301de1fa2682c08309da2bd433f806d0fd201e434c8cbf07821ffc0d989c11a0a0652036c329023a05b4060814d00d937ce4a6867f054e379c4b985630b8236cc6f8c5ab0c5a2ca45428031046537be61a89f393e62f926f6c4911b8d24d624e89349bd70cd41c48de994ee2b2c10385eb0a1a146c3e54de783fe16f46f14de5865204745584de3990e18143288b429bc3037434c873d0ca62e621b7c1ff06dd377e29c84ca9bbb032c169436f95a228f45dc425b8cfe096c1da836e829b05346edc1d30b653766568802298ff086411587c2833f067c63f4dd7869a08941ff4dd58b8e2f8a6e9c64113913746294852b179936ce2b58db29b9f19c44bc4a93801e2a4a6e6c67112ad372e338888a9b9303b40808c2e9b2b07ac33888e087a7199c12b8d9507a5371e06e8c509b8b02d4169402f805e16426dfc009002636fa6e1c0a70c7d2d865b086ae87fb0ff403d845b0329164e1fd822f0b2537064c6867311f100ce07780329b7f00443f14db987f61f7a511c1c5144633aa6dbc52907ed36ce12c85b0951309445444da38102075a6d0c93107ed367e26b84dd12990b4e0dd82d283d707ac32241d583aa191e337867311ed07ae0f586469b2b171402f41eb83d60de43368ccd0b9e095c6af896317e236362d885af0cce0dac08e80589af308fc2018d789ac319c44944647999a358432086470cda171c6c68a1b0ce225e44558981131a145c35887f90e86278c19a88c503e6081c49789869b1b07ac6af4d738872202a6b0c1eb06f6357e338886892bf257c3fc4cb383fa1b42211c4bf0846130a1e9c25707a632ca69ec255011d34c629585290021347e0c78193034e02840ec43d3865a0f4a674c0110012004c00a4c7387a216421fbc3fb07ee1114607c01100260f4230cc3f70c3216524f7c52b13dd2d0e54d83349527096451449d181fa130a410c03f00820d92384c9570bc622aa0f5c6450ce224a468e867103d625e4639898083d73474338896d128a210c0f589d10c8219b42f087271302072c33a898b04ae02fc65981f31526261a322c6710e1107ae0f582df8ce226020f5cd1d0c8a19c44558ce90ce20b7c2e381ea85bf19c44ab84e700a627443368727125219c433a898b12da2514421864103960b7c60746458ce2260432286411686035c27288211a3b19c44c64b438bbe2744338866d14ea25e2574c16f0a0d257e3a189e28c87142426242df8396191c5b880c50cda15c42b182df0b620bec17a82f3047e190c0f98af316861b3a321c64716e2034c3218641066a1d0439f89a516161fcc09c86af0d621f9c28d850d03ca17ac3e542df8c82072c574895f05bd34364e08c5899df))) (q (q (ReplayFast.packedGroup 6 0x3d41a6451d847a133432586ba8a1f0744047415d838a14d420286a517ca0c4c4818807100a200c28e850f0ec61d543bf8a210ee20f0c1c584d3099a070c0ae80b70c9e046437b86fb0eca0e8430e82d50b4d195e1948377121e296c410836506c20da40e8816914d6195c0a783a50756016c2208ad291ff101447f471d87aa1c72487c06103a6053a141c1f305050d864108d3d06c90b86194836107720b84142436f8a320714481864b1b8d054648787db00b61a940a781b3120501b603584d500da05444c088ab131619f427784ed12ae25e424885bb080a263428b836f135e030c09e8b9916ba326c3248789047e32d24d7c8ab131616ec33e8373064231dc1a581f31982261c10e8231045a1f0c1d8811d12110dbe277867d06e60c8426a8b17027e008c4d7869f020a1ac469087b282a305440368a5509de13b44a7897112fe1a641b78c77018603c4591888286df29544bf869900da0dbc035897d09de253c20284ed12e219f41b9832109aa32ac2918883188a04fc4d78105023a1ecc3cb89c114f225ec118821d002926be33e89ae995707cc248897d080a228c2dd867d0d6233043f6897b047a08743d9810519552f9e5f38c9a998315641ef8a5f94be15fa1b7c67d17c2330407280f5027a0dbc00a4a5594aa13b46824a5580da01ac26a84ef09da33e44a689750a6a16ec66a84050c3a18844bb869914aa2ed44404a55926620c44ac837306422c5c644802314aa22ea67cc4ef09aa14d46658af5131225544448089880a071428c80891629332e1b98321162e008c5f28af5100a26244aa877f080a2c524d7c72f19360b9c4d74c19838a35a252acbe505ea201c3ff88050ec627043b9877f0786014436381bb1456146c374436f83ce326a036c06d1252054649084ed1bf901b603584d5025201b446c898112fa257449b883511460dec33e84ef09da253c4b88491080a16ec4bf869918320544011831306de096c56586e908a614445238a550f95291e2af861d0dce291a12dc7ed0ff21d443b18e0882a313544518c191106096c0a888bc9833148c6f04151865213540a883ab027e2424082811d027a1ecc00a879700f22704233819494ab081c2ac885d99962b42036c06d11c213b46ff474d87be099a036c06b09aa01b4421894512da22ac4c6898b06f619f427784ed12ae25e424884050b7634ac28b8987167a29544458c1900461a7c1898a770e9a15dc3f980df01961e3442e8794983322ac26a825b1832231252ac0dd14aa19343a64c1989aa05444848105023a04f40a087b30f861e5c03c822f1832268250cc301059d242619488d517ce0da212dc2f503fe35245dc406d84b613bc26a837b0cfa13b4450897512ee25644188933129a14d420285bb1a223354440861d0c4237ec45d82a50a1201b40118be5100e1d8c3a18755121101b6194813f00d90a9634c85350dd2286459e87f7037607345108a2b08f6153212dc4a51a0a13bc4a5825b054a2aae57a895484b712940118af504b5252e57a8988854b1354248867d06f6129420285bb162a33543cf87970f3611bc30e86210ec626a438d805115ea37ec6528941107e18c446186d30b060a945ec8985155612a44a585d30cbe33e26a4c7590eba08f459687b304da041411f88d4974313b444042e3933e26a45d0401d85c60072555c4910a6a0ca46c984d502a22aac405825f01220dac3708105027a188456384390f2e08f44fb850913521e94400854d0a9e12a45eb8449037633c235bc6b70c3a1f2c515820705f6352413a406d875601b2704c6a506260f046148199039e02641df4e07910e101443d4ddd806e00ec2694bfd878a241c2a982fb17f92e06005816d1702023a6e2c2f5117936a629a8bb5838a2ed26c6c2f5078d33d61d383bf07820bd40e2886c805300a41a649af81e20dcc1908369135e053a5efc5350d792e3e05986f28387070c6d44b35836a070436740d995e6036258ac53519e90f2e504823d079623fa06cc0d9066924465f2891080db020c6fa806d032a01e43f44b1194122f92484c959126620c448483130d4a0f0456889cb07160efc1028dc494272b444e583bf040a37722c1c3df149e26a4103858285a70b4c1df45838afe01fc58a855b0aba2f7a03fc3df149e26a45c78b1080eb06ec2a7406b8db2160c03a402980fe06a40a7802900d526be0788b17069a0ee40148d8c8b0713b42c183fd0b8e13b45f884ef0cfe13544d78981129e25c4441897f09221a6429186b10fe61e3425483d907be25ec2b18a850c5a16aa4d7c4ed17e213bc26a8b35108625144b688ab12ae25e4445898d0922071428c8a13130e16f41ef84a70952192434f878f004626bc2bf8c8303e623141d38be0942726342e3867f0ac631a42d588c50c5a0bd454283d91342284a59acbf109da13bc26a8b351c0a22046b289769c0b13bc26a8a158a6a124457a888912aa26140e2851907be28542a74b358b8e19fc2b18c690b56186c59a894d110238064bb8b318d322cc259ac53515ea1af445488891186201c0e282f5166937b629a8be513f22b1a2c1c4ed17e213bc1b983210cfe13540bc847101e20ea41d6813f18ee008c0f985c71b6637b411b8029029e04146f989811146253c4b88c4512f625fc2de83df0c0a29e43db85829be737c4421894512da22ac4ab8979130e) (ReplayFast.packedGroup 6 0x24246fa811d023e10e43f48301011e01e414a86330595195e4a58af5130a2554103833a8cab086400a46259bb6054a2eaca7b0ff20bfe3b1874305fd14c60ff8a811771119e4c484670a61151e5f288c8892725dc24985318ff229ea249c7430ec62564418893305fd119e3a18763107624f44b282fe86df119c25f43618a4a312217fc2e101b3036418b8d5085c330a459a83c08507147c5e9427b920e264451542778ab216e4641425587e21754213423382aa054c05185b283c7329461486990dd21abc28d850d0f9628ac0e68d8c83a317545134151839a0f1c04d8552829f241c3bd414d90da29ec461414186261d8c3a1875514260f0208cc547078101b62998c3280d728f41e0406180d601b41bb80611302262c33e811911c2050407280f5027a05320a0c11911c213b44bc849109de255c26a8c7703e6089c4c385b71982050428c888a82330ddc494867d09de255c20284ed12f213541a981290232222c0a0813d01de038c0a6ca650f8505062778957080a13b44bc837709aa053408281410f661e5c3cd8a4f0ee217840a789870ab216dc1ef8a690afe08fc141414f823e0474422837715121f0c1148b98823312440e280dd0a32371c25585310a6e1e243c9878d047a1c5c3f987b302f602dc08c86f7131a1c2c53b8164829b0ddc33e8a6509de255c20284ed12f2211426a890f1542011402d87c3065a0dac11f825504ee09ec0478167018219945d189870b6e0f7c5348cf3083d04fe3b287cd0c490186036837700d619f427784ed00c225f44a78971029a299409f8c9b047e053c52d8c76829f07cc113897b0ab216dc1ef89bd14d104fe03683770cfa0184035897d029a2994276897109de253c46c813f018629546ec8882827f13b4030897100da01ac4be814d09de253c09f8de8829b13bc4a7840509da25c441b837709aa041408e811f02821ecc3cd87710bc20c2c54c8285050e005411f822914d225ea09fc4ed00c225c424884ef129e20dc035897d0cfa01b41bb890f029a0014196813f06d60da40a7823f04aa09ec13b808f076e059c48580c10d4a0c4c3328ba312f615640a88a68829b01b41bb867d14ca018400a805b0bc205320a8c7710ca90186276806d00d601846fe853509da13bc26a81e318ee074410f822712ea054450a41e386ee19f41908d9309da135407280f101ea04f453287e9185e1f5c34b8c1883a314d427684ef09aa31dc10f822702a238144a68881080a071428e87a513ca25da0a8c32105fe332c01188bb12e625dc044cae317c9018627684ef0cfa01b41bb806b09aa018409e8a650112232c4928919123e14d40e8840502a221d2044c4ed09aa022446e8975092214d46e3888701de038c3ed408989da13bc26a853503a2022411988811a2218c20e8c535018637d407780e30f3a1014668851717110186276806b00c2252c4ba406180c2050408f811d007e041427684ef00da0ddc26a853503a2253420284d30bc20c2c3cd8a99050a0a1c3b887e9047e08a4534897283a314d40a0811f023a00fc08284ef0cfa0ddc26a8ac70f3627dc3b8880117ca008c19481d10f420d9c11f85e115ea2554534830b050e1f94114898483a3047c01f837702820d8c0aec5e106160a12030c4ed09de01ac26a8061124a246448f8535080a2c544fb88010996249a0a8c0dd19a505361bb814f121e05340e882e106c10186276806d00d613540a881e300c223744ba836f110d01860f183770cfa0cb41b4836b001613b427784d5011201840a781b30925018612a8353025201840478233076e25344ac8831126622040ae80228113234446b886f0a6a0222249c4ed09aa14d432b823395ea18c20f1c3770cfa0cb41b4836b04aa02c4005800509da13bc26a83530252243c287808f029e065c1db816704ee09ec01180c10d4a19942478ba303c6237449e896512ea254c1898ded0a6a2f9408c88070ffe21cc37e87550dce2f642f8838883c713b401184ef03c60c4c6ff41e38d4a135429a8be50ffe2014373877f0ab21334202895082a301b41bb867d14ca13b403584d502a2124c02d81e311ba25d4119888689271f743f482330fad078e0a8806d06ee19f453284ed09aa0d4c0a781e3196a0da4333830f1956008c35281b309da13bc26a812918a233e424985590a6a2f943ff88050dce1dfc51083cd0922377423488d7129a05744404cf98bb6163c31b8286996b06a46d183b883c701b41bb814f02a219f453284ed09aa0ca46c983690152078c655c7dd0fd21f5c1b7c53506dd078e0f18c5189da13bc26a82290a6a06cc50a8657910233944bb449391b6124c4b941e38bc20a1a0a8c06d06ee19f453284ed00d6135432b80230d4a314446e883b127a25944ba87db062612446f6853517ca005c0a888070ffe145428587550dce0e2c1c485f103c602dc4d34c5180da19f432b802306ee299427684ef09aa314402d87e90f3a2f9420288050efe2c52628c06d15430ddc33e890f029e04fc0e883610bc20b8232bc377121e0ca45508657076e364c0474b9986160a1a535c215044a005252dc0e501ea00520e7c3c1077e026417881ce94ab03bc52a450f921e143a28eca090a391bce00f86f294ab038c00a49af842a08943ef48ff842a08943f446fb91122614628822701860d32327ca09047a132c47f89548b4f)) (q (ReplayFast.packedGroup 6 0x12b2071c06101c63754030837b01c6096e33e8c0d015e22ac470806112f20dec6928987130225b44a2884312ae34ac4c640e3815e26044bc84d7015e01841bd867d01c603be5bb895681c702bc4bc88ab00c20dec33e80e301de0b8c0618be31316195c26c810504b610a611f845716390b8e05789811116146433e837b00c22f8c4c5865718ee05540ac81f3020a2ae424884d912ae1764214898707b2156452f40ef815e19f41bd80611302038c5f1832101e22c5c239815516ee244c08285d31b3e37ca071c0af12f22384494898100c2038c44584d70a3203740e282e31409038e1bd867d1156262c4c080e3022603bc28b898c81df135c2488639018603bc25587c30f261d0c4e589130106333c462463989ae055408284d90c72255a32bc5b50d2918e624886390f4e26a425483d90bbe10aa31cc1590366155423c85df0859136620287b30e9a12b6694898680670fd41178032886b17845f1437786420ddc1c884ad007d0e46032805b007a03e41a68215044e10d41ff403f81f205541a68281007e08546cc83d1098107c612887a10ace2c841c881f0895b039408e8154860b10142db8129092213641ef833b083e07f4107876b0eda08f44d487b3099a12b40d180b3060918962f08a7c8bbb19f41bb85d0815f01844b380ae8ba3178450d425b84b6055a238c86f1a22237a1b2c3f10bba10aa12dc8d5196a0d92055c0ab0b65021e01f8041010a021c41088d50771038e08e80e302a902be030837b0cfa02bc451883712fe1a6412d832117c637545bb85b512fa253c2e9897b0ab2321c45e8473110611c44b880f90696124c1a6447186f60cec6838b2284b719f41bd8061028619f41bd806116ee096a17fc31310b9096e057897d129e02bc45185bb12fe23644908699106a24dc4ae867d06f6018434a85d312f6081c6f18559067622f412d888305fe1eec3e387f9030236ec5348513140e356430182430ef61ce434585d084b725c42ac88d9040e1a6441b8835126e2574094817900ae242c189825b15a2226453b8d590e72180c29384970dbd03863268649136502be33e837b00c202bc1908be31b2616d46ea85d30bbe038407c834b069a124c23888b3112a249c49289230d320baa238cbe30b6a0dec07c853508e218e434c86250cae2ed426e889b12a60bac45b465790d6221c175886c8c4b2544442862509ba071411e87a513c918e629a88a91312255444488c3080a13740e282f50c7228dc35d46398c96133447183c289270e9c115821907fe127c58c447186f60c8407c834b0cfa2c5c1d680230a6a2f943ff8805100627043bf87710926189453c88b71182195c2388a688c4b260c4a8840509ba1334269848f020a33b41ff4493931226144aa840514d213742698471847e041464d42eb8ab2321a070c37b01c2249c48f89251246246434c8d6f03e60cea070cd9f06f60c84175853501c234444bb8989130a255428c811f1b221ea2070c86b1102221c442887b1c0e1d3407042eb9b3e19f41bd832101e211c458b83ad004637c40828624823f135c50640e19102381c58a40af8cfa0dec03080af1236245444a88cb124e1a6408f8a1b0b6a171c2e98aff124a248c48c82070ab214d426e840505d6124c47e80e110ea2a7428e87ec81c30c4c2528699025205e431c88070ffe1d0c52789c10dce1c1c6dd8da509321bd407046398a6a132a249c9270a6a209402b8875198a29ea02bc67d06f62bfc50d85d301e6379437b805685d7249c152cc871165015e33e837b10160bac0e9805702b1047e6fe80af8cfa0dec030811f143616d42e385d315fe18ec31c80af113a225c408888f1152229c452889b0d3214d42ac84dd19aa1014688861d0c420a9443585090a1a146c07984bf0ef6123c2668797149e1b9c6dd8916815f19f41bd8a1b0b6a124c46e8817119a234c46f88db11a2156434c853509ba33542028c870c3a18844568bb510de03cc0578547054a2014284877f097e123c26640af903219f40798de514c61bdc3ee880b00ae01e405744938926008c352831317ca201c3ff87630e861d544e0838913a626144b0883912762b2c2f581e2892719f41bd8a1b0b6a14d424986fd040e1e7415387d7040e14d44448887101a21f443b887b1c0e156426e8cd50c3a188415285090a1a146c530848f099a1e7c3cb823d13ee1d8c3948a4f0f4a200465286b717fd1e76103879d0faf071421c479d911221ec43686991bcd1bf64c28961107224ec2ea8884892719f41bd83291b26286c2da80f31bca124c37b86fd14c6202c02b89e08dfb081c1bd86fc8f3729a426e840519f51bf629a8df908720fa432b46f78cc21a9c55f40578652202c02b8c2e8caf14d446188c1116e32fc26e840519fd02be0e980ae892703cc4c2898312c220e449d895109ba3354202861d0c4237ec15288bf0a120eac4ee8d7288730f043ac875b1412267c5618334823f01841bd8d0b1a0a018433e837b0d2a177c08f440195ea261208fc06106f6174c08f80230d4a100440b88cd11a6235c46d88d1094e237a200cd9f0cae25d44b98535040e193c39c8ad0823f367c2e9811f11ba235c46d840111a1047e2e98d9f0b6a0dec32b8831126625d44ac8973129a25dc66a84050d3218743108de7054a22ec284811f0926220208fc67d06f60ca46c980830756) (ReplayFast.packedGroup 6 0x1e9408f4175835a05d2019c53500650c0e07a8c12806700cc440873f111100ce3ce803312ee0c0c65f433b848a188a181c97712b224cc41888070ffe1d8c3a789c1177222ec5fd88d701e20e0438483ad004631ec65284ab12e500ce29a879d00fe009401983030e7e0b8e4c4867b05c50c0e2cb8249015e044c0a087890f4a008c38488df0a2e135c24883030a9a12a42ef847913890b8e46f89890702050a0a0c6a5155a27f435d4033804a0ccc18885831072250441f89691186050401184d7092210044c4892d00662614181840d06760b8c3a3899f19b50b8e1888ab5107a045408b824105c50cee06f83e714610b8e17186c505f607343b483c5080e20ba181c4d708120cea019c67b010618543eb856300660c0c3f281ed18760cc44df440189ae32e45c380af0e921d643c487a51002100241ccbfb175520861918b169027283c5dc480d8b9a2c6a3edc0f10702054a3ebc409000d1eee41e8b151af21af23d0c46b08de2c544fc86bc8c570cc40b6862b00211e7601288f10e9b14d43a647918bbe2c6a3a6c02511f21cfe28b8af08e6f2704374470981e20e041918d7c892b12544ce41418d4a1aec0a088068def092455646f580fa1cdc17e444984322a4208fc535023d037606e8aef0781017628a8778806701740194097812e1552200c6bb0d7a192c35086a30c422ff40dd844880ff13b403f41b5849229a203fc07f004a1004490888309de253c45188f312e220d449b895d12fe148c32b86e91a9e07040da87ed0ff2036c06489b70ec60b8c170831b0d91153e17d81c1078910066fe84d50a9e228427784008a9f01fc26a802509de153c21446b79aca23e22a7c54f0d6e38044a646b7838a146432b894112aa14d4248811f1972240c3d287af0f4e1a843518a090ec626a435e83c50d6e12a2214c4d517422224214887a8a9f071447388f111d6146429a84910a9e240c3d287af0f4e1a84351823d14121d8c4d48b150d7a0f1425484050d6f0f6c62f4657938e1ba22eec03700720d5203fc4ed00fd12ae58683bf05f62d2222bc169031d01fe0bc80250d2201fc47988a3124225c42778bf1092225fc22b88d901e2136462283a909560bd44858759072e0c644db897b15f6001c4be44d9977a0d441a58325002a08ac11888bd12f611ce17a839688af24dc4ae8d2f12fa19ec2e384d880ff13bc26a807f1142100644d8429115101fe277869109aa009403f891f123210a4493407f97e213bc26a85dd080203c403f8977197e201c3b18bb911760eb45de834b06a20c9411587e880ff2aac29a8429197225044c48007130a115c1d6807e88af10a44b4883f1282124429a8bbd06960c8c192802312221f946f6893f10e6005c08a855d0ab62f6a200c33b08ae235a19dc33b11a210a446f433b8a6a0c4457a8639128225a44aa84731312001c20085c70675001e33d85c1000d18e601b889f15ed177647885af95ea23e22c1cbc7177106a60d483ba889307343698cf117b2153422484a889b30c4434c8bc917f6155c37744ad84620052255cbb9188911ce2028b8718fa2c5222bc97717f6201c65f44298a6a145c4398cbe867716f42c187470ffe20f412d86bc80ff01fc46140078ac60ba42d8800703ce2eb2182c16d0182062c3308c7885c70d5c1ac8115101d096e30d823f0b5d01fe2de83df05ea080c1df87590eb62824527807f18ca15fc28a850b0c92380a0e9c2450ef104fe0b68ca901c7198406040af936e28245644061846208743d6402581c61774012405787fe00c4260402581c602bc4c0884500c20094190837301f20d341a581f30cfa286c21e85b5130e26345bb81430926262c46285590c0a15f461687b50a3e1fcc6ce888a804b01841bd867d028602bc470867d01c60dec455805715fe02bc494888b130207144c5867d01c60dec50d85b500c225b44a2884312ae137420285d3130e2634103851f03ae030c0e98045004a2cbc0a982fb05e6041409f8739153608f430185fd1026134a0ebcbd31409074e103815502b2355408281d7012204fc39c873f153608f43c886d70c0617f42698c61102504fe50383350fda194c62040578cfa0dec0308b77015e22ac470898b00c20dec07181d3008a19f450d85b5130224a44b6894512ae1374202898d0ba6015c4c387390e7e26942ac8207047a1ef436b87f304ea2a6c363859f1ab20bcc301813e83a7038c057837b0cfa074c57f895683a7038c03080af130210144c688e10cfa0dec50d85d3130e081c26e80f302b2074c4228d55011e0b440aa81050b6a251442180570e721d0454d823d0ee6180c2fe84d300a2204a02bc8e10cfa0dec50d85d3130e081c4228ad1066a244c32680571bce2312071c0af00c2038c12d843511c1096e057806112f2038c4b1898b06f619f469b8987128a210c1a9825b008a0194182895684b7018405780e306f619f4131825b0e121a5212dc0af12f20184071896313160dec33e8d37130e0cec0f9820d0c4a2312071c06101c6375403080e306f6096a071c06106f619f45bb80af130225e403080e305c62f8c26b8457004a0dec33e88ab1316195c4ab84d9020a054c64d80c30851115e5f1898b0cfa0dec0788c7716ee07cc4ab85d30676261a171c0e3015e25e447080af00c20dec33e804516ee0dec33e898b128a210c1a98957060a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e2448782210c4a2e240a5805b0fca0cc40b68a5884431a1c42082210fca0cc40b6830501821984543411f8706237c16184b514861f9202ec8c30a6a25a441f8941054a017432785db023e252a0e1c1c5186a266c3ac8761141228845eb86bd03861a8416d827a85a71d8c3a1875505a511fe188863908fd12d607a8d7a88ff14d4248840117ca1e8449f8115100e0f3c3b187430eaa272c06f82d280bb100408b85350f4212441888639136e08f450483cb173e2c545eb86bd047e1a84351861b05b616741f7847f12a6260c1ef805d14b90a9639c8759135a329406582a488cf037c1f38a9708cd01d629c807485a71a941e082d315a112ae06f83e708ce27b4258449583e62d62249c0cb0929026e0e683c501361552233c0df194509761be8a4b14861fa447f825c8863292c52187ab0fbd0e560658c6686c32b443fd8be485c711bc23686bc854b1ce43ac89ad16b20efc06f81fb05f20bc4365426d8442084c3f041d1828e0d3203fc215044a1f82019c02500fe00cc47988a3124220dc15282e311b203e44bf83811a4e25f40e888bd072a34241b0897a83a3092407c883705ea2ee41cb87570eba25ec2fd8b2d16c607440f9894f0b7609b21b0c97f12420d844a78b770cba196c1a584bf074e142436a890a86c310140da8ae50f8e1efc29d853f0ec62704614854f0dd235641b042e3854a12940198921114600944798835126e25744bf86991a5e20e45fd87f9100e2b2c37486b90bce114c27a877b0a4e343c06c42a580662484451802511e601fc4b882a511b20e0417184079a4e25f2171c38112fe092417182a7072a148c36a890b06460e9c1a5834901ca03d432a43959106311407884d885c725fc45e8bb90eb21d6c4db89c1155a1ba448585230e12220a152c97112fe1a6449088a311e624dc4ae8bfb1a5e0c443fc88070b062b2c37486b90bce114c28886c30f92182c62f8bdc80fb062c0c7807b057e20cc296403380fe0094019807d11ca22544938699054a19ec0a1838111960c441d082e3097e142420383951246081c0ed4395898219ec2e0856307e21854594840919c10b8e01288e50cf6050c1c088cb0742249c18886990a6a0b8c491839514121aea1cac73919b50b8e24f849d0cf620942e08395096a0fdc1fd871d0c1a352c0f38b28854b01f4019889500fe0b8c46580f9124e1a6449282a5097e009421888e484cb2014401877f0ee20992218c509124e02be29a8cbf015e201c3f6874f0e490a961c080f9124e2094334865b06960d3450e8b77087a16d449184930ab20a92171c07d05c622521d0c92701e60e8428f88748743030c5b542e3924e009447282e312490e562628a510a12185420342e3997e27f45c3426589ba16ec2028d46829b19a424f8061069901f603e88a9029a06b4435414d804a01f444888a90066129403f812902f232fc40387630e861d3c0a6870900462a3c1e0810503661f6a0a6c811112e223c1888335156a2e7c4d680a583be0454379407d806601fc012807d014a05341328759141232fc1718535015d09961ca8c3510de03e41c08cbf04ca201c011874f151e0fa41e0439591be22246f780f90702099401142c58daa008a132ccf5154d053647c81ad10e1029603e803300fe00940a682651bee01fc03e802500660534132869901e605e45dc80a5004630a41df8ca505f60b141ca8381075a2cfc63d83510cba19a45bb8056872b0c6440b88d30a8e14d4372880702821c2c395874f0eaa090454783890716045421842c5895622b446083811a4d029634c8709115a32fc3ff89c114c60eac40c80f3014a12fc26085090a5614a46e886ad0d4e0a742fd862b07a201e401882cc814b298c1d580f30cd2198424e849f073a0f544f7807900120a741d180a5072a0b142fd80310c861ab2132c8df05c614d438482490282008a0a6c81b11ce23b440e88f9118e1a641c08c63100e1ffc3b189c117720efc6528c29115e0bec6848b4911e901f6012807d0a9a0c4401984a502521cfc3ac875b136e267c4e085dd156a2e7c66d8241170e278c19a86fd029a09940f983a1125e119a39fcc350ed222222a6c81b11ce23b447c85d510e10e7653183ab0cd2198424e849f07aa0e744f7829d001101f601980f302f2129403f802502521cfc188807d0eb21d6c4db899f0bba2ad45cf824104ca0e861888335135a08145c7426592821a64610407d862205e45dc8769107e25a42a6853500462444352814118520f041df8ca5100e090413281cd0e861d3c3aa833d074201f455a8389071602cc387872d0863058c21882908ed30efc69683c08a9b153453183ab177203cc0bc8333094a210429a8769097e1304295852911de07b431583d1182e255426e8cb912591da64208a63075603cc3348661093a127c1ea89ef00f2002414e839d07460294413473f9036239c47688f90d3232fc29a88070ffe37e43b189c1077e329461486b10d5e0bec284851b0a1a2d2425f84c50f9623d424e85e507ed1b1630782cc8a9b2ee41df83c11a5a230a255c2490a6a05020bac39d02ea0e8a23fc6230ef21f5423f86d2835b07140d64033806637f2203c9271166257c3584401913e215a08fc4d7136e08f450487ba8067341403f8033038a1e7408f8977035b0f043ad89c114f5047e0e2851901ba195c1718535015e) (ReplayFast.packedGroup 6 0x30c36881fd16b22b043a083d907be28844ab84ef023622ac1c1827d00ca11e4157815882370bec08d4157804a017447d8929131a25e44c0851712da2514421898702ae066c3ad8747194a06143fc819d8e8602665ac80991359066e188849312da2514421899f138226845ac86b10d6a0f6422881f30d361a742fd877b0b2a2bcc589418593022634652831112f2145c4b6894510861ac435a864b0d361a744ce87cb08a226842548747030a1e4a0abc3110a2e25b44a2884302ae22ac2ed8491133a066c3ad899f138226845ac86b507b207cc5a5419b8a2e066c358869d0305066e65287ed0ff226dc0c2c74301322d620c1cca50a2e1ad46a0860916aa0efa0abc3110b05026600f88570166026208dc2f30d1103761f880dd15bd03de1f88b6701bb10ec26040db81ea1f0a065c50309fe20cc5c280c1052a046c1dd40a581ee28ea04cc3bf078220f404c82d509450176012803300ba20dc06580db11b203e41be8d9b09da22e40528157097e044c06e41198c0a33f206dc0cb00ba25fc34c802511e600cc18884ed070622e44be80db0e721fb462c865b0ba1036e34c89b71412061442b84c70995032e02e897f0d32248401288f3006625c41c180cb11b202940cd87ed0ff21fcc4db8a090ec61e3426586b90a7614fc08c8d2712fa361430e84910d3220d449b895d077e0f040c180990a461b94515819d07ca036c257419d99222b3a08cc8f3023225c20cdc0a507061ba456585230bf6220c62280f114f225ec2f082270b1e061e333834c823313bc4a78bf109aa02941c18699033626dc50481870d7225f430d85cf0cf60fbc2d5823f04a6199c2b18aad050225ec485801507be2a0c38480e5117a220c1a68a790c0a148c0f9811883371a6441a895d02521d643f683bf07821ba456585231106311438481cf0556242c0ce831917522b120c3c4ef129e101426a84910d3220d449b895d136e08f450487b30d72361408b81150306148c591865701b60704567831b1369060e41a895d0252220c6228709039e242c3ad8319155a166c37340cb8066017401288f312420e0c4bf8971106a24dc4ae82630252060c24880cb080d060e1888699106a24dc4ae8263025213542778bf1129e1244065897d0b9e19ec5e485570ac615dc37786f10dd625ec28885210e8627343f98d5907be119c36e8b59072a32ca065c69906221cf452381850e721d643f68b59135a060c56586e9003e032c288852104221e540ef86ef0e9e2e7a0c2c311136e282436f8b9f0b361ae20c1c3c1039e066c0ce89fd1569055e1be883701f2366c1938325002a016c2ff415384b61ae20a2c32701ca0d32052c383058612d4521801480bb00cc02e80a5104a054c07c837d1b3610c427684bf1172052c089865d01bb051406e41538066017405288cb004a23941c188b9022613b418888250742055c03285e3153e32dc1b281591aaa10b432d892302ba0c2c31a84bf02a615bc0a281850595055e02e80a51196009447283a100660e0c27689270d32246426e85e11436196c25f85090a6a240c1f4840082a7249c45989df139e29e2052c05d0066029407c837d09da22e4089814b0cba196c1a580dd028a12fa0a5c5e11439051603285e3196e061c0ac411f844e09fa052c05d006613b41c188b90226029446f8cbf0ffe270408f80650bc62a7c21687770cb618f454c86e90fba142456c411f997e1ffc4e0838309da23442f08b31143621bc32d80f306dd029602e8033023e0c440528699070613b42f08a1b0cb632fc40387ff0e863432052c8b902260e0c2768989014a01942f1842d0c7a102c14281f3047e2d6449c8b9e814b14d44b4883f1282255426e80a50802193c44481050eb203cc56b8152823f017401988b9004a23dc1c1811309da178450d8abd0cb2196c0a2811f00ca10b41b2862f0c7a18d42058285149a09b42b780e70bf212fc5b78cb6823f14d447c869911d613745da887101e612fc28486e90c9e1fb201fc0f9072200fc24f80dd869a089c6eb40a58802045c29a81c280bb00cc02e8383014a235c06e84ef00ca178c08f40dd80ba247c4bb8033014a235c65f87ff138209741c1894d1662220407883ad117629e44b985db044e0d34333858f174618dc02d8286814b017448f802511e225dc499883102520c440d68cbf100e1d0c3a789ad066a0d5c0528ab480bb37ac019805d01ba2bd42f1806509de0e0c46f811f93321974097827881bb2bd406e805d006601942778383004a23e426b84010c6204140aa818302ad017602e8d9f15ea1d3401988df092214d44aa89691282047c01189110d4a0c646f6893f100e21cc08a81170eaa14642858ac5071617c40b1871117b1047e248853507061c241918a150ae21bea02ec0dd0e9a00cc6cf847f15ea18c420480230756017206ec0dd1bd5046611087f281bb135c06e40e38fda1fe450487630232132a06ec033023e1d3406e8af501c503760e280dc81c725a441f8941004a00cc0a5874d0706222423f80230802041407188c3054a26dc11e8a09173e2c545ef823f0806186c2ce83ef1295038e4208687171205540a9805b0a1e1f9414a833102da038c1d142218f6a1e3467384a8829713540a581c50d6e037408fcaf5023d052e27784290b5e2bd45f884ef09aa0e0c08f847f0802017401181050d0e)) (q (ReplayFast.packedGroup 6 0x282448841cf875a0d241a58bbd005a08643f24185977a0c9460a87e480bb1294065826b02fa009443384e5039625a44a0883f0646017428c850b0a2a22241d48281177a0d241a5802d01861f940e7868711860bd466b8b07030a041447c867d11a901760be802510ce017465787ae80bb05f4012805d10cd0a0619183a918220d2213ec3a7045a0d220bec17d012f025c28b87370f4d09ee065826b06ea05f447c8535194e1fac13cc9f91585061627287590eba0614381804684bb2cac33389d6808f03540234185941226dc57e825d0c9a0c7418d86b90d9206120bec02502f909b6419878a84d7009442688df0a2e1a6450b88df012f14d440f407585860dfc6bf8bbe80db146406881cb09ca30d404b87611442072c272807500d909761718afd03a2193460e41cf83960adc17d8b0481f703ec3d640978eba1d843818a21012e04ea03ac53900ea240c3d389a916b501b6272855500da1d643ad875d141226a438184e5006a0b8c09d84b118620f240e74253848a09ac096835483a3324457e41cf8832120c3c287830eca1b8c3508c4c83870bd455d41c186fe1d120cdc32106ea0d2a065c0250196214c490891f09ca0af449341838a6a154a0a1c56307a6361a077c1090da1032e01280cb10be25c44bb869912b224cc4188c391a721d643ad85331412267c4e086b915961ba42f384530dba1dec5db814303f6082c07786d08287035c3bd87cb03fa083c10880ef922e031466e40d7840e07fc3e540cb8306032c4bf8699106e20d449b895d01ae06a40cd88a30bc207046128ae7178a26b401181f30ca223cc07788bd060e03244be814307820efc0e381b70dea36143ff880313821dc45658d530bf615d40ce8ce312f5050e34c87590eb628244e08bd30d722b2c28885210c3a1f2c107814281df035c0e089ad11e60de433e8bc5062a2b9c34c8835126e257410680ef041625ec69b84d50fde1444290877b1a821fb43fc8a090ec61b6c26586b907820efc61382d7038e1afa0e0c6990e722694504875d0fe61ae41e083bf15961ba416b81c7036e114c2f385111891066e0d48837106a24dc4ae80d70a62066c45e8c2515ce26b401181f3040e23cc4bd81b58ba618542c7865f033906a64418bf30a46195a0cec80b06121bb20cdc6990e722694504875d0fe61ae41e08c29188e2b2c37481b70dca114c2f385110ec9032e0658182830b187c3bd4047808e04ea0c1c02510c205f657a88668287267c5e983370a2230da08fc7710e09046e088840081df2f145e08ae681b3178c43f40cb8396035c1e08cdd0eb2193465d40c98b9e095c56640c786260b4a059c5650b1d026e5c0819500f21f8a02ec4e503962802012c02500ba21144c0892911f6263400c809b09da03bc45580a911c20e0450e8b77028616d421e89571316261c2ac81b50f8e1efc3b18a4f03061df2054c02500ba23ec4948019013603bc45580a917f61fe2054c05d0136263401288fb1252260406580b30a3e02a444540b3925223ec06588c5128a210c53b86b10d6a244c34b869b0d3a17ec08f88ab0166113422a80c91116071461a875b0ec21c4c4cf8bd3144205f406c80c70aa206843868164816725b44a288430ef606143ac875b136e267c5e98b5919b607cc05989871652262a064c6030192261a065c311023e160c45540a980ba23144c6802511f624a4188809b09da26044b6894502f203cc06585090a3614344f584bf02361d643ad89b70ea2267c5ac81f30152244c34f8857033e1aba054c84514c60eac1ce80950f8606a4054807916bd046e07984ed097e123c1888ca50336244c34f83bf0d5e047c455811b17f617a4377419b94c62b5c04a40cb931a23ec494898114ee1ac435a89130d2e1a6c34e80cb0c06047c4558cdb134a1d740c2cca502af046c1df411f803203be1c185d0819723144b68945130e03243e540b386222bcc0598bb081930eac53185fb01e613b442284470ba628b41fd87c3066227ac065862a8137017400c898112f2055c47083810136135427180ee813701744c08929004a23ec4c6897902ae238406487f714421fcc3c687f90ec61fb43a889b70702145c00c896d128a210c08f89870306231404d89130e12222c0e283c705ea22ac2f08b1b0922265c4ab409b8c0a329428b869f06322be41ac809b07120e2c17886cf051a0aa405b86c907ce08820c1c18301b70eb406d8a4318fd047e3fc8763070200640c288c5023e244c3848323111607141e382ed05ea22ac2f082271a6e0744143411f8ff21d8c3f689b706322ee41ab83bf115608fc17685d3023d061611680db030730d444540db81e2359a064c3810a2e1ac434f89130e12222c0e285170d621a7c48983230d3a1a6c32586b512da251442180db0eb61d743b089a913422cb45108b5d004211442aa80c301921b0c36e834b069a1d9c36883a7118a18144c383eb044e105c20c8bb31155036e28b86b10d3e244c19186b50bf61a744b689451086060c1e388c505da0e9c2248a4301b60d2a0abc05d12f2260426b815682b317642ca858f07ea30f20abc05d131a25e44c085171252009447d815702b21d6c4cf89c113422d642bc86b482b325b44a28843194a05643f687f9136e06720accca50622145c255849312da25144218d590d621ad4325869d0c0626742b986dd077e) (ReplayFast.packedGroup 6 0x2fa013c229004d06161bf8184855f0cac54942ab8cf21a02090c32d02410aa633a8a6881f70eac07d42a58b7e275214ac5d914050a4e2df8a6c851b07ac42b42898cfe36ca097c12f0e4d0a061928c8084ff0c5c19b409b88ae026a0c3cad5151d017e2ed837f044e02ec0f2818700bd0746202823d05120742086c1b7021909165818b268347336c39c89b7173e09145ee86bb0d720bec0d187d284f70f041df81b7038e1bd2136c7ed0ff228243b184cb188e30a429f86ce82cf11b40b3426b8d32076c35886510fe61ed42bf425388d611bc23687b084831dd4403841f0992132a0a9c79f13ee1d3c400815306a9085630185fd18bd08063688d7683eb08ac5bd41ef83de1d720f8c1b7187d07be3818b2d17ed059e41c88ec81f718ac353801080bb22341d68bbd00ba0d241a8832501f5048609081670181079668d80ba80cb178c4cc80650cba04bc15841d18f7a15645ea8b510dbd06a630187b8833f1444358419791260ea44354061844e01820c5c5590b722fe206ac67f166501f642883a71095017602e821f042a08943d1405d911a08ac10c87ac808f01744bf805d00fa011c479407d80ba129406588d900fa009443081a90752242c0bc8699126e257418c80d50eb21d6c4db875113822a3c62e838b0d621abc08484f90a4231b206ac05d094a032c46c807d004a21840d483a912160c6406a88bd077e01cc3a38b4480e71a643a989c1158a0aac357404780ba011c45184a5019623641bf802510c201f40d4817901aa22f4190867d00e61d6c4e08a7912f6089c0f88d6a80e71294065805d11b201f40128861008e228c0d483a9121605e434c80d5117a24dc41a83bf18560bb417882f90bc221fc26a818b03e629ac11380b112f629e430287ed0ff21fcc50487310f6a132c35c80730442160429085ed0f7101ce41a895d07ce0f8c4da8073051a0ad20c5c37f18ee09fc1288c4280fb017403e897e81df2fcc1e0407d80ba011c45184a501962364012886100ea06a2023c05d12fe1294065805d11b20094430807d01aa22f417a893712ba1a640d483bf072e05e41d487590eb61d744bd8023136e1d4450489c10e06132c35c8d9d0dd235042fd86090a221d9436e85d30102310c0778231002a02c402388f30632317463640478e22008c49b883512ba2f8c26a853f18da058c18f838d0da20b64023810d838e1b92077cc77165223cc37b897c81ab0eb40d4897e80fb017403e80d5040625ec0fa8201094a032c46c81f317c223cc4bf82f5004a01744308937106a25741df89b10eb21d6c2fd86010c1226dc50489c11652132c374897d09ea316c07786dc81ab01744bf805d117a129406588d900fa07cc5f088f3004a218441a883712ba1a640d4817906720434621801516f601e401180d50dd21abc28485fb08ee065416682cf05ba2b82086c02500ba21840d481790d3222f425280cb11b201f40f98be111e624dc41a895d0106008c18c80d5021901f625280cb00ba23640128861126e25744bf8699035205e403e8023032e2ee417a87590eb60e5c4db8751138225ec37486af0a4214442fd85d30102310c0cd88f30632062a0cbc05d094a25fc03e8023004a21840d481790d32032c46c8937106a257445e819f1886066c479831901aa1ba435785210a22065c49b883512ba30ac6148c47145617f44bd85d304b903563f680d5136e0904556419f80ba22f4252897f00fa008c0128861035205e434c80cb11b224dc41a895d03ba08645f088f306320354086c6e90d5e1484288810d032f1d644db87510317067c547410d8bf624dc41a895d077e30ac6148c4705da28ac16385fd03de276c4bd40d586321a643f687f9136e1d445048763151e2c3462e8ac50716132c35c8c47016e17bc27e8bd080fb009402e8861094a25fc0d481790d32032c46c893712ba01f417a8bb9072e1d643ad897b136e28244e086b90dd2350435785210a221d942fd87cd0ba60204621819b11e6044462d833b06a9020610e8aae80fb1294065805d11b20c8c012886112fe06a40bc8837117a020c621819b069e23cc115801502da01f40d98111021a04fc284808101a904fe0b68d1f1b4e030403d8661094218aa086c025094a2a8a06acb07026a09ac52986fe8103129402e8837004a21844bf81a9117a032c46c81790106310c191834f045600540b6807d03662a8c012805d10c20354252897f035222f404180cb11b20c8c0bc8c43069e08ac00a80b1194225ec0cd88f30d3224dc41a813f01020f143ac875b0eba26dc50489c1165a132c35c86ad04a62bb42fe86030c461de43e787cd09f61b24648855d0dd5020645e8083002a05b405888f3070e25fc0128861126e20d441b895d05da0bcc17d810d13821ab42fe818b032e0eec04082e503b209b40c7418b906a257437281e50e560a4a086c74704d6074408686e4827f009402e8861094a25fc0d4808301962364191817918860d3c115801502da066c09f839b057e062c0d3812484d71d1c380891d06a9079649b883512ba1b9440789b503a232442ae81e50e9505f6510846880bb12940be827b02fa0094433805d00db0a0461c405d894a05f402e88a9004a032c1358867030a01b4444418587522baa02ec025094a032c135817d10ce01740368889052a230c1d68185039d0a565dc82818eb2))) (q (q (ReplayFast.packedGroup 6 0x2d0c0ed85fd09ee149a0a4c5bd07ba180c0a441cd803e073404bc8d711be025c46c41cd83c6007c09482150cda13c40e6421583c60dfc00f804712ee25cc4b881cb035a220408c88bb043e0eb415e41e38ce2078a100cdd311e5078e00f804711ae20c44ac8933129a25dc4b988a112e2014c34c84e7048a22ec0f188f104b6085410481f90213072c5b98d3919fa04242998200842b25c402989770b7a24cc4ac883101eb072c34c80f51a7233f459786b90a66085215ec35106920c94130425d82220b4a12dc0471b6a2532122c60518d5078e00f894d09ce25dc34c8c891b5222020eac6051a6507361bf8d02837704444db82e304b60d520d1c01f037a31dc0618245027505462b28b74814b299c0528c8c8283158c2df8b290b1a0a2408bc03107a1038e35282bc80fb169435c401f80fa026400f40c783d602a2057c69903d6336c15f87390ff2201c4db8d5903460a3204dc30511ad02666ca8024803f01f4433884d003e026c0f580af10c2026465f80e3100e1ba43b18549078102be4b38848803f219c42681eb008e217c430853509d2216420484d50136212442d885510121a646888847013219f41bc80af0b42218c0dd85db1b622a2c43287e3080a02c4196801f10a205b451c810509a627dc486401f8a6a07ac5f283610c9e201c39c80c7003e272a04cc84d03d6216c42a8809109e100465f8117100e1d8c3a1874f013102be34c81eb008e217c430853509d2102426a867d06f202bc43285cf17ae095c40383ef0b6202fc3a1861b0cce07cc3708653066902be023885f10c214d4274885909aa216c42a8809080a16dc28e8cd50eb21e943f68621194a05445a4409b90ce0504131884d03d6011c42f885b10aa202412e83850cfa21842ea884703c602bc42c85cd0136158c55982b90c5a18346df8c550b56127429481bb0845026e43085351012215442d85d5108e098c4318b9306c2214419484731096020c2b481cd087206ec6df81d5036614a41da809a815f202442a885b10c21754423867d03d6011c42f840d015e17042b182d70a5614a46df8627081216aa16bc5c10cfa07ac023885f0812158c14485ab0376189c25f84c5093a0fda0f1c80910aa216c43085d5108e07ac023885f015e078c42c85d905ae14ac2948dbf0aca183455942d7852a044c31a825483c702bc2b8886510c216ec20681eb10b62154404853509ba3354327861d0eb21fb40f1425d909a050442d885504ba213c6978d2710c9097642681410cfa1a542e980af90c2202442a885b0a6a098c0f58863172602ba0eac32907562e545ab8dbe839b020c0dd83ab0c2e14ac03d813f032606543f1816907f236bc0ec41bb81d603f43f1414190ce21340f588610a6a135442d885510120b5c2658807100a1d8c3a1877f1a46329461486cf0df226ac66484cf0ca612645798334815f132c21c88070ffe07340dd87631382312a03ec305015e0e0442f886706ea0e04427837f109221840ea8863067201f4634833b109501f62e9886110ca092419d884b04ba01f429a8140867737dc5dc4339870203fc0d6884683ab0754430431d827e03ee295852901f5075642d88551012070665f80f5900e1ffc3b189c11a46329462540af815e03d40e084ed03aa009216ecd37044e20aa0eacd2703a9070618280af01ea23c43398024815f03d4182885f10ce070405788490bc21a54430865d197e201c3ff8763138230d442380ff167e20ac1d682271ae10706057884910ce21842748859197e0ad43ff8847138203fc0e083ad109629e443182270bb62a2c1a680e918a502be433885b10aa202443080af10ca32fc40387ff0ec627045dc8c29194a348c4258b4918d2218a057c861109e0b7418e865b015e142428f84bf01fe211a18ec84f04922bfc42c8cbf0a6a099216ec4d509d2216429a8cb881eb0c1418e80f505ba13b41bb833885bb228416e89750cde009218ec0f5060a217c4338849086a19f419084d510c21c8c18e833b1552218a07ac0f504c60ce207ac0f510cd0cee08080ed0fc503d613180f5067319c401940f581ea1a64190830510be215442d88650cf6364c2e38dd510c204bc14484d51abe14d418e886318d2158c42585ab05ea186c3168627190a2ca42c683f7100e1ffc4028231096612ec1e884f313ea1aa428287630eaa27043bf834b016221441d880c102f204141e184cf0376194c35786b1063f114c636431d8a6a1a645da8847167e0ea41d688510112212a07ac66f004a03d218dc5b90ab215fc3db86b085d716e417540f58cde1a64190830510be19f407a8847167e0eb44258aff10b221842dd82eb10c6174c5f184d517ae101429a880504ca1dfc11f8d1509a503d6430851f13b100ee07a8231069900e601d80390b450c16338804685ff0dc433f8d8885c719cc4db8a09193a2d12017c02f17450b7636c896285b719341ac409b8106026a02cc37900b10b5e3398838828719fc0a1406586fa01920a0c67302810abe33f82ae84fb0c8c13e42ab855634ea16ac6470a95054e339815285a7137c48242c78cf21a0a04dc3ab013500a60d7802880b319fc02c42c38a1a2cf20a1c5c502850afe0f58bfa857b07ac17f42b783d6266a15ac67116610196277806484cb19d4132403f86fa00fa158c6750f3508a61d58b80812b020c04a40bf8b96) (ReplayFast.packedGroup 6 0x7440ea82bf117a09ac18387390eb21dac0968bb7078210843c381c7090902be0f58c2304a6201c3298d18800300d40f5801f0002059c057893b11ea038c15540af83d6059c34c80af00a6054c0a4c0e302130aac47940e383d6096a057c1eb02ce24ac41480af11d5000601a801f03d600040d140918d3210142dd81f7040a138402981eb07822dcc3ac875b0eba043c504899f13821dbc35c86bb1b0a1afc56584210c3a14ec23e80d6806f1a641e08439166e2cbc3ad853f0c420bec4cf8bb70d9d00062048035003e07ac0e68109040e1a6400f81eb00a6138400081cb187234e45b987590eb611b401b83cb163d000600f8053040e138465685bd029219f41a98699094a04a441a893712ba073c10a81e30002171c14480910046038c56885570ab61ce429384f51805024644181f9106a0d4c49b80010a121a646f388bd106e16f40a4832903220eac09f83b7076a00540478079012206540d9819c83f303ac07e8014833b081c1e08b2f08721d6c17987b9138235620c8c3290b7a1a646f3820706a6098c1998835126e20dc45e888300022e541d580830a122d5c674807b0c2e064411c803103f2119433084891015064630b807b075606741678b3907320bb40c881b3165d07e611c803113a1073e2708835126e257410a897c830b06f40678b4e806b00d400f8185037723e4088840f12fd061601a88df037622a468e8955003e25fc0e78889030a01b20e7c01f0a6a13840bc80631312101428e8759186906ee01a8955003e138468e8053037623e4088897f04ba227c6a241bb806a261446f81cd12fe007c0e58375064225542de80530376222407f81cf18ee230c0f981c185ea2cba0ddc01f039616f402984e1081e0414175815e806b00d400f86710347096c4bd408d913e27e43fa408992d635d2024c25d113e02341348354807312f44b580eb07a100d60448035003e00e40c3811906fe012426a8d2719dd061e322825b114500e600f8039113623444a784df009100e600f84e10072012408cc8c711b201d6088840e8093007c024811917e6072c03a88f3075231140888023030e29e208cc64504b604620cbc323023f0ea459f411991060464622807480930dfc0de85e11aca23cc08c811116e622f40228a7e8073228c0e585590b6e00e43228811112e22442708111080a33f45c18b730782180c2fe824b049a01240278759047a14f2044c0891b9a007c084c25b129d022601a81cd003e102408484e1023e022419d832106ea065c17f80d500c6095c0d78b3f07de0ea46894197914621ac02e8b3f14f2065c58887ec8113229c46e888712fa0de41908b3f07520eb401180891181047e0bc811f00c63594451411f9aca25f2084c01f0cde042419c85b70ab219bc12d82e11106075407f8cf68213007c27081091aca2362084c01f09c235941ba8179003e138445185e101ea22f410f8a7f008a068a07aca790ff21d8c0774035806a252449588290382253a01ac035003e0734133805304c61a642048645023e13840a980f503e6080c10481f902120b5c12e88d91106311445e85c701fe0d3c140866705d1042641d896512fa042447b415391ce097449b40f580a616f432280f50b8e138434c82d7022209740dd8b7302a620d43ac87ed036e071c61486af1ab2180c62487b9092e133a16bc25b11e503d641d8965127a03d44be411f80a613846b288f30222047a133c1cd04ce007c16b833b8ce20ce612d88d885af0dd4190801f05ae19c400f8b3f08e6096c62242d78ce2096c4414267803e05e402984e104ce0b5c175c1f303450b5e0de85bd00a6057c082811e84cf236429a847082bf19f4190837506d608fc1e0815f04e100d600f86990cde00d4133892b105223ac0888c5b0e8e26dc3a489c10eb220043578d590353311c61481a90995099e00f8db505ae23ca01cc46f08da19dc47640358d320bac00f81cd006a07cc01c88d1116e0c845f08d5d074e21ec4a78def0045047e0de8b728073007c0e680350d320bac33783390b7200e400f866f0d3206f408f8a7b106a24dc20284e103f208240de811f0d5e356428985790c061dec34582670d92042c268411f8fda1fe43de876318020aa201ac69905d600d446888b7129e0c841ba853509be2ed408f887a806b1a64175866f006a0ce612d82e191b2220c622832106ea2cfa16bc66f04b714d469c411f875a2cfa01ac5b90072138434c8035079224dc28f831a807311bc66a895c806b06f42dc85590cde096c01c811f006909ae337823d0f7a09ac2cf861d0a4d0afe1ee8603089615ea135c4f5092e133212dc40509c2014c2dc8559037a2cbc17982fb04b6149413586ff0e42327c09c827104861f9a135c66f0f7a28242cf861d0f72132a12dc1bd09c2014c34c831b0dd20f843f687f90f7a1d8c36d82a905c204e41218c04839b0734127c1eb0195074634c81eb03b61ba432981d10fd904b620285b70ab21a640f580450092013c142823f05521f1c3df87c50f821d0c52789c10efe200419e83350afa35646c2812d062a180c29e40af9a5e02ba000c5bd040e076c13586e9062a0c5c1f087f900021d8c394871f1852093a10ac2070b7a05240298cad03c6198c2fe81eb080a085429384f5146908562de820704d607ac0ed86e9062a0c5c3f68901047a14ec26641e38ca6)) (q (ReplayFast.packedGroup 6 0xc5418b853b01a627043688acb00bb182430086dc80a31a643a389b70e921d4c4e0875910020e2c6ac8acb0dd22c9c26584fd12dd010610181c0804f30a404840218752279a000c01f00020084020895512fe139c0948d1d004e23e408d811111be227c02f823f06a9009e68e897f0a6a10244aa84e71b62009c4c44041804222a400f802112fe00040368d1d008e25dc4bf840912aa014c27381cb0082262433d85c10ac616c411f808b11f204445be40418a6a34744aa84e7004f193c6a140218002007c0968021004e008c02080510c8a02bc12d85db126e23cc18c82ab168a23644db822706fe1d645938883151603fc074834d064a0052020c0270bb604a433e837910fe021c0a185a109aa333405680af008230e43ac814d1412151a020c1290bb6098c41a88d9029a059c61583c1077e220c0e382ed151600540588041117a1bd430a817d14e20b443cc8dc300d101060a683c1038e0efc6158167062620d434c807305e21ffc08686bb0e1614ec0b187fd041607ec4da402780ba176c09480510176072c071808d00be089c1bf802700822d8c0618cbd0c6e0a1c022813b0e0603be3ae8c38811b191434c88c7022214d40468bd6804f176c02f822706fe0c8c020834d0976009c0768591145e0f5a05dc0510c8a02bc094893711e6044415588d900be02ec11f835d0eb102ee113837f06460d241d480ee80bb176c1bc812f1b62333412d805c815b176c43f822718ee12ec08080ed07ae164202ec1290bb621fc26a867d06f216846d680870652017446c811f0cbe19942b2879902a60edc185808f0292220c54581f9002a05b40608363017602b42c2863e829306f40678185078207cc0a4415386520da41b380bd073e0e9456982bb0446185453886190c7e029c246411f95ba005424f866b0d4e1aa41fb8ce900c3184c2c6405d844e31dc08080ed002900860968001003e01840108023023e008402e414d82ce0c4c0f586990eb230840a9405d80a20172010c021023f102408f867b0b82158c2d58ce10c5a2ca208fc0510252073416a40218812022c01085d317c601f603e888e81170ca433e85c10ac616ac3168627150a01ae1fb80378d5227d2010c051006e0082028c4e109be253a010cccd0d3201ac0e584df015e022c29a8bd7119a234446e8807100a014c20285bb04ca1b6c3b982d3083e014412382431ac600843f3408b8ba62f8a035c94f00d613840de819080c304b434c8001003e1354204811f004601743228187039a19ec2e085630b56338430d8b290d7217ec3ff89c11595017634c867d0116226c451807d056a072c338853517ca223c4358903100e1ffc40283750642017407f85090ec61dfc5108c77029a0f0c2a9806109860bb423c81210b12162c31f8d1306d20414267865300e5022e33e84090d32057c2e085630b56186c0d981cf03d602bc35c88070ec61d0c61c8c290782272c5688835126e022c0f841cf839e07464f98c38839f0b7c40982e082bf333412d8037199a19f44a788d912fa014c1ba85bb02be0b8417a81ef1771057e190837500a619f40de8b2716e61d8c08282410e5e057c1b583d905ce07cc517825e823f102408f81b709aa04a40e782d4836f19ec2e085630b563384174858f0b22289419781b6839f047c0e6c64504b6253c4798db512f906de2f9866b033b1aa41fb411f8812135434c867d023e07ac057807d006e17042b185ab0c361ae440387630e8630e461483c1106a24dc048c03503e101f607188a2806f038c0f580af0d3220d449b894f12fa10142dd803701221884123807c8123071c0db805303e21b8c3c180350e8226943b987f3083e10845658451090900de2dd8053012200da08fc67d081206742e085630b56186c0d9806b039a047c6ca825a839b372c12d41b38d3206f41e087590eb628244e086b919d60b7a0cecccd036605e40ce41b389aa2fcc0c8419d84b601aa0c8c3c10eb21d743818b2d1a02228c4a788d900a60dd413e8dc51329047e1948375023d05f611189da82cf06f40678c0882a70c4c0f586990eb21d6c3a88a09133e27041c584cb13962b2c53b81a109fa031418f41498eba0a1c3818c0a825b007c182827312e101ae46c888306ea0ea45de8be1149212b201acbb715e603144d54001803e00d40f58001130a250441f812d115225fc0e5814900461a941898c09078201ac06780c501a61d640fe86c90ea22824386838b0d76307c2998162829325544bf84e7130a052447c811b83d6046a0a4c95512fe139c0e5884103d619f419483790a6a05241db830b187210e43ac81f30c9e03244c4414981aa0da41b38989020a08fc158412d806a0004096801e807300e425f412d92fe02fe29a8985040e072c21c4001806a000400f805981c625ea000c035003e000405f869903d613840578149079a0f3c4738311058d00060008409006a007c0e68059017f038c4a740598d32007c0f584e100b207cc10680af01c620d445188bd06f2178418380bf159a25f411f84050b6e0aa403e87c70c421d8c13d40af8d32308c4ae8805039605f202cc01f00b2038c49b4059830a1a6427080af0cfa0ccc252812901c6228c44183790bc216840fc812d12fa095c05f83ef0b62186c31480590cca199c59b800502420d9c0d9823b0452344a096c0e3106a06142ac84050b6e) (ReplayFast.packedGroup 6 0x1ed40c7892307f6064449285bb04e209d412382f71bbe1afa0c8c5d30ac62a1401bc60d0c2600dc5e5418f8b7a320a0c3c1eb0bc22a2c491860514f208343f687f90fe608f43a187b513be2d64328865311ca07542c083790cfa21fc57f84d5123214d420884cc830b03ac086417783d624a4490851f14f600943fb88531442059e0df801e82bf03b45bd415589da2a7c1ff4127824e05520a6c2310299054e1018605048a3264324875b149e16020a6c21d07a9050e0d28176827f03fc24f84c3126234c2091c1a702450216042812107a104de2fa866a825b026c1058bb6823f0bc41df411b8222024208cc4b314a103561bc85cf04ae035433385b0821b0eac198831c821314a454a40b38c2202ca07ac22315160f5c63940e9810605c445a843e816b0c4c34f83c10eb21d6c3a8899f13820e241c589cb15a229dc35781e10bd602d427c80d30421038e06789ac81bb2a744e18c348197147c64b406187ee018205fca77139e272a05dc3c10eb21d6c4db89c116d20b6c35740af8ef61a74647409b922e026a053c415090502866a086af0d6a193428d877b01370cdc0628046812f0ea4191837f177a0af459f88fe80b301644d64091878226e4146408d841e3532043c1930142063a03ac0011302021c00084911302072c03a83c1131a1d6c4e489a914e62fa434f80c31116244c1d4819a810f0b044704075800223ec4c08075131901fe068842480fb271c3574075839627241e0864d1675019e28c817a80bf0a3c5d24059822216b2028c001026d012634e819e808f1b2448b81fb0669010e3288580803f137c50040158222137c0244001808e010c00f800100a20054322805911be044426f840080b3038c26f808c80a325fc08488d8802b23cc47c80e3118d000600084e90086007c00a805f06fe28444cc865d069229ac03a807e809314d405740478086191402388f1003e01d40434043802a017c000801f025219f41bc8a9f0086018c12b80910cfa0c845de8a288087000400a867d06f22a7c0a18ccd008e000400a867d06f22a7c00f81290b42017c04380911546025c0cd403d89d2176405d4027840e0cf200ac02712fe22a400a88df003e04a40008091007a02fa013c01f0252000400a8091004e00f627485d907e202ec089812f15be2a141c2862d0c2a18d462b8c06804f005400f807d002a3654023801f007a016400f80e3040e061441a893712ba047c5658d590dd2180c29384f5099610e440387630e86009a01ecd950672007a00ac05f0002007c094804909d2026c01e85cd1a4e010c00f81bb003e00540c3404395be02ec1a28042802b165c00f80a700ea1914252801f025224dc4ae897b0222019c2398883117a014414080ff064600841158015027e05b445a8443128500f6000804909d2026c00f805f0252044c01e801f0376191400f81870346191400f80a7022201d441a893712fa316c3a389b70e9227043ac88011ab206a456540a78c8a0b5c00f404380860372033c111037a0f0467e87590eb6180c2fe89b705c627041aa851303a500f62ec83f10856109c01e80a701ee04040334049803e04a40a186990196191402388a111e2044455180870a6a0122065c1430d32017c00f81290cfa2f841ba832103362fd40f38aa3025a09846b6409784c2025a04dc5df17c502466ca80cb0135017e000801f00be178c048897f028613a443f80e88123000402f85e3012213a443f801f01ea043408c811b0212052665787f881eb000402f85e3012213a443f8645003e03d408c825b021324dc4ae810881eb000402f85e3012213a443f8645094a007c12d8645003e24dc4ae897b11e604440288a83075203d445e405f80be05244bf814300020fc427485d9003e04a40e88075004623e433e83290176044c2b18a8505721c640f689f48293024402f8001003e052408d87f90ec630e408fc1eb0d321fb45048c230ff21d0c4518835126e047a0a4c001012213a402f85d9003e04a40a481190176010c0978113068603720a4c3f109d217645f180bb02260a4c2b18a8507660ae43068dd1179a12744c740bb87e20954215848b0c6a019c6638a2c8123007c0948aa3025a373c4b8809103a2008c1d480979aca220202fc09700be25fc4548985003e072c10385350871017e02f8096811729ec0678b9a80bf007c0718699003e228c41a893712ba25ec103805f030a22f444183ab00460c4c045814d03b61ce44d28c47185230ac3a887f307162b2c6ac84f90c06312204bc01f0002025c27485df0176237c4bf8be301d301d447c40bb803e1a6405d88db111e2364122801f03a2137c0118d6501d102ee00085df012e13a42528be30c8a007c0c3825b003e24dc4ae897b11e6044423988bd074e0146011831900a22a3a04bc24f003e025c00085df01762f8c0a489771b82011a0a4c699029225cc4b888a1048a22ec0d683ad110105260238673040102ee00f84d5028604b405d88d6828725dc68e80468177007c34c812d12e625c4450824503a2359405d8022825b011c6e982de823f00d4136411b95961ba42fd8509052904364cc82270c0d03a605d886f075622b205dc3a9074e21b2057c89f168a09e43fa40ad8cfa1c8c05640918196235a045c20715a1021e16f804712e101b60678b4080430c8c010405f9772160c6fc85310eb6)))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc3da803d10ea03441d48923064622cc25280ff00422cfc04b86850d1e1a4444a80b700ae062c60b84bf124a08dc294852b03ce352c5e5403d94f21fdc510807f10a6147c0b3403786a601fc429801f004a0c8c49089270ba60ff401e8875006e022c34884e9025e0d3448c8227112a06dc0534037818600dc3fc86db18e100f619183a901fe2cfc348808a806f03fc08080ed10ea1f7c28f8dbd0101009603f885312522484465802511ca07ac00a40259252232c127807f1242249c0f58853003e22cc34c832900d6010c1d9809b0a6a00f448c8409024e248c0128925080a00dc33285670fbe03ac0b680c1020a134c4fb8801197d01ae03f84df10a5010e494824f00fe2484429801f1166249c035803d89d2036444a81ff0bbe19f434c8535007a248c3028a7900861fb43fc87f307b21d0c3da8335067a062c32980c3124a322c601403d89d2036433e8329007a0fc40c8811280d701fc429801f065224a4490824f1166249c34c8919081214d40938923004a249420280370cbe159c035887501361f7c0b6806f074501ae0df8ce4806f174c33e832900d600dc2c6406b8cfa0ca41fd81630cd627d4247849f07ee1ec43ef860d053e186c5cb40258ba619f419481910ac62b6c035401f804a02b447e88b31252249c34c8921026622541fe801f119607ac5808aa50e7104fe0e48aff1232139c240818282670de4099891f049e0124465887517c22ef44d741338266232c00fcbe1003e066a099c3130d3232fc40387ff0e861d544e0833507120ab4565402591fa24a449080250266214a056c8fd1252248403f8853015a04ce63a88e4815b0ebc039c8b31252248449380ad123e01cc4918127919e29e2056c093124d01ce33e83750ba61a5426a892712521a64490832100fe214c412891b122a2bfc099812f029a24644598d61015a31dc0cd81270a6a22540f9821d046204fc02987df07b2161c058866b02c623f41d88179024205944928adb0b5616c41fb861b1a2608fc2798c8506d2201c3ff8805020a1d5439489c10efe2884267815b0ca61ac4565851b00e609bc2098553037231b20b2c4050b76107c28e876a82c71a9c0ce413f843a08c43ef85350642130c0b1858d150a197c492813f080a21d428e87a51161058e30688e90b0a2f2c280866a829b00cc08080ed097628bc3ef413386ea08b430a8cbd18ed049e068848f0cca1a3426a8c7703e619f41ba832100fe2094274849f1b36248448c814d1452225449181e70b7a1f7c11588b312521a6429a81d514f215640d587ec81a3024c48f40b78116248c493892100fe19a424f80b7098a142406888e506ea28a45f18c7703ce16d43ef822b116618146168559179d034603f88530cf2034205bc07f10a6248424f8669104a02dc47289fb01a3005449440b786ea28a463b81e7022d022e05b8685011624a205bc0b7112a01fc429882516c6349410e82310fbe127c2608a1f07e22f8c48c80a711c902de1bf82dc811720942e9869517c60dfc4728895011602dc2608c8b0876164205bc07f10a60fec1f883f71232127425f8501014e158c4fa8327064a1f7a045c5d317c62394490807f10a615940a8821d01161a9c63a88fc814f36d4492402b8056049a012c9fb0049024e4908af5125101fe6b0802480cf19ec4064049837e139429180d1123624540b187970e021e9c2aa89e500fe1e4c3c687170fe6019c0bf89e900921ac40d08093089e1904325869b0dba1d94388878502ca02dc09980a709a1058e4d489c1175d056e29a84d282631ad428d877a8087181453c87f90fe61d0c3da80430669040e041818501fa1f7a079c00112f201d4434408b84621f7c24f8c6e80e3232c07981028067007c4658071124607ac01681f3011608d411c8393125203cc019810281e7249c0ee82a7112a030c411891b122a05e4079808310a623f43838739134a1d4450487f312421ba46ac87f108a601360f58699062604ac60f850d0d9a10cc36e870f0e5a0a44369838f009a07240b180b7026104ae1c482d90d71022e00f88cb03d600944908071124624a4429801f119607cc09580eb10ea022c493412b9252007c465802d018607cc3ef82131166249c3028b9b159501c600f88cb005a01c410b87df01d621d40bb892680e3249c00f88cb03d6030c0f9833d134a1fcc0388919004a225442989210186007c46581f3067a1d0458581eb1ac624a44d287f30e72282434c854480e3249c2e98071131e1424374892880e30fc4332849d14a20ae43068bca80df197c2b282a305420b941cf401f805a07cc1a3833f01da04ac3ef821d043207a4459892301da1f7c0ee889501fe21d407c88530186208c48d8915124206fc00f88fd124e147c037401f90a624844938875037e147c00f86a90746056c0bd87150fee29ec494401f90ea147c30281bf02ea1a5c35989290fee288400f406f8c0a1a7c35987f90e2e1cc4037807105160bbc159412b81da26ba04dc0fd124e1a6404d87f914f22b2c35889230bf614242e983fb14a2130a04dc187112a07fc34c80fd002e07ac411891b122a1d0c4f1809b067a194c0cf87ed0fee063c11e8a21123213a41f984c50a12007c29a84df0256133a0cfcd41191d063e02981ff0e862d64472867d13c60c54328830f0e52005c0f58823123624543f687f31412) (ReplayFast.packedGroup 6 0x1ef46c5400f801e0a6404181748007000c045406b800601aa021c0030085045e001811681eb000c07a4039800600e20a0c003028102260018088836b000c0da41598006056207bc00301ed06ce0018d9a82bb000c0ae41ad800637220d5c003087906a60018c94834f000c5b141a5800630ba0d1c00307a1068600183d6833f000c21f419d800611020cdc00307a906660018832832b000c21b4191800628ea047c003011d063e1fc8a6e821735640158d57156e1ac435a8335001a1a740fe8b5280ef044c085812701d101be2cb806e803f165c00f406780ce01da06ac0d500ed062e0db807683132b6c03b4141828201da0c3cdb100ed060e670807682ff1f5c03b4007800e01da0bdc2a500ed05e62cb8ccc82ef258c03b4171852601da0b6c56900ed05ae5d6807680c7018c03b4167950a01da0b2cd4b00ed056e1f78076829b349403b414385d201da09fc5c300ed04de12c8076826718a403b412b8ad601da093c25700ed048e33d80768227173c03b410b8cfe01da081c5c900ed03a62d8807681c316ac03b40d18ac601da064c597022503062df8076816f171c03b40b380161f7a056c075002900360698ca2801700043e14003801a000c005884500021f7a055c5a91359029e28b8a76814b02343bd409b80b6336204bc12d033d022e1f884eb01490206273805300d9017e18981cb16e20314069869f0e721d044d2875116161d743f981391a4606646148a770dca1f9c28d850d0e16017c3b24077924a00044c54073864e2912017c3510692199c017407182020d42037c3730642003c08e8be706d101ae29481710756347c074404d8bb2136a024c08d176d00ae062827e800b0ffc26080050055010e1f983ed181d00f62228013001200441e883d5097900ce5a180e10ca22d82012c405128d007e1908bec803b1e5c3b684cd0a86108200bc5d30fb1005600b8929124201fc4fd88e5002a214a00bc927002e21d400e81771195007603f8853124e2484494801710ea012448f81bf0a3e19f434c837515fe2464273830c802f249c4908929003e19f4153807f10a61a64411891b122a2fac46581eb049e009447e8017009a00cc26a86910d1a13a448c8535007a03f400e81f300d622545208a8b0192363c4918925047e1014158851d0216010a00ec535062607ac34c8335003a1ce4332848f047a282436f84cd180632142cc89248067249c4908929003e005c0268beb1196093c01288fd062601fc0f5867d054e1a6448d891512ce225403581db066a146c2868739134a1d4450487f3025600cc565848f0dbe17a464287cb0ab21de2019c8cb0626225403581db0a12214c412801d006603f401c8071006e248a035c1f3040e248c2e987d9006e36e2026cbeb1196093c01288fd00fe19f44298825093e0cb40758121060200740f9804d097e14a40c4852b1796183c16485f7026d013603f88530cfa2fac465824f004a23f424f80eb003a07cc09080b10d32208c48d89150d1a11d468087ed008629dc49185090fb2054403589da803b0c4c0f586991046246c48a81db066a142428d850d0e721d044d284bf0ea2282451087f30d2201ba00bc01f17d6232c494824f004a23f4189807f1242249c0f5867d10a61a64411891b122a005c00e84d50d221a3427489190a6a00f424f80eb024211d402681f303b60cd428d850d0e721d044d28751141228843f9806f983e04ac642813f189e2b2a026c49f01622fac465804d12461f640a889db096e01ae1fb865f15d1013647e88530d32208c48d89151a02010e18987390fda272c19a8da501a6353201ec1eb0cfa214c3ef832b055e16845148925112a08fc0f385bb080a014c01b851d12461c842a0401d97d6232c47e831302f20a9c411891b122a0074061803301d602fc19b87df0a361ce44d281dd0ea228243f98037124635640268967112900de2b389da803b2fac46588fd0626007403d8077006e1f7c01e8bcb093a14a425f403d8d320a6c307803d03b60cd42848739097e28246618b96807b15b40f98a5713b60c1c5d34037904a127c25f81210a1214a4180808f03b62f2c14b8b78803b23f41898825003a127c25f81210a1214a4295830103b62f2c0f9860f059d007647e83130fbe00dc28485290a56076c5e581f305361b1200bc01f17d6232c494824f004a23f4189807f124e001407e8079002e27bc00e83790d1e225401b85090a52076c5e581f3040e02cc4914037897e06540c9849d0285007633e8aff1a4e1a542f085d30c6618ec16782cb00ae00743348a28802f005c00f8beb119624a4127802511fa0c4c03f8921124e07ac33e88530d32208c48d891509aa1a4434684e9025e246401b85fb0c2a1abc49187ed0ff21fdc3a88a090e86288460f812b066a04fc416403780f203f44298825006e00f444a80530086002424e85290986064c018816b1431010e29a831303d6246c48a85e515b6249420282c30b76147439c876b0fda0cd42108a771596112c06b403d854e29045c8403781fa00141fc852b08ca21e40ca8489024616ca012c67d00fe0ca404183ab030a040c3ef8079021200941fc852b13de185c0ca81930d22119405e80aa804b20945e588150d4e183c16583091015007e012801f11c900960398024803f009403f8853003e22cc4948927124200dc491860514f2)) (q (ReplayFast.packedGroup 6 0x3433380170032072c4ab8033008a014c4558113003a016447d8379024e0a141768b08803b005400081eb015221a44ab803300a622ac00b800d0256199c332817501e6013c02a80190396030c067888b0a56130c1fc845f00720072019c17503d602a400a800110d2137c00b800d0256199c33280f3004e013c030898700aa00640e58945108625b400d80c3019e222c29584c307b20fe422f81a10066010447d80391156054c02f88c5021a008a020c11116b227c409c4039810a0de4093836b02ba02f403480a3031900ce0068017025607ac054801501e6000402780550cca030c43480cf111614ac26183f9034205d40138061130e072c4a2884312da083410388c5021a00e200dcb7102762d0432683170e0202344e08da4801b00540008017016e05d40f580a901e621a41998027009e01844c3805503962514421896d09be003445582070036255c04080530b7a222c5a0805f00660104597852b0186008c2fd88c505da025404183ab00f62c3c244818f0471006e103805509d2010c243842f008a01b45a0888b01862d1a006c1eb015200540008017016e03cc013804f00c2261c131806b025e10241bc88fb001a006a035c17503d602a400a800110d2137c00b80b701e6009c0278061130e01542238019039603a403b823f11f60c44088805906b6034c3a3899f1382277c6ac806a80c3015406080d100c1013e0ba8015004e005c000801903d602a443481cb01e6013c06884df010e14242948501111627d40678059017e256c47d408782ea07ac0548015000221a426f80f30032127400b804f01a20284060802703962514421833312da263c4ab840901c203a409980a50186033c261888b07f602d44558053017204dc042800b08ea023c0b78935010e008c1d7805f03e6276a05cc001003902d600081870039029602c8b7111f6014c0c388aa81430c3c189866b0d52008a027c0150002261c2798027128a210c0f580a910d225b40ba804f0c0617f43bd819300f300ac024404f800213cc4a2884312da03bc4d2802b009205246ac8130804f0054000898c803b046c47d4017802a00040f580a901e605d443481cb002e255c27485df131a00744c383f1004e18d40648426804f0fc42748295145a142406181d6803b0054000801712ae07ac05480f30032263457f84a5128a210c434896d02ea007430185fd001a23ec1bc88ab040e064c0158335006a009c32683150ef6034c1b6850d063500362fe86030c0a0054000817503d602a44348311001a00c63ad8c38801b07ac0548015000221a44cf89c10019007600a8001002e255c4c6801d00350036006806a8037005400081eb015203cc27488ab01b2006c47d401d840e16e4019401b802a07ac054800110d2044400a800103d602a40ba8869039602ea00bc0150002263400a800103d602a405088c5003a005c00d8986802f05d400a81eb0152000443481cb01e6005c11180a511560204445401b803a006c1768015000207ac05480f310d20ccc05088c502ea139c0e58945108625b42db80330bf6013c13180530102017c5a0888b0046030c08680830756002c03c810916ca324c018829d001214ac23284890129013e0f580a9002a0004434803302ea072c4a2884312da03cc455807d111605a401cc0b50045007601c801b002a00040f580a901e621a405088c5128a210c4b6817503e6005c4c385b70ab2081c0fe820f009e00743d787a70e862704085851b00d5007627381cb128a210c4b6810f003a0bf437a87350e66245c36487650056041c0628161093602e43a0404f9aa61d7c61c401d8396139c0878945108625b40f5804f1b5614344d3802b093210144cf801c80fb072c096401782ea072c2e98151002d00e600a800103d602a40798869014223140ba81cb0bca00e40f9807d130e005e00b888b025b147c06781d680fb1a6c0e585fd00f900e634d85e5002a00040f580a910d202844628175025a222c01c89870b6e17f4019412d8a3e033c5ce4039802a00040f580a901e6029400bc0171b6e00e2052c1eb01520054000886902ea139c4a2884312da03cc111822f043622ac3e18053030a017c011401b802a00040f580a901e621a405088c502ea139c0e58cd700361d6c3b0899f13822884087806b0bca356434d89870d62142428f888b007207cc1118cb1115500e64ed8037002e197c332866707f60fdc01c87c3097605bc2838a39036211d2035c1eb015200540008869005623140798945108625b40ba80af176e00d448b804903e622ac19b89870bc21f4406180cf02a20fec1fb888b09e601ac0528d82821f11ec28d8554814321a40ba84e703962514421896d021e335c00d875b133e27040968d41012e1a745dd80a0821f2514421886912da05d417c82f109ce072c0f584050586064c09686cf021e14dc2698797047a27043d28d41029d064e4d280ee82d317ec30288c501060eac0c283071722002a02fccad00be2b4204ac3ab0106061404a800b03b201e40b48192814b02943e5406d840e01b20e3c10103e907061908371069906fe2778a3e8377116c22c842e837319242d141178702290c07c84ed06960d443348325022e13020dbc21d1715001e0a68bf1000d007e1c0867d023a007a091c123025627d4007417593020004490403b86e60c8401d408b847a) (ReplayFast.packedGroup 6 0x32c0498011022e05d404a800b011203b405f807081270dd45f080c51422024c005409b8002045c434804516fd0046000811710d20114334849d0022026c0118be11519026e049809500b5004633080970196003c02d400980220024005405d81e6247a01ec661097a022401e86ab08ba117c04b80a10135007e02e801e808b011400f404f809e007a066c593003d032e0e3801e8193048c00f400f801e007a062cbc3003d00de01b801e8183057c00f40bf81f6007a05ec0f5003d006e00d801e817305f400f40b7836a007a05ac17b003d02ce595801e815f0a0400f40a99a2e007a053cb95003d0296538801e81430a6400f409b859a007a04bc3a7003d025610c801e812708ac00f408f845e007a046c307003d022e1d5801e810f0eb400f40858a3600ea041c615003d020628f89ff186901fe4c38001124501d610d801e80bb0e9c5bd81c702be12e402e8299033214bc2308463059901ce02680ed02b101c6038849f0982116c297850300e604940d78b8500460054040807501ba211a03ac07500fd0206433807511f101fe00088fa80f701fc429407583962dfa038c195033e14ba037ca11016501ae3ec801e80c7018c46540678d361a740204065837a327a030c5d909d2013407b834114e9012e07580fd032900ce33c823d0f7a022c36385a3022a00ca017c5bb080a092433c849109521e243c7823d0f7a022c38d86c70b46045420d841f0ac2157c23d804b0101007e462800111650016455800512f2019400f898712ae25144218373005e2634462804f074e008c34f806102e9019633e8790800b0dcc33e8321003e03e463b84ed00ca047457f802f000a2314330822b04320692032c373064208ca00fc67d06e606fc00f40638002238202ec19d033e0654297803c80b7127c0cd404383be010a02ac381005d0146295852900a901160228174809f290c1818bc30f8501160e581c510d2222c1c080da808707ac5b6401d931a010c1b8801d10d224a403a897900ca01140f9821f044e36041a388c5130e127c3028019153e255c204804f032e36743f987b50302048406a81271a26056a027c92900860dc400e886900ea25e40228019153e05d44ab8227130e087c462860500ca0d1c44580cb00c501160218929003a21a403a897903820404076800b04a20dc400c8a9f0bc20792021c929003a21a4028898d00b625e447d8945108600641bf8a9f12ae1914270811116fe244c0cb83231506222c4628067023e30ac1e382ed05f2013c02185e102ea147c02287f30f521ad44c8805c808b1c0c3a48135027203340228c911719019e00e886911f6016c4bc811106fe006454f895709c201444c6875b0eba2704381813501860d340ba82270a3e261c30286b480a300744348051125101965088a4b1b0201c43e1405b803a21a403a8928803b0df400c8065028a007446286250bc2016c34a87c3028e0c941a64065843e231400ec067003a01941be802e80cf00741be80f90366019c112801902a9019e07c837d069a19740a5401d86fa089c00e897901f213b40d3401d931a00641c185db018e06fc470801d044e024c00388c5006e0c1c04d87c2803b0df400e4039994a348c6148038807f0f84035403b80f617ac1c4402988a6179c02c401f803206ac01d801f02d608b400388c4803f00ec1908957003206ac4bc817509c600a40bc8491080a007c0a2834d0f86030c078813d131a159c5ae888b06d62e8c3c4823f164616d43de81b8803f00ec10e8227003e1f0a014c0191a51001e00c802f035625e44ab81750ba6138c4c68517092200a407888211226029c3f9878d0952001c1ec8a32800f00640d5821d0462089c3e188ab000e1b5403788fa805305d4017888b038a00a2017c9570032261c0ba802f131a244c30283230e12222c033851f12f21ad450e84ed007e1fcc05b88ab0f6a09da017c01902ea2634302869f0d5e1fcc3da802f12f228742f080b704ee22aa017c60507be00bc271851703e60882017c067111603c41ef8351131a18146ce87f30f1a05d42718517005d019e1ef817509c614644c686050d6a1fcc3c6802f892212a2014c2a712ae00640d585d3005200bc0db87c2805f08c42d3802f06460ec2014c019035605140f982271156001c17a85bb00de23ec1248bef078d001e19388ab003225e449480f305ea019c1c0800701ca053408e836906d605d426a802905ce26341dc85170e12020c445875b1415020e4e089a10d6a0f642fd80c102cd005e00b80ae80bb005c02e4081802e269a03dc01701ad01de00b8da480db005c647406b802e203a030c017094d017e00b8afc80b3005c3e5404f802e1b4a021c0170dc9010600b877a8073005c3674033802e1e5200ec2270289001607c84ed0702001402b8c768037175c3e8401792da000448d400d83d605d40548015000203cc43481cb0032005c013800d016e06240b2812f047e1a4400d88ab02ee0adc47d401b81e6000443481cb128a210c4b6801b118a07fc6c6875b133e270419a864d012d006e00080b7003206240b680230d3e2514421896d081205c44c38207163e00c2006c175002a009c00b81eb015203cc000886903962514421896d009e01540308987001a199426f801d09d2040c0218c8b097a030c0dd8045003500760ba81eb01520054000886909be))) (q (q (ReplayFast.packedGroup 5 0x22ac04680b50152101420e400d8eba1c0c3ac87bd0ea200040018869001e018c01b80830396174c079894504c6014c6b180110272030c01080d102ce050c0a08105004603340d48ab0800b000c0008869003205d40e585d3131a1a5426a80f315fe255c4a28843000a018c61c80078eb61d743b0899f13821c0c510802b1a6a35044dd810f008e0102002c1cb0002006400e88ab00a6326417a83bd0eba34fc0828703165a23ec6b183211835000e00280150002006400181bf0132001c0074003802a000400285d3131a05d44a2884306f60e0c1c0869111f622ac0318311001a007c5ac89e303e6020c0ac813f000602c44bc8af30a2e27fc01c401f928a15c43a089a5139a1d743f98bb9004a25e41f8801e804b34d428b86b50d62192c34d805908a2135c254400d802a00044ab838306f600142e98019081200344bc802501a203840c1862d0b1d009600285d3002a00040ba84dd06f623ec1c08063062226341c188ab0d2200642dd82490b06009401b8105003e0fec0d1805b01ce27ac0168509058900b60b18331116a05cc6d0401f810601ac2c68a2d005a0642006c0150002255c00285d302ea13741c0806306f623ec188898d070622ac4a28843094a145c055817f005e037c2dd8249080a0f641ed8583006601ac39c8494800b0014063801f00c50016002800d002a01fc00088ab131a177c00a800100322c6c0318cdb134a1d743f9800102ea35646528b4d1a6a055a006c015000200340318055001d00160028015000222ac00e8098800b00140008014800b098c0638063000a24a201bc075006d0086189875b133e00ec5684013819e0a0a008c5bb19bd00260098008800b000400288fa801f003c008807a801f003c056812900b9007e00a800100390046000800f02ea03cc1c0804f012e021c011898d01ba222a007c015000226340ba800f010e222c04b803c801f05d4000801d115625140228019022e21a404988fb001e1354274840912ae2dfc08880531b6a008c09c80cb03161bfc380870500fe26dc11e8a4f0dae16f44c98011001601bc05880c10d2607cc0c18b2504e2155c17d803f0afd0046000898d001e045c434801d1156024c47d84e912ae36d4022817516fe008c02984d5022204e438089c1064602bc064888b0d2e1e02007c001012623ec00e88ab022e05d44c68045003e003c00880af1116008401ec0dd004500863548081019100460ba80010032011408b80110126007c00780890a52140433581ad19160d3c059805707e601c200fc00111f621a41918b7f0045003e000809311f6026c01180cb012a0084060801f0f86003c353803c812b) (ReplayFast.packedGroup 4 0x140ba8015000225144c6806300221d643a8875b133e270400980230006098c1c2800d00fe03cc01b80b7001207cc047835f067a002c0618d96802734d4189869f15a229dc04289a28023004400a4009801a01fc01b8003002a03cc0008329014e02dc0458b570012014404783f70096016c261400d82ea000c00680048013029c0458b570011003600a8001131a21a44a28843002623ec1bc83751156018c018899f1ab60032009c015000221a44c681cb0222004c031800f0c0a02ea009c86903960242006c99f138201240094005802a00340ba800500fe00040018869128a009c61c875b1382004e03b8b4d00cd0036008800500fe000400c800301e62bfc4ab8869128a210c3ad875d133e2cb400688ab00a6070c007803500c50036002807f0002000c43489451086007403c8062800b000400c800301e62bfc43489451086174c34a8175131a00140078083006e018c08c800d00221d6c4cf8013006a2edc44588ab03e62a2c05e80a50172006c65e80690cbe199c25b8da10146027c0b7818c802300040018869187205d2006c001000621a40ba8c39000200642e98005001e018c4c6800301e63654434817503961a5426a812f0ae22bfc4ab89450eb21d6c3b087bd1382004c5108d351116043c00b80670d621abc01485e9001a)) (q (ReplayFast.packedGroup 3 0x540008007111605d4001886901e600144c6800106ea23ec00789450032147c64c875b13821ad42fd860500fe00244ab8061068a01ca004c51f19321d6c4e08ab70eba1c0c3ac89b70ec20bd451184e700a60274032805e800f05d400a8003000221a400c80f3000a003403f8007003a003c1ba80ff11560bd447d806112ae014c69f4007801a01fc0ba8015000226340018869039603cc4a28843000a018c00887590eb626dc4cf802b001222ac1bc88fb16b226b40f980c301a601344ab84e7000e044402186c0801300443ad89c1133e0054000898d00c605d40018869128a210c01a800913c63504326806c8013) (ReplayFast.packedGroup 1 0x3000a05d400a800110d2072c003888b001222ac1bf837900c623ec39d80e28013000c00480150002001c445886900c605d403e898c8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724139 : (runProg 6 (evenMask 217) (s1724139,get4 s1724139 0) p1724139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h30 h31 h43 h58 h120 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724139 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z876,Z1763,Z2762⟩,⟨⟨(R u71 Z321 71),Z3971,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1019,Z2029,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,(R u120 Z1212 120),(R u101 Z2310 101),Z3433⟩,⟨⟨Z682,(R (R Z4152 u112 112) u127 127),Z682,Z682⟩,(R u124 Z1436 124),(R Z2566 u58 58),Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3908,(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,Z1843,Z2824⟩,⟨⟨(R u71 Z362 71),Z3990,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1072 u69 69),(R u121 Z2109 121),(R u57 Z3116 57)⟩,⟨⟨Z531,(R (R Z4072 u96 96) u112 112),Z531,Z531⟩,(R u121 Z1265 121),Z2346,Z3508⟩,⟨(R u7 Z720 7),Z1497,Z2616,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3936 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z919,(R u101 Z1899 101),(R u57 Z2919 57)⟩,⟨⟨Z436,Z4012,Z436,Z436⟩,Z1109,(R Z2167 u122 122),Z3317⟩,⟨⟨Z581,(R Z4099 u126 126),Z581,Z581⟩,Z1325,(R (R (R Z2433 u107 107) u112 112) u127 127),Z3569⟩,⟨Z772,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u124 Z2675 124),Z3787⟩⟩,⟨⟨⟨Z184,(R Z3953 u112 112),Z184,Z184⟩,Z969,(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨⟨Z462,(R Z4033 u127 127),Z462,Z462⟩,(R u71 Z1163 71),(R u43 Z2232 43),Z3372⟩,⟨⟨Z612,Z4120,Z612,Z612⟩,Z1378,(R u57 Z2503 57),Z3618⟩,⟨(R u1 Z817 1),Z1728,(R u124 (R u120 Z2691 120) 124),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3895,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,(R Z1813 u107 107),Z2773⟩,⟨⟨(R u71 Z330 71),(R Z3978 u126 126),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,(R u120 Z2053 120),(R u124 Z3087 124)⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,(R u120 Z1224 120),Z2329,Z3439⟩,⟨⟨Z698,(R Z4160 u126 126),Z698,Z698⟩,(R (R Z1469 u30 30) u31 31),Z2583,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,Z1866,(R u120 Z2839 120)⟩,⟨⟨(R u71 Z368 71),(R Z3997 u126 126),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1077,(R Z2138 u58 58),(R u121 Z3150 121)⟩,⟨⟨Z546,(R (R Z4078 u96 96) u127 127),Z546,Z546⟩,(R u121 Z1274 121),Z2362,Z3515⟩,⟨(R u71 Z739 71),Z1532,Z2632,Z3760⟩⟩,⟨⟨⟨Z156,Z3940,Z156,Z156⟩,Z926,(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨⟨Z447,Z4018,Z447,Z447⟩,Z1125,(R u43 Z2188 43),Z3321⟩,⟨⟨Z589,Z4103,Z589,Z589⟩,(R Z1336 u122 122),Z2448,Z3575⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R u120 Z2679 120),Z3810⟩⟩,⟨⟨⟨Z189,(R Z3959 u127 127),Z189,Z189⟩,Z976,(R u37 (R u7 Z1962 7) 37),(R u121 Z2944 121)⟩,⟨⟨Z472,Z4037,Z472,Z472⟩,(R u71 Z1174 71),(R u124 Z2263 124),Z3386⟩,⟨⟨Z628,(R Z4128 u126 126),Z628,Z628⟩,Z1390,(R u121 Z2525 121),Z3644⟩,⟨(R u65 Z843 65),Z1734,(R u37 Z2706 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,Z887,Z1821,Z2786⟩,⟨⟨Z334,Z3982,Z334,Z334⟩,(R Z1046 u5 5),(R u57 (R u43 Z2067 43) 57),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u43 Z503 43),(R Z4063 u126 126),(R u43 Z503 43),(R u43 Z503 43)⟩,(R u57 Z1239 57),Z2335,Z3449⟩,⟨Z702,Z1475,(R Z2591 u122 122),Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3921,(R u65 Z71 65),(R u65 Z71 65)⟩,Z910,(R u37 Z1885 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z387,Z4001,Z387,Z387⟩,Z1092,(R Z2143 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z567 u28 28),Z4084,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1280 121),(R u43 Z2383 43),Z3534⟩,⟨(R u71 Z749 71),(R (R Z1550 u96 96) u126 126),Z2644,Z3775⟩⟩,⟨⟨⟨Z160,Z3944,Z160,Z160⟩,Z945,(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨⟨Z453,Z4022,Z453,Z453⟩,Z1129,(R u43 Z2194 43),Z3327⟩,⟨⟨Z594,Z4108,Z594,Z594⟩,(R Z1340 u122 122),(R Z2459 u64 64),Z3589⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z2683,Z3823⟩⟩,⟨⟨⟨Z264,Z3963,Z264,Z264⟩,(R Z994 u28 28),(R u101 (R u71 Z1988 71) 101),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z478,Z4041,Z478,Z478⟩,Z1184,(R (R Z2271 u107 107) u112 112),Z3408⟩,⟨⟨Z635,(R Z4133 u112 112),Z635,Z635⟩,Z1422,Z2541,Z3656⟩,⟨Z859,Z1752,(R u37 Z2719 37),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3904,(R u1 Z37 1),(R u1 Z37 1)⟩,Z895,Z1831,Z2798⟩,⟨⟨(R u7 Z342 7),Z3986,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1054,(R u57 (R u43 Z2080 43) 57),(R u57 Z3106 57)⟩,⟨⟨Z514,(R Z4067 u96 96),Z514,Z514⟩,(R u57 Z1248 57),Z2342,Z3469⟩,⟨(R u7 Z707 7),Z1493,Z2606,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z914,(R u101 Z1892 101),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z410,Z4007,Z410,Z410⟩,Z1103,Z2156,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R Z571 u28 28),(R Z4090 u112 112),(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1312 u28 28) u58 58),Z2392,Z3563⟩,⟨Z765,(R (R Z1603 u96 96) u127 127),Z2651,Z3782⟩⟩,⟨⟨⟨Z179,Z3948,Z179,Z179⟩,Z958,(R u101 Z1933 101),(R u121 Z2936 121)⟩,⟨⟨Z457,(R Z4027 u112 112),Z457,Z457⟩,(R u7 Z1145 7),(R u43 Z2225 43),Z3337⟩,⟨⟨Z598,Z4114,Z598,Z598⟩,(R (R Z1364 u28 28) u31 31),(R u57 Z2490 57),Z3614⟩,⟨(R (R Z809 u96 96) u112 112),Z1712,(R u124 Z2687 124),Z3833⟩⟩,⟨⟨⟨Z290,Z3967,Z290,Z290⟩,Z1004,Z2011,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨Z482,(R Z4048 u126 126),Z482,Z482⟩,Z1196,(R u37 Z2285 37),Z3425⟩,⟨⟨Z652,(R Z4139 u127 127),Z652,Z652⟩,(R u124 Z1429 124),Z2560,Z3663⟩,⟨Z868,Z1756,Z2748,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,Z877,Z1765,Z2770⟩,⟨⟨(R u71 Z322 71),(R Z3973 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1020,(R Z2034 u56 56),(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z487,Z4053,Z487,Z487⟩,(R u120 Z1215 120),(R u101 Z2311 101),Z3434⟩,⟨⟨Z690,Z4153,Z690,Z690⟩,(R u124 Z1440 124),(R Z2567 u58 58),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3909 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1846,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z365 71),(R Z3992 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1074 u69 69),(R Z2112 u107 107),(R u57 Z3117 57)⟩,⟨⟨(R Z541 u107 107),(R Z4073 u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,(R u121 Z1268 121),Z2348,Z3509⟩,⟨(R u7 Z723 7),Z1498,Z2618,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3937 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z921,(R u101 Z1901 101),(R u57 Z2920 57)⟩,⟨⟨Z440,(R Z4015 u126 126),Z440,Z440⟩,Z1121,(R Z2168 u122 122),Z3318⟩,⟨⟨Z583,(R Z4100 u126 126),Z583,Z583⟩,Z1326,Z2437,Z3570⟩,⟨Z773,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2676,Z3789⟩⟩,⟨⟨⟨Z186,Z3954,Z186,Z186⟩,Z970,(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨⟨Z467,Z4034,Z467,Z467⟩,(R u71 Z1167 71),Z2234,Z3382⟩,⟨⟨(R Z621 u5 5),Z4121,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1384,(R u121 Z2516 121),Z3619⟩,⟨(R u1 Z830 1),Z1729,(R u124 Z2693 124),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,(R Z1817 u107 107),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z331 71),(R Z3979 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1025,(R u120 Z2056 120),(R u124 Z3088 124)⟩,⟨⟨(R u43 Z497 43),(R Z4058 u112 112),(R u43 Z497 43),(R u43 Z497 43)⟩,(R u120 Z1227 120),Z2330,Z3443⟩,⟨⟨Z699,(R Z4161 u127 127),Z699,Z699⟩,(R (R Z1470 u30 30) u31 31),Z2586,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,Z907,Z1868,(R Z2858 u127 127)⟩,⟨⟨(R u71 Z369 71),(R Z3998 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1080,(R Z2140 u58 58),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z547,Z4079,Z547,Z547⟩,(R u121 Z1276 121),Z2373,Z3519⟩,⟨(R u71 Z742 71),Z1534,Z2641,Z3762⟩⟩,⟨⟨⟨Z157,Z3941,Z157,Z157⟩,Z932,(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨⟨Z450,(R Z4019 u96 96),Z450,Z450⟩,Z1126,(R u43 Z2189 43),Z3322⟩,⟨⟨Z590,Z4104,Z590,Z590⟩,(R Z1337 u122 122),Z2450,Z3577⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120),Z3816⟩⟩,⟨⟨⟨Z190,Z3960,Z190,Z190⟩,(R Z991 u28 28),(R u37 (R u7 Z1971 7) 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z473,Z4038,Z473,Z473⟩,(R u71 Z1175 71),Z2264,Z3388⟩,⟨⟨Z629,(R Z4129 u126 126),Z629,Z629⟩,Z1391,(R u121 Z2529 121),Z3652⟩,⟨(R u65 Z847 65),Z1735,(R u37 Z2710 37),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3900,(R u65 Z33 65),(R u65 Z33 65)⟩,Z891,Z1824,(R u120 Z2791 120)⟩,⟨⟨(R u7 Z338 7),Z3983,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1047 u5 5),(R u57 Z2070 57),(R u124 Z3098 124)⟩,⟨⟨(R u43 Z506 43),(R Z4064 u127 127),(R u43 Z506 43),(R u43 Z506 43)⟩,(R u57 Z1242 57),Z2339,Z3452⟩,⟨Z703,Z1477,(R Z2592 u122 122),Z3715⟩⟩,⟨⟨⟨Z87,Z3922,Z87,Z87⟩,Z911,(R u37 (R Z1888 u5 5) 37),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u1 Z389 1),(R Z4002 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1098 u30 30),Z2145,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z568,Z4085,Z568,Z568⟩,Z1288,Z2385,Z3546⟩,⟨Z758,(R (R Z1552 u96 96) u126 126),Z2645,Z3776⟩⟩,⟨⟨⟨Z161,(R Z3945 u96 96),Z161,Z161⟩,Z947,(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨Z454,Z4023,Z454,Z454⟩,(R u7 Z1132 7),(R u43 Z2195 43),Z3328⟩,⟨⟨Z595,Z4109,Z595,Z595⟩,Z1341,(R Z2460 u64 64),Z3591⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),(R u124 (R u120 Z2684 120) 124),Z3824⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3964,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z995 u28 28),(R u101 (R u71 Z1997 71) 101),(R u57 Z3012 57)⟩,⟨⟨Z479,(R Z4043 u112 112),Z479,Z479⟩,Z1187,Z2276,Z3412⟩,⟨⟨Z644,Z4134,Z644,Z644⟩,Z1423,Z2553,Z3658⟩,⟨Z864,Z1753,(R u101 Z2729 101),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3905,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,Z1839,Z2806⟩,⟨⟨(R u7 Z344 7),Z3987,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,(R u57 Z2083 57),(R u57 Z3110 57)⟩,⟨⟨Z520,(R Z4068 u96 96),Z520,Z520⟩,(R u57 Z1250 57),Z2343,Z3483⟩,⟨(R u7 Z710 7),Z1494,Z2607,Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3929,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z915,(R u101 Z1895 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u65 Z415 65),Z4008,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1104,Z2158,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R Z572 u28 28),Z4091,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1313 u30 30) u58 58),(R u43 Z2394 43),Z3564⟩,⟨Z768,(R (R Z1604 u96 96) u127 127),Z2657,Z3783⟩⟩,⟨⟨⟨Z181,Z3949,Z181,Z181⟩,Z961,(R u101 Z1936 101),(R u121 Z2937 121)⟩,⟨⟨Z458,Z4028,Z458,Z458⟩,(R u7 Z1148 7),(R u43 Z2227 43),Z3339⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,(R Z1365 u28 28),(R u57 Z2493 57),Z3615⟩,⟨(R (R Z810 u96 96) u112 112),Z1723,(R u124 Z2688 124),Z3835⟩⟩,⟨⟨⟨Z293,Z3968,Z293,Z293⟩,Z1006,Z2022,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z483,(R Z4049 u127 127),Z483,Z483⟩,Z1199,(R u37 Z2287 37),Z3427⟩,⟨⟨(R Z675 u30 30),(R Z4147 u112 112),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u124 Z1430 124),(R Z2562 u58 58),Z3665⟩,⟨Z869,Z1758,Z2753,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,Z878,(R u43 Z1773 43),Z2771⟩,⟨⟨(R u71 Z327 71),Z3974,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1021,(R Z2035 u56 56),(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z493,Z4054,Z493,Z493⟩,Z1220,(R u101 Z2322 101),Z3436⟩,⟨⟨Z693,(R Z4156 u126 126),Z693,Z693⟩,(R Z1441 u96 96),Z2574,Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3910 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,Z904,Z1853,(R Z2830 u56 56)⟩,⟨⟨(R u71 Z366 71),Z3993,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1075 u69 69),Z2117,(R u57 Z3118 57)⟩,⟨⟨(R Z544 u107 107),(R Z4074 u96 96),(R Z544 u107 107),(R Z544 u107 107)⟩,(R u121 Z1270 121),Z2349,Z3510⟩,⟨(R u71 Z733 71),Z1499,Z2619,Z3758⟩⟩,⟨⟨⟨Z141,(R Z3938 u127 127),Z141,Z141⟩,Z922,(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57)⟩,⟨⟨Z443,(R Z4016 u127 127),Z443,Z443⟩,Z1123,(R Z2169 u122 122),Z3319⟩,⟨⟨Z586,(R Z4101 u127 127),Z586,Z586⟩,Z1328,Z2439,Z3572⟩,⟨Z774,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2677,Z3791⟩⟩,⟨⟨⟨Z187,Z3955,Z187,Z187⟩,Z971,Z1957,(R u121 Z2942 121)⟩,⟨⟨Z469,(R Z4035 u96 96),Z469,Z469⟩,(R u71 Z1169 71),Z2236,Z3384⟩,⟨⟨(R Z625 u5 5),Z4122,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1388,(R u121 Z2519 121),Z3620⟩,⟨Z833,Z1730,Z2700,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,Z1818,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z332 71),Z3980,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1028,(R Z2059 u112 112),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z499,Z4059,Z499,Z499⟩,(R Z1229 u96 96),Z2332,Z3445⟩,⟨⟨Z700,(R (R Z4167 u126 126) u127 127),Z700,Z700⟩,(R (R Z1471 u30 30) u31 31),(R Z2588 u122 122),Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3918,(R u65 Z69 65),(R u65 Z69 65)⟩,Z908,Z1869,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u71 Z370 71),Z3999,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1083,(R Z2141 u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z548,Z4080,Z548,Z548⟩,(R u121 Z1277 121),(R (R Z2376 u112 112) u126 126),Z3524⟩,⟨(R u71 Z745 71),Z1543,Z2642,Z3763⟩⟩,⟨⟨⟨Z158,Z3942,Z158,Z158⟩,Z935,(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨⟨Z451,Z4020,Z451,Z451⟩,Z1127,(R u43 Z2191 43),Z3324⟩,⟨⟨Z591,Z4105,Z591,Z591⟩,(R Z1338 u122 122),(R Z2456 u64 64),Z3578⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),(R u124 Z2681 124),Z3820⟩⟩,⟨⟨⟨Z192,Z3961,Z192,Z192⟩,(R Z992 u28 28),(R u37 (R u7 Z1973 7) 37),Z2999⟩,⟨⟨Z476,Z4039,Z476,Z476⟩,Z1182,(R u124 Z2265 124),Z3390⟩,⟨⟨Z631,(R Z4130 u127 127),Z631,Z631⟩,Z1392,(R u121 Z2532 121),Z3653⟩,⟨(R u65 Z849 65),Z1749,(R u37 Z2712 37),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z892,Z1825,(R u120 Z2792 120)⟩,⟨⟨(R u7 Z339 7),(R Z3984 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,(R u57 Z2074 57),(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R u43 Z509 43),(R Z4065 u96 96),(R u43 Z509 43),(R u43 Z509 43)⟩,(R u57 Z1244 57),Z2340,Z3456⟩,⟨Z704,Z1487,(R Z2593 u122 122),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3925 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z912,(R u101 Z1889 101),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u1 Z392 1),Z4004,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1101 u30 30),Z2148,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z569 u28 28),Z4086,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u43 Z2388 43),Z3547⟩,⟨Z761,Z1590,Z2647,Z3778⟩⟩,⟨⟨⟨Z164,Z3946,Z164,Z164⟩,Z948,(R u37 Z1915 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z455,Z4024,Z455,Z455⟩,(R u7 Z1135 7),Z2223,Z3333⟩,⟨⟨Z596,(R Z4112 u126 126),Z596,Z596⟩,(R (R Z1362 u28 28) u31 31),(R Z2461 u64 64),Z3596⟩,⟨(R (R Z807 u96 96) u112 112),(R u101 (R u65 Z1703 65) 101),(R u120 Z2685 120),Z3825⟩⟩,⟨⟨⟨Z285,(R Z3965 u96 96),Z285,Z285⟩,(R Z996 u28 28),(R u101 (R u71 Z1999 71) 101),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z480,Z4044,Z480,Z480⟩,Z1193,(R u37 Z2278 37),Z3415⟩,⟨⟨(R Z647 u69 69),Z4135,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u124 Z1424 124),Z2554,Z3660⟩,⟨Z865,Z1754,(R u101 Z2745 101),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3906,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,Z1840,Z2817⟩,⟨⟨Z360,Z3988,Z360,Z360⟩,Z1058,(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨Z522,(R Z4069 u96 96),Z522,Z522⟩,(R u57 Z1251 57),Z2344,Z3488⟩,⟨(R u7 Z714 7),Z1495,Z2613,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z916,(R u101 Z1896 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R u65 Z424 65),(R Z4010 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1107,(R Z2164 u122 122),(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z576,Z4093,Z576,Z576⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u43 Z2395 43),Z3566⟩,⟨Z770,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2663,Z3784⟩⟩,⟨⟨⟨Z182,Z3950,Z182,Z182⟩,Z964,(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,(R u71 Z1158 71),(R u43 Z2228 43),Z3341⟩,⟨⟨Z602,(R Z4118 u112 112),Z602,Z602⟩,(R (R Z1366 u28 28) u31 31),(R u57 Z2497 57),Z3616⟩,⟨Z811,Z1724,Z2689,Z3837⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3969,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1008,Z2024,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z484,(R Z4050 u96 96),Z484,Z484⟩,(R Z1205 u56 56),(R u37 Z2291 37),Z3430⟩,⟨⟨(R Z676 u30 30),(R Z4148 u112 112),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1434,(R Z2563 u58 58),Z3666⟩,⟨Z873,Z1760,Z2758,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,Z879,Z1788,Z2772⟩,⟨⟨(R u71 Z328 71),Z3975,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1022,(R u120 Z2049 120),(R u124 Z3086 124)⟩,⟨⟨Z494,Z4055,Z494,Z494⟩,(R u120 Z1221 120),Z2325,Z3437⟩,⟨⟨Z694,(R Z4157 u127 127),Z694,Z694⟩,Z1447,Z2577,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3914,(R u65 Z63 65),(R u65 Z63 65)⟩,Z905,Z1865,(R u120 Z2833 120)⟩,⟨⟨(R u71 Z367 71),Z3994,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1076,Z2126,(R u121 Z3149 121)⟩,⟨⟨(R Z545 u107 107),(R (R Z4077 u96 96) u126 126),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u121 Z1271 121),Z2351,Z3512⟩,⟨(R u71 Z736 71),Z1531,Z2620,Z3759⟩⟩,⟨⟨⟨Z155,Z3939,Z155,Z155⟩,Z924,Z1905,(R u57 Z2922 57)⟩,⟨⟨Z446,Z4017,Z446,Z446⟩,Z1124,(R u43 Z2183 43),Z3320⟩,⟨⟨Z587,(R Z4102 u127 127),Z587,Z587⟩,Z1331,Z2442,Z3574⟩,⟨Z775,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u124 (R u120 Z2678 120) 124),Z3792⟩⟩,⟨⟨⟨Z188,(R Z3958 u126 126),Z188,Z188⟩,Z973,Z1958,(R u121 Z2943 121)⟩,⟨⟨Z470,Z4036,Z470,Z470⟩,(R u71 Z1172 71),Z2241,Z3385⟩,⟨⟨Z626,Z4123,Z626,Z626⟩,Z1389,(R u121 Z2523 121),Z3632⟩,⟨(R u65 Z840 65),Z1732,(R u37 Z2703 37),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,Z1819,(R u120 Z2783 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3981,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1041,Z2064,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u43 Z500 43),Z4060,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1235,Z2333,Z3446⟩,⟨Z701,(R Z1472 u30 30),(R Z2589 u122 122),Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3920,(R u65 Z70 65),(R u65 Z70 65)⟩,Z909,Z1870,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z386,Z4000,Z386,Z386⟩,Z1089,(R Z2142 u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z557,Z4082,Z557,Z557⟩,(R u121 Z1279 121),(R (R Z2379 u112 112) u126 126),Z3528⟩,⟨(R u71 Z748 71),(R (R Z1548 u96 96) u126 126),Z2643,Z3764⟩⟩,⟨⟨⟨Z159,Z3943,Z159,Z159⟩,Z943,(R u37 Z1909 37),(R u57 Z2926 57)⟩,⟨⟨Z452,Z4021,Z452,Z452⟩,Z1128,(R u43 Z2193 43),Z3325⟩,⟨⟨Z593,(R Z4107 u112 112),Z593,Z593⟩,(R Z1339 u122 122),(R Z2458 u64 64),Z3579⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),(R u124 Z2682 124),Z3821⟩⟩,⟨⟨⟨Z261,Z3962,Z261,Z261⟩,Z993,(R u37 (R u7 Z1974 7) 37),(R u57 Z3010 57)⟩,⟨⟨Z477,Z4040,Z477,Z477⟩,Z1183,(R u124 Z2269 124),Z3397⟩,⟨⟨Z632,(R Z4131 u127 127),Z632,Z632⟩,Z1393,Z2537,Z3654⟩,⟨(R u65 Z856 65),Z1750,(R u37 Z2716 37),Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z3903,Z35,Z35⟩,Z894,Z1830,(R u120 Z2795 120)⟩,⟨⟨(R u7 Z341 7),Z3985,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1053,(R u57 (R u43 Z2076 43) 57),Z3105⟩,⟨⟨(R u43 Z512 43),(R Z4066 u96 96),(R u43 Z512 43),(R u43 Z512 43)⟩,(R u57 Z1245 57),Z2341,Z3458⟩,⟨Z705,Z1489,Z2594,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3926 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z913,(R u101 Z1890 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u1 Z398 1),Z4005,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1102 u30 30),Z2154,(R Z3232 u64 64)⟩,⟨⟨(R Z570 u28 28),(R Z4089 u112 112),(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u43 Z2389 43),Z3550⟩,⟨Z764,Z1591,Z2650,Z3780⟩⟩,⟨⟨⟨Z178,Z3947,Z178,Z178⟩,Z952,(R u101 Z1932 101),(R u121 Z2935 121)⟩,⟨⟨Z456,Z4025,Z456,Z456⟩,(R u7 Z1139 7),(R u43 Z2224 43),Z3335⟩,⟨⟨Z597,(R Z4113 u127 127),Z597,Z597⟩,(R (R Z1363 u28 28) u31 31),Z2488,Z3613⟩,⟨(R (R Z808 u96 96) u112 112),(R u101 (R u65 Z1704 65) 101),(R u120 Z2686 120),Z3830⟩⟩,⟨⟨⟨Z287,Z3966,Z287,Z287⟩,Z999,(R u101 (R u71 Z2000 71) 101),(R u57 Z3014 57)⟩,⟨⟨Z481,Z4045,Z481,Z481⟩,Z1194,(R u37 Z2281 37),Z3424⟩,⟨⟨(R Z651 u69 69),(R Z4138 u126 126),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1428,Z2557,Z3661⟩,⟨Z866,Z1755,(R u101 Z2746 101),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3907,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,Z1842,Z2821⟩,⟨⟨(R u71 Z361 71),Z3989,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1067,(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨Z525,(R Z4070 u96 96),Z525,Z525⟩,(R u57 Z1253 57),Z2345,Z3505⟩,⟨(R u7 Z716 7),Z1496,Z2615,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3935 u126 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R u101 Z1898 101),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z428 65),Z4011,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1108,(R Z2166 u122 122),(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z579,Z4094,Z579,Z579⟩,Z1322,(R u43 Z2401 43),Z3568⟩,⟨Z771,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u120 Z2674 120),Z3786⟩⟩,⟨⟨⟨Z183,Z3951,Z183,Z183⟩,Z966,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨⟨Z460,(R Z4032 u126 126),Z460,Z460⟩,(R u71 Z1161 71),(R u43 Z2230 43),Z3351⟩,⟨⟨Z605,(R Z4119 u112 112),Z605,Z605⟩,Z1373,(R u57 Z2499 57),Z3617⟩,⟨(R u1 Z814 1),Z1726,(R u124 (R u120 Z2690 120) 124),Z3839⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3970,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1018,Z2026,(R u121 Z3040 121)⟩,⟨⟨Z485,Z4051,Z485,Z485⟩,Z1209,(R u101 Z2307 101),Z3432⟩,⟨⟨(R Z678 u30 30),(R (R Z4151 u112 112) u126 126),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u124 Z1435 124),(R Z2565 u58 58),Z3668⟩,⟨Z875,Z1761,Z2760,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724139 ok1724139)
