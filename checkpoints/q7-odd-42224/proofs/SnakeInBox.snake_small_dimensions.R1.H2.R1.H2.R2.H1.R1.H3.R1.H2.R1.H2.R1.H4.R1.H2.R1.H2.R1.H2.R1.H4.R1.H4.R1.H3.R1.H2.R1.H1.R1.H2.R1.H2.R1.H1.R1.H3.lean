import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2474622 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123156845821996) (lf 286739) (lf 286739)) (lf 62126769446957) (lf 1098999269653364884) (lf 2056403)) (node (node (lf 11879456905) (lf 647235) (lf 11879456905) (lf 11879456905)) (lf 9224227824150619963546) (lf 139103053652125) (lf 9445881521099734106334)) (node (lf 85837127663781805736230924) (lf 140750441922748) (lf 9003074083391570215076) (lf 3195211)) (node (lf 15637733541) (lf 1925315) (lf 8855504637150434525356) (lf 12214919222))) (node (node (node (lf 13221568645) (lf 15033172020) (lf 13221568645) (lf 13221568645)) (lf 16174686353) (lf 712789) (lf 2056315)) (node (node (lf 117108525670547) (lf 123158724870216) (lf 117108525670547) (lf 117108525670547)) (lf 68723570810925) (lf 140202833862871) (lf 1157564759124345056)) (node (lf 14966579351) (lf 55531042086981) (lf 132506789404901) (lf 3490145)) (node (lf 10994736874783114616866) (lf 647239) (lf 140203773485287) (lf 15436144742))) (node (node (node (lf 9731907717) (lf 125356540198966) (lf 9731907717) (lf 9731907717)) (lf 1499191) (lf 6107586587) (lf 16846119099)) (node (node (lf 118208171548823) (lf 16107823216) (lf 118208171548823) (lf 118208171548823)) (lf 69823350956079) (lf 1153045214564942032) (lf 3260687)) (node (lf 8338730055520019054755) (lf 1630279) (lf 16040943843) (lf 3441009)) (node (lf 59926672416805) (lf 123709085556881) (lf 132507192107185) (lf 117657945423896))) (node (node (node (lf 918820095555379332) (lf 138550948364346) (lf 918820095555379332) (lf 918820095555379332)) (lf 4362526745) (lf 68725718491165) (lf 9445872513900345131228)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 140200686117023) (lf 15772442787) (lf 3424565)) (node (lf 56628540137507) (lf 936859236700815496) (lf 132507057873069) (lf 3506557)) (node (lf 3154468903) (lf 102157552558725185994768402) (lf 9445818463007429755056) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 138550008840236) (lf 1335429) (lf 1335429)) (lf 11879702701) (lf 1761367) (lf 1728691)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 35738222026805) (lf 9298167940976811278492) (lf 9445881518900173848766)) (node (lf 121508719730829) (lf 565315) (lf 1612349146651181094) (lf 3342667)) (node (lf 15637815461) (lf 5436448837) (lf 1957999) (lf 1597575))) (node (node (node (lf 11074183301) (lf 16912449588) (lf 11074183301) (lf 11074183301)) (lf 3959873587) (lf 712729) (lf 8389615675)) (node (node (lf 117108525670533) (lf 138551887888456) (lf 117108525670533) (lf 117108525670533)) (lf 106115557187741) (lf 140202699612319) (lf 3195139)) (node (lf 1335331) (lf 117111747322053) (lf 16175145191) (lf 3391845)) (node (lf 102815948431523) (lf 1695943) (lf 8855513644349823500462) (lf 85772107743256))) (node (node (node (lf 10268844169) (lf 139650191573046) (lf 10268844169) (lf 10268844169)) (lf 105015642841239) (lf 16846135515) (lf 1711436586065559612)) (node (node (lf 118209782210711) (lf 17047347326) (lf 118209782210711) (lf 118209782210711)) (lf 69823216705567) (lf 140752589652176) (lf 3195163)) (node (lf 55528894341157) (lf 7896134315035445444742) (lf 9224444023324234498218) (lf 3391859)) (node (lf 103915460010125) (lf 132505178546321) (lf 132507191877809) (lf 131951596797976))) (node (node (node (lf 647185) (lf 12885549120) (lf 647185) (lf 647185)) (lf 434201) (lf 139103053766869) (lf 9335178535360133824700)) (node (node (lf 50031738724379) (lf 131956428636256) (lf 50031738724379) (lf 50031738724379)) (lf 140200551866543) (lf 1603340847750594596) (lf 3522871)) (node (lf 11745419427) (lf 1044949476249731208) (lf 139104396091621) (lf 3408255)) (node (lf 12819243183) (lf 14698602707) (lf 811059) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 12885426228) (lf 1335443) (lf 1335443)) (lf 132504104607919) (lf 122609976533143) (lf 16443547861)) (node (node (lf 7748434236364146507923) (lf 15436636262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33539064438813) (lf 69825498701915) (lf 141304359002305)) (node (lf 990895282651873420) (lf 1614019) (lf 135805726941383) (lf 3342675)) (node (lf 127555161342116) (lf 14832738501) (lf 62129856897071) (lf 1695751))) (node (node (node (lf 188423) (lf 12214362166) (lf 188423) (lf 188423)) (lf 12550856883) (lf 696345) (lf 17114833147)) (node (node (lf 954848892909928580) (lf 14362001487) (lf 954848892909928580) (lf 954848892909928580)) (lf 139101174472877) (lf 9371950412022486253726) (lf 3293443)) (node (lf 11208532131) (lf 117111478853765) (lf 15638241481) (lf 3359079)) (node (lf 129204361715875) (lf 62127843418185) (lf 1974385) (lf 102264782405656))) (node (node (node (lf 7379382255801213173892) (lf 12482895930) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 855784546461073558) (lf 9224371956933029675162) (lf 141304224768189)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (lf 106115691405495) (lf 6778806307) (lf 3227943)) (node (lf 15369281699) (lf 4899528773) (lf 68727060930661) (lf 3449251)) (node (lf 8707709976289488486564) (lf 8855378520966094717072) (lf 141303419347153) (lf 10469408796))) (node (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (lf 94905178124558541550665754) (lf 139103322218709) (lf 1720444884832075870)) (node (node (lf 102814874558611) (lf 131956697071716) (lf 102814874558611) (lf 102814874558611)) (lf 9371810785588751483038) (lf 130307766132933) (lf 3522875)) (node (lf 15503581351) (lf 12175328519692063703106) (lf 139104396091565) (lf 10200743943)) (node (lf 16040452267) (lf 1744981) (lf 2007267) (lf 102266124582956)))) (node (node (node (node (lf 4630814725) (lf 647220) (lf 4630814725) (lf 4630814725)) (lf 106114751766673) (lf 1108003719927611542) (lf 17114783927)) (node (node (lf 29139004465157) (lf 13422420040) (lf 29139004465157) (lf 29139004465157)) (lf 35738221977629) (lf 105784551419033653416149022) (lf 141304224686305)) (node (lf 10671579287) (lf 1613893) (lf 8781695141208057757862) (lf 3277151)) (node (lf 1400875) (lf 14832738445) (lf 132507192090799) (lf 14362402902))) (node (node (node (lf 1237127) (lf 13893025846) (lf 1237127) (lf 1237127)) (lf 12550824083) (lf 1794139) (lf 17114816747)) (node (node (lf 87421443301523) (lf 15301640271) (lf 87421443301523) (lf 87421443301523)) (lf 1135011022429847708) (lf 12986944728738600452128) (lf 3547567)) (node (lf 11476983971) (lf 125908377182341) (lf 16040960235) (lf 3195245)) (node (lf 1053937981860438178) (lf 101553310987325458780586000) (lf 1657386792661942320) (lf 109961363914776))) (node (node (node (lf 95118293082253) (lf 123157785346106) (lf 95118293082253) (lf 95118293082253)) (lf 1107989974220062870) (lf 68725987057749) (lf 141304224522429)) (node (node (lf 10268885140) (lf 123159664394326) (lf 10268885140) (lf 10268885140)) (lf 106115691372719) (lf 15772459235) (lf 3326251)) (node (lf 15369281669) (lf 114912455614601) (lf 68726792429613) (lf 3391869)) (node (lf 8707709976289488437388) (lf 6107603027) (lf 9445818464107210014896) (lf 13087506460))) (node (node (node (lf 927837191354318982) (lf 138551351017536) (lf 927837191354318982) (lf 927837191354318982)) (lf 138001528610971) (lf 139103322218653) (lf 141304358887615)) (node (node (lf 981886983952629915) (lf 138553901154406) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691421873) (lf 9003074085041039229124) (lf 3178821)) (node (lf 127005875364007) (lf 1925325) (lf 130307497500845) (lf 11543830572)) (node (lf 8781505959783715651750) (lf 121510330671253) (lf 2023651) (lf 11543371820))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125355869110316) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695672337) (lf 1098995421161226388) (lf 2056371)) (node (node (lf 14026940553) (lf 1597519) (lf 14026940553) (lf 14026940553)) (lf 9224218816401005428890) (lf 9298167940976811344076) (lf 9445881521099734106302)) (node (lf 121506572230805) (lf 1153027620231151792) (lf 9003074085041038983332) (lf 3244363)) (node (lf 11879637129) (lf 1925339) (lf 9298240007368015970476) (lf 12483354682))) (node (node (node (lf 10000375941) (lf 15301640244) (lf 10000375941) (lf 10000375941)) (lf 132504104607889) (lf 6510272585) (lf 8523849851)) (node (node (lf 86321931657349) (lf 125357748158536) (lf 86321931657349) (lf 86321931657349)) (lf 68723570810909) (lf 123710025162911) (lf 1157564759124345024)) (node (lf 14966841503) (lf 55530505150469) (lf 128108608659657) (lf 3514795)) (node (lf 96218878664867) (lf 778319) (lf 131407411994799) (lf 16107233392))) (node (node (node (lf 10268778629) (lf 126456051843126) (lf 10268778629) (lf 10268778629)) (lf 3691405351) (lf 104576584825608357357961242) (lf 2072701)) (node (node (lf 118209782161559) (lf 16912449615) (lf 118209782161559) (lf 118209782161559)) (lf 69823350956063) (lf 123709958095056) (lf 3293455)) (node (lf 1351717) (lf 56630687899719) (lf 16846282987) (lf 3457393)) (node (lf 59927477755949) (lf 132505178579089) (lf 141303419363561) (lf 123155503644696))) (node (node (node (lf 918828891648401540) (lf 139650460008506) (lf 918828891648401540) (lf 918828891648401540)) (lf 532535) (lf 123709890978005) (lf 9445872513900345131196)) (node (node (lf 32437673631771) (lf 139652339056726) (lf 32437673631771) (lf 32437673631771)) (lf 105015911309487) (lf 8634112179769926238370) (lf 3473717)) (node (lf 56628540203047) (lf 8560226109437932765320) (lf 139104127639781) (lf 3539325)) (node (lf 7449468971) (lf 14430150867) (lf 1007715) (lf 117658213859356)))) (node (node (node (node (lf 1597573) (lf 139649520484396) (lf 1597573) (lf 1597573)) (lf 106114751783085) (lf 6376054867) (lf 9224480056518695862450)) (node (node (lf 10403094675) (lf 15033172035) (lf 10403094675) (lf 10403094675)) (lf 33539064504365) (lf 9298154428528259072156) (lf 9408965512754617893054)) (node (lf 846763051944411276) (lf 581699) (lf 1612345298024710182) (lf 3244369)) (node (lf 15637717129) (lf 14027432133) (lf 62129856929895) (lf 13422362631))) (node (node (node (lf 13221666949) (lf 17046683700) (lf 13221666949) (lf 13221666949)) (lf 3691405331) (lf 6510256201) (lf 8523833451)) (node (node (lf 702645114753925252) (lf 139651399532616) (lf 702645114753925252) (lf 702645114753925252)) (lf 139101174472891) (lf 140202699579551) (lf 3227907)) (node (lf 2617548835) (lf 125907840344261) (lf 15638257865) (lf 3424613)) (node (lf 129204227498147) (lf 1827023) (lf 9372026984762365821102) (lf 94568200896536))) (node (node (node (lf 110511187435657) (lf 105565599039546) (lf 110511187435657) (lf 110511187435657)) (lf 100617327796375) (lf 14832853147) (lf 14020088513050138345532)) (node (node (lf 6715326495144419672198) (lf 117661971955796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823216672815) (lf 1859683) (lf 3522845)) (node (lf 55528357404677) (lf 8486430125394151096454) (lf 1941613) (lf 3424627)) (node (lf 130304812884133) (lf 132506252353681) (lf 141303419347177) (lf 138548666662936))) (node (node (node (lf 647199) (lf 13893107776) (lf 647199) (lf 647199)) (lf 532505) (lf 121510733455517) (lf 9445872510601273245884)) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551866527) (lf 1603336999258325028) (lf 3359035)) (node (lf 12282290339) (lf 647245) (lf 132507057823949) (lf 3441023)) (node (lf 16040468655) (lf 14430134419) (lf 1666398938913718322) (lf 139648446742556)))) (node (node (node (node (lf 1597587) (lf 548916) (lf 1597587) (lf 1597587)) (lf 12953460909) (lf 1108007568553951430) (lf 138554908639444)) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (lf 68723570860077) (lf 69825498701911) (lf 141304358904033)) (node (lf 990895282651824268) (lf 1630403) (lf 131407143297191) (lf 3424597)) (node (lf 127554490237064) (lf 15906480325) (lf 69826572574767) (lf 1105999))) (node (node (node (lf 319495) (lf 13087719478) (lf 319495) (lf 319495)) (lf 12282388643) (lf 794697) (lf 16980599019)) (node (node (lf 954848893111279748) (lf 14362992726) (lf 954848893111279748) (lf 954848893111279748)) (lf 139101174472861) (lf 1843297) (lf 3326211)) (node (lf 11476967587) (lf 125907571875973) (lf 16175145161) (lf 3408231)) (node (lf 129205167055019) (lf 62128917192781) (lf 62129856946257) (lf 105563317338136))) (node (node (node (lf 24740957888517) (lf 13893058618) (lf 24740957888517) (lf 24740957888517)) (lf 1107989974220161190) (lf 1810525) (lf 139105067180253)) (node (node (lf 84122774184073) (lf 131955623329876) (lf 84122774184073) (lf 84122774184073)) (lf 106115691405487) (lf 6913024035) (lf 3309863)) (node (lf 125905692565667) (lf 5436416071) (lf 62129722662957) (lf 3187075)) (node (lf 8707655931444491223180) (lf 8855446076609906966672) (lf 141303419347121) (lf 100066027552796))) (node (node (node (lf 1433745) (lf 125357211287616) (lf 1433745) (lf 1433745)) (lf 94905178115550791936065562) (lf 123709890928797) (lf 1720444884832075838)) (node (node (lf 120409073885339) (lf 138553766936676) (lf 120409073885339) (lf 120409073885339)) (lf 9371810785588483047582) (lf 134706081079461) (lf 3277119)) (node (lf 15503646887) (lf 1695949) (lf 132507057627309) (lf 10201653272)) (node (lf 12819226791) (lf 12544200348022960848916) (lf 2007251) (lf 105564659515436)))) (node (node (node (node (lf 9463472261) (lf 1695796) (lf 9463472261) (lf 9463472261)) (lf 132504104607917) (lf 1108007568553853078) (lf 16577781975)) (node (node (lf 46732801187861) (lf 13893173320) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311925) (lf 123710025195735) (lf 141304224686273)) (node (lf 12819095707) (lf 55530505183301) (lf 9076843046387410583718) (lf 3293535)) (node (lf 32438747504683) (lf 15906480269) (lf 140203907735783) (lf 15033171975))) (node (node (node (lf 1368199) (lf 116560447045686) (lf 1368199) (lf 1368199)) (lf 837769598262853778) (lf 6241869907) (lf 17114816731)) (node (node (lf 100615582834835) (lf 15302516836) (lf 100615582834835) (lf 100615582834835)) (lf 1135012671898615964) (lf 123710025212113) (lf 3162383)) (node (lf 12013854883) (lf 7822338331541218279556) (lf 15906726115) (lf 3285391)) (node (lf 1053944579064422562) (lf 123709085556937) (lf 1657386792527724592) (lf 10201194520))) (node (node (node (lf 112710479126669) (lf 125356808634426) (lf 112710479126669) (lf 112710479126669)) (lf 9076653868811560468630) (lf 68725987057741) (lf 139104664527037)) (node (node (lf 84122707067016) (lf 125358687682646) (lf 84122707067016) (lf 84122707067016)) (lf 106115691372703) (lf 15369789603) (lf 3178801)) (node (lf 125905692565637) (lf 128107132035269) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 3288719403) (lf 5704933395) (lf 8892402629997261095088) (lf 109961632350236))) (node (node (node (lf 1187857) (lf 139650862661696) (lf 1187857) (lf 1187857)) (lf 7010609527555859234970) (lf 139103053717709) (lf 141304358756543)) (node (node (lf 981886983952621714) (lf 139653412798566) (lf 981886983952621714) (lf 981886983952621714)) (lf 141300197744829) (lf 9003074085041039229092) (lf 3227973)) (node (lf 8486322024707295297670) (lf 1794255) (lf 139104127393965) (lf 425991)) (node (lf 1450033) (lf 134705007206549) (lf 2023635) (lf 13892943916))))) (node (node (node (node (node (lf 1106053) (lf 126455380754476) (lf 1106053) (lf 1106053)) (lf 62126769446929) (lf 9003002017000365523092) (lf 1859795)) (node (node (lf 14027202705) (lf 1695939) (lf 14027202705) (lf 14027202705)) (lf 9224227823600260169882) (lf 8265136760400524181660) (lf 9445881521099733975230)) (node (lf 121506572181645) (lf 140750441922736) (lf 1892455) (lf 3260747)) (node (lf 15637815463) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 12885426183))) (node (node (node (lf 11074117765) (lf 15435874356) (lf 11074117765) (lf 11074117765)) (lf 3691421747) (lf 794711) (lf 8389615723)) (node (node (lf 117108525703317) (lf 126457259802696) (lf 117108525703317) (lf 117108525703317)) (lf 68723570745373) (lf 140202833862815) (lf 1157564758318907584)) (node (lf 53328528793629) (lf 55531042021381) (lf 15638257893) (lf 3309923)) (node (lf 102816082665643) (lf 909391) (lf 140203773485231) (lf 16912539772))) (node (node (node (lf 110511187370117) (lf 131953610063926) (lf 110511187370117) (lf 110511187370117)) (lf 4228309031) (lf 14967087323) (lf 1711436586065690716)) (node (node (lf 100615985488019) (lf 16913129596) (lf 100615985488019) (lf 100615985488019)) (lf 69823216705591) (lf 140752589668572) (lf 3326223)) (node (lf 55528357404707) (lf 98530627489893313900199942) (lf 16040943787) (lf 3482023)) (node (lf 59927477723173) (lf 132506252353737) (lf 132507192074449) (lf 125354526933016))) (node (node (node (lf 918828892453732493) (lf 13087801408) (lf 918828892453732493) (lf 918828892453732493)) (lf 450585) (lf 139103322218715) (lf 9445872513900345000124)) (node (node (lf 32437539397651) (lf 125359358771296) (lf 32437539397651) (lf 32437539397651)) (lf 105015911309471) (lf 1876069) (lf 3522869)) (node (lf 10846928735012479320070) (lf 1044945627757707400) (lf 130307900350637) (lf 3359103)) (node (lf 11879702699) (lf 14698586323) (lf 1007667) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 12214255668) (lf 1204359) (lf 1204359)) (lf 12953460911) (lf 5839151175) (lf 16980549861)) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (lf 33539064504349) (lf 9298167940976408625308) (lf 141304359002353)) (node (lf 990878240020267148) (lf 680003) (lf 1612349146650951718) (lf 3342673)) (node (lf 15637815433) (lf 14832771277) (lf 69826572574827) (lf 13422878792))) (node (node (node (lf 13221798021) (lf 102266795671606) (lf 13221798021) (lf 13221798021)) (lf 3959840803) (lf 794709) (lf 8523833435)) (node (node (lf 954848893111279762) (lf 14227767375) (lf 954848893111279762) (lf 954848893111279762)) (lf 103916399599773) (lf 8265145767599913156766) (lf 3252619)) (node (lf 2885984291) (lf 112713432342661) (lf 132506789388489) (lf 3457381)) (node (lf 129205167038635) (lf 1958095) (lf 9372026984762097385646) (lf 10200973336))) (node (node (node (lf 13490069641) (lf 13087752250) (lf 13490069641) (lf 13490069641)) (lf 105015642742935) (lf 14967070931) (lf 1711436585126035516)) (node (node (lf 7895918115861830975622) (lf 123159530176596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823216672799) (lf 6913040483) (lf 3162407)) (node (lf 55528894275589) (lf 8486466157489704943750) (lf 68727060930667) (lf 3473779)) (node (lf 130303739076749) (lf 8855446076609906966728) (lf 132507057856721) (lf 139648178307096))) (node (node (node (lf 647215) (lf 116561118134336) (lf 647215) (lf 647215)) (lf 1531963) (lf 139103053766813) (lf 2089087)) (node (node (lf 87421711769747) (lf 139653010145376) (lf 87421711769747) (lf 87421711769747)) (lf 140200551833775) (lf 1603340847750348836) (lf 3391803)) (node (lf 15503515811) (lf 745549) (lf 132507057823917) (lf 3473791)) (node (lf 11745452199) (lf 14698569875) (lf 2023669) (lf 11543150636)))) (node (node (node (node (lf 1597603) (lf 1597492) (lf 1597603) (lf 1597603)) (lf 11879686289) (lf 999917328870719638) (lf 17114783975)) (node (node (lf 29139004465171) (lf 16913031292) (lf 29139004465171) (lf 29139004465171)) (lf 68723570860061) (lf 69825498701855) (lf 141304358904001)) (node (lf 6375596059) (lf 1728707) (lf 9076870068535266394310) (lf 3359067)) (node (lf 127555161342088) (lf 13758931085) (lf 132507192090855) (lf 1695879))) (node (node (node (lf 581639) (lf 109963377180726) (lf 581639) (lf 581639)) (lf 12282388627) (lf 794649) (lf 16980599003)) (node (node (lf 1237015) (lf 15033172047) (lf 1237015) (lf 1237015)) (lf 139100905906333) (lf 6510338141) (lf 3350935)) (node (lf 12013838499) (lf 125908377247941) (lf 1080992019110461640) (lf 3424615)) (node (lf 129205167022243) (lf 62127843385361) (lf 1657386792662171728) (lf 10201096216))) (node (node (node (lf 86321394720901) (lf 116560715481146) (lf 86321394720901) (lf 86321394720901)) (lf 1107989974220161174) (lf 68725987057755) (lf 139105067180221)) (node (node (lf 84122707067016) (lf 138552693194836) (lf 84122707067016) (lf 84122707067016)) (lf 106115691405471) (lf 106993846205060452603936802) (lf 3195179)) (node (lf 11611185285) (lf 5436416069) (lf 68727060930637) (lf 3219847)) (node (lf 8707709976289488486540) (lf 1728595) (lf 132507057660081) (lf 102265050841116))) (node (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (lf 138001394393259) (lf 139103322218701) (lf 1720444884831944766)) (node (node (lf 120407194820755) (lf 139653278580836) (lf 120407194820755) (lf 120407194820755)) (lf 9371806279240076607646) (lf 130307497435301) (lf 3350935)) (node (lf 100617059360931) (lf 1679555) (lf 139104127590605) (lf 10470088732)) (node (lf 16040452263) (lf 121510330785989) (lf 2007219) (lf 13087637548)))) (node (node (node (node (lf 10000343173) (lf 14227767348) (lf 10000343173) (lf 10000343173)) (lf 12953460881) (lf 9076798001593970114710) (lf 16577781943)) (node (node (lf 86321931657363) (lf 116561655005256) (lf 86321931657363) (lf 86321931657363)) (lf 35738221912093) (lf 140202833862875) (lf 141304224555201)) (node (lf 14966579355) (lf 55531042054213) (lf 9076870068535266164902) (lf 3318163)) (node (lf 32438613270563) (lf 1695823) (lf 132507192058031) (lf 15033491552))) (node (node (node (lf 1630343) (lf 117659958689846) (lf 1630343) (lf 1630343)) (lf 4094074917) (lf 6241869851) (lf 17114816699)) (node (node (lf 118207768879251) (lf 15436734566) (lf 118207768879251) (lf 118207768879251)) (lf 1564735) (lf 141302345490653) (lf 3211535)) (node (lf 15235080355) (lf 8412634141899923931268) (lf 16846266603) (lf 3375473)) (node (lf 1417261) (lf 132505178579145) (lf 132507192107241) (lf 13892780056))) (node (node (node (lf 95118293049477) (lf 126456320278586) (lf 95118293049477) (lf 95118293049477)) (lf 4362526773) (lf 68725987057693) (lf 139104664395965)) (node (node (lf 10268885128) (lf 126458199326806) (lf 10268885128) (lf 10268885128)) (lf 140200686117047) (lf 15772475619) (lf 3326257)) (node (lf 1026915284114751620) (lf 114912455598217) (lf 132507057873125) (lf 3441021)) (node (lf 3288719399) (lf 6107619411) (lf 9445818464107209818288) (lf 10469629980))) (node (node (node (lf 5436219409) (lf 13422362691) (lf 5436219409) (lf 5436219409)) (lf 9224227824150620029098) (lf 121510330736797) (lf 140204578824383)) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (lf 141300197744817) (lf 8707908163813707907236) (lf 3227975)) (node (lf 11879637157) (lf 1925327) (lf 9298240007368016167116) (lf 1105972)) (node (lf 62125695688749) (lf 1098999269653364932) (lf 2023603) (lf 116559775957036))))) (node (node (node (node (node (lf 1204357) (lf 131952938975276) (lf 1204357) (lf 1204357)) (lf 11215908654132681342992) (lf 1098999269653250196) (lf 1859763)) (node (node (lf 936845489248239752) (lf 14228676692) (lf 936845489248239752) (lf 936845489248239752)) (lf 1548349) (lf 9298167940976811344028) (lf 9445881521099197104318)) (node (lf 121508719730837) (lf 140750441906352) (lf 1612349146651181126) (lf 3293515)) (node (lf 11879620745) (lf 1679437) (lf 9298240007367613317292) (lf 12886007872))) (node (node (node (lf 13221601413) (lf 16107044916) (lf 13221601413) (lf 13221601413)) (lf 3959857203) (lf 712777) (lf 8389615707)) (node (node (lf 117108257235077) (lf 131954818023496) (lf 117108257235077) (lf 117108257235077)) (lf 106115557187757) (lf 140202699612375) (lf 3162371)) (node (lf 53328528777233) (lf 97926090784102505085681668) (lf 132506789404873) (lf 3375461)) (node (lf 129204361732267) (lf 1712335) (lf 9372026984762366017742) (lf 17046757502))) (node (node (node (lf 13490004101) (lf 138550679928886) (lf 13490004101) (lf 13490004101)) (lf 11437260579116744491030) (lf 14832853203) (lf 1711436586065690684)) (node (node (lf 118209782145171) (lf 17046683727) (lf 118209782145171) (lf 118209782145171)) (lf 69823216705583) (lf 140752589668560) (lf 3326231)) (node (lf 55528894275619) (lf 127008023060679) (lf 15772442795) (lf 3359091)) (node (lf 130303739125925) (lf 123709085524113) (lf 132507192074417) (lf 126454038577176))) (node (node (node (lf 918828892453707908) (lf 109964048269376) (lf 918828892453707908) (lf 918828892453707908)) (lf 532533) (lf 123709890977949) (lf 9445872513899808129212)) (node (node (lf 50029725442067) (lf 126458870415456) (lf 50029725442067) (lf 50029725442067)) (lf 140200551866551) (lf 1603340847750594628) (lf 3359031)) (node (lf 10847144907794593103878) (lf 1044949476249747592) (lf 139104127639725) (lf 3383707)) (node (lf 11879702695) (lf 14295916691) (lf 811091) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 12482723892) (lf 1335431) (lf 1335431)) (lf 16174686383) (lf 6376054855) (lf 16980549845)) (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 68723570860085) (lf 1826911) (lf 141304359002337)) (node (lf 990895282651873428) (lf 811075) (lf 131407143526599) (lf 3195219)) (node (lf 96768164659336) (lf 15906513101) (lf 69826572574823) (lf 647175))) (node (node (node (lf 7231862348606289805445) (lf 105565330604086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3959840787) (lf 696393) (lf 8523833403)) (node (node (lf 954846693886673028) (lf 14228774996) (lf 954846693886673028) (lf 954846693886673028)) (lf 106115557073053) (lf 9371954918371161129118) (lf 3285391)) (node (lf 2886000675) (lf 125908377215173) (lf 16175145189) (lf 3539301)) (node (lf 102816082649251) (lf 1712209) (lf 9372022478413690945710) (lf 100065759117336))) (node (node (node (lf 13490135177) (lf 109963645616186) (lf 13490135177) (lf 13490135177)) (lf 135802505322647) (lf 14967070875) (lf 141304224768237)) (node (node (lf 7896026205551422750854) (lf 125358553464916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 96111964126363120197550110) (lf 7181475939) (lf 3211559)) (node (lf 11611185315) (lf 1646665) (lf 68726792478821) (lf 3252619)) (node (lf 6936768500368374268044) (lf 8265082710607389065360) (lf 132507057856689) (lf 94568469331996))) (node (node (node (lf 9961593105864873607174) (lf 117660629778496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 94905178124558541550665770) (lf 123709890928845) (lf 69826438225983)) (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (lf 140200551833759) (lf 125909316706469) (lf 3440955)) (node (lf 12282355879) (lf 876623) (lf 139104396091597) (lf 3539327)) (node (lf 12819226795) (lf 8043744303020015894674) (lf 2056437) (lf 100067101294636)))) (node (node (node (node (lf 873787397950718084) (lf 13422362676) (lf 873787397950718084) (lf 873787397950718084)) (lf 16174686381) (lf 1108007568553951382) (lf 17114783959)) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (lf 35738221977645) (lf 69825364451359) (lf 141304358772929)) (node (lf 6375858207) (lf 1859779) (lf 9076870068535266394278) (lf 3211615)) (node (lf 127555161325704) (lf 15906611405) (lf 140203907735787) (lf 14228185172))) (node (node (node (lf 1122439) (lf 12214460470) (lf 1122439) (lf 1122439)) (lf 12550824099) (lf 598041) (lf 16980598971)) (node (node (lf 84023517438318590189256710) (lf 15034081376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 864795044787617948) (lf 6510338129) (lf 3449251)) (node (lf 15235063971) (lf 117111747289221) (lf 7449960491) (lf 3457383)) (node (lf 837765199746654370) (lf 62128917192721) (lf 1657386792662171696) (lf 13087473688))) (node (node (node (lf 95117487743109) (lf 117660227125306) (lf 95117487743109) (lf 95117487743109)) (lf 1107986125593821334) (lf 68725718605853) (lf 141304224653501)) (node (node (lf 84122707067016) (lf 139652204838996) (lf 84122707067016) (lf 84122707067016)) (lf 140200686117051) (lf 15504023779) (lf 3309867)) (node (lf 15369347237) (lf 114912455614661) (lf 68727060930605) (lf 3375485)) (node (lf 8707709974640019669132) (lf 5839167571) (lf 9445818464107210014928) (lf 105563585773596))) (node (node (node (lf 1433759) (lf 131954281152576) (lf 1433759) (lf 1433759)) (lf 105015911211163) (lf 123709890863261) (lf 1720444884026638398)) (node (node (lf 981871590655615122) (lf 131956831289446) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581121) (lf 134705543946405) (lf 3547567)) (node (lf 127005875298467) (lf 1794253) (lf 139104127590573) (lf 11543085063)) (node (lf 16040583343) (lf 121510330785941) (lf 2056439) (lf 109962706092076)))) (node (node (node (node (lf 11074084997) (lf 14362001460) (lf 11074084997) (lf 11074084997)) (lf 16174817457) (lf 6510272597) (lf 16577650871)) (node (node (lf 117108257235091) (lf 117661166649416) (lf 117108257235091) (lf 117108257235091)) (lf 33538661785629) (lf 123710025195679) (lf 141303419248833)) (node (lf 12819095703) (lf 55530236715013) (lf 9076870067985174806694) (lf 3342687)) (node (lf 58827831877675) (lf 663631) (lf 140203907735727) (lf 15301927012))) (node (node (node (lf 84122371432581) (lf 123157516910646) (lf 84122371432581) (lf 84122371432581)) (lf 11363464594523139899412) (lf 6376087579) (lf 16846250171)) (node (node (lf 100615985504407) (lf 16107044943) (lf 100615985504407) (lf 100615985504407)) (lf 69823350956087) (lf 141302345474257) (lf 3244303)) (node (lf 15235113123) (lf 8412670172895966150788) (lf 15906726059) (lf 3408241)) (node (lf 33538393350181) (lf 132506252353741) (lf 132507192107217) (lf 116558433779736))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 450613) (lf 68725718556701) (lf 139104127525053)) (node (node (lf 10268868744) (lf 131955757547606) (lf 10268868744) (lf 10268868744)) (lf 140200686117039) (lf 15504007331) (lf 3375413)) (node (lf 1368103) (lf 1044949476249747652) (lf 139104396091627) (lf 3473789)) (node (lf 7449485359) (lf 6107586579) (lf 9445818464106941382832) (lf 13892812828))) (node (node (node (lf 9731940489) (lf 13423370312) (lf 9731940489) (lf 9731940489)) (lf 9224227824150620029082) (lf 139103053717661) (lf 140203773386943)) (node (lf 85837127663781805736280084) (lf 106115624304816) (lf 9003056068993060733092) (lf 3342663)) (node (lf 11208532105) (lf 1794243) (lf 9298240007368016167084) (lf 12214255623)) (node (lf 62126769446959) (lf 990909030104334484) (lf 2056419) (lf 117659287601196))))))
set_option maxRecDepth 524288 in
private def p2474622 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26d21ffc3ff0be6101a540c04f01be2764051809d002d29fe39684e894f3013c1b24a63868e288c28a84dd0709296e32389b192ba16ea4b2c16b12c9082e10c820b00f11aee10386bb00dd1cb64d8872c93cb154432349278c62298c46b8897119227944158927065222ac52d842711c5249e3188a6311ae23243198897124e29e24c6ca0f0c9e18c44648633112e298c46b892713ca1e9c30085ff0bde0cd42808405005220ac4c6809f14ad29f635e806e94e30e2c2f04a6f94e21f32507c631112e23244f28a6311ae283c4558633124e29bc21988ec94f713342834a798c0217bc1fe4a0f8c62298c50788d6925724ac11f4a77857a0c1253ac87b14e7099c4154a7184d220aa537c6010bde13241c583fc94db047407d4a6b872a1402534c52109f5299e06382568e071c0c1b84a6581861062525c08f1495298e318882b0842296c4714a618bfe17bc29884fa94bf030c12a4a5d8a4a13ea52dc63111921e9c30185f704be09a413388490f9a21ec061899504aa0b6c03c8a598092037252bc2690f99295615e81fb05fd294e10f85e094a314cc2f04a4f84ce21ea507c631112e23244f286330c0217bc507470582d6094a357c3710d5e1c12506c6010bde2832526c1ed027206ea525c11901f5292619984fe9437135c2928a1a948f28a40ac819309f613fc1c9802106752916061825701b20374521c01d129d2906061825693bf18a416289df0c8d28fe2928190947b13a42f186469477182c14283e5023203da515c469145528e611882d104fd28de045844b889603da51ac21d060928ce360873b0de528c60ac8192945f056c0a98016945b0cd41fe4a2b87ca1012514c61102b20ce427f4a278182105a512c5970abe175a511c49b07d2104a510c0bf00f1287e34f84c89287250c3754a1d87ca0ff250dc15109f5083e10780789433157450bc4d909f1285605384029427011419883649423166c0b98516941f249c50640d78046009c06b841106c1283619483fc9417088c108807894130f2c2634a07899a13a21dbc3b70b7528161a6852b0691280e3118646926b089c147823f126a191a500c4cd0a1127de317826e93e707d40f581948cd7084c4f946678cce17bc33541a5834a01e407782e504fd06960d289f693ff083417f89fd83e606524fdc32f09f127e62c785b492c31a444b047018e020dc24fbc2e304f926f630c8254910b22144de49f584be20f2174c2e905d601e24a7c233129d27ce0a7818e93e306a414149ef814a11fc30789ed87c610024dec6cb0a6226f24cec2d31339124e249867493d7082403c49e98c0a10024f3c3bb0991279631986350709278e307847f056619924f0c3c50991277e33a89dd92ae1d5a4edc2df05c201e24ecc1950262065a4b5c96b0e61275e168825493ab05ac12b49d382de01e24e8c29b0f95273e1078194939b085c0ab8196939705440c949c98aee13ea4e3c56909f527161c983910cc1270e0b98192938318c433049bf8c2a1a124dec373074e0ea419f8360937718f414249b9868e186c20c49b78c46156432349b58c521922497c92f09d526ce2fb827e93631d143af49af8d3a0c1a4d6c611065e13fa4d5c16b0466095a4d4c16b031d269e16e86190d05269600b89a386220c4c1b249a1925613aa4cfc373110a0e9c1d4833f06c5267616a8078932b05bc4ca82d9133717f412c4999802e265e0b5823304a1265616c8250932708340b781948d970e9c1d483668d731ae43654991841a01e24c7c73f0e531d6c394498d82a2005a4c5c197032a04c40ae498986ce0d941c5833e92fb184430284db12fa100a4c3c56d04360f1434f85e0930b0d1c28d4807900e084c10b8876900f1fcc10f88069307027c06d49818eaa1b52443c887002d25fe26684ea92fb027c00b497b87ce0242395c7510e5525e64268783002d25de347887092eb1a742644973843e17624b8c21f0bbd25be270860a92db047407b496b8ece1cf24b4c2c50ce9259e03783710d7a1d54380496584a6095c08f80cc92c711fc33249618c62198a391c47108011c86391872092bf0f8c20c495d92621cfa4adc9570e791cd63a8873492b302ec12a46e98d721ba24abc7670ec9255639a87510ed5254e26b85250a2d254608c808f0195253e11a8016929b11fc334494b88ee119c1c249498852227a4a3c6b90dc925161f1841292871d9c3ab494190ce099c40b493f813e0f9c20046e185ba1b823a3c7470bd524f610f83048d6b01bc35a86c4927701243dc4939827205ea370c2e1043e01e402486e0926f15b427d49358d6e1d72499c1d903aa04cc0dd49318eb61d62497c727125b1d9c39846e78ece1b9a080c52f0442065c04185e081ff030c44f4053820203fc02980e501c61ab6001806f0d521d5435e46ab80061ab4355492b8dc624a63a2872c924f11a423d8384924b097c41a492385ba0b9c15b492180060dc4355874f0e05247e2388660923b0e0c24546e1832a065c098817a8d6f1adc370491b8c52191a359c0030d6a1aca35dc6bb0ea61b6a48cc25f102d245e156827703a9245631c863b0709244e2948173032924461c08016921f058c2c88508921b242c2128433113d242e46c84271141242621284350f81241e46584251199241619783fc9207098c480c267101923fe3c082630f0d098612e82610f59) (q (ReplayFast.packedGroup 6 0x276401d898713fe0bfc53b8533139a05544cf8017013a035408f808f00f201640854987855e29da3acc98714ed1a4e3498758930f261c0278a9384be09a43d749878d3e086c299898715262b860aa819695270f1429985e1072e0fc4549433f86220cfa549c693067e0da253bc25f0fdd252e153884d85ae0c0a379c84d12961f52281c0b901b10fce05e841686db0164344410984d2140c1b68109153609a4281836d0212114c3d9887b085e219c15086230c921d743a88713009e114c216842110e221bc1e280c31526036c379831901260fca379c04f07ae2ae443741098de606f4321821f085e10b444d87b90f1a228434f8307060a042449249d384aa094c05f89d28213087c16882d905b60ae403c810907961a22379c2a10de61f3457083c50d3e114c31186490eae1d9c3b28533043e177c2c48a770ce52b86379842d0f852b66026804700f2253c56bc16f04a51d662ef85e1072e14e41c246f38c860fc421687590a661bca540c2d105711d662438ac10f3a14cc10f8a808de71a7c1e284c70756111410f83050bbe178409183970a7212c437983848d8300a4058436d84d20db43e4842f114e108446f825f157621121b6c50304d20a8422985570c9a1d5c3ac87670eb61d9439f86c115ae10842ab842f085a22ac3c5889906da229256bc421085e1ee43c6887f113e24944dfc61b137d2b4e15e8a638b1219ca360c42108a6140c360864307e2298c21688d90a56186c1a38a8509062b1e22384450825298e1a782a10aae19343ac875b0e7e1d5c3b38765084210b42ab879b116a23b4473836d8c460db2386cabb11b91b1602780dc8d830d3c22982a10aae19343ac875b0e7e1d5c3b387650a0609a425986c50d821e14434887b0c461c3443a842106d91c3613485030d8a1b04027878710d62194295870d14471084437470d8c360d1c5118a8506ce298c1c284bb078e168c569841a8d8b12cc1a784530542155c32687590eb61cfc3ab87670eca1f343b887bb0c4610843e0836d0a821f1a1b6c58f0ce219cc2da85b7022e01f40fe806f0d8a1bd438f870d09320db41dc45418f7a1edc30d852b068e288c5428a63070a150428d8173158d2a161c8838d06bd1cee39d87c70c360d1c4dc841b0c0a123c33885890a56145239dc58f0ce219cc24782bd04be1ebc30f8a848d83140c1f886c108421cea442c04f01bd1cee22982a10aae193439d8ad50ec61bdc37281bd0c86238c4448623009e037c06e8089110a02c40158a95075e12fc1e389910572267418281fb14b526461808307023e2642442c04f01ba037c0448093111211dc23381070206028c1c2801704be20f40b58a8310ae2a840a18149032614c446d46c187e21cec37986c08e77190c1b9837b0916013c44280a301bd1bce02780dd01862b62360c4530542155c32687590eb61cfc3ab87670eca140c12f804f01ba030c06f85570c8621243bf88370c462b5c3388673022e16dc15e81bd03f6080c0fe82ff00de041c36082b90e7609b437982ce95bf14ac1a3836508260c641ea83f295af16242c788430c3614ac1a38a6307220d92567c2db05b201e248ac6010d011a4e188831306bd140e2818269037a190c3498619159e2b5c3db87b30ee61ef416e8adf0d0a18f448a847705720c0256fc4a5060a2b7610e899095af291416e8a35060a087c1068adb09762b5a56dc6190d0e1a141d686030a86094c0b985a895a30bb41778078959f1a5c54cc7b3148b10bc2108867157621ba4dfc17314891a4e28186930d2e2a6a349c6930a0609a41f88ad1158e2a6c25d81bd0c862b6c0de864315362b544df807100922a624dfc38d074e2b3c1e889db041a013c18080df020e26fa56dcadb043a012451a830701be0b5c08382b895b70e341d38acf07a2083402780dd00722b4e060807895a309a45638503037a2a6c568821d041a2b4a56cc25f106526fe34382b9123a18f44df85a895af131c1d584a500f22b5601c803701b92b4e21084c707561284252879900f12b463218305060e0b5c15c81090d122b3c566c25f10711a4e2818269037a190c3498a9b043e2b445638305060e0b5c15c847702121a2456783ad06fa177456685848d13012404346878d1217dc3434ad1843e1a4c32183a707962b1c567c305060e0b5c16f82e1057201e40838ace952710bc4338533152524761bc891c959b1a5410f8307020e2b34567c039006e0352566c695043e14bc564830505c20b7c03c8acb8092037a564c3ad074e177a563c25f0f5d2b1616e83048a0710b455e44fd8a0617c427e4ac38ab2155c4784ac186ea0dfc2414abf8042063a55ec269157a1f0a246c25f107d121e2468377090d2af612f883f085e108445088d91577013c55cc0c301b928c60238a30956f1e0c03c4ab586320da2559c48f082d2ac626b84d90b5d2abe2a281b8955b053c0d481ce955706a40a04aa98bda17c40b8859d0a2d2a9e1108aa5809a0652551c24d03292a86113828f047d2a7e3118674953b016408946a78ea61a9c00146fb8e9e1bea54dc25f105d2a6606e80df0112033a54bc04f03292a561b08a0506d12a4e02783689523185426f860a951f17dc2f68a8d8ade19821f4c41908360fa42574a8b8c522a2622e8648950b2a1420b47098e120dc2543c5fb07f92a163048254950718fc51c4407851e) (ReplayFast.packedGroup 6 0x14dc389871f0c4619243ab87670eca03fc3fa804f01ba26fc06188b28feb21fc3fa889e937f037c06e8089018602fc0588889113e00a4015818f152a05bc4ccc3c700f103fe15e8a9f091e130c1d380ff078e2b3a38fc8e3157622aa29bc99f15762baa096c62904de09c454f86730a6e04b40f180e301d20e8c0d084990e3e1b624a7c2dd0d2a0c123f1c7db15761f8a4a5c25f07e21f4c4168835107e20f422f8407009e0a04379875701ba037c42288490ece02f439880b10052065c0c785310a56057c4208843123b163c50047f58c3e030c06e80d914860952389c2dd0e251bce34b84a1098903ae00286c900020a9c12f82ff057a0b4416982d505ae20e43e9807910920a8c22f86230c921d5c3b38765153e123c217842d106a03ac41f46a9868e29e2140c69f13c102be34a894a800b1b2400083f1055e00141348a9305fe1ef414080ae859f186431e868a837728cc16740af855e0b6416d8acf00b20444089808b015e03ec0048029070606ea2bec17103f1121e3548002837706ec0e743818082063a140c2af090e2672002c6c9000200141d583a7085a1fd2002c2af05fe0c1c321800505022b3c16c82db00b22a74088809d014603ec1bb838306fe24cc00b83810d3e15f451781cf02721de21c0c05905ba190c35085d10d110a063218005055e0bfc183825f106610b441f86970d3e1bcc02c805d085e108441a883d009e037408f80bd00f22b9c00b4005855e0bfc12f82d1133a20cc02c8a9d0502001404e80a307011fd626188b68ef301243354777835607423a3c40701c21d8c13886f18dee1bc2379c11102261bcc08d808b05ea03ec0f7837707060dfc0e78a2f0af91bce08881d5023607bc17a46d58ece1baa1c0c689155a055c18385d1071e005c1c0857c8d9310fc57c4541818e0952243c059000a044c088802901e202ba21fca4515350db63b3874685030ab402c8a9d03aa02740518aec821318fc13e40eb878e130a002c2ad022209dc0e7400182120a0400287f30fea1de43fd800101d609a43d5821d041a0db403c894f017e0e6602180dc86db1fcc3fd8779043a0db44e940eb8ff61de410e8ace8003000432183f1090e1fec3bc80eb097e0db41cc84310f550e660118acf13a60bfc11882b886db187c21f402380921a2406f83990046019a075c0010c860c14540830680030db42a0845301fa00043fd87790fea087410680eb00f2027405180bf133115062a0836c8d7b123c209454188a603f400082ff020e0364061843f88421ffa1b6c2690f5503ae10e820d00f202fc06a80430306253c12840018ff61de43fc8777057a0b741688acf10161fc403d8623044e0a3c20387570ece1bac3b289f704e219cc54f853703c6045421f806f0d7a1d5436486d501d600040d0400585020db454c82130009122e21084310f81112630f80c904a9106e22484450d090016002841b0c860fc4245891d090e26fc3368ac115e61bcc13487570ec61ea43d887670dee026c11387310eca1b9411f8143060a09a43db87730c46106c32183f10916121c34f87c9085e10843dc87c10e76187c0648ad90a82065c0c787c70a62057c2c78509099a1f12560c00508360a9c17f49bf800a106c32183f1090e295c389c697060912f656d868502de180c129441b85a20b7415e864307e2122c48e848708a61bcc3ab875d0ece1d443b2871314ae188c3398a9f091e106c25e842f084210c43dc87c10f521f24026861f0136163c56f87c6897b1a7c504441b959e00361348772800b190c1f8848b090e003418284bf097a0fc4002842f084203fc02780dd01be030c05d8889152a00ac05840ff90fe227c30f89bf01860d2c20d400d87e2190c002848b01fe2b3a002c00d0072001401b80b101a903fe32183f1090e0124560842f084203fc06e4afb885e213a57cc2690f65120e2cf85dc86db0a042418a9904260db257ac0c308292ade4298ab686db0abc17f82af08a60af41348307097e0db41138629051e101c3ab87670dd609c413780e103322be402c810515ea037c06c803701862b3c21088b295f318a408581d5039e024c2a5814312690db616888530f061ec41b68ace95eb1ef43b98ace95330a041348a9895e310bc433448395e2084c57882af0c860fc42418281085a1e7457a4af785a20bfa57ac99f130e2bac06182ff01ba012c5674af1885a21c2576c1a9002d213631f85390a7e2bc4341413d85522bb4426413b827a04ec3054af385460a3c3ea4af18bfa09f2140c28104be2bbe217883495db18f416b82a904221a5450580ef04f609fc2fe8237155e1a0a38fc6f50e3d2bae217842d11412ba630d895294ef15b40ab84fc8503042454d828115251d66039807105e90a0653b864307e20a0412f8ad51066084c02780df01ba02243ac891d016200240aa8023032e063c298852b02f607b40e983970af91d660278213055e041405182ff002e1d64573c1f30cd52b961d583a7098d105620a85fb08351bce22984070de6218c1518ae38c461922245c37306f6122a560c3c70096021c02c805701ba037c04480b0946728cc03749ff871a0f4a3acc14f13b219ac0e7852b12710a063ac8a9284f70a04301827a930f10b421887c28eb3013c1f88759130d267e216842111b1120e1b9837b0905261e3218ac1090e087c2998195032e))) (q (ReplayFast.packedGroup 6 0x2c96316867096470cc450a4b2183f616e258fc02d06752c7605685b892d7154c2db40b38c6a11a433240ad92d6141a003c0ad000e02ca58dc21d060d2c66053809f12f113f619c802909f92c5e0a9815b12212c5626b851a9627182420049c78a5e271a588c82d0c52211a587c7070eb904e60f68138961b08e4078827e827304e40dc420f8442083a585c2011613268c27349d78462275a583c401160b00ac19e4999898a132425289989443118c24e84c482f32b3c129825502f22882581c233046a0c42580c611065e13fc2f8860508052bfe338895b0b6916962d2868295fb280c4aec95d0b6d2bce494875f0c8d2bb6323895d0b692b9e2cb86390d012b7e2938adb8c3a137c0bb851695b30b143394ac1886e2272558c58d0ce52abe17f8449041526f616e89bc9553162c2834aa789b614023a8c8c5002a002c00987508ee722bc3b949058c6a18cc3de800b12092a7630685690cc12a5631986350e6d1c9654a872495331cdc2b78876802f15c42bd8016952b15a42ba8017918200540058013002d1c9647888bb0ade00540058724950318cc31a893894fb1fb42bd856712710b2e16682cb14f924163de86330c6a241253cc6910d3a23b24bbc97710f5295e1cf83a50b71291e18a83170c15291634e869b11d1290e15e89888aef15dc3068668946f0e941d18670946718bc16385930ce528be15e82fe9457123c512c58f0ce12816195852309f126ce4d9876893ff256c2db49358c66158c334477380161dca139c0e504e51cde43589348587002c39b42c185820b0c35849e98aea158c49cc81b1271273629c85a8937f094c12b811f011203324ddc839002a002c009874c93671ca427449a3931e16da4cfc62f131126460f585a89313163c339497d899a142a4a8c11b024611424a5c2b10ae2199a24ac491092a259a392c0130e49252640d86670cca157c2b7863512730054009800b0e9124d600a801300161d2a001c0030dae0682483c3470a2a18142094905802a004c3a74737802a004c39b4773802a1dca38cc71906891ab60cd86ac872713fc27d83930675225e2f78601080122562f889e89127012403c489185a20a9c447c21305fd04260d481090029223645b84350f79219643288b69113226c21988b6910f20fc21a87ae91071d4c21a874e90ff19042284865884a22ca419c83312921ee2419c427086e1f0240ac4330f711fd620a84170c3604b23f1c61109b2182a3ecc23105ce26ea3dbc239046e0dfa3d2c04b0792021a3d1c61112091e7e1cb839308091e7611882e70c7a09f23ccc041010d1e5e2fe89b28f2b18442804793933a01e4077827a8f1b08dc14147898bde180420147758bea182420245198a3217e428e477380261d123b3c31108091d6e43581ad001621ac0d481ad00261d2a370c2df0dc102be34a80ae834b0ab40d247558c5224d200bc7a3002d1d4e3ce87528ea31e943a8474f8ee61d3a3a6c7810e991d2e3c3874a8e931df43a447458f2e221a3a1c7990e891ce63d087428e6f1dd439c47258f3e1cda38ec7a70e491bd63c6871c89330ea424c43858f2a0e122d7c7930de90c4e01e8312869b00ec2d7434987520d32185c3a9069104b61d4812c806b0e841858034870b1e241c24015802a0e12005c00b0709004e0098384802f224c00b4753911a005a3a8c895002d1d3e3db80168e9b20cc00b474b90ca005a3a4c815002d1d1644480168e87224400b47398fb2005a39bc88f002d1c9644b80168e3b21fc00b46f59106005a1bfc37f002d0c4e1898016862b0c5400b437586ea005a188c311002d0c5e18b80168dbb1bd436e46d98dea1b62363c6f50d8d0dc638e837080df1c7403740038e3a000a38dc71d0e351b463a786d08dfb1d3c37e46bf8eaa1afa380c7550e01121e3aa84868e2b1d5439c46cd8ea61b32383c7510e0d1b0e3ad86c28ddb1d6c37647118e8a1d0a387c7450e6d110e3b384428bd71d342f547078e9617aa361c7490bd50ee639283b888871c54221430d8e220c3235fc70f06190dc6383837080df1b0c03746b18d7e01ba001c6b10005014e1488052827b00e44c840af815e04f2349cac90d25035e00d80d68ecb002c52341a58462069239dc31712f91cc64d18988815f086c057471f8a662a9a26ac68d144912661898a0487c314bc4e64165806605920b3c03302cd0c3618683e087730c3c26a434587461262193c309064d00d601a8344816f0e7c1dc4031806202da37bc52915511bae1d68ab08dcb0e9c4ff42cf85ce0b3a364c60f14550cee188833a80a300dc02843d1874e0f421e7c3a7079d0f4e1d383d2879b0e9c1e640cd80720332067c039019d032e01c80ca8b5f07b449c45a9875a16a20bdc03b02f516b64cf8906895f0eac25743ef862a0fba19ec3110679169e1d685a68b570eb42d54537875a16b2271c31709c512c61d584b0895b0eac256434d86260d321a4c31306910d2e1d685ae825b0c4c1a5410383e22aba07fc103146d03ae01c8950800b1b240de8001000a03ac5798269085e10b421080ff0f7a2a4c3d487b7130e122c3d887b908be026c389861f044e18a42038a570eae1d8c3b386f70dd61cc43b286e51542050c09682bd060a1a7c3e4873b01922b640cb818f0a6214ac0af87c5123a1f1a07fc421085a10bc579894b0fc6117c210842f07e2) (q (ReplayFast.packedGroup 6 0x87c17f49798abe199a236c46d1019224e34a840689270b4c0d9827c880f0c1c180822313b502be3c08839080e2b8c057882c88db2fac2498bef05ee000441d846d0f0220e4549821f05fe2d1406f811f1125124e5f782f7000220ec5f2847d0d2a2124311869f107e11b4229807304222f7432487570daa255c54982ff057a0b4c249882d107a089c1388b4501be038405e804302161d34031814f12f12f762cc80730f0220e414782a1105a1fbc31f899d036609f42b086070a9111b640682f717c211b4423800110760294549446d8d3611b42408bdd17d2198a5f0c80d07f620ec5f08bef908e2fb634d8beb843e0c1a5f4c63313751e3631f878c815f02bc4244be78aba13ea5f2c47d08d626ea5f1c00110752f761cb8bdc97c30bdc0004bdf9526203202ac05502252f762368bdb8abe26ea1f9c3eb07e52aae11b84df029e2aaa5dbc5730ac21d425cfc63f0a7e0a1243fc0f310fd2e5630784690cc12dc602480d48e470f8c391458787520eb428c457f8afe0de42c34b5f86122e7a59ec3a5167926665728998946318fc5b846a786121a9a084c23702111d965188764933714944cd4809801e2022545c29515151dde2b28776870308541c04a178c22285a554c5fd176d29e62988b948e47183c391459f8d2a167a532c61f14c929a626b8a68938f18344e34a0589ae2812533c61f14cd25de2b48b5e926b183449a40178ace005a4a5ca7912ed126634d894a807b00f424c4349807a0d22096c03d02591dde0a9877687b30f641ed86b30dfe1c2401a8aa897b311142584bd7835a0a0a5eac32f08052f4e2b3866281ff046c07f4bd180e2012406780dc979f205c211881e979b0e2c1e84bcb8bf217b427d4bc985fe0c1415586a0978f05cc30e8b14976b08745be498585a208c4129438182aa0e02066c61f019906e6295861d02e60d1c0dc851b043a08345da41b982e614ac0dc8984946314c451841b98c0e17e40b9852b03712f1617d8660978714c427c4bc18aa607f42db4a17865e14c450b4bbf815202843a44bbd86022c6c5674bbb945e262258ac52516292ee639a876b133d2ede304824b08392ed63038448931f154c5d4898f13f10c2e01e830a88932b3c2248078976702040288192976308c40b782e304a52ebe15984810ccd2eb61298bab8c12104a5d4c1490aa6281a020c21d0082065a5d3c269174b09944064ba393ba267a5d0c4df02da145a404c01110112e7e18d831f12412e7612b811f04a5098613087b2973700ac19d492b8aa605244958a0697330a840a4823e815b02b42da4b978e5a19325c7c40308020e4419e4b8d807200ec12b4a838aa22bcc5c449658322007c0ca480984662592382c2330e091e4e3c98829051620223c9c28f05261fb2066c08f019906e65c68253032a0134567411984620b44154825504a605bc0b58b8f0426087403c879302322a0c0dc4b95808e2e4e0ac81969723154457e4b4b8aa22d2c5c44b8f85520bfa5c6c037007606525c5c53f0371167e16f859f0d052e262a88a0684c309843d74b87875a0eac3404b858a720d2a5c1c58f0eae24b45004b8184520b141234b7f809e065a5bec04d032d033608c80cc96f71d7c388875712ae163c4fc84b70ce12de6119817704ad2dde4ee8a9e96eb008419f4b7384660c4a040c1910102064a5b8c3830a8a0a0c04780f696df155c3aa4b6d8136025c3df4b6b85460a6443c4a898c462a22533c23514cd266e26b815902a20c4c28d42c38fbe0b0a128c99b04a12da634d89708a3b186c29583470a392d9e43182950fd52d960f781f3028124561d483ab075a185c48a841c94d70e6c5354b4f852209c258cc0150026002c1c2823b148d2ade566881a92f315843bb454f8c4a153c3234259843a08345678079017e0962430c0bb1305217e061861f12bd1fc6049823e8f071e0c42c82690f622d3c21288570866030c362884e8f07099c425825f04d220b43d88b6710c20a8c5b2871310c61e0c02780dd01be022406188570842215458c80a7032a063c4bc852b0a66050c335885d10be1fc4266855114ff29fc4db47838f06213c2178855084e215c06183e30fea265406e84a300922ada5b3c267109609a43d8825f105a03f4272869d10a61e0c5b28713060a2b3c16d804901be037412680890186063c01480b10c1e11c426484c5078e0f04258833d14392d964298783043a08345678079017e247c4cb80d90086060c4bc808d04a12d0622b8b4082f318740bc46f98b2e269a353c6a70df20c9a58cc16b1632037a48fc0bf01b9077e307891e83bb077c0ee850896c705cc30e825296c3013c1b34b5f8a422d7626b8b5b8c1a13e25acc59509ba145a5abc60d0cc92d5616e830093f718444fd4b5384be203a5a8c149101d2d3e12f882c969b085c2ec4b4b8e5a280a4ffc9ff0ce52d263b4872909cd2c262a88b08968f02941ff4b45814a03625a1c5fb08052d063138648936326c43264b3f8a9a18943234b3d8b2616344b34b3b803a00a40c946798cf207dc1784b398aa2296a59bc58f14f52cd61b0831909cd2cce33285cb0cd1032e20c8413024202240654b3187220cfa1f4c41508320fa4304812308912c7e58f84f8965f037c04480ce965718ac5954b2d87c60ff224ac58f131219dc3158494965718b44b34b2989ba182a593c4690801) (ReplayFast.packedGroup 6 0x182a4d7c47b1189096e173823104b5268e0b98937162926760b7807892fb230427f446d87c611b249bc23516e5245623789e69193002c00980150e850d4623883e30c160d4459648c58026002c00a875291830ce419a88bd870a22ee0098015062122de009801500161ce2459c089015522be19883fe913721dc2af8a9891271a3454e488d8ade0ef42eb4889807200ec12847e1919a11e43f0486b89ae055c27f486582ae135c49b40af87c61e8a00bc017015d06e600b81b890a7005c56e46ed802e1bb20e6c0170399101e00b840684b3005c12c4839802e2c6208cc0170231112600b84489037005c5de43e9802e0fa20bcc01702f1083e00b820e8ff7005c557400b802e002a009c0170025082e00b820a802b005c00a47df802e2b3a3dec01715a10ba600b82e88f23005c4ed413d802e04f23c6c01713a51e0600b8a0a8dc3005c4ce4587802e1b8203cc01700f10eb619b83fe87572dac3f4829b0fad0ea64cd8a3e874f008419e43738a4a0dca1cec3fd005610021bdc3fd08022714582437389ae266c3b28bb286c7020c042819486a310040158b0285830cbc1ff40179036005c58841dd8da20b0200bc017118a2adc1a8869d15c9005e00b88c90f0221ac1b9869715c9005e00b87810c8616c41d383ab0cda0d8c350881b06f6206c0ee83a91136109c1ce43a987520e9c29889ae83bb206c00b85b10cda190c1b186a10f020e9c1d581dd06f722bc00084c285e7084c00241dd802e16c4336864306c61a8440d88bb074e0eac17987df0546097c0ee8839117a0dec2c3852b1166109c44d436390360d8c12f826910720eb43de439d9166097c1bd883883bb005c26685510f021e441ce86231406163c5a587b70eae2bb40a4892d12ae01f40ee8a251312045c35d458782e6161a392c31909d917ae2aa84610c99176e2ab8646819b094c0668250875b0ea41d58af486e7219430b88b707520eac392401791820dcc00b83a7075a17ac2ed472590ca10b44a288ae8d9702ec12b45eb9036087c588441d8c3e297a1b9c78106e50d461a8888c86f70ea41d5837c86e7005c46083a7075a21ac299821f0bba1a7c444435187520eac1a8436395ca21921a8caf510c9005e460836306f6005c5db83510ada22ec2a583730b96107410b819510360a6c134886b0f7a1a7c2f5441d8f1a22f410b81910286281c40d872b04ce1d744358a030d2a23221b9c217074e0eb42ef853315ca22221a8c8c106c615b445d837b002e2edc10b854b074e0eb40af83730bbe14a429988bd1136206c566841d04ce21ac1a88647050e0c1a1a8c4cd0eae1d74496872b12fa0d44273441d8c42188c5a288c886fb187c4a24373903623042e5826706e61a7c4354363918210741b1889286e72224446804f0d950d8e1be83730d36161440d869f0b96174c1d483a704d21ef4444804f06c613d434f82690f7a065c2f5c04f11111076392815f0ff6152c46083a906fa0e9c1d58373075a1e04435821f13d6177c45d85850a5214cc45e889b099a2b24429881b0292089c5038727125224b4285834304be09a445988390f7a030c30f8915083a23241ea862f0bd51c963fd88c10e4a206c1be83730b0a2c44297821f13d61a7c1d483a70322222427a8363009e268c40d49af865e0d7a392c8c106f60df43928ac9135e224a5a2c619170d26be429878d117a13342a583a906f60df41d38373075a2da410f8533113626bc14382b30586206c113814909d21cbc4a3823f04d2097c04d87bd107222bc42f8427116526be4d788889623099c4354ac99592173c299881b1112099c43582ab135d2b261d383ad16d2224a4f5c52f043e2b224d1c2690f79224e3c0886a8f1b14a42c3478184ce206a0ebc1f70a6d04262a989a31751018e0318a06815f02bc15681a90212053c3c081d701de27aa057c2ad021206a40078009015e0054449878c8d6f1b8c35b89290eba28f2555c00110d927c630e817704a527ae1cb81108d7b24b44ab8b37144a0d0435e496383d616aa0d2c82904be211a084c00f001202bc156805f034a042248bc16d1555224e07787808f6f163c5c84781801e2ab410a89ea8eb3097c42145c38c1e258a179c473098507362b285c2834b06a40078009015e0ab411b805f00b200544ce82e909c21e3431f811b034a0bcc5b281f7039a1522376c57b0ace00522e1c579002915ce4138989104912d62a884ec88db0ca423e83fc84f30cc4054840284ef198c1cb866481c311a423d89ba815f0ab407986410f6e27c2031c58f1345016e2ef838f0bb1006e00d821b05fe016c00d821b08da1e0441c899d00b2044448b80f30ae615844dd405b88da2d1408780e1003620b424c8847101a0a3c1138b1104361e0441c8893060e0bfc424869f057a20fc13886d50dda1d5c3b480af096a19d200dc7811072006c4498848803719b400d846d00c6044c03f805b021e0154111830705fe1d6407980f104ee09e44dd874d09c227642e585c30a91018e00d822300c52f760da878c8037006c5a2c21f00c70c1c34f8063107d221e1138b9880c7203454980a5085a20ea00dc46d0f0220e4087801b06ee018c5258b450f0220e450583070d3e03644434063933a03bc50582fe803711b4089806317ba20e43c08079141611b4089801b004a0bfc0f9818e97bb11b40878b458236)))) (q (q (ReplayFast.packedGroup 6 0x18c44494297852e0a643f64297853a0a5c3e84c6382da05025aec44d096129461e48a50844b0894113882c938b23142af88e88fd30b9c129457988ea15ec4e04545938a15d45ae41f18a8a07c42d444ad870a004c2bc44778fd211dc475411d8fb2047422784ac92db113c4b64c618c321c1262fc545027108b651b862311850676116819d13ed31760b4814097af18fc5eb433b872a0cea58fcb1f09f5316e00b873898b3108440f4be197c22fba62bc825068e207a5fdc61f17f522f61ce83fd065222f262ac58f0401314e31189e496cb1804319863516c9314631989ae989f18fc3f14c4d829229fa60ec56b09f1304632088c08d7f0d1435f871697eb057c48e4b27964e10025f3c0a902252f6e4e483fe964f0ff41ce80a1062129fe2ac8a7e960313645f34aa3865e14c44d68b27160122be299820f13b10b9605388ae85c70b94171820f00f2012455180dc971f00b41884b6591820ff25a5c56f17b500fe053803e96930284054874e8ddb1bb43344a47809e010c5c74547983e113c14144e391c2030c3e5413f8a8e04fc27145798016005452343d98a4a15e21ebc3d707b12c6630e8b1886a3187c1a849d38c22274a595c61d16911ef630c87bc8d5314ac3544b118c3e2c42444c38d071e199a33bc67716550d46307835086f7183c1bd47fb91121fea4e9c61d13a52d262928b6487d3187c1f44b45855a3072007c00f17e92ade30e8b4493b717f44ed49d58c3e2752203c695080d031611a80c48ecb17f43b248658a422192435c52510d527c611989f0882f187c20b49878966261a4d7c471135d27ae30689ea84b7186412d4a418c3a2ada4e4c395182115e626b89c8890301240c742bf8c1a120201cc039019201e2102c989099a2d220ffc61f148107762bc8565127104ae2c785510c46280c5a587b715da1d5c10281ff073e24b44ab891d0ce600cc09582bf03b9312e23a857b0ccd31262bd89ba825f04bc0b3430f86120c3c2734c1d81e230740874a57946e256c52b4c1d88ce11dc60e863f002507760ee8164988f09ac5f040ed8a66083c5be816f0321031606280ed01212df6299820f16fa01e2483c61b120d2f865f0890292d7030406e4201840225aa5f0c267187a10bc40b804f15722f82621c04f02e614ac0ca861d007a2b6c303831704a62cec0f48c42988b0ebc1b04c4381b2037c05f8a989883154457984b4987f17e42a44be188422f8257ec58f15f930f613387ac987726dc2ac8c398e5a281a19dc027067530de2b685e0882f0fac0638416890312042ba8668986b099c5de8af887b70f6c1b64c338df60c9a534ca9d14d225da618c4d909f5261e21a89870f7d2c9e053873a93d713644f546b38c1e0f94593430d8d660c32583cb07165930b6616882e985f098c6164c2b920230ac616c25f102130ae1318901920220ba5decc2b1022098c5de4677874a0e8c33b4c2b84be2ef2614c58f0211308e0ac8c22984f05540a7874c984b055c5e54bbd977a20345de8b72984705443a64c13813e304a60fc27d183e0a0a610c46911812cae59e8b2b0ce518b633b86750c5a2cf260fc11b01ed307611c80f117ae004a5d5c5fd175526be23489ae9823009c19e4c05971e00b42014bbd980a2ef2603c983014e0c4a602cc11180e301460d4c07980e306e212886e9827029c3a54c078c3e301a608cc111825270e0b9861d0a4a266c4e14c11982230160b9861d0186301453389ab07320c4a60cc42d1039302e0278c0a982710946094c0b8a66083c5098c0a9827304c30f8be0982f013c60ac32f0a620d92609cc071823099c607c425103d30362998826981727644d24c079576301a4e5c04f0a62272c1b28333134a302605d80dc980f04b4602890c95672acc5124bfd814a2ff2211c4231195301606183e8980702ec4bd4c01833205025ffc32f0a5a0d7a5fec60f08fe0ad444b866897f718dc307860a97ab18445ea4bf98c122fde49b8a6497eb053c0c78209042a01e25f9c16f031d2ef65de887097e3121c36781648ecf0c543b34bef84ce20724cec889133a09425f4c2670fa12f96133882497c3099c40f4a99806e2a623e7c56f12710a6614c87ce977b099c4104a69872229a25c3c0a5170d2ede133874896f318745bc4a6992ee15a419d802d14d12ece31b8662970f0274051874490ff0f9443f4b298c662ca255bc4df156d2756061885f025a013c4c180db014e24dc4ea873896e7099c41749a384d2099c3d947658bea181c0b9876513452dae133886e96d311ec572c00b002a2b9250ac61114292d960b98a5f162a24dc12b4b4d82e6094250ac33914292d160b98258963305cc12c819482b70ce40ad87949623030c4eb4b058a522d324e4c60d02ae2722572c0130e9d2b7606c80df0182012403c4ad188d62302567c20f12252b361988402959311fc5a34ac18bae021604285d8956f05dc28d47bd971a1ef43c649cb82d6272a20fcab7083e10ac44f4ab79196108c44e403f807e037a557c04b01bd2a66025807892bb25743234a5f808605cc59d80d48ecb14943b24a0b8052063a4e8c9d10f651f562188ac0807b147c01e85168513282c14c82890fa923563488b54853721b414d88d49417212c14687d682330acc40d403b823200ec4c249eb8ac614024edc60702e6146c4b2893693a7149426b8a291346) (q (ReplayFast.packedGroup 6 0x11f41948b46912b013c295819290f7135c52e40db809e187c061885f1356301c06d444f889e29b2437c027072a0cfa431c2270c5e0db2020c1590081202e29489db16c51fae1f580bd08311fa622e83508fb30b744ac46ad8c5e09c44fb80e301ca1ab23d3c01918651c8e2f68a868e3b0cc419488ba8b4b18e42d246f3954614c460b8a2902a20c4a174c829052a1f4204bc92705d2025c238860f080217ec1ff83290c121fa434781df0a721a0c38e8903174e1c8c40886f30f591c8e12f882f0de62a4a38ecb8d05da266204bc9270966025c0ef8a731295025e23882e907fe0cc4307840107ce1c7449383290c121fa419785fb112a1c8c2b3853f0a7229d440588f50632249c34e866510560a1c15982ab02921fac43182270f4e23ec266867d012e1f34264835d01bd1e9e47f8c6285d321bc23889270c1e024c43d82e90f4e23f441587d90d3a077c33285790a960a1c15582b1070a218c40585630a72089c47a8149047e1b8c4948ba911f613b418c83fd165a0f9c134825f0f9a310c42448ff826200f23ecc92710f60ba453a457988e2279a174c4710c1e1a3c0ef86650af22684052893f122a0adc17489e707090ba6347853f099213141e3896d0fb226cc47f82e8936714e434185fd173d2456238860f0d1e077c48a83850a721bce23886f30d1e1314252860f127e269c06784c9078e2b5406e879106ba31ac34149a188e2183c44d89b313420e124d9c4710d1e279a4d0c68f03be14e44d38963974e248e54987ac8af31a3c238860f0af2159c1c2489b98de09ac61e487b896621ec4a5868f14e521ee23883e50f46183c1c1837710de249c0ef86650b020ac45108a74870b0e1400a800b00260c4418a83fc90df11c434c89e08fd3183c35984010bf612b23c3c62f15b11d6e0f785488e1718a41b6467d934208fa2f2c63f18210fee587864a86a3155c152864c85e31bec38542e38792177a15dc6190fd104561648271022a19d2144c60d085e2d943df425b85562eca0e3c46916d106d6326845b0e0505f60da827c8117071c045881102860a240a88131029e04cc09b813502fa0b8c57c881110e61fcc008828701261e1c05282bb056e11c431b825b10f60bc412f823f105e17942f4835110de0fec43a867d0d4719e45d4467d88e221dc34c85330cc20dec1f2889a8cf31c9c4ab892d166e103c51243fb8a5218744f8803d10ee0af42c48553136619ca178c6e312520bc443b8553175213b443a83190a562cb433c42f198ce14a443a425b8c6e096c54d42e3851204d409b8133029e04c400881c705c6022a0bec289026a04dc099814f026200440e3808b02fa12cc171c81104d2097c3d9882f014a2ef415b863d04b7096c30c82e7147505f6408828902a204dc0a781c701160a1c04981430f0e21c4178872f0e56251c3a0825f047e20bc13482270f66212c05282bb08e218dc1a8886f07f61984171834902fa151e213886682fb04d40a8804f06ce27641e387bd02f90fee0a787f302a221cc34c868f084e21dc4338553009e27640fd817d0b6e162456d42f190e2204443987f30f0e31bc05282bb056e11c431b825f105e0d4417886610d32252c43b8553175213a443a85e315b62de44f88589057a27fc06981fb13b10bc63c3854b140e21d4171cadb16f227c45208539017e248c4b1830a851320440148288838f204401482890c1e022c408814f038e0aea045c08b0c1e21e4308887307f617bc2fa88110052024c0a1826904be1ecc417809f014a1d2c0a781330fe61564178887b177a0b8c3518755098a151c42542f18ab21e743aa884a81170bc443d8811011621dc0148af9013e1d2c12f8131026a20bc30c87bd13561c7c061867990ce0eae213886e85e30bc4439808b10ee204401481430cda2be404f80a5177a1d2c0a787f304be20bc63882e381261e1c43c85590eaa212c17183ab136e30e443a42e38a520b8c4f841e3858e09bc0f1867285e3204401482f081172044014808b029e0a22045c8110052022c178c15105131d2c04f8af881171fcc144808b102200a40a1815d002204c40998137026a02ac43985530b62024c12f882f0eb621d45b1861d16f22e74061803d03ee28c4425867905e21d5433e8a9110f20fdc3324a318f3a28c42d5475b84be20bc50387270e5e1cac4ab89470eba08fc2f282270c8e212c43c879d0c6e21ec521827c8513071c408408b9022022c3f9829f0fae071e0528af881172044014814f0e96022c04680a107560a2431b8283038e19a4234847b0eb52f5e045808d17ad31ce31b866498e321dc34c84710cce199431a889a98cf25fc50383190a96156443c86990c1e319a0bec18701be05f404480dc82fb21ec43a818702fa050c43981fb0f0e2cec3a5814f0fe6018c43b820f18de204412f891f105d31be3d98c6d84d22042031c55300c5258e0b9804f018602ec567819512c6310a635c5fb0bda31a623883fc98cf11c40ef860107f92eb64968957123a2cdc4c48a2502be0d0415e848f1759319605480a10e9530de0b5800e942314bc61b472d8c3214a450840c58ab228f201bc03700861d9a03ac075018a0c4233bc72d09d90ed610f894e87630ec41da86768ad715ac2f04c3182e62d8c303851a95a3100c5688400983b15946184541846a1502449c8c118390a760a881908533) (ReplayFast.packedGroup 6 0x82e006820a862300341884317801a0c5a1bfc00d06fd269600689a4922300344884315801a0c521bac00d06e91fd600687f4800b003400247df801a1f7a3c8c00d0f211e36006878c8f0300343c046e1801a1b8239dc00d0e75161e006858680f3003403c49d39386209a4e6c25f104d270e13487c88d5b0a4435649b997f226ce0618398935305b428c401b905e1f4c00d8844812f00344d4874f05ee0dd41bf89110cda2ef404b860f096626bc1c249a984d21d22441c00d0e9e0c4418a843111061d143078c688a0b141457c41d78a0a075a4c8c50514811bae28286ea91ff14144c8413f8a0a04fa0f8c50503e100de47f803690f721ec01b4895912a00da405c80b006d1cb63968036933714144e64999986200da2a2c545006d25de5748036920f241c01b4975974200da4b6cb63006d254e5e3803687b30f6401b491794d200da48ac9c3006d244e594803691fb2adc01b48fb92a600da3b2c765006d23e64ed803691ef2c1401b486590ca00da477cacf006d239e5a6803691bb274c01b486b90d600da354c6a9006d234652f8036914b2c6401b4875965600da01ec03d006d21764f8803687530ea401b437386e600da0dcc1b9006d15ce28285729087245c01b451d8a3a00da412cb15006d20164cd80368fcf2d6401b47c792ee00da0bcc179006d1e8650280368efb2b7c01b475995b600da37bc6f7006d15f62be80368e73286c01b470d947e00da30ec9b9006d05c60b880368a27144c01b416d82da00da0bbc177006d0d1e1a380368b3b167401b45a18b4200da2cac595006d143e28780368b47168c01b44df89be00da0b9c173006d185630a80368c37186c01b45878a0a161a294c529006d149629280368a5714ac01b45a98c3a00da291c523006d149e2938036869b14141a645a78a0a16a20bdc50502f5147e28f80368a33146401b45178a2e00da28dc51b006d145628a80368b3714142d345798b3600da288c511006d14de282853689bb137401b44d789ae00da1a4c50506910d2e282834a8a6b141429a412d8a0a04b2290c913006d0b5629080368503087c29785e083bf0c6419e84e70a56133401b400d8efa2b540064097988e1d1201bc999006e1f1c4738be510ea1c3434e8a3b104a1e8412f88431036046404b885305f202fc2bc891e812f0c143ef804901ba02241268a0b016100de3e388e717ca21d43868a3b104a1e84307847112ea24fc04b84010bf6097c06f8843006e020c3ef8704812f1f1c4738be510ea1c3434e8471098a123c4ba83af0c1e278440282d5104a024c39c8281012e279c47b89b303be198433288ef0a960aac0a4885d044e18bc11f86df0dc6255c3888675057a0c140fd85ba8e7328ec09688a511fa210c42f842711b91c3639c88f70f8e239c5f288750d3e1c3450f83cb104a1e8410f87e68e1b1f1c473870d11a2118c39c88f7104a1d645f288750f8e239c51d869f043e0c143d083b505b627543ef84b114111ce638688d111f21f1c4738a3b17ca21d441285b112da245412f884313aa0d244cc8093013e029c39c8a11060a265c47d80d3097e29d44ec89a906c214d2508c16b17ca21d451d88250f420b443ef885d00921de40c7880502862dba47dca3b0e1a2344053809f0e7205ac47c87c711ce2f9443a871311f6188c16a89970e0a034c391818f13520c640a18c4111dd266651d882504be210c38688d113aa237406f804f084e22924b6cbe510ea28ec038870d11a21e8447e88430fbe247c05f804301b2265c04f8738922b2f9443a87a110a51f9e18287df0eb11c364128759147610bc210870d114915e60c1825085ab1f1c473882505aa23e44cc857911a10b563e388e717ca21d434e82d48af30a1c5f2882500020a84151828f100a1f9c2bc885c85ab2f9443a8287104a1e84183830110a6084c16a88050516217245bc2ab060e0c0410e86e08af328ec5f2887514222454089427b8c7a1a0c3428579020609f413d823912d915e6008823712da09fa1d6c0a70759077e3e388e703be158c23885790f460f9445b45db8c52176a57cc1f7069527863e388e70d3a27841588c4b13652b6609c80cc95230a842ab8a0293c31f1c47382b114da312c4f08664950f186431882dd0d221a1253ac3f901bd075e1c18c1f0c0e15240eb853704f601dc2254a7385a208c413e4a6d85622f4a48ac0170f42245252ec2b5129926a60a889a88f8f1f1c21688d094630c1c18082190dc1284604e80a318b51f1e4128a310f8e097c42189d51421294634889a6948708dc0b582bb177a0b444cb80bf10a62f22520c3c900e614cc2ef8b8514a128ee3e38a3184d220920e4c1c9004a0572508c42511b90f861548af68203087c080804f07c20ae418341018a5e087c18382b90ada29dc5088157071604041e7499580862e4a14ec16b05391bae34d821f0ad214bc2ec860d017626544a7830506961bac3ef837916e2294404f8b1e922b016402e805f0dc21ce448a8b0c929b183c4a64a218d1a270222ac62708aa19124b4c62f12d1176e14985da93c3119445b49b38c6a18cc45b49a1817608d45b887bc928709c44a18646933323e414382a105460a3c40287e710ba11cc00b89990e7202845a2499980ba2f9a4acc16b01992456320863f116d240e1978ac8867324d419c86c9001523f612f88249177))) (q (q (ReplayFast.packedGroup 6 0x2a8c08e83e90b5a013c48f45ad9002097c551811d07d214c441f8bbd0fca200412f8aa3023a0fa441f88ed177a1e6c0278abb130616b21f4c83f11da2ef43cd8875107e23b45de879b025a0fa4486479b834e02ec05f80c30f361f64472890d0a621f96429829d14f21d4a3ecc2a1099a31323cdc0c312161c7e29582bb809e229208ecaa304be20fc08e82bb04ce21c416e88fd12da23e4295890c8577030c473826705ba21c208ecaa304be20fc3cd8abb15ba097c41f8aa306921e6c0d388010fb21f943ae811d0aae1c7a08ec25f107e0b7430c81a710020a84323840b0c4221644d3868504620aec62f811c8fcb1f9438fc71f11d11f660d382a10d2a23a42ab87d90eba1f963958ba9139623923ecc2dd0c321c140d3864d08162164118803b0f7a1f643f2875308be00fc466479b9546097c41f88a1025a243442f842f11991c7e13383b510e1195e0b9821f0e3e1f7c405459f87220e341b44577865e18440278a05182e05440ac8349134a0f8c04f8402891b167c03c440b851e246a0d3c1a710410fd61a387ea83ab15e434041a791d6290c307826710e2069c40081d506ee0e0c31a846907ca097c134883f0f860fd44728149091a16c42a983fd0b020c6433484ed050e0aac42c822708151236400814908d218d4307879b111622d44748a45043e0ed4332866113c62b6c56a88ed050e152c3f28859091a281c393872f0daa251c11f8099060a0af43ef807b132d123610f852915a6202a205c72f128e08fc04986b287eb102c46e41d583aa2a8a1d6c60f135e22f20eac1a704ce23ac0ea8a42866f18cc26e85950a91075643881d5075a231438e8337072a0e2c24689db07ea103c48643f591fa1a240bc43ad83aa0c6443888010c1e18cc1d684dd138a23a412f883f11fa05cc2d4898510b2089c14583f511ca05242a984ed0e5e251c11f80930aee2974489823513b6282c55f45778c122b2c0bc43f58b5205cc46e83e707510eb60ea8801091a0c641d6860f07ea102e2078349182e24321fac3f507f2291c53a43ad881e2364319837910e2183c2bb83ad0a96158c29c853f11ca13345d48727081619944d382ab11da21643178ae8881721c44a5865714e6297c42c43ad8c6621c430786690cc20aac4a588590c5e089c20541d590e207541d68933091928462b18a16938b14a434d821f0abe16542ec4997833a1ab2499c3f7135e183c201809f014e1d4c27082330c1624cc3ef824f14b124ce4cb80bf10a60bfc32c830487ef18242fd83f701be0124351c7df0f190eb6438880103aa183c1d685770b62097c41f83fd0c0a17ec1f383e311b21a8c37982e511ca1d4c382807f14220b74295885911da2ea431786788d47183c2d883fd07ce17ec1e683ff1592029c0338753143e1f7c3824577948a271433043ad90e220040ea860f0ae224cc30285fb07ce0f8c2bb83ad06e915de46c88e906f215dc472825f107e05ac382898505ba0b6442c88ed0b5618bc351803c80ff05ac38282590fbe276403f80830d1124ce30783fc8aef15d40a88aa68ae31a6c54641d58c1e180431989af07f9069e133887111d6290c30782b1034e26bc55185710c0218d431b88c50af60ff4109839503aa24cc0f782fe8ae321c40d389af0562183c3328669129615ec462857102aa053c49f87528ae312341f2860f056219a42bd854b0aee084c2b888e91122216431783fd11ca0c645748173112a063c021833c95d3103c26688d90cf2139a56fc4df14bb16a4119860a834f21c4158860f0c6629b44a581a7035a29cc24641a78ace18cc52e87e505620e0c1098859044e0a3412f8269107e1f0c0d3888f0fbe0b6c02480f9186e2b7c0ec818f00ae09344c1875295bf050c0aa823f0ea6024c11a8c02881f036c096885e881723644868a1711ca13342058a250ed21db4361870f081a2cda205c4cd0816103c3618733166d297e317895710c6102c51241a78ae223a42b382690f86097c41f86df12ae069c1ec8a1714be24320d3c6df12ae24b42b888e904d21f0c12f883f11ca069c52f84cd166e23642068862834f159c158860f0b52069c0aa814f0ea60f9c11a8912834f05cc10981d1112a063c0d3890d0092010c5fc84488ae30ac4307869b0ae21264628866295bb099c4384adb844e216456ac2ab00192b4e10f87df009214840cb819513b209345b8802913161bac3a94acf85560c1a55bc80b00921f7a554c7df0609088e180830704461f7a521ca43154709a43e141c5838a06fc2db42fd85fa214c534c0bf04a1297e5888abb01862164096862f133e289415e848f083a2aa41284a43919a16b4575825f157620fa13fc2ff04fe03bc4294a4182e6225251fc0bf00f128ee146823e8eb305dc3ac8ad304a528c611b81af18b9287e10e8688802f00440d48017183d15fe0de857e90370f8c30d860a801b003440d4119801a046245bc00d116d286e0068a309423003452146eb801a1baa38ec00d0e39282e0068b8e8de7003437942f3801a0bca504c00d164d28160068aa2915f003445749f1801a2df2076c00d01d9272e00689ca8ecf00343b349e7801a302a47ec00d11f927860068adc91df003447748a5801a22920dcc00d0371214e0068852880f00342034259801a0962224c00d0891276e0068b0293ab003458b4179801a05e2107c00d041d) (ReplayFast.packedGroup 6 0x150412a80bb1065108e329864f051218d431985ff0c1a1dcc00980150016282c5e1842f0de90e56144815902a20dd432784c70ca617fc36d881d08462d6c1ca838b04d2097c35187be884714c40c086a1113a299c21146db8c9e10b4263c101098d193e31a89e90caa0a2431a86330aea004c00580150ca61dcc623874b0c9e003412f8c2285130a2431a8633127218342ff89e90a020cac40b8653085e207234ccafb10a90a2634c86350c6617fc30682890026005400583110a021954327800d0d9b097c4dd42898d3218342ff8a6b0aea14041c5839104d2097c19586cd0ca610bc14486a38d4620ea366c8350f721a8e50f85f70c061a8a04dc09b10751a6632986990d4b311c5f746998ca618d431987370aea298434c46a1903a1a7e12f883a8d332bc4436468f886a1eb2329c6990ca614c43478816812f1cdc00980150016025a347c6990d1e194e3198635118217fc3298b5a8d3b03f405546998d3210cc11646998c1a2d9234bc2690f511a3e3198635118218043068697080a11ec009801500161a3a34bc5ff0c6618d446086530f2a1a640a886968d33027c298868c8d2f17fc31986351182194c3ca80290d1f14c437a46538c1a194c5b2468d84d21ee2105c301060e0b6c1054647843a2ed449d81968c5b0f1c08e45af8bbe060c28c455b888a11341fe454f87c62c1a283c3cb0f2113e629184d713f5134e1a3841289930eb404a855f0cc1131e1b78666898b0f142f0406980d22062261c095098308b433244bf8c52250a0f1c62f03c50456317811485e70bdc17944bd86ee224a25dc2a1189912ce299854e895f11ac43f44a58a5e29da251c22d0fc102b634d80ac894312cc350448989661222242c4b30909127e25986a4879f12cc1e743d389660f4a1e6c4b30799127625984ae823b131c08e449b8986047223cc4c5023911d6260811c88e7132408e447189360472233c46702391196232811c88c7118c08e446f897e04721e0c3c102390f2e1e5811c878f0f1c08e43c5878a047222cc4bb023910ae251811c877f129408e43bb893e04721d2c49d02390e8e250811c87430efc08e439f88de04721b7c47502390dae1dd811c857711cc08e429d88f2047212cc69f023908b6238811c84471a6408e41c18d1e04720c2c6970239040634e811c815b1a3434c8c34813318342ba87a080db0aac5f64069830a01a4036406b843e0c0a034c06900d6226429582bb0c59025630086330c6a0eb203ac61b068e146a036c2690f7501ae034826904be109c3dd8837116205cc4dc81fe80d301a4463806b099a22e4265826904be099c3dd883710d20ed430c82dd0e0a01b425e8a350f7a17d411a85af02b20fa444c8433023a1294429871280db099c43482690f7601a4463825f106e1a5c08e842511622aec2078899085622b2034c06b099a22e426985e3099601b451b876d0e1e09a412f82670f7620dc4348075117e01a4461869d023a10cc212842d113222c406d88ac80eb28dc3b489310d3614bc10f869f1186265414e811d0b5e01d417f82d105b621443728a8b0fb901d6297821f132a0a742d7823501761a7c08e869b118628dc3b48931050e0bec57186471512095422c854b0fba17b42fd84f9170e01d4372406d80d6133445c84d30bc609a412f82670f7620dc4348095118608b43b4876d12621c3c03488bf0a5e087c4ca829d044616bc14386470a96178418282d105b61f7c1e586e5020101a6036806907460e941d0839f15fe295c286855702ca081c36686da812b099c434825f106e09a43dd806b099a22e426985e30bd2132c440836f06d601b43c783a3074a0e841cf864302322b543ee8851051a02b445f8aff146e295c3b7876d128e1c3c28681650d9e1c542ad81c1047e026404a8bf0815b271c29786eb0ad205445058b5a80d70e8c1d285070e6a1dac03588bf04be099c41b8869043e0ed4463822d0ce21a6c567825880d701ac45c85070e661ca45d487f90e6a1dac1d183a507420e7c056825f04ce154441b886911862244158885111aa231c3178a2480d701ac0c2c26710d101ae3e188bf0a0e09a43dd87350ed60e8c0358531113210cc08e8185118e08b4512869d116e09663178850830b09a43dd862d0c321c4c0c2825880d71f0c45f806b0c5b097c41b406b8a0e1cd43b583a507420e7c03581fb163901ae440836b00d601a43c783a3053a26542d780bb046a26f4463822d144a18b431782bd10a20aac17f47c38a5e09a412f82670f7620dc434821f076a0a7446389950b5e1bac116876d0e1e141a2a7c21f152d141e1d083a50a0d06d62a781b48f370a9c50d473b865e1cea3a9c011001202aa3a3c5ed16851c2e5eb89d518391b9605d809d16e2268403c899d05b22ef210ac215041201e2172cab70a4104764108abd119a09a4133825f0f8621c441f870b081e24341a4804f123e013c430811d186e279c3a980a706620b9456586e506c11c2e385871f12191c2e0b985a90186299c4d583990ea51b2e30d83470195042e113828f0c52044c08584530e8d16b62998b7e871308d4365411d823a2082178c5a9130902de1c4832705e202da1f4c5311491069e114870a823b20040d382a104be20fc551811d11da2ef43cd83e911ca26dc3ec87630b52239c4a389d70fbe21645b88093110d0fa6400825f107e)) (q (ReplayFast.packedGroup 6 0x9260bc8535076a22ac45184cd025a217c44f887d0f16060c0c08143130a213c113862f07120fdc12486f50252053c38287f7057a1f7c3ec828b00f622a434d81190fb62b2c049867d047e1b7c36a886313ee2d3c35683dd033e066c07183228493060c0c081790a6a0ed445588a3031205543fb87d911521a6c1248253007e1f7a124c24906090fde0c189ab01aa00a437a424d844e28ea0e4c18302fe01243ef82508307093406e83f7039201240c18aa8849b0fdc0b781c904990fde0e4800d10ea214c17c8a68849b02fc1268a3500f10bf61fb83048393072421382fd02de13a405f807909c6034c05d81c902d605e430980a70e3d184e20483490622184c37a471f85fa05bc27184e901a602fc03c80bb02f20724204834902d6108444e87450056184e1b08425078d13a60e482fd02de138c0b580dd0732013c27486f5013e184a274c427039313a417e816f09c605ac0e481790d12037448f80bb018601e41a4889f0e86029c01588cb06c210b41e34689809e0124428889e89d30bf40b784e302d6072427480dd073201244288743013e1c7a274c2fd02de138c0b580bb01861d0c053871e89c72b2c51f80d885fb07240bc80d105fa07fc0c7804f008601243de87df0f1a094417f85f90bda17ec05d80bf01a601e4271864309d21a2444f881f0e8628c40a081a303621ffc15c87d911b62b4438fc42f11951a260bc81c903fe0bf40c7804f008601243de87df0f1a17e412880bb05fe034c2f680bf00f2034427184e90c8617ec21386f5102e28c40a081a303620ae43fb87d911462b44309c421113913a647184271155138e27484e3113e10cc08044e9884e22a421281008497237c471899f10ad07260e484e9031e092c06e44e983920fde48f885287df00ac4ed42e5851624aa0e4c235009e08cc02186f5084e26e43a141798e3e05cc47e81c9031e010c02481790fbe08d411988e712221bd41bf83750186109c46441c991fa0724024818b11f205e20e4c8c700e201cc40c814311fa0b940ec81730b521c7c06881c912da07fc12b82bd05ba02ec4668009029e137c01b85890b560de41c185390a8612c41f783f701be024c05280670d120ebc453841f09d2138c21388a889d315442da873d0e7e255c394893109d228f42f1867316cd107e41188f310b6200c561875487ef25b42d4860f12260fdc5e2866887df1c7c1f78adf0c26107c472865d10e1239620f810108f123360b981c903fe25b416e85a904ae02ec463807311fa0b9446688d98052037a466c911062e16ac01e41c98c12072406180d500522fda0e4c233046a181c463807311fa0b940b985a9007a072416e82490b5603540148910839316a43038173007a08d411988c700e6206447e82e50e3e28d417f81c90d12037c014891106ea16ac1e68184918f1c7c0bc87df046a08cc47380c301be231601488c38dea109c3a148a791fa0b9438f88a7084e237a43ac18f00922aa2351c95310321a8c43a876512da0c2c02481f7007122fe2198425114e2aec46f48bd87fe2f3404180de9173013c06d8c170692206245ac3e70629130630784c091630f1c23948ad87ce0cc418a407589be05b403a48a587961b82450c2bb014a24fc23c844f021d128e31b84a30c1e1992035c25900d5226612f87d09127084429481710321224613287ac81ef004c00a80f687d305641f4488b89ae13ea443c81d0f5a205c60b882291031a6c3ca487f84b20c12438c10100191c6612c800c8d5f1abc38c42f184b225ca0ecc17305e1015e10c805703b121a61e28472893f02b424f48598a6226b2428c61f0fbe2b5c22441e783ce05ea2d9c3af0b662cd241fc533078a0da241bc171139d1f9e29481730fcd2086307822d0cc1206643a80bb12291c2638487be90031b8413e432386461b923fcc42b02391fc611089908b4b07a40f28c3f0b491a4e299821f0d251f96149891a8fc311e41c6811c8fbb0dbc33047c393f2256c4cf470181ca03a438047bb824211e23d0c61f17591e5607c8a9c8f1f0f141b3477387960472397c3cb15511c561e585dc898b14cc26247138c2e0e8c34246a38b521a8a384c42911951c0e3088b0112f91bee1f284630f45075630a81d4857f03e449a82bf002503de07b8c1f00ee2e2a269c61b07c6134a193c3270df61942329c14917522a4c397804f128e1fc406f464f8c1e18c4348866514da03822b3c1ab0ace0742144c567189106d61cf8463137503e607c81b50ca621b43198635131a025c32785ff0c1a0a2457841b584ce194c623881c80d301a40da46ad80d21ab2380c069124106ee03481ba87af01a41eb46bb80d21aea375c06916bd12560348494859701a416546e580d2259a1b8c06906e11abe03486ae8db701a438046b580d21c22358c0690d6901be034806e8ca301a4381442380d21ac2029c06900a50e561d0847281f3108c1ca864f0bfe183407c828986562f0a07cc6510512194c07c8699903a131e21788168513193c2ff852f043e29c45ad40f98ca603e4492842f0d3d03e6144815902a20dd432980f9114e10bc469425592a605cc533830a81f3263415982870512050c32986310c6a18cc31b86210bee180430180f9044e1a6207cc255057a1f7c16d82d901f216ac26386a382e623ea263c9890ede251c11f809301222b2c063883284ab) (ReplayFast.packedGroup 6 0x10f612c82bb10d110ee03e86ba883f16a40b9876504a5107608084c0881f25b45fa825287fb183c34882ab04ed0fee34a847487bb1a5431c86f887231fcc13387ec8713057c500817286eb22b41ff40758a5601d21b1c4db10b10a5e134829686c311fc504435b814202a41ba42fd8c4a162c4ae42cf88d218d41f2837a856f11a450e429780fe1eaa145c28b04e210f422083fa85171bbc36a87070eae10ec325424f9706314a124c28b0443052433e4215873a22cc20042019746176a0f4c02d157d079616d87df10a62a920c4c533072104ce10b85ac82570e942328474820b012404380df07ba0414239402380460f8440e40238712208c1b1818b08121074053809f014a1d24207841f017e30dc3f682970266062426681e503d2008c3828619105604ac414822d08e61c8c1118319104e154c2c78b0a804707a441184cd06921fb40118221104e14d42a98361063229d4273849b08e61cac33d874118aa20aa011c08700460f74033849b06ee19ec25841e9878e0d6a0f2c18b081206241a48133083a027c1678248831304cc207841d014e027c3a4841f017e30dc3f6816b06c60e24411818b081216a447784df007a209c2c4855304021cfc3948427102e0f1c295889506d2050c3924133883e02fc20e80a7013e1d240b5818b081201e409985a909be21740fb803c82670d8c0c583891046103c20e80a7013e1d2420f80bf186e029414b840904661ef44158079042a04ac414822d0c1e05ac03f813317621e3440782b7057a07a40c7814303120c641fe860116ba19a4599849b0a96209c1d787c28313203c317882312fe19e417e413386c6062c1c48823081e1074053809f0e92107c05f8c370fda029414b82330f7a20ac03c8215025620a4116816b0bf2093c39183190266063c0f281408267050c099818912fe07e439585890e82080417ec42705f9107e20780dc883b037c207c18b009e0922095c427102e14cc295812b104d0fde30485fb0f190fae05380de87c310840c543898316311c1c4881c8723013c3c74389917209221b1c42503150bf66068816842b05bc0c5840913e6064c0ca814303f6083c10a81e9104e1fb403185a9007a181c4b642cf8092284c1b3874902d60d8a125c143140d0926213881683ff109c36280ba831709240c580c304962fe40ff816f02e6296403c86c5024604b457a424b9366062a124c18b018610741cc8bf8841301fc0c5861f018626ac10483990e9508260c58abb0316299c0b983eb025a29920e4c09f12f505760de815c8317207c03f8b6a830708245f9417983e2186434582cf0c72293206ac04315c102ee4a0807f81aa013c0e480c301a6060c05d813502a2062c03f85fb0bda30140bc8421085e1a220bcc3f7113902ee0c180d50392030c05d801f009e230a06acab901aa10b4124824b10a606540c181790712054417e8535076a184c43f8259096211143ef83cb08e50bf6124824b10a6060c06f80dd017603541f883890d820f840a8814f012606540a181790a660bf4080840f083e207c1c888de85fb037c17e800d0fbe041c458440f884203521c4c18301be00a406e80bb01aa10843a1435b879614d219fc729140d09260c1816f01ba05e4061834902d602ec505818106ca23142714025804a1e6206ac0d5067e09241ad8c090e890d6e06a8993030600a4271424983062364124433f830604c44ec885304970b6c5344249849221840bc840f123e214c4ec88c2849305e4207834910c2284c48f89a510a6276206ac179030606240c080d5157614cc298834907120924430833f06c20ebc2cd835b0d5a092c21287428497060c0a18179029e196415e82d104961b8c37a88bf0aa610943ff46f5884a236a371ca0711ea23c43e1885a84971c9c4ab84250495196651a82ff0e0a128432c87228d5b1f7c1e98375071a1c8c382459b82f22aec1a4836110c20f1c1b587df05fa11bc391870504a624441bf85f507090d6e16e86190e0a094c488837f06ea0c542fa8ac5070a100c34880a509110cfe43085310a662aec0c181810312282c1ad83290266053c19f859b05ba31822cdcabb02f2221404980a500ce287c3ef82fd05fe128415588bf084a207c46d83918ffe215c172c22705c90cfe0bc80df123e29d405284730936019c0c284b1143e0e0c3ef80790b3607e2124c18301aa2aec2988389119610943628249017e276c1ad886f067e287c1bb83910f7a12c424d424982f2060c06a8abb0a6614c41c483490d8a02ec1b08745078e04d40a787bd0492235a1c4c029110909261a488d3119e20743fe858f0aa62ea43958741188a16d206ac183030209241c486ad0dc600a406a80c307ed1b8e0c181810e8a04d40ff83f68d5b299c1fbc42711950e261248179025a217c430838907ee109c0c181790e86238c0a883b50a690fde1c4886102f204b442f82490306109c3a1881f029e05443ff853511b61f64470869b023210cc1fb461390fe13a612c87730fbd0fde0c1818902f2053c0a8853510fe09643ef83cb07bb008c239438991b2060a191c427103d09260c1889d10c20c8c37a815904910c8e0c181510493205c0bc812d10be227c0c188a30a6a0ed445582490bda17ec2fb8c050286024c014809f014a1bd43ed814f0fee1f64454806d0d36213c12686e31252281c2a584251041))))) (q (q (q (ReplayFast.packedGroup 6 0x1f021b1c36f15c9025e2af856f012d0d863198905038e28321abc3e307ce22d4185880506c50c5e4d187ac84f715b414b40f78556183c4b086370c1e0b5c34883fd04f6213463985fd0f2e11a407b431393ea207a174c2c30c1e207426385ef0bda1a1454381d5174e1eb4299858685872044011c26b0f5a098c011880c854f183c23d8a20849714bc61242159022008c055880c82af14c40ab8b7e83bb1f1c3068795184214720edc3e50f45054e0a9829683af00540058013062506fe26f8316835b055c14b417793b205ea076c0ed06de11da076c751053a0b0a075c5570b6d032e14b82a7101d02ae1318810812b08a416289f6804f076c0d04019886a0064013810104d62042013c4350852207c218881d086e205c00c80d1012a009c06540958c1e025411686610a96207c055882b015e208c596831907c60d0462b8357099a11d427384710e4e13244968b37104d032e307822d165a27b404a83e30826257c0658471042a0fbc1d6896f06c102ae307822d165a185c1d181c1128a0d5c23a4019886e205c218881d0852207c21a826b10220064415818508b618e431d8939073e283200cc431103a10a440f83e3086e205c21a80d10032208c308832f0df61e8c20182bb073e24e426c8a1707d214f4055808d0fc6009e30f8ba680330064414826b102210c440e8429103e0f8c21b8817086a009c075882704b20f143fc878101da152c22040ed94062e9c3ae80ed0e56092a075c62318a61d5c5d3861f0d79009e214881f086e205c13585c310210066414862304d62044218881d0852207c1f18437102e10d40688287004e203c1748793057610f405788271046154400c861b0c3a0d1c209842b08e2292c088810f00b2017c5df86cb00f224e426f81770b46147a00cc81d07c6163c00c89570d7a1e1c30f880c80331334393873d0031009e143866d105210c440e8429103e0f8c21b8817086a009c4118611065e1bec3d1840305760e7c3e88939054a18fc14b870b03ba06b45eb852d03ae148a013c2871052188c135881108622074214881f07c610dc40b843501a215c441385510c260a943e882bb004e18740dc86cb01d6043a013c2bb050e163c0df86711312123c15e84af09360dac49c863f02fa009c5868748837f1da43b687290e2206fc2db46139052209c2a884350852207c2188437102e09ac40885c3099a163c30987690eda1ca43888019940e139c2db85b5003201f405b4613904e0a5c40882131052188c5dd45c383722e9a2b8c259087a1f44152853f8f360a5a22ac2ab08a9147607c891686e709540b983728437086c14b44918abe1f3a1ebc47b0ae10e0e15382968513114c23941ed890e0b2a02ac83b014a01545fe86b30511040e08181b703da145a190c2b1052d09fe266831d06420f5a09fc26904be1ea403f87d2827304e444c87d282731f4403f8696819b21c403f823105a218dc5398a3904fe033409f849102720de41c18563126a121428e8a17179e1a3421384c384d21f0209fc07f0c6e29cc0ec8871027e130a28ec07f05a208c431b8a39019a05bc224821d05fd130e118898712120f8c5fd44a380fe29ba248c21315ed0f3e41086330c6a025c50742bf84ce209a148c83103161ed20e1c491164906fe0e181bf140d02b6148862f169e06743804085810a0f3a02ac055094602b4159886705660afa056c055015a219c24fc817072309a412f87b9065301fc41a40fb8d1a205a056c4a30c1e11fc07d80ad0b860e4433386330c6a13b42c08015014a25241348b48815b128c0568455057f204415f8269110a1eca15fc0a5134502b607d84a306522044056849f057e21dc25180fb152a253414b85810a7214fc12f882f0f3a184c052851d18c90ca607d84a30652130c309c60f08fe27b421289090b37062c41e43b784060eda276c60f0c0218cc31a871d0809130e26180a517be13b421a890489db0a5c34d84ed014202a4052894d0b0214e429f891114e61a3c28ec233012609a43e287b102d60b9428e85a9137d13b605289d28987240c34782bf92060cbc15f846d84d22d241adc15106c50ca6251832913de0d6a1bbc2690f890d6e12f88908653097c60740fb894603ec45d8c6e81f70ca445d860f08da11541bc84ed09860ddc307847f06b625341cd859b05b6044c08880a101f50d6e30186010bee10144df816b06b5166e089835b0466256408844ed8c6e130c51c8a7304620b4456c44c39526303a02ac055094509fe168823104fd128e4368493867210763df83ab84d2207219cc07f0d410c5612f881c80ab0c54159843300a90c5640889a313de0eaa077c55301dd0afe23f8339126a183c3648405057e005418a40ef829213b202ac60f08fe03f4080841d0946228430086330c6a015400a801300161d9c5728269177d015623f86670c1e22243cf839b08ea02842278110804f18fc15d80a9021e044c02a80ef004e01e43ba849282fb18fc11b817c88ab183c22a445b87461c4c316879088ab040426140698aa213345c4864d08aa139c22d87a700d1162e2d888070a661762093c127024a1aea280c6d10845130626b84ff0a020b542c144b181d61fd221dc5f516250f6e2db843b0b6908ae11583da852f0a5c3f7825f0fd90e4607c8b56852f0a5c3f641e582e614ac0f24297852e0e42220c2590989) (q (ReplayFast.packedGroup 6 0x247442387330c1e0ac42b38729039e0744070839b0a96077c596403b8b1e2ea44c78c290e4e0ecc25b81fd125a255c3388165038618ac328403980aa099c12f8425086a10cc21687b90f661efc48487af0c3e06e402b87cb02161ec401d89d705a22ec44c287a90192031c01c870508ba214c3a78a790f8a05e44f887c90aa219343af89290e1e2ea40c141798662013406380c90462187c02b87cb02aa00a40c0829707fe1e241b483650fb2112c14283c9082205e43e6410b886a097c3d789090c3e015c3e584330f72099c3d981b9085a1efc02a84250c52042c3d4845d15161d5c3b1875d125a251c395823d0f8a133411a829700da08240c1814302aa2a0c55084eb0e9e1f240498319082e14cc1ff859f088a12220c1c7b90f660a5c0368209042606e4266861f0306063c0cb815f071214cc28587c9068200d42a885910b66257c37f89b100721b7403d8206847b1ea41f187b917aa14c40498753049a08240a1899310b2191c30384488217097c3d7861f00ae1f2c31482670f6606e41f1810b052e08d43e2846d17a908d62ac814915e6281a085c3e3055e01b45a4823510a201643fd82bd021508d62fa823504f20c442014209808e01343a7813f846a2142036c61f04661c140b5885105b60134007405584be109421a8433085a08fc02a87cb12121ebc30f805680ab099c12f82ef00da0a34104813f00aa211a036c25f04ce0bbc11e8287031620f441d884700aa20d441683e30c1e1f4c027806d16460a7c42282970c9e084c42481571082037c04f8c270e9a063c0d4807502be074448e854b067e1cca11fc26704be10942198643051e0a8c11f825105360bbe0c5882e8537099c12f8209027e20d4130c0a511090946151828f0c86097c21a89d112121ebc3d887a90c3e00ea11fc425085a215414d898711962c4441d41658dfa1b4401a81650a19076e3158ab0838f00643d6408981ba022406f416f8c221814591873a8233118c39b40cd9246015e01e8987007a015c40a803d1422071c057890880af30f43d980cd0f62183c01e87c503b61f34317823f0f72015c3ef82610232057c0b782510f9209de10f869b0609094648e89090e6a0f8c01c876b156504663ef870504a609443d68609046a1d3c023833104ee1f244848119080600e414b8029030509de10f853312c909860dc890880af08fc3dc8c3d0f660874026805702e614ac0ca4057987a1ecc0ed823f0f7209843e4804d043a01c406687b10f9a18bc01e87c50c1e24245d683610e4e1cf413b854b0aa60a5c1588c370cd211a424e84170e9e055402b42778b1e281c2da8143096e063c33889550711098634d87f10cad08fe219803c83b700f440a8c3d0f6623543d687c505620a5c16e80cd0f62183c01e83b50f920466382890903720f8c2a082e50e9e024c56640cd8556033201ec03d02020c5a01ec7ad15261eb44d182610f9200f430687c50c1e1efc2fa887102322b5415887a90f620a5c5b682e512da10bc0f287b8807b08fc13b8661007a1f142ba856303b62b92174c1e5083d076e14c848b1066076c3df429988e211e201ec23f04ee19844d1829905620a5c5498ad50f6204643d482610f9213940a482e905ca093401e838f08e500f654985a902e61f242c085390a76269c3e6862f007a0c740dc854f0f7d0ba60498b6d05d227b41ff85fb07ce20cc1988809110509de4d1829915262b543d881190f5208fc13087c90c06180407c89050f8a0ac414b82e905ca25b43ef83c108e5096e24587be847f268c11f865f053108fe14e87a906de24144d1827714da0a5c14f822d16da1efc12d87b109162a4c11382610f920bbc3e6862f063a08fc0a181490f8a136427d8531068710bc3dc431d9526187c36f8957085e1ee40dc8bad144a26243e2848f057a13641f484170e0a1d3a177c3a3150d0ba60498b6d045a100215bc60f056d098661e87b304c2088c3d68a9308e6087c111872e853321c4549426184ee157c61e87b30446087c262822d04431ee421787be83ab088c318822103aa09dc2af859709aa176456084590b4a01e434382e105de09820eac1d50ade157c5728299044604aa14cc56f0abe2b941d2863104460f2c2df86810d0e18643c8826083ab088c3d68299078a075214cc2230442178410783bf08e90886318822304420a642af8597138217c42f6854915ce1a0c0f783bf054f01e410787148533088411182990bda18645478a210f5e2b942e68263074a0fec3d94299844618c411082990d0216f42e289c107f6268c174429984460e941df8ae50ade1eb414c85c7098a07563dc81d515250a661d0825d841e1772110c2770b2e18c411182210f5e186414c86828443088c29987b904421ecc12e87ac84430884491427788ca0d8a0eac61903aa0d3c096827685330b7418b4277869e0eb42178833049325143df42218c6207541a7861905ba2a1c1ee8a510b120884572844d094e106c3e0829909320d0c1bd87ad0f8a0a5c53d87bf099a0c740a4892e844307542b78baf054e1ea43d687bf16da088414c84990cce1f1414b82ab099a0c743d88227049108862b782a7175e1ea43d68b6d0f7e18c40ea838d044219745aa42218ade09dc12d828705621ec414b8227043e178429787c5099a0c7411041d583aa17fc39641d583aa0eb621384330746) (ReplayFast.packedGroup 6 0x56e11a815a86df11ac09c41d5904215d42b181d4859f11c4258845084d718441cf8a2c8447034413481c6825709bc13881a101d2112204bc09706de04ac11180710796104204bc097059e00f413583cf0fbe2e9a04bc26b012e11941118781077611e2241c59d0bb10f3e111830504d50b3e111809708ca09ac16783f508f20eec3c08473079601e443f82d9079e113662c881c879f097c226883a859f088c04b846510d2088c04b84650f2a0b3a135c26b079d10fe3528c6e879f025c1e783bb06de04ac1118465087e0f14208443f8f2a0b3c5f08a2310d90f3e11184c1012d0dbe04b846508e2088c23c426b84d631b2061c811087e21b204bc12b07d6030c04b822306de08b41ca83ce874309ac257436f81860dba1bcc9751352186c185436f84ba1a940f7c811087e268a06bc6a510e5030e0f7855f0c66030c01e83b504460dbc3ea40c383de27140f783a109060c842af8633076a0de411184b701860f143fc811d0f0217742cc80790f4a035c03340c3825a030c3508aef085e2462061c61f01861fac06c8399016112de0f7807f0abe18cc1da84b7098b20ec210883c896f12dc12f8c58896f157c31983b5062912362f985ed0856289a241c22317d5101e2cc875a8743088c14e82b312f10dbe10f84c483df07bc095822306de0e8410f85e10bba14a4282887e87f717d4301866086df24e4134825f007a01fc4dd41ef83de00f42b784de83df15bc49c825f00fe2d2a0eac22d0c1e0e12095c4c9025607541df83a50f0212444a7825f169507560ea84c904460fec28384b683ab04ac32f8407099104ae26481ef02560e84246845908ca2a1c153412b899207540f782230256120c1b7893900fe1b32241c2230992120c1fd83bf0f0201e42ee867f1469075611181d509aa11cc0ea84d5044604ac0f7836f09bf09a449c44d5899207bc1d0848d08b2119454382651375123626483cb0f2218c41118a21096e17b41df848c8907084424144c9844613241b78394899307bc2648737002600540058bb68993088c1d284c188ca11e2011c267004512de31886850d0e17b42df89c0895f099441742a7802a002c00989bb04be1d220f7c597044607bc34382a70ee61e42153c2230b2e18c40f786810c3230aa12ecbef10d907be11185970c620efc2af825d144217c42f685490d0607bc153425d8abe088c1df845904b9129612f874c8947083417f449990222aac43c448984be2dca23bc3e317a911b6354883c889b10bc226845b80fe2492226c42d10d20f1408e84450d2510fe1f886a5087d112e1f0882e88930dc436b443d809202245e8442984260c84183441b822e0f6a208c47317b20472052c0a502710ff609c88b5141106c60d8813887d720ac12f83ea87eb119414c43ef8c220cbc379809f07ce100a03ac61b00e90dce4a9830b0812062c1b9435792a614940b984d70b522374514835685770aec09c43eb9056293c251884887bb1e0c40743d9852a26d21e0c29512350ed6080882083870e0c3088aa7035208dc2f28801038607421d6c3e30c39055e109815680eb14ac027807507ea26921cdc6230b1219cc15e887e871b06fc28a413982722fa43eb438984b221a20ccc19903a10e061d0856a86f7087c43f437584b2118c14c417782ee06521b1c7710efe01fc3c2436189c206ac2a4433f8a5e2c02192c3f900562cc213fc32504fd0a5e1ba8400849722d4201406d80da0a5a0dec24b052d055e0ab829681ab035414b4103837a040a082c1bd02090cc60de84c0826704cc14b415b82b60a5a00bc017052d082e1058296863b21ac14b42f390860a5a15fc8f7052d0ae63768296856b307414b42b1894a0a5a157c3d9052d0ab66138296801f003c14b429b90ca0a5a0e6c1cd052d0a363bb8296850b0e0414b4279911e0a5a002c005052d0986556829684a31de414b424d8cd60a5a11fc1bd1315016602c82968347068c14b4067837a019a0d5c1ab052d08f60de8582846b159414b4231837a161202ec05d052d06a60d4829684330ad414b421384260a5a032c1bd00c906de0de81b683a7074c14b405f80be0a5a10bc57b052d07460e88296841306f415c42078ac20a5a0e5c1cb052d05560aa8296829f053c14b41cf842e0a5a0e1c219052d06c6157829683070ab414b418183ee169a0b2c82702ca270a0bcc853145d05a6179829682cb2734422807f057e21da0a6c11d08f20e341e84147817a0362085cbb9123903de270816903620502070c07713c103261f18b2d127e0e741884003828e05340014069831e0644027853480ab14c42bb403b8c360fd41a3804f0a5601d402a4039884a10cc216825f0072062c41e883b106a013c01d83470c3614ac03a83f500ab284c4d2403b885a10cc212803904be062c41a804f10760fac2168433084a00e412f826705de062c41e883b106a09843e9804f00aa1b1406080bd10a61d3445789d9108a14c4420803b109201a40de8ba90e561d743f4884701ee0894329406985de062c41a804f10a627642988841115e2114418883b052e003c0af816900f2221403d80a50fa60324423845d0aa22e5c2a884cd00d21d5c3af892d0e2214242858591068200d42d986ff0b761b7410340c98562193a01dc83510a61d344ec8531108222bc4228129106220f401d8297184e003c0af834d049e))) (q (q (ReplayFast.packedGroup 6 0x2141cb821f032b06544dd82630e6d065604b80f588c60242028c5df032e0f2c0284085810a226c0428453012e087c38c828701ea0dec15e8195091e084611187cb03ff2ddc57141b78a5205cc0c8419589d20dea081c7cb01fb09a441440f584b20b7418240bb81060c12042c09700fe0244042807f072e025c231802310f2064c408873709c6157423282070a920bb2048c02309310216048820f1016062c204834903120212048c18b017e07fa042c4270175020e3ef82d905f20f2c1a585de80e312f416e8522802b0f1429383688023137c2ff84d50992075c28a400b802a1a6c008850509be249c28f82e10f020b7c03c82e30a5a002c22284a70cca0c2c2f8808280171a6c008850509be249c28f82e10f020b7c03c8071138a002c0eb8013037e020e294851480e315bc1e185dc802b14a400884df0d36249c282851f06420b843c082df00f20b8c04282dd05ae176402d85df0abe196c0418839047e065c016802901be1b245ef825f0d31004634d83910a4e2fb41558321002222340388091002a25ca048c5270b521df4048800b03ae004c1c6409189ba040c19b4015812e19542af865b1072002c0098015084a186c3a1407180220e44293869b00e21e0417185df00f2149c0b8851906b211aa038c071023e09da038c071002203f44408bed06420e44293869b012218142fd851504ee0be43ef85df06b208fc5d383990199024631a80fd12a209da008c3910a4e06dc2e4801106b2144c0ca401181fa16741c881b7079201e41de85950022002c31a85bf0d3619842f989510b920c12008c0fd0d3606dc2df83fb0b3a0e441e480790b920ef42ca888117da0acc19085270422004411d801301ea18d41f684510242024211dc69b0722149c07e8595036e0ef42df823b1272005432b84a4847718d41bf866102da0f1a008c007016200440ae8b7e8423183c3308635070906de1088bed036e196c32a856f01fa0acc15583910a4e08ec5b083910cae025c2a083910cae2a4c60780968477195c2ca81d70a22144c28783e509661004305808d0d3a002411d42118722195c10885130966258a108c391036e15bc07e88810a4e0d9a0dbc69b083503f65f683910a4e1a6c32f80fd0422120a07ec097072203f423483ad08f62fb419082ab062606dc19b842511910c4e07e846908f6271400a40fd87220c4c04b852717da0acc30d8347158e2a1407e43138722134c32b831289a7109404b40d781ae208a248c25f103d0d9e1af8b7506cd0f1e2f885ed0a350eb61d683c709a502ce30780b285ab183c4a4847b08d22a04248866283bb10cc40b4085812e03e40ee856905aa12bc2ca80848acb01fc34f441b8a52294a1c8c56508360e422b2c817083710cc04b42e38a4e0b8a177c21f1015064e12082ef1826064c20d8546841321dc04b88788327304c0b5881101161594433804f06b629040c9818f10e614cc0fd814910ee018c10484bd0e0908264088c130116024c1ad8a4110e60b940a48063041115961208561884e0bba2a4c7d910e5106e0b5804f123e003a088c05902210d9605282bb08010a0e05289ec8353029415d83fe83070d941af804d07a503ce2c787570ebe24b44ab8711121e289420d8988802f060c0d4801701e60a0a2a2c2b9116915061f183ad09a61b2c09084858d66127220cc419078f048424e436b8b121472022c0450146037a196c36b065a0da2043c3c7010d08061628200830314b40c0852285cf17b42fa878d05da01e2104c2e7109503f607e8484827303f410440b181fa02c2033c0fd00cd019607e806480c303f4030400781fa001a088c111027104360868138821f043c09c4219843204e214ec29d0271119e233813880b3016409c405d80ba04e2051c0a3027102a60548138820f041c09c447f88fe04e2154c2a902710ace1598138813b027409c40a1814204e202fc05f027111f623e813881e703cc09c40f181e204e2250c66d09410bd633682f4893b19b424e45378cda14da1a5c66d069514ee33685aa87d71a2c1f5452d8d020faa291c68507d5147e34183ea8a3b1a1c1f543bf877e0faa0c2c18507d5141e2d083ea895312a41f542eb85d60faa170c2e107d50b7e16f83ea85db0bb41f544a7894e0faa255c4ab07d50b5e16b83ea85bb0b741f545058af20faa27dc67f07d50b9e17383ea89d71a541f544e18d220faa26fc61507d5135631d83ea899318e41f544c18c2e0faa25ec61907d50c9e31e83ea85fb08cc3ac428b8c4e0a2a001c14900050bee2a682fc806f04dc01b41df89ca077a11ac2fb0469075629485ae838703e40ea415382a6070a184c309064d12de3118672896316a44cc44af8c1a15121f7c02307dd0f5e30783d6802f08dc00b4441843e1102235c529106d056e26c815a837b09ec0de44658b521f9a19bc55f066d04be0f0812e8893187c2a043ef9022097c177416f82de0fba1d2c3a507d507060e083ea88470d340e9441184d21efa0c1c183027103560e7852901a90e8e30886fb065e0f142968bff1432075c25e860504d50dde1d183ea84e7087c12c8306845f0ddc12f807f1081035e1bb825f108201fc06b419f88461b94355819f045e09ca042c0850bad0f3e1f284630801044e0898138846b1f7c17c83cb0bc1033e03883c700960d9c06e8089068e033a09ac1350c15) (ReplayFast.packedGroup 6 0x57c0348137026905ee039804f00fe05ea0f8c367007230620e0c4e105660c04189830682f7087c275853301ea0c120b5c19301bd0426255852281eb27f40bb40c58c1e11fc1418c1a813b05ac1198b9d115d026e216800880e32764505405b80722042004c07300b6249c0388ba7001101c60c28071057208ea004c05b012e249c0398185007a01fc00483b5045a11cc1c78479077e0ddc061843d07a10026039805b007a01fc084822f012e061445b82b307ba05942148927001203141828853077e148c26f844d0043097c04d82e48013016c1178073007a01fc08482b3124e061416f82f901ea07041fa84c106ee0fcc4f0809d0fc202c449c8009004205ec28341c180e6016c06b803d033701fc21e40f585be061401e88b702120acc1ee842900fe025c0b2892703360fd4260837713c202740e087e10126197407a8838833701fc0cd825f084220ea084c1851636035c0c2830080d7061403582b9060503d6172850680b701cc0c2805b05ba08ec10f8853077e14741a3807080b7016c0d240c5898209da02dc0f500e6016c1bd816480b703d40398185045e031402d810901ea01cc0c2813906010426109830480b703140c2853f060a0a9419381850aa207ec10e885300b60efc28e85230b12137c075895d05ce0bec084873f0c4e207c3948931084e2e241a885eb0296117c18440c58aa2061418281fb0426214c1df851d00d6162407583010e7e0a1c39489310fca2d44062411d82722c6a07ac39100e6035c0c28773072201cc06b82dd030a08bc0b2855103e22c6c14384c108f21f8408e8453075e19343af87110b6a162407a852c872705a434f439180e6035c1bb82dd03e310f44b1419b8f8212442cd406b830a0c9c154806b0a4617f40f8412f84de09c40cd812f01c61402181c2a906050e3626f84c90a0e147a1b5c39f07290d761df836a85db0aec05281a908e6037c1c5835d074d0b9e4ae85e31611030e0278b2f0d8901ce011807280ef120403c407398de030c616819309c601cc03b82ed05ce0fdc1bfca4701bd0d9e052888485d70f84616405b86ee1304193809d00b6148a0e0c1c106ee11e2171c03d0f95016e0fb82eb00f10046275852705c6016c00842d185a20d661c18278804b00941c4400d84760034109885302720efc1938070869712f40c282dd060a087c42983bf0a4614741a3c603099223fc4b64325843e14a4192406b85ae0aa40354325830a0c921a1c08f089e126a0e4c2bb014a0722117c22f004621ca11bc2bd133e079200bc237002d0cde31a8b94845f08bc41143318f020c1a13ec4fb08e907c6193851d04fa148c0f884de80bf11f402f8112864b14142ef805b07960042189c21d01ad0b661f789a284871c8c4a24189838e109c40b840906920b6441184cd084a06240b2858f004615cc40887690eda01fc387880d14f6247420682430d850b66204834901a213942138421110d061e0c2804901ae0c1410f8853041a06340c383bf0a3a266c2d38bcb04971324291401189be141406b801104950ae61df885284ef0ddc2914239847208dc3a4426389ae137c445823d0a0e132428a809d0615092e28284eb0a3d08ee16e8185060908c602e80a30225086613487ca83cf002459d81e71329083e02486e083ff2f6c08941c9839206a20f9c60f014a086435982b883ab00ec2a041c99392044a0cac3f91735046e04b811980fe0692082c87f02721b841e58104820f04e403386e10796287a07ac60109aa13240eb83770982104a04ec377098214b2042c37709822512028c7d50685005600a85c10a7216f42c48085072e114c04b896300a209cc43f8287057a022c2828091834a12dc4ee8ae2811707dc1a581770092035a00ac397012e00540288091010a025c1cb801500a20bdc0454015810a258c10380150b96173c2e6808508a6025c615827310fe0a1c04e40d785c20b7c03c409d857a0474082848f024601e416f81ff03490056042855d040e005404b809d04b2087c139887f0bbe0f2c37081390576041c06c811f00f20b7c0f9819102860a1c0d28c3b01ad02760428c2a812314cc1e2825912e100960278885064a20fa010c04311b2063a00ac085012e14a401080f5013a09642e885d307420c5c00a8091023201240128196802b013c4428325002904661d0831706f2024448880490111027607a8207004214a40428097023217541e583c506f2024418383050dc2046c488896302ba04e4449809d0a0601e208dc96502e201e408f839912c502461bc83a1062e024448880b98086037c01481968123024406c80b9017a01e418581710a31024604f8090823314a42ef821f041e0e8418b811d024210ac36280dd0616075207ac021012e0e5c11881cf0a52021402882f704b2177c1e283970117069404580ed88c606d412f893881171a6412f8be280a302440118118804314a41cb809704f61574010815909ea0544279805105ee096410f8307060a177c1e586e10272119c15d80ed002624e4000874480a30244011808b049500861cb85290aba09ec04280970476065c0c8816d00a209640108611012100861988021062203d400940518a5206440b68171032e135c04b85df032a11641e583c5060a01e408f811b04c614542fe85ed06620084028839303920c42131c1d70616111c3fa423b8aba)) (q (ReplayFast.packedGroup 6 0x30e061889a819f0084004822f0fb2071a061cc2f1202016c10a826710ce064c442405b84ba1a941754033805a002411785931781008601080331052008c4088433085e2074307822d02020d3c239805b064500ce219807304be00cc03f843304be10bc0198125069e211c080822d0c1e11cc02d8063884e166a02dcb2d0716153a019c0230ac1008600480230042204440b805b005a08bc2a98033103a018c408882908aa203c11681010186099417140c3858a0904027847301ba11e41d781210f86052c06140338042008c408803300c7203403f81c680670084011882900b609044b188110202205c40988b7101e00cc01bc14b18b1008602d802304be008401b8867019e20d201bc22f005a018c01b80cf80fe01ca01bc009004600b4117887904ba08b430789a30326036c1e784e3155e0ffc14b840108760c6438e83d50bf60fdc07780f7176207dc393884b006e133443140639202211c41d8455020208b44168105024e2a4a010c05b04be008c13482e300420ca4433402184d20b8c011802100fe112c4d1402187e224044238021152614ac08083f1009e033c3628885011204f415980b1005610842364021820208bc0168009185207ec18388b705660084416405b80c6016c01c880d00fe1a3a031c91900121094120805b005a08bc2a9842d062a097c3bd88131052207c30783e303aa1334031814312c60584407815d09ce0c642018b2d056e004423d80ff054d057611784cd005a00242a987270e5624b44ab8741123a243c1db815c82c30024016858f0b6208bc2a9862f058a042c4ff815f03f601a207fc2ab17ba03fc0be4063805a0024117855300c6281c0fe82030e4e1cac49689570e8224740aec9f9048a0ecc24a414b8d5201d4015888480b7008c02d40f5841a05c40d985a303f100ce117802d00120b14085803301e902de0048623005a08bc4f2875d0e56154c2c784cd15061edc57684e70296080c05b41458c462a7c339848f0b12241a09ac0090c4600b411789e50eae255c2668a830f6e262411581450296080c0f6412780761b143dd80c2820b0b944b18093110903d6117802d099a08a4004862f0aa6267c08582050ed21db40b086c30e1e09fa04ec22f005a00242c785530e4e1cf43ab8b89038a280a029c461063619dc32540358dee0bd2016c035005a014c41381c70046204402fc259012e09cc10f810480a700b401a822f0012014c02f86430fb205944d189630e32076409c405f80a600b40394053806a0a7c117802d0012014c32187d9136e1d5c0b2895700be0964139821f0a5204e41cd887f114a177a029c02d0046082408d8164805b00d401c882700a6071c1178009054a26dc3ae872b0866205c1618559045e087c299804f0b5a08fc2128143005a207c50386a880a700e40e3803900462044413882903ba087c03f800b0d3614cc02780f5127900d60298827013a071c011881100fe008c4088259006a2074062c42f004a205a04ec053038e05ec029c009045e014c31182a10fb226dc3ab895702ca00e404e89a312c616a410f852902e60bf40db896502b9027612f805f04b202741768124813b0bdc0008389013710bc22d405f801208bc3ec802318560fbc213805f10cd014e029803900e709a4171405f8b5214a4520804f013a057447780bf11a1014e0b2802300a601fc12f88470566006a029c02310f2025c02980c504b9014e2168096806b0aec4348963014a0dac1ff83a701bd006626084d5094e148a004c13500320022008c09f014e1d22004c00900be0a2c01a8073045e00441ee82d706b100460f8822f001201cc01a8039002205942a8807f101a084c3bd845d05ee0a543148a8b085a10cc3ab875d0ec2109440e8817125a1cac390881f009e130401d84cd1506243c0a1806902be142c28483410b6625144d8848f024e12e2008c07f04260bdc27580530866205c0278533096616b4008817703ea072c2c5405f806a01cc004809b034e13ac02f828b80721eb202fc0390362207413c80a506ce035c02f83cd00b2287a13bc52b16fd08ee26f84dd0a0e145a0f8c07303e220a408c821883e300d403984e108510046282821b0021069e0d88213060d04be114812f048d00d609a81c7001204d401a819f886610942168817103e00ec40e417b885a10cc40e8367102d04d601c8008824b01fc41d4035806a002401c81c680a7014c180403580e600d400484330213116c40b405385c20cc201ac22f001205ec0b280390aa601cc0f8807f069e13343bd8813101a042441482a508ba1fa43ab87630eba1d7c3b0842d084a1b5449686b90e561c44390881d103e243c50384e7076e050c0a2814b063204d401a8621064e1354264878907ba0a9c04981a700a60e1c09286a707be067a01ac4c102ca01cc0278009045e00d40af806912d6214a01ac34f099a14242858589068200d41f585b30dfe123c3588125097104d615e82d707ba08a40d3828b097e03941864109801205ec01c842d103a04d40a18c0f0c1e249c039804f09820f8c591810900d204ec09bc749017a260a084c4c1124e138410e885301ae042209ac22f001205ec0b2803900e607c427088b707ba01fc4068229085a207430789270aa6013c5038727084a1b9c40f84c107c62c8c03f880d011203743a480b50182214c18282bd048e) (ReplayFast.packedGroup 6 0x3a4071809503b628cc029834509a21c5c4c081a0807f0084109838304f21b840248acb00220bcc29a89d88007009400e822f006a024c2a880090c4601fc010821305ee0fc4151825f08b62794418877f0eae1d7c21386d512ae1c442cd803f044a1e0c08a81e307b616242c7858d00060af403b80df01b2278402180bd0afa068c3a6407787c601fc109809f014e1d340b6802b04a2034c3fa842b00f2068c2be4003845e002431182a313ca1d5c4ab86d503c61d7439584270aa212fc03b89f701ca03a426880030dd612d201fc07f004200241c18279057a0b4c370898913c200fc179809f0e99024e0108075823201c60808428803b008c00e806f102200744d1806f804201cc4148321020208b40598a7d0ccd00760048025045e1544311802112c6071c4d1826904260b443d8828f044e102c3ab88330daa0f8c3d0817314ce01bc2fa82330e9e05540f4818f003a100a037c17314ce0084004885112da0a1415e874f037e27dc0a78c00806b00840d881c8804b008c01a8025185900d601a802102ca073c0378533009e04cc4308071107d01be01a802500c7008c2a3818a80a7188c14a82c5045201da01ac89b004b0594029806f004a0964010853f06d6073c182807f013a018c06a833d04be008403a800906d606d41538479077600d42ad4063813a097c11784cd04b2008429f807f013a08940e78305034e0f741398287106a018c00482bd04b20dac31183f1004210241ba807713761d5c1038092813b008412c836b102e0274213881f06ea24e403ac20700e9027611782590042069c29f83dd00fe20341148009039e0c1415e8273050e0dac31183f1099a062440f83751272081c03b875701272b8c22984790a9e048c2f885ef080e0bd203bc6d512ae0db408a82710cea039407486be80eb165415f406f82ca01bc2208015071101be0e3816504d21ee44b1806f084e1f02037c02104b201bc0968719050e00240e7809707c6187c209848f10fe0af43ef821107960a22037c719039e14a417781b7039608d2029c1650046082408d8097020500ee216833904b900ce0108168805b2b1c20c8412805705b4126402180ee00ac1a780c300120084311802d045e154c21984370066071c41989630f6a1dc40a487d909760a841f1861b03b205cc35b85e9099e27943d88b990eae1d7404986d50e5603bc18c831b063e100c1ff85f50576094c15e80ac806700ac2198077069e030c010802d0b6202dc152802b0866030c03f842700ee00b42d880210c8615fc0048623045e27943b1875d128e1cac01d80750b1200cc406883d097603bc26585e906320d545cc8b39012607ec4f083ff0f120bfc3ad81b4806700ec061807f013a00b42d8802b069e01dc21980b7084e097c3bd881f07c600cc40780531596278437084a280a7030c03f809d0056109c01685b104be207c30d807707c61dec219803b00ea16241a780b7002204a40b6897500de0af417f8853031a25aa019c22f00120084311802d13ca1d7c38880330aa61d74395830f0eae255c36a86e700560d3c4ef82c50452123c25f81150fea03a41d880b51672080c097403b818601fc04e822f00120084311802d13ca1d743958763128e16c4015834f00ee10cc05b84270c8604e401d880d107a12ec07785e906322e640498acb13c20ffc37080f5073e03b201dc0210c8600b42d880c300560d3c03b8433016e04e403f809d045e002431189e50eae255c213825f0ef6207c1f1803b1596036406f89e106fe1b8405e8043041a17c43a48129146206bc0a1857d00a6298a01dc0770056109c01685b10042097c40f83e30ef6190c061834f086602dc09c807f013a027c0538011037e08e4094816d00de014c0a18a31028209d401d881a80a70024166822f005a154c010862313ca1d74395830f0eae29fc02984b50bce0c7c1aa8b3915da080c33782cb167a121c22b80e7088501be11780090042188c01689e50ebe1c4401985530eba1cac187875712ae1b9c061802b069e076c33a848f0fea02d406080d310a6063c0a18a7f00a612d42f48355048e2ce40b382030d9e1b4c36d849700dd02de15d80a50352072456580d913922f3415483430219027611780090042188c01689e50eae255c49685b10fb215cc48e8245101901de01580c3086e10bc028c81d0aca1efa015c02b0186014407d80cf004201dc1508293013a203a03bc52b00120084311802d045e27944b187570eba071c0b985a903ca24b4395840f096203bc2fa8609126e0c6459d840280a300ac061807700a2227204ec1d912c501de0048021045e258c0e387d904d206e412d4075845e00240108623005a27943ab89571722295425b403b891a214c03b402b81860424015803b07e200240108623005a08bc2a9804f06ce221404482a5014e279405b875d0a561cac4d2823f02da07ec44a8a5b02860ebc55a84b4807700240108623045e00b42a98425093e0d9c3f48b7b007200ec40f402b81860ce4061822f005a154c00480210c46108424f804f110a1b1404e852b00ea00ac014804506d209dc1d781fb054a296a03ac0c300fe127c21086c5013a14ac027873100ea27d462b409d80fe00240108623005a16c411787d9013a1dec409880d103e255c09a80c10ae60a1c0bc40c38186037421b831681bb085406dc42705b1)))) (q (q (ReplayFast.packedGroup 6 0x23e012808f01a602d2088c52902ba0024077802504be0284088816100de22d40b3815f06c9059e01c8008827304e413681ba82c3087c01280ef0a5202840478191032e224c0b68049062201e404f850282bf087c066827310fe0224107813882bb2a4c004400383ce000a0adc18700050566135800282af070c001415582b6000a0a9c3a3000505463518002829f054c00141498502000a0a2c33f0005050e1ab8002828305bc001413d8702000a09ac477000504ce0d6800282630ba4001412f9422000a093c1570005048e1578002824306f4001411f839a000a08dc7a3000504565ea80028227107c00141118536000a087c35b0005043627c800281f303e4001410b8df6000a084c7030005041640c800281ff0fa4001405580aa000a07ec2550005026604c800281eb149400140f392ee000a078c87b000503be26b800281d31ce400140e7895e000a06ec2c1000503565ad80028083010400140d3856a000a067c2b1000503366118002818b305400140c393d6000a05bca15000502d64608002815f02bc00140b3942e000a056c28d000502ae4028002815329e400140a789fa000a051c9e9000502865148002813b157400140938ac6000a047c4ff000501de278800280df0544001406b82b2000a034c4f70005018e199800280bf15d4001405d89ea000a02dc4ef0005016626d800280af1364001405384f6000a028c52f0005010e2b480028077183400140358656000a019c32f000500b62988002804b184400140098586000c0048611001d007e22983d90575003e00185a905d20dca004c829174a1eb440680ab004a00240198003030a135c3088525145205bc192801f02a2004445a83cf01be09ac49c817f04750026012880d0006002431184d707e214940b78817006600b4152805f104e00843ab86d512ae109c40f83e30c3609ac007880f04520b145a7819d022a25a402981db01d20d1438d83b8805b000c0b784d70a4a28a43088365005a17ec45a830b02da2092019c00302de0772016c0030c36029407080d913c2214c05e81710751005e0018611014a06c415d810f127e005c22788bd0935009600184d70c22149451481ad04260c74386819702e205b402480790022140c188401f8006135c308801e8043155c1528a02803f13fc19a826280370b5c035400f800618445148239189e182c320893880131394001c023001e00d4001825d024a000c12f801e8007000c01688108007000c03f8034800700b44088035001208bc0018021084a084c40f83e3003620a43078321006605940128433102e013c5918137029e2764126815f123a1ccc394834d03a2152c10b8a7d03be0ada012c035033e000a00dc035103e000c004822f0036188c22e8025007605942a88b7b0c8900ee00180210866205c02784b3026604c40aa8136804b000c01a8433004900d6016868f000500ce34d82d48037006c016c0390005006e16180330035007e007881c8037000c00d828a803b1f7c13c401b80fe248c00d800f00b21a8200dc963003a007c001801b084a097c05280210362000c004881f06ce0f8c09680df148e07fc2f6802c803700840d882f70006006c004401f801e00ec3df401d803a16a400f807f00ad007e00e85a9004206c40018009008601fc10981730416128429081b708ca14a4177801f029e00d447c87df0e9e095c047811080870074120800f024a1efa00ec0030086014402c842500390166307847f004206c40528113046201644e486c9080a18042a24059814a183c23f84ed03e60a5a028c00f0d41010e4b18009004206c417b800300a2006e021801a80a3000c212825f0076029400180210012207c0d383e30942278437b837e807700ec0014043834e16c4250403f815202843a7403588fa0dbc5724033886a000a00ec01d0199009640f814b102d007630d87c0801f10b4001c003001e097402880030756003e00186a503de00d4007802100fe00ca007c035003a00840d8896304f2084c1398169104e10bc40b804f110a003c04480a3101e1d24370805904c1003e15e8021009e1b144428089023e028c3a48025001d00d600e8021036200d403f820b05c6040407e403580e20692012c009045e057c085816c803b009400e8003092500ae31189890a560512012c02b004a00740108033886205a43d6402b804a007401082e304d22e9c414832110e1009600e80030d4a00940158033006a03140b2403580fe20343bd80090c4608bc0108551085e191440b8421103e052c26680f28057024c00e4025803a008422f8074803b0074001805a803b000c21f4017912e005c00e4003804a000c01a802b058600ac027826702d61222015c885009e02241b385b10042002411780930c4600fc008802b049a057c48e824f0e6a0a1c3b58279057a15ca01fc0090c4608bc03f8021042616c415189e504be1d5c156892d04ee2fd40344035806a008c40889a3006b008410982f700060094004822f00de154401a8963038e09a43b887b1051e089c20587570ebe1b544ab87111466045411b83db0b1e14ac47c896c806b00841688962803b044c1ff810f00ba03c41884003803a000c011881100c61222001c009003a01fc01a80250b620fc4010822f01261544001880d102e00fc40783c1052a0b14114875713be12fc36a8957084e) (q (ReplayFast.packedGroup 6 0x4e0b282590012086c0298003025a01440678121026601fc2ec80b90fd6004c182819101160c4401283e30a8604ea015c00902ca086c0068259000604b411188330f7210bc028812102661efc09e8025128a05142388ae4803b00340018817103e0074015802d038e01fc406802f02020fd40ab8698805f00242c788290c4600842ab82a50eae2bb4496895706a62624122850c805b0024006802b103e00742d88003102e01c409982131052188c0e3807f101a00b42b9876f0ed210bc3788931103a00bc018880f04520a541e0826f0a960662018c00904260bfc1f180b702b201fc0998003025a1b840248137032e053c056811f00ee03b42388242805f002400188170c4610bc40e80250b6215cc3b489310ede1bc437480d1103e204c143838315c62cfc2f58b41101e114c35a8095045209c406486c70db203940718129006206840b18b80805b01fc40682bd058a032c13c402b903e000c40b842f038e207401282bb050500760b28051012e00740158039038d00ae12c80030d3200a601283e305760e7423c801108e201640378108803b00240b2821f00a2014c09982f1038e01fc43f80130037022c012814480270024001816500a2087c09980cf00a6064419d8422802300941fe400f8aae0a84576400d800602d2003c0290161000e006807f0022003c006800700060062008c03f001b001c006803d001e10c41d5400f800e040402f80f90076042c116808f076900364c38033000e00b40068909025e00b401980af08d211ec0eb8182801b03e401d869b00860f5c06a83370101001e0068103000e0036007814100fe000e004802d009e22140018036800f006c0038185001e00344b140078026001c2458708800f006c0078963005a001c01a806313b6214410e8bb50266016c0348066800f003c00382a3054a00740084007801200b4007801b0026188c022804b000e2b8c3ab81c712ae09a412f802b144a1ebc15e848f0c3e105c382874f015201040358047065a084c032802e8097274c00d807912c50116009800f08be1072009c00900960d240078057008a006c1cf8185021600cc007802d021e03141af804d008e116406b88b50a3a045434e80130a7202ca02bc0090036054c0b2804b0692003c311858f008a114c0e382a30c921d5c4ab8989057a1d7c388815302ca00cc016835f075e11bc5908304808b009408d80dd0c0a0f9c022404b8036054c085800f07c6056402b80af08a604d401281650096071a02bc3e302b2042c0c2808506ee130431681d701ae092a025c0090c460a8c571875712ae262415e826915ca258c02b8449008b03fc34e401b803600fe03f842d010d006e484801b130d00760168213026601b40548bb5027e1d2200dc963001e04d40578033005a006c34e80a7008e02a4020839706d2087c1e9401b804a112420b82db05ba156c24e400f801e046400e400f8096007403f8009007e0594093855705ee021c007880d05420004016804f011203345bf81fb10a62bf41df818508f1003e0048127007e059400781850036097c022815b005a203c04485db134a1d7c03789d90e222ed40fd885301ae0d74075400f8012049c01f816504022d4c00480870552097c362802d009e003c0bb88530182316201fc389078a09642338692803b040c02582f7038e258c00e82a1007e0004004834b0c4601e40b285570b1e2bb450183af0eae255c338848f093500fe13487bf05760374087803e80f3002401684410e32096410f809d0175012e03c842d010e09040928025006602942018747008a036406f8609116a02fc0258a9902ea1f7c129408782821a8203cc42d00f100764b181b1005a04cc5da801c80f301e420e40818bf217fc3038057095901e60878435121200fc09a4009801201e40a8804f020901e644d8079001216a408980fd02e603d43ef80ab010101e644d81310011017e07c803b00be1f72033c0ff00ce01340434037811202c200cc10101f200ec14e82b30cc9002600480190d4a2a6c00c8009006e017600589628073096410f813d04e621fc05c8106806f0064004896304be052c26240198012207440682650f5a131c0048037103900460938962801f0b4c251400b81361a7a004c00f1856023400884e10012027c0ab40098022006404684e109be002c06980f900120094077814101ea028445b81c10616039c28d80670a2a0f340fa8a1f0a0e035c03c88390952148a00cc01100120f8c05b808d09c2137c00580d301f200940a080f5116e070407383cd00ce287c06b8019071a20e2008c08d00160024008822d013204040ab847305320adc21e8bcc8023023401c80f50012002c0128c0f0c36004404980a308d20adc064805d12ea05b429d81eb0321004630d800901ea009407780f101d20354505801107e6038424240d38246023204fc3a508c611e2007c00f00110236004808d001f05440a0800992c6002407c81428013258c012800f04d20022007c00f062d02661168025021a042c04c808f81260e12028c05102c90236004808d0911005e05282bb01ba005a046c11102ba002412f8141106a10cc213883d011a033404f8146811b0f8c0ac814101de03d4050802501e2023c11e85390a7a0de4079881b0e9a05c404689e0811f03bc01280f50426023c0c8846302da032205ac433093d) (ReplayFast.packedGroup 4 0x74c23881ab1375008600480d105ee0d8c14883e3016e0564099807f0b1e16c4001812d091e10545d58945017a17dc3a680210ebe1c441ed854b0a9a1554357843913760d8407b853680432d0459f85eb0d5d0066004825f0006127c01282a30c46163c4c480910ede1da43b6845308ae118437889310e1e1c440648b3f140604a41b8854b0dae053c416822504de04ac01381e10b720d4c286401780ea16c400b801180fe0e4a002c01d0986004c00e800d000600140088073001204b431180210eae255c4b180fb04d22894217861f091e0922008c0030022006415d8219003700242c786230aae0a840078a03075e1d5c24d89571455001600280030023088c1104005800a00340388013003a0864004800d07c605640128003025a188c11189630c3e0b441be895f0f62123c23880c7144a2b943b4815512621a7400f89ec800b003400e81b100e2000c10980110432084c17b800508210046004812d004a0f8c15d8159073a0044056838508e225141be85f7059d004e00e800d0026006c014802b84be166a014c1650052025c02880388053059412c805100fe00a4001805c80370594006805112c609641bd87190012020c04e823480270024006816504b2025c00e82f700a6086c015801311c20014028813300fe232c2ec801b0609))) (q (q (ReplayFast.packedGroup 3 0xc1406b86990027021421e4011904e014410f800510fd003e4b18001001a0d2a002c21f030a035c1e581490bbe005413e40018002000c213849e8003003400e8013000a00ac00880010006116c12f842f024900060048001000604b442f81a502020fd40ab4001801203442c782f70c86188c2ab82a1001e2a4400d895d00fa1d5c00081fb03fa097c4ab812506c612dc51282bb057a045c09c82fe802301d40088009042604cc03f80170546188c03880d10b62000c17b802507c6056405b825f05220d8c00c82bd04f20e0c41682c705920084512876912622d0459f8a030bd6007c372854b019201ec1e880610936) (ReplayFast.packedGroup 2 0x17c07c812d010a0ddc26089e108f206043f58007032a030a005c00d001e000400880050012000c096801901ae004c0054005830a01440b280051279004600880090c8606140ad8015002e006416b811d01ad00662d88003030a28d41828853077e053200bc0030d32029406f401580120614001812d0426)) (q (ReplayFast.packedGroup 1 0x36c0008003001201544334003804631bc000c00f00fe0034000800f001600142d881850006004406b82df034a001c0e0401180320012003c19b0012) (ReplayFast.packedGroup 0 0xa000c1f0800118550016002800104b9001601180011022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474622 : (runProg 6 (evenMask 217) (s2474622,get4 s2474622 0) p2474622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h80 h84 h90
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474622 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4010,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1197,(R Z2166 u108 108),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z366 71),Z4081,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1497,Z2375,Z3258⟩,⟨Z678,(R (R Z1655 u80 80) u92 92),Z2592,Z3663⟩,⟨(R u84 Z1000 84),(R u101 Z1899 101),Z2802,Z3906⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4027 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1227 84),(R u60 (R u44 Z2226 44) 60),Z3105⟩,⟨⟨Z473,Z4107,Z473,Z473⟩,Z1518,Z2414,(R Z3311 u124 124)⟩,⟨(R u71 Z749 71),Z1729,Z2674,Z3762⟩,⟨(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),Z2843,Z3930⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4044,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1341,(R u37 Z2294 37),(R u121 Z3150 121)⟩,⟨⟨Z526,Z4125,Z526,Z526⟩,Z1562,(R Z2482 u108 108),Z3386⟩,⟨Z859,Z1765,(R u101 Z2738 101),Z3828⟩,⟨Z1089,Z2052,Z2889,Z3952⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4063,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u28 Z1400 28),Z2349,Z3205⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,Z1589,(R u121 Z2532 121),Z3566⟩,⟨Z932,(R Z1866 u108 108),Z2783,Z3878⟩,⟨(R u7 Z1141 7),Z2086,Z2911,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4015,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1209 84),Z2170,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z415 65),Z4088,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1501,Z2379,Z3262⟩,⟨Z698,(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u52 52) u59 59),Z3670⟩,⟨(R u84 Z1009 84),(R u37 Z1906 37),Z2806,Z3914⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4032 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1248 57),(R u60 (R u44 Z2233 44) 60),(R u57 Z3112 57)⟩,⟨⟨Z484,Z4112,Z484,Z484⟩,Z1529,Z2424,Z3319⟩,⟨Z811,Z1749,(R u84 Z2680 84),Z3776⟩,⟨Z1054,(R u101 (R u71 Z1997 71) 101),Z2855,Z3939⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4049,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1379,(R u101 Z2310 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z538,Z4131,Z538,Z538⟩,Z1569,(R (R Z2487 u80 80) u108 108),Z3443⟩,⟨Z882,Z1813,Z2748,Z3835⟩,⟨Z1119,Z2056,Z2895,Z3956⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4068,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u60 (R u28 Z1410 28) 60),Z2361,Z3209⟩,⟨⟨Z609,Z4149,Z609,Z609⟩,Z1594,(R (R Z2563 u52 52) u58 58),Z3579⟩,⟨(R u84 Z944 84),(R Z1870 u108 108),Z2790,Z3882⟩,⟨(R u71 Z1163 71),(R u121 Z2102 121),(R u57 Z2927 57),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4019 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1217,Z2214,(R u121 Z2980 121)⟩,⟨⟨Z436,Z4094,Z436,Z436⟩,Z1508,Z2385,Z3294⟩,⟨(R Z702 u80 80),(R u101 (R u65 Z1692 65) 101),Z2637,Z3706⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z1936 101),Z2813,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4036,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1274 121),(R u60 (R u44 Z2239 44) 60),(R u121 Z3132 121)⟩,⟨⟨(R Z491 u90 90),Z4116,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1541,Z2434,Z3325⟩,⟨(R u65 Z840 65),Z1753,(R u84 Z2689 84),Z3784⟩,⟨Z1062,Z2023,Z2859,Z3944⟩⟩,⟨⟨⟨Z189,Z4054,Z189,Z189⟩,(R Z1388 u92 92),Z2325,Z3188⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,Z1580,(R u57 Z2497 57),Z3501⟩,⟨(R u84 Z894 84),(R u44 Z1820 44),Z2764,Z3861⟩,⟨Z1124,Z2060,Z2899,(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4072,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1470,Z2367,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z631,Z4154,Z631,Z631⟩,Z1603,Z2579,Z3596⟩,⟨(R u84 Z950 84),(R u37 (R Z1888 u5 5) 37),Z2794,Z3895⟩,⟨(R u71 Z1171 71),Z2117,(R u121 Z2932 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4023 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1222,(R Z2220 u108 108),(R u121 Z3038 121)⟩,⟨⟨Z457,Z4103,Z457,Z457⟩,Z1512,Z2404,Z3304⟩,⟨(R u71 Z742 71),Z1712,Z2643,Z3754⟩,⟨Z1023,(R u101 Z1940 101),Z2836,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4040,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1280 121),Z2276,(R u121 Z3142 121)⟩,⟨⟨Z520,Z4120,Z520,Z520⟩,(R Z1551 u90 90),(R Z2459 u64 64),Z3339⟩,⟨(R u65 Z849 65),Z1758,(R u101 Z2729 101),Z3811⟩,⟨(R Z1072 u69 69),Z2033,(R (R Z2884 u52 52) u64 64),Z3948⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,(R Z1392 u92 92),Z2341,Z3200⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),Z4140,(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,Z1584,(R u121 Z2519 121),Z3525⟩,⟨(R u84 Z906 84),Z1851,Z2771,Z3874⟩,⟨Z1128,(R u57 Z2070 57),Z2907,Z3967⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4077,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1489,Z2371,Z3246⟩,⟨⟨(R Z649 u69 69),Z4160,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1634,Z2588,Z3632⟩,⟨Z961,(R u101 Z1892 101),Z2798,Z3902⟩,⟨Z1177,Z2161,(R u121 Z2936 121),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4011,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1198,(R Z2167 u108 108),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z367 71),Z4083,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1498,Z2376,Z3259⟩,⟨Z685,(R Z1656 u80 80),Z2593,Z3665⟩,⟨(R u84 Z1002 84),(R u101 Z1901 101),Z2803,Z3908⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4028 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1228,(R u44 Z2228 44),(R u57 Z3106 57)⟩,⟨⟨Z477,Z4108,Z477,Z477⟩,Z1519,Z2415,(R Z3312 u124 124)⟩,⟨(R u71 Z751 71),Z1731,Z2676,Z3763⟩,⟨Z1050,(R u37 (R u7 Z1973 7) 37),Z2845,Z3932⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4045,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u28 Z1343 28),Z2299,Z3158⟩,⟨⟨Z529,Z4128,Z529,Z529⟩,Z1563,(R (R Z2483 u80 80) u108 108),Z3388⟩,⟨Z864,Z1773,(R u101 Z2740 101),Z3829⟩,⟨Z1091,Z2053,Z2890,Z3953⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4064,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u60 (R u28 Z1401 28) 60),Z2356,Z3206⟩,⟨⟨Z602,Z4146,Z602,Z602⟩,Z1590,Z2537,Z3568⟩,⟨Z935,Z1867,Z2784,Z3879⟩,⟨(R u7 Z1145 7),(R u121 Z2093 121),(R u57 Z2923 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1210,(R u44 Z2171 44),(R u121 Z2945 121)⟩,⟨⟨(R u65 Z418 65),Z4089,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1505,Z2380,Z3263⟩,⟨(R Z699 u80 80),(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u52 52) u59 59),Z3691⟩,⟨(R u84 Z1012 84),(R u101 Z1932 101),Z2807,Z3915⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4033 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1251 57),(R u44 Z2234 44),(R u57 Z3116 57)⟩,⟨⟨(R Z487 u90 90),Z4113,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1530,Z2427,Z3321⟩,⟨(R u1 Z814 1),Z1750,(R u84 Z2683 84),Z3778⟩,⟨Z1056,(R u101 (R u71 Z1999 71) 101),Z2856,Z3941⟩⟩,⟨⟨⟨Z185,Z4050,Z185,Z185⟩,Z1381,(R u101 Z2311 101),(R Z3183 u58 58)⟩,⟨⟨Z540,Z4132,Z540,Z540⟩,Z1571,Z2488,Z3458⟩,⟨Z883,Z1814,Z2753,Z3837⟩,⟨Z1120,Z2057,Z2896,Z3958⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4069,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u60 (R u28 Z1413 28) 60),Z2362,Z3210⟩,⟨⟨(R Z621 u5 5),Z4151,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1595,(R (R Z2565 u52 52) u58 58),Z3589⟩,⟨(R u84 Z945 84),(R u37 Z1873 37),Z2791,Z3883⟩,⟨(R u71 Z1165 71),(R u121 Z2106 121),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4020 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1219 84),(R Z2217 u108 108),(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z440,Z4096,Z440,Z440⟩,Z1509,Z2388,Z3298⟩,⟨(R Z704 u80 80),(R u101 (R u65 Z1698 65) 101),Z2639,Z3710⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 Z1937 101),Z2815,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4037,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1276 121),(R u60 (R u44 Z2240 44) 60),(R u121 Z3136 121)⟩,⟨⟨(R Z492 u90 90),Z4117,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1542,Z2435,Z3327⟩,⟨(R u65 Z843 65),Z1754,(R u84 Z2692 84),Z3786⟩,⟨Z1064,Z2025,Z2862,Z3945⟩⟩,⟨⟨⟨Z264,Z4055,Z264,Z264⟩,(R Z1389 u92 92),Z2329,Z3192⟩,⟨⟨Z574,Z4136,Z574,Z574⟩,Z1581,(R u57 Z2503 57),Z3505⟩,⟨Z897,(R u44 Z1823 44),Z2766,Z3866⟩,⟨Z1125,Z2061,Z2900,Z3963⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4073,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1472,Z2368,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z635,Z4156,Z635,Z635⟩,Z1604,Z2585,Z3610⟩,⟨(R u84 Z952 84),(R u101 Z1889 101),Z2795,Z3896⟩,⟨(R u71 Z1172 71),(R Z2142 u58 58),(R u121 Z2933 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4024 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1223,(R Z2221 u108 108),(R u121 Z3039 121)⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,Z1513,Z2409,Z3305⟩,⟨(R u71 Z745 71),Z1724,Z2644,Z3755⟩,⟨Z1025,(R u101 Z1941 101),Z2837,Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4041,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1282 u90 90),(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,(R Z1552 u90 90),Z2463,Z3382⟩,⟨(R u65 Z851 65),Z1760,(R u101 Z2732 101),Z3823⟩,⟨(R Z1075 u69 69),Z2048,(R (R Z2885 u52 52) u64 64),Z3949⟩⟩,⟨⟨⟨Z288,Z4059,Z288,Z288⟩,Z1393,Z2343,Z3202⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4141,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1585,(R u121 Z2523 121),Z3545⟩,⟨Z909,Z1856,Z2778,Z3875⟩,⟨(R u7 Z1132 7),(R u57 Z2074 57),Z2908,Z3968⟩⟩,⟨⟨⟨Z334,Z4078,Z334,Z334⟩,Z1494,Z2372,Z3247⟩,⟨⟨(R Z651 u69 69),Z4161,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1636,Z2589,Z3635⟩,⟨Z969,(R u101 Z1895 101),Z2799,(R Z3903 u90 90)⟩,⟨Z1182,Z2162,(R u121 Z2937 121),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1202,Z2168,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z370 71),Z4084,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1499,Z2377,Z3260⟩,⟨Z696,(R (R Z1657 u80 80) u92 92),Z2594,Z3666⟩,⟨(R u84 Z1003 84),(R u101 (R Z1904 u69 69) 101),Z2804,Z3909⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4029 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1239 57),(R u60 (R u44 Z2229 44) 60),(R u57 Z3110 57)⟩,⟨⟨Z479,Z4109,Z479,Z479⟩,Z1520,Z2418,(R Z3315 u124 124)⟩,⟨Z762,Z1732,(R u84 Z2677 84),Z3773⟩,⟨Z1051,(R u37 (R u7 Z1974 7) 37),Z2847,Z3936⟩⟩,⟨⟨⟨Z182,Z4046,Z182,Z182⟩,(R u28 Z1346 28),(R u101 Z2304 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z531,Z4129,Z531,Z531⟩,Z1566,(R (R Z2484 u80 80) u108 108),Z3390⟩,⟨Z871,Z1787,(R u101 Z2742 101),Z3830⟩,⟨Z1094,Z2054,Z2891,Z3954⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4066,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u60 (R u28 Z1404 28) 60),Z2358,Z3207⟩,⟨⟨Z605,Z4147,Z605,Z605⟩,Z1591,Z2541,Z3570⟩,⟨(R Z938 u20 20),(R Z1868 u108 108),Z2786,Z3880⟩,⟨(R u71 Z1158 71),(R u121 Z2096 121),(R u57 Z2925 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4017 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1213 84),(R u44 Z2172 44),(R u121 Z2977 121)⟩,⟨⟨(R u65 Z421 65),Z4090,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1506,Z2381,Z3292⟩,⟨(R Z700 u80 80),(R u37 (R u1 Z1677 1) 37),(R (R Z2619 u52 52) u59 59),Z3696⟩,⟨(R u84 Z1015 84),(R u101 Z1933 101),Z2808,Z3916⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4034,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1253 57),(R u60 (R u44 Z2235 44) 60),(R u57 Z3117 57)⟩,⟨⟨(R Z489 u90 90),Z4114,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1534,Z2430,Z3322⟩,⟨(R u1 Z817 1),Z1751,Z2685,Z3780⟩,⟨Z1058,(R u101 (R u71 Z2000 71) 101),Z2857,(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4052,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1384,(R u101 Z2313 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,Z1572,(R u57 Z2490 57),Z3498⟩,⟨Z884,Z1817,Z2755,Z3839⟩,⟨Z1121,Z2058,Z2897,Z3959⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4070,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1447,Z2365,Z3211⟩,⟨⟨Z626,Z4152,Z626,Z626⟩,Z1597,(R (R Z2567 u52 52) u58 58),Z3591⟩,⟨(R u84 Z947 84),(R u37 Z1875 37),Z2792,Z3884⟩,⟨(R u71 Z1167 71),(R u121 Z2109 121),(R u121 Z2930 121),(R Z3999 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4021 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1220 84),(R Z2218 u108 108),(R u121 Z3036 121)⟩,⟨⟨Z446,Z4100,Z446,Z446⟩,Z1510,Z2392,Z3299⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1703 65) 101),Z2641,Z3733⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z1938 101),Z2833,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1277 121),(R u60 (R u44 Z2242 44) 60),(R u121 Z3137 121)⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,Z1546,(R u44 Z2436 44),Z3328⟩,⟨(R u65 Z845 65),Z1755,(R Z2694 u124 124),Z3787⟩,⟨Z1067,Z2030,(R (R Z2880 u52 52) u64 64),Z3946⟩⟩,⟨⟨⟨Z284,Z4056,Z284,Z284⟩,(R Z1390 u92 92),Z2332,Z3193⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4138,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,Z1582,Z2511,Z3519⟩,⟨(R u84 Z902 84),(R u44 Z1829 44),Z2767,Z3868⟩,⟨Z1126,Z2064,Z2901,Z3964⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4074,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1482,Z2369,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z638,Z4157,Z638,Z638⟩,Z1605,Z2586,Z3613⟩,⟨Z954,(R u101 Z1890 101),Z2796,Z3898⟩,⟨(R u71 Z1174 71),Z2148,(R u121 Z2934 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4025 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1225 84),Z2222,(R u121 Z3040 121)⟩,⟨⟨Z467,Z4105,Z467,Z467⟩,Z1514,Z2411,Z3306⟩,⟨(R u71 Z746 71),Z1726,Z2645,Z3756⟩,⟨Z1028,Z1958,Z2839,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4042,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u28 Z1299 28),(R u37 Z2285 37),(R u121 Z3144 121)⟩,⟨⟨Z523,Z4123,Z523,Z523⟩,Z1553,Z2464,Z3384⟩,⟨(R u65 Z853 65),Z1761,(R u101 Z2734 101),Z3826⟩,⟨Z1076,Z2049,Z2886,Z3950⟩⟩,⟨⟨⟨Z290,Z4060,Z290,Z290⟩,(R u28 Z1395 28),Z2345,Z3203⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),Z4142,(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,Z1586,(R u121 Z2525 121),Z3551⟩,⟨(R Z915 u90 90),Z1857,Z2780,Z3876⟩,⟨(R u7 Z1135 7),(R u57 Z2076 57),Z2909,Z3969⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4079,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1495,Z2373,Z3252⟩,⟨⟨Z652,Z4164,Z652,Z652⟩,Z1641,Z2590,Z3645⟩,⟨(R u84 Z997 84),(R u101 Z1896 101),Z2800,(R Z3904 u90 90)⟩,⟨Z1186,(R Z2164 u108 108),(R u121 Z2938 121),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4013,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1203 u20 20),(R Z2169 u108 108),(R u121 Z2943 121)⟩,⟨⟨(R Z386 u80 80),Z4086,(R Z386 u80 80),(R Z386 u80 80)⟩,Z1500,Z2378,Z3261⟩,⟨Z697,(R (R Z1658 u80 80) u92 92),(R (R Z2615 u52 52) u59 59),Z3668⟩,⟨(R u84 Z1008 84),Z1905,Z2805,Z3910⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1242 57),(R u60 (R u44 Z2231 44) 60),(R u57 Z3111 57)⟩,⟨⟨Z481,Z4110,Z481,Z481⟩,Z1528,Z2420,Z3317⟩,⟨Z773,Z1734,Z2679,Z3775⟩,⟨Z1053,(R u101 (R u71 Z1988 71) 101),Z2853,Z3938⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4048,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1367 u59 59),(R u101 Z2307 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z535,Z4130,Z535,Z535⟩,Z1568,(R (R Z2486 u80 80) u108 108),Z3430⟩,⟨Z873,Z1799,(R u101 Z2745 101),Z3833⟩,⟨Z1109,Z2055,Z2892,Z3955⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4067,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u60 (R u28 Z1407 28) 60),Z2359,Z3208⟩,⟨⟨Z606,Z4148,Z606,Z606⟩,Z1592,(R (R Z2562 u52 52) u58 58),Z3572⟩,⟨(R Z940 u20 20),(R Z1869 u108 108),Z2788,Z3881⟩,⟨(R u71 Z1161 71),(R u121 Z2100 121),(R u57 Z2926 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1215 84),(R u44 Z2175 44),(R u121 Z2978 121)⟩,⟨⟨(R u65 Z424 65),Z4092,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1507,Z2382,Z3293⟩,⟨(R Z701 u80 80),(R u37 (R u1 Z1678 1) 37),Z2632,Z3699⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1934 101),Z2811,Z3917⟩⟩,⟨⟨⟨Z87,Z4035,Z87,Z87⟩,(R u57 Z1254 57),(R u60 (R u44 Z2237 44) 60),(R u57 Z3118 57)⟩,⟨⟨(R Z490 u90 90),Z4115,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1540,Z2432,Z3324⟩,⟨(R u1 Z823 1),Z1752,(R u84 Z2686 84),Z3783⟩,⟨Z1060,Z2011,Z2858,Z3943⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4053,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1386,(R u101 Z2317 101),Z3186⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,Z1574,(R u57 Z2493 57),Z3500⟩,⟨(R u84 Z891 84),Z1818,Z2758,Z3854⟩,⟨Z1123,Z2059,Z2898,Z3961⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4071,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1469,Z2366,Z3231⟩,⟨⟨Z628,Z4153,Z628,Z628⟩,Z1598,Z2577,Z3593⟩,⟨(R u84 Z948 84),(R u37 Z1880 37),Z2793,Z3886⟩,⟨(R u71 Z1169 71),Z2112,(R u121 Z2931 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4022 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1221 84),(R Z2219 u108 108),(R u121 Z3037 121)⟩,⟨⟨Z452,Z4102,Z452,Z452⟩,Z1511,Z2398,Z3300⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1704 65) 101),Z2642,Z3752⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 Z1939 101),Z2834,Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1279 121),(R u60 (R u44 Z2243 44) 60),(R u121 Z3138 121)⟩,⟨⟨Z515,Z4119,Z515,Z515⟩,(R Z1547 u90 90),(R u44 Z2440 44),Z3333⟩,⟨(R u65 Z847 65),Z1756,(R u37 Z2716 37),Z3789⟩,⟨(R Z1070 u69 69),Z2031,(R (R Z2881 u52 52) u64 64),Z3947⟩⟩,⟨⟨⟨Z285,Z4057,Z285,Z285⟩,(R Z1391 u92 92),Z2339,Z3199⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4139,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,Z1583,(R u121 Z2516 121),Z3524⟩,⟨(R u84 Z903 84),Z1845,Z2768,Z3873⟩,⟨Z1127,(R u57 Z2067 57),Z2906,Z3965⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4075,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1487,Z2370,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4158,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1606,Z2587,Z3620⟩,⟨Z958,(R u101 Z1891 101),Z2797,Z3901⟩,⟨(R u71 Z1175 71),Z2150,(R u121 Z2935 121),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4026 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1226 84),(R u44 Z2224 44),(R u121 Z3041 121)⟩,⟨⟨Z470,Z4106,Z470,Z470⟩,Z1517,Z2412,Z3310⟩,⟨(R u71 Z748 71),Z1728,Z2646,Z3757⟩,⟨Z1032,(R u37 (R u7 Z1962 7) 37),Z2841,Z3928⟩⟩,⟨⟨⟨Z178,Z4043,Z178,Z178⟩,(R Z1313 u58 58),(R u37 Z2291 37),(R u121 Z3149 121)⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,Z1560,Z2475,Z3385⟩,⟨(R u65 Z856 65),Z1763,(R u101 Z2736 101),Z3827⟩,⟨Z1087,Z2051,Z2888,Z3951⟩⟩,⟨⟨⟨Z293,Z4061,Z293,Z293⟩,(R u60 (R u28 Z1398 28) 60),Z2348,Z3204⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),Z4143,(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,Z1588,(R u121 Z2529 121),Z3563⟩,⟨Z917,(R Z1865 u108 108),Z2781,Z3877⟩,⟨(R u7 Z1139 7),(R u57 Z2083 57),Z2910,Z3970⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4080,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1496,Z2374,Z3257⟩,⟨Z675,(R (R Z1653 u80 80) u92 92),Z2591,Z3651⟩,⟨(R u84 Z999 84),(R u101 Z1898 101),Z2801,Z3905⟩,⟨Z1191,(R Z2165 u108 108),(R u121 Z2939 121),Z4009⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474622 ok2474622)
