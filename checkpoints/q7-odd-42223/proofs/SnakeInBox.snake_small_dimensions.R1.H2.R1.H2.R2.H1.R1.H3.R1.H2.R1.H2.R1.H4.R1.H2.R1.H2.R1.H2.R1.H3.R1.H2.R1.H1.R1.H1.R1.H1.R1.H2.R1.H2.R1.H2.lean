import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2369363 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139653010145376) (lf 548869) (lf 548869)) (lf 11068262641749675245580) (lf 14967087323) (lf 3473729)) (node (lf 1187857) (lf 1499191) (lf 1958087) (lf 11543830572)) (node (lf 1253401) (lf 69823216705567) (lf 7852433461) (lf 12080021544)) (node (lf 123708011454623) (lf 100344827939109294114897932) (lf 141304358772929) (lf 117660227125306))) (node (node (lf 2483101701) (lf 16040452267) (lf 51132995575837) (lf 3318163)) (node (lf 12013707411) (lf 106115288719513) (lf 68726792478765) (lf 14227767303)) (node (lf 32437539397651) (lf 1581121) (lf 8389615723) (lf 100067101294636)) (node (lf 11476983971) (lf 62127843385361) (lf 3547567) (lf 589891))) (node (node (lf 1122439) (lf 105564995960976) (lf 139103053717661) (lf 3539313)) (node (lf 46732801122309) (lf 12550840493) (lf 69826572574827) (lf 100065759117336)) (node (lf 10805813397) (lf 1728707) (lf 2072701) (lf 105565196386356)) (node (lf 11611185285) (lf 121510330785989) (lf 3178785) (lf 17047249022))) (node (node (lf 918828891648401540) (lf 12550824099) (lf 1843297) (lf 3416479)) (node (lf 6641530511650192507012) (lf 864793395117523100) (lf 974899) (lf 98966515908636)) (node (lf 14966579351) (lf 1695949) (lf 14093884496544902529086) (lf 12214403126)) (node (lf 1333091880732491784) (lf 6510272597) (lf 3522861) (lf 1695856)))) (node (node (node (lf 1204357) (lf 3288719403) (lf 16846151899) (lf 3490121)) (node (lf 5436088337) (lf 11437512780695877238806) (lf 135255903748262) (lf 12214919222)) (node (lf 2214797333) (lf 106115691372719) (lf 974903) (lf 548904)) (node (lf 106113677861009) (lf 1695823) (lf 141304157438144) (lf 139650460008506))) (node (node (lf 10000343173) (lf 35737416622121) (lf 123709890978005) (lf 3309923)) (node (lf 14161240211) (lf 1531963) (lf 68726792233005) (lf 15033171975)) (node (lf 837756402579759250) (lf 1441187619047604256) (lf 8523833435) (lf 13087637548)) (node (lf 24741763391523) (lf 1728595) (lf 3326221) (lf 1695939))) (node (node (lf 1122313) (lf 3557187619) (lf 9298167940976408625308) (lf 3252619)) (node (lf 117108257235091) (lf 16980074669) (lf 17114718443) (lf 13087473688)) (node (lf 2214846487) (lf 13758931077) (lf 1711436586065690716) (lf 12080242740)) (node (lf 30239321546787) (lf 117112082825364) (lf 3211559) (lf 14362001480))) (node (node (lf 647215) (lf 1387137825643986964) (lf 141302345490653) (lf 3359103)) (node (lf 47832446984211) (lf 35738356244535) (lf 2056439) (lf 10469531676)) (node (lf 35736342749213) (lf 1794255) (lf 141304358985967) (lf 117659958689846)) (node (lf 10994736874783114616866) (lf 712729) (lf 3473717) (lf 17047347326)))) (node (node (node (lf 1335431) (lf 4228243499) (lf 9224371956933029675162) (lf 3293515)) (node (lf 14027071633) (lf 7010591510958326464662) (lf 7315742763) (lf 12886007872)) (node (lf 6789122479188201341064) (lf 140200686117023) (lf 17114783959) (lf 1695784)) (node (lf 7084274890716363292816) (lf 909391) (lf 3252619) (lf 12885549120))) (node (node (lf 11074183301) (lf 62126769446957) (lf 123709890928845) (lf 3211631)) (node (lf 29139004465171) (lf 12819325099) (lf 15906726061) (lf 16912449543)) (node (lf 981886983952621714) (lf 141300197744817) (lf 16980599003) (lf 116559775957036)) (node (lf 24741763391493) (lf 14698602707) (lf 3260687) (lf 14362894422))) (node (node (lf 79791760533807327459983364) (lf 3959840803) (lf 123710025195735) (lf 3449251)) (node (lf 99516339658901) (lf 16980123829) (lf 1657386792662171696) (lf 116558433779736)) (node (lf 6375596059) (lf 963883583311200390) (lf 17249050875) (lf 123157382692916)) (node (lf 12282290339) (lf 122609976631495) (lf 3375401) (lf 17046683720))) (node (node (lf 1433745) (lf 12416622771) (lf 1153045214564941984) (lf 3539327)) (node (lf 118207768879251) (lf 35738356211759) (lf 2056371) (lf 13892812828)) (node (lf 35736342732817) (lf 1925339) (lf 9445881521099734106334) (lf 139650191573046)) (node (lf 129205167038635) (lf 794697) (lf 3522871) (lf 138552693194836)))) (node (node (node (lf 873787397950718084) (lf 7449600047) (lf 68725718605853) (lf 3342673)) (node (lf 5570207763) (lf 9076653869361651826838) (lf 16846250155) (lf 1105992)) (node (lf 828750302635278472) (lf 140200551833775) (lf 16577650871) (lf 917544)) (node (lf 2885984291) (lf 1958095) (lf 3350935) (lf 123158187999296))) (node (node (lf 73735) (lf 62126769446929) (lf 123709890863261) (lf 3375473)) (node (lf 46732801155093) (lf 12953542837) (lf 15906480301) (lf 85772107743256)) (node (lf 18143888187405) (lf 680003) (lf 17114816699) (lf 138550008840236)) (node (lf 99517413499043) (lf 1744981) (lf 3227925) (lf 1597552))) (node (node (lf 24740957888517) (lf 12148170899) (lf 140202699612375) (lf 3187075)) (node (lf 117110136316053) (lf 12148121757) (lf 974965) (lf 138548666662936)) (node (lf 14966595743) (lf 630851) (lf 1153060609606910172) (lf 102266795671606)) (node (lf 10920688686960707141640) (lf 1108007568553951382) (lf 3244331) (lf 14362992726))) (node (node (lf 1433759) (lf 12416622741) (lf 1594332548849745954) (lf 10470088732)) (node (lf 118209782145171) (lf 69823350956063) (lf 958549) (lf 10469900316)) (node (lf 53330676293649) (lf 7315529805) (lf 9445881518900173848766) (lf 12482838586)) (node (lf 1053944579064430763) (lf 6376104027) (lf 3350935) (lf 138552827412566))))) (node (node (node (node (node (lf 286739) (lf 16912449648) (lf 286739) (lf 286739)) (lf 11068532859376786292772) (lf 16846135515) (lf 3522881)) (node (lf 1140957193) (lf 11437260579116744491030) (lf 1958055) (lf 12080021511)) (node (lf 1677910037) (lf 96114251522628260181950494) (lf 2023543) (lf 12214255656)) (node (lf 88521223381137) (lf 14027432133) (lf 141304224555201) (lf 123157785346106))) (node (node (lf 2483200005) (lf 12819226791) (lf 68725718556701) (lf 3342687)) (node (lf 10403111059) (lf 106115288703129) (lf 68727060930637) (lf 14228185172)) (node (lf 50031738724379) (lf 35738356162593) (lf 8389615707) (lf 102266124582956)) (node (lf 12013887651) (lf 101553310987325458780586000) (lf 3383707) (lf 1597512))) (node (node (lf 1237127) (lf 1466419) (lf 9298167940976811344028) (lf 3359091)) (node (lf 83418980732527781374738436) (lf 12550840477) (lf 69826572574767) (lf 102264782405656)) (node (lf 14832345237) (lf 46734412161093) (lf 14020088513050675347548) (lf 12080144436)) (node (lf 12148056197) (lf 121510330785941) (lf 3244321) (lf 647240))) (node (node (lf 385041) (lf 12550824083) (lf 53332690051105) (lf 3441021)) (node (lf 7822230220957683957892) (lf 1135012671697289372) (lf 1007667) (lf 100066027552796)) (node (lf 14966841503) (lf 1679555) (lf 14093884496544902398014) (lf 12214460470)) (node (lf 1400875) (lf 712789) (lf 3375413) (lf 16912449615)))) (node (node (node (lf 1335429) (lf 3288719399) (lf 14967070875) (lf 3195211)) (node (lf 10805715081) (lf 11437512784544503480342) (lf 1925227) (lf 12482723847)) (node (lf 88520954929301) (lf 106115691372703) (lf 8523800663) (lf 1597480)) (node (lf 123705863905425) (lf 663631) (lf 3162371) (lf 12885450816))) (node (node (lf 11074084997) (lf 62126769446959) (lf 139103322218715) (lf 3342691)) (node (lf 7748434236364146507923) (lf 11585104751532957909034) (lf 13429734148749316948012) (lf 15033491552)) (node (lf 981871590655615122) (lf 175926222913568) (lf 8523833403) (lf 11543314476)) (node (lf 29139809902627) (lf 14430150867) (lf 3162383) (lf 14227767363))) (node (node (lf 40134925950981) (lf 3557187603) (lf 1826911) (lf 3375481)) (node (lf 117108525670547) (lf 16980074653) (lf 17114718383) (lf 10201137176)) (node (lf 4228128799) (lf 14295801989) (lf 1711436585663037532) (lf 13893009460)) (node (lf 30239724216359) (lf 990909030104334484) (lf 3227943) (lf 15033172040))) (node (node (lf 9961593105864873607174) (lf 1387172460461703204) (lf 123710025212065) (lf 3383707)) (node (lf 47832447049751) (lf 35738356244527) (lf 2023635) (lf 13087506460)) (node (lf 35736342749209) (lf 1925327) (lf 141304358985951) (lf 123157516910646)) (node (lf 96218878664867) (lf 794709) (lf 3522869) (lf 117661971955796)))) (node (node (node (lf 1335443) (lf 7449468971) (lf 1810525) (lf 3342667)) (node (lf 1204243) (lf 9076653869361651925158) (lf 7449960491) (lf 1105987)) (node (lf 720660063086346376) (lf 140200551866551) (lf 17114783927) (lf 14227767336)) (node (lf 8265006124671624773776) (lf 1712335) (lf 3285391) (lf 13893107776))) (node (node (lf 13221666949) (lf 35737416572945) (lf 139103322218709) (lf 3285391)) (node (lf 46732801122323) (lf 12819325083) (lf 139104127639725) (lf 16912539772)) (node (lf 1286173) (lf 9445602264933327044768) (lf 16980598971) (lf 117659287601196)) (node (lf 29139809902597) (lf 14430134419) (lf 3293455) (lf 15033172035))) (node (node (lf 84122371432581) (lf 12282405043) (lf 140202833862875) (lf 3473785)) (node (lf 117108525703317) (lf 12953428125) (lf 13577312605488510795824) (lf 117657945423896)) (node (lf 10805829787) (lf 5436416009) (lf 17249050861) (lf 12080513076)) (node (lf 12282355879) (lf 118211661586583) (lf 3424553) (lf 14227767375))) (node (node (lf 1695889) (lf 101716973740197) (lf 9445746397716005126304) (lf 10200743943)) (node (lf 100615985504407) (lf 35738356211743) (lf 1728691) (lf 116558702215196)) (node (lf 53330676293661) (lf 1053962173398220994) (lf 9445881521099734106302) (lf 105565599039546)) (node (lf 129205167022243) (lf 794649) (lf 3359035) (lf 139652204838996)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 68725987057741) (lf 3424597)) (node (lf 1812127763) (lf 9076653868811560468630) (lf 1126030764565946538) (lf 1695751)) (node (lf 828750302635262088) (lf 140200551833759) (lf 25233899636) (lf 16912449576)) (node (lf 6644080675) (lf 1712209) (lf 3391749) (lf 12885819456))) (node (node (lf 188423) (lf 106114751783085) (lf 139103322218653) (lf 3408241)) (node (lf 29139004465157) (lf 12953542829) (lf 139104127393965) (lf 10200875032)) (node (lf 51129505521685) (lf 811075) (lf 16846250171) (lf 139649520484396)) (node (lf 11611185315) (lf 51132995624981) (lf 3326231) (lf 16912449603))) (node (node (lf 9887797112474236461060) (lf 12550856883) (lf 8265145767599913156766) (lf 3219847)) (node (lf 117108525670533) (lf 16980025517) (lf 1007733) (lf 139648178307096)) (node (lf 10671579287) (lf 745551) (lf 2089087) (lf 105565330604086)) (node (lf 1333091880732508196) (lf 1108003719927611542) (lf 3309867) (lf 15033172047))) (node (node (lf 1695903) (lf 101716973625493) (lf 1941701) (lf 327687)) (node (lf 118209782210711) (lf 34638576148527) (lf 958517) (lf 138548935098396)) (node (lf 87046200935750735069642768) (lf 5436448781) (lf 9408965512754617893054) (lf 12482895930)) (node (lf 1053944579064422562) (lf 6241869907) (lf 3375425) (lf 139652339056726))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683760) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11068532859376786243596) (lf 14832853147) (lf 3547567)) (node (lf 2214731785) (lf 11437512784544503578662) (lf 1630375) (lf 12080701492)) (node (lf 2214797335) (lf 106115691405495) (lf 1040503) (lf 12482723880)) (node (lf 106113677893785) (lf 15906513101) (lf 141304291885248) (lf 12483166266))) (node (node (lf 4630814725) (lf 16040583343) (lf 68725718491165) (lf 3514795)) (node (lf 12013723795) (lf 105565532897460) (lf 68727060930605) (lf 14362001415)) (node (lf 10404368998033204142098) (lf 175926223028272) (lf 8389615675) (lf 105564659515436)) (node (lf 801734203301724323) (lf 123709085556881) (lf 3227913) (lf 1695811))) (node (node (lf 1368199) (lf 3691421747) (lf 9298167940976811278492) (lf 3391859)) (node (lf 86321931657363) (lf 16980074677) (lf 13503521126143666798638) (lf 105563317338136)) (node (lf 8117288054694580748428) (lf 46734143692805) (lf 1711436586065756268) (lf 13087703092)) (node (lf 810742502000967812) (lf 120960574963908) (lf 3277089) (lf 1695816))) (node (node (lf 647185) (lf 6863008549520194945170) (lf 53332555735073) (lf 3473789)) (node (lf 1237015) (lf 1135009372759752860) (lf 679987) (lf 102265050841116)) (node (lf 8191210140627843104918) (lf 1794253) (lf 14093884496544365527102) (lf 13893025846)) (node (lf 32438747504683) (lf 794711) (lf 3391797) (lf 16913129596)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 14698569883) (lf 3244363)) (node (lf 11879456905) (lf 105015642841239) (lf 7449976939) (lf 12483354682)) (node (lf 101715094462613) (lf 140200686117047) (lf 8523800631) (lf 589864)) (node (lf 123708011454617) (lf 647239) (lf 3195139) (lf 13087801408))) (node (node (lf 13221568645) (lf 35737416605737) (lf 139103053766869) (lf 3195245)) (node (lf 1220629) (lf 11585104751532957909018) (lf 13429788191944845393964) (lf 917511)) (node (lf 981886983952629915) (lf 17248559295) (lf 17114833147) (lf 11543371820)) (node (lf 29140078338083) (lf 14698586323) (lf 3211535) (lf 14228676692))) (node (node (lf 40134926016521) (lf 3959873587) (lf 69825498701911) (lf 3408249)) (node (lf 117110136283283) (lf 12953493677) (lf 1144045712696787118) (lf 10201194520)) (node (lf 6375612447) (lf 954875284410613892) (lf 141304224768237) (lf 116560312827956)) (node (lf 10846928735012479320070) (lf 120960574849172) (lf 3309863) (lf 917576))) (node (node (lf 1187975) (lf 1387172460461703188) (lf 1153045214564942032) (lf 3408255)) (node (lf 84023517438318590189256710) (lf 35738356244511) (lf 2023603) (lf 10469572636)) (node (lf 53330676293663) (lf 1794243) (lf 141304358985919) (lf 12214730806)) (node (lf 102815948431523) (lf 696393) (lf 3359031) (lf 123159530176596)))) (node (node (node (lf 1597587) (lf 4228243495) (lf 68725987057755) (lf 3440973)) (node (lf 1543675923) (lf 9076653869361651925142) (lf 16040960235) (lf 1597575)) (node (lf 828750302635278484) (lf 140200551866543) (lf 2023639) (lf 14362001448)) (node (lf 1335331) (lf 1695943) (lf 3293443) (lf 116561118134336))) (node (node (lf 13221798021) (lf 62126769446953) (lf 123709890928797) (lf 3309935)) (node (lf 29139004497941) (lf 16845856923) (lf 16980484301) (lf 17046683655)) (node (lf 18143888236565) (lf 565315) (lf 17114816747) (lf 123156845821996)) (node (lf 29140078338053) (lf 14698569875) (lf 3326223) (lf 15033983072))) (node (node (lf 79174032212100) (lf 12550840499) (lf 140202833862871) (lf 3506553)) (node (lf 99516071190661) (lf 16980123821) (lf 1657386792661942320) (lf 123155503644696)) (node (lf 10805829783) (lf 12101424440460528091144) (lf 17249050845) (lf 138550545711156)) (node (lf 819750800901554310) (lf 1108007568553951430) (lf 3457321) (lf 14228774996))) (node (node (lf 1302663) (lf 12148170917) (lf 1153045214564843680) (lf 10201653272)) (node (lf 118208171548823) (lf 69823350956087) (lf 137455463973042) (lf 117658213859356)) (node (lf 35736342700049) (lf 1679437) (lf 9445881521099733975230) (lf 12482797626)) (node (lf 837765199746654370) (lf 598041) (lf 3391803) (lf 123159664394326)))) (node (node (node (lf 872488965) (lf 11745452199) (lf 68725987057693) (lf 3277149)) (node (lf 10134659219) (lf 106115288719541) (lf 1941613) (lf 1105999)) (node (lf 1269787) (lf 7084410014100092207262) (lf 2056315) (lf 17046683688)) (node (lf 11208532131) (lf 62127843418185) (lf 3449251) (lf 138551351017536))) (node (node (lf 319495) (lf 106114751766673) (lf 139103053717709) (lf 3457393)) (node (lf 46731190509573) (lf 12953542813) (lf 1135037413930401964) (lf 94568200896536)) (node (lf 10805813403) (lf 1614019) (lf 16846119099) (lf 100067638165556)) (node (lf 12148056227) (lf 6241820693) (lf 3244315) (lf 16913031292))) (node (node (lf 112711552966797) (lf 12282388643) (lf 9371954918371161129118) (lf 3375485)) (node (lf 117110136348821) (lf 16980025501) (lf 958515) (lf 10469310492)) (node (lf 14966579355) (lf 876623) (lf 69827243663423) (lf 12214362166)) (node (lf 1333088032240467976) (lf 1108007568553853078) (lf 3391789) (lf 15034081376))) (node (node (lf 1695919) (lf 12148056213) (lf 1613989) (lf 1105960)) (node (lf 6715326495144419672198) (lf 69823216705591) (lf 8389566549) (lf 139648446742556)) (node (lf 106113677910169) (lf 7315628109) (lf 141304359002337) (lf 13893058618)) (node (lf 1417261) (lf 6241869851) (lf 3408193) (lf 15033303136))))) (node (node (node (node (node (lf 1106053) (lf 139654889193596) (lf 1106053) (lf 1106053)) (lf 8707655931444491223180) (lf 14967070931) (lf 3293511)) (node (lf 3288604689) (lf 11437512784544503578646) (lf 16040648871) (lf 12214255623)) (node (lf 18143619751945) (lf 140200686117051) (lf 974935) (lf 12885426216)) (node (lf 123705863938201) (lf 14832738501) (lf 141304291655872) (lf 138550948364346))) (node (node (lf 78582687194285503361908741) (lf 35737416622125) (lf 105180088500219139439820828) (lf 3228003)) (node (lf 12013756563) (lf 105565532881048) (lf 62129722466349) (lf 14362402902)) (node (lf 102814874558611) (lf 175926223028256) (lf 8523833451) (lf 11543273516)) (node (lf 1351717) (lf 114912791199888) (lf 3178765) (lf 1597519))) (node (node (lf 1630343) (lf 3959857203) (lf 9298154428528259072156) (lf 3539315)) (node (lf 99516071190675) (lf 12550774941) (lf 13503584176538449985582) (lf 10201096216)) (node (lf 2214846491) (lf 14295867589) (lf 1711436586065756252) (lf 12080185396)) (node (lf 1368103) (lf 120960574963860) (lf 3195173) (lf 14227767368))) (node (node (lf 647199) (lf 1482805) (lf 123710025212113) (lf 3539325)) (node (lf 47832447000599) (lf 1564735) (lf 111830139851395718072385586) (lf 105563585773596)) (node (lf 1318945) (lf 1925325) (lf 14093884494345342271550) (lf 116560447045686)) (node (lf 32438613270563) (lf 712777) (lf 3424565) (lf 17046683727)))) (node (node (node (lf 1204359) (lf 7449485359) (lf 16846119067) (lf 3260747)) (node (lf 14026940553) (lf 105015642742935) (lf 7315742819) (lf 12885426183)) (node (lf 101715631349909) (lf 140200686117039) (lf 2089207) (lf 647208)) (node (lf 123708011454609) (lf 778319) (lf 3227907) (lf 12885491776))) (node (node (lf 13221601413) (lf 62125695672361) (lf 121510733455517) (lf 3309933)) (node (lf 29138736029715) (lf 11585104749883086422042) (lf 16980484331) (lf 1106032)) (node (lf 981886983818403986) (lf 106115691389105) (lf 16980599019) (lf 13892943916)) (node (lf 29140078370853) (lf 14295916691) (lf 3244303) (lf 14362001475))) (node (node (lf 40134926082057) (lf 3691405331) (lf 105784551419033653416149022) (lf 3424633)) (node (lf 86321931657349) (lf 12953493661) (lf 62129856946225) (lf 13892780056)) (node (lf 4228112411) (lf 12027664488512300269574) (lf 141304224768221) (lf 117659824472116)) (node (lf 100617059360931) (lf 6376054807) (lf 3326247) (lf 16912449608))) (node (node (lf 1302673) (lf 1387172460461588500) (lf 1013431976714698912) (lf 3441023)) (node (lf 100615582834835) (lf 69823350956091) (lf 2056403) (lf 10469629980)) (node (lf 35736342732825) (lf 1925315) (lf 140204578693311) (lf 138550679928886)) (node (lf 129204227498147) (lf 696345) (lf 3408183) (lf 14227996756)))) (node (node (node (lf 1597603) (lf 7449468967) (lf 68725718605909) (lf 3244369)) (node (lf 1812111379) (lf 9076626847213796245654) (lf 16040943787) (lf 589831)) (node (lf 828746454143238280) (lf 140200551866527) (lf 2023607) (lf 15033172008)) (node (lf 2617548835) (lf 1827023) (lf 3326211) (lf 117660629778496))) (node (node (lf 1105927) (lf 62125695639569) (lf 139103322218701) (lf 3342703)) (node (lf 29138736029701) (lf 9224227823600260169882) (lf 16980484269) (lf 17046757502)) (node (lf 51129505521691) (lf 581699) (lf 17114816731) (lf 11543642156)) (node (lf 10773132750418740527108) (lf 8043744303020015894674) (lf 3178773) (lf 917571))) (node (node (lf 24740957921293) (lf 12148170915) (lf 140202833862815) (lf 3539321)) (node (lf 117108257235077) (lf 16980123805) (lf 1657386792527724592) (lf 10201464856)) (node (lf 12819112095) (lf 647245) (lf 16980484317) (lf 139650057355316)) (node (lf 26940786663461) (lf 999917328870719638) (lf 3522857) (lf 14362001487))) (node (node (lf 1433735) (lf 12416622757) (lf 1153045214430625952) (lf 10469212167)) (node (lf 118209782161559) (lf 69823350956079) (lf 1024117) (lf 123155772080156)) (node (lf 53330676293657) (lf 6241787981) (lf 9445881521099197104318) (lf 13087752250)) (node (lf 1053937981860438178) (lf 1794139) (lf 3277119) (lf 14362214486)))) (node (node (node (lf 1409359877) (lf 12819226795) (lf 68725718556749) (lf 3211615)) (node (lf 10403094675) (lf 101717107974297) (lf 68727060930667) (lf 1695879)) (node (lf 32437673631771) (lf 9371810785588751483038) (lf 8523849851) (lf 98967589650476)) (node (lf 11476967587) (lf 62128917192777) (lf 3482023) (lf 139650862661696))) (node (node (lf 581639) (lf 97318457409680) (lf 121510330736797) (lf 3482023)) (node (lf 46732801187861) (lf 16980123835) (lf 1957999) (lf 98966247473176)) (node (lf 10537361549) (lf 1630403) (lf 9372081034554964132026) (lf 102266661453876)) (node (lf 12148121765) (lf 102762974726246480931749908) (lf 3326235) (lf 17046683715))) (node (node (lf 918820095555379332) (lf 12282388627) (lf 9371950412022486253726) (lf 3391869)) (node (lf 117110136283269) (lf 16979959965) (lf 1007735) (lf 94568469331996)) (node (lf 12819095703) (lf 12175328519692063703106) (lf 14093884496544902529118) (lf 13087719478)) (node (lf 1333091880732508168) (lf 9076798001593970114710) (lf 3457325) (lf 917583))) (node (node (lf 927837191354318982) (lf 828761849185206420) (lf 15839297700) (lf 11543085063)) (node (lf 7896026205551422750854) (lf 69823216705583) (lf 8389566517) (lf 11543085096)) (node (lf 123705863954585) (lf 6241755149) (lf 141304359002305) (lf 116560715481146)) (node (lf 59926403964965) (lf 6376087579) (lf 3440961) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba4404c2310649 0xf941f887c89017 0x1fd41f387ca901b 0xf943f6480f901a) (w 0xdbc00c48118fd6 0x14d429b837286df 0x205633085e49027 0x198432648178c9a)) (q (w 0x206e28d88198cbe 0x14942a2481d8a8a 0x16762ce85e6903f 0x1562410c371088d) (w 0x192430648238866 0x2096002835f0b1e 0x209e03780710639 0x20a6216843d06e5))) (q (q (w 0x9b2415c5a10c05 0xec41ef482d848a 0x163e2c8858e905f 0x196c2d64591800a) (w 0x20c6002806b0b1a 0x20ce32786510bfd 0x17ec41ac66b0bd9 0x20e61da84f4906f)) (q (w 0x17f441dc6610cbd 0xc9a41fc547107b 0x91c1364841907a 0x21162ce86629087) (w 0x1fa423c5a10cad 0x9aa424c181031e 0x16642da484b835e 0x190c273459980d6)))) (q (q (q (w 0x190e0c5807e8b6b 0xf1a426c4230a8d 0xf52427c0c9075e 0x16842f548518756) (w 0x21561f487c890a7 0xf6242bc66b0bf5 0x70c00c48598756 0x5bc195485b837a)) (q (w 0x13d41d5885490bb 0x94c42ac4f90f8e 0x13ec3a3829f0d96 0x11fc13d83ca90bf) (w 0x15342a78373068e 0x9ee277852f0a62 0x1f1c13d851710bd 0x1d1c3e287a309f2))) (q (q (w 0xfa4365454d89f6 0x3f242fc7c90a9f 0x62430c15b0146 0x62431c25904ae) (w 0x219e1e588658696 0x11fa434c51509e9 0x9cc12c825710ca 0x153c3e483ab09ea)) (q (w 0x1f1c13d85530d32 0x1f1427d874709f2 0xebc00c42738f46 0x11fc27a81a50696) (w 0xa1415581c703c6 0x17ec2d185ed0be6 0x1de411682e9064a 0xb1413882770e56))))) (q (q (q (q (w 0x136434c87a305b6 0x13d2138c4dd09b6 0x9c4386454f875e 0x1d8413982a30f1e) (w 0x1f1c13d85530a9a 0x1f1427d874709f2 0x145440742718f46 0x9c427c87c70866)) (q (w 0x9ee328864e84e7 0x1f1c1398279078d 0x13ac27d874709f2 0xf643e4427184e2) (w 0x158c07280e70896 0x136c26c82f5050e 0x39e33485ed09ba 0x19a2139c53309e9))) (q (q (w 0x16842f8454d8cd6 0xebc2aa83c68aa7 0x1f1c34c87a310b6 0x168627d874709f2) (w 0x96412b855510cd 0x3642d0827f09e6 0x13e427d87c70e8e 0x9c613886990f46)) (q (w 0x1de22d0c8570cd1 0x21522f6c2ef058a 0x39c3b082530aa2 0xfa43e483ab0a2a) (w 0x8d419485fb0b46 0x13ec3a385ed0e1a 0x13e43e382710d96 0x5bc16e86ec81cf)))) (q (q (q (w 0x1d1c13886cb01ce 0x1f2a073c7cd09f6 0x39c3e8857d07e6 0x1e3a073c2710d96) (w 0x13ec3a380e705a2 0x9c62a6863881cf 0xf6a2d1c83b0c75 0x13dc3e745ed8756)) (q (w 0xcaa073c0e70be3 0x10cc1e34639907a 0x16b432d860a8c77 0x1742327c06b06be) (w 0x13e428d45d1906a 0x1ddc34680188cd3 0x21561d780aa8eef 0x215e35187d500fd))) (q (q (w 0x17f23d6c7ad0031 0x33442a485b902a 0x177633085dc90cb 0x180e30188470a35) (w 0xf1a423c51107b1 0x18fc2ef4867875a 0x21ae2cf85e88bbf 0x1fa436c3090521)) (q (w 0x13b414c486f82ae 0x21b643683090533 0x21c618685130ae5 0x151a439c4870af5) (w 0x180c19548758a4a 0x21e6419832a90ef 0x156243dc539056d 0xc6c14a487d8a5a)))))) (q (q (q (q (q (w 0x205c28d487f8a26 0x220e18282949103 0x2216187831100fd 0xa52443c0d30225) (w 0x220c39248898626 0x11342b1488b8e42 0x22361d583c6889b 0x2246069888f8882)) (q (w 0x224e22a85110ae9 0xc5618a831700fd 0x151a18bc60b06bd 0xbf4143489589c6) (w 0x194430d48978a1a 0x138427185628c37 0x226e29582aa9133 0x15962b384df0ac9))) (q (q (w 0x15122b3c6510cc5 0x147c2a24845908a 0x227e123826a913b 0xfc437648a189f6) (w 0x2296282851a9147 0x1bb2453c3f50dd9 0xeac37988a987da 0x229c35c80f707b2)) (q (w 0x142437a86e308aa 0x229437e85030a0e 0x1bd41f386ec914f 0x229e453851a9157) (w 0x229c456c8a30ded 0x22be06b83c8914f 0x1fa458c2f50649 0xd1c1b948b381e6)))) (q (q (q (w 0x22d61e2852f0a62 0x22ac28a83ab09ea 0x1bcc27b86fb0de2 0x19e4375886309f2) (w 0x1bec21984fb0dc2 0x229c27c86f309ee 0xeb41e54863915a 0x12d41b98829115b)) (q (w 0x70c06f847f095e 0x1bc437588630696 0x13dc37d84fb0dc2 0x218e45384f90de6) (w 0x22d2453c3470789 0x19642db48b589de 0x162e00280c30b16 0xc0c2d886330bed))) (q (q (w 0x1014095430380d6 0x13fc13545b7813e 0x22b621688ac8bef 0xa2245bc81704d5) (w 0xc9245cc03b007a 0xba42a288bb907a 0x22f611884a50a4a 0x190a45fc0f7052d)) (q (w 0x91c425464382fe 0x56e0ad81309183 0xa12461c3f50fa1 0x183a0e5c1cb05f6) (w 0x187417dc35f0b26 0x183e1a3847e8b27 0x1f4230ec3f10fa1 0x231e29688c587da))))) (q (q (q (q (w 0x56a464c0f70529 0x71c0ed40a38146 0x232e07b83da82b7 0xd7a466c16f064d) (w 0x14243b8460d8c1a 0x174e32885d2919f 0xf122cfc59f0ba9 0x194627784770706)) (q (w 0x1942468c8171181 0x16b403548d3831a 0x23562fe83268b5b 0x231c3f988291169) (w 0x14b43f4852f0f82 0x8f411d807e9053 0x15142d184d6916b 0x175643585d4918f))) (q (q (w 0x17da435c49d08fd 0x13cc1e448d7848a 0x21ba46dc27f11b3 0x21be14b82950446) (w 0xf1a46ec42d0821 0x91414448df8882 0x238e0e3829a91c3 0xd7a44ac4dd1129)) (q (w 0x10742a346138c26 0x1172473c52511cb 0x11761ed83dd0762 0x1692474c50f09e9) (w 0x147c2b145a58c92 0x179c2b3854691d7 0x179e346807e8acf 0x9b2346c0e507b1)))) (q (q (q (w 0xfb43e548ed8ace 0x11241b2844291df 0x11262b388c08887 0x135a478c64d0a35) (w 0xfac47748f3873e 0x20861b3882091df 0x14e4409843905c9 0x15e427485769027)) (q (w 0x15e640c88748aef 0x1fc02180410231 0x23d623a839708ae 0x23de18c831b00fd) (w 0x23e622a83e30da5 0x147429c84490d85 0x160418688f90aea 0x104c27f86c50d76))) (q (q (w 0x112628988ef07de 0x96c15b800b03ed 0xb9441085b701c6 0x46c08c8143013a) (w 0x115c10d88f5011a 0x144c2ba857308ce 0xa842c0818d0666 0xf8c3d8400b861a)) (q (w 0x7f42a082671026 0xe641cb8576811b 0x13c414a80f7011a 0x1604150830d0016) (w 0x7f41dc854104ce 0x1384425408d8a26 0x181432685eb0a36 0x152c32f86670cc2))))))) (q (q (q (q (q (q (w 0x1c1c3cd8143894a 0x104c27f8449011a 0x13bc2b8408d91de 0x1126122884a8437) (w 0x13fc38181430ed9 0x13fc440884a8287 0x1c32233c2450a12 0x50c23385b787da)) (q (w 0x1fa046c413011a 0x146a0a1c30b0612 0x1f44282830b89fe 0x197c330864d07da) (w 0x13fc252854b08cf 0x1f32046c08d0826 0x236046882187da 0x6160c2818d0885))) (q (q (w 0xf622b3c51f0acd 0x14243b448f581e2 0xf8c3fa48f98a0e 0xfbc36a48fb87d6) (w 0x141446748fd87d6 0x15e62bc830a919f 0x44a2d8c6330b61 0xcc23f46338092)) (q (w 0xd841b4844691ff 0x171e32d85c69203 0x1e24481c51f0a8d 0x241620984ff10ea) (w 0xf5e1eb84eb07b9 0x210a1eec8190a8d 0x17ac4318907817e 0x199c33086050c9a)))) (q (q (q (w 0x242627f88750cbe 0x242e1cb839308e9 0x23b627f80bf11d9 0x1702486c4c90ae5) (w 0x1222487c5ab0cb2 0x14542444911897e 0x243e487806a9227 0x122248ac3ed0f1d)) (q (w 0x71c489491789d2 0x246628a83d89227 0xfb415d85790ef1 0x245420984ff0a12) (w 0x246e1f687608af3 0xfbc36545798af2 0xfb43bc491d87da 0x24861f6872a923f))) (q (q (w 0x81a2bcc08d0af2 0x13242bd4923834e 0x249e1f786c2924b 0x19d22f3c77d0bcd) (w 0x10c02083ef0232 0x24a448581429253 0xf5a197c331065e 0xb4c48a433181ee)) (q (w 0x24a632688a49217 0x442495c909123d 0x10c003804101c6 0xc14495492d801e) (w 0x119c482492b8826 0xccc15d858108cf 0x110c0c282a11256 0xa6a482c5410772))))) (q (q (q (q (w 0x10c02286b70a26 0xaec48489269257 0x24164828413124f 0x100e20184010ae9) (w 0x96c497c5170529 0x15d2498c0f30542 0x144c22b887f09e2 0x1fc49880f308ce)) (q (w 0xcbc48082a1125a 0x241411d8185047a 0x99c1dc85410886 0x101404f812e88cf) (w 0x119c234811502ca 0xcbc03f80f31262 0x99c0c282a1125a 0x15041dc89010886))) (q (q (w 0x4be482823d0476 0x59628c80fb0529 0x6161f183ef0da5 0x242c48a812f124d) (w 0x1cd2097c5790826 0x204c005423b87d6 0x193411d88a50e76 0x99c43a865f0cc2)) (q (w 0x15041dc841309fe 0xaf439187290e5e 0x2c1f786bc8017 0x146407b888a8017) (w 0x96c39282a10502 0x8ec1f187328477 0x2c2a0826705ca 0x2342bc812f0e4a)))) (q (q (q (w 0x23409783ef0d7a 0x2362a6864a8017 0x1314305865b0c61 0x163c2de412f86be) (w 0xdca11dc125000a 0x692197c4b90962 0x19ac2da440583de 0x1e4c3c6832e8887)) (q (w 0x119e284851a865f 0x13162f286610c9a 0xa522bcc8730535 0x19ac2f9458f81f2) (w 0x16f628b84f48b6b 0x17962fa86610cd9 0x16422c6c58d0009 0x17ce12582490366))) (q (q (w 0x182e28985390af5 0x197e26a84bf0af5 0x1aa335c42311d9 0xf7428d45b18b62) (w 0x204e15d891487bb 0x18141de85eb1085 0x218c37286571212 0x115423845eb89fe)) (q (w 0x1de2445c58110e7 0xfb42f584231212 0x23b61ef87d88bd7 0x17ae48588130bd5) (w 0xd42409c04310c1 0xe5c22d4351867e 0x117e1cb845e88b7 0xeda266c3990999)))))) (q (q (q (q (q (w 0x23ec40843b78682 0x75602281d49023 0x3fa07ec04301f9 0xe4c1d340ff8086) (w 0x1560208054874f 0x182a1a6c33d0699 0xec076460b8626 0xe8e1c583a281db)) (q (w 0x14201fc03f069d 0xe3c22740518072 0x113e1c884c6869f 0x73223cc33b08f1) (w 0x93444b41cd807a 0x218627f8842898f 0x237244bc4ff10e9 0x10c432848dd875a))) (q (q (w 0x234e21888d28ca3 0x4ba47dc4f70a35 0x165c002412f8722 0x162ca80048b2f) (w 0x1aa013c59b004d 0x16ac03545958b5e 0x1ae2d9806a8b37 0xe021afc61106bd)) (q (w 0x18ac23c43818c2a 0x16be31384788b57 0x139a23cc62908f1 0x191c27345b38c8a) (w 0x184631f863c89cf 0x17d2304c6250c11 0x198401345f58cc2 0x16ce33085b2804f)))) (q (q (q (w 0x175a2f0c6050bc1 0x19642cd45d78c0a 0x181632d862c8b37 0xc5a2c6c65b0b19) (w 0x19242dc43178cb6 0x172e32485ca8b73 0x181a2d7c6490b5d 0x188400246078c42)) (q (w 0x1ae310806a800b 0x16a21afc62106bd 0x17e42dd45a98bf2 0x16fe2fc85be8b77) (w 0x165a2e7c5f90b9d 0xcf400c45978bf2 0xd8e1b18018867b 0x621a0c3410031))) (q (q (w 0xdb400c433f867e 0x17e63d3801886db 0x6230ac7a90031 0x1ca400c46218f46) (w 0x189e38580188c4b 0x62314c7c10031 0x1ec400c462b8dd6 0x18f63a280188c5b)) (q (w 0x6231fc78d0031 0x1b2400c46458ebe 0x19263de80188c8f 0x6232cc7b50031) (w 0x541b940198f72 0x360068372802b 0xdca00bc01706e5 0xcdc01f43738d2a))))) (q (q (q (q (w 0x1a7c30a403f871a 0xd461ca8350871b 0x17e219fc047067d 0x1a7c1b945f98d3a) (w 0x185629888dc86e7 0x1892310c6990c41 0x19f431346258d02 0x18a635b86288c4f)) (q (w 0x18b2315c6790c55 0x1a8c3d6462d8d4e 0x18f6342863c8cb7 0x191231fc6910c7d) (w 0x19d432346458d12 0x192635986488c8f 0x6232cc6ab0cb1 0xcf41e540198d5e))) (q (q (w 0x19e600a865a8cc3 0xa1a340c2450509 0x13cc1e54695848a 0x1a8e27783c88d3f) (w 0x106421285210c19 0x18a2364c54b0a8a 0x1642375c50503a2 0xdb2385c2490496)) (q (w 0x21ea394c26304c2 0x1b2a3a2c25b0626 0x1f2a3afc3f307e2 0x1d7c3c6c6d507ea) (w 0xf9c1fa86d28f47 0x230c36d47a790be 0x1d841fa86c08f53 0x1ec61f287d88f5b)))) (q (q (q (w 0x1a5413688150bdd 0xfcc32345ef848a 0xfa431647b58cb2 0xfc43ee47b98c8e) (w 0x1ec43ee47bd8f8a 0x1f741f986ce8f63 0x217e264849a8f83 0xd3c04385990c45)) (q (w 0xc942a3814d07f2 0x20ac41d88eb064e 0x192c32b864d0a9a 0x127c327487b8a3e) (w 0x1aa441848c38456 0xf1a46ec7b30fb6 0x216447c490189de 0x1c2441848598a06))) (q (q (w 0x143414249058e1e 0x242e037823e9213 0x20c2493c22f09ad 0x6c401341e583ca) (w 0x2f402c83450096 0x2f600b8678804f 0x6c600b80150c55 0xd1600b80150eed)) (q (w 0x189233cc22d0649 0x7a2496c015002e 0x124c002c0050bb6 0xecc00b83409263) (w 0xf5c1ec80470762 0x24d612b86489267 0x2e628080b904d9 0x24de2fe88151095)))))))) (q (q (q (q (q (q (q (w 0x5c00a800d0c7d 0x54006863c9273 0x34496493b802e 0x24f602781e0925b) (w 0x11321a2c00d0689 0x12fc268444d8a16 0x3400a86448a17 0x24ea49fc765002e)) (q (w 0xbbc226493b8e96 0xbe42ca49418a56 0x216c193494385ee 0x6c600681b0928b) (w 0x251642182ef1289 0x15ca49cc7931271 0xbbc4664947897e 0x2f600680bc9293))) (q (q (w 0x189a4a5c85b04d5 0x25360068017002a 0x24424a7c2ef0ac5 0x1c444a64911838e) (w 0xbfc2618560929b 0xcec22149518a56 0xe3c2af49538672 0x7340ef49558722)) (q (w 0x52c0a6856292af 0x161e230858692b3 0xbac192495b8ab6 0xbb4193495d8452) (w 0x6fc39a495f82d6 0x258e1a084f492c3 0x259616d82dd0dbd 0x259e1c5839109a9)))) (q (q (q (w 0x25a6402857d0ff9 0x25ae16882dd0dcd 0x25b64a9824d0eb9 0x77a4b7c2ef0cf1) (w 0x1b2a010c1db0042 0x5cc193497187da 0x25d612382ac92e7 0x76c471c2e711c5)) (q (w 0x8bc11a872492ef 0x25ee284873c92f3 0x5c00680150031 0x25fe25a897d8fc2) (w 0x1f1a05ec7d50179 0x8d4192498187ea 0x1b424c2c2ef1307 0x262648e89879302))) (q (q (w 0x5c00680150c91 0x65c0ef498b8fca 0xfbc3f8498d83c2 0x5d42ca498f8db2) (w 0x6a40e481da9323 0x264e1d884f48353 0x224a4cac1bd0c4d 0xfbc4c04997861a)) (q (w 0x22e645c86869333 0x150e20f84a30a85 0x266e16782cd0dbd 0x1cd2213c593084d) (w 0xcaa2c9c6f705b2 0x12aa4cec23302ea 0x1582255c35f0c5e 0xbbc475462f85fa))))) (q (q (q (q (w 0x26860d5858c933f 0xc924d1c1d10525 0x732114c22905ee 0x269601e806b0b9a) (w 0x4ba0e5c24d0395 0x51c156420f841e 0x269e292884c828f 0x51e1768147064d)) (q (w 0x3b41a785bb0c45 0x16ee252878481db 0x1c7a311c23510b9 0x231a42ec6e105a6) (w 0x184a4d4c4a5045e 0xab424881250b7e 0x168c26841258556 0x26ae16786e48b7f))) (q (q (w 0xcf24d6c45510a1 0x6924d7c25d04be 0xa7c14b41f383e6 0x74c45949b184a6) (w 0xa840a18293052a 0x1a8c1c389009167 0x10a422984708d47 0x26d606983c69367)) (q (w 0x9b24dbc4f3086a 0x96c44149b99102 0x91417a82869107 0x8740d081f69377) (w 0x26fe0b68326937b 0xd2c19e49c185e6 0x27161f887789387 0xf1c1d583e70f01)))) (q (q (q (w 0x1de41f887830866 0x27261fa86c2938f 0x1e1a4e5c4f3078d 0x24624e3c4f7138e) (w 0x270a4e6c0e50896 0x9fc46d825904ae 0x6ec0e0836e91b7 0x271c27c877e9387)) (q (w 0x1dfc06c873e938f 0x27244e384f909f6 0x167c0ad49c78ef2 0x27262ea893c82b7) (w 0x9b249ec22f1279 0xe7c26a49cf90b6 0x274e21683c693a3 0x35c1e4802d022d))) (q (q (w 0x14a6294864e93ab 0x14a24ebc3ab0789 0x169c02d45278a4e 0x58c0b245298b36) (w 0xf5c1ed845d09e6 0x58404e80fc88bb 0xa6a0b0c3db07aa 0x169e12e851703a2)) (q (w 0x27660dd81c10eed 0x1c8a4edc0ad078d 0x17cc13649d993b2 0x130432745f384de) (w 0x14842a249dd8986 0x8ac461864f13bf 0x277e24f89de9187 0x163438580af04d9)))))) (q (q (q (q (q (w 0x1c2a4f0c5ad0b2a 0x2de137826b016e 0x2b44f1c413078d 0x8cc0bc832a93cb) (w 0x27a60bc864e93cf 0xc9419589c105e2 0x75e0eb826a9383 0x105430649eb850a)) (q (w 0x27b62a3854506fa 0x10544f7c5230a8d 0x154c4f5832493e3 0x154e122882b10a6) (w 0xd324f5c22303a9 0x27942a349f38706 0x106c18b49e584da 0x5dc19549f5882a))) (q (q (w 0x1484250854482ef 0x27e6058826c93ef 0xfe1aa83e7007d 0x16424fdc70b13f1) (w 0x55408b49fd8162 0xc3c2b949ff8236 0x22541354a018996 0x281640c889c9407)) (q (w 0x27ba459c5171165 0x143c50044198832 0x3dc28c85ec93df 0xdcc13289629403) (w 0x1c0a132c015001a 0x382503c721035e 0x1042504c015001a 0x9921dac3b5013e)))) (q (q (q (w 0x14444174265802e 0xdb4316833f0086 0x144410d83de905f 0x86e1ca83970732) (w 0x264e29b85111325 0x88e10f82230349 0x6c2148c2990521 0x147c47241b18de2)) (q (w 0x2fc05a86d08533 0x282e12e833e8de3 0x1c4c38b83e10e29 0x4540148118941b) (w 0x283e02a81188053 0x284612e81d1052d 0x284e22985370ae9 0xaac0cc82091061))) (q (q (w 0x15c2191c1790646 0x269a50ac399072e 0x33419e49a789fa 0x1cc250bc3c7078a) (w 0x1cca50cc7950462 0x227250dc7970462 0x136c2a44a1d894a 0x69c13f45498a96)) (q (w 0x10c02282968a97 0x1bd41698732943f 0xa5c0af82929443 0xecc07c83de9447) (w 0x50c0b2807e87bf 0xd46023835082cb 0x2896182825b0525 0x134e044808709a5))))) (q (q (q (q (w 0x9a613484dd04dd 0x152137c383074d 0x289e08a81170116 0x28a62148431002d) (w 0x9b413580bb1341 0x27fe4ff80fe9343 0x16522eac5d504d5 0xc9419582eb02f2)) (q (w 0xd163be83449457 0x217a496c72f1259 0x12bc4bf485f8a6a 0x21764cd885c92ff) (w 0x233a1efc51907bd 0x9840f946eb8dd6 0x232e28c88ca83e7 0x21ba2a1c4fd0a85))) (q (q (w 0x19ec482486f943e 0x266e1c889dc920b 0x230a4eec4ff13c9 0x14dc1a248c38472) (w 0x18ea4f2c5390a6a 0x10b42ac463b8756 0x14344dd4a2d9052 0x243e487817a9377)) (q (w 0x1642517c2a10529 0xc7a518c1b30356 0x288c14981a5043e 0x28d620d85489467) (w 0x23d205bc4ff016d 0x28de22a88f58766 0xabc13581ff0a89 0x19342da88531076)))) (q (q (q (w 0x7fe123864b0cae 0x73234fc34b0d3d 0x1c2a51cc58d0b92 0x8cc4a18a3b8176) (w 0xcac193826904d6 0x20ec44a826c947b 0x242251fc4ff102a 0x137c2a2490985fa)) (q (w 0x12e400b4a4189b2 0x147c2264a438962 0x1c5c11a87fc889b 0x6ec25c860e948b) (w 0x1d4c11a87008c1f 0x292611a8802948f 0x2292525c8331305 0x91445b4a05940a))) (q (q (w 0x154c32b48b788ce 0x169c0868292949b 0xa0a086c51703a2 0x20b2141c28b09c2) (w 0x914135428b90b6 0x29462bf8a14949f 0x294e3ee841d0361 0x80a50ac50f1429)) (q (w 0x1d92101c22d035e 0x27942bd4a558c16 0x236a52bc2e705d2 0x2541444a5981b2) (w 0x297628c885094b7 0x15da52fc7d90faa 0x182c3f44a61861a 0xe64292851f068a))))))) (q (q (q (q (q (q (w 0xda41b5839706c2 0x27f64fe860c94c7 0x11b2532c3310f61 0xe645304a678866) (w 0xa3c2444a61872e 0x1d943ec85770436 0x141428485070fd2 0xe541cb83990a06)) (q (w 0xe541cb8a648437 0xfa41f78a5e851f 0xa1252fc395072e 0x29961ca83991226) (w 0x245a484c24d1211 0x122248bc3950732 0x13a41ca8399038e 0x29ae0bc859894d3))) (q (q (w 0xa0a536c2e70649 0xe641eb80e51226 0x1f62489c395072e 0xe5c52e43df87be) (w 0xa3c3e04a5d872a 0x7040dd838c851f 0x232628c88c88f83 0x295a537c1af04d1)) (q (w 0x295e1cb83610732 0x1ec41f588510fa9 0x29c63ee8395072e 0x29ce129829f04fd) (w 0x209253ac27b0a35 0x6cc04b84a307fa 0x15142a389df0332 0xab4155889f04da)))) (q (q (q (w 0x17f42da88151076 0x75253bc9830bf6 0x28c430641d58342 0x29ee20c80b114f3) (w 0xa140e3850f0911 0x142453ec3950732 0x143c52b4a7f848a 0x192c41a8a7f14af)) (q (w 0x29fe28484fb0a36 0x1fa417a8a650f61 0x20d4122846114fe 0x142427d851b0c96) (w 0x20ac11a88b094ff 0x142427d851b0cae 0x14b450a4a818fc2 0x1f7454087e90afa))) (q (q (w 0xd1250ac7e514fe 0xda41b0824d058a 0x28543a587e506d6 0x285652b850914fa) (w 0x1ec63d8851114e1 0x1f543d8857d14cd 0x20d4325851b09f2 0x1f941c98397142a)) (q (w 0xf3c3ec47b18a12 0x15341438a650ac6 0x59c19485fb106a 0x13e43ea843308de) (w 0xe5c28d84db09ba 0x14243f082350726 0x244c3ec4a1585ea 0x11bc21987d507c6))))) (q (q (q (q (w 0xca40b38393072e 0x1f8411a86571056 0xbd450a864b106a 0x1f943d887e90f7a) (w 0x1ec6289857a8653 0x1ef61ca83970661 0x1ef43ec83e70f89 0xca43b28a5f0d9e)) (q (w 0x1b3e51d82688653 0x29a43f4850f14a1 0x167c32681db114a 0x6bc46085e9102a) (w 0x1df439784fb045e 0xb4415f82d50e96 0xca43c987e50fc2 0x1ef625285448653))) (q (q (w 0x142446b881711f5 0x28143f4860b0eca 0x13dc1cb8399035e 0x143c2bd47e58652) (w 0x140c28388ec91af 0x2282476c395072e 0xb64120874b1246 0x1294429872f05a6)) (q (w 0x23ec40e8657093a 0x1f8427b807d00e6 0x4fc489c3290a4a 0x1f400981fb025a) (w 0x4c405488ed06d6 0xda415480a300f6 0x4fe02a81108263 0x8c0cc82110009)))) (q (q (q (w 0xabc15689df04d6 0x1a6c12381ff10c2 0x14943f084f70f4a 0x214c32585b50652) (w 0x7fe326883b0cae 0x14142848a550fd1 0x1f92476c3970732 0x248e19487e1094a)) (q (w 0x104c21183c70fa9 0x285619484f71206 0x6c450a88d70fd1 0xe64093809f0152) (w 0x20ec15a82b3072e 0xd1447688fb0c9a 0xdac1b483610262 0x248c397409f8652))) (q (q (w 0xd1416182c70e96 0xdac1b483610262 0x2a404f812a8153 0x29b203dc36900f6) (w 0x147432b82b71056 0x1e4c252881d11f6 0xae4397897903ee 0x1f41b588ed0582)) (q (w 0x1ec3f0832909ee 0x1d9428383de80f7 0x18445e8913013f 0xe5c1b0872f05c6) (w 0x15043f0839500e6 0x1df4004832909ee 0xdac009807d03f6 0x142404f40618f26)))))) (q (q (q (q (q (w 0x81a04fc395072e 0x17c40e849d037e 0xd84120806105b2 0x27c00484f700e6) (w 0x14941b5807d03f6 0x4c12c807b0efa 0x129440e405f8652 0x149402f82cd0e5e)) (q (w 0x13dc12c807b0efa 0x27c00987e10652 0xff42518a7880bf 0x7fc44b881d04d6) (w 0x1a6c1c48525048e 0x195c42980930f4a 0xc2c326883b13be 0x13dc04f805f0e96))) (q (q (w 0x76a030c7e10652 0x18343278a31042a 0x1ee3d2869b0712 0x2a625184250a91) (w 0xcac0a5817100f6 0x1e4c20c82351306 0x1cbc16382bb0362 0x277c03083451246)) (q (w 0x193441585d71076 0x17c3a5830b0cae 0x13dc1b4836b06c2 0x27c04987e10652) (w 0x1fa4196857a80bf 0x281428180618436 0x1cbc252807b903a 0x13dc1cb8399059a)))) (q (q (q (w 0x27e1948a630fc2 0x1df433388531181 0x13dc25287e50a8a 0x1ea093c7e10652) (w 0xca427b83970732 0x140c282806080f7 0x9aa030c3970732 0x214c41d886114f6)) (q (w 0x18447d86570c9a 0x91c03d84a3093e 0xaec169877d0362 0xe241b4836b06c2) (w 0xca427b87a50d36 0x186093872f0fc2 0x1a6c1c4841913f9 0x1ee19484f70f4a))) (q (q (w 0x298c04f80610e95 0xfb43e240618652 0x141c3ec8a5d0faa 0x4c63d887e8813f) (w 0x20ac4c1898505ce 0xe6404f88fb0cae 0x1e4c19487e1072e 0xb1c529409f80c2)) (q (w 0x151c0b3841308e6 0x1934415883b0656 0x182c47d85850cae 0x1cbc04f834511da) (w 0xe5c1b08399024e 0x15041b4836b0726 0x8d41948a6309ee 0x27e3f080610f26))))) (q (q (q (q (w 0xb043be82ef0261 0x20ac397832505ce 0x23ec40e8657094a 0x298c27b83970732) (w 0x1843c982350652 0x49e04f874b0fc2 0x12940d882d90e5d 0x17f441d8a41134e)) (q (w 0x297417387d5064a 0x1fa43ec877d0af6 0x140c282850711da 0xe6404f874b024e) (w 0xda41b5839706c2 0x1843c982350652 0x10544f440618fc2 0x59c20984730fba))) (q (q (w 0xcac114854705f2 0x127c415883b064a 0x207432b864d0946 0x23b43f4858511f6) (w 0xe5c1b0834513ca 0xe241b4836b0726 0x13dc2a087a50d36 0xc84030832914c6)) (q (w 0x81a04fc7e1046a 0x7441c681fb005e 0x1cbc3e0847f122e 0x13dc40e849d094a) (w 0xc841208a6300be 0xaa403987e100fa 0x184194836b013e 0x141c1ea87d8805f)))) (q (q (q (w 0x13bc1ca8397005e 0xa3a017c06109d2 0xdac29f8a610b02 0x184194854106d2) (w 0x1e4a02fc02f0f26 0x18602f802f0572 0x1d2c49182bb0e5d 0xbc3c9805f00c2)) (q (w 0x1ec2128896805f 0xb4c15d81b10efa 0x212c0d981ab0e5e 0x9144ef882d04d6) (w 0x13dc1b4836b06c2 0x193441d865710a6 0xbc3b2850911f6 0x1ef202fc3290fc2))) (q (q (w 0x1df439780618a4a 0x20ec27b82b9059a 0x1d9428488fb0c9a 0x1d2c19487e1005e) (w 0x11e4221405f80be 0x22c452b87e880e7 0x17c3c982351306 0x142447d86571056)) (q (w 0x1f84194802f0eca 0x17e2518548805f 0x20c203dc4a31469 0xff4461407d832e) (w 0xab419281470a8e 0x27e2da882b1076 0xcaa017c02f0e21 0xc92093c1790472))))))))) (q (q (q (q (q (q (q (q (w 0xbbc193413185d2 0x10b421e81b083f7 0x10bc4c541ff8882 0x81e3f886fb087e) (w 0xcaa10dc4b70e65 0x90627084d91296 0xa3e1e38033135d 0x136405a89cf0c45)) (q (w 0x17540f042b389c2 0x9b215ac4e109b2 0x8bc15a432993b6 0x7442024361835e) (w 0xdae2b3826a86d3 0xf1a1c4c40909e9 0x23a21c6c3c50066 0x153a1c9c53904c2))) (q (q (w 0xbc03f4395935e 0xe5e017884880ff 0x21ba1ccc02f0c85 0xbc44243df805e) (w 0xc5601783148813 0x50a2a7c02f11ed 0xbc00b4143805e 0x159e0178932802f)) (q (w 0x522eac02f1169 0xbc0064015805e 0x190e01788b2801b 0x59222ec02f08b9) (w 0xbc1324165805e 0x1a6e0178a0884cb 0x290a388c02f1451 0x1364472402f805e)))) (q (q (q (w 0x12640d2472f89be 0x1d2e1e0847e8933 0x20543b2c83b13b9 0xf323bec4df09c2) (w 0xb7c37947938826 0xa423d2c7f10e62 0xf6a3d8c043008a 0x1ea21edc043008e)) (q (w 0x1e8a3dec1010a0a 0x69c23f47c18202 0xd2c06d83ca8f8b 0x1bb412e825f0c42) (w 0x5c31047d58ec2 0x1f7604e80e08fb3 0x11c404e814101c1 0x10cc31d8847071a))) (q (q (w 0x2762be84550756 0x5a0a0c25b1111 0xcfc27a89930a6a 0x275c1c687d5068e) (w 0xf5415986ed086a 0xeac42380f90a06 0x1f243e6876108aa 0x141c3e087bd0f8e)) (q (w 0x1e3c1fa83ef0a12 0xfd438642b387ea 0x21c2159c2b30fab 0x12d443e47e18992) (w 0x1f323f4c43d0fcb 0x5c19e483187e2 0xd2c1a38373002a 0x71600681c49093))))) (q (q (q (q (w 0x5400680170cb1 0x13d414789d690df 0x2012147c4330756 0x1cec0d782b5045e) (w 0x201c3e8804f05aa 0x5c31648858a0a 0x284c444c00d002a 0x1fa4411830d095e)) (q (w 0x141c28187eb11f2 0xc343b348b38b02 0x1424459809d1126 0x265c3fc48b38b02) (w 0x142428388b30ede 0x10c41e248b38b02 0x14dc3f8898b1092 0x22cc277852d0a6a))) (q (q (w 0x1f9621b87e49167 0x21c450984c91111 0x141c28188f9061a 0x29c09448718b02) (w 0x10ac1d889930822 0xc4418384c9127e 0x11544498571061a 0x140c16b87e510e2)) (q (w 0xa6a053c5810a12 0xe9403f80fb0906 0x22141f788b2916b 0x1f04159810104ce) (w 0x22ce1f787f2910b 0xe94279892b00fd 0x22f62188477078a 0xc4407e80a509e9)))) (q (q (q (w 0x211c2c08893061a 0x24ac1cb48d788aa 0xd1c1e288bd09e6 0x21c43f584570996) (w 0x224c2ba857311f2 0x141c2c085050a06 0x1d9c1d588d691cb 0x239418688f911af)) (q (w 0xfbc28481010a06 0x239615987c10f7a 0x21c4476c4310fd5 0xc3446b48718a0e) (w 0x239400588711126 0x221419081010a06 0xacc3e087bd0b02 0x21241e248718a12))) (q (q (w 0x235c1f787ea91af 0x21c429b853509de 0x23b2472c5070f7a 0xc8444488e50016) (w 0x141c44287c10566 0x1ef443885370a6a 0x23b642489d691cb 0x262247bc0150031)) (q (w 0x14dc29a810111da 0x23b63de88e510e2 0x10d4424869b0791 0x22d423a469b8862) (w 0x11542bb84cb072e 0x2f43b3892b0b02 0x2394476800b0d36 0x141408082670a06)))))) (q (q (q (q (q (w 0x22143e082b30642 0x14d427784f10a12 0x11d63de88710a6e 0xe943b3800b08e5) (w 0x24fc03f83970ca2 0xc34188830f0d12 0x14d429b84750ade 0x1ef42c0850910e2)) (q (w 0x22143e082b30642 0x11d629a87e08567 0x3400a833f10a1 0x15c234dc4310e22) (w 0x1a6c29a87bd8992 0xace15987d48f83 0x13d23f0c25f1415 0x7fc10348718766))) (q (q (w 0x96c14d41ff8772 0x10f443742078626 0x221629a84f490df 0x212245ac4c90911) (w 0xa3c4eb852f0a62 0xe0c23f428f8866 0x23c46383a7093a 0x23e26f84d90736)) (q (w 0x762107c48d041d 0x27420ecc32511c6 0x16fc2a248e3846a 0x239622d857a8b7f) (w 0x1fa191c16d0645 0xa4c14a81d301e6 0x46a476ca1f0a9e 0x10640bd405380a6)))) (q (q (q (w 0x128c2d8864f0b8a 0x15144ef82150296 0x17fc33181db1306 0x17a42ce804d0b3e) (w 0x136413582b50482 0x8d415984df09c2 0x16c62308588856b 0x13bc14a856f07b1)) (q (w 0x10bc424491389e2 0x5cc31c872e922f 0x1cbe209883e8c73 0x20fe178822b0649) (w 0x113a491c0150c8d 0x11642b84933891a 0x5f403f494b8a6e 0x32419f417d8312))) (q (q (w 0xd2c0e0847e932f 0x14dc22c857a939f 0x2796265848893a3 0x2122486c5351219) (w 0x27f61e483c70806 0x1fca43fc0f310fd 0xa3e1478a09918a 0x1fca505c5050c39)) (q (w 0x140c1474a1587da 0x141c3fd86b7119e 0x22ba147c5051002 0x28a63f088af8696) (w 0xeac50084850536 0x140c3e88a1501ee 0xacc36d85070ff6 0x200251dc8cf0a0a))))) (q (q (q (q (w 0x1df2505c5051416 0x151c1de87f30756 0x17f440a883b04da 0x136414788071306) (w 0x141c3fd84df09c2 0x118438e85050f3e 0x28ec17385051416 0x2002147c505100a)) (q (w 0x1bac14b4a3b8c3a 0x140c50080c90fc2 0x141c3fd88cf01ee 0x17ac40346eb8a0a) (w 0xc841b0873b05aa 0x1bac3f981190092 0x1fec07b8029022a 0x1b6c46782a10a0e))) (q (q (w 0xa3c40285050566 0xa3e282871d0a0a 0xf1c1c6810f0dd5 0x140c1d583d908d6) (w 0x141c3fd88cf01ee 0x282c3e88a150a0a 0x141415986db051e 0x5f40e9886c821f)) (q (w 0x23f4368428f8542 0x191c3f089a286c3 0x1a6c258847e88d7 0x11ac1c6834b0852) (w 0x69c0d782e70d7a 0x1b1c36682b51306 0x3e442884610ce6 0x1b04281845507b2)))) (q (q (q (w 0x1b643be85fd0a12 0x99c08787a3013a 0xacc28386d30756 0xa9c36886cb0dae) (w 0x27615986c504ce 0x27604e82b312e1 0x15bc4fe85a7132d 0x1f8427a85350ad6)) (q (w 0x22bc07b8a0107b2 0xfc43b0446b8756 0x15be3b585090ad7 0x1424281810f08d6) (w 0xfc43e3469b813a 0x1a6c436c7ed0dd7 0x1e3a34dc8ef101e 0x59c120499787e2))) (q (q (w 0x1fdc50d81af1366 0x12dc257821b1112 0x15f441185070fca 0x86e34d810f0a5a) (w 0x1fac28383ed0f91 0x86e283821b0483 0x21cc21b800d0acd 0xf5c1d880470732)) (q (w 0xec622a857d108e 0x21cc2158437127d 0xec402180f70732 0x11542b884c90996) (w 0x140c296857d0436 0x1a6c04e810f0a12 0xd2c1ca862c8437 0x12c402281d108fe))))))) (q (q (q (q (q (q (w 0x12e423f4395916a 0x20ba1d8c8491112 0x22bc27a825d04be 0xe541d88453075a) (w 0x14d429b83b0872b 0x69c0d78733072a 0xd443e487f7056a 0x23e4230810f0a06)) (q (w 0x141c3d787d70d4a 0x141c3fc85070482 0x1f1c15a87ee8483 0x1fc43e987ab0d42) (w 0x8d44bb8982872b 0x167c2ff83ed0f9a 0x9ac1ca85e90b3a 0xe56270850309b2))) (q (q (w 0x127406789f308fd 0xe6c04788c70226 0x137c26c818708de 0x127447f80e28763) (w 0xe6c04788c70226 0xec426f84d908de 0x132c18c857a811f 0x260c397808e81c7)) (q (w 0x13643f887ef046a 0x1f3a047c26709be 0x9b41de83ed0a8e 0x13642fe88151076) (w 0x20821d8c4df09c2 0xb9c04783b11306 0x69c07183990af2 0x13cc2778047072a)))) (q (q (q (w 0x3dc235884707ae 0x90451b845508c2 0x1db2047c503021e 0x1a1c2308761056a) (w 0x38e28487630eba 0x4a400b87110821 0x13d42bd89b70992 0x14dc00b42b58726)) (q (w 0xb9c4c143938a6a 0x183c1c982b50eda 0x1df407a86450bfa 0x11541d58859115e) (w 0x281c281810f146e 0x1d9a071c50901c6 0x1dbc3b080e307da 0x86c34d8241011e))) (q (q (w 0x1e52047c509013a 0x3d63c780e387da 0x115407b88470756 0x1a6c04787970eb6) (w 0x43c2848507013a 0x3400b8922811f 0x280401487e0813b 0x23bc436421b81ee)) (q (w 0x3dc517828f0436 0xc3415087b1101e 0x1e8c047810f0a06 0x29a10dc5090ade) (w 0x23c10d810f0a5a 0xe5c3288988814f 0x15dc27884cb1256 0x1b4c04e84551126))))) (q (q (q (q (w 0x9062c08475061a 0x27bc2ba84571179 0x284c23a88d31092 0xad60c68581061a) (w 0x288425288451095 0x1fdc15a87eb0cd6 0x138426c87f91112 0x284c120847509be)) (q (w 0x86c05385810a06 0xc3415985050a0e 0x224a15ac08f021e 0xa8415a80f71226) (w 0x140c1868a130482 0x160428385050566 0x906047810f0436 0x2c3b389b30f81))) (q (q (w 0x1dbc22a818d1116 0xacc28188f90d82 0x86c2c083210a12 0x904053808f021e) (w 0x23e04b83228017 0x29e00582b30d75 0x86e00585070e29 0x140c23583eb0e25)) (q (w 0x2c38b800b021e 0xcfa053c0a70436 0x86e07b8a0113aa 0x2c28480a70e05) (w 0x9061f8870c814f 0x1c341d583ed0e25 0x1c5407b8455108e 0x43c28382b30d76)))) (q (q (q (w 0x2c38180a70016 0x37c4b1400b8a12 0x37444740a7819a 0x227c42d896e821f) (w 0x33c32d42b3835e 0xac02a40c5818a 0x33e03781570222 0x312088c5171421)) (q (w 0x6cc04740c581a6 0x227c42182ad064a 0x91c29582ef03f6 0x1f4c3d586a10efe) (w 0x1ccc4a08722856b 0xad615a87128647 0xe563fc89410f0d 0xbbc0fd846311d5))) (q (q (w 0x1bd44a086e4872f 0xec6367826a8733 0xec21ebc2f9137d 0x5c42ca43b19462) (w 0x8cc4a1446b82d2 0x13864b7878289b3 0x159e09982c30b26 0x113622683eb0fd5)) (q (w 0x240a2b7c0cf04fd 0x18b620e857989ee 0xcaa322c3eb0de5 0x138439a4651845a) (w 0x1662270c2db058a 0x1944309816902e2 0x1a6e27b841913ee 0x1b3e06380d50c7d)))))) (q (q (q (q (q (w 0x243c17780870649 0x91c0fd895d028e 0x21448747118a56 0x8a417c81e10e5f) (w 0x8b433c81af0ca2 0x27dc4f486508efb 0xc9c119890e8f63 0x2341cc47c1864a)) (q (w 0xb74162808d90c6 0x118e23183268733 0x1f960e181bd0cb1 0xc92330c3410cc1) (w 0x20ac15681fb011e 0x14ac32586570b6a 0x23e011824705de 0x208e27b84fb0ea9))) (q (q (w 0x1f8627987e11195 0x18ca417c2330b29 0x6bc32881d902ce 0x5cc37d41d9845a) (w 0x192c2a688eb064e 0xec2319c6571056 0x28f44a181b313f6 0xa643f187bb0d62)) (q (w 0x5cc193832b0466 0x21b6163873290b3 0x20ac32585b50569 0xc8a15ac65710a6) (w 0xf7a439c89105be 0x22e08b81150116 0x1bd2444c51901ee 0x1942316c7f90c5a)))) (q (q (q (w 0xcaa445c6671056 0x8a4235832709b2 0xec412589f889b3 0x76226cc4d90763) (w 0x1ce20ecc5d71056 0xb1c398488f858e 0xfac4818413111a 0x146407b81d9111e)) (q (w 0x193441d865704b6 0x1ec4436488f89f6 0xf5c114841506fa 0x1ebc3fc889d1206) (w 0x20ac44787d70d4a 0x13ec326883b0cae 0x104c446486d8596 0xfac481874d111f))) (q (q (w 0x1d3c16588230eaa 0x21b6326883b10da 0x1bec379888f1205 0x76436f82c907d6) (w 0x1bd428b84fb01ee 0x195c12d886d0dc2 0x7661f2864d1076 0x146a436c4fb0a35)) (q (w 0x76443182cb1046 0x1a843d584d883b3 0x223e429882b0fa6 0x145c12d83ab04e5) (w 0x1a943d784d89127 0xfac44788930fae 0x223e429882b09f6 0x223c449c3f10e8d))))) (q (q (q (q (w 0x20ac42c48bd8cae 0x193441d865710a6 0x216414c875490b3 0x2166326883b1046) (w 0x22f2465c4fb09b1 0x224a45ec85907ca 0x76445e886d90da 0x22f616186f483b3)) (q (w 0x22f23d8c7b10e61 0x96c14f888907ca 0xf94099862c917b 0xb14326883b117a) (w 0x22f612d829f1112 0xf94316888b0e65 0xb0c160886302e6 0xa7c1628889117a))) (q (q (w 0xad20ecc25b03b2 0xfac15ac74d09f6 0x23c44f462d83b2 0x1bbc27d808f9086) (w 0x1b8437286e90cee 0x18b2377c65710a6 0x1e84047462d9122 0xfc43bc86970f86)) (q (w 0x222e411865710a6 0x222c39f899f0ea9 0xad41d583d90896 0x146407b862d07d6) (w 0x18b6325854d03b2 0x222e39f89410e9d 0xacc45ec3e50f01 0x222c27d881110e6)))) (q (q (q (w 0x764325854d0c5a 0x240c1cb88bc8567 0x222c27d82b3072a 0x15340ec86ef0c5a) (w 0x20ec32b882b0c96 0xec42ca42b38c9a 0x1dec34587750e7e 0x8a41778233138e)) (q (w 0x5cc4b9832b07ae 0x214c41581d90566 0x194419142b38cae 0xb7404682db02e6) (w 0x1134177877e8647 0x287c0de8660872f 0xf1c01a84eb075e 0x104c1cb83cd04fe))) (q (q (w 0x193441d83eb1206 0x15341ca84f704a6 0xa7c44483230c96 0x153441582b304a6) (w 0xace0ec864b0cae 0x25043e4432390da 0xbbc4b985fb0a9a 0xfc41cc851b138e)) (q (w 0xe542f8851a872b 0xc8c129829f1112 0x7660ec82b307e2 0x23e32b8853011d) (w 0x1c520ecc1d90481 0x16844b942b387ca 0xe561f586ea8647 0xe5e27c84fb0e99)))))))) (q (q (q (q (q (q (q (w 0x4321ccc6570a35 0x20ac4b9444d85ce 0x9b22d0c6570dde 0x2264295873f09b6) (w 0x17f42a688150ac6 0x168443189730bf6 0xf642258273089a 0x17b41d587e1067e)) (q (w 0xe5406980d70192 0x764056851901ee 0x1bd22f8c811089b 0x18b606983e5111e) (w 0x18b4439c3e50e9d 0x11340ec86570be2 0x232c04645f190da 0x1dec345877501a6))) (q (q (w 0x222c27d88431022 0x195c2a6882b10a6 0x11340ec80ad0c96 0xbbc191462d8be2) (w 0x13ec4e3808d1116 0x18b4408851b01a6 0x2360ec844d0be2 0xf5c1be84150f61)) (q (w 0x227448182c70452 0x1a843d587d30fe2 0x195c415882307d6 0x2164322864d1076) (w 0xb9c23186328647 0x1bec3158903021a 0xc8c06980d70192 0x193442c882b1076)))) (q (q (q (w 0x146c12d88230cae 0x34c15a43239046 0x146c42c83eb0dde 0x76404688230646) (w 0x1174088833e811b 0x204415ac51701ee 0xa7c06380d501b2 0xaca046c1d9011a)) (q (w 0x251438282730756 0x1b74313817304ba 0x1c4c06980d70192 0x145c0ec80ad07d6) (w 0xc8e046870109f6 0x43451f82e711a9 0x189c0b9841d04ba 0x34c06b80c90dba))) (q (q (w 0xc8c38d83eb0e26 0x2340ec80ad0e02 0x36415a8a0c8647 0xc8c14f80c701aa) (w 0x9a2046c1d9011a 0x7660d7867910b6 0xad6415885309b1 0xcfa046c08d132d)) (q (w 0x117408880c701aa 0x94c28b80f71112 0x1df439a4323853e 0x1c44165878287af) (w 0x20ac42988cb0dee 0x40432586570b6a 0x1c5c35487b30fb6 0xb1c1eb444d8f32))))) (q (q (q (q (w 0x232c37b87110f06 0x16d441588530bae 0x1f6c080864b0cae 0x146c38b86a90f66) (w 0x2343cc875109f6 0xc8e191881087af 0x70c32c80ef10a9 0x1374156811d037a)) (q (w 0x9ec29582ef0a36 0x17ec2ff87830b6a 0x9fc38b84e1058a 0x117614f825301b2) (w 0xd439a81b90cb1 0xf1c1e6869b075e 0x240c37b8413084a 0x20ac41d85670452))) (q (q (w 0x1ecc3ed86570c9a 0x13dc06c827f0d52 0x11743ff84f70a36 0xf5c129829f0646) (w 0x23604687170f32 0x237a0dcc6671205 0x10408b432381a6 0x1176077862887af)) (q (w 0x118e124824b0b15 0x16b2046c08d1475 0xbbc3ac44d993ea 0x70c4ca44e185ea) (w 0x17c6044890e8acf 0x19e2313c9370cf1 0x21241e5462d9056 0x191642089028c67)))) (q (q (q (w 0x20b2377c16d14d5 0x13f43224711817e 0x1ec6216886e8c8b 0xa1a0dcc5530371) (w 0x1a3612184f30d1a 0x1a32316c62d0cad 0xa2c19344ed89da 0x154c33888ea8d1b)) (q (w 0x98c41c484185ea 0x266c29385609073 0x215615a83988a4f 0x1d743b186e309f6) (w 0xb242d048598d0e 0x168617a86df10c6 0x9b407280ad144d 0x17f441a88151376))) (q (q (w 0x16840b983270bf6 0xbd413382a50c4e 0x2344488859048a 0x16861ca83ab115e) (w 0x1682313c9cd0ac5 0x1f3a2d0c24109f6 0x104c0dc885987e2 0x218a0dcc2f5078e)) (q (w 0xbd40dc80d3149a 0x21be133882290db 0x6e40b980ad0d19 0x15ac43782f510da) (w 0xe542d082410756 0xf943b441b9811a 0xbd4526851a8b43 0x6e427d808d0b42)))))) (q (q (q (q (q (w 0x1fe20dcc1b90566 0x95c1b745a187ca 0x14541ed84f504b2 0xf2421688490a5e) (w 0xfc43a380d9078e 0xe540dc83ab115e 0x240c52483248d1b 0x195c326882b1076)) (q (w 0xf1c209851b05ea 0x15ac44980d90756 0x21b427b885890db 0x1a341ca81b9011a) (w 0xf9439941b98482 0x6e60dc880c8d1b 0x254a139c26104e5 0x9fa436c7bb0a3e))) (q (q (w 0x6e44cb45678ace 0x222e23e83c88373 0x223e331827b11f5 0x1fb21b5c4ff06d5) (w 0x22660dc87ed91de 0x1dac22684fb08cd 0x4ba226c1b9011a 0x16742ff89830452)) (q (w 0xfe430684270762 0x240c2b0848d06fa 0x154c3338671113a 0x1ffc28f84ff1082) (w 0x1aa43d987db089a 0x1c5c046876b05ea 0x22641dc81b90f32 0x1136316851a825f)))) (q (q (q (w 0x2343b582f50f32 0x18b60dc87990e2e 0xf3c3fa83ab1231 0xa1c2b1844b01ca) (w 0x19e42fd88350a9a 0xbd431684db09ba 0x226438b808d0ed6 0x1cd2316c1b90f32)) (q (w 0x4bc3a8862d05b6 0x20ac458412f8372 0x1ff411a88fb0cae 0x12943fe462d8e2e) (w 0x4bc31687fe8ce3 0x2340dc876b0f32 0xe441c78564811b 0x6e61d689d2825f))) (q (q (w 0x159612c80c704fd 0x19b441d89e31205 0xec4417462d89ee 0x19b641588530656) (w 0x1a04043820b00f9 0x18a203ec325064e 0x28ea105c0c701aa 0x25403e482f811a)) (q (w 0x18ca03ec0230d2a 0x18ce277853d0a76 0x9aa1b0c3f306c1 0x6bc25548418e16) (w 0x14a600e85288957 0xf6244cc5170535 0x23f207cc3b301f2 0x22f62ad8321105e))))) (q (q (q (q (w 0x151a469c4a50df1 0x13f442648d5882e 0x147c15a8667109b 0xa4c0ad85e891bf) (w 0x7640d782e704d2 0x5343e0415b845a 0x1f20ecc229064e 0x9c44b347c18292)) (q (w 0x94482427192aa 0xc9413483bf0456 0x5a42fe88530c36 0x92c333866302e2) (w 0x191451f84e50492 0x2fc211866b109a 0x243a012c51f09fa 0xc9c261814d0472))) (q (q (w 0x20ac2b088eb064a 0x147c32e86670a9a 0x130e4c68956877f 0x243a272c16b1321) (w 0x154c273414d829a 0x343ec44e7848a 0x12d4496461b802a 0x12e4258893a8c8b)) (q (w 0x19ae28c88be8cbb 0x1cba3ecca750cdd 0x40db472f8072 0x7342e485c7062e) (w 0x1cbc0ef81e1131a 0xcac48189df082e 0x13f450e884d046a 0xbdc17a851f0a86)))) (q (q (q (w 0x20ec192846105f2 0x1934138882b0bae 0x22f411a88fb0cae 0x61f785b70a3e) (w 0x3dc0dbc3e30fed 0x95414f8517052a 0xbbc17a87850eda 0x13f440d45c785ce)) (q (w 0x20ac0ec8562917f 0x146c32586570a9a 0x118445f884d03b3 0x1ab428f84fd117a) (w 0x1b5c38c85c70fbe 0x6000875307de 0x42e3c3ed0f9d 0xcd401f87a08003))) (q (q (w 0x17242e683170c0e 0x77c01e85f10986 0x2134481872f082e 0x175c41d86090656) (w 0x9c424f84a31056 0x281432b864d0caa 0x140445e846111f6 0xbe417b82f50a3e)) (q (w 0x1b7201fc3ef046a 0x20ec37f884d058e 0x146c40e864d094a 0xbbc38285010a3e) (w 0x9ec185403f807e 0x2562138c9830bfe 0xc9419388c30fb2 0x240c2a184170c06))))))) (q (q (q (q (q (q (w 0xefa20bc51f0a02 0x1c3c012841707de 0xfc138867b0e12 0x1cda012c8bd08c2) (w 0x20ac2eb877d058e 0x1f7c356851b0cae 0x237c45e84610df2 0x1edc38c85010d5a)) (q (w 0xfbc00080250fbe 0x401282ef0f0a 0x22f423081d8807f 0x1c6435688df0a3e) (w 0x140401287b70fbe 0x171c1f7803f0002 0x8c445d8a1c8003 0xfe28b8292804b))) (q (q (w 0xc9c41687c1149d 0x20d441588531376 0x13420ecc64b0cae 0x5c41954271893a) (w 0x1fa20bc239077f 0x14207dc04301f6 0x71c261802107da 0x1d3c07b85190536)) (q (w 0x1c0428d86570bae 0xb141f1825b09f2 0xbd44a185cb0b4a 0xb143a4868305ee) (w 0x20ac1df82e712e2 0xb14523851b0cae 0x1e022a1c4f90002 0x94c14f88c907c6)))) (q (q (q (w 0x1cfc17782e70d86 0xe8a2a1c2ef0a86 0xde626884d506f2 0xad40d782c90e4d) (w 0x6d416486fe8b9b 0xbe417b85cd120a 0x9b4125824904d2 0x77a2e6c0bf10a6)) (q (w 0xe401e867b046a 0x181c20b85cc8c0f 0x175c13684e312aa 0x195c2a6882b10a6) (w 0x13e400086690c96 0x1c122e6c543017e 0x1dec3ba868b10aa 0x13e417785430b9a))) (q (q (w 0xfb417a87608a87 0xb2c37045438a86 0x17362a18001058a 0x2cc3e0c24b04d9) (w 0x18141ac84ac8167 0x7340d985c90b1a 0x26340ef81e10982 0x17c439784d509ae)) (q (w 0x8d44b3832b0efa 0x12b616586dc86b3 0x2cc2a0846106b2 0xbe417b82f50b9a) (w 0x194c30888531056 0x146c32b85d70c0e 0x13e445e80010a86 0x173625a809c86b3))))) (q (q (q (q (w 0x1cfc3be82df0e45 0x195c16e882b0bae 0x1a2c33486e50e0a 0x22f423083590ef6) (w 0xd662a182ef0002 0x8c42a1c6030649 0x2152302c3b9072e 0x1c7c39687270cfe)) (q (w 0xb241cb86050dfe 0x19a2302c3b9058a 0x2334c5ff04f6 0x12b2302c3590c0a) (w 0x195c4158325046a 0x41ac84f90a36 0x8740ea44ad8c0a 0x87628788b483ab))) (q (q (w 0x5023bec50f1219 0x144c10341418a26 0x1f66288894a840f 0x1ec2426c51113a1) (w 0x11841b047b18866 0x3e628c80f886c3 0x1a02185c00b0615 0x2c34a46818016)) (q (w 0x43612e810c8d2b 0x23b2059c5010165 0x2c2f748558a2e 0x86e1d5821a8bdf) (w 0x14a2067c15f019d 0xe2c2f845298106 0x17c627b8a048717 0x154a40ec4f71039)))) (q (q (q (w 0x97451945538016 0x15be0af856e916b 0x14a2097c12f0a4d 0x13ec45b40398072) (w 0x14a627f85528a4f 0xc9c19280870299 0xb6c4838a46810f 0x8d411887050dfe)) (q (w 0x150c27c80011102 0x536302835909f2 0x8d452382dd0db9 0x5341ac8001064a) (w 0x158c2f281468a87 0x243c043852b048e 0x8ac387867b0e0a 0xc9419389830472))) (q (q (w 0x22f423083590a86 0x53633484ad029a 0x1d1a115c38b09a9 0x20ac192423987da) (w 0xd6611a88a50cae 0x135a256c64b0a35 0x31c31045438716 0x536282814c8aa7)) (q (w 0x1796006801712c5 0x532302c3510911 0x14ac4b6414d87de 0x3dc36c46698eea) (w 0x13ac1ef48b78ff2 0x70c13f43df8156 0xdf409248bb81aa 0x37c0668646824b)))))) (q (q (q (q (q (w 0x32c06d8646917b 0x216e42d83b0917f 0x62029c0d700a5 0x14f446b48df81ae) (w 0x5a476c4ef0a76 0xf3406b83410c1e 0xcf2477c3ad1092 0x35c1e64035806a)) (q (w 0x8ce11983be91fb 0xcf247ec34b11f9 0x23fe1e2838d0196 0x131a482c38d142d) (w 0x153441a852b0c4e 0x23fe47f83c68c4f 0x2dc51880af0be5 0x5bc05a8944920f))) (q (q (w 0x241e27f8906921b 0x13d2489c53d1091 0x95c32c49238a7a 0x250629d84f4926f) (w 0x128625484a10c25 0xfe41074945882a 0x83e44e890306fa 0x13bc297853111ad)) (q (w 0x1f1c0a687cc87f3 0x13b622584ec91af 0x23224a5c2490b19 0x191a4abc253053e) (w 0x196a4acc00f000e 0x6b42fb497781de 0x9a20d6c5910e16 0x1b5a4c8c0c1036a)))) (q (q (q (w 0x14140004995829a 0x235e1f688d68003 0x79e12881e71135 0x9464aa851f0fc5) (w 0x17a46ac52311a9 0x13f446a405f883e 0x8c41168718883f 0x2556254854891ab)) (q (w 0x18624cdc4971379 0x1a9432745a98b52 0x13c37646198f5e 0x267e2c485748d4b) (w 0x14dc006839311ed 0x1f5c30c48f78a6a 0x268e20f88248c33 0x26ce0ae840b08b5))) (q (q (w 0x17961b980150bc9 0xa4a4dbc2e90edd 0x55c18e49bb8626 0x914123875882af) (w 0xc76112831c939b 0x258a4e8c31b08b5 0xbc23f49d3837a 0xc9c41b869493ab)) (q (w 0x9b405781ac8d2b 0xdde1bb8426835b 0x27b20d6c70b0359 0x25ca41bc60d0a46) (w 0x278e17488e7107a 0xf1a2c7c25f0b1d 0xc9248bc3c9122e 0x2da113c2f1044e))))) (w 0x110a05bc1ad036a 0x40c14541ad8132 0x17ba081c695064e 0x40e08181050212))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138546988621889),(2,2150098839976533167854894152990724),(5,974901),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,89070240825456),(16,1333091880732508165),(18,38388006981262587229356077),(19,126033652970105136648265733),(20,828750302635278469),(23,130306759041187),(26,887299847174111366),(28,23576857594766550171230217),(31,855785096552530086),(40,9740205143287027277828),(41,7859141725702904225925),(42,9664798852),(47,1711436585461522509),(48,14020088509751938736173),(53,14942214005766452543494),(57,8377635458736473924675754950803490),(61,1711436585461620813),(62,29233489522750069109102477161628479718023365828614),(63,95668115996806),(67,53171067177950769392573696896862978054),(69,74355727132375417971982484),(70,9371954901324368175222),(71,62642445454615232716058976362892271622),(78,1053962173263577112),(79,2654594350951701176029216106092098771275607269055727550470),(81,119859250946199),(83,619044376439724661944037318790),(84,1711436585461456925),(89,169330495365139),(91,8052879221497124757405374431305734),(92,1387155418031472665),(94,1053962173800874068),(98,729669461565677652),(103,7047484989208865742996),(113,116561118044224),(115,17247936584),(118,237713202851810119553489494034),(122,14228652096),(124,122060220588179),(125,968374536876777616),(126,819742003801809042),(127,963870386419851410),(129,4279937393164946939929),(134,855784545454334101),(135,1139528917520392349),(136,101167352012950),(146,28683330126454646216349121162268064532652305383442),(147,1441214009675620369),(151,4259615215970149929737662445656066197924478982),(152,1441187618846335024),(159,55616491349509745386061956),(160,1148520721666203798),(161,869299743725060230),(163,96725650673923516201844767),(166,69826572361793),(171,7084410014100092207265),(173,4989928379747691525254827894710292),(176,74356870952116174965637269),(178,532372554352735999789439778950),(187,1441205211434975257),(190,869290396399902854),(194,14362542165),(212,10920720216006859235363),(214,1022575349041176426088159682579),(216,1053962173263609884),(219,14362214485),(220,139102919499924),(226,70730204146705235658973346),(229,11437512782895236112425),(230,1324087980348203042),(234,12215214247),(235,93091567993669818398351399),(236,513166913204819847338751319664803560464390),(242,106179065807071620372715647736749119029252),(243,11585127269531094720547),(249,1058448727910678691),(253,1441221704109482016),(255,1053963823134769180),(257,90673421260580225223573545),(259,1148520721598955670),(261,9371761230047717007486),(263,7707630123940825259736229728501809),(269,64987621946024666032447634),(270,140203504746662),(273,860285397108031651),(275,1441187618577834029),(276,1441221704109383721),(277,500914421684364635552825812526881172553734),(281,1441187617638162449),(284,12080291892),(285,1825580282690812405835944039596036),(288,794664),(296,1720513604644421711),(306,619044377214654560521313239220),(308,169328347742228),(311,14027366544),(312,1657454962584436784),(313,1139545959749345443),(317,3449209),(321,1396149973036613654),(327,7121267459704650645638),(328,855785096552431766),(332,14020097521899197440029),(345,14362091560),(346,71947041425103900986016088329340297222),(381,14794766178158820032578),(385,2555776747748960717202868393869318),(389,25233956917),(394,1148522920890466438),(395,14499618272979467206722),(398,8818408463377465000094),(401,1139527817807241369),(404,93095405637101055790981170),(407,1067472971340554304),(408,999917328065290393),(414,887298196832829572),(415,109412279795844),(416,950348591616016516),(418,1053962173263855674),(422,116561924366468),(423,12913153249393756520478),(424,1753287),(428,4685995474405770641449),(431,14942340130748496445506),(432,14228324449),(433,923326993851793540),(436,8670793971243444109475),(437,4686035995256739479588),(438,986377388634980484),(439,1058434982672908420),(441,128657491853447),(443,2150173130585465956271489454456860),(444,911225422852347120575190532112),(448,126941195970631135958433804),(452,1108008118578200754),(453,237708969987889299084955287558),(454,120960574963845),(457,140204578537635),(458,1736801),(459,14228553845),(460,28991996020),(465,12396644407632368042000),(467,14027423888),(472,983017482760644156532189274118),(474,9224371956933029175443),(475,981902380739747986),(479,1441187618107924497),(491,828746454143238279),(493,135254360342663),(494,563017031550402652),(495,3732416506929425325266455986593936),(508,139105067040981),(513,9445881518899032973502),(514,8670771450496058425507),(516,1148524020670529670),(523,1441214007527841809),(524,1711436585662898205),(527,208915598630997),(531,2150173130585465956269840052797468),(545,124826092412252981700476978),(548,11363716797201985675305),(550,4353954054690518179881),(551,1648386740300103726),(557,1008928926708973726),(558,76773541783527192697798782),(559,1144036915530088606),(561,1703885830812074789711195846787076),(563,25233883191),(565,119686534126683053747314694),(570,1153061708111552695),(572,222108463161378),(588,9261323968782303264931),(592,123315045777652445849600045),(597,18611402986106112290205841887171256357),(598,27649818740),(609,89471357580218671389024264),(610,20737589303),(611,1396185707433091094),(614,139654017663150),(617,13577312605488510410769),(620,20771337609745775615846075549136060422),(624,837769594772398143),(626,119686534126683053747281926),(627,20273120547284908781240661789001556009),(630,93699683926294667008131127),(645,1657456062096048176),(659,3691421732),(660,130870831952070099880812585),(673,500914421643799816345522471678986669981702),(676,208915598770268),(677,828761849185075237),(678,3383679),(679,1148522920622030982),(681,6678451021945131532360),(690,828761848245592211),(691,6789217068524137234472),(693,12214607926),(695,57732997103667067967709332),(699,1153061708313116862),(700,208915733127260),(707,141304291393633),(709,1703885825068828578298268649308164),(710,14499438098204019703812),(711,9076766462650938220691),(712,14647012050793696116740),(713,1008905828776116252),(714,14610172612439680614406),(715,15089733908562725355524),(716,15089787958356128956422),(717,14351918195407746891782),(718,3449141),(719,3481897),(720,138552827412577),(721,3121521),(722,3252489),(723,104465886896278),(724,2760973),(725,224307486416930),(726,14462598659850004201478),(727,218260172464162),(728,141304157175905),(729,126035018231867610875183154),(730,3383611),(731,696360),(732,3252501),(733,837738257482989613),(734,137453047832754),(735,37783433390990833404969008),(739,16912449621),(741,3252519),(742,9335119983066211352600),(743,3350823),(744,2548009),(745,3449129),(746,869292046472691846),(747,3547433),(750,3416365),(751,3481901),(752,3547437),(754,9224480051020600803506),(755,837765198806908986),(757,779191460716609589),(758,1108003720128938134),(760,8523849836),(761,983017482760644156532189200390),(762,3416379),(763,1387177408264028196),(764,89070240825423),(769,21542912116),(770,135255903879334),(771,162735304744967),(772,3514697),(773,1148548761762881719),(774,14610298737421724516418),(775,117111747092643),(776,3481969),(777,15053020595190753755202),(778,1139532766214004890),(780,529870376669163829950157144080),(781,128657491853384),(782,17046683745),(784,89070240825416),(785,11806425149668885504025),(786,774708206148550700),(787,1022603459960732926370852069431),(788,1144003375592931454),(789,729668911339962396),(790,14131165342640800522365),(791,115457101795695841518247991),(793,1130524467044769940),(796,4612222000113721409565),(797,1139534415213011092),(798,810737003167514676),(799,864780198695960640),(801,7121267469050499432582),(802,9335119983066211516460),(803,729666712316706840),(804,1134996176338190460),(807,2150158270771006118235229424582662),(808,1441187617906696224),(812,1008895386771816544),(813,954852191243370580),(814,1067472970535247924),(815,7464558159130790783854954009985072),(816,66498779121444518171295876),(820,124828453883730841331204163),(821,7932928714643804045465),(822,4828269239461442984474525854400767496464605190),(824,1008875043323379757),(828,1441187619047579689),(832,1396149973036736550),(838,117659287691308),(845,4237577169921246848400250581401117624841248774),(847,990909028023566469),(849,138003005153428),(850,702584083737419785),(868,980563363679093062854729285661),(871,7084364964907732607040),(885,14227873876),(887,123616244075262640916799494),(888,954846687443263509),(901,14647012061241271173124),(904,11363716813694794375197),(916,986391134744920196),(919,237708063293524588113074257929),(930,1148520721598988442),(933,1062971022390223012),(943,1245281),(946,1032535087911376275762003222578),(955,837758600931737658),(958,140754603040958),(966,15033630816),(969,117111142907997),(977,1835160),(978,954831296360972316),(979,1753240),(980,17046896766),(982,12215058486),(984,1139539363417989216),(986,1008895387174584452),(988,963859390900879492),(990,9445881521099734081758),(992,1387172460461457427),(994,15839297573),(1002,327705),(1004,1153061708313092311),(1006,6641530511650326749316),(1008,968374537212338308),(1010,1008905833407463520),(1012,1153061709319676109),(1014,15034122336),(1028,1441214007528112173),(1029,11806425149670093676589),(1030,1753185),(1031,1835222),(1032,15034138836),(1033,100065961246871),(1034,3416373),(1035,3088693),(1036,3121529),(1037,25569443956),(1038,68727664984172),(1039,1711436585663037499),(1040,917589),(1041,16912908405),(1042,2150158270771006118228631549427716),(1043,864796144299327633),(1044,16980598910),(1045,3547457),(1046,1387172460595945492),(1047,1144037463540572278),(1048,917601),(1049,3088705),(1050,3383607),(1051,8032775075259130361909189219549250),(1052,1126035161471213715),(1053,3416445),(1054,3121473),(1055,1441214007528054831),(1056,983017482760644156531853541380),(1057,1387172460864380948),(1058,1391681012522451052),(1059,1148539965200285846),(1060,128657491927237),(1061,11363716796102272720937),(1062,1148548761561784510),(1063,120960574496915),(1064,1108007568553976006),(1065,3547445),(1066,9408668240540568068240),(1067,954858789118541908),(1068,16912449633),(1069,983021411769557904077007069190),(1070,106106362101788),(1071,140203572158634),(1072,1387177408666705940),(1073,25234210844),(1074,7859128224799693914259),(1075,120960977641620),(1076,137453383598258),(1077,13154680941),(1078,124830888606245643549696050),(1079,16912392245),(1080,1126035161202704531),(1081,117659824562228),(1082,1711436585662906427),(1083,531488532066598944),(1084,207262304305184),(1085,4203863354136999344622570206997074638717435910),(1086,1153061709319864540),(1087,9408668240540568117401),(1088,20737605748),(1089,9076667381809868628118),(1090,1148553160681996466),(1091,7859033637662579933320),(1092,7932928714643803938964),(1093,117112082571412),(1094,120960709206164),(1095,25569501302),(1096,1139528917520195737),(1097,12080390196),(1098,208915598639155),(1099,1711436584052023349),(1100,855784546461073558),(1101,11585127269531094761514),(1102,1711437685778710636),(1103,1387172460864380964),(1104,169328750534692),(1105,10469777436),(1106,25233973364),(1107,120960574963917),(1108,10469679132),(1109,14362574876),(1110,1139531116543770772),(1111,117112082473093),(1112,1441221704109449264),(1113,139652204838937),(1114,5152341163862155053838420426391715),(1115,9297983254902872915992),(1116,1396215947962236935),(1117,828761849185116293),(1118,7859128216003466666008),(1119,7859042644861767557144),(1120,11363716799401008930857),(1121,4237311748180376940142794884023320251126235142),(1122,17046683733),(1123,37783433390990833270521904),(1124,7932955736791659724953),(1125,53175367128014906097874914103143931910),(1126,1441187619047448601),(1127,17047142519),(1128,13909367481572927053865),(1129,702630268661768220),(1130,4362477613),(1131,116556756066369),(1132,117111143162004),(1133,7859141737248514539654),(1134,554626153516774707917492453380),(1135,7859042642662542950512),(1136,11437512780696078565398),(1137,111225344864155832655814697),(1138,5172633493308538213648956292317342),(1139,14020088509750864994333),(1140,140204511477938),(1141,14093884498194169839678),(1142,138003474981051),(1143,579422437164900103297067794566),(1144,27918254196),(1145,13577312604388260913200),(1146,1108007568553484435),(1147,140204578537584),(1148,14362787959),(1149,25233956982),(1150,120960574496901),(1151,8117526774612426465414),(1152,138003474981012),(1153,1711437685778710620),(1154,8117526774613701574790),(1155,983017483092685549858961170438),(1156,1396185707433091110),(1157,97318457409695),(1158,38387674710155991842005017),(1159,1947304454500553425822304321011718),(1160,135253218680871),(1161,1130532163626246331),(1162,12885598272),(1163,1053959424887201940),(1164,122060220809366),(1165,12214509622),(1166,1245269),(1167,12482945082),(1168,11543420972),(1169,1108005918950777010),(1170,9408965512754416566462),(1171,13577312604387119833129),(1172,27918327924),(1173,855784546460819582),(1174,1053962173263740972),(1175,855785096552530070),(1176,2251510887994791519974630409420804),(1177,1648386740300128302),(1178,9297974263098257735804),(1179,8264956594970522845280),(1180,1053962173263904832),(1181,1053962173263806516),(1182,89464679944430731848351769),(1183,1053962173263822902),(1184,1108014715043799218),(1185,119688341966159519812812806),(1186,1010196855010560369844457848877),(1187,9445881521099733713007),(1188,11806488200064876650521),(1189,118779396986073865080848388),(1190,128657491853352),(1191,115457101795695840444555323),(1192,14093884494345543311407),(1193,15237560108917600051250),(1194,1711436584052170797),(1195,968378385771700377),(1196,89070643503128),(1197,141300130111585),(1198,1441187618846269481),(1199,1441187618846138393),(1200,1008905833407053868),(1201,75566940325728392431321220),(1202,139100367978524),(1203,202317723459632),(1204,1157564200911765600),(1205,139100368142364),(1206,124828306039557326075617339),(1207,11806488200064876781609),(1208,10201243672),(1209,1441205211435089949),(1210,11585104751532957933594),(1211,64079820677573586363383892),(1212,864785694038827049),(1213,100067638698036),(1214,128657491853424),(1215,139104127500400),(1216,14227767321),(1217,1441214007528112169),(1218,11806488226453558616105),(1219,14228324436),(1220,1736856),(1221,1135035763589218428),(1222,1333091880732483592),(1223,138552693424252),(1224,1387155418031431685),(1225,140202431144114),(1226,684616968053465112),(1227,12885696576),(1228,1736729),(1229,131403183644839),(1230,1441187617638129681),(1231,631425591586659707359870845118),(1232,65304572562313955316702037084163162118),(1233,517249969057406495145456789707487119982596),(1234,23576045938032255156076560),(1235,1711436583582261277),(1236,37783433390990831391186985),(1237,869296994811068444),(1238,9408947486809692741830),(1239,887309743919513732),(1240,9076622342513851834518),(1241,123160269340827),(1242,990909030104015001),(1243,9297978736455878959163),(1244,531488531261308948),(1245,77078097640791172657332390),(1246,128654404575399),(1247,1441205211435089951),(1248,435579043897361967706576557386363226685446),(1249,1058441031262027910),(1250,12483043386),(1251,12483207226),(1252,11400416626716331769881),(1253,120960574709908),(1254,102266795630643),(1255,129756667682949),(1256,77077286146200209800552631),(1257,619044375259119523279844458628),(1258,981892482517467299),(1259,120960709206212),(1260,837760250198573100),(1261,120960574963733),(1262,940927525004258135419468030002),(1263,1711436585663078507),(1264,3434472664553279008415866456555391489545388036),(1265,37783211944467164268257309),(1266,1148553158198681766),(1267,1441205211434917905),(1269,105015575634082),(1270,8032775075259351767879019085283394),(1271,1153061709118185647),(1272,1711436585662947419),(1275,1711436585663029293),(1279,529893954117149007195187331208),(1280,968391031162069145),(1281,114859316620752907951054884),(1284,17047388286),(1287,6789122479188201308292),(1291,66498779337635443300679812),(1292,7822284272946888998961),(1294,14020097521899197571117),(1295,1107986675685277831),(1297,9076626847213796245663),(1298,9076667381809868628134),(1299,828746454143238276),(1300,7859258840735706144921),(1301,8032626513990533241755717719015430),(1302,9445872506202085826686),(1303,74356059205296692592320662),(1304,119988322805682997972582406),(1306,1711436585126076493),(1308,163424407381511107640194809860),(1311,1878069770264682516),(1312,208915598860396),(1314,123151745294385),(1315,98960409002033),(1317,1697919186288230441),(1319,1387172460595945508),(1324,7859141737248514580614),(1325,93696104699460626340290579),(1335,1387137825308483604),(1337,824258248618221716),(1339,11419342045014584595425207235469370772735534637062),(1340,17614096554156082120614530692296097798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369363,get4 s2369363 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369363 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4161ce83a1025d 0x426129829d0525 0x4be0c5817d105d 0x192c32b809f0c99) (w 0x27e29284f711f6 0x10420dac53709e9 0x221448b428b8a6e 0x17be289825301ba)) (q (w 0x274a34ac1bd04fd 0x37413f8a1f0386 0x94c2f784ef075e 0x27442b849178a26) (w 0x11fc24a85890ae6 0x179448b82770a26 0x17bc27783ab0782 0x110421a842f087e))) (q (q (w 0x9de28982cf04a6 0xf3224ac1bd0681 0x13bc1d789630696 0x9dc289825301ba) (w 0x22140da88488b13 0x3742c481b58796 0x162613b851304a6 0x20ec2a284a50031)) (q (w 0xb9c33c85250bfa 0x1a44312877709ee 0x1c359867d1256 0x94c2ad8589001e) (w 0x162616782d90586 0x874244822103f1 0x144c0e88351034a 0x16240de81b50756)))) (q (q (q (w 0x94c06e82d90586 0x6d616e82770a26 0xf5a110c1c30929 0x27fc08b42778086) (w 0xf5e4408268822f 0xbfc15582130ac1 0xac410f81f48427 0xc9c0b488c2843f)) (q (w 0x158a17fc419064a 0x54618082ad02a2 0x26ea180c14b0e5d 0x96c01f44958a26) (w 0x16264ca86d0807f 0xeac27a82571209 0xfe43d385ef8a2a 0x13ec36c86bf0866))) (q (q (w 0x1afa348c67509ee 0x18ec13988bd03b2 0x145436686c70ce6 0x192c1d586270d86) (w 0x16243d18691114a 0x141436082f50f4e 0xa0c10b887a83b3 0x1584225891901ca)) (q (w 0x76436c851f11d6 0x1b2c3d383e70756 0x229432588350a9a 0x1b3433986c105ea) (w 0x1e8c34884610a0a 0x133c10741d98b12 0x23ac2b08325113a 0x19342a6882b1076))))) (q (q (q (q (w 0x147c282864b0cae 0x1414363851b041f 0x85e2c487a30d22 0x22f40e882790525) (w 0x1e9a13cc2530a2e 0x9e41e382838756 0x16240ec821705ce 0x85c20983dc842f)) (q (w 0x147c3d186910a0a 0xa0c27a42178b12 0xbbc361825b11da 0x1414363851b041e) (w 0x145c2c487a30d22 0x1aea13cc6d903b2 0x151c35c8667056a 0x1afc13c8413086a))) (q (q (w 0x19cc36c851f042e 0x1e8c34886cd0d8e 0xb1c35e42178b12 0x210c0ad86c304f3) (w 0x37412e86bf054e 0x162419080ad117e 0x141428d865710a6 0x18ec3d3415b8d76)) (q (w 0x76428b815b0507 0x16243d18691042e 0x25bc16d86bc82b7 0x1e9c1d582730d86) (w 0xad435f8283117a 0x20ac35d815b0d72 0x145c10b851b0cae 0x1b34363867303b2)))) (q (q (q (w 0x16243d186910a0a 0x766252854882b7 0x1df210bc2531111 0x244a141c21d13d6) (w 0xb0c37342a78a76 0x133e0d781da87bb 0x189a2c4c52b0c5d 0x8dc0ef462f85fa)) (q (w 0xd041e24691809a 0x5c0068015067a 0x141c3a7437386e6 0x2734135487b8016) (w 0x193c46183be917f 0xefe4ef84190152 0x2a41df82f305fd 0x65c4984913907e))) (q (q (w 0x242444d8561012a 0x84c01182fd098e 0x66404b8004812b 0x226c15685610926) (w 0x26e2002c2130046 0x245e12381978016 0x792014c029141d 0xab444d811f0242)) (q (w 0x138c40e411f8a56 0x268a0f2c4a50bee 0x2bc3e0492b8166 0x2c0d781e4815f) (w 0x1f061fa878e83cb 0x85a247c48f0885 0x143c4424217853e 0x265640c85489263)))))) (q (q (q (q (q (w 0x7840a582150e5d 0x175c415832503b6 0x151c4a285448e5f 0x148c2328376928b) (w 0x277c40e854909ae 0x1844326883b094a 0x123a1bbc51b0ca6 0x192c005892b0776)) (q (w 0x193441d854706fa 0x195c4298861048e 0x119628488fa8777 0x26c1fe81370249) (w 0x51c193881d0a8e 0x20ac41d8287055a 0x195c32688350b6a 0x93428484f70c96))) (q (q (w 0xcaa04dc52505d2 0x142440e412582e6 0x123e2528926826f 0xa1a432c25910c9) (w 0x20ac489492785ce 0x244e326883b0cae 0xaba495c2270d35 0x8d409242af848e)) (q (w 0xbac26c88969347 0x66c23c44d985da 0x10544ef844306be 0x225c292889f0836) (w 0x66e27d800b048e 0x252002c52b0009 0xba44c140958a56 0x20541d8860c882b)))) (q (q (q (w 0x26e620c89df0152 0x14a44c186670bfa 0x2a4306452989fe 0xe2a4ddc41913be) (w 0x134426b814b0432 0x15140d583ba93a3 0x195c4298525113e 0x7921ddc64d1076)) (q (w 0x20724e9c30b102e 0x53435749e98a4a 0x44003800f0cb6 0x27ce28b868893d7) (w 0xad43158187110d 0x19f427d88a50cae 0x20bc4d889eb0d0a 0x104349869d006e))) (q (q (w 0xa6c182863f0a0a 0x44007800704b6 0x10c02282070d6e 0x4400780070f72) (w 0x11c02185ec910f 0x27d646b865a93d7 0x3c003863f13d6 0xa6c18288870022)) (q (w 0x96c10386b713e6 0x1b402280430bce 0x81e344807700ea 0x1c4f583ef0cb5) (w 0xa5a2f3c011001e 0x179c33a82a10fc2 0x1c34480450086 0x1ade22a83308bcf))))) (q (q (q (q (w 0x431483eb0d56 0x179c31f83ef0cea 0x1c00789eb0cb6 0x179e34480470022) (w 0x1f8635383e70d31 0x63435545e78bce 0x10402183e50232 0x1c00787b48233)) (q (w 0x1a9a3dac4610022 0x11c3da8a0107ca 0x1d41f588570d12 0x1f823dac06d00ee) (w 0x1ed43558047135a 0x44003800f0c52 0xf8c35b86a6910f 0x221c32d83ef0cea))) (q (q (w 0x1a2402387b50d56 0x44003800f0c52 0x18ac15a86568d57 0x1ee419188a50cfa) (w 0x1a7401b80430bda 0x18fc27d80470d26 0x27d4008800f000e 0xa6c27982530d0a)) (q (w 0x18fc355855b063e 0x440038043001e 0x1a2403b8075008a 0x81e2f382070552) (w 0x4415083ef12b1 0xf6c1f186a68647 0x196c191829709e6 0x440038043001e)))) (q (q (q (w 0x1161038689008a 0x40414bc5ed0f71 0x440038043001e 0x4643534323808e) (w 0x11c19186751402 0x46415082968233 0x1c021800f008a 0x81c34480470022)) (q (w 0x1f82022c6890a2e 0x13ec34280d9111a 0x1dc03a84f910ae 0xfd434c404780da) (w 0x81e008811992b2 0x110421982a30325 0x36402382770226 0x1a143598857040e))) (q (q (w 0x10c27d84f709f2 0x1dc03a806d0082 0x11c2338044808f 0x19641f8869880db) (w 0x44003800f00eb 0x2b4416868480ef 0x1a9c33a863b01b2 0x1dc34c83e707ea)) (q (w 0x195c4298047008a 0xfb434c406d80da 0x3c03680778cb6 0x1da036c011000e) (w 0x1de0088007001e 0x44c0c9c0ad032d 0x11c0208043031a 0x9da103c045048a))))))) (q (q (q (q (q (q (w 0x11c14082a50326 0x1a141038045048a 0xdc48986ae840f 0x11c02286930d3a) (w 0x18ac13b82a30c7e 0x81c06c8113030e 0x44020804300ee 0x1b43598007001e)) (q (w 0x11c02285090a36 0x65a01bc0110232 0xdc03a4041848a 0x1e0088007001e) (w 0x1352007c149064d 0x141447d40118742 0x10e05a882c806f 0x1184022c7b106e5))) (q (q (w 0x1b61fa8620808f 0x1414417804713e9 0xd8c1b6836f0ab6 0x1c03686470642) (w 0x7fc0628660808f 0x1c1dc836f0c56 0x11c168863e80eb 0x31627d819680ef)) (q (w 0x102203fc00700fd 0x1c18a4113800e 0x526003854e8233 0xd8a0a1c0070285) (w 0x1c1a041ff800e 0x9de003836e840f 0xcf214bc00706d9 0x1c2ea4315800e)))) (q (q (q (w 0xcf600387288647 0x236a1a0c00712c5 0x1c3214363800e 0xdbe00389c286db) (w 0x5921edc007135d 0x1c50b4165800e 0x153e0038a588813 0xa3a053c007014d)) (q (w 0x1c0be428f800e 0x1756003866082fb 0x23ba2f3c0071209 0x1c47f4643800e) (w 0xd600380348cc3 0x8822f7c0070bdd 0x1c0974221800e 0x4be1fa87cc800f))) (q (q (w 0x19d613082630031 0xa6233ec3ab10d1 0x364446429989fe 0x19b41d8846a8d0b) (w 0x216c306468990a6 0x277c20c80a9077e 0xbcc17886890cce 0x1f2294c4ff0a52)) (q (w 0x6bc397400f801e 0x133a03ec82b0656 0x12bc43e44cf845e 0x13ec005851a8d27) (w 0x1a7627d89168d33 0xc9a100c2110401 0x2372353c2ed02d2 0x9241258085003e))))) (q (q (q (q (w 0x9a40f082150296 0x2024328884b099e 0x257434446ab835e 0xb2416f87830dee) (w 0x20ac35487b30fb6 0x1cd44c1832b0296 0x20ac42985d70d56 0x2914005851b0cae)) (q (w 0x1ffc27d87170ffa 0x1abe12e84f48d57 0xb543ff46b38a2e 0x47a35bc6ab0f32) (w 0x13ec440411f83ce 0x1ca6122884b0016 0x1cd438b84fb0ed6 0xc1401f47b18d6e))) (q (q (w 0x133c3c1803f838e 0x195c42985d71182 0xa8427d800b0a36 0x1ff438b87350f32) (w 0x1e8c35b86ab0f62 0x1ade468851a8d57 0x1ec614f82531175 0x14b412c83af11d1)) (q (w 0x1fb435587510ffe 0x19f445789368f6b 0x1aac3a8880f0756 0x1fb43da87ff0a5a) (w 0x2343c647b58f46 0xc843da88010a0a 0x1aac1688750811b 0x23604687990ffe)))) (q (q (q (w 0x255a2e8c5d1098d 0xd41e446ab85ce 0xa607980288f1b 0x203a3dac4ff103d) (w 0x274c3fe47b9911a 0x1f8604687350e2e 0xf223ffc9931091 0xa7c49748018192)) (q (w 0x203e3f0875104a6 0xa7c06381110cb1 0x5f408a87e10ea2 0xa7c3d8880f0612) (w 0x20420bec7e10ea2 0x3dc3f0875101b2 0x1f9413f430982fa 0x3bc129829f0612))) (q (q (w 0x5f63f0875102fa 0x26f44cd837111c9 0x1d144d9899e8613 0x12544ab80f30612) (w 0x1e0c28983130282 0x137c28e8525105e 0x94c14f808d0a82 0x5060be87e10ea2)) (q (w 0x20ac3fa86ab0cf1 0x151440e86670a0e 0x504046873509ee 0x5f43cc87e10ea2) (w 0x1c5c39a808d0ce2 0x1f8416787508283 0x17fc13d846482fb 0x5043b587830262)))))) (q (q (q (q (q (w 0xc2639a822d011a 0xc2224ac4650119 0x1c5c0be87990586 0x25520bec7e10ea2) (w 0x20ac41d892b084a 0x1aa424a86570c9a 0x1cd404687db0f66 0xc260a0876b0e2e)) (q (w 0x151429282b90f05 0x20ec338808d09ee 0x1e6404687350c9a 0x1d440be86f70612) (w 0x23427b851b0fc2 0x5060a0876b0a12 0x1f2c0a083f50da9 0x4de29281368283))) (q (q (w 0x9fa0bec51f1039 0xa1a184c253053a 0x195c41a882b001e 0x146c29381970c96) (w 0x502007c2450016 0x3040cb4495858e 0x2c27e88fb0776 0x193418543bb848e)) (q (w 0xc2a32cc81509bf 0x304420467184f6 0x29e2060c5f31462 0x293c20f805f13be) (w 0x13f440a883b0166 0x1054163878289fb 0x23429486f70282 0x1f6c3d986a90e2e)))) (q (q (q (w 0x105433885fe882b 0x244c2c94415811a 0x10543a884f708ce 0x2343ed87b30d52) (w 0x26ea20ac14103fa 0xc2c1d8864d1076 0x125437b82c10ea2 0x5043ed87b30d52)) (q (w 0x214c38b808d09ee 0xc2c1608750892b 0x50404684950cae 0x13fc41d89b8892b) (w 0x1a2433383be8a53 0x14a42fe895d0d4e 0x258413f452989fe 0x5040fe829f01b2))) (q (q (w 0x1fb420a876b04a6 0x1bdc29487510f46 0x1c5c3ed87b30d52 0x105604684950f06) (w 0x22922c9c2d90281 0x29da344c2ef041e 0x1a9e12384ff0a4a 0x16cc0f485af0bb1)) (q (w 0x109c1fe83fb055e 0x151c2a281ab0946 0x17d441d889f13be 0xee40a081fd102a) (w 0x91c27f800b0266 0x1a9c17587ed0a4a 0x1c5c20a85930ea2 0x1e0c35487b30fb6))))) (q (q (q (q (w 0x1d4426f808d092a 0xfee04684150b26 0x20ec2a384130f71 0x2184056830b0c9a) (w 0x1fb4046852509fe 0x1e0a046c08d0cb2 0x502046c08d092a 0x1d441fd8799059a)) (q (w 0x1fba046c7fd011a 0x75c4b341419432 0x1d8c12282890fbe 0x115448c80e501ee) (w 0x192c41a87d70756 0x194c308865710a6 0x75e00584fb0a36 0x17e413988430ef5))) (q (q (w 0x18ec427838d015a 0x75c3f382510866 0x192c32b854d10a6 0x1f4c28a83ab0a36) (w 0xf9c1f6808d0fae 0x13ec1fa86cd07e2 0x17e20ebc70f0016 0x9ce00b8015001a)) (q (w 0x2321fdc5830119 0x15f404643fd8b02 0x10ce219808c882b 0x23221dc43b0119) (w 0x10d40464187830e 0x10de21b808c886b 0x23221cc4390119 0x11a404644318862)))) (q (q (q (w 0x115622a808c88d3 0x232229c4530119 0xe94046445788ae 0x6360c6808c874b) (w 0x232214c4290119 0x1144046442b8856 0x6060c0808c88a3 0x2320bfc17f0119)) (q (w 0x62c046418f831e 0x11de23b808c8317 0x232236c46d0119 0x11cc046447188e2) (w 0x236237808c88e7 0x111222dc46108b5 0x1504411444588c2 0x1e038800688c3))) (q (q (w 0x1622237c4ff113d 0x14ac0a844958a1a 0x84e295821282a3 0x2522bec50d0c4d) (w 0x115419840958a1a 0x160611a870e8663 0x1f0a2c1c3ed0fa5 0x232430c458987ea)) (q (w 0x1c3c33c82e707ce 0x4c43b18253053e 0x1944b386411056 0xd6c1ab806900ce) (w 0x8c40eb874906ba 0xb443c882db0e5a 0x75c3a482c50ef6 0x164e2c486cd0f86)))))))) (q (q (q (q (q (q (q (w 0x1f7a2d7c4550c31 0x24423645938b26 0x2254493409188e2 0x14d441a883b0aea) (w 0x119c139864b0c9a 0x104c21884290a12 0x36407b888d0ec6 0x1f8c27b85890d9a)) (q (w 0xeac42380e50b26 0x75c3e145898a22 0x16262c4874903af 0x157c337827b1149) (w 0x16243f3851f0a0a 0x1f8c27b838f0722 0x9ec01b45898b26 0x14142af85b38cde))) (q (q (w 0x1f8c1c783910a3e 0x95c498438f8b26 0x10c421485f904e6 0xf241e280df019a) (w 0x1f5c1f387c284e7 0xe3c3f343918b12 0x18442c08966871f 0x16bc3f3455f8ca6)) (q (w 0x19c03285050a0e 0xd741ad835700d2 0x1f8c2d982508b03 0x11543f342518b26) (w 0x1941f3861904a2 0xd6c1ab806900ce 0xe443e1858106ba 0xe460c6811484a3)))) (q (q (q (w 0x164c128855b0b09 0x1f7c2af87908b03 0x164c3f184f70a36 0xeac49887fe8abf) (w 0x1d8c1d5825304e6 0x157c28385090c32 0x16043f381d70e92 0xd5c034806700ca)) (q (w 0xe3a032c35d06b6 0x196128806507fa 0x160c03283f10f85 0x115423640658f86) (w 0x103420784f480cf 0x75e203838880d3 0x5c00683ed0c41 0x5c0e24251802a))) (q (q (w 0x6bc4e48a6e838b 0x12d430d4273845e 0x18821abc52f0a62 0x21241ab847f0062) (w 0xfe21abc52f0a62 0x14c400a835b887a 0xd6c00b435d8a5e 0x14bc298835d06ae)) (q (w 0xf2c21e861a86af 0x14c442484ef06ae 0x10cc1fc43578a5e 0x11a1abc35707e2) (w 0x24e400a8017001a 0x3403b435b896a 0x14c42978015002e 0x235c48a40779052))))) (q (q (q (q (w 0x11b21c4c2d106bb 0x17ec2a685630896 0x1cc4177896f07e2 0xe243bf87c70f2a) (w 0x147416d855105a2 0xe0c1c385050a66 0xd5c03b84b508fe 0xd744c340779052)) (q (w 0x20a446b87068707 0x1c4c168807706ae 0x229203bc07706ae 0x1c4c3f789851066) (w 0xe261cb88d70efe 0x1dc414838f8a66 0xfe61ab80f506ae 0x1e4485440785aa))) (q (q (w 0x1bcc05c86b8881b 0x1dfc05f86e48173 0x69405581fe8abf 0xaac0e3811d03c6) (w 0xbf448480e5055a 0x2ae2da8835098e 0x7e20f1c2a10229 0x74402a81a500e2)) (q (w 0x78c07783150236 0x1d9a0f1c4f10542 0x12b22c0c6e3017e 0x13c40f185810156) (w 0x2b4282851d09de 0xdb42c041e38abe 0x1c28d864b0156 0x147427784f103c6)))) (q (q (q (w 0x1e2af80ad0a0a 0x1bc443188170171 0x14bc29982d7000e 0x1dc1cb88290a5a) (w 0x11fc1a483f906ae 0x157a003c407096a 0x14cc003824705ae 0x1dfa003c3f906ae)) (q (w 0x1c0cb8247123e 0xd5c03b83970a66 0x214c460894c800f 0x14bc1a288a50cae) (w 0x12dc49685330a62 0x5c006831508fe 0x14c42978007002a 0xd5c03b83971052))) (q (q (w 0x2ae11c874c800f 0x1e1ab8077000e 0x1b4203bc16708ed 0x91c2af40b987ea) (w 0x24a20cbc26b04d2 0x14cc0cb81e3902a 0xb5c00381a706ae 0xfb43a641979052)) (q (w 0xe5c0cb874706ae 0x11da0cbc2d106ae 0x1941814349874a 0xe9603286c88607) (w 0x18321fcc0650b29 0x1942cd440780ca 0x1ae032806a895b 0x1662298c0650b59)))))) (q (q (q (q (q (w 0x194309455f80ca 0xc5e03283168b03 0xd7a17dc06505f5 0x194213435f80ca) (w 0x160e032864e884f 0x27022c4c0651285 0x1944f0459380ca 0x166603289ec8b2b)) (q (w 0x28aa2cdc0651185 0x19448745ad80ca 0x11ae032846a8b5f 0x1bba047c065011d) (w 0x19415a45b380ca 0x176603288ca856b 0x19b22fac0650d35 0x19401c45f980ca))) (q (q (w 0x12ae03284aa8073 0x1392043c065010d 0x19441244e580ca 0x128603284a08c1b) (w 0xbfa04fc065013d 0x1941df42ff80ca 0xc060328300877f 0x1362309c0651349)) (q (w 0x1941bb44d980ca 0x26e032809a86ef 0x1cba0cdc0650335 0x194489461980ca) (w 0x18ee03289448c4f 0x47a03ec06500f9 0x194007411f80ca 0xeee03283ba801f)))) (q (q (q (w 0x14a227ec06509f9 0x19441b452980ca 0x20a41ab838e80cb 0x12c26e811e871f) (w 0x9ec0f0851b009a 0x17ec2ff85b50ba6 0x1cc4177822d12de 0x1a843d5877f0f8e)) (q (w 0x6fc16e88d70de6 0x69c1ab8533071e 0x1e4148505000e 0xd5c00388d70e25) (w 0x3bc4d840079052 0x1e3c1ab80e28097 0x2302003c007032e 0x16441fc40e383c6))) (q (q (w 0x10cc34985e4832f 0x11920f1c0070fd2 0xa7c3b383578136 0x20442a438f8f56) (w 0x1d9c3f985af04a6 0x2574098896f05da 0x199c41583250ca2 0x8b435084f70a8e)) (q (w 0x1fc4368838f0a4a 0xb64398438f8e9a 0x10ec2098133071e 0x1dfa1c7c4350e9a) (w 0x10d43a6838f0586 0x1fc21c7c6eb1302 0x218c47d874d05ba 0x17a432988a107c6))))) (q (q (q (q (w 0xdec01c44658a0e 0x18440f0820509ae 0xbb4232859f0bbe 0xe6116895d064a) (w 0xf9402d85a90745 0x20c00e837b07ce 0x184410281e109ae 0x17fc30085dd0ba6)) (q (w 0x7611680390bfa 0xe63a68397122d 0xefa02dc2350655 0x290426883770432) (w 0x1934329883b0c22 0x20e195814b094a 0x16f21bdc5111109 0x2d413943a384a6))) (q (q (w 0x40401b87a884e7 0x16a646788fa88cb 0x16f606c82a30229 0x1d5c2e9c0d9042d) (w 0x1fec3f988fb0016 0x1b6c3e883e707da 0xa22eec5a908ca 0x129c18b402980de)) (q (w 0x4141a784d70c3e 0x13740a882ad07fe 0x15842b1851b0982 0x9ec30883e712a2) (w 0x17fc30085b50a9a 0xbbc4b7852b0bf6 0x1dfa082c2350a0a 0x416082834f858a)))) (q (q (q (w 0xd7c30684790359 0x53c04b823a835b 0x12ac24882af0556 0x15d204bc0230356) (w 0x239a0a7c51108aa 0x26c233423b9036 0x954129877f0ece 0x145c02542af8f56)) (q (w 0x11e6282888e8097 0x1fa248c2f50205 0x119a0c0c181031e 0xc4c3ca87670c4e) (w 0x13dc35087ab060e 0x3540e8865a831f 0xa7c3358889018e 0x4dc3bf44ab84a6))) (q (q (w 0xb9c29b89468983 0x260c3f985bf0a2e 0x20ac3d58689046a 0x13dc29285450cce) (w 0x1b4425587ea8b7f 0x1d9c47d86230a0e 0x20ac38984f708ce 0x1514331827b0cce)) (q (w 0x1fc429284f70fde 0x187e160877f05b6 0x187c320c2cd0f29 0xd8421c80668c3f) (w 0x1fcc28387eb0956 0x1dfc29285f1103a 0x1bcc16d87f10582 0x13043b340678c3e))))))) (q (q (q (q (q (q (w 0xb6c3f882c100ce 0xd8611a871280cf 0x19c1cd88c70c82 0xb043bf85250fde) (w 0x19e16d87f109ee 0x16fc173877d0179 0x11e43f987131306 0x9ec3f784670ece)) (q (w 0x151433386631056 0x13dc03382cd0f2a 0x1dfc16d87f10a4a 0x11541ea40678582) (w 0x1dfc1ab864087ab 0x11e63b387ab0582 0xc6e18d84570ae9 0x11b2260c2ed137d))) (q (q (w 0x94c05e840303ae 0x1fc0e989e483af 0x11b422a845706a2 0x1df413781d7070e) (w 0x111a0ebc5170292 0x11544c98091070e 0xfc40eb83e70fd6 0x6fc23f86890fe6)) (q (w 0x19c24e87ab0f8e 0x11e412984f70a82 0x1e5416c82c10efe 0xb6c3f84067859a) (w 0x48c306406780ce 0x10dc2ac41d78242 0x100e129887e84df 0x26a2223c4a11469)))) (q (q (q (w 0x21da23cc52509ee 0x119c284862706ee 0xa8c14f87950ece 0xdde27b86a10f56) (w 0x15c4162817f0639 0x114c16884710aea 0x1e5218ec0070856 0x1a843d582d1020a)) (q (w 0x1c4c3f780670e62 0x5f2082c7c70dd6 0x141408287f1094a 0x4163f780670e62) (w 0x14743bf818f029d 0x1cc4252881d026e 0x5f628487ef00ce 0x2f40c7c4b504dd))) (q (q (w 0x1c18e85710992 0x1bcc3b3817d0fe2 0x4143f9850f08aa 0x1faa0bec4ab0dd6) (w 0x1f1c0be826f87ce 0x1faa0bec7c70172 0x88438983b3003a 0xb0c13f877f034e)) (q (w 0x504157837709ea 0x1cc425281330f2a 0xb3c06884f70fde 0x1fc403383f50da2) (w 0x1f1c287817d05ba 0xabe25285f0803b 0x7600e81050fe5 0xb3c3ca838f0e25))))) (q (q (q (q (w 0x1dc328410584ce 0xe6c333882b0e26 0x1e540a088c70a8a 0x13dc3f78731094a) (w 0x41400e851d0fe2 0x19c375817d05ba 0xc9200ec17d059e 0x23ec32b882b0106)) (q (w 0xba4007406789ee 0x1394011859080ef 0x210c05782090332 0xaac19283271142) (w 0x195c2da882b10a6 0x16ba057c2470c96 0xec404c87a50336 0x1a843d583f91462))) (q (q (w 0x41600e83970e9a 0x2642e785ab0885 0x162c261852513be 0x41420b80850f4a) (w 0xe443b86a10f56 0x193441d85d70c96 0x91c425813112ba 0x8d4415832505da)) (q (w 0x214c45081ab0366 0xe5c3f7851b0cae 0x743a687130016 0xe40ba85948073) (w 0x228417681b30356 0x20ac429895d064a 0x8d443b851b0cae 0x1a843d587ef0e26)))) (q (q (q (w 0xe5c3bf874d0016 0x97c3144039803a 0x10cc2ac410584ba 0x5d603088048283) (w 0x280a0bec00b11c1 0x964438419989ee 0xbb643c88628413 0x1dca18ec2f5041d)) (q (w 0xae41ee43779356 0x9e435c437786ee 0x10cc42742798d86 0xf7606488de871f) (w 0x1da221c4fb0989 0x11ac2fc407789f6 0x3c32b82f105e6 0x13ec28483b10a36))) (q (q (w 0x1edc35686f90e32 0xbc639b82c70886 0x1ab417880770f09 0x20843f742f18f6e) (w 0x12861d3846c8887 0x12ae21b842b12f9 0x52408c822502ad 0x55e2b885750233)) (q (w 0x11c2112c1fd05c1 0x53c2b880910232 0x80423541198a22 0x6bc53783b10272) (w 0x1c6446a86790ca2 0x214c41587b70d5a 0xebc10341398bc2 0x6641ee87928403)))))) (q (q (q (q (q (w 0x20843f781a70376 0x62c0bf807e8333 0x13ec22482f08317 0x235409c807c85e3) (w 0x6ec1b441398e32 0x6442483db06d3 0x23f442783cd10ce 0x11fa262c43501a6)) (q (w 0xec41d2849d0332 0x66627d87b70d5a 0xf0410383690c85 0xf6c47b84f5075e) (w 0x144c0cc83470696 0x131437c82b5100a 0xbc43b681390e6e 0x195c32688531076))) (q (q (w 0x1ab408087190a36 0x1fbc27d800b0f6e 0x4bc36b41399042 0xf5209cc139025f) (w 0x4e20ccc3ab0a22 0x8540cb41399062 0x5b4124824b003e 0x6bc53781e103b6)) (q (w 0x279c328884b0cf2 0x1edc356871911aa 0x175c429882b09f6 0x1e120cbc6990cae) (w 0x1c642fc84c10592 0x5cc0928973041a 0x65c39b82df0df2 0x1ab434c86571056)))) (q (q (q (w 0x4e440184fb0f6e 0x145c020876c824b 0xe34056867509ea 0x13ec4bf83ad0372) (w 0x20843f781250866 0x65e09c88030a66 0xf720dcc3e70f99 0xeac1e385330d66)) (q (w 0x6e43fb812f0866 0x1e1441087ef0eda 0x83609281391006 0x834178c2f5001d) (w 0x14cc0cb814112d2 0x13ec3db86ad0f0a 0x1fbc09c8803024a 0x64c44641979042))) (q (q (w 0x4e4401843309f6 0x20843f78197048e 0x6e43fb4125824a 0x13ec0204125824a) (w 0xce01983da8083 0x46a09cc40108b5 0x117c0464193831a 0x14ac1778974811b)) (q (w 0x65c09a8842832f 0x192c2da84fb03f6 0x4d632b88531056 0x23c2b18213010d) (w 0x195c2da854d1056 0x14ac27d85050c96 0xc9a043c24705de 0x54c1ef408f8c06))))) (q (q (q (q (w 0x24063813f00de 0xa7c079806f04a6 0x444105856e818f 0xa7c20180f304a6) (w 0xa7c0798253125e 0xa7c129856e827f 0x6e6088865a832f 0x65c06a80d911ae)) (q (w 0x4fc06380f3053e 0x3cc14f8253125e 0xa7c129808a818f 0x35607b81108117) (w 0x82c10b83e30ff5 0xac445a413f837a 0x145c0e8810d034a 0x18a4129829f04fe))) (q (q (w 0xc843d8813f0aca 0x36434a410d853e 0xa4209fc29f04a6 0x76c0e387b108ba) (w 0x8b433c82e7053e 0x177432b85d71056 0x65c0df873a832f 0xd41e64197834e)) (q (w 0x201c1f2838f0866 0x9fc3fd813f032e 0x4343f980d91112 0x43614f82530e3a) (w 0x104209fc9650df5 0x5441fc406980d2 0x7ee24c84f4832f 0x82e1c687dd078d)))) (q (q (q (w 0x16402b824d023d 0x22942ee880680af 0x4e421983b680b3 0x23a40d0821d07a2) (w 0x58c10f81a30026 0x1df4264885f0ae2 0x155c29783710a1e 0x47e25786448027)) (q (w 0x13d209cc4410cc1 0x58e1e383c50066 0x25020d0c1d10c49 0xf9c399420d8a2e) (w 0x94c14f80d91112 0x1cac49087310e3e 0x8741fa86bc843b 0x146427a421d8e56))) (q (q (w 0xfc4028427f8756 0x238c49988f28523 0x169431b80510602 0x6cc51881070162) (w 0x228448b83f90abe 0x194c308885312ba 0x16c04289830296 0x2c28d86571056)) (q (w 0x87437f897909f6 0xac633f87270e4a 0x184410c835309a9 0x19fc15883030ca6) (w 0x16c042814b0502 0x195c4bc882b1306 0x13ec392800b0a36 0xac6395821d0dfe))))))))) (q (q (q (q (q (q (q (q (w 0x23cc246855d00e5 0x144001809911c6 0x41c0bd870b0186 0x16e42f985c1003e) (w 0x1624256806b0b4a 0xac415a814d0452 0x25e4393867f010a 0x194c30888530c96)) (q (w 0x20ac4c1805b0296 0x2c37f851b0cae 0xe392821d09f6 0x12fc1a884eb0911) (w 0x10d426a888d078e 0x71c30981790112 0x1cc405680b10dbe 0xa0412580b304da))) (q (q (w 0x52c329861110a6 0x77c10a898d00b6 0x260c4bc85d70006 0x1bfc28d86571056) (w 0x1c9410e84fb0016 0xa04393867f1472 0x260c0ef8215131a 0xc0f081b31056)) (q (w 0x146c32b85d712f2 0x1bfc27d87250016 0x26742ca4003843a 0xe001873680a3) (w 0x195c42987c508dd 0xec44ef840680d7 0x127403540738832 0x2c185881d0113)))) (q (q (q (w 0x30e42480998a4a 0x30c39c857f0fd1 0x1cc41b383650006 0x8761fa872a8187) (w 0x1bfc03982bd0dbd 0x214c1ba87270cfe 0x146c326883b0cae 0x1ce427d800b0e6e)) (q (w 0xc0618723057e 0x193442987648187 0x1ce4292830b0cae 0x58a158c3ad048e) (w 0xeb429b82b1085a 0x1df20b1c513125a 0xac6001830d0afe 0xea423a819b07f9))) (q (q (w 0x2641a583db09ea 0x195c32688531076 0xac439c830b0c96 0xc39381630a6a) (w 0x1ca04cc7370a26 0xaf436f81638152 0x195c32688531076 0x1c8c15f87390616)) (q (w 0x1c9c33f86ff0132 0x1cdc00184fb0e62 0x87435e40998186 0x1b7c21f863301a6) (w 0x14ec496837500e6 0x1c9c33f87230a7a 0x20ec32b88530e72 0x13ec37f88a50c9a))))) (q (q (q (q (w 0x30c12389dc8187 0x195c32688531076 0x13bc27d8739114a 0x1a32061c0070a3a) (w 0xafc391419b8756 0x87600184fb113e 0x1c8c1d682470651 0xfec2ac82bf023e)) (q (w 0x1caa158c4fb0866 0x54429881cd0d22 0x16d42a685d70426 0x6ac2e4864b0cae) (w 0x2c437f89a1114a 0xa04393867f04da 0x1cec12384fb0016 0x84e12f84f4839b))) (q (q (w 0x73445680db0dbd 0x96c23f8723023e 0x84c312834b09ea 0x145c10e81a70d5e) (w 0xac40cd873b0186 0x26439d80c30006 0x127444e40db8e62 0x13c35e411f89f6)) (q (w 0xac0ee81930e56 0x47c23f81a70062 0x1bfc312834b07ca 0xc14981c703a2) (w 0x19f439984f5075e 0xa841f486bc8063 0xc33e87330062 0x195c2eb80c30e76)))) (q (q (q (w 0x1cec28d864d1076 0xf12018c00b09f6 0x1c8c1a588970826 0x97c12e825b0c4a) (w 0xc2061c73909e6 0x20ec39880c30a2e 0x214c06d87390c9a 0x2c27d851b0cae)) (q (w 0x2182018c7370132 0x19fc39c846f000a 0x16d4123800b0e4e 0x195c429864b0a9a) (w 0x10cc1fd80908187 0x2c2b1844b07e2 0x192c2a6852b0286 0xb9c18287230186))) (q (q (w 0x146c395873b0006 0x2c27d80990062 0xb4400140318e62 0x1ce204cc0310e3e) (w 0xc3439d8099006e 0x104c04840998006 0x1ce427b854711ce 0x193441d82d1065a)) (q (w 0x192c2a685630896 0x26417385050a56 0x1c8c0a182cf0dbe 0xc186873b060a) (w 0x189204cc0310e3e 0x64c1c8802b01de 0x37c06681a08057 0xc438f87310612)))))) (q (q (q (q (q (w 0x163c3c640c38006 0x1af2066c3ab0a32 0x1ccc1f483e50056 0x30c0ce827d019a) (w 0xc438f8003053a 0x422015c0990e62 0x1c7c04c802b0a2e 0x1fa001c0030062)) (q (w 0x2484001402b82aa 0xc600384f48007 0x77204cc24f14b5 0x11ba061c01f0046) (w 0x42c2384095812a 0x14d449684310d46 0x11541ec87d90ae2 0x24b206dc3ab0a22))) (q (q (w 0x62c23884310852 0x115406d84cb0992 0x1b7c21a89b481b7 0xff439288fb0c4e) (w 0x1c9c33f873701b6 0x13dc00187210a12 0xeac1fa86bd07e2 0xfb439883e70e66)) (q (w 0x193441d890281b7 0x10cc39c84f7006e 0x1c7a06fc3f10826 0x1c8405680d90082) (w 0xfd435e83c70006 0xe1f387330756 0x1ce406d80df0e75 0xe1f880030866)))) (q (q (q (w 0x36e22880910941 0x13d206fc4bd08fd 0xc395410b84c2 0x47e24b84888007) (w 0x1cc20aac3af0441 0x3641e640038006 0xe49080028337 0x116a0cec6270a35)) (q (w 0x3fa0aec40b02ba 0x13d207fc3af0756 0xe8426b41a1854e 0x77623d83c4839b) (w 0x1e5a109c5190d5d 0xfd4362889107ce 0xb5c3ca421d85ae 0xb5c3c7421d843a))) (q (q (w 0xf9c3c7421d843a 0xeac158c797049f 0x692193c3c7060b 0x9dc1a881d1023e) (w 0x88423f88490696 0x13ac1d583af075a 0x1f04362411f84a6 0x155419380d90653)) (q (w 0x154413f82b086a7 0xd4c170875b04b6 0x214c224870684ff 0x13ec13f851b0cae) (w 0xc1a987410016 0x155c0ee427f843a 0x12d449c81dd875a 0x276c02042b1895e))))) (q (q (q (q (w 0x156413f82db0e82 0xc1415880070772 0xac41f884328563 0xecc1bd42b18f1e) (w 0xab40f381d685c3 0x5e429841d78a56 0x3ac1fc41e782da 0xeac31740eb8b22)) (q (w 0xd4e16a8002860b 0xd962c081950b2d 0xa164c2c90005 0xd9e11782bb8576) (w 0x226a1b4c3f50e8d 0x146a1b8c24d05fa 0x1c021d0c50908c2 0x23cc2a143a58cf2))) (q (q (w 0x129411886270656 0x20ac11386530c22 0xe9417987530cae 0x11843a386571056) (w 0x1d0c3a083a10d06 0x20c3a943a58202 0xfbc3808679045a 0x1d0c34183a50d7e)) (q (w 0x195c415874108c2 0x129426843a18742 0x123c2d18548874b 0x111c2c943a9894a) (w 0xece4fb863b0a46 0x3820ddc1bb0005 0x21142fb40a18142 0x115408c40e1894a)))) (q (q (q (w 0xd6e257835a8233 0x83a043c135010d 0xa107c4f705ee 0xfb436842c18582) (w 0x141c369819905ef 0x66628286db0d96 0x14dc04e843105ed 0x13d21dbc5750122)) (q (w 0xf4c07d83b70ad2 0x140c0cc84870536 0x94c36585070da6 0x1324265800b0d7e) (w 0x1b2c1f885050db6 0x666166800281f7 0x1b2c1cf85b108f2 0x1b6400586bf0d76))) (q (q (w 0x10c41a389d6859b 0x27416683ed0da2 0x2134361852d0a6a 0x3ec305857b0aee) (w 0x1b4c28286db0a06 0xbda07dc6cb0a0e 0x1b4c2b682cd8cfa 0x2c35f82530a0e)) (q (w 0xbde28286db0d96 0x8d431c84310121 0x264c442809d0d76 0x1b440da83ab0d72) (w 0x1b4c28182f712e2 0x2c35f82530a0e 0x3ec18686c50292 0xb3207dc5050db6))))))) (q (q (q (q (q (q (w 0x1b6c07d86d90a5a 0x94c28386d30a0a 0x3ee365800b0d7e 0x11520a4c1bf0005) (w 0x1b6c36580fb07e2 0x1b5c28386d30a0a 0x10ac21b809c81f7 0x25e20d8096836b)) (q (w 0x10440a9813d0321 0xe1404e815709d6 0x1b6c238846d0122 0x173209ec6c502b6) (w 0x20a436d813d08a6 0x4f60da86c502b6 0x15620a9c4b70005 0x56c41481b5027a))) (q (q (w 0x1a4c36d413d8d8a 0x55e09e86c502b6 0x64628884550f79 0x55c21986d1030a) (w 0x56c36d8829027a 0x230435d413d8d8a 0x146c27d865710a6 0xb5400184fb0016)) (q (w 0x1afc09e82bf0d86 0x55e0ad86c4827b 0x6fe20a83fb0db6 0x4f40ad82d10d89) (w 0xb6c09e42cd837e 0x8c413842d5837e 0x6fc09e82d10d8a 0x12fc36b82d50006)))) (q (q (q (w 0x156400981b484e3 0x1b4c22a857104e2 0xb3441486db07c6 0x8c419286010c22) (w 0x6fc09e82d10d8a 0x6d636b82d50006 0x17bc36985070a35 0x114c1d6828a84e3)) (q (w 0x47425a84af013a 0x9c426d84dd055a 0x6d436884330282 0x17ec2ff85b504f6) (w 0xb3441486db064a 0x1b1411882c50d86 0xc0df813d05a2 0xb9c04ec6d705aa))) (q (q (w 0x143c174809c823b 0xb4436282c50d86 0x6fc09e82cd0db6 0x78c0c286d0813b) (w 0x4740a7857508a6 0xb3441486db0a1e 0x4f404e86c104a6 0x854181409d837e)) (q (w 0x4f627d86b6823b 0x15820c2c2db0005 0x20d42a689091222 0x78e1178002836b) (w 0x26606180990b15 0x262a061c83b02c5 0x78c26842718862 0xa0f1c49d096e))))) (q (q (q (q (w 0x743a642cd93aa 0x12c425c897c85ab 0x8ee27b823a85ef 0xd21b4c3690d7d) (w 0x16f41b180f1037a 0xeac1e4818d0546 0xc541e4403581b2 0x213c1c68314870b)) (q (w 0x1e6a1dbc3ab13ae 0x6da092c753024a 0x155c20a80070232 0x4c255411985a2) (w 0x105416d811910fa 0x4c46b88048027 0x4e3f782d10f36 0x13e44d3881908cd))) (q (q (w 0x6de16c80028233 0xa163c2c70005 0x8f400142d385a6 0x7060e08002847b) (w 0xb8a16cc1fd05c9 0x12ec00142db83fa 0xb9625c800285c7 0x7e202ec05d0005)) (q (w 0x7f40fa41f983fa 0x7de0fe81f683eb 0xa11fc1fd047d 0x7b400142df85be) (w 0xf06258800283db 0xa1e8c4b30005 0x7c400141ef83de 0x7ae0f5800283e3)))) (q (q (q (w 0xa1eac5eb0005 0x7f44bc43238646 0xdbe1b7800287bb 0xa1efc60f0005) (w 0x190c001402f805e 0x100e0fe899a8803 0xa202c4050005 0x7f410f432f865e)) (q (w 0x7160fe81c4843f 0xa205c1fd0819 0x7f406f440d939e 0x7f60fe827e81bf) (w 0xa13fc65d0005 0x36445e400385ee 0x34036864685ef 0x7bc24d406d802a))) (q (q (w 0x1b600b806c8837 0x2da1d9c5b30765 0x25c23740b789fe 0x91c3da8525112e) (w 0xb360dd82cc812f 0x20b2223c2bb0ef1 0x144c18d445d8132 0x117e4ae85308637)) (q (w 0x78e329861103c5 0x184a236c5151155 0x101a0b6c16d02f2 0x107c02f89df0182) (w 0x113c26940c18166 0x171431a817b00c6 0xfac17d835f0296 0x17c4ef83250656)))))) (q (q (q (q (q (w 0x129427c8231083e 0x13dc116808285f7 0x20e32b882b0cf2 0x19dc16286fb0df2) (w 0x101e43188a90dd2 0x7440ed80a70a95 0x94c2968293038e 0x1bec37e82e70a2e)) (q (w 0x20c4b786790dc6 0x1bcc37486771016 0x195c2eb882b1152 0x101c372822d10c6) (w 0x29e36e86e70df2 0xa4c08f81d10bcd 0x94c37c898305ce 0x127437184130a2e))) (q (q (w 0x149440f809b0a8e 0x4fc16084f70dca 0x1934415883b014e 0x1ba436e88630cae) (w 0x29e45486f30dce 0x13942e586a50985 0x2574371829f0d72 0x20ac33b805b0262)) (q (w 0x8d443186570bae 0x101e2828950827f 0x1b9c053813f0dc9 0x11e636e86f90582) (w 0x1b7209fc13f0db9 0x22a437486770106 0xb1437d448790c6 0x11e409f86e5090e)))) (q (q (q (w 0x29e05386e70df2 0x21c29582ef015d 0xeb40d8408789f6 0x74412e88e9080a) (w 0x1dc37e86e30726 0x20ac3748677130a 0x22a437988c107be 0x195c429889f034e)) (q (w 0x2be37c84fb10c6 0x7c12581070b15 0x29bc4258651003f 0x19dc0d381e10376) (w 0x20ac27d88a90dd2 0x218c32b85d710a6 0x8d40ca80a70dc2 0x41e37386dd0df2))) (q (q (w 0x212c328801f03c1 0x117200fc1af14de 0x77c37186ed009e 0x7b40d281c703a2) (w 0x1be411a8107003e 0x1b7405786e504c2 0x22a43748677032a 0x192c41a84fb0016)) (q (w 0x195c2eb88531056 0x1b9c05386e110c6 0x13e47989d0803f 0x1be411a898300b6) (w 0x24c315840d093a 0x1bcc37486770b16 0x184432b882b1152 0x6cc0d588630ca6))))) (q (q (q (q (w 0x18c02684c2815f 0x52c2c6817b0b92 0x138c12585c30b32 0x20b413685f305da) (w 0x19dc37d898313be 0x214c41584fb0dd2 0x193441d86570bae 0x1b9c05386e110c6)) (q (w 0x2bc42186e50592 0x218c32b885309f6 0x1bb40d981ab003e 0x29c37086f9046a) (w 0x1b7437683f50dce 0x13d42068200809b 0x15142098633093a 0x90c2718895015a))) (q (q (w 0xb2437d826b04d2 0x20ec27d88a90de6 0x1b94236801f0c9a 0x195c429804d1142) (w 0x13605386e110c6 0x193441d88d30a89 0x214c27d826b09c6 0x162a057c8630cae)) (q (w 0x80437a801b07d2 0x1ba433b84f50cfa 0x9a423688a90de6 0x9ac12582490486) (w 0x2bc37d853309f6 0x195c42988a10dca 0x1b72057c6e110c6 0x7c02680af035e)))) (q (q (q (w 0xfe200fc0a70dc2 0x19a026c5af016e 0x257c02840a78462 0x227c0d981ab12ba) (w 0x2be03086f880a3 0x2de18481550791 0xdda083c25709e9 0xc84370885d015e)) (q (w 0x13dc431864d1076 0x212c36e40af803e 0x4fe431865710a6 0x6c442f81ef0505) (w 0xd1c44683f706a2 0xdf44358413084e 0x1ed444b89df093a 0x4fc15d86e50df2))) (q (q (w 0x20b413580ad034e 0x214c37486e3048a 0x218c326883b0cae 0xff427b88a90de6) (w 0x4fe05788a3003e 0x6c40aac4310691 0xc6c2ba807f08a6 0x60409f830d08ea)) (q (w 0x11b445486f313de 0x4fe451801f07fa 0x151437288490111 0x147429c85370a6a) (w 0x193441d80af027e 0x13dc45486f310c6 0x104c44688aa8113 0x214c4308897015a)))))))) (q (q (q (q (q (q (w 0x218c326883b0cae 0x2be37288a90de6 0x227400f88d30331 0x193441d80890dfa) (w 0xaea09fc4f710c6 0x4fc37080af11a6 0x7c04486fd113a 0x13dc431864d1076)) (q (w 0x2241a986fa8113 0x13ec46040af803e 0x6561fd8140827f 0x68c10f41b187e2) (w 0x77e09f86dc8347 0x22437d82bf003d 0x25ac0ef86e083db 0x1bec05781ed0dca))) (q (q (w 0x214c00f83210112 0x3fa00fc8630cae 0x7a02ac05500de 0xf9c3e8408985be) (w 0x10cc34280af8ff6 0x187446287f30f52 0x89c11683b281ff 0x1b6a0efc4f70ca2)) (q (w 0xb3c3cf41ed9166 0x1ea400f810d03df 0x26c1618788843f 0x3fc40385dd0f7e) (w 0x7bc10f8771003e 0x13dc0ba41ef803e 0x201c2ee864d1076 0x66415c878901fe)))) (q (q (q (w 0x1ad4313880482eb 0x1e7c2ee84f70f7e 0x7bc07f880702ea 0x1b6c3118804843f) (w 0x1e7c10f8771021a 0x195c41581ef02ea 0x1c7407f88070bba 0x20ec0b1880481ff)) (q (w 0x177432b864d10a6 0x1d5c27d87bf0d6a 0x133c164410d81fe 0x11ac4ae82150f12) (w 0x175c415898300b6 0x214c3df86b50762 0x13ec005851b0cae 0x43440380ff0eae))) (q (q (w 0x4341a9880682c7 0x230415f878882eb 0x146c32b885302ea 0x3fc3ab84fb0016) (w 0x1e7a086c10d100e 0x436402810d02c6 0x30e27f88150185 0x23ca0b1c39f0751)) (q (w 0x20120bac22f094a 0x274c16941ef8182 0x3fc3ab801f100a 0x7b41dc821c843f) (w 0x7c3cf821f100e 0xd4c3cf41ed821a 0x133c01f87888463 0x7b41508231027e))))) (q (q (q (q (w 0x146c32b88530bae 0x13ec10f8807100a 0x3fc3ab800b0f3e 0x79a01fc10d0ee2) (w 0x26440ed82151296 0x260c195884b0166 0x6bc41588530bae 0x1ad41cc8501045a)) (q (w 0x1404402800b0f7e 0xe620f3c0ff0eae 0x40400581e700fa 0x3fc3ab8501045a) (w 0x2ba0f3c10d007e 0x7c0f387f31122 0x274c40340af821a 0x2bc40280ff0eae))) (q (q (w 0x21dc30c8656815f 0xb7c40341e78a36 0x277c26c85ae83db 0x21dc4c188070296) (w 0xb1c3c4895d05be 0x7c3df86b50102 0x195c41582350202 0x13ec28d864d1076)) (q (w 0x87e07f87570016 0x7ae0e781eb0349 0x1fc118c0f30b4d 0x260c173821f03d6) (w 0x214c45081a71056 0x201427d851b0cae 0x87e07f87570016 0x24c2c583bb03d9)))) (q (q (q (w 0x6cc0d5821f0c52 0x1efc35a88a1122e 0x4144298101003e 0x13ec005851b0cae) (w 0x1e22082c0ff0eae 0x7c08281ed858e 0x12741a5806a820b 0x1ad41dd87b50fe6)) (q (w 0x20ec07f87570f7e 0x41416387890c9a 0x13ec28d82df100e 0x7c07f87570016) (w 0x30641d80c080d7 0x4343b880af00d5 0x1ec032406b807e 0x205441d890713be))) (q (q (w 0x13fc11a81770bfa 0x2be02881ec80cb 0x13fc40a864d00b1 0x3fc3ab82df100e) (w 0x1efc35a80ae820b 0x1d5c16f880709fe 0x9ec02c40af81fe 0x201c27f80af0bfe)) (q (w 0x16607f875705be 0x7c02c8105003d 0x1e24005813c80b3 0x2be07f87570596) (w 0x8142a4837f084d 0x148c29085df0cc6 0x17dc07085e90b3a 0x132070c4a509fe)))))) (q (q (q (q (q (w 0x2674101816b0422 0x214c2f088090ca2 0x138c2a286671056 0x13fc252806501c2) (w 0x1640d780af100e 0x1b6c1f78805046a 0x43400f803f00d6 0x3fc3ab87bf0d6a)) (q (w 0x13621a801e807f 0x212201fc03f0e39 0x219c4e58629080a 0xfc421a88fd079a) (w 0x162c04c8093038e 0x1efc35a80c3003e 0x192c41a81010016 0x69c224864d0bae))) (q (q (w 0x91413581ab0366 0x195c429882d015a 0x13ec01f82810b52 0x1c741dc80ff0eae) (w 0x1fca02cc7d1100a 0x1efc35a805903de 0x214c27d864d1076 0xfc14085a90cae)) (q (w 0x16607f87570e3a 0x1ad403b82c90f11 0xfc07f87570f7e 0x1940d8879e80cb) (w 0x1644038153000e 0x1d5c27d87290fa2 0x282438e803f01fe 0xb4c00f403f8f52)))) (q (q (q (w 0xefc17982fe80b3 0x7a032c83f0152 0x61c00f406b81a6 0x2661af85da8127) (w 0x23d417084590029 0x255a057c51104b2 0x90421a40d38626 0xeac00f80dd078e)) (q (w 0x1c32070c5b70e26 0x41638a80ff87ce 0x206c43a40e181c2 0x16dc389888d0826) (w 0x1f5435d410d89ee 0x1c5408680d9027b 0x3fe2db871301fe 0x1c0c35d85d30e29))) (q (q (w 0x13dc4f183f307ca 0x5ae1fa86ba821b 0xeac423870d01ee 0xfc38a870308aa) (w 0x3fc28285070a12 0x3842db8713021a 0x10cc342813c81c3 0x16dc38980e10e36)) (q (w 0x289a070c241020a 0x1ec42b380ff81de 0x1f5435d80d9053e 0x1c1412a85b70e26) (w 0x143c01f410d81c2 0xbd431688ea827b 0x2bc48c803f0896 0xe1c1f3871501e2))))) (q (w 0x1c6c42783af0792 0x1c340708705058a 0x36408687030a12 0x1c62057c5b70e26) (w 0x9627b82f5004a 0xf2445781070629 0x3641d5851101e3 0x2ef))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,138546988621889),(1,130306758541356),(2,4259869748676089639589028280855962115845038086),(3,2072827),(5,974901),(6,128657491853445),(7,35061284031810040058257414),(8,13577312605486161723409),(9,1139527266104901728),(10,128657491853459),(11,128657491853475),(12,89070240825456),(14,140751716917332),(15,1277980),(16,1333091880732508165),(18,4686035980413466681384),(19,126033652970105136648265733),(20,828762947488833689),(21,95668317380752),(23,130306758959148),(24,139104731414706),(25,108314177724565),(26,7933059324530757148768),(27,25233973373),(28,1153038065322328129),(31,2080894),(32,3691421716),(33,11363716797201985544217),(34,9335106463470901100640),(35,9334782164709875376193),(37,824258248752439443),(38,121510329843740),(39,61146779985808456498689081386278780934),(40,53175367100776598419217194422655721478),(41,7859141725702904225925),(42,7859263334987336851588),(43,52174774864004437486456014873999548422),(44,12952371228),(45,1441214007527940128),(46,112710479093804),(47,1711436585461522509),(48,14020088509751938736173),(50,63144820480376745336841825426159673350),(51,2535593388460983907129252750139398),(52,75566940523918666772398258),(53,117108257234972),(54,128657491853464),(57,517280375533252620425967817564484735836166),(58,64381277328689901643726876),(59,2435262984144724336646),(61,1711436585461620813),(62,8782521062515716226389001617244184),(63,11678236816),(65,7646777939741754849287808460595206),(67,113945944268946835436380166),(68,16978903068),(69,9076622342512979394708),(70,628940038920796285070933737568),(71,531488532066713632),(72,1153043565162668128),(73,88520954478620),(74,285875021662394690076042322473761576988507564442558470),(75,284378443963218011103814658965887339681109149634174982),(76,1346634568740470850),(77,13909408017818669506615),(78,139098422247448),(79,20771581038269962315563616968313815046),(80,6641634096640846635140),(81,119859250946199),(83,309520677302366199600738836486),(84,1711436585461456925),(85,14228553780),(87,815235655059120168),(89,169330495365139),(91,7859195787042388091028),(92,116558433779785),(94,1053962173800874068),(96,69292256571966737429062414655482568710),(97,1032479775865131533801154125830),(98,3557179412),(99,824258248282677313),(102,532378599203199508167630536852),(103,7047484989208865742996),(105,9408807854328375582873),(106,968375087236669593),(109,9445723878068265255008),(111,9298212967625759424557),(112,99510164873256),(113,4685995444718151245865),(115,17247936584),(117,14456693229382109350876470473903882244),(118,237713202851810119553489494034),(120,619044376439855267981894516882),(122,14228652096),(124,122060220588179),(125,100615515463704),(126,819742003801809042),(127,6789226061979496636548),(129,4279937393164946939929),(130,1753128),(131,1126035160867184803),(132,9076667383459068944550),(133,1126035160867233955),(134,100617461178408),(135,1139528917520392349),(136,101167352012950),(137,140200686117008),(139,64684320570941040716038280),(140,562996686625366045),(142,311979932621640288056757059590),(143,1062966624209264821),(146,12886376560),(147,1441214009675620369),(151,1245296),(152,1441187618846335024),(154,13909417024467765731357),(155,68726724976695),(156,1139527817807282333),(158,2023550),(159,1387141124380270633),(160,9445872513899808071776),(161,106115691372688),(163,96725650673923516201844767),(164,12148056108),(166,69826572361793),(167,9445881521097653338208),(168,115464000900497403604779039),(169,16980484140),(170,9445692345170600796256),(171,105563317854232),(173,83571407069208),(174,122609909063777),(176,74356870952116174965637269),(177,37783101264017566357364777),(178,64986884076261718724296848),(181,10201145384),(182,29318849445604010991304737),(186,111225787599524400567001129),(187,77078245340860494684299410),(190,1396146124611698710),(191,88521357598816),(192,106114550341728),(194,16980025388),(197,95668317397088),(198,106113677860960),(199,1153060609606656096),(200,9445881521098995720288),(201,7121271958905895845984),(202,9335178530960543588448),(203,65804534449286663066529315711162122246),(204,12953493548),(205,990909029164687513),(206,2535593389368748182996500254793734),(208,9076757466447672205490),(209,105015374340141),(212,10920720216006859235363),(214,37726371519693595086924354624347808387338218815492),(218,8377244292653982385608361410781239),(219,12147990572),(220,64079857665635676354281556),(221,11074297900),(223,1157564202656464920),(224,11074052140),(226,8634058123377103904813),(229,11437512782895236112425),(230,13577312604386650095633),(234,12215214247),(235,3501389877225516240667385718849260093448437764),(236,1711436585461579821),(238,139104127508693),(239,63144820480371001205200203911025467398),(241,13909984572582438748201),(242,11363757361484469215273),(243,2393611564336629281925559201529880),(245,6752310067929642459180),(248,129205167022124),(249,1058448727910678691),(250,837765199679471661),(251,1053937981793255469),(252,1053944579064422445),(253,74357608821868127157780643),(254,77682818922113500891840557),(255,112710814679172),(256,117112149655684),(259,116009349562500),(260,1126035161202729107),(261,66498779337634893142360215),(262,1058461373703839922),(263,13909417057453584425007),(265,1126018118436970659),(267,968374537346556052),(269,64987621946024666032447634),(270,139098757693504),(272,116010624786578),(273,860285397108031651),(274,864793395117391917),(275,1441187618577834029),(276,1441221704109383721),(277,500914421684364635552825812526881172553734),(280,855784545454383257),(281,1441187617638162449),(284,12080291892),(285,563014831117393949),(286,106114751537196),(287,97318457180205),(288,794664),(295,12885614656),(296,128657491853397),(306,619044377214654560521313239220),(308,169328347742228),(311,117661971939401),(312,76170960707363512788156512),(313,34154847867463557793947673),(315,129203489095812),(316,684579032150540312),(317,3449209),(319,1067472970534256684),(325,9408839397670125191322),(327,869295344202227862),(328,9740317733277711540228),(331,120407396073604),(332,14020097521897922011165),(339,138003005087931),(343,69827377897517),(344,1139527816598519863),(345,14362091560),(346,8782597830212435811964075500609542),(349,12953542700),(352,12550840364),(355,12550643756),(356,16980074540),(358,119859922100268),(362,140751716122676),(364,1135009372759621677),(365,1135012671697158189),(369,139104127393836),(370,15906480172),(376,38387674714662890138673158),(379,959366237305085976),(381,4237642536536601742835864697843975855964127256),(384,29016544167688114276597769),(385,311979932621640291905047756806),(386,124829523934498704933216311),(388,869295345544495252),(389,25233956917),(394,108312768168068),(395,1769972933713297474),(398,113945944534687251467608119),(401,106114751643692),(403,990909028895981632),(404,12886147136),(407,1067472971339661356),(408,9408807860375689306208),(414,120409074065540),(415,109412279795844),(416,9224480020230516654212),(418,1053962173263855674),(422,116561924366468),(423,1139527266104672314),(424,1753287),(425,16980123692),(427,562986241667588151),(428,4685995474405770641449),(429,1139541012483932287),(430,116561118486613),(432,954825249047191601),(433,959367887847719060),(434,403600492662010000414735384580),(435,869297540003405865),(436,12080840756),(437,4686035995256739479588),(438,869295345343078544),(439,129203690422316),(440,1414200105942573098),(441,1053963273715228876),(444,911225422852347120575190532112),(445,1148547112025866418),(448,126941195970631135958433804),(449,116561118691455),(450,7859258820392391950468),(452,954865387664564289),(453,237708969987889299084955287558),(454,120960574963845),(455,1139527813981954144),(456,7121271958906030162016),(457,140204578537635),(458,1736801),(459,14228553845),(464,7084360440960562659373),(465,137453047832757),(466,13577366650333440639021),(467,14027423888),(472,983017482760644156532189274118),(474,9224371956933029175443),(475,990910129817010329),(479,517282369375246297799408233886152309055494),(480,15906725932),(488,139104127639596),(490,562996686960893996),(491,531488531261194260),(493,108314177724548),(494,864753254150807593),(495,117111747010604),(508,1783450743219552262),(509,141304224292960),(510,141304358510688),(512,70730277974230968298520620),(513,131403116503085),(514,8670771446647633502252),(515,1720444884227678255),(516,8117526774613701574788),(517,11879571501),(518,129756667355180),(522,141304359002208),(523,1441214007527841809),(524,1711436585662898205),(525,9224444023324233981996),(527,208915598630997),(532,121510733455456),(533,139103053766752),(536,121510330736736),(537,139103053717600),(538,121510330343520),(539,139103053652064),(540,121509793472608),(541,139103053258848),(545,1736816),(546,9298154428527721807969),(547,106107704393772),(548,11363716797201985675305),(550,4353954054690518179881),(551,1648386740300103726),(552,122610245099616),(553,140202699612256),(554,140202699579488),(555,140202699120736),(557,1004422578033639521),(559,970641707263649770357148221446),(560,12080619637),(561,1703885830812074789711195846787076),(562,206725232697369),(563,25233883191),(564,141302211256416),(567,1387177408666705956),(568,1153043565162791008),(569,9445732885816805687392),(571,1153042464845856864),(584,4685995448016820412441),(586,1720444884026351671),(608,1441205211435065375),(609,89471357580218671389024264),(611,1396185707433091094),(614,139654017663150),(615,10920981427534025793574),(620,517249969057436202079216338123522926837766),(623,27918311477),(624,837769594772398143),(627,20273120547284908781240661789001556009),(630,93699683926294667008131127),(638,8458074323887858559728348909871110),(645,1657456062096048176),(659,3691421732),(660,2535580994855011665048015061884934),(676,208915598770268),(678,3383679),(679,959367887847719065),(681,6678451021945131532360),(690,828761848245592211),(693,12214607926),(695,57732997103667067967709332),(699,1153061708313116862),(700,208915733127260),(702,124829523920987902293008439),(705,262470491963644309505084358662),(707,141304291393633),(710,14499438098204019703812),(713,53171270007002193249724695823788670982),(717,517249969260299919450950934103286018719750),(719,3481897),(720,138552827412577),(722,3252489),(726,980545228758551464768329465862),(727,237698391407338813264566026246),(728,141304157175905),(730,3383611),(731,696360),(733,837738257482989613),(739,16912449621),(741,3252519),(744,1337638912277274646),(746,8117526748223207784580),(747,3547433),(748,6491133682618564365657779818700806),(754,9224480051020600803506),(755,990909030104211618),(758,1108003720128938134),(759,1126020867551830197),(760,8523849836),(762,517282369375147248391350043935178219560966),(769,21542912116),(770,135255903879334),(771,162735304744967),(772,3514697),(774,262470491963644302907209203716),(776,3481969),(778,1139532766214004890),(780,8782521062515531727418118790938648),(781,128657491853384),(784,89070240825416),(787,7646777940649519125155056166608902),(798,810737003167514676),(799,864780198695960640),(804,1134996176338190460),(813,954852191243370580),(815,7464558159130790783854954009985072),(816,990909030104055965),(820,124828453883730841331204163),(824,28253855797),(826,102816350765168),(828,1441187619047579689),(830,137453383622834),(832,1396149973036736550),(834,990910129817165977),(836,4686036008451751551035),(840,10920981438528873611281),(846,3959857172),(847,990909028023566469),(855,1126035160867201187),(857,137453047832739),(859,4353954051391379316777),(871,7084364964907732607040),(885,14227873876),(904,11363716813694794375197),(933,1062971022390223012),(943,1245281),(955,837758600931737658),(979,1753240),(982,12215058486),(984,100617461899397),(1024,959382182505422995),(1028,1441214007528112173),(1030,1753185),(1033,100065961246871),(1034,3416373),(1035,3088693),(1038,68727664984172),(1039,1711436585663037499),(1040,917589),(1041,16912908405),(1043,864796144299327633),(1044,16980598910),(1045,3547457),(1050,3383607),(1052,1126035161471213715),(1053,3416445),(1054,3121473),(1055,1441214007528054831),(1059,1148539965200285846),(1060,128657491927237),(1061,11363716796102272720937),(1063,120960574496915),(1064,1108007568553976006),(1065,3547445),(1068,16912449633),(1072,1387177408666705940),(1074,959366236768223379),(1075,120960977641620),(1078,124830888606245643549696050),(1079,16912392245),(1081,117659824562228),(1082,1711436585662906427),(1083,531488532066598944),(1085,14362771575),(1089,9076667381809868628118),(1092,7932928714643803938964),(1093,117112082571412),(1094,120960709206164),(1097,12080390196),(1099,1711436584052023349),(1100,855784546461073558),(1103,1387172460864380964),(1104,169328750534692),(1106,25233973364),(1107,120960574963917),(1111,117112082473093),(1112,1441221704109449264),(1115,9297983254902872915992),(1116,1396215947962236935),(1119,11364032118999117897764),(1120,11363716799401008930857),(1126,1441187619047448601),(1130,4362477613),(1131,116556756066369),(1132,117111143162004),(1142,138003474981051),(1144,27918254196),(1146,1108007568553484435),(1148,14362787959),(1149,25233956982),(1150,120960574496901),(1152,138003474981012),(1153,1711437685778710620),(1156,1396185707433091110),(1158,38387674710155991842005017),(1162,12885598272),(1163,63775634268180),(1164,122060220809366),(1165,12214509622),(1166,1245269),(1167,12482945082),(1169,1108005918950777010),(1170,9408965512754416566462),(1171,11437841578103627202582),(1175,855785096552530070),(1178,9297974263098257735804),(1180,1053962173263904832),(1181,1053962173263806516),(1182,89464679944430731848351769),(1183,1053962173263822902),(1184,1108014715043799218),(1188,11806488200064876650521),(1190,128657491853352),(1191,115457101795695840444555323),(1193,15237560108917600051250),(1197,141300130111585),(1198,1441187618846269481),(1206,124828306039557326075617339),(1211,64079820677573586363383892),(1213,100067638698036),(1214,128657491853424),(1217,1441214007528112169),(1220,1736856),(1221,1135035763589218428),(1223,138552693424252),(1226,207266331328604),(1227,12885696576),(1228,1736729),(1232,65304572562313955316702037084163162118),(1233,11806425167262682259485),(1243,9297978736455878959163),(1250,12483043386),(1251,12483207226),(1253,120960574709908),(1254,102266795630643),(1257,563012079385419817),(1259,120960709206212),(1260,837760250198573100),(1262,940927525004258135419468030002),(1263,1711436585663078507),(1268,68727396466747),(1272,1711436585662947419),(1280,968391031162069145),(1294,14020097521899197571117),(1297,9076626847213796245663),(1298,9076667381809868628134),(1299,828746454143238276),(1300,7859258840735706144921),(1302,9445872506202085826686),(1303,74356059205296692592320662),(1304,119988322805682997972582406),(1311,1878069770264682516),(1312,208915598860396),(1315,98960409002033),(1317,1697919186288230441),(1335,1387137825308483604),(1337,824258248618221716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369363 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e40bb83e70e29 0x1c4c0578025007e 0xb1438d82c10b6e 0x1c0c38680e10e0a) (w 0x96386816b021a 0xfd438a80350d75 0x1c341f8870d07ce 0x16dc38980250e0e)) (q (w 0x1d9c0a6876c804b 0x2c4bd40358eb6 0x1cf41d08754815f 0x436172800c81c3) (w 0x5ae005850d0e79 0x1e6a0bac1750f35 0x1e720bbc22d07ba 0x22ba0bac78f02ea))) (q (q (w 0x171c3f8418789e6 0x7b625287528363 0x7be38989d30fdd 0xf32101c3670a15) (w 0xe43ca4205886a 0x87e12880bc8423 0xaa128c91b0ecd 0xae149829503a6)) (q (w 0x262136c45108e1 0xaac15681e90246 0x2d4026888c8133 0x4043d34123815a) (w 0x64629a819083d3 0x44c0c084cb0aed 0x2461fe809108e2 0x24421484310c35)))) (q (q (q (w 0x7a422a89990322 0x2461fa83f307fa 0x57c14680a501f9 0x198c13d8464814b) (w 0x13dc01f890301fb 0xbf42be41138122 0xfd408987ce82bf 0x266421981138826)) (q (w 0x3f42bc418187e6 0x6f424281fa8323 0xda20f4c38d0812 0x2b40f48283922e) (w 0x13c429d89010ef2 0x266427b85150756 0x19f20f4c10107ea 0xeac446838d0142))) (q (q (w 0x4040f480a18bde 0xa3609981811332 0xfcc14680db0c35 0xa0a06dc18107ea) (w 0x13dc06d801f01ba 0x23b400387790f9e 0x4040c08901015a 0x229a06dc99907ea)) (q (w 0xfcc06d81818862 0x1f3a06dc9990756 0xfcc06d83fb03d2 0x1840cc41e987ea) (w 0xf6410580fd00c3 0x1de40f4861b08a2 0x1f3c073851511da 0xfec3e681810266))))) (q (q (q (q (w 0xfd4080809101b6 0x3f61f989990756 0xfc07e84130321 0x36c1fd87cf0122) (w 0x178a07ec3f507e6 0x1de2141c86102be 0x3741b4828311da 0xeac21a8901015a)) (q (w 0x21442348900851b 0xa3400f80fd02c2 0xfd41f983fb0f9e 0xfc27489990756) (w 0x3f608087ad0122 0x58448080070225 0xeac08080fd01b6 0x223206dc4e91332))) (q (q (w 0xfcc0c040dd81ba 0x4043d389990756 0xb9c20a814e81fb 0x1eb42488103007e) (w 0xda410e84fb0426 0xfbc1f98139021e 0x266408087a70756 0x404050410f800e)) (q (w 0x1e9c08780070866 0x43e1f989990202 0x7a43bc890d0f1d 0xfc30d84f5041a) (w 0x3e42f6845508a2 0x18841b4820b003e 0xf142f386610066 0xeac1f9888d071a)))) (q (q (q (w 0x1f3c27b80fd1332 0x4043d38519021e 0xa9c48b877881f3 0xfcc10983c50246) (w 0x4043d389990756 0x43c3e780f909ee 0x43c01b87ce8227 0x1e3c03087cc8273)) (q (w 0x1934415883b1292 0x1de427b81390cae 0x146407c86af054e 0x37400f83ab078a) (w 0x4043d3811306d2 0x18608787cf1332 0x18401f83930d65 0x1e9c4cc83ab01f2))) (q (q (w 0xda2030c0fd0202 0x24942f782e70206 0x204c145861b0a6a 0x144422a88470f1e) (w 0x26641d583f30122 0x1f3c27b80fd0f4e 0x40403087ad021e 0x1e9c06d80a081f3)) (q (w 0x3e401f84910f1e 0x13dc08080610f5a 0x2864cc810f0f9e 0x40e1d581230505) (w 0x1454050810b0cc1 0x40c3bc80db0756 0xfc27b84910f1e 0x43c3e787ad01f2)))))) (q (q (q (q (q (w 0xfcc03081010f4e 0x36c2f740a19332 0x1e9c050836900c2 0x23a06dc9990202) (w 0x36c3c782f502de 0x2841b480dd003e 0x1eb428480f9007e 0x4043d3899900c2)) (q (w 0x18608787cf09ee 0xbd4481883d1199 0x294492408f89ee 0x1154423853506f6) (w 0x2502050c3ab0a22 0x14644a4877904b6 0x23c33387611056 0x404050803f1206))) (q (q (w 0x4043d384f70756 0x186c209810f0f9e 0x10d400f80fd0852 0x23e1f9899900c2) (w 0x104c08781910f9d 0x23c3c78091007e 0x7943e6406180c2 0x1012047c70d0576)) (q (w 0x213c100840103a2 0x104c47e89cb078e 0x2441de87c68123 0x11bc09f80ad034e) (w 0x23c3bc889710c2 0x20ec32b88530e1a 0x18436580370c9a 0x91404a8860811f)))) (q (q (q (w 0x153432b8853088e 0xdc32588350b6a 0x23c3b086970f42 0x195c42984fb0892) (w 0x1c340478761006e 0xb446c408f8e8e 0xa84029811b06da 0x61c1b6402d81ae)) (q (w 0x6d2048c02d0312 0x11204ac4eb0a56 0x2860a084b5095e 0x240a052c42f003d) (w 0x96c49140db8826 0x3bc1968a2e81bb 0x2fc2118a3e81f3 0x364151836281fb))) (q (q (w 0x43e0ea849a8207 0x7a089c3c10819 0x71c44c411b859e 0x4e60a48a728247) (w 0xf1a0a7c83b10e9 0x2320b0c3ad0852 0x115401f408d882a 0x1861fa806082df)) (q (w 0x254a0c3c21507f1 0x13fc0058525048e 0xc9411a87ee8323 0x146c1fa80e6836b) (w 0x8440da85ff04f6 0x1dfc17785050642 0x11a0dac2a90e26 0x145c07b88f50222))))) (q (q (q (q (w 0x1fac1f380e683cb 0x79614f87b103ca 0xd426383cf01d9 0xb7400f812103ca) (w 0xc841548211037e 0x54415683ff0896 0x9ec4a788a509ba 0x17fc41a85b50a9a)) (q (w 0x8d41c483250bf6 0x14143f781b50e26 0xaa4177852b0fe2 0xaa4108855b0b0e) (w 0x1fc41a780358642 0x486165801e81db 0xe5c28d8657056a 0x1eac35080ed0e9a))) (q (q (w 0xd43bf87f10a0a 0x3b60f8849a806b 0x7a01ac0350e25 0xbe41df8151858e) (w 0x20ac41d8361064a 0x195c326820f094a 0x161401c88fb103a 0x156c3d586a10642)) (q (w 0x147c27b85410a0a 0x9aa01ac443006a 0xb520dac26908c6 0x48c34841bf882a) (w 0x1440a285af0146 0x214c2eb805d0872 0x59c0a582eb1056 0x27c32b80ad003e)))) (q (q (q (w 0x91c48b852910ee 0x13dc005830b13a6 0x25da02ec23506ea 0x1ec4149829503a2) (w 0x1743a680b9053e 0x1a841ab87670e26 0x1dfc278850f0f56 0x1fc429a8537017a)) (q (w 0x844221856d000e 0xc8401a803f0a72 0x14e410885b10f8e 0xd401f8321000e) (w 0x5a41d8818680bb 0x1f433c81db082e 0x195c41588530bae 0x6bc28d887707ea))) (q (q (w 0x28e11a800b09f6 0x1d9c36883310fd5 0x19c23383f50a0e 0x10543f884f70106) (w 0x1eac35080a305aa 0x2e611a8035007e 0x23ec27d81bf0fe1 0xcc43b3850908ce)) (q (w 0xfd41f386d10fd6 0x8aa05ec035007e 0x15ec41f8065097e 0x1a8419884550ece) (w 0xd401f850f0f56 0x9bc36884f700ba 0x20ec3298611046a 0x260c0a582e70c9a))))))) (q (q (q (q (q (q (w 0x2f432b882b00b6 0x1f1c37584430e26 0xe2032c7c707ea 0x1943f884150592) (w 0x1bac22187c70172 0x1963898035007e 0xb5401c80a30591 0xfc3d586a1082a)) (q (w 0x12042bd4039806a 0x195c415898305ce 0xd4422a850f0616 0x1c4c01c87f100ca) (w 0xd401f805d0886 0x1d3205cc7c70dd6 0x1d9a05cc0b90582 0xfd423386d101a6))) (q (q (w 0x2e405180830e9a 0x1941a887ab0d42 0x1c4c01c87f109ee 0x1bac01a803f0886) (w 0x1ec40dc40838f8e 0xf4c4cc86d1053e 0xd4428782090746 0x1dfc1ab876700ca)) (q (w 0xe43f887ab0106 0x17437584430e26 0x28e3e38035007e 0x144173838b0cbd) (w 0x184404f814712ba 0x128c2da882b10a6 0x207432586570ca6 0xc2c123852910ee)))) (q (q (q (w 0x1494051874d0016 0x1fc427b80830efe 0x1941a884550072 0x1bac2218713046a) (w 0x143c3d586a10f8e 0xd602e8035007e 0x7a01cc22d00cd 0x8b403e40518586)) (q (w 0x1961f5803480bb 0xec01e817d0d0d 0x1e40fb82b68077 0xfa01ec45b02ba) (w 0x19404e4067882a 0x1b203cc03507de 0xfa036c2e50782 0x81400f407d88a6))) (q (q (w 0x13fc40a80c08107 0x2e610088008147 0x99205ec0c901fd 0x3062ac82c9086e) (w 0x1c6c38483570e09 0x3fe209854881a7 0xd2091c0350f29 0x804204414591ae)) (q (w 0x5760dd81ea828f 0x20e2076c53b01d9 0x1404388417d8a7a 0x6e627d884a830f) (w 0x282015c5170055 0xebc20040a1800e 0x7961dc81fc837f 0x11da004c0090179))))) (q (q (q (q (w 0x13042d6408d811a 0x176030805c817b 0x1ca0f4c50d0609 0x14e401f407389fe) (w 0x7c6289803e83d7 0xfa0fbc511007d 0x14dc01f41fd8a6a 0x82e2bf803e840b)) (q (w 0xfa106c313007d 0xc1c01f420f861a 0x84e265803e8423 0xfa10ac459007d) (w 0xc3c01f421d8632 0x9be188803e8457 0xfa141c4c9007d 0x115c01f428b87fa))) (q (q (w 0xa9e2bb803e851b 0xfa155c573007d 0x15c401f42ad8aea 0xfe2bd803e8587) (w 0x14fa163c55b0999 0x156c18f42cb8ab6 0xb4e21f801e859f 0x7a068c0d1003d)) (q (w 0xb5c00f40cb8196 0xaf615e801e85af 0x7a16ec441003d 0x10ec00f41838306) (w 0x7e0db801e85bf 0x4b2094c1330251 0x4cc095412d8266 0x6de09982d88257)))) (q (q (q (w 0xb6a16cc1330889 0x4cc11242db8266 0x6b64a981ac8267 0xb0c244816f06a1) (w 0x1ac04142258506 0xb8610682aa8107 0x219a175c12b056d 0x1a743b940a5814a)) (q (w 0x2232176c1af0592 0x48c20982ef80d6 0x193406180a3147e 0x1a3c176879d11f6) (w 0x93c3cb800b0f16 0x93e27d800b07ae 0x93c0568433064d 0x106c241840485db))) (q (q (w 0xcbc31f836f05f3 0x272c48088fd1092 0x13404180a5109e 0x274c47d864d0186) (w 0x1e2c34782ed0f3a 0x265c12780ad0016 0xbb60d78088814b 0x1932158c2b10eb5)) (q (w 0x28e00588fb0146 0x9ac12381210ee5 0x2c28d865710a6 0x28c3ce82ed09f6) (w 0x93c0528123017e 0xf1a052c78b0d1e 0x1e6a127c06b009a 0x2462052c329014a)))))) (q (q (q (q (q (w 0xb3a135c3ab02de 0x88e1498a230446 0x23f43a7833d0cf9 0xd4216836907ce) (w 0x1d1c3a98533029a 0xbfe0e981f485db 0xc160f8820f0559 0x8ae137822b00fd)) (q (w 0x5c00a82070709 0x81e21480d9001a 0x1fe2183c13d0555 0x7c4170430d87ce) (w 0x5bc0fb885085c3 0x5bc0fb82c2861f 0x8140fe861a8623 0xc664ca851a8627))) (q (q (w 0xd60ad83ef0069 0x195a052c0a50e0d 0xad430c415b856a 0x83c14583328637) (w 0xf8404887f0863f 0x404147818d116e 0xdb412e825f0c92 0xccc109823e851f)) (q (w 0xb40d8423f8556 0x97412f8649051e 0x216418f428f86da 0xa841478189047a) (w 0xcc60fe8848864f 0xa0c0fe810f0911 0x13b42b1433d827a 0xa1c072826b0a56)))) (q (q (q (w 0x98431e42878486 0x1edc1ab434784c6 0x26dc3c343498eda 0x9c62148270869f) (w 0x24d21a4c3490f09 0x7c4155425984b2 0xeb449d435f841e 0x1fc10e802a86c3)) (q (w 0x100c149402b8306 0x7c410682948307 0xd8e03e8304843b 0x9b6215818d04d9) (w 0x6e21b3c2110555 0x4a21b7c8a5102e 0x268a1bac47102fe 0xc2a1bbc00b0c06))) (q (q (w 0x30c326437b9496 0x3dc135437d8616 0x62e109818a86ff 0x2c15a865711f5) (w 0x20ac30c832a870f 0xb860f582e08657 0xe2643d837f015d 0x89609e81fd0449)) (q (w 0x1b620f3c23503cd 0xd4419e4393813a 0x8340c182b68733 0x60e0f881eb05c2) (w 0xdd2103c431040d 0x1f430a8433071e 0xb8c1e882c9008a 0x11641480670282))))) (q (q (q (q (w 0x3640fe82071201 0x4f4115823e8283 0xd8c077812a840f 0x7ac12d88830306) (w 0xccc0f881b70816 0xa2c0c682a1041e 0x10a4141897c8257 0x60e15384710862)) (q (w 0x4f40fe82830555 0x1fe41f387ce836f 0x9c423841f182de 0x13c418241f183e2) (w 0x1042115c36d051a 0xeb40b083b50252 0xc1a11fc2050852 0xeac30242138426))) (q (q (w 0x3b614180ec84e3 0xd9a153c0fb0d81 0x80e09e820303d6 0xaae06480d70c79) (w 0xab2153c509054d 0x7de0fb8205042a 0xf9408a80f70e9d 0x125424981d6856f)) (q (w 0x75e12682fd06e2 0xe02171c1d10211 0x275a183c421073a 0xe42019c9cb0066) (w 0x3aa064c0c901de 0x8dc0e640e981d2 0x736088855281d7 0x42204cc1c90131)))) (q (q (q (w 0x94c0a18165039e 0x6643aa41438a32 0x24088821a82cb 0x19f2088c2a101ee) (w 0xe3439f834711da 0xd1a0e4c3ab03d2 0x10a449d89410226 0x14540e481810e7e)) (q (w 0x19f20e4c3ab03d2 0x1a20e7c25503d6 0x81403e8429075a 0x7241f3874e80d3) (w 0x224c3a388fb0c96 0x8920e4c0af0e7a 0x212419e821b890a 0x7f400a423788fe))) (q (q (w 0x80431e84f50302 0x9fc20682370376 0x8da00ac13d00d2 0x11c4155807d0376) (w 0x21d424e84131396 0x22bc1a3873f103e 0x193441d801509e6 0x224c0c6828b11f6)) (q (w 0x23a00ac0af0392 0xf9c3a341c987e2 0x7b42f842ab8e9e 0x184410141ed802a) (w 0x23ec09b86530e7e 0xa2c3808753094a 0x1cf400a81ed1126 0x189c0a84015815e)))))))) (q (q (q (q (q (q (q (w 0x23ec1ab873f024a 0x2bc00a874101c2 0x1a0c35f873d08c2 0x287436b401580c2) (w 0x13dc233864d1076 0x80444541ed8d82 0x153c0e18203837a 0x6640f680d90546)) (q (w 0x1b0a0f6c01500c2 0x1b5c25281370572 0xc621a3c6c10332 0x142415c823b0b76) (w 0xd9e20e819909ee 0x1c0c3b081630ed9 0x66408d841d06ce 0x80413a84f486cf))) (q (q (w 0x5040e1c1c3037a 0xd1c15183670a9e 0x5403081ed027a 0x1b0c04d851a83db) (w 0x13dc15386c50582 0x1aec01c86d684eb 0x1b0433982a704ea 0x1d6213ac3b90d8a)) (q (w 0xa9e27b875b0d12 0x262069c0d30e0d 0x277c054824d05fa 0x1e6c3b981cb1212) (w 0xc7441a85b51076 0x34c28d864b0c9a 0x5416082a7003e 0x7b428284f70a3e)))) (q (q (q (w 0x287418e879a8133 0x13dc28d864d1076 0x1a1c05340a98a0a 0x264054876d0eb6) (w 0x2660f683b90a0a 0x8ec3b989a30f09 0x146c32b882b003e 0x15ac27b850901a6)) (q (w 0x106c20981468153 0x212441d828310ea 0x23ec206847f0c9a 0x13dc0a4832f0ee6) (w 0x195c2eb860681a7 0x34c1a488fb0c4e 0x34e00f84f70a12 0x20ac41d895d077d))) (q (q (w 0x21dc32b864d02d2 0x51e11a84f70a36 0x23e41d5820901e1 0x1c0c3b68759028e) (w 0x7c069875b0d0e 0xb04054814102c2 0x1840f6827501b2 0x2a604c813d002a)) (q (w 0x5d40ef86070d59 0x20ac2eb883b0c22 0x119c32b864d0ca6 0x34e2b584f7004a) (w 0xa14144821901d1 0x20740e384e30042 0x13d43cb84bf04e2 0x73c0d483a501d6))))) (q (q (q (q (w 0x20d42eb861104aa 0x192c32b86530ee6 0x1e3c25288fb026e 0x142409e868f0f36) (w 0x12a418c402182ee 0xd2402885f5084a 0xe2074c4f70d5a 0x20ec11380e90c0e)) (q (w 0x195c326882b0bae 0x1424012802108ce 0xcfa010c4f70772 0xeac1048107115e) (w 0x1db401c88f9061e 0x843ad86870e06 0x4f41dc80d30282 0x34e23d833c8043))) (q (q (w 0x20c342884906a2 0x3a606c8161009a 0x181414681d505d5 0x134417384bf007e) (w 0x199441586110cf2 0x73c252822d0cce 0x4f412a84f5075e 0x66c0698848807f)) (q (w 0x73c1a8803f01fe 0x3640b08141094a 0x84054403f81d2 0x540f682750132) (w 0x222c2a7401580c2 0x3641f287f90756 0x7842e887868043 0x69c02480e50572)))) (q (q (q (w 0x8408181930722 0x86151871b01b2 0xfc40a081c30205 0x200c1178021027a) (w 0x1f3c38d876f02ca 0x9640d040218eaa 0x7a43fc40498f0e 0x1e1c09885fb07ce)) (q (w 0x26611a87cf0582 0x7a445780490791 0xf9c3fc83ab0a2a 0xbd404c86790bf6) (w 0x1b6438d87cf01b2 0xc32024c79d1006 0x19f204cc7cf039e 0x20d42a687f9050e))) (q (q (w 0xd3c09885fb07ce 0xfc40a080990f0e 0x1e7440182350092 0x142438d87cf0042) (w 0x543b787550db2 0xeb406e401580c2 0x12620988748043 0x266145820506c5)) (q (w 0x57420282c70911 0xa419140a983a2 0xda408882aa8053 0x7cc00b40d3802a) (w 0x18f40dd81d107be 0x9fc20680db109e 0x193439f883b0042 0x145c282851b0d12)))))) (q (q (q (q (q (w 0x24ea06ec74106d2 0x1034076863d07be 0x8427a827f075e 0x3a628b825b03d6) (w 0x6fc31e82830835 0x1274480884f11fa 0x207c024806b049e 0x20ec074873f028e)) (q (w 0xfc41c488fb0c9a 0x1a0c06e8747024a 0x1d5423083690e02 0x37600a80d30e82) (w 0xee428280390249 0x3a63a087010d06 0x49401c88930711 0xda438080dd01d2))) (q (q (w 0x1a0c3aa80d30e82 0x11f405b40398772 0x1c40fc40d38612 0x6940fd81430572) (w 0x34c17b81bd03a2 0x145c03087a70756 0x1c6129829d0332 0xa5c069c0ef10c9)) (q (w 0x9da06ec7b1081e 0x374165812d01a6 0x1bc0de82010746 0x1ec41b683090572) (w 0x46c129807101b2 0xc22038c0150072 0x18417b87a7019a 0x83c08481d1053a)))) (q (q (q (w 0xb640a040cd8a2e 0xd0414b81ff0baa 0x33406c87b101de 0x83c084829503a2) (w 0x94c14e851700e2 0x1c600a80390236 0x55a066c0610db1 0x80c53940d380c2)) (q (w 0x37606980d90f62 0x3a61d183310795 0xb0400f81470d85 0x19cc36b86c5014e) (w 0xee403080fb004a 0x8141d683a281d7 0x25f40b1831281e3 0x50420982db05a6))) (q (q (w 0xe8c07481eb03fa 0x29cc0a481bd0402 0x3ac06c87b1004a 0xc3206ec0dd01e2) (w 0x33406c829f1112 0x94c03880dd0f9e 0x72200ac0150072 0x32c1e5403984ce)) (q (w 0x32e24e85f080e3 0x10c38140dd88fe 0x109409780730d76 0x214c41d803b0af2) (w 0x192c32b864d106a 0x544378059006e 0x1ce29e810a8087 0x4ba021c0430199))))) (q (q (q (q (w 0x24f2074c043055e 0x1b643e7871b035e 0x146c32b85d71006 0x10c074886f0016) (w 0xe400a4043802a 0x80424583648073 0x10644ee8849084a 0x20ec0b0803b0af2)) (q (w 0x2ec058883510a6 0x192c32b864d015a 0x3741a580370082 0x2ee122851f00b2) (w 0x214c074c4490e31 0xdc2f88657094a 0xf1205dc0bb01d7 0x104c42780f1862a))) (q (q (w 0x6ec0e0820106d6 0xe405d80eb034e 0x10c00a886f048a 0x16406187028073) (w 0x1db401b864d0d0e 0xdc326883b143a 0xdf412740438eda 0x6ec0e087030402)) (q (w 0xe402140bb8d0e 0x1e1a01cc01510de 0xc341d5815f0576 0x54005851b0c96) (w 0x1c6a021c76f0f9e 0x195c429876f0892 0xe4021800b0a36 0x34c01cc01510de)))) (q (q (q (w 0xdc18e89968087 0xda069c01510de 0x34a075c8150c9a 0xbe2069c56b0072) (w 0x13bc10081bf005e 0x93c026816109e6 0xc74052402f80d6 0xe1c38140fb806e)) (q (w 0x1a1c06e834b005e 0x492017c0fb0eb6 0x3ec133802f0176 0xee40538124805f) (w 0x1d6c34382670016 0x21bc069802f01f6 0xbe02180150072 0x1dbc35882f10f39))) (q (q (w 0x544378039005e 0x11ec1d58398805f 0xe61e683c71092 0x13d2021c37d0d75) (w 0x2ee3c2867503d6 0x10405a86730085 0x9e2021c059025e 0x146c03086c50136)) (q (w 0x5443780430016 0x18433986268137 0x49404d80a50a36 0x21bc00582670086) (w 0x6bc2934043802a 0x10c03086bb0137 0x10e2a087ad002a 0x10c05ac0610d8d))))))) (q (q (q (q (q (q (w 0x1d7c030809c8087 0x1cfc15f8740813b 0x27402180cc81a7 0x27640d3846e8087) (w 0xf6c12d847f019b 0x2a418a40dd84be 0x162054c51708fe 0x1aec33986d706fa)) (q (w 0x274c36b40fb82ae 0x1b6435d80fb0207 0xc207dc01500c2 0x145c100863d04be) (w 0x4260a9840d030a 0x6ec20283610d65 0x4241ef825d03a2 0x1562084c185000e))) (q (q (w 0x47c1d1410b92b6 0x27407d411f800e 0x101400b40fb816a 0x8041ef81d10376) (w 0xdf40384017875a 0xd1434587770862 0x2ec27a81eb0e0a 0x1034100846f01ba)) (q (w 0x212423f81a7059a 0x2ee0e280de80e3 0x5c27a81fd00e1 0x195c42980dd00d2) (w 0x10c28b840d11f6 0x1b0a034c00b01f6 0x1274036802113d2 0x10c28b875f00d2)))) (q (q (q (w 0x18436c80150016 0x10c08186ba8087 0x2d400a80610db2 0x12d425785e48087) (w 0x10e04e804280c3 0x21b412282b90e85 0xda034c75d0cd2 0x13dc28280690c96)) (q (w 0x19e416040698f76 0x192c32b86691056 0xbd427b8505006e 0x139c3a1406d8eba) (w 0x1e2c17a870900da 0x141427b851f00d2 0xce419d875d0f76 0xf9c3d0402f805e))) (q (q (w 0x10c08880150f5e 0x1b614c805880d3 0x1b406480cd0151 0x1934429883b01ba) (w 0x1a415080370cae 0x4441a8840d0576 0x1b6065802f0086 0x274c038c3e50fed)) (q (w 0x27602181110566 0x4fc0e88a250f09 0x129442987190032 0x145c01b85f10cae) (w 0x63401682a10192 0x1a4036809d0086 0xec40cb4019805e 0x214c2038059048e))))) (q (q (q (q (w 0x192c32b85b50a9a 0xaec3c38803114a 0x1eec358886f0a0a 0x6438d828f0102) (w 0xb601780690086 0xde02181110b41 0x74451280e30f0d 0xdc06480530c92)) (q (w 0xa3c38d8189005a 0x145c034886f0032 0x66021802f0542 0x52016c0d90271) (w 0x1ac1e340378e86 0x151c14c80170826 0x1934429883b01ba 0x127428d840d0cae))) (q (q (w 0xb401b85050be2 0x147c27b8043005e 0x1c140d9860c80a7 0x92412582690eea) (w 0x277405681350832 0x13d41e388ed049e 0x37430380db002e 0x193442985d71076)) (q (w 0x127c28d840d0cae 0x2942f8849d0946 0x13dc28f8053024a 0xdc00c85050a2e) (w 0x14e021802f005a 0x1e1c38d82b502a1 0x1e744528657010e 0x14c41186b10f76)))) (q (q (q (w 0xbc021802d006e 0xf9c3d740538032 0x36412987a11112 0x10c00a8037053e) (w 0x99c157812480d3 0x5b418d406d80d2 0x20ac2eb822903b6 0xdbc43b86570492)) (q (w 0x1eec0d7822d114a 0x294036871b0d62 0x1414029806910de 0x40401782810032) (w 0x192c47d40198086 0x13dc3ba852512da 0x1d743dd82c10a12 0x25a017c015006e))) (q (q (w 0x2c3db87850476 0x6b429289c480a7 0x6ac02989df00f6 0x273445f80c50366) (w 0x214c2da89f10576 0xec326883b0cae 0x2c28d864b106a 0x69c11b40538482)) (q (w 0x1b64298161113e 0x207432b80ad093a 0x1c14292851b018a 0x1b2040c9cd0016) (w 0x146c0628657015a 0x1b63c289cd0016 0x21e03e842908e1 0x1dd2001c00300d9)))))) (q (q (q (q (q (w 0x20d401d837d0322 0x21c001830b0c96 0x63402c82bb0102 0xe02180530516) (w 0x544029c3770481 0xc1338125132e 0x64426c809e80db 0x23ec326883b0c96)) (q (w 0x8d42c940818016 0x20438287590eea 0x49c4f889df00f6 0x20d4415883b0076) (w 0x23ec32586570c9a 0x49403689cd132e 0x6443780030016 0xa5a036c02f04ce))) (q (q (w 0xeb40be8073115e 0x149c0c0893e80e7 0x11fc16681a70402 0x1cc20680ed1092) (w 0xdca04bc043027a 0x127417283c101fe 0x10c09e8073012e 0x2a63ba837c813f)) (q (w 0xe4024804d0e0a 0x273406280ad02c2 0x20d441d803b013e 0x49447d864b0c9a) (w 0x99c00c800300da 0xe017886f0016 0xf044c5403990b2 0x1cc04b804985ca)))) (q (q (q (w 0x1922026c043027a 0x8dc0dd847d0172 0x6340438049081a 0x1e1c03b879d0516) (w 0x1eec3b78039009a 0x6402180030d62 0xd9c01b4003805e 0xe6074876c805f)) (q (w 0x214c01c89d30481 0xbc005851b0cae 0xbe42c84f70006 0x12600a83f10f41) (w 0x19ec026c709014d 0x4944e9899700db 0x124133800b0772 0x1dbc04d871a812f))) (q (q (w 0xbc02480970137 0xfc3c5402f8006 0x129409b87750572 0x1d743dd87090f6e) (w 0x640218015006e 0x1fa01fc02f0006 0x212414680bb02aa 0x8440db82ad0426)) (q (w 0x1cc0f5828b031a 0x1b2024c043027a 0x1b600583b913a6 0x12405281250136) (w 0xbc001801904ce 0x249c0c14049807e 0x1fdc135816f01ca 0xe42f183e7106a))))) (q (q (q (q (w 0x1c1201cc00b0f9a 0x2c4e984a513d2 0x1fc01c876c80ff 0x10c0c6828b139a) (w 0x133c0e382248073 0x23042f481f10b3e 0xe4401871b0f0e 0xc021818d0516)) (q (w 0xbc024803f10de 0x1b4092402f8032 0x3a01cc0a504ce 0x1ac43dd876f069e) (w 0x12401780a50072 0xe001803f10de 0x44400a83e50f5d 0x16200ac0030086))) (q (q (w 0x1c1434587750186 0x27742798016805f 0x24401782470a4a 0x195c32688531076) (w 0xaec038800b0a36 0x5443780430222 0x6402183270006 0x27400a402f8006)) (q (w 0x4442d08003005e 0xa200ac0030086 0x2da014c0430542 0x20c014812b01b2) (w 0x6340db83331092 0x83c00a80990516 0xc00c80430542 0x44c086840c802b)))) (q (q (q (w 0x840f584f5002e 0x202014c13d04b6 0x277c03d89c5048e 0x175c41d81270c0e) (w 0x23ec32b864d1056 0xa4052886f0016 0x10c0168125006e 0xbe00a80190006)) (q (w 0x172c01182910985 0x257405e889f0b4a 0x5e441588530bae 0x146c34e88770cae) (w 0x1ac438d8787046a 0xa040808125005e 0xa4052886f0016 0xb401b80150032))) (q (q (w 0x5a011c0030086 0x20c127834b07b6 0x1a2c05440178086 0x4ec0a7402f8e0a) (w 0x23ec34e88770c9a 0x2c0178105046a 0x214c4d0845e805f 0x2c40b881691056)) (q (w 0x1a7412388770cae 0x1c6c3c382350a36 0x49401786b10f76 0x5c01b80a50016) (w 0x21bc014802306fe 0x64021802d006e 0xa00bc0150006 0x8c401e402380d2))))))))) (q (q (q (q (q (q (q (w 0x16c40db82ad08b6 0x8410681eb0cfa 0x6409e804304b6 0x8600b80150006) (w 0x1fc38d86b70f0d 0xa60058267024a 0x8c00a886f0042 0x274c0264021802e)) (q (w 0x474267402d8016 0xb438d805d0466 0x175c40486070296 0x146c43b86571056) (w 0xee409280290552 0x99c46a800b0502 0x8c4378021014a 0x640018015002e))) (q (q (w 0x227c00280c48007 0x16d4381870505fa 0xec32b88530a9a 0x146c3258669106a) (w 0xa002c9cd09f6 0xb24001401586a6 0x17ec0f4874e802f 0x1cfc52388b107ce)) (q (w 0x1200cc73d0e8e 0x138400c84fb06b2 0x5ac00b81250562 0x160018185002a) (w 0x1c0c38380770e09 0x268c05240218e12 0x20d4415803b0042 0x13ec28d864b0cae)))) (q (q (q (w 0x22405781251126 0x1400b8045030a 0xc0448043002a 0x1c143ba85d8800b) (w 0x20ac0448017026a 0x195c2eb860710a6 0x49400584fb0a36 0x42400a80a5030a)) (q (w 0x11200bc0050006 0x49427d801700a6 0x2940c280890086 0xc0028109002a) (w 0x5615f8002800b 0x6e4381815f0e09 0x146c325865710a6 0x90c168889309f6))) (q (q (w 0x1400383ab0cfa 0x5e00180150a0a 0x13ec010c9cd06dd 0x5c15982d110e6) (w 0x5e00a8003000a 0xfec0ca81dd0141 0x5e0018007002e 0xa0c0db81a30935)) (q (w 0x1564516843d04ca 0x4f40028003000e 0x185413781288047 0x8540fb884f05de) (w 0x12d42578265085a 0x19f416880150046 0x82c09e80070086 0x179200ac003002e))))) (q (q (q (q (w 0x28b4011833d087a 0x4f400180070ab2 0x12bc0ee82648047 0x1c1a88023096a) (w 0x4f400a82bf0416 0xc1688003002e 0x13ec1b78240802b 0x19f412180051126)) (q (w 0xe1200bc003000e 0x5c06c820904ae 0x14541d5867d115e 0x203400180070086) (w 0xedc1308132802f 0x1c33e868505de 0x10c0018433000a 0xaa417680d28047))) (q (q (w 0x1d740ad87028053 0x104052851b0d0e 0x62016c50509f6 0x2b401687410052) (w 0x10c1d68161049e 0x6600a8003002e 0xf1c08b8055144d 0x1764035402991fa)) (q (w 0x22c4014875d0e06 0x20d441588530076 0x13ec28d864b0cae 0x2840f288d50556) (w 0x141400282a50032 0x8c021838f0866 0x660018017002a 0x271c1f380950ed1)))) (q (q (q (w 0x17fc13d851b01ce 0x9427086790bf6 0xf1c05081e5058a 0xd4400c80d902c2) (w 0x141400b84330046 0x5400280030086 0x661f88620802f 0xbba011c26104c6)) (q (w 0x8c099402985ba 0x1c33e8015000a 0xc01483ab115e 0x41c1c240158086) (w 0x22bc00a80d90412 0xc00380430756 0x1a7a00ac017027a 0x54406402381ae))) (q (q (w 0xa6257833c802b 0x1cc0bf823f0125 0x19c050808700fa 0x10c00b813d002a) (w 0x8c14b40158006 0x10b4359803104be 0x145c0038043075a 0xb6019867c802f)) (q (w 0xbe003835b0215 0xa4c0e880910401 0xce02182a10a2e 0xca01bc00700c1) (w 0xc401b8559065a 0x145c00b8007005e 0x3c2017c003002a 0x13cc12e825f0046)))))) (q (q (q (q (q (w 0xbe00a8043005e 0x214c1f2889f0f01 0x13ec282851b0cae 0x69c0e88a25056e) (w 0x2443a583c304ee 0xdc2f281890012 0xbc21e836d0062 0xc00380170a2e)) (q (w 0x10c00a81110542 0x97c45780188013 0x10c00484f304ba 0x14c0524009802a) (w 0x2409282dd09f6 0x264498003005e 0x116c0ac806f040d 0xa84088820b060a))) (q (q (w 0x5c00280070086 0x21241e6402f8006 0x145c0e882710506 0x6d445087748067) (w 0x6c1a5847f034e 0xc401b80330402 0x48427d81010772 0x145c00b804300d6)) (q (w 0x97c01180748037 0x175c303801b04ba 0x21dc32b817310a6 0x13ec05288d50a36) (w 0x10c016887b1126 0x49400180070a82 0x540028009005e 0xeac514867c8037)))) (q (q (q (w 0xb82011c0431402 0x67c0e981f50aaa 0x1d2c141849b0912 0x1401880370bca) (w 0x10f400380170a2e 0xbfc244402d8006 0x3425782830936 0x97412f825b0032)) (q (w 0x6c1a8843d005a 0x5c28b80050012 0xc00380150046 0x94c01b811e8013) (w 0x3600180170a2e 0xe6c14d80f30119 0x184419284d505ce 0x195c32981671056))) (q (q (w 0xaac27d851b10ee 0x7443598271097e 0x79446a804704ba 0x23f41fd8067024a) (w 0x24219838f0142 0x5c011800d10f6 0x1c02180150a2e 0x2ac001c0050006)) (q (w 0x260018394800b 0x265a006c3eb03dd 0x43ce401580ca 0x160c2278010802f) (w 0xc5c17986310b36 0x1122007c9df001e 0x1d9c3f8871301d6 0x171c1f6808e8023))))) (q (q (q (q (w 0xe5c00280590022 0x43a040118006 0x48a000c0030246 0xc008801986ba) (w 0x6e08782248023 0x129409b82bd0e7d 0x1cf400180590886 0xd5c0a8873e8047)) (q (w 0x1d54011874101c2 0x6a011c73d0e86 0x6e14181fd0782 0x7bc2db89d31041) (w 0xc02c802d8362 0x1d74051402f8046 0x17c20f800e8063 0x1c24381870d107e))) (q (q (w 0x3e00181230e0e 0xd52019c00301e9 0xcd43d083010716 0x16c41f82f3066e) (w 0xcc1f7837b09fa 0x3c01880030246 0x20ec30486110076 0x195432988351056)) (q (w 0x146c32586570c9a 0xc2218123015e 0xbc00181230b8e 0xe5c00480110046) (w 0xdf43f7400f8006 0x463d586a10e26 0xc00880fd09bd 0x1400780030362)))) (q (q (q (w 0x8e00181b0801f 0x664017c2af0885 0x51407a8003001e 0x129c18340318006) (w 0xbf40eb80570686 0xcc15c87868067 0x16d42a687cf004e 0x2294325864d04f6)) (q (w 0x1ac40cc811b0886 0xc3f884f90f76 0x1fc400b876f0e36 0x5e00780030062) (w 0xc6145891d0039 0x247409140398006 0x3c00b80390077 0x246a01cc0030012))) (q (q (w 0x764331827b08ce 0x7408d8423007b 0x110c27b828b0332 0x1dd417d401d8006) (w 0x20ac41d86110ee6 0x4dc32b864d0ca6 0x48c080850911f6 0xe400e801f094a)) (q (w 0x3c00480170886 0x74091891b0006 0xc0078009002e 0x67201cc00f00a2) (w 0x4643b987750d16 0xb0448d84f70a12 0xe400181230886 0x240078017003a))))))) (q (q (q (q (q (q (w 0x48c01c8423007a 0x5c22184f7003a 0x8c001800f0012 0x5340528740801f) (w 0xd4c00bc1230886 0x2fc020401d8006 0x9141b740238e7e 0xca01cc74d0e26)) (q (w 0x61c3808747004e 0x153433488531172 0x9ec12688350b6a 0x8c32586570c9a) (w 0xe415f8443114a 0x82011c2d7015e 0x8c39e8703057e 0x3c00e8003072e))) (q (q (w 0x99200bc003002e 0x1c15681b700fa 0x99200ec067027a 0x1c0c7402184da) (w 0xc4414182648047 0xf9c1c987eb04da 0x1c4c3f787c704e6 0x4f400385410006)) (q (w 0xd4c16b80670046 0x89401087c8804f 0xfbc0e386cb07c6 0x178c41a868107da) (w 0x1c0028027030e 0x7417382d7027a 0xafc12880670046 0x2400780170006)))) (q (q (q (w 0x6dc03e85e48043 0x8e40914027855a 0x29ba01cc0030067 0x10432b870310a6) (w 0x48401c80bf0a36 0xc09180af0592 0x156421580c0807b 0x4f400381530036)) (q (w 0x11343a0401b80ce 0x24c239403f8e02 0x294132807900fa 0xc16f8559095e) (w 0x19c011813d000e 0x2fc06240418012 0xe9c01f89cd0082 0x7417388270036))) (q (q (w 0x8c0108123007a 0x2bc1cb801700ce 0x5e004800f0006 0x48c009814d1229) (w 0x3c00b800305a2 0x12fc0f1401b8012 0x1f42ac82c30a36 0x19c27c80070856)) (q (w 0x1d6c38389390a12 0xb0a00ec0670046 0x10ac03e84710316 0x86033813d000e) (w 0xa6033821b0051 0xd1428482e90899 0xe4c010894d127e 0xb14014801d07de))))) (q (q (q (q (w 0x4f403381850046 0xb4409184f90036 0x3c2a080170026 0x2622007c0090006) (w 0xb400240138006 0x198a00bc00300b2 0x7bc21185790ce2 0xc1ea80108037)) (q (w 0x14001801b0642 0x6e00b80030362 0xc7c11e822b0645 0x441f5828b031a) (w 0x4aa008c2a10006 0x140018011001a 0xc9c1f5812a801b 0x5c00d800d0fe2))) (q (q (w 0x360098003001e 0xc00081450149 0xfb43d04001801a 0x175c30385b70146) (w 0x4600588fb0cae 0x5ec03180850985 0x28c42c685c30b92 0x175c4c180b30296)) (q (w 0x6cc0d5882b10a6 0x8d40f3865710ee 0x1ac43dd871b0a36 0x5422180a50022) (w 0xe5c14080390016 0xc00681230202 0x23c2008c00f0026 0xde200bc00b01fa)))) (q (q (q (w 0xc0c30b821907da 0x5c40b489830762 0x21dc41588530c22 0x8d434e86570ca6) (w 0x1ac43dd871b0a36 0x2940328443002e 0x4401c800b017e 0xe5c00681230002)) (q (w 0x600782810006 0x4001811b0705 0x24bc06782ce801b 0x18fc02580ef03a6) (w 0x46c02881bd028a 0xa7c3d880d114e6 0x41298003001a 0x46c00a400d801e))) (q (q (w 0x2452008c0030002 0x199c52040178236 0x129400b81e70656 0x404008844302ee) (w 0x29cc0d38025003e 0x34408d812309f2 0xc000800f0026 0x3bc01581148023)) (q (w 0x443ce8649018e 0x344539811b037a 0x34009829f0f62 0x36007800104a6) (w 0x263c0cc8003005d 0xc01a83290006 0xc3af80308023 0x4001803b0022)))))) (q (q (q (q (w 0x196c19682e28023 0x99c28b800305aa 0xc16a80f90f62 0x5e12982670a2e) (w 0x1f2407b81cd042d 0xa7c3d883ed07c6 0xc00c8017802e 0x3bc10e82da8037)) (q (w 0x1f2200ec29f04a6 0xfb41f1862101aa 0xa7c0a48565003f 0x9600181230f62) (w 0xa7c012801d003d 0xc00b81230f62 0x400680110036 0x38c3bf4001801e))) (q (q (w 0xdbc2db400d8e26 0x36006891f048e 0xd7c1418099043d 0xfec0118005001a) (w 0x1c15f8353072a 0x3c00183970002 0x360448000800b 0x247a008c0030031)) (q (w 0xe405f82c90d3a 0x140918001001a 0x1400a400d8006 0x13c38640158006) (w 0x17430888090c0e 0x195c329882b0bae 0x29446a88770a36 0x440338559093a)))) (q (q (q (w 0x2c221801505be 0xe5c00080070066 0x1400981010006 0x834013400b801a) (w 0x1a740118243123e 0x2940a28067018a 0x2c01c80bf002a 0x145c00180050246)) (q (w 0x160008007001e 0x29cc04580ef0441 0x1b3c0e882228017 0xa7c129851714e6) (w 0xa542b782ce801b 0x9f402580ef03a6 0xc0a2800d0442 0x36129829f0a2e))) (q (q (w 0xe8c28b827d0015 0x8401b400b800e 0x8c1a6800b08fe 0x1ec4162800d00ce) (w 0x94c1d180090026 0x4003800505a2 0x785170006 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h84 h94 h100 h116 h120 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2369363 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4152,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1097 u30 30),(R u101 Z2304 101),Z3617⟩,⟨Z334,Z1341,(R u116 (R u115 Z2626 115) 116),Z3902⟩,⟨Z546,Z1569,(R u57 Z2956 57),(R Z3981 u84 84)⟩,⟨Z794,Z1931,Z3300,Z4057⟩⟩,⟨⟨(R u1 Z38 1),(R u71 Z1171 71),Z2347,Z3756⟩,⟨(R u65 Z421 65),Z1426,Z2762,Z3921⟩,⟨Z605,Z1606,(R u57 Z3110 57),Z4000⟩,⟨(R u65 Z849 65),Z2030,Z3339,(R Z4079 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1233 u84 84) u120 120),Z2374,Z3832⟩,⟨Z460,(R u94 Z1531 94),Z2808,Z3943⟩,⟨(R u94 Z690 94),(R u101 (R u65 Z1703 65) 101),Z3158,Z4019⟩,⟨(R u114 Z909 114),Z2148,Z3469,Z4102⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1279 121),Z2435,Z3875⟩,⟨Z487,(R u94 Z1547 94),(R u57 Z2922 57),Z3962⟩,⟨(R u71 Z749 71),(R u101 Z1889 101),(R Z3233 u64 64),(R Z4038 u100 100)⟩,⟨(R (R Z996 u28 28) u52 52),(R u44 Z2224 44),Z3534,(R Z4125 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1132 7),(R u101 Z2316 101),Z3658⟩,⟨(R u7 Z343 7),(R Z1365 u28 28),(R u115 (R Z2646 u113 113) 115),Z3906⟩,⟨(R u44 Z559 44),Z1584,(R u60 (R u57 Z3003 57) 60),(R Z3985 u84 84)⟩,⟨Z801,Z1958,(R (R Z3316 u120 120) u124 124),Z4064⟩⟩,⟨⟨(R u65 Z63 65),Z1187,Z2356,Z3773⟩,⟨(R u65 Z431 65),Z1447,Z2773,Z3925⟩,⟨(R Z646 u69 69),(R (R Z1631 u28 28) u64 64),(R u57 Z3117 57),Z4004⟩,⟨Z865,Z2064,Z3380,Z4084⟩⟩,⟨⟨Z141,(R u57 Z1244 57),Z2381,Z3854⟩,⟨Z470,(R u94 Z1535 94),(R u115 Z2843 115),Z3947⟩,⟨(R u7 Z710 7),(R u114 Z1757 114),(R (R Z3182 u30 30) u64 64),Z4023⟩,⟨Z919,(R (R Z2167 u108 108) u122 122),Z3500,(R Z4106 u100 100)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1309 u28 28) u30 30),Z2464,Z3880⟩,⟨Z509,Z1554,(R u121 Z2935 121),Z3966⟩,⟨Z761,(R u101 Z1895 101),Z3239,Z4042⟩,⟨(R Z1046 u5 5),(R u60 (R u44 Z2233 44) 60),Z3568,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1143 7),Z2325,Z3668⟩,⟨(R u71 Z369 71),Z1388,(R u37 Z2710 37),Z3910⟩,⟨Z593,Z1589,(R u121 Z3037 121),(R Z3989 u84 84)⟩,⟨Z805,(R u37 (R u7 Z1974 7) 37),Z3322,Z4068⟩⟩,⟨⟨(R u65 Z69 65),Z1197,Z2366,Z3820⟩,⟨Z446,(R u94 Z1475 94),(R u114 Z2786 114),Z3935⟩,⟨(R Z651 u69 69),Z1641,(R u121 Z3137 121),Z4008⟩,⟨Z876,(R u121 Z2102 121),Z3386,Z4088⟩⟩,⟨⟨Z163,(R u57 Z1253 57),Z2409,Z3861⟩,⟨Z478,(R u94 Z1539 94),(R (R Z2881 u52 52) u64 64),Z3951⟩,⟨(R u7 Z720 7),(R Z1813 u100 100),(R u94 Z3188 94),Z4027⟩,⟨(R u115 Z958 115),Z2207,Z3508,(R Z4113 u100 100)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1315 94),(R Z2484 u108 108),Z3886⟩,⟨Z523,Z1558,(R u121 Z2941 121),Z3970⟩,⟨Z772,(R u101 Z1901 101),Z3258,Z4049⟩,⟨Z1058,(R u60 (R u44 Z2240 44) 60),Z3579,Z4138⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1149 7),Z2339,Z3696⟩,⟨(R u1 Z396 1),Z1392,(R u101 Z2746 101),(R Z3916 u100 100)⟩,⟨(R Z597 u108 108),Z1597,(R u121 Z3041 121),(R (R Z3995 u84 84) u120 120)⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z2000 71) 101),Z3328,Z4072⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1202,Z2370,Z3826⟩,⟨Z456,(R u94 Z1527 94),(R u114 Z2798 114),Z3939⟩,⟨Z663,(R u37 (R u1 Z1677 1) 37),(R u121 Z3144 121),Z4015⟩,⟨Z895,Z2117,Z3415,(R Z4096 u120 120)⟩⟩,⟨⟨Z264,(R u121 Z1271 121),Z2420,Z3866⟩,⟨Z482,(R u94 Z1543 94),(R u57 Z2914 57),Z3958⟩,⟨(R u71 Z740 71),(R u37 Z1874 37),(R Z3205 u122 122),Z4034⟩,⟨(R Z991 u28 28),(R Z2219 u108 108),Z3521,Z4117⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1326 94),(R (R Z2511 u50 50) u51 51),Z3898⟩,⟨Z535,Z1563,(R u60 (R u57 Z2949 57) 60),(R Z3976 u120 120)⟩,⟨Z778,(R u37 Z1908 37),Z3262,(R Z4053 u100 100)⟩,⟨(R Z1073 u69 69),(R u37 Z2278 37),Z3613,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4163 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1098 u30 30),(R u101 Z2310 101),Z3619⟩,⟨(R u7 Z335 7),(R Z1362 u28 28),(R u116 (R u115 Z2627 115) 116),Z3903⟩,⟨(R u44 Z550 44),Z1579,Z2999,(R Z3982 u84 84)⟩,⟨Z795,(R u101 Z1932 101),Z3306,Z4058⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1172 71),Z2348,Z3757⟩,⟨(R u65 Z424 65),Z1432,Z2767,Z3922⟩,⟨Z609,Z1614,(R u57 Z3111 57),Z4001⟩,⟨(R u65 Z854 65),Z2033,Z3341,(R Z4080 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1235,Z2378,Z3833⟩,⟨Z462,(R u94 Z1532 94),Z2815,Z3944⟩,⟨(R u94 Z697 94),Z1723,(R Z3179 u64 64),Z4020⟩,⟨(R u114 Z910 114),Z2150,Z3471,(R Z4103 u100 100)⟩⟩,⟨⟨(R u7 Z305 7),(R u121 Z1280 121),Z2439,Z3876⟩,⟨Z491,(R u94 Z1550 94),(R u57 Z2925 57),Z3963⟩,⟨(R u71 Z751 71),(R u101 Z1890 101),(R Z3234 u64 64),Z4039⟩,⟨Z1023,(R u60 (R u44 Z2226 44) 60),Z3563,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1135 7),(R u101 Z2317 101),Z3663⟩,⟨(R u71 Z365 71),(R Z1366 u28 28),Z2700,Z3907⟩,⟨Z573,Z1585,(R u57 Z3011 57),(R Z3986 u84 84)⟩,⟨Z802,(R u37 (R u7 Z1962 7) 37),Z3317,Z4065⟩⟩,⟨⟨(R u65 Z64 65),Z1191,Z2358,Z3774⟩,⟨Z436,(R Z1469 u30 30),(R Z2776 u50 50),Z3926⟩,⟨(R Z647 u69 69),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3118 57),(R Z4005 u100 100)⟩,⟨Z866,(R u121 Z2093 121),Z3382,Z4085⟩⟩,⟨⟨Z157,(R u57 Z1245 57),Z2382,Z3858⟩,⟨Z473,(R u94 Z1536 94),(R u115 Z2850 115),(R Z3948 u100 100)⟩,⟨(R u7 Z713 7),(R u114 Z1758 114),(R (R Z3184 u30 30) u64 64),Z4024⟩,⟨Z922,(R Z2168 u122 122),Z3501,(R Z4107 u100 100)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1310 u28 28) u30 30),Z2465,Z3881⟩,⟨Z512,Z1555,(R u121 Z2937 121),Z3967⟩,⟨Z764,(R u101 Z1896 101),Z3240,Z4043⟩,⟨Z1050,(R u60 (R u44 Z2235 44) 60),Z3570,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1145 7),Z2329,Z3670⟩,⟨Z387,Z1389,(R u37 Z2716 37),Z3913⟩,⟨(R Z594 u108 108),Z1592,(R u121 Z3038 121),(R Z3990 u84 84)⟩,⟨Z808,(R u101 (R u71 Z1988 71) 101),Z3324,Z4069⟩⟩,⟨⟨(R u65 Z70 65),Z1199,Z2367,Z3823⟩,⟨Z450,(R u94 Z1476 94),Z2788,Z3936⟩,⟨Z652,Z1657,(R u121 Z3138 121),Z4009⟩,⟨Z878,(R u121 Z2106 121),Z3388,Z4089⟩⟩,⟨⟨Z178,(R u121 Z1265 121),Z2411,Z3862⟩,⟨Z479,(R u94 Z1540 94),(R Z2883 u64 64),Z3952⟩,⟨(R u71 Z733 71),(R u44 Z1836 44),(R u94 Z3199 94),(R Z4030 u120 120)⟩,⟨(R u115 Z961 115),Z2211,Z3510,Z4114⟩⟩,⟨⟨(R u71 Z322 71),Z1316,Z2485,Z3895⟩,⟨Z525,Z1559,(R u121 Z2944 121),Z3971⟩,⟨Z774,(R u101 (R Z1904 u69 69) 101),Z3259,Z4050⟩,⟨Z1067,(R u60 (R u44 Z2242 44) 60),Z3589,Z4139⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1165 71),Z2343,Z3710⟩,⟨(R u1 Z398 1),Z1393,(R Z2748 u113 113),Z3918⟩,⟨(R Z598 u108 108),Z1598,(R (R u60 (R (R Z3074 u28 28) u52 52) 60) u64 64),(R Z3997 u84 84)⟩,⟨(R u1 Z821 1),Z2011,Z3330,(R Z4075 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1210,Z2371,Z3827⟩,⟨Z457,(R u94 Z1528 94),Z2799,(R Z3940 u84 84)⟩,⟨Z665,(R u37 (R u1 Z1678 1) 37),(R u121 Z3149 121),Z4016⟩,⟨(R u114 Z897 114),Z2124,Z3430,Z4099⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1274 121),Z2430,Z3868⟩,⟨Z484,(R u94 Z1544 94),(R u57 Z2915 57),Z3959⟩,⟨(R u71 Z742 71),(R u37 Z1879 37),Z3211,Z4035⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2220 u108 108),Z3524,Z4118⟩⟩,⟨⟨(R u71 Z331 71),Z1328,(R u116 (R u114 Z2579 114) 116),(R Z3899 u84 84)⟩,⟨Z538,Z1564,(R u60 (R u57 Z2950 57) 60),Z3978⟩,⟨Z780,(R u37 Z1909 37),Z3263,Z4054⟩,⟨(R Z1075 u69 69),(R u37 Z2281 37),Z3614,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4164 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1102 u30 30),(R u101 Z2311 101),Z3620⟩,⟨(R u7 Z339 7),(R Z1363 u28 28),(R u116 (R u115 Z2630 115) 116),Z3904⟩,⟨(R u44 Z553 44),Z1580,(R u60 (R u57 Z3000 57) 60),(R Z3983 u84 84)⟩,⟨Z796,(R u101 Z1934 101),(R (R Z3312 u120 120) u124 124),(R Z4061 u120 120)⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1175 71),Z2349,Z3763⟩,⟨(R u65 Z427 65),(R (R Z1442 u84 84) u124 124),Z2768,Z3923⟩,⟨(R Z621 u5 5),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3112 57),Z4002⟩,⟨(R Z859 u113 113),Z2052,Z3353,Z4082⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1239 57),Z2379,Z3835⟩,⟨Z467,(R u94 Z1533 94),(R Z2829 u51 51),Z3945⟩,⟨Z700,Z1727,(R (R Z3180 u30 30) u64 64),Z4021⟩,⟨(R Z911 u84 84),(R (R Z2164 u108 108) u122 122),Z3472,(R Z4104 u100 100)⟩⟩,⟨⟨(R u7 Z306 7),Z1282,Z2450,Z3877⟩,⟨Z493,(R u94 Z1551 94),(R u57 Z2928 57),Z3964⟩,⟨Z754,(R u101 Z1891 101),(R Z3235 u64 64),Z4040⟩,⟨Z1025,(R u60 (R u44 Z2229 44) 60),Z3564,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1137 7),(R u101 Z2320 101),Z3665⟩,⟨(R u71 Z366 71),Z1379,(R u37 Z2703 37),Z3908⟩,⟨Z575,Z1586,(R u57 Z3012 57),(R (R Z3987 u84 84) u100 100)⟩,⟨Z803,(R u37 (R u7 Z1971 7) 37),Z3319,Z4066⟩⟩,⟨⟨(R u65 Z65 65),Z1193,Z2361,Z3811⟩,⟨Z440,(R Z1470 u30 30),(R Z2778 u50 50),(R Z3931 u120 120)⟩,⟨(R Z649 u69 69),(R u94 Z1636 94),(R u121 Z3132 121),Z4006⟩,⟨Z869,(R u121 Z2096 121),Z3384,Z4086⟩⟩,⟨⟨Z160,(R u57 Z1248 57),Z2388,Z3859⟩,⟨Z476,(R u94 Z1537 94),(R Z2856 u120 120),Z3949⟩,⟨(R u7 Z714 7),(R Z1760 u100 100),Z3186,Z4025⟩,⟨(R Z943 u51 51),(R (R Z2169 u108 108) u122 122),Z3505,(R (R Z4110 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1311 u28 28) u30 30),(R Z2482 u108 108),Z3882⟩,⟨Z515,Z1556,(R u121 Z2938 121),(R Z3968 u100 100)⟩,⟨Z768,(R u101 Z1898 101),Z3241,(R Z4046 u120 120)⟩,⟨Z1054,(R u60 (R u44 Z2237 44) 60),Z3572,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1146 7),Z2332,Z3674⟩,⟨(R u1 Z389 1),Z1390,(R u101 Z2729 101),Z3914⟩,⟨(R Z595 u108 108),Z1594,(R u121 (R u115 Z3039 115) 121),(R Z3991 u84 84)⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),Z3325,Z4070⟩⟩,⟨⟨(R u65 Z71 65),Z1200,Z2368,Z3824⟩,⟨Z452,(R u94 Z1483 94),(R u114 Z2796 114),Z3937⟩,⟨Z653,(R u37 (R u1 Z1666 1) 37),(R u121 Z3142 121),Z4010⟩,⟨Z881,(R u121 Z2109 121),Z3390,Z4090⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u121 Z1268 121),Z2414,Z3863⟩,⟨Z480,(R u94 Z1541 94),(R (R Z2884 u52 52) u64 64),Z3953⟩,⟨(R u71 Z736 71),(R Z1841 u52 52),(R u94 Z3200 94),Z4032⟩,⟨(R Z964 u84 84),(R Z2217 u108 108),Z3512,Z4115⟩⟩,⟨⟨(R u71 Z327 71),(R u94 Z1319 94),(R Z2486 u108 108),Z3896⟩,⟨Z526,Z1560,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3972⟩,⟨Z775,Z1905,Z3260,Z4051⟩,⟨(R Z1070 u69 69),(R u60 (R u44 Z2243 44) 60),Z3591,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1167 71),Z2345,Z3746⟩,⟨(R u65 Z415 65),Z1421,Z2753,Z3919⟩,⟨Z599,Z1600,Z3105,(R Z3998 u84 84)⟩,⟨(R u65 Z840 65),Z2023,Z3333,Z4077⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1222,Z2372,Z3829⟩,⟨Z458,(R u94 Z1529 94),(R Z2803 u120 120),Z3941⟩,⟨(R u94 Z681 94),(R u101 (R u65 Z1692 65) 101),(R u121 Z3150 121),Z4017⟩,⟨(R u114 Z899 114),(R u44 Z2130 44),Z3445,Z4100⟩⟩,⟨⟨Z293,(R u121 Z1276 121),Z2432,Z3873⟩,⟨Z485,(R u94 Z1545 94),(R u57 Z2918 57),(R Z3960 u84 84)⟩,⟨(R u71 Z746 71),(R u37 Z1880 37),Z3226,Z4036⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2221 u108 108),Z3528,Z4119⟩⟩,⟨⟨(R u71 Z332 71),(R u94 Z1331 94),(R u116 (R u114 Z2583 114) 116),(R Z3900 u84 84)⟩,⟨Z540,Z1566,(R u57 Z2952 57),Z3979⟩,⟨Z790,(R u37 Z1913 37),Z3293,Z4055⟩,⟨Z1076,(R u37 Z2285 37),Z3615,(R Z4149 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4167,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1125,(R u101 Z2313 101),Z3649⟩,⟨(R u7 Z342 7),(R Z1364 u28 28),(R u115 Z2639 115),Z3905⟩,⟨Z557,Z1583,(R u60 (R u57 Z3002 57) 60),(R Z3984 u84 84)⟩,⟨Z797,(R u101 Z1936 101),(R (R Z3315 u120 120) u124 124),Z4063⟩⟩,⟨⟨Z61,Z1184,Z2351,Z3769⟩,⟨(R u65 Z430 65),(R (R Z1446 u84 84) u124 124),Z2769,Z3924⟩,⟨Z631,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3116 57),Z4003⟩,⟨Z864,(R (R Z2060 u100 100) u120 120),Z3372,Z4083⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1242 57),Z2380,Z3841⟩,⟨Z469,(R u94 Z1534 94),(R Z2832 u51 51),Z3946⟩,⟨(R u7 Z707 7),(R u114 Z1755 114),(R (R Z3181 u30 30) u64 64),(R Z4022 u100 100)⟩,⟨Z917,(R (R Z2166 u108 108) u122 122),Z3489,(R Z4105 u100 100)⟩⟩,⟨⟨(R u7 Z315 7),Z1288,Z2463,Z3879⟩,⟨Z503,Z1553,(R u57 Z2929 57),Z3965⟩,⟨Z758,(R u101 Z1892 101),(R Z3236 u64 64),Z4041⟩,⟨Z1028,(R u60 (R u44 Z2231 44) 60),Z3566,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1139 7),(R u101 Z2322 101),Z3666⟩,⟨(R u71 Z367 71),Z1384,(R u37 Z2706 37),Z3909⟩,⟨Z584,Z1588,(R u121 (R u115 Z3036 115) 121),(R Z3988 u84 84)⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),Z3321,(R Z4067 u100 100)⟩⟩,⟨⟨(R u65 Z68 65),Z1195,Z2362,Z3816⟩,⟨Z443,(R Z1472 u30 30),(R u114 Z2784 114),(R Z3932 u120 120)⟩,⟨(R Z650 u69 69),Z1637,(R u121 Z3136 121),Z4007⟩,⟨Z875,(R u121 Z2100 121),Z3385,Z4087⟩⟩,⟨⟨Z161,(R u57 Z1251 57),Z2404,Z3860⟩,⟨Z477,(R u94 Z1538 94),Z2863,Z3950⟩,⟨(R u7 Z719 7),(R Z1791 u51 51),Z3187,Z4026⟩,⟨Z954,(R u44 Z2177 44),Z3506,(R Z4112 u100 100)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1314 u28 28) u30 30),(R Z2483 u108 108),Z3883⟩,⟨Z522,Z1557,(R u121 Z2940 121),Z3969⟩,⟨Z770,(R u101 Z1899 101),Z3253,Z4048⟩,⟨Z1056,(R u60 (R u44 Z2239 44) 60),Z3574,(R Z4136 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1148 7),Z2335,Z3691⟩,⟨(R u1 Z392 1),Z1391,(R u101 Z2742 101),(R Z3915 u100 100)⟩,⟨(R Z596 u108 108),Z1595,(R u121 (R u115 Z3040 115) 121),(R Z3992 u84 84)⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1999 71) 101),Z3327,Z4071⟩⟩,⟨⟨Z88,Z1201,Z2369,Z3825⟩,⟨Z454,Z1499,(R u114 Z2797 114),Z3938⟩,⟨Z656,(R u37 (R u1 Z1672 1) 37),(R u121 Z3143 121),(R Z4013 u120 120)⟩,⟨(R Z889 u50 50),Z2112,Z3412,(R Z4095 u120 120)⟩⟩,⟨⟨Z261,(R u121 Z1270 121),Z2418,Z3864⟩,⟨Z481,(R u94 Z1542 94),(R (R Z2885 u52 52) u64 64),(R Z3956 u120 120)⟩,⟨(R u71 Z739 71),(R u37 Z1873 37),(R u94 Z3204 94),Z4033⟩,⟨Z971,(R Z2218 u108 108),Z3515,Z4116⟩⟩,⟨⟨(R u71 Z328 71),(R u94 Z1325 94),(R Z2487 u108 108),Z3897⟩,⟨Z529,Z1562,(R u60 (R u57 Z2947 57) 60),Z3973⟩,⟨Z777,(R u37 Z1907 37),Z3261,Z4052⟩,⟨(R Z1072 u69 69),Z2276,Z3610,(R Z4143 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1169 71),Z2346,Z3752⟩,⟨(R u65 Z418 65),Z1423,Z2755,Z3920⟩,⟨Z602,Z1603,(R u57 Z3106 57),Z3999⟩,⟨(R u65 Z843 65),Z2028,Z3335,Z4078⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1231 u84 84) u120 120),Z2373,Z3830⟩,⟨Z459,(R u94 Z1530 94),Z2806,Z3942⟩,⟨(R u94 Z686 94),(R u101 (R u65 Z1698 65) 101),Z3155,Z4018⟩,⟨(R u114 Z908 114),Z2142,Z3449,Z4101⟩⟩,⟨⟨(R Z295 u69 69),(R u121 Z1277 121),Z2434,Z3874⟩,⟨Z486,(R u94 Z1546 94),(R u57 Z2919 57),Z3961⟩,⟨(R u71 Z748 71),(R u37 (R Z1888 u5 5) 37),(R Z3232 u64 64),Z4037⟩,⟨(R (R Z995 u28 28) u52 52),Z2222,Z3531,(R Z4124 u120 120)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1338 u122 122),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3901⟩,⟨Z545,Z1568,(R u57 Z2953 57),(R Z3980 u84 84)⟩,⟨Z791,(R u37 Z1914 37),Z3294,Z4056⟩,⟨Z1083,(R u37 Z2291 37),Z3616,Z4151⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
