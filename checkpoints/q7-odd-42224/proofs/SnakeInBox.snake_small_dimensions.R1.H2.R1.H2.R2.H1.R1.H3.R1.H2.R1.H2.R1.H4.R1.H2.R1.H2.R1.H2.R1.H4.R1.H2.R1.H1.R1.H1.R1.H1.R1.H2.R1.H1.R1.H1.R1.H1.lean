import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2296177 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138552693194836) (lf 286725) (lf 286725)) (lf 1324087980348203042) (lf 14832738445) (lf 141304224522429)) (node (lf 5570207763) (lf 35737416622125) (lf 6107586587) (lf 3326231)) (node (lf 1253401) (lf 31339772813337) (lf 12986944728738600452128) (lf 3473749)) (node (lf 12819095703) (lf 140200686117023) (lf 7315529777) (lf 98966247473176))) (node (node (lf 10000375941) (lf 58827831861283) (lf 14295916691) (lf 9445881521099734106302)) (node (lf 46732801122323) (lf 3691421747) (lf 53332555767885) (lf 3195179)) (node (lf 972865490711134356) (lf 9224227823600260169882) (lf 15705333922) (lf 3490145)) (node (lf 87046200935750735069642768) (lf 35738356228129) (lf 2023603) (lf 116558702215196))) (node (node (lf 24740957888517) (lf 97318390292645) (lf 990910679573102740) (lf 3162371)) (node (lf 86321931657349) (lf 12550824099) (lf 139103322218701) (lf 3506487)) (node (lf 1286173) (lf 139101174472861) (lf 16040943843) (lf 3391851)) (node (lf 8265006124671624741008) (lf 1613893) (lf 17114783959) (lf 105565196386356))) (node (node (lf 1433759) (lf 7449485359) (lf 48934106603545) (lf 3211529)) (node (lf 47832446984211) (lf 34638441930803) (lf 69825364418591) (lf 3547567)) (node (lf 2214846491) (lf 69823350956063) (lf 8389501005) (lf 3375485)) (node (lf 29140078338053) (lf 5436448837) (lf 17114833147) (lf 1523770)))) (node (node (node (node (lf 1335443) (lf 139652339056726) (lf 1335443) (lf 1335443)) (lf 100067236438178) (lf 6510223377) (lf 1139548160517701820)) (node (lf 10403094675) (lf 4362477613) (lf 14832853147) (lf 3473689)) (node (lf 18143619768329) (lf 34638576050203) (lf 123710025212065) (lf 3424599)) (node (lf 18144022470681) (lf 140200551866543) (lf 202317522141232) (lf 1245208))) (node (node (lf 13221666949) (lf 102816082665643) (lf 981902380739747986) (lf 9408965512754617893054)) (node (lf 46730922074117) (lf 3959873587) (lf 53332555702301) (lf 3522861)) (node (lf 1269787) (lf 139101174472891) (lf 195720318058532) (lf 3391845)) (node (lf 123708011454623) (lf 1441187619047669808) (lf 1728691) (lf 139648446742556))) (node (node (lf 95118293082253) (lf 130303739076749) (lf 103367511432038939215151126) (lf 3252619)) (node (lf 117108257235077) (lf 31339638464533) (lf 139103053717661) (lf 3440955)) (node (lf 10478164982626875768844) (lf 139100905906333) (lf 9224444023324234498218) (lf 3408241)) (node (lf 2885984291) (lf 117111747289221) (lf 2105561) (lf 123157382692916))) (node (node (lf 3288473613) (lf 11879702699) (lf 119311441764505) (lf 3244301)) (node (lf 100615582834835) (lf 93696104730989123407855638) (lf 140202833862815) (lf 3227975)) (node (lf 4228112411) (lf 69823216672815) (lf 139104127393965) (lf 3473789)) (node (lf 10773132750418740527108) (lf 6241755205) (lf 17114816747) (lf 1572928)))) (node (node (node (lf 2483101701) (lf 1368201) (lf 1728595) (lf 14093884496544902529118)) (node (lf 14161240211) (lf 11879702701) (lf 14698569883) (lf 3277083)) (node (lf 84628054252200188107194376) (lf 11585104749883086422042) (lf 123709890961569) (lf 3539291)) (node (lf 35736342732825) (lf 7084410014100092207262) (lf 974899) (lf 138548666662936))) (node (node (lf 13745036271621) (lf 1053937981860438178) (lf 12544182333624451366932) (lf 17249067233)) (node (lf 46732801122309) (lf 3959840787) (lf 68725718556701) (lf 3424565)) (node (lf 10404368998033204142098) (lf 103916399599773) (lf 196820501119014) (lf 3539301)) (node (lf 123708011454621) (lf 1441187618644951072) (lf 8523800663) (lf 105564659515436))) (node (node (lf 918828891648401540) (lf 8707655931444491223180) (lf 1108007568621101266) (lf 3326211)) (node (lf 117110136348821) (lf 1387137825643986964) (lf 9298167940976811278492) (lf 3326271)) (node (lf 121506840682637) (lf 35738356244535) (lf 7315742765) (lf 3359091)) (node (lf 15235063971) (lf 745549) (lf 8389615723) (lf 105565330604086))) (node (node (lf 5435957257) (lf 11745452199) (lf 15101272277) (lf 3244303)) (node (lf 118209782161559) (lf 105015642742935) (lf 1144036915530088606) (lf 3244363)) (node (lf 6375858207) (lf 106115691405495) (lf 909419) (lf 3383707)) (node (lf 12148121765) (lf 6241755149) (lf 16846119099) (lf 139650862661696)))) (node (node (node (lf 4630618117) (lf 1400875) (lf 6107619411) (lf 14093884494345342271550)) (node (lf 29138736029715) (lf 11879686289) (lf 68725987057755) (lf 3178785)) (node (lf 88520954929289) (lf 9224227824150620029098) (lf 9445746397716005126304) (lf 3318163)) (node (lf 35736342700049) (lf 9371810785588483047582) (lf 1666398940255895602) (lf 100066027552796))) (node (node (lf 10268844169) (lf 11068262641749675245580) (lf 990910679573217476) (lf 17249050817)) (node (lf 117108257235091) (lf 12148170899) (lf 121510733455517) (lf 3359031)) (node (lf 120409073885339) (lf 106115557138589) (lf 13355992209000642732074) (lf 3457383)) (node (lf 123708011454609) (lf 1153027620231151792) (lf 7986667575) (lf 123156845821996))) (node (node (lf 385055) (lf 1433647) (lf 1108007568621101206) (lf 3514795)) (node (lf 30238247673875) (lf 99517749035156) (lf 69825498701915) (lf 3440961)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 892973) (lf 3252619)) (node (lf 1351717) (lf 1925325) (lf 8523833435) (lf 123157516910646))) (node (node (lf 14026940553) (lf 16040452263) (lf 1794139) (lf 3178773)) (node (lf 819742003801809042) (lf 1107986125593821334) (lf 53332690018385) (lf 3211601)) (node (lf 14966595743) (lf 106115691372719) (lf 8523735087) (lf 3506559)) (node (lf 1368103) (lf 14832738501) (lf 208915598884972) (lf 2064508))))) (node (node (node (node (node (lf 141839281831940) (lf 139652204838996) (lf 141839281831940) (lf 141839281831940)) (lf 11745419427) (lf 15906480269) (lf 1153060609606910172)) (node (lf 1812127763) (lf 3288719405) (lf 104576584825608357357961242) (lf 3375385)) (node (lf 18143619768341) (lf 35737953558553) (lf 12986944728738332016672) (lf 3490133)) (node (lf 14966579351) (lf 105015911309487) (lf 202317522370640) (lf 100065759117336))) (node (node (lf 11074117765) (lf 10994520702001000833058) (lf 14698602707) (lf 9445881521099733975230)) (node (lf 29139004497941) (lf 3959857203) (lf 68725987057749) (lf 3309867)) (node (lf 972861642219094152) (lf 106115557187765) (lf 7315431461) (lf 3514795)) (node (lf 88521357631641) (lf 35738356162593) (lf 2056403) (lf 117658213859356))) (node (node (lf 9887797112474236461060) (lf 130303739125925) (lf 1761367) (lf 3187075)) (node (lf 99516339658901) (lf 12550824083) (lf 139103322218653) (lf 3522871)) (node (lf 51129237069845) (lf 103915996946589) (lf 16846282987) (lf 3441003)) (node (lf 8265006124671490523280) (lf 5704884293) (lf 17114783927) (lf 1474612))) (node (node (lf 11678236816) (lf 4228243499) (lf 53332287348761) (lf 3227913)) (node (lf 47832447049751) (lf 34638441930791) (lf 12913288357932669026334) (lf 3178821)) (node (lf 2214846487) (lf 69823216705591) (lf 8389500973) (lf 3391869)) (node (lf 3557138469) (lf 6241787981) (lf 16980599019) (lf 117660227125306)))) (node (node (node (node (lf 10872832132) (lf 138553498501216) (lf 10872832132) (lf 10872832132)) (lf 11208532105) (lf 1513262256791060496) (lf 1153060608667254972)) (node (lf 14161191059) (lf 3288702993) (lf 14967070931) (lf 3490073)) (node (lf 31337759301641) (lf 11585104751532957909034) (lf 123710025179345) (lf 3490135)) (node (lf 35736342749213) (lf 140200551866527) (lf 202317387923504) (lf 116558433779736))) (node (node (lf 13221798021) (lf 102815948431523) (lf 1744981) (lf 17249067261)) (node (lf 46732801155093) (lf 3691405347) (lf 68725987057693) (lf 3178801)) (node (lf 32437673631771) (lf 103916399665325) (lf 195720318058532) (lf 3424613)) (node (lf 88521223381137) (lf 1441187619047669792) (lf 1126035161941164210) (lf 98967589650476))) (node (node (lf 95118293049477) (lf 130304812884109) (lf 122610110882003) (lf 3260675)) (node (lf 117110136316053) (lf 1387139475112869924) (lf 139103053652125) (lf 3522875)) (node (lf 88521223397525) (lf 9298023808194401632412) (lf 1941613) (lf 3441009)) (node (lf 2886000675) (lf 14228750533) (lf 17181884632) (lf 138550545711156))) (node (node (lf 5435957261) (lf 11879702695) (lf 15101272279) (lf 3326221)) (node (lf 118207768879251) (lf 93696104730988573316399126) (lf 140202699612375) (lf 3342663)) (node (lf 6375596059) (lf 69823216672799) (lf 138554371817676) (lf 3506557)) (node (lf 11611185315) (lf 7315497029) (lf 17114816731) (lf 116561118134336)))) (node (node (node (lf 4630585349) (lf 1450149) (lf 5839167571) (lf 14093884496544902529086)) (node (lf 7748434236364146507923) (lf 106114751783085) (lf 9224371956933029675162) (lf 3391773)) (node (lf 88520954929301) (lf 138001528627387) (lf 141302345474209) (lf 3277149)) (node (lf 53328528777241) (lf 9371810785588751548590) (lf 1007699) (lf 139648178307096))) (node (node (lf 145136608681988) (lf 1053944579064422562) (lf 12544200348022960848916) (lf 17249067201)) (node (lf 83418980732527781374738436) (lf 12282405043) (lf 105181121531399715726917660) (lf 3473717)) (node (lf 10404369013426501148690) (lf 139100906021037) (lf 196820500791334) (lf 3359079)) (node (lf 106113677861009) (lf 106115691421873) (lf 8523800631) (lf 1409068))) (node (node (lf 918828892453707908) (lf 8707709976289488486540) (lf 999917878962176150) (lf 3350935)) (node (lf 117110136283269) (lf 1387139475112755220) (lf 9298167940976408625308) (lf 3350935)) (node (lf 121508719763613) (lf 35738356244527) (lf 68726792478765) (lf 3391859)) (node (lf 11476983971) (lf 876635) (lf 8389615707) (lf 1490998))) (node (node (lf 5436219409) (lf 12819226795) (lf 14564368537) (lf 3260687)) (node (lf 100615985488019) (lf 855784546461073558) (lf 1843297) (lf 3260747)) (node (lf 10805829787) (lf 106115691405487) (lf 8523735147) (lf 3408255)) (node (lf 11611185285) (lf 7315496973) (lf 2072701) (lf 1736788)))) (node (node (node (lf 4630814725) (lf 32438747504683) (lf 5839151123) (lf 141304358985951)) (node (lf 46730922074131) (lf 106114751766673) (lf 53332555816989) (lf 3309861)) (node (lf 119307817394327) (lf 9224227824150620029082) (lf 9445746397715736690848) (lf 3375457)) (node (lf 53328528744465) (lf 9371806279240076607646) (lf 2056439) (lf 102265050841116))) (node (node (lf 83572548509828) (lf 11068532859376786292772) (lf 990910679573217428) (lf 141304224555201)) (node (lf 99516339626131) (lf 12550856883) (lf 139103053766813) (lf 3408183)) (node (lf 120409073868947) (lf 139101174472885) (lf 16040960235) (lf 3506535)) (node (lf 8264866511433774596240) (lf 1153027620231151776) (lf 2089207) (lf 138550008840236))) (node (node (lf 148437157003280) (lf 3288719403) (lf 1108007568553951382) (lf 3547567)) (node (lf 30238650343447) (lf 846776247694688404) (lf 69825498701911) (lf 3473729)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 8389501005) (lf 3449251)) (node (lf 29140078338083) (lf 1925339) (lf 8523833403) (lf 138550679928886))) (node (node (lf 11879587985) (lf 16040583343) (lf 6376104027) (lf 3211543)) (node (lf 963857191877664914) (lf 1107989974220062870) (lf 53332689952801) (lf 3375445)) (node (lf 10671579287) (lf 106115691372703) (lf 16040935598) (lf 3539327)) (node (lf 30239724199971) (lf 15906480325) (lf 208915598884956) (lf 2080894))))) (node (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 12282290339) (lf 1712209) (lf 1153060609606910140)) (node (lf 82814444134824463330082835) (lf 4362477615) (lf 14967087323) (lf 3408153)) (node (lf 13745439023113) (lf 35737953542169) (lf 12986944727638820388896) (lf 3539285)) (node (lf 14966841503) (lf 105015911309471) (lf 202317522370608) (lf 102264782405656))) (node (node (lf 13221601413) (lf 10994736874783114616866) (lf 14430134419) (lf 9445881521099197104318)) (node (lf 46731190542357) (lf 3557187619) (lf 53332555767837) (lf 3391789)) (node (lf 972865490711134344) (lf 106115557187757) (lf 23891640388) (lf 3539297)) (node (lf 106113677910173) (lf 35737953509409) (lf 2056371) (lf 123155772080156))) (node (node (lf 9887797121270329483268) (lf 130304812916909) (lf 65427317907479) (lf 3195139)) (node (lf 117108525703317) (lf 1482805) (lf 139103053717709) (lf 3359035)) (node (lf 10477894764999764770828) (lf 139100905971885) (lf 16040943787) (lf 3285391)) (node (lf 1335331) (lf 5704818693) (lf 16577650871) (lf 116560312827956))) (node (node (lf 1187857) (lf 4228243495) (lf 53332287332377) (lf 3178765)) (node (lf 10256777031044749778962) (lf 34638307581975) (lf 12913288357382577635358) (lf 3227973)) (node (lf 4228128799) (lf 69823216705583) (lf 68726792233005) (lf 3416479)) (node (lf 3020201989) (lf 7315529805) (lf 16980599003) (lf 123157785346106)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 1368229) (lf 15034097868) (lf 2089087)) (node (lf 10403111059) (lf 4362477585) (lf 16846151899) (lf 3522841)) (node (lf 84628054252200188107210772) (lf 11585104751532957909018) (lf 123710025179297) (lf 3539287)) (node (lf 35736342749209) (lf 140200551833775) (lf 1007735) (lf 117657945423896))) (node (node (lf 7231862348606289805445) (lf 129205167038635) (lf 12544200349672429731908) (lf 141304359002337)) (node (lf 29139004465157) (lf 3691405331) (lf 68725718556749) (lf 3375413)) (node (lf 32437539397651) (lf 103916399665309) (lf 7449665575) (lf 3457381)) (node (lf 106113677893785) (lf 1441187619047604256) (lf 2023543) (lf 100067101294636))) (node (node (lf 112711552966797) (lf 6936768500368374268044) (lf 119311441748119) (lf 3285391)) (node (lf 99516339626117) (lf 1387139475112869908) (lf 8265136760400524181660) (lf 3244351)) (node (lf 121506572230805) (lf 9298010295745849426076) (lf 893035) (lf 3457393)) (node (lf 11208532131) (lf 13691822212) (lf 2056315) (lf 139650057355316))) (node (node (lf 2214731785) (lf 12819243183) (lf 123709622509721) (lf 3162383)) (node (lf 100615985504407) (lf 105015642841255) (lf 1008928926708973726) (lf 3162443)) (node (lf 4228112407) (lf 96111964126363120197550110) (lf 130307833036972) (lf 3539325)) (node (lf 12148056227) (lf 5167947789) (lf 17114816699) (lf 117660629778496)))) (node (node (node (lf 1409392645) (lf 1351817) (lf 6107603027) (lf 14093884496544902398014)) (node (lf 1220629) (lf 12953460911) (lf 1810525) (lf 3490077)) (node (lf 84122774184073) (lf 138001528610971) (lf 9445746397716005191888) (lf 3211615)) (node (lf 35736342732817) (lf 9371810785588751548574) (lf 1007667) (lf 94568469331996))) (node (node (lf 9731907717) (lf 1417261) (lf 12544200349672429617172) (lf 141304358772929)) (node (lf 86321931657363) (lf 12550840499) (lf 139103322218715) (lf 3506485)) (node (lf 102815008792731) (lf 139100906021021) (lf 1925227) (lf 3408231)) (node (lf 123705863905425) (lf 141300197744817) (lf 974935) (lf 116559775957036))) (node (node (lf 253969) (lf 8707709974640019669132) (lf 9076798002144061571222) (lf 3416479)) (node (lf 7822122132367603810436) (lf 103366241173668) (lf 1826911) (lf 3375425)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 1024109) (lf 3424627)) (node (lf 15235113123) (lf 181426532859980) (lf 8389615675) (lf 116560447045686))) (node (node (lf 10805715085) (lf 16040452267) (lf 15101272217) (lf 3326223)) (node (lf 118209782145171) (lf 1107989974220161190) (lf 53332690051153) (lf 3342667)) (node (lf 10805829783) (lf 106115691405471) (lf 1040495) (lf 3441023)) (node (lf 12148056197) (lf 14832771277) (lf 68727732019293) (lf 1753174)))) (node (node (node (lf 10000343173) (lf 32438613270563) (lf 14430150867) (lf 141304358756543)) (node (lf 29139004465171) (lf 12953460881) (lf 68725718605909) (lf 3211559)) (node (lf 88520954912905) (lf 9224227824150619963546) (lf 9445746396616225063072) (lf 3408225)) (node (lf 53330676293657) (lf 1581121) (lf 2023651) (lf 105563585773596))) (node (node (lf 1155085) (lf 11068532859376786292748) (lf 972894631594852500) (lf 17248821441)) (node (lf 117108525670547) (lf 12282388643) (lf 139103322218709) (lf 3424567)) (node (lf 981871590655615122) (lf 106115557073053) (lf 15906726115) (lf 3539303)) (node (lf 8265006124671624773784) (lf 1153027620231053472) (lf 2023639) (lf 100067638165556))) (node (node (lf 1302673) (lf 3288719399) (lf 1777753) (lf 3383707)) (node (lf 47830836387863) (lf 103366241058964) (lf 53332690001951) (lf 3506497)) (node (lf 8117414155484147122316) (lf 69823350956087) (lf 8389500973) (lf 3187075)) (node (lf 3020202019) (lf 15705260236) (lf 8255266875) (lf 139650191573046))) (node (node (lf 7674638256168252833928) (lf 8781505959783715651750) (lf 6241869851) (lf 3227927)) (node (lf 963870386017198226) (lf 9076653868811560468630) (lf 12986944728738600517712) (lf 3391829)) (node (lf 12819095707) (lf 140200686117047) (lf 7449976881) (lf 85772107743256)) (node (lf 3691307043) (lf 13758931085) (lf 1711436586065690716) (lf 117661971955796))))) (node (node (node (node (node (lf 1335429) (lf 138552827412566) (lf 1335429) (lf 1335429)) (lf 12282355879) (lf 6510223437) (lf 1153060609606779068)) (node (lf 10134659219) (lf 35737416605713) (lf 16846135515) (lf 3424537)) (node (lf 48929945346069) (lf 1531963) (lf 123710025212121) (lf 3359063)) (node (lf 1318945) (lf 140200551866551) (lf 1657385143260282928) (lf 105563317338136))) (node (node (lf 11074183301) (lf 10994736881380318601250) (lf 14698569875) (lf 9445881518900173848766)) (node (lf 29138736029701) (lf 3557187603) (lf 68725987057741) (lf 3457325)) (node (lf 972865490711117960) (lf 106115557187741) (lf 23891640356) (lf 3375461)) (node (lf 106113677910169) (lf 11806208975238511067168) (lf 1859795) (lf 138548935098396))) (node (node (lf 86321394720901) (lf 130304812884133) (lf 103367511432038939215151174) (lf 3227907)) (node (lf 99516071190661) (lf 29140480991253) (lf 121510330736797) (lf 3391803)) (node (lf 10478164982626875818004) (lf 139100905971869) (lf 15772442795) (lf 3375473)) (node (lf 2617548835) (lf 1459212463857246212) (lf 2023641) (lf 117659824472116))) (node (node (lf 1140957193) (lf 7449600047) (lf 14564384981) (lf 3195149)) (node (lf 10256777044239291965458) (lf 93696104730989123407855654) (lf 140202833862871) (lf 3211591)) (node (lf 6375612447) (lf 69823216705567) (lf 139104127639725) (lf 3441021)) (node (lf 3557072901) (lf 5436448781) (lf 16980598971) (lf 138550948364346)))) (node (node (node (node (lf 872488965) (lf 139654889193596) (lf 872488965) (lf 872488965)) (lf 1450151) (lf 14027423888) (lf 69826438225983)) (node (lf 14161207443) (lf 11215908654132681342992) (lf 14967070875) (lf 3195163)) (node (lf 84628054252200188107210760) (lf 11585104751532957843482) (lf 141302345490593) (lf 3359067)) (node (lf 53330676293663) (lf 140200551833759) (lf 974931) (lf 123155503644696))) (node (node (lf 1122313) (lf 102816082649251) (lf 12544200349672429731860) (lf 141304359002305)) (node (lf 46732801187861) (lf 3959840803) (lf 51132995575837) (lf 3391797)) (node (lf 50031738724379) (lf 139100906021045) (lf 196820501119046) (lf 3506533)) (node (lf 106113677893777) (lf 11806208975238511067168) (lf 1040503) (lf 102266124582956))) (node (node (lf 918820095555379332) (lf 8707709976289488486564) (lf 122610110881943) (lf 3293443)) (node (lf 117108525670533) (lf 11363446580124630417428) (lf 9298167940976811344028) (lf 3277119)) (node (lf 121506840682645) (lf 1564735) (lf 8389501035) (lf 3482023)) (node (lf 11476967587) (lf 21878194247) (lf 8523849851) (lf 102266795671606))) (node (node (lf 3288473609) (lf 16040468655) (lf 14564384921) (lf 3211535)) (node (lf 118208171548823) (lf 100617327796375) (lf 1144037465621479582) (lf 3195211)) (node (lf 6375596055) (lf 96114251522628260181950494) (lf 1957999) (lf 3359103)) (node (lf 99517413499043) (lf 7315628109) (lf 16846250171) (lf 123158187999296)))) (node (node (node (lf 2483134469) (lf 96768164659336) (lf 5704933395) (lf 14093884496544365527102)) (node (lf 15944596496403) (lf 12953460909) (lf 53332555817045) (lf 3522845)) (node (lf 119307280507029) (lf 7010609527555859234970) (lf 9445746397716005191840) (lf 3277151)) (node (lf 53330676293661) (lf 9371810785588751483038) (lf 679987) (lf 98966515908636))) (node (node (lf 10268778629) (lf 26941055131685) (lf 121510599237781) (lf 17249050849)) (node (lf 99516071190675) (lf 12148170915) (lf 139103053766869) (lf 3522869)) (node (lf 102814874558611) (lf 106115557138605) (lf 7315742763) (lf 3424615)) (node (lf 123708011454617) (lf 869299194305052832) (lf 974903) (lf 117659287601196))) (node (node (lf 385041) (lf 8707709976289488437388) (lf 1108004270019068054) (lf 3449251)) (node (lf 1237015) (lf 103366241173652) (lf 53332690034775) (lf 3408193)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 893005) (lf 3539315)) (node (lf 8338730055520019054755) (lf 1794253) (lf 8523833451) (lf 117659958689846))) (node (node (lf 10805715081) (lf 12819226791) (lf 1008925627905638552) (lf 3358995)) (node (lf 118209782210711) (lf 1107989974220161174) (lf 53332690051105) (lf 3178833)) (node (lf 12819112095) (lf 140200686117051) (lf 909359) (lf 3473791)) (node (lf 99517413499013) (lf 15906513101) (lf 1711436586065690716) (lf 1835104)))) (node (node (node (lf 13221568645) (lf 58827831877675) (lf 14698586323) (lf 9445881521099734106334)) (node (lf 46731190509587) (lf 1466419) (lf 51133398294557) (lf 3227943)) (node (lf 720660063086346376) (lf 9224218816401005428890) (lf 15772442787) (lf 3440993)) (node (lf 53330676293649) (lf 35738356228145) (lf 2023635) (lf 1277980))) (node (node (lf 24740957921293) (lf 11068532859376786243596) (lf 990909030104334484) (lf 1157564759124213952)) (node (lf 117110136283283) (lf 12282388627) (lf 123709890928797) (lf 3473719)) (node (lf 981886983952621714) (lf 139101174472877) (lf 15906726059) (lf 3359083)) (node (lf 8265006124671624773776) (lf 1153027620096835744) (lf 2023607) (lf 102266661453876))) (node (node (lf 1433745) (lf 4228259887) (lf 53332287348821) (lf 3178761)) (node (lf 47832447000599) (lf 1499191) (lf 69825498701855) (lf 3522881)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 7315497005) (lf 3219847)) (node (lf 3557072931) (lf 1679437) (lf 8255135803) (lf 105565599039546))) (node (node (lf 1812111379) (lf 1450033) (lf 6376087579) (lf 3277079)) (node (lf 963870386419851410) (lf 35737953558581) (lf 12986944728738600517664) (lf 3424597)) (node (lf 14966579355) (lf 140200686117039) (lf 7449747505) (lf 94568200896536)) (node (lf 3691372583) (lf 15906611405) (lf 208915598770268) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p2296177 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163c4da49c18a8a08c24dfc1eb045609324dec2a305a126ee3b385f69373173c30a46418eba190400146e58eb21b92331c7590cc51d8e22b8459084613ba32ac5b70fb9047632a876280770a5c1dc401d80ee007408e803a936f1ccc3b049b5859a217642e842e936717544d8c4ab0bf51bd637a83d48cbb19744c149af88ca02ac4d549ad821e20c41d849ab82221abc16649a9899210ea45fc2f905ee09dc45f420b85e6082c16c49a7933e247c2fd49a585b216a421e49a38b360bd24d0c72d0a4d267e251842e933b0c0c1a882a9074e266e41b89829333164c217499785420b2a4cac30505a5264e16789918b2e10ba4c7c5fd131b247c217498b88d6172a4c4c5f9130f21ec2c54985840a223a4c1c0df0b720ba2355c29b0526018a147c28f0d56016a4c0c5f911a31494396c8d10e591a2e461868a8d1b15542fc46878eb61a1a32dc65b0d1925fe23885ca8cdf19bc02d497d8a4e20b4168497b869e0ef24bcc0d105ad25de0bf813e92eb013412a49598ad225624b9c5e10ff525c6441850492df18dc40648a381ea0be2378c6f107a921860c883aa8dfb218437e4751882616d421888a30df61dc43a8496d81e2115a27bc4f7021925ae232819d021925a62ac852692cf0d3c17a496588de172a4b1c0d705ed258623a85ca92bf0cfc31c860a92bb03c417b495b815610c208cc119042d1bce10282f48c9b0f5432686f292b3013412b49578e461a2a4aac2f905ea035c1a7810d074e20c6418868692a70ccc116825492a303c417c494f851215742ea83510bf220fc1d4494d833a221c2fc46ed880e10241ea80430dda1d74332494b897a11c4220494981560b4a383c7710e0d251e0448489027925160d9829d0779250e1918941856a0b52367c05b06de19cc3a286ce927f05e433cc07b00c502ce00180b30c821d7433c493d8676181a49dc8350ec124e61be8620926f01ec13780628c87190c37683d4926b15d426d861692670a8c16549318ebe1912497c28d125b10242c5492b8b9e17e20e1c2a305a2212c2fc41bd837a01740e1492980de01b41d7492782fe123c27746198826112230bc6190b1a185a492c5db0615248e41682ca924317541a885fb107e0eb248fc7670dff1d6c37f491d8b2a17ea48dc69500c604d41c2831a8d2b08a434a49198aea160a48bc5c505ed245631788888ddf1bbc1ea491385520d44186491186560c6a34ac3830631196632c8694871718ac303438987120e2c031490f8c5a243627385c10c45242e115831e91930dcc464490989b61852483c17306360c7c475c17711d52416148806292070cd43034901870e0bda465c20707060bca32ac655119523fe2f188fd8bca0f7247dc3410c0d23e643a876091ef0dfc1c0806291eb128c28248f386e20bda478c20700c523b623988ec91df217421848ed818a048a475c27300c523a645283b091cf07bc46f46938eca1a4a472c3b1114a0b4a471c5c3071e0bda470c3fb07f2180a46fc34505a923762f08602864317b419048db8b9e23662b185f891af12c446ac5d50bf5234e2c985fa91a31d3c3b448cf840a0af417c48cd86fa170c31048cb8e3a1412464c37500c51c06396874f0e0122f610388bd06f2231e2d082fa918b081415e82f291871c8c3b548c184da22fe0bb8062917b0de417946978cb61a5a353c74f0d4d22ee14a806291731d24394c7650e5122de0f682d4916b0cec16a48b3883e10ea458c4ab029122be2098430915b12c42fe48ab8cf61a3e3af868e8d4b1d9435248a986760b5a453c2b9016e0b5a452c81d0dad1a863af86a09087210c34948a388261662395c75b0e5522863ff86311005227e2df85ca913b1dbc1d6489b90ea1c6a44cc5bd08ce172a35cc6b90ee21a0a44bc5770ae2225602d83d50cde224e3af86ee91230f6c268488f85ea0be40c080fa8cbb1ae432e86d50755223625f843a9117132430348898bc21812443c83f0761221627f88838dba1c863918720910313fc43fc7630eca1c7243ec41d08ad21ee41e874890f321d43a34867857202fc16b476f90ce1dba39bc75b0e6d1b0e32d86c290ef12940cb84fe90eb1dc43b74873817e2062438c2b305ed21be2f385aa90db1dd435ec75b0d7921ae22487750e131d6c3844869883e16aa433c7710da9219616686b78cb61ada431c41d08a11abe35788618eca1a1242fc5990bf61d443b8876090bb212435a485b8172108421d4859896217ea42bc7510b31197e02d80330cda1d7432f485581a20b6a33ac6eb0ca7016c329867490a7078c165485183a60822427c1a90372018a426c46f0fe9212e32b876690931964381484785460b32420c19d1081211641f83aa90871d9436b4841875617ec41fc6d7107b1d943b1483b88e6172a41cc7270e671dc439948378daa20d63b886b89067074429048318eb61b62020c149028e0104096812b0c93000c02d86450ebe19ba323c0030c92191a417c527105b1acc415c74f0e5920a615082cc8dbf196c36f4827896e13141ee48258eca1bf2411c05d00be0e42410c00307aa191c3ac86f08d6312f430146578cae1ac240fc5d50bf120763b286ae8d5719b43ae86aa903707c416a481983da07d40054817839e002a40ac4bb09960f720ffc1ff0aee14c2254c4070952141224dc49b09ae13fa409c2890751204617f83030f01) (ReplayFast.packedGroup 6 0x2abe15e8aad857e002a155c2ab055a1912443c8870bfd1e6e19c879a955724ac554c87b0b092a9e343871e954b20ac3b485f8954716c426d8610954317e443d858293d718c423589ea953f16f422d845101f217240c083ba82df0cdc0b749f793ee1e5254eca630f312a6e531879e915f11844574a99868602ec16d4a8588ca128c54285f6952f0acc16c4a9588c22732549c4650812066c47a4189825606240a348978b1616142048407112d21b61b182a9142621b44c14a91894617dc3b3872b1521285e16b802703de285a548ca0f151f07642934a8d86fa18cc1dd4a8b86f20eea544c465133d21062518840950f20f42fd4a858ece1bfc21a416f87760efc14d88f682c7058c0b784fe82c30d540b083aa95070ac420b870e82c305841864a81855e0c42527c6e106d2293c44a44e18de21ba444a84e1079d29fe16a82dd05720adc5314a7d83320ec253dc7a506861ee253cc5730c2529de53287a494eb12b42ad85f694e70ae40054a71833228b2537c5710a5d15360cc864e8a57164c2ee85df07d21bd2291ca3d0a56155c37044318aae153429186f50ca2105c04d843094db06741d54a6b83f214c21b4c36b06d219ba534c43f0de1299e0cb83aa94b30fa452c4a658176298e066800a94c3125c27f4a5f85660b5a52ec3e307c210d252dc345068e1e521f4c42f07d210c252cc64d0e2612ca34ec6450d39120e20a812f093e11ec2414a57869e282252ac18d06aa0eaa529c18d02de043223dc41508f610ba528c0ab108d19ee33d80e682cf05940b38614946f176c26f8a3686cb176c1b28a4f8af2184a295ca3d0a560f0c370498b8b7a262a526c7110ee9292e0668a4983ee0b7250ec5b301be136c50e4a4786a20eac522c6d510ea290a517c0ab145d290e1ab8a1094830b5c0e68027142d28fe2ba85af0c2128f62a685269477105424b842e947315cc2a68584946f0d9c30a487990f21612430c35710c128d61a3860694670efc1dd837b0d5528c606b82fc945f211c1ab8a2a945b23a44234a2b914a0eaa50cca1908ad28a61af83610c9d289e2ed83571211289629d857a9447021c07d4a218f661e7c4738a16943f06740c887a4943b104c232896b08921a0e3838682943722e42c24a1981ee13bc2284a178176002a50ac465014a12942174a138bb62422508c5db1411283e15982d484df09bc2bd4a0d892e128437a4a0b8bb60d5c1d4876f8ede2822484c5b1121128262d785750c2513de06f841308ca1ab435a870712ae212436984f7085d281e26c84df1129021620b80d90109281619f89ee9407105c2174a018c7218ac3f849ff8ad227f62b383dc93f702ac16649f9856e07bc16a49f7801627d615c80bb05ad1a8e2038894844b000c351822493e704c445580e493e321d430949ef8c0e182c2f185e50ad20f724f4c9830da60d3c26a8622923720c408842e78b660b9a482c4ab032e051a3b8c17b011a03fa3b2c331009209323afc1df0c911d76142854f11291d6e14c89048b3b0aec11581eb040a075c2ce82f905ea03b41c1806300720a6410b475984560e541ee475785421d04166881d0d75124e2f8849286430aec1c383208eab0b0c160800a887f0a94153864688031d54200825307fa10fa3aac3ff07f610fa3a9c03500f91d3e1928293053623243a6c063026a0c5a09dc4890be204ec3a2c2c1063d1d0e2d4843e8e830a84174413b8be2002c09d82c3063d04ee09d800a8e4708b41ee47198c8e158437846ef8662246a0e1c5d503851b4e2dc89e88ca31b4c32846d18da61b42340c6d30d0119ae369866a80071c64001464b8e8a192a34fc7590d3d19f63ac867c8dd31d6437446e18ebe1bba322c75f0c89199e3af866680b71d7402d46a98dc21aa2388c75b0e211c3e3b2870e8ce31d9433846c78eca1b1a385c7230e151cfe3a7874c8e731d3c39c46778ee219da241c771090502163b880848b331d5c2cc47118eaa1662387c7530b3114e63a185388cef1cfc29c46718e8214e2241c70f090519b63888482810b19dc042405b8cda016a327c67100b5000e32780028c97192c00146518ca2000a48dc2bb123527a623089e891c70e3c47141ff8b6e07fa4a9c56712a51a5615d869491970aec4654893870e224a438c5bf10e1239e15b88e690a309c442849c184ea27024a3c14d128d27b62ba85308c6b0df431a83bc93d7139c28b49e98826037c22449318cfe0c7618e805a8cf7000c498867a9127170c2f6862887ab0f5444987148c8b191400149e7806a085a13ec56f04f91b2e37086ca8d8b1dc436248c180f623024f2c0f505ed215e3b8885693c708ac18c43958bde0c621c9c39500c20e4a4f0c5c501ee0bda471c5c309d2238c4efc5a50c45121e24384850c4526464c882cc88030ffc200825293bb07cc10b49db931a17ea4ecc0f108a5275615d833113a9275e15d89d58bde08b418c49d38bde14ec29f86210b420c624e8c297077d1a6602d866d0eba1a6222cc22d062d114e229859f08b119ce2e785fa863b1d143394317863a169418b49cf890e122418d49cd882610ba4e5c2f705ea03b447849c9840e0bd21bcc37b06f2018a4e3c29d1175230e2e185438c4a188c2a1857a8c4f0e341c780628c4b189c2cd86248e071c0c46185fe938b17ec2c9842c89a70a7403144cf89a60f5c26749c38b22)) (q (ReplayFast.packedGroup 6 0x1f2418287ee811b02340bd4b85970a1f1243dc5550946161443d85f695bf15d456f499f89460b242ff891f133d20460cb84a510212d465a882dc974f17543f04ba593ea2e8e5cf8ba1801622de15b88b6973f03345ca4aab8aaa2aaa5cec087122221c25cdc32d05ad1c0e05284b10e0610ba5ccc76f07592e5e2f382b5065e0c6a5c9c799068e27d45c982b700162a745cac1f505b92e4e3cc89f505aa0b5c0f68a9c9723176c5138a4d8552293251ac495094a28d43cc4b8b87422202435c4130b6a136c5c5857503f221aa5c7c7eb05121ed25c6c55515e61cbc39588490ece2da2396c5550e5a2bca5c5c5750b6214c439d873701ae1dd417b834f12692e262a3827304612e1e3ea83010f892e1618287ea95e7155429343698b660da4337887f89be1852408caf309fd15f6408878289fb173c26d84fd154615fc2be887e89fb1dcc3bc883d0e4217dc2c084fc96fb15542e78b7c970716bc4f64b818fae0c043e34b7d8bee1f062d78b7c8e2b1c543e087d08e2b0c1438a4b7f83760ef25bec5750ec22a2e39985308e77136c2ba85310e761cdc3858775151611224dbc575136e14c23c6c78d16f61ffc23187fc96f7119423088048f1b1e2c3c7845f0f191f063e083010f0d1c5640887bc84b71914323871509ca0d5c18583ad04b601a43274b798d4615fc33b4b77833e0e8c18581c904b619220bdc17b01f513e63b4873f0ec221d42ba891909f218424f8c5cf0b5e15d44958aab0ec20e7c4f84b7589622a525b9c0af01461e2a5b8c4ab110126c62e789b096df0c141d548a3857e228a488c62b070e0d2a463c2b512210bce46382f296db17c41ee4b6b84e609dc0eb4b69933217da42ac34310a9268614e829506f2018c07682fa88d303c42e2846910f9236e4d088da96cf078c2b182cb0dc716542fc46418c821b8c1e34b65824e05d40914b6384be141427f807302e2193a5b0c69f0c9d0986130825d0a612d7e0ef81e7087e191404e82cc96bb077c3234b5b835e06940314b5980de01c42c54af186fa170c1dd83b913be24da281c485090e2bc430f406d80e201b4281411d823a17fa515c633052e05bc0f8833705aa0b741dc82b7003a0dfc428c209042d04264288216820b04140848a2b05992146428824c967b1074233843a8ab70d6c2ad849916792d5e2e885530bf1156e2fd85ff0ba6156a5aac19d076124fe38b84e48a870a7414a85bb0c6623dc1dd893f0a852d4e2aa892a8e5b1cb449548d3907a209425188d315112d4616b82b910312d3e3b0892a8ebb0a342adc55b0eb92d3622e85ca909f0dfc4274b33859a2ccc2fd4b4b89ce114422985a3084a03e40c08622969306745a3c465094613fa44dc615113613fa43cc8790c252d163b987290a492d0e04d80a90c892d06504857510f12cfe0628440967b129c5924a7f868629fa59dc55b0bfd0fbe2fd85f907de12643784b398b7618cc41d4b3789ba135c44a4b358b7e20ea599c095092a10ea4cac9950596029c21f4b318cde193c322843f01320b32597c52110d12cb62f485eb09da15ec31249df82ea05e44ef4987930e17fa42ec0ab10ba1db43b386b70dfe264242ec0ab123a17ec4fd859310b92cae22782f6965315bc5354b27854e1912591c54f16452c96142875d112a2c8e2e885f88af315e42b98894934f104c25189a6910322042fd4b2183e6012c12b824d0a7e08ca579caf30e392c7e504855516352c762ba85af0aaa184458dc8f9125526de4db892a963303c44b684530b52187417b487f8bee21fc27e4b178b5e15d42974b15952e07642938b138e5a17fa588c4db09ba1b3a4d2c0cb13492c3e25185fe93bf277c17b4b0d8422049257cc45708a2060c04380f895eb2bd453646c18d821af4385877515f12c2e063800a8ec7114c22b87630b5206144f04b0983e2237a435c2f505f20d3c06b886b0c2d2c1e02d866500852c160928127010e03fa4c6c3af131a161a580c5d71601111e20984469607107421c4a078aea282430b85d7140d2c062ec889495ff035c2294afd819210f400f812295f7176430846a388121a8a57cc4490b26242227bc2a1015613dc4fd4af7832e02bc1d88af5914a0b324f7c5590b0917962f284b70c0d1ebe4f787ae95e720942174af186fe15ea545c593154522ee5778a8b06f2069445d83b895df06bc576c29d077d2bae13d857a95d320744fd470181561d5a216c5250e0210b237ec191085e1bf40864ae790ae1ab2341c4490d060432572c2b713092b8e2dd85e10b552b86315862095bf21e45514add83da002a56dc62b0b952b662d4843a95af1f3c2ea87da95ab1c443b34ad386b62b460c783aa935f067418289ae931b1cfc36d48d7814a12c44c688d6959f0a242ae83ad107e17e2566c305075622945284ac78b7a119c431427984ee09e4310491b8c62262a299c58f0826105c29986450dce0f3a008c0a711ca0ec4008891a84e309c45634013814e004c0888685103a2094167801b12b523be0f382ce8027004400988ee95972b2400589e38582278a564c2c3026e0c6a563c1d304612b16150835d05d12b0e0f882b506560b52560c1f1141d2afe01380d4957b0acc17a48f3857623ca477c8ef059d2aee0a3814902d2011455cc6670cdd259e0fc8966956f0f3c37486f0956b05d407c4ab380520f32558c2b305f1) (ReplayFast.packedGroup 6 0x1bf625886fc9753031c0fa82d895fb11cc00285bd0b7e167c064803715fa2e765b280fe971b08b418f4b79865a2e925adc6b3105621ea596c3510ead2cae2b38604963711cc4884acf80ba00e407f8124956f16ec3fd45078aba141a2c0c58116f1286623284a310b9122e5cf800a86e7061424584ee839f0dcc18f81cf046128161b882bb05e9279e0f989e693c3171404649df89b6136455b499f819e02f605e800a931f1cdc3ba8a10930b0c943f042518ab221ec45c8918846708cc128496986f2278403143838576081c1c182f4907310e421d8029010e002a3c3c2f50b52114234ec93909e618345d587c30d3a1fe431c889f08ba22ec3cf81930f0e028c3f988d10fea136c41c871b0e4e13fc24a887b140a1eca43dc1e312d120e62ba85af0e6621d4298893503f20d3c43d478791761e7c2ba85af0c72227c22e84f3020210ac0558477088612943c3803b10f61ecc0fc81e30ab214c441c8526917718e41a088ba90f716fc31c82f5053e00ec4be87b280770cfc01d47878b5e0d3c1b887e10bb628443b98777104a1ca45418739086a28ec58b83c5079e1b9c32281df0a451a7630684f30f0e1fd446887f30156119416f85750946173c2aa8b7d171a21ec12e81c703ce267c10084170d3923462df841d08ce2b1c50c83d7090a214659e8ab308711e1e2e7855516361c562ba8aa28e0723e4508457d865e22da299c0091309141e41e85fe874b109407a845a85f70cc409b815c83030be40c082f484b71c542be878683971e4418087da80a70bec02985bb0a66172c22e87890aaa1c0c221846b08ce2ec442887e10baa2eac3fb87e90fe6141c0ce84a315220d3c2fc83a5162a23444408acf0ec21db43b38095078a1ecc36287330dbe1a5c37f898f14760d0c1d685970b1e105c3cf857f061605240c485310396096a428cba9070e0aec595484f8bda0e1c310470385f61e245d5805305f614cc3818789176216ec159884f152e076410682f5070e2ee43f0484f856616ec4ef80bf01a60e3c51182f9040a002a381c0530aaa0bec2dd85330b9611743c48bb117561fcc3fa884f08261c0c3cf832d0fc2175455281d9152e2ecc0668ae50015213e15985bb141e0b5c10689df05f20e3c5114543865a2e7217dc0530b7614cc2e5845d0f120bec2a18471131624e4427855506720c8c3f085d50fe61fd4281879e8a8716ec2e5855508ba1fdc3e983010f8628ac59687b30fc217542fc8aa50ec21db43b3876b03b207740f287330d2e1cac39081ff0a4a150c19c879f0956064c08e84a90812010405280970c81150e45b854316b60efc02f807710a12cb6191837716592dfe2b8821f0a712d6e47b8b2d8a860ee2281c413096202944c740538f12140c3fc805317612bbe3ec83030fdd142e2f086230c3e09ec57740538bc214cc2dd85cb0f122eac1598053175a11ac233850b0c3e2bbe2bd83d907b614ec3018605068e1332285c5bb0b96119c23582b30bc2113c275844b05f216ac102820d0a42283c1ec853d068e133430145078b760acc5d688710427113c46140538b7617842e582b31612141c16b82d9068e083410981ed03ea085417a82f9071e03ec313808f0b5614841ec83db0a82014c30f850b09d9141e2dd82b3175a17842e589df071e288c17c82050422083c31385070016034c01084770a16187c2bd83db0a8210a42d5450b8a1a142c03e45078bc202fc04584770b5614842a0853d0c3e141c30149df8b760acc5d688711186060c511497d8ab2078c4be45038a660bec3c487f90a060cec49cc7c309a70c043e942fb86fa16ec2e589df1186134c17d8b5b12720ef24efc37d00c222f45d685a5057e188c22780fa89a716ec2e5898b09a6018445e8bad0c6b0afc07d44d386fa230c28684e909a618d217dc37d05f6017c030829516fd0bee1be88c305f624e614e820f00c6060c17942fb86fa230c2dd85cb077a277c031807505f616945958b2c85f716ec1be83bd13be0ee446185cb127215ec1ec83db0a7615142768467089e133443882f705f6180c15d820d04a20d32468c8d10bf924562c685f8909f150c1dc884f077d140e2f085bb0b96150c48a8607077e0ee41ff851102ee23dc5778bbd0a060f725dec3ff0b760f6c29d84cd0c3e226427649c5884220642d482d88a6714cc3c448f5904a20f44e243a58946261c2ff83a50ed61c8447a4bb783b22a925d3c4c709720f725cecba70bf114ce319853317552c4e21e843b0782125455ccb130a49244621e843b07f20f32299cbb7177a18ac3fc8a97012a283c31886330fd21fdc0ce85550a6608d456183430fc21e7c4d984ab0eda1d9c3b486970e561cfc482814903121494497812f07da006444b8045050a2ae2299c6330fd218c43fb819d141e2a5c2dd87b3173a14cc379834f070e2e9c56745338f66155431887f70c66025415985bb00162a6c00680d3019a12ac3f9891108ca234c38182f5171a1cd40fc81dd0a652e7654b8a0f0c662ecc5ce4bbd856618ac2dd81d9041a0bd41c387e117771fe45dcc5d515492ede3198bb0976b0b7454ec8b715392ece15c80bb05b104760c984ab02392ec63f48baf86061f4a5d6c207071a0bd25d5c7e9060a1f0a552c555154a2bca5d4c5ed070e0aec44982f505ee081c226857b0a8216aa4c2c2bd13091bce15e86f282f7))) (q (q (ReplayFast.packedGroup 6 0x25cc44540138b5a12242e580130b231fdc2358bfa8027164400947ef89760f72009c30500261fca2c8c5ad0912172c2b5c46717f512262d785910ad612222dac80d0fdd122624486330ca915ae2b585af0b2216dc48e456b980e0c142c88a19135e16bc2c88655180e0c142f985c90ad516462da810100a6301c2d7858d0b222344559886511412ace08085b500a6301c4688a190fe5234608085b5180e014c2c885c917f610742aa8bf88b6b301c2d7858f0b1a16d43f8863d101a234455988028b6b301c2d7858d0b220c142da880310cb27ec32b8bf48b6b16bc6038305073a17cc2c8863f08e216d42aa8809122a10744324c07980630162d787fa980718ac3fc48d191a23002406c63d0c662032600c5b5101125be600896f101d3006315863110152ffe1448b54935f16dc3ea40138b2227ec32b86d90d6a255c055858f033a11944d7896b00260eac5e983b102da097c32f4bfd897a23825d3c095174d2fee2da87f48ad716dc2b54bf9922a2196589876d012a21925fbc5b70b6a1f5a07cc41d01f2115a5d3c495167915ae2c88bf70cae0b2c0ec82cd0132028c053819d0b1a1e642aa885303be253448a87ad0c8a09fc14682850ec21db433786c50dbe05841d587e1069e17b402483311592002c025824d04ae08b42b58ba717e12fde2c68bf58ece1a325f9c82f059512262db87d0827f05540af8489027d2fc606783c90881273e4e783dc97df275c1ee4bed81560c144b54beb89aa185a559c0ab17d1053619a814c805310e4014843a91c310e421d88e115652fa625185551513247c5444be788ca1fda5f2c423092522ae04181311156039a5f1c35707552f8615d82f88d83136c3604bdf8c6e262a5eec33304ad2f6e31c83290c092f6631b85ca97af18e41b8c329076e0dc410783b88d3f1a7c5144bd583be2cc25e9c19f16db0a341d8469b83ea2db20f4c0df0e01000e001869b03d12f4623e875c844b072411241cf839e0c6a340c6811419278617a89e105e502b605682d2979f164c51f489d913a28425e2c42100152db606382dc923f247c2fb495d8b8a25725b5c32f05ad2d2e0f98bc4957f07c416e4a1b867628165078abf14bd278e2e08b4a85cf0bfc150835d05cd26fe0c8899c92cb16f44b2436b86d6281a4bac2890e9d25462ba87c312a21d3c3d9495185121eca491c2a105fe215643d81e312451d961c387fa8e9f15642c287490e8b1ca443d46ef85420bfc16546af83020e0c03145f18946221a2e3c16d0219167650d85268a932294414451f8d5e043212ac5b10f8d0126198804904aa26fa1dbc5bf14090956198822b0092095416083b7026a0c5c18f88c116da0ffc0ad4255866208ac02481eb04a90ab62df89508093001c2f88331009a012415644018aea2aaa1dbc75b137d0c56129824d03a3152c547414d8bce222a0a5c22b06620b040a58471029a169c2d18319063e01240be81eb137e0a645b5806282970b041158331029611cc0a685a306320c7c0be804904560cc44df859d05320e240e8414b8662001c2f8851f055a278c16083150b8e15241158317011a168c09a814b080217b42e6874f0fd20edc17b87f70ff61bbc1ae87d28ddf0ea436a86d710ea20f44848b53100d100617b825a876f147c19880070be20ab4026827f137d052e355840102960eda28fc0490eca2304136851f02fa0a640314549883a119c0a6451f8456001c2f8833102b61d1426383dc84930a844c140498456001c2f883310582013402483dd11920e2428f87450bde05f4377839916d609ec12485488ecb08ac00385f106620b040f589bf0eca01341ee851f0e8a2dac0be80628e9f001c2f883310bce13244ff86088b8f167c2e3814c862b07bc42a41d184da1d3c1cc414d979e08ac00385f1066224440e88439098e05343a283dc83a308ac19882c1000e0f341fd83f907fa25d412981d1118209b43a7815b062a05f42d585bf0b760e625e7c22b000e17c419882ad098e10e41fd81eb12e920b641682d2979b028c0c888e4979718ac2f08bc98c0a0ffc30347ef8fe218c43f7491d8fba18c43ec490b903a20f448e82cc91230ad416b475587b22242056c0ad087d17c619881390be21d544854bc78136280a50dc575143523f647e8606978b012c12b4bc3856e29ca5b4c825107a2da24c9c82513251d162f78744978308a41264bbf8be204e418d43958a7e0e525dec31d0cfe039a34cc18105ea075c139839683431a640d046b98d720ba25dcc34f06a2188c2f687e090c72e9c21d40f9883a218c57c81831222001407c4ac58b662b125d9c13902b9124e09c8492975b25cc25b8602972300e408f4a4f8b66293a435c45f10d5291e1818a468dfb029437e44f98b5e13e2380c3010e0113de18084f6964b0c1452840858136021238ac4a30b9e17ec3b088750e292bd61468b248e7716d439d410b860a2bd2082c10b02092cb62d88b9080230c1400844838bbe120a590c2ff165920e62d38838934f117c4d34ae5800e2c82565c00915c905be319816e945f0cc45654a1d860a28ba3acc30314390ab61608758810b0ab404249e78532279a5d5c5c3175925b62e2896c95330ae454c490780ba241a451c5c511450e962e283a496db17bc5b64a6f87520ec41a9819f0c9d1b0e20a84170ca21bac37a83cf14dd16664c186c30b31) (ReplayFast.packedGroup 6 0x2f8c56983a9016202840cf818f0d921b1c35e8773158a0164173416388de2134223816317f1111e1ae82ff01c71b0407180e1088e19220b1c35d05fe1b0406b81630f65111e1ae84db106a1c1c43a82e7088e14b430b4163809205546028163001507ee2ed82a106ba20d43628875158a0c3451b8615010611fc4f940e581421d8a02cc05901ca07ec49843cb833e0ebc039850486d302c44774313916e229c34d800a82c707cc01b804b005a0f2c18940598ca2192c322867f01ca016402a816306d2175c50643cb981e0f2c14889588c930bfc35686d510521bbc1d480b103b60a1c140864893bb15d43a7442589b6117c5bb40eb8b7a1094075845681830d2401b80c100962d94093802d0356018c1488b3f079526e603d87d292a30a445e048bf8f320d1c4fa8bb48e47302416e414b82960cc42d485a3083e1084005831911161c8a028c34907fa014209ec319027a0c7a1fdc3fb0ad921be15b800a879b065c25583cc8fdf15d454546c18d821d02385c4a5032e226c2c9870a873315e4580861282fb0284501413d82fa04f2114c0c7149105562f38335016a0b0c09b8ac9063e08b4114839902aa056402687ee908b0b0c09b8b8d07b920462e78b8b0b9e26e454387728ef3030c15a8b9a8ec7105c4da473b815e1cde2a483aa8e6b176c3f042db83ee0b6a038c0710a091c2e2ed88110fc2025434c46af815e20a21e6c8450ce5009601283cc8d330ad45b541bf858606fa1ccc17707310e5e15a886e8627012c600426d86ba0d5c3e741bf884a2fc208dc911005610f203dc7fb023601ec05c87630fee09b43fa40b9856606fc05c80c8837f00dc06582d903da04565e289108193032c16c8ba915b902e605b80e9024501ee3f487f70f8616fc08d807b006e00e405c8211042a032407480ed022a018c48883830b4e16a434c800a8193233c55682f88173046c3b186af13860c4a03dc6af0b7e046c1cb870b166a18fc05c80e901da25443bc8575019207cc09381bf00f601d44f3802d03f20f0429887350e6e1ca43ba85251486152c5ee87e08e171d8c4e143978d5e16fc08d870b0ec602e406b80e901da1fd445f873b12a2002c0fc8396917f16fc05c80ed0fea035c0648127037e1cec4a881f913cd1de60058205072d02e609188cf01720324005470b82361abc3b183128d5f046c3b18779006e00e435789c30e151abe01c80370b7e031455789110422085407485a70b52002c35786988e17046c3b185bf117e035c076806307061f8438587f4917f16fc4678c0502422ab445f47798236302c0768bf30ef2018c0d58c11024d1de610389dc8e17136c51387790e16304a4eec951072e0a444ee800a982718643f94c1181da3014102839712a1302e2df8123119e30125e7cbcf08912abe06281230242302c01b8aaf117d25d62ba8974935303144d44bf381d202d40914ab18b2a2fca544c45f10ed298619987aa92cf15d439988750a62259c49a48cb82da1122248c4910851231619587ba8937126c44a47638b8a1d8a460c32f05a921ae26c8a608eb7264436b47098b5225b208dc11b0ff50e5e0f5875b042d046e3fb8397023509b63f982b304d90e5e2df8117872e02dc0638117119e002a1cbc5bf152e2064074820d1561046e2df811b022e233c3f4847308de117460283968237046c3f443978f860c4e5fc87f28237046c239884d0fe6136c06b845d0c321c243ba8a270fc20aec136c5bf10d5046e3f4811b057e11cc2df884d04af21ac3f9411b8b7e233c0058037023616fc08f825704da0bdc14f87e10bb611cc4268a270ee61c3c20987f284db05dc544839684af047c2df88cf05762f8417b88bf118201d4005847308de083401683cb07ae0f641fd84290a4216ac189825712a1046e2df88cf181a16fc46788c51816047c08d81a311e20e5c176826d042e002c0f98950918b302c46588c5070a018a607cc0b0346018a462cc0b118a23c40d1811f181b00dc0054c0b807206ac08f48f191e20bca578c5e715e1264640e8825132130260fb800a939b129405789cc90cb0d24432444789b6111a056c0ad0595301e2f3860497f31fd43cf84db16ed046e08d8bf8980b02d4060800a96ef104c5bb4c0182be00b426583ca97f306ac45f4bf585b207d448840bf817e034c0054255802609543e64bf1826e024a5bbc0af10212cfe2b48256961b06cc0d380628033006455d401380262c32077c121024e03bc01c806296330d6414283a8961b16dc3e94af186661812570c9fd0f712ace2f08ae08a1f132459f40138a1e2fec2d68a8d00261e22554c62713952a362378b190b952a2602f81be93871fcc22f87f4831f063c5bb49af89da18a2480caa90bf1143e28786558b5e1952287c5ad138624044d7847501e2172c4b684530b52143c58682ac938716b44d7890108de1d8e07887629203004c48049af8b5e3002480c5af0f2523462f0862d0c3d05760ac815d02ea01d40e048cd866a0c6a445c4c717e1164615d89008ad717b415d85aa8913128c54440138b5a12242e58591020216bc44580130b5a12242e5845d0ad61fe43f980ab0946270a009cc050202014c2d684890026172c22e87e90ad62fec3f985b70156270c3e984a5119a0d061a0879e919b0df454683b900f623342d282f504d625a2466caf11199222e02987fa90cb)) (q (ReplayFast.packedGroup 6 0x297c5078027116e2c2400580870112022c5f0831f072e151c138463f88ca141443586d50dae21d44128465133229740854601856a025416b45a7801e2c1a2bfc3b11086051a2b9c6070bce1eba296c2b3161105561f083e502a9143e07287c2886312ec5f24347868e10c45a844b38fc216fc159887105ea0cbc5b582d50943021c0e68493804e002a218c347116e29921e6c2650a61039607287e886d3179c48141a38d1e19ba085c613079a1852072c10b01ca01443c587ff058a2e1440081a306ba1f541ab87e1057616fc1a78492834729b436a88750b9e2822085c0e500a20da43f085db06ae068c50e8b25021606640c686ad0cae202c43a876711aa0d9453a849d07310da60728369069e0d74218880b0fb216fc15d849385ea15540fc89b688af207448582cd093a29a2218c0e506d20d3c1ae8431060a28643ed85bf05760bdc17a80d703f215d45f685310e721a22218c0510f1e1e443c184a3084b0aec2df82f503f22df21b4c0e500a2068c085880b0b9e2c7a0d1c78f0f22173c25181a30ce50b3e06f86c0854b2ffc36b881d03c61bba072c0e50fe509f620a84170261088e1f4847d096503963fb8393033a28743f082a504460ccc19a836106ba0d3c23280ab060a09f436b868517a62ffc4b58a290f2a19f4072427d88ca02ac182881d132227ec252829f0f321e545ff86d90d0e09f2111c2a506c20d741a78393033a28743f0846501560c1411183690dae1a145e9896b1452035c33e82cf01cb109425280e486d3179c23280ab103a20944c889fb129228ec24a84a1053e16542cb86090632256c2a58219003610fc21886f084470a941af836106ba0d3c1c9819d143a1f842f3846501560c1456482230dae1a145e98bff12d6044406b83690092002c006865e84470e4c182881d0446078c4a442cf859e1e621b4c7ad059f16fc15d82f684fb16fc4b1896a84470e4c0ce8a1d0fc20a941a785e715920144232835d01560c14111806508120da402482e700160034025827d03b2254c40a83dd027223340ad85a9038205e4249427d904a28ec40e85e704fa0b3c24a84a1053e165421f860906321bc42a58219086315cc3384369904a179c05583050f5a16fc15d831906d21254304839504e20bd21b4c19d08ca10bc28284110e4a16ac32d854712d609c45184223833a28743f0834f0bce2b2423280ab104a28ec1af8361060a1ecc0248457001600340ef882506be0d842328a290cde1a8421882230c8e0da42508bc68997179c17382bb119a04e45f74457904a28ec40e85e704fa0b3c24a84a1053e165430485790632152c10c867111290a961c9810b833a1194055830516de042c36a86d70db216542cb82a1054a0a9c43a881d104a1a1c484861512b625244b584df003619ea229c4a1080e1412223c575140e185c14284f513190f3626f8578872701443c443738b2a0b421b4cb01112a15e433842e7899615a4304427d903a264a117c6450cc200ca072c0e7054e0392101c0b71615014602887fa83471d8443a8a0882c3062c05640598bb6290c505877b051a0a1436f86b70d960eac166816100b1014602887f683430ae405b82d881ff0a245054059815e0682028c7e900b2014407f80cb08e6068c0ebc5a10b3e2fd20d1c63f107503fe3e1805900a226e41ae82ff0ff20f34239863f0f3e20ec062859f15fa2442028c05900a211cc3e180cb019216842d4883b0876046c30082dc8193032c064842117e9014602c807b08e608443e9835d05420bfc028879f14ce1b5443a89350fe9014623980c51352143c26481d708421dc407f805d03462d940ac8157006e01420ebc473018a26a447681210b4e16a42108037030e303c00583ab040608540eb86d5043208bc36289250fc1084620e85bd158e21f40c184ef07ae12dc42840ad8cde193c5af80ac80b31fcc02c82110ff21c543fa421188de16f431f85ca83f71d843b6876b10ea1b7c390819f8c260eb42bf8504831f2b0c3e141558e5614a2075c8a7001502c6024800a80b31fcc3f489b906ba02c402c80eb032e03043e1832f068a1f842ed87b30aea0a242ac887881d71e7c1a380ea80b302c44dc815500b1058e144889c82ab0d740cb80c10f860cbc1a287e10bb61ecc14480ef8ab22d0202cc0b1137203bc0aa810100b103be4dc80b102c601ec0aa80ef066a0ccc491879481df0bfc150844306ba04040774163820211bc02c81558f86038e1a3879e80b30d7417f80590fc20cd419987a301c61e52058c9b906ba02c40aa819701820c4c3e141558f3e0554075c45d08be270c3e182ff0542040449187b301d61f842ed81fb1486282c35686d50ee60a34142893306d22b4c541875e81630c4c0584155914e2e8a058c9b906ba02c40cb87c301830bfc39d40b1937201ec0b187c3137204040c78bf9016226e403d80c1088e1fd2060c7b300920554060418f93720bfc150835d00f60404221818f01df0e4c3f085db03f61ab436a884717c60ea404a818704fe049c090821101ae03bc3a086bb0d7a1b1c3ba830b0c26086413e418f93721e7c2de82ff06ba063c06b8741106a1b5407588130f6503ae07580490183002c0f980c0831f179c22b84530b52249c1b988cc82c71f0c080816301631f8402cc05908262cb202cc5db06ba0bfc15081fb0d5a1b5438d88471266) (q (ReplayFast.packedGroup 6 0x1f8410684b28797039c33d86371316039c33d86890be61f4c1ae878907961f0a344c6370b2e1e2233ec7d30fea0d740f4436185462b9c528435f85f20d3c1af836105ea07e44f6873d0dbe1adc33e4681906a2bfc1744137831a04da33fc2a113f519f64a489fb03ce077c21f8b310a9a2db233dc1c70ff10c3e05781610e0a1dec50485950b26175c2ec82cd0cae1b641d483ab051a0a140c58895078612bc21941618dbe1adc1d483ab051a0a140b041c78aea15542e7892b0e5a10043b0828d050a1ccc43a89ed0c26071c1ae830e8ce716fc5ec467186661eca330c7e10c7e1e7a325c9fd0f6519263d583070bce2bc42b98bc90ace183a31fc4c306d1183e25a83dc8b2f16fc4b044578322029422b88588a9b06342a6457f8816161a00dc01b087d158642285ef07b9115e345810c884f20f45918456884b20fc42c405985460d5c02c430f8d3e080217cc2f9060a1f0c1ce82f91762109417dc52d0f6615d41448559090216743a381d910ea12cc52187e085f30bec213878905f21f4c17f87c285f3039c23a82f9061e16f41e5c475061e16845d487f508261f4c3fc83cb0bb62934508454786862d42287c039024d120614489ee884f1e2407385bf08ea2f64212c2f90ff10f2e3f0832f114e2e821cbc4ad0dc10e4e24e85fa81170e5c25986990116124a17dc35d0fa60bec3c480e70b7e11d4187cbd90ff10bee1cf840085f315544f842b18902105c099415d865e23120aac32b0f65039e07387f6826f06643374093826e057417d8093009a168c213884481cf18341ce842b01ca039c3e140ff833a0294252857e81cf0be41ce860d00a205541e587e10f120ac407381d90ff203fc50788bf033a291a07fc15507961f8417c839d0c1a01443c487f9056203fa17cc3cb0fc210940aa80e703b20e741c9846517620acc5078a97012a1fe446f82f9061e1c2a1e5c1550796039a212c155084a039a259c2b5118110961ab87e107970ad40ec82d5065e1fe20aac1550c1a0e74215850e833f1a743c041558b9e039c0ec815507262104232819d0946173c1ab835d06be0d843f082b5084a0b645a48505012a136c46989db0dae1a1420b8b5512d601cc5de41558946173c07381d9073a0e4c0ce846510222ec40aa8a97012a234c36b871d0ee6067a1c9c39d0c1a0e4a0b1c35d0fb5039e073860d073a10ac0b187f883f70d0c50b82d482170ad41968a4105a9039e306839d00a21e2407384a30b9e18341ce842b01ca058c085819d08ca20440aa81fb0bf5055625185cf073e0d5c30787e10bf62b0c3b4873f0f6615742c240e78c1a0e74028878902aa128c2e7819d08ca109428280e700e60f2a073cb4909b61194251819d06c20d742e785fb0eda1d9c32d86ff178e28a4331867d01ce00ce4b5810f015200ca229c7e115861eca212c4a30e3a20f433943cb8bf620fc5aa41558c1a0e7402887890b9e2102085c0510f021a743e584a302160d3c1ae83570f7a10943f0410b8f96128c2e780510f020674232889b09b2137c1e5850502aa042a1e5c7cb0b9e1c9438e86df107a0ea43ae85f68217173c44d84d90cc2155408588f90bed05562b081551375058e1c9850f02c60f2c0c8845309662bbc1598b090f720a241d686d50dae21d43528a110fc20cbc2a344b389660a240c883ab0daa21d431f832f0b2d18fe0c883ab0dae1a9436a88750a8e165e52187e48a8f179c15a869905aa2064044831f0ab2086411d44b38f722b0c3f285db0ede2182229c34f06ba0d5c25987d88797058c28783470f490e9652c899882c7143c1c98465033a058c1a2832f0fc2176c1ab82f9014a129444d830f89b20f2c3d942b1894a02941ab82b085f30cbc3f083570bb6067452d8289173103fe19787e101fe296a158c19d08ca0c3a0b1c39308ca143c02882b11762297c5078095004e058c0a080d5010e21c41a7870b09aa136426d82f90fc20e941e5c5db08ca06742528289075a1b5436b86dd10ea1a4c390814908a600fc08543a58a5a0e943db42f994be021c43885bf05660be413b808b011200242f3831f072e151c561823082c70c0c1e585970fc20d5c0ce81628b2f1a6415a82d5004e22dc005844781761e7a1e5c67117250ac61c9819d0a1e0f2c158834f06ba0d5c3f08b970252111c05284a5051215fa223c2b50bce0c645cb86990112192454e42b1833a119415880a5094a0c3e53380710c7d0ac60ce8465088e1f842ed83ab0daa1b5c36c86dd0d8a21d441286870e4228dc509886b0c960b7c52f8095021a22ac186830f0b2e0ac410f842f0d02039a325c19d148e2e4a223c6990bce06742328289075e111c3308409092a18242a585751319111e0ce8465012a1b7439084530daa21d42f3863f092a18242a584468c7f1b74390819d0c7d0f2e28783cb069e0d741ab87e10bce0ad45cb83190d3202243248ac30f5919265078601804e205a1e5c3930a1e0f2c252867a8797067423286010c9601c44948649079501c636c86dd0d0e1c8403881108cc30a342048971075d180630087e1033a1984430867b96a21e7c5cf8a208ce32d4445b8a0f0a5a009c4fb46618dba1c8431f864b812a2d42324caa70221191641289988c03180415a85e70c8a0b5c45b8ac305aa1eb4013875900161edc044808b0b7a2e5c18f8b89072d191615a85e70b7e) (ReplayFast.packedGroup 6 0x1563b0876d010a1aa4323823d002e08ea01fc101008e0d3c1d7805506062ebc0e9839f09620294183855d0bfe1db43b486970e7e051c0a48169007e144c36741d3856a0fcc294831b063222444f0808903a6002c0138a0e8a530cb402987a880af015c133857e8a27099c2c243f38b3617b41f987dd0f5202ec3798a6280ab015425883af0a2601ae2ae888680ab0ebc1a780470a260ec436a86d70e0e1a9441e825516ae14a42ae85f1122a17e42e6806b08c20f5402a832d0f521e943cc85c310e218c406b862309aa186202ac2b5060e0d3c18c8219047a08ec37a801700a90f56023835b0da60f54271406b808e0ec436b86a5056a0d3c0bd8319043208f411d8017060e01ac37a80558cd61b4402a804280d70ec436b86a5056a0d3c0bd8319043208f411d80170db61cfc1ac835b160e01ac2c5417b860e0cb40bd87a9059e1e92294c4ad0aca221a02ac05700aa0dba289c289075d115e0f2852887e717b43ee87a9065a297a1d7c059096202941a780470f660ebc3b68697028e04a446383eb8bda1fea1d7c05909620e562aa85fe872712c4052839307621b5c412883d133221621c9c4b1014a0e4c3b687670cb61a5c37f8111029210d4037800f07da2aea1c9c4b1014a21642ff89990e0a196c34b8111029201bc00783f315750e1622b85930df90d5e469871d168d0cae1388894859f18c4486405980b22b0c45b89f7173e1e52157c83d04aa17ec2ff88f50ba20fac3264271895a2cea12ac5d30725006e00d894884230abc10e8924838f17bc1ab419f8c8e10fc0ed82ca82f71f8c19687a282c7078c32a40e593b6217c1578b42819f16fc15989f5111d02e602c879706621eaa02cc32d06561e52023c1c70c1a058c0238bdf0421011e05c816301ca071c02c8395008e1f840bd87f7148a29b2023c17b008e1f4c39e87c30fea0b3c3fb40478bce05ec08085bf07060aec299819f0f3e1324138814d066a18241c285c90a7a018c05e88690842002c44780cf1116011c0af83dd030e159c3d98289075e169c36a419f857616fc0bd860d04aa1fd43fb8a6712ce1b520bdc101073a0c140cf817a872b058c1ca81c68173058c0e3860d072a084405c44cb865e1a641aec4370c0d02e60e38163072a039402c839d01721f843fa87f7144e06743bd86df06ba14b43d9828907590d765d8886d0fa50d5e29f831e82c71c043f940e5838e01641ab87e10bce18340b1835d01ca119c20e82fd042109b614481e30d8503962de860d073a09b4009870b01c90d760b185e706ba0d3c08087c30fa616fc15d82f7011a25d4338831a872b11c428941638be61a240b142fd8c6e2ff2138c5bf09960aec2f384c9066a19843048319011a0e5413882fc8aa715942a986f48eaf127420a89da8e83078c03d473d8fee118c3fa473b80260392167c013059d1cde182819101461cda38dc1f9170502f605e843a8ac3108448841c7838e1fe205ec029017903e623385bd01f103be0f88a7e80f7158c46d402b8056002a02cc1c700f61e2402c8561002618341ce805101de1fe4289c637097a144c5ec4655902622943774561873a183407785af00a2071c3e58637097a20ec289c59f0b36238202cc513002601643f9451380f609b638087c481df11bc23a825500a1024e04984c70972158203dc78900f603bc306839d04da1954028426d88e6032c38d883b019216a421d826d0a26049a38dc47303af032c0eb426d806e24420b1c26d02c503be380878900f60e743ea835d0626071c400832f068a1f843da8b8f0bb603ba05cc4b310e61a6203dc7890e020e740e380b90b7e1834400871b0b5e01ea05cc4730171071e2d781c68b4f07e42d34493922e0b5416b88b701ea124a35cc3030d720c3a136c34f04da12465cb82b50bce0cbc25986990632009c04488168123024424841bf81ea06fa38dc47517b11c2e2358bd88e0316bc02c45578786155c29246cb866a0ccc3ca469f88261a7a361c30517991a2e2a8868a8d83117c4e646bf8b862aa235ec3f507ee182a34fc58f0d8516662dc859880e3066c038469b860a26522d3c5af0fdd0846233821080cf019c2d3468b8bba2dfa340c0130ead132e19a84ca83d316e40f4467d80262c8233dc0130e010b9e1a482e68ac30cc42b046618bce23322b5c5c30ad519261828a188b2f06cc5c8459180261d022c4c5bb156511ee2dd8ada8817170c2c843fd867622da1f2c337157d0f2e2f38bda804b0ff401243a58072085a153c32f14c1028605082a705990d862c2858907ca102a1afc0f700c50656146819507610c3e0c880a502190be6529847b11290a7e5a28a0881cf164c1d2405981ce19ec14f82f906be0164055830f08d61f4c2ba835d054220a4356887517d61a02187c0e705f20d7c33e80598c6e13cc3e9835d00b20c3c330435f81ce18dc17c85bf0b2e262c3fa878908260d7c3f085db06c10d7e17c80e7057618fc1af830f0f3d0bee31f87a2853f19ec1e580e70c6e262c17c80e705f61fd42098637053e1ef42ba835d0d1616542ed89830fc220d432486d510251a2e1ae8637141216643bb82a90e7e1f84240864994c2192214fc7d306ba15d414f85950bb6260c3f086bf15861a2a29ec53d0a410a7e1ae85990c260a7c3bb8b090d171cfc24087b285f70bec3e14689856616fc1a7835705ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1f94423835306aa0e82000c001006617b42f485eb0b9a0b6c02b82df0f921efc1ee819d08ca128c1a9835507be22042fd87610eda1d9c3b586c50dbe196c37f8721178e141404783b100d601cc20989a709ae0c743378b3711ae2d0c3488020811f0404029406b88ca06741d88073177a043408780a90cbd00ce019841308c201ac009830501560be404785d506a62c9432b86d90ece0aaa047c2db00ae01ac00983050066104c23080ab05f2192422182df069e1f94047885d04b212c43d282bb0b86040405c86f3081618a4046818306420c6c276833107b608c205cc2bb0b860404379840b01ae023437e832106361e9419889c080d700cc230841305b6000408087c9033a128c03585d506a60d544d388810bf602a43b6876b0cb61c84549865f0cde014c087844501c901ae00082db0f9200cc230844300ae0d3c3df84a3033a0aec2e1810100a60bdc06b808d070a0c6c05c828900d500ce16d8033016319243fb40338202014c00082db0f92128c232819d00ae0b7c05885d506a60d542fd876d0ece1dac36f865b0dfe1c845aa8bd3178e2d8c5de8663006502c63f0800105b61f1c3e484a308ca067402b85c3069e011c05884d502e218a410c83b10dae20f41578255127d02c6251819d16920d5c392871d012a029436f883d0f2e2d545ff85ff037e09fc3d580b90a962d2c05842e5801e197a16dc2e505b617b43f0835306aa2c941d0c65707271d9c1c942db85ca015c2e182df069e0e8422186310c420b6c12c83530fc204042bd85450642023420542db80260c14055841308c20be4047c30510ba127416d808e85f305c417c408f808e1b3c047865716490e861a782cf0fe902462a28541064202442b5439f80be2eac31a88f0872f242c36b439384aa023e18286d90ece023a138c76715e9096e0b285c6843300041a7825f05120e4c14487ab01721a544eb857a826f20f434640578002015c1a9835506a21ef459286570ece02ac1ce810104b6235412a84ad16462bd4538889480af000409b821906b60d641ce810104b60b9433f86570db21d9c591827104aa015a172c0010f8508ce33f86b512ae1ab439980ab00260434172853084331ef432487d8826f16ec3f085ed0466174c2c9858d0b2a13cc000839d0202096c1a78047026e1ef448e80ab13f60b3c31186b50d66195c3eb84d510921cfc3b38461152a09c417c85f504322bd428941378ba617442c68001073a040412d834f06b20d6c09b867f0cae1b643b382710657174c2e880568433174c2e882db112904de16786310f8e188c23080df09aa186410c870d04e22bd436f86e1026d08ce27987e10bda00041ce810104b60d3c02382330f7a247400980ab059e188c31087d709aa15bc209846110ba1d5c25682db05f21b3c131832b0de21a3400dc0ab0eda1d9c35b86ff13f6006c457432b9646153c33b876085f305940b6868285b7217425680ab03320a3400883b1084e1b5a119c001069e0d641ad863104650aae59180ab10ba1d5c2568056846717b4486862309aa0864591827104aa17e411986d30e1a1b7c370875d026f04dc1d842338f8e22543ae867f033223a2110c0df0a3d08663b686b70ec21c1c369867f0f8d00060008054842711ac4f141d5975605ea010c13104422a02000c0210b4a0d3c000859b0856040437982f505ee035c0ea82130f1a014c1c28219041a0b62109c5a50b360bdc06b8bab0de6168c08080f500a6084c30d84511032117454b83850433025453b88d30d0a25aa109c213113d07561a78001004216942cd82f705ea246c5d5810102f718c4461820d09d2288c54b4001800203ce3f083510fa5023e591827100af225457a8a7c8043008402ac0470ff5008600087e106a20d3c02b887101ae1f8402a80f30042023c21581010f1a175402981f1070a2a5c3d287a3012a269a010c871056610ac1ce810101ea20645078a97068603540de8021000f001c5d5835f05321d4c20683f707b208ca079c2b3008e2adc17a887100aa17cc1ce817b011e0d2c52f84a1141d023e023808590e20acc55b86f3010a023c07985ab0a420f6c2a089ae83a711dc44f417b90e217cc215839d020203d40bd834b140905ee43880f5008e021655b86f30016298c0fa8a9680b321c4311844f113d015e1a7835306a201542ea8baf0fb2067423284a30bf61db436f83b105121eb41c9879903e20d0c54c8bb480ab011c55b8101059e18c431184e90fa60acc4388a2305ea083454b403f819a0b6a000c03f0322000402c40178bda2efc5648621063210a44e081d50b55000601f83a3033a06640c68191008e000400b4043865a2b24379848a802f157418386cf04c6015412a8b5704e2190c33280170d4a1d242894017847a08ec00b804280ab098c133855d0eda1da4354873f047a08ec2c3801707ce010c33386f900ad000601f83a3033206341a783590002015412a8b57065501561ac819d0332063402387610e0e1b4c18e871709c60f441e985b908c2104c1ac83a1033a06643b0876d0ece1c1c32d86ff0da60f5417c81370ba6127405482ab10bd0006023819100aa06740cc818d0a9a000409b40558bda2de43d440018aba0ad40bd831b063204a410c8055000209545ab82710dc10006000855d0eda1aa411e8b07095a0f9c4c3405580aa09545ab83970bfd) (ReplayFast.packedGroup 6 0x1b5c41e839480b702e402d87c30c62170c215810102ba1b5c40e8b250fc217b41c382cf0c420244311415d8172016c3e1801b8c62170c4c585cb08ba00041d583a910ba063424e84ad0fea0a1457a801b0a99016e05c87d3000205743e1867b0cfe036c32b8b190725015e02d805682bb1b5c40e867f0f8502e605c87f8808717b41c3804280af119402b40b98f3e02e40ae84430202005c000834302661eca0aec001174a0cb43f085d51082043c53d8133851215741d4883f0a85043e48d87f4817302e45d2832d0fc20004086c5d50fa6104c154859882170a242ae83a90daa1b5c41a883d019f1b8c4c140b980022e9419683430fc2175442080b912361f5c4a787b6817329ec4a787d88153141c36b409b8aba17fa041c6310425016e000819d10820eac2ca899a80af0004023819d094621041d585950b1a174c36a86d70dba20d4157872105d21c5c5a480db09c9005e5078a5f002e033a00cc2a31369005e4fa81cd14c5000602387fb003211842098443008e2adc1a7805712e618ac31184d50b12005c0558305002610ac080800100621f8459282a30d5a26d438384950c32237406b853b0042238c04d40318c56188c2c4840b00ce02340c18333064203ec00489c08003011c0008017060a015c4b9801901721f4a00cc34f00ae005c04187e106a60d5400c83a3033a066459286b30e7e16242b7805b0dee0d8200cc01701061f8459286b512ae0d4c00c82df069e015c0548465006102a605487f481cb13042b488dc8153011c4b9890f0fed020e023834f002e0c14055805712e6020c3158ab700ce188c26a80a908ca039436584a5132203fe38e84fe81cb015c1a7804712e6020c00b80ab060a0a240f188e48153011c1a7805712e610ac00c87f70c562adc31185890202243c048c4e90122026a00cc01700ae03cc023834f12e600643f0835306a22c943eb86b5121e255c054819d0061006600b805701e6011c55b834f12e618ac311858901560c1404180e50fae243c27587d900320cd419987990f5a12944c886d717fd020e3158191033a042c50f880501fe0cd4041410b921e0bea072c05701ca03ce315810108ca1fd410987f681cb005c182834f00ae16242b78232806302ac1828111021a096c0098031164a0a8c51686ad0d6a01bc4248653177a14ac20b885680630c1402386cf06de2f4c01886cd0dae10fc57440b98cfe1ab4383883505422adc27b896f13d1005e0808053002d02a63f283510fb100ce0878606804311dc23d40178066005c01087c281370e7c2bd40678c42181c2438018807f151413a857a8043011c4b98443069e10ac080813f0c5616ec0238973069e188c31080f3056a2e5c1978319091e2f242a283dc80332f2405c401780021f2c019846108860d3c00b887101ae00fc2e685eb0bd200841ee835307be03940ce80670f4e029418784a50d0a1a1c34988250db2052421a8bff17a60062033c19d06aa0d4c1a7887101ae0acc0008461082605040fd87bb17fe0a2436b86d90dbe26b4352868700ce25ac04a809b01522a5c0ec8239043e0c2410e8821092e135c33640e580020d3c2218047156e0acc17a81011016016643882b303a900fe0808001069e21c404680d70566011c55b82f5007e067407287e706a60164000834f008e040401f84f301090396000834f0216231c3d387bb061e20c45ff403f85662adc17a8871101625bc0994017808e2adc00084610fb60d6406f801712de067401f80598f4e029418784a50d0a1a1c34988250db21c7c0a4843517fe2f4c2548018807f00041a88b790fcd005e00083510fce0ad401080df08c2110c1a7842b0c461354369870d0cb60c3c3d3832d002e00fc517403380020d3c023842b020200cc1a880e508ba11940ae897300b21e3433987d680b3243c3ec80590f910576403891b101503960198351069e011c215810100ae25cc07287c70fae04fe15985c30c5621c40e982f5026709e40bd40e580ae00cc3e1834f06a20392087c90f0b822f2424384cc81cb011c4b98059008e25cc48785c10fb2067431585890c4628d426a84eb09fe1c9436f8bff0f5a0d145e580b98c0a14ec1ee40598b8218ac02c405780021fe2019c001069e10ac0808021006611943f080e500ae1f1c48787c880af039402b80b90f19015e19782b50b82015a072c807059e202a019c001004200cc3e380e50f7d03fe275843081cb0d3c00087cb121e1f242e0862b0c46135427580e5066a0a9c3cb8bff110621da072c62b01072f2c30289d307b900ce01987e080e3070409f403380020d3c01980710922201a038c0e5056a0004010834f00e20cbc249407180020d3c405819d00e205741968bff0f4e1b640528687021a035c4384071856a0c644388a5f141e03d43004033856a0004010834f00e2201c19783190c5616245e5803280e30ad40008021069e1704038832f00af18ac02b407181ca000401087db10160d641ad819d021e05741968bff05121e9c36c86dd014a129407f86870e4225ac03884ff010611fc0d18132821f000440582b5069e0c6c0948b7915861e9c3dd828901fd03960008021069e0b3c05cc2b5100e18b41978bc90c0a181c18c853f0c1d01ae252814680af0c643108bc90067181c2a289ce804317842f687e68003015416d80330bda000418286490156)) (q (ReplayFast.packedGroup 6 0x24ca02bc01912460d1c3e1403388ce10744704019806600643d680570f7a1f6c3d680cf8ac62ffc14486d7129a20742ca885280af1f6c5bc855d05122b5c4a640198c1a2adc019819d0002042c00c87b50f761eac15080e7075600d436b80d701be207441e87b71052119c20e80cf020e115459985f500ad039e00c87bb0066042c3d5855501b21b5c40e883d10521bbc591868d0bfe029c04c80dd83be174c253882081b30d6c1ac8bd300ca1db435b88290dde029c5ea40cf903a20f44148ba70bfd01965aa8bd30ab50066019810b00320a943e54019833a01941d586d50dae20d440e883d01ba006406c87c70ac6033a06cc2a110a50066233841d0dae20f45ab87290ac617fc48a8495094e126400c8b03017a1bd406c83c1038a115c32840dd833a0eac36a88350dae207400087c50b22265c07380db03b60a1c140810e80cb06741ac835b026e019406e80df08c62ffc2ae87c30db60a24008873f135a24bc32f40658202119c054849500c9037606e87c6815302a45ff413780021f1406ec0dd01cd042e0ce810b02c61eec5bc83ab0fc21b5c2ea813682c71fe4085819d07561b5c41e8b790fc204fe2ea88d882170d445bc87e081cf06745aa86d7103a20f44cb882916ae076c0f080990c8e19441f785d30aa62084253888681bb0d6c1ac82870ab6212c08540658b82107457c843a8067019400080330fc203743ea80b90fb1037607380dd1015039e00080e701721ed2079c24912761a32073c001129e02e4400403396f200cc3dd80e70fb500ce0008b79030e183401987d5123a1eb43ec87bd097e11c42ae82890a3a10144c481e3156100ce3d98b790bda0c1c07987c9027e00cc40981030a9104fe0cc818d06b20e8c33786a102161acc32b86a70db21d9c5ab855d0bfe17e419583f1047a08fc0e482268217265c0ed810e81e7061c09f80f3097e27ac08581630f8d03ce00087c501e6246c3fe40f381be092434086bb106a0264053881d01e504fe318860d156e0d3c1d186210ade1d3c3e1410f932e078459840338066204a079c6d5033e0ea4140854c81cf248c3e5408f83c62a92032c0650c1a1f8404780b910161f6406ec94f0f7102e63068ab70c6225fa047c001073a22843ea87ff171e262c4ce87fc80cb2de403287ad0f7a0a241d880838e8a1b5a032c5ed00ca202c3e487b90aba0a2444383b10dae1b6c40e883d0e7e265c4148b230bf2076c0f080990ba620841f1858a80cb183455b86310f660a241d886db0e7e1f0c240856f0c420d3c0b1405b844220a201ac3ab006720dc2c8403183ce2d72016c03503e600b2000c00100a9008624684f080331b5436b8835107a0ba42ca868c800304040298031003200cc2158101004200040c880a516f6023a018c033006201942528465014a016c36b89910f85016e0c88001075500c600080330322029400c806508ca016c018804718060acc55b81410856227c3fc89730a1613ac227844b119e2b8c29e85210c060f64266406580321fda018c031006600043e987370f85015e26a8056806300640238ab7006602940c8800108562f9c018805b0ff2142c26a87f7094a015e44283aa8063006431587f70fa6015c3fc4019808e2adc3188b4d0031006e1cb83aa8033043c209844300ca020c0238033014a0644000810100361fe44b980310fc21f0c5fd8019164a0a8c24f84af0d5a1ad432b885712ae1b642ee830f074e1b8406e828d050a19ba00dc065010600cc05284b10f861d6c00d40b1814a2dd2048c7b30ad2192a032c083008e246c019842b0202043c04887f912e604fc01886270fc2019420982b3008e2adc0528191000214b43d98bfb05120e9c4aa86d50dae1b640fc8733104a1a1c29883e909060c3c2b8857701ba2252048c033014a0644000805a81070404041863104261fd405c87d281070404048808317ee18c401987f50fa6011c4b98ab701621f84045c32f0afa022c29e8604817300040f487c28163000415480df0d71024601980a503220004047c7f900b712c41d5805b0c8a1b5a02dc425075500ce047805b0c560244055804700b625cc000842b020202c42e180f301ce1e9450f846502f602e436b86d90dba0e1c018881d0d0e1c8431180330142252408884d50d9607840ed806d045d039e07980b10122011c02d89730be600040d187e1164a195c36c817b01ce1ee41a482e70c0a181c25d8ae081cf000459286570db205ec35a88490d5a1b140558289074e06340cc8be701cd068e2e1833500cf0e1c03340f381e61e7a018c5c3070e00c2079c4f3012202ac009805b0be618fc3f08b2505461ab435a884912361fd4209846101e5039e15180e706160c3410d831d0d221c4c13e8223136903ce42b80e78bba177c07340b18122016c000810101621e6433f81e90cae1e8c36c817b04261e92058c0ab000202c40e0849501e62dec4c886d702f6068c3ec40f38382125405880ab0002110c07989910dae06fa0e0c0b100020da40ae89fb0cae1b640dfc17b0fed068e0f4880482f706745b740b1808e25cc000839d098618fc46e80b10fea07a43e940b18b82243c27380b102ee234413d839082bb0a8415187ce8163243c27380b08173000456687e0812302443e140b18a32208c1fb840e81231e7c1a3805b8ff202e402d80b100021f240ce84a30756) (q (ReplayFast.packedGroup 6 0x3c46e8bad092a13141ee8535006a010c23180a3059a28b435a8285051a196439081890952126a007c007002200cc306862b10ca006c08080f9004a00b40258a1f02ba1f842a585690ace0f7423c80350086028c23182cd145a26ac35a8657050a0a3432c87210db212a40bd8a55069e22542c485dd0ade14e4184865f001e0512021ca1f00b61e6201ac7d70f460d4439b402d8c56178423880e50d62159c17e841f07b9009631585e106662bc43038567104d006e01987c30c5617840f8834508f60d7416e40078066016400d80070ff21f84021819d004a029c04c80a300fe0d4c1aa87f5033a03da012c19d0321001e02c801b006600643fc860d156e2264563861d0de6119c43e80f5083a1f84008839d0202001c012806d01461e7a012c4950052002a003c60d156e2264563861d0de6119c43e841d017202f424a806d012a046c21e8911004a007c0308153000e0bbc4f3821705220d7a00dc0330032183455b80b9002204042f682bb070e0e0c20586f300360234190822d0af6224c0c18b2f09d9006e3068ab7070e1bcc20580b908ce10742b588390a4227543aa401980b2004411a801900361f840ae8035005a1f6c3ec8ad70fae0674067807f0146029c04c835306aa01c2016c35100ca17540cc802d031a06740538099020620142c8810f0d7620d4185881d107a1b541658b2316320892032c80b0216201a01ac05900361f8400c80330c6211c43e98351005a00d405187a70f4617540794035897e00b404a888d0882108420f8025006a061c0cc880700b7037c0b1403582ae25dc28b402d86a219f406f80db01fe201a00dc059005a0c1c00c80330c1a02e450f804b0036028c05380990f4e1e8c3cc85550542037c01a80d90dae207441e82cb16461a3406e85fe80971e94051804a8037016c3cc87db0fae12ac2aa80e70036221c26e813680b7016c23187a301de201a02dc0650266037c403404b943e1f64402873d00b500b62f6803300220e74080804906620454238899f0126002c0f9804b12a2052c01683dd045a093414c83890e9900b619881f3009625441e484c7005a1d0c0af890700c5024e19882c30125053623887f6829712e45d94115802200cc024899f022a0cc402481f30096254410489e70712018c0a5813508b2218a082cab70b9501960ce82a1026620a44d5865700ca0412067c19d059a195c36c8b6f14aa0d4406787da81df12ac41486570ece0e5202cc0330c1a2adc008810101de016429987c3017e067a02cc60d156e119c20e8899158e187437980590f8503be0198011029a1f840c780b9034603bc50f81bf8fa60d4415483ab0daa20d44c187f483471ef43e487c706a20aa40ce865c831f040407c414d831e0042098c4eb158d03de2ea807182621a32030c04b0c1a2adc0d1891b029a01c403080f715ca083c17941a3857e27920cfc1f1152d06661a8807e832301fc1aa80ce82c70d4401a414d80be0a645724137850a0a3436741318546004c3b0876d0d8a1b7c35b83b105960a343378b310d1e072442b8311083204c2099c51f1051043e15185d500261b2436286d50ec20ea42fc875d08321c4207fc2a30baa211c03686ad0cae1b1436c8767061a0ea45e885f881cf028c2558463121603fa067c84700da28b432b84a7093209c203fc2a30baa0eac36a86d70d8a207441e830b061a211c49988d50bf2072429b807f08fa029c38c4085814620a2032c6d900c9005e1a889b3107e299a008c01700221e7c3d986310c5602143fb4059856602fc5fa4011819e00cc00885c3002e0404299805901ce1ecc3cf826d0f85039e2f085c30172183415980bf152e271410685ab030214f44198bad0a8213b430f4085810a1fe2067c8990065021625580a880db23544258846802301640088191003200cc03680850f5a1ef4051887b03c620b2042c7b30107248c3e1406d810a1f4c3f08351055201b432e87b680db0a2404187f48033040407c803280230164315860d156e005c00081010f421e543cc80190512067407c87a301be118c04180850f2e2ffc4d6803500221b741ac835b17721c8426a806d0cbd021631585e1099611ea041c99d0fc1016600b80590f3e020c3fc40658ece0192041c4ab01521eca02cc033008702e43fb403380021fca00cc7a101721e9200bc019002e0d1c2f0862b03461f843d98001006602e40218bff01061f0a021c0e70f9100ce07387c4802f1ecc2ac8017008616942e6803317fe1b5c41e85f90ff100ce05c880b051217e43b687670d6e1cac01987c901a22a3c16c4043808601643e180cf0ff1016600c80170086067405c860d056603444bc89c517ea119c042834f07561b5c41e85430ff1010e00c80170172202c14480430f92078c4178032808702e430682b301a22e944e28bf50266119c1a78084802f000440080190002170c1ce8101171e005c3ff80cf129a1f142ea80430fc1005e00b81e300af2ac455240179236170c3e282b3002e04cc1a7805905e900ce0f1856316ce1a6c3b686df0d520ec41d4823b04c6153200cc00100321784315834700ae1ed43d687ab0992053430187e10a960d4401987b701be092433e86bb106a025439486d5021e05ec3dc410f92960f04292410b833a037c01a405780020064315834700ae1f543de814d020f1f84073c1e316b6) (ReplayFast.packedGroup 6 0xf2c1ff826882271f045a9410f8e0604fa085c4610ac6140a078cb37151103b62ac852711721202074c7f508de1fd44ec80e901e21fd42e2817701da25b42118a8d044903c607487f501e2049401c8709055a081c08540ed81d21fd407881fb0e120ab410380ed0217018c0c289d881db00e40da812481d31fd4237870912b903662aa85d5130102d60e381a70b950266151897c804f03640ec810f004e1fcc59c8b350ff618e439687f8804f009c078846f117a0512013c7f5082604643e185bf01b2009c04c800b039a07ac37983b70f660df43fd810b0fc1026620981190f8616fc15f80e9013222f447981130ff62c343f080b5024a029c3cf81c70df61b02013cbfb0fea04643e185bf01b2009c0f981130f6603b44e3887b023e1cbc45d811510921e7c36081c6823f04643e187b30ff203640ec887b0e5a1c9c3fd873306fa18cc0c583b9027a0d3208cc0d9031a206208ac6390b95044e45e8b0d023d043e10a80d98232036413e8125109a046406c827d024a04540e340d981b2081c087812081b3043c08c80d90246271c1d98112824303b4178894500c5045608a810f041e16fc41d82570ff5046611e8118822b043c10786bf06fa2512087c6330b9204540fc8205040e043c1ce81210b6a2804602880f0f5212ac2aa85ff0ec21ccc1384121838218e43fc85cf0b9204540fc8205040e043c1078b0d0242052c26d8a3f0eee1ce4138414b980a18cc31c81c10f46202440384ab16f90486078814b04f1043e5868191021e048208ac115042e09f601c8379041e16fc4e5427b895617fa138cb830ff5091e2428222841f091c107821702320bbc17683bd0b920492107c5a1041e2682123c2bf057a3032091c217023200e409140e188360384224405b848e0c8c02d42478f361f7a11ec2951619042625981090f0a1f7c1fe823d114e2c2a084c32f06761f7a06fc9f901bd03be0d1827081bf219c00581f701bd01de0e0824680eb0c94077829706e200ec464807500ee0422138c27104d509e62e28379139225a210cc351055219720b5c33b02d5063605b80e9031904f609e8b29076d05ce26a84050431036e15a83b90776271c48381730bde0c5c4a188b701b509d64e383bc84e30de40dc80d884db04b4097882084d70ee41dd81a9138d09a62b683db0459098e1aa8ad084b706a40dc86ab11ee0ee212cc337158228aa12ac345111108a619b822901d5092e2e28024849306a40dc8062848f0c9407783b90372232204bc12d012e051a122c14d0b95090619c89f4847b0cec16e423b838e172a066c1b906f1018631c80608177030c11d80cd0176002c1a188b684771dfc00087b08237032c239801f02362a5a11cc5bd02cf06f42e540218472181c010817902cd08e610981e902ce13c2119c1cf0c0d01662ed805880332ebc00c423185fe1aba05ec101017906ee27981ba845f13cc268422d89e61332113c4f308ed089627984ee844713cc276422189e6133a10fc51b0fed087628c87f68437145c3fb42198a2a1fda0dac1b50fed06e60dc87f6835306a43fb4213896a1fda105c5110fed06de0db87f6841314343fb41fb88da1fda0f4c5090fed078627487f683b7139c3fb41d589821fda0e9c4c30fed073e25e87f6838f11d43fb41c18c7a1fda0dec46b0fed06c60d887f6836718dc3fb41a78c621fda0d1c63b0fed066612d887e80930c940244119961a081c08c88bc832306cc28740938646024a0c7c2b50191063615988bd0b2e2c341bc820b023d062e0d683bc8307229c065847305ae0b742d482b7005610f20bdc037024d02c6258891f016105d62df8aca82d722dc0b14167830a0eea0b1c8670016206406f414b807204920a2cb0d024904f62e1884e826f0d540c583aa82670ca4049412386f20ef208ac3b5138e044e07682f2821f03b4031410b814e1c9c43d4007860a001a081c3bb04d605d433c404981de024c0d386aa801300241158049027902e626f816709fd00b6197802c8113022405c40ff8652024c1dd80fd853a232207bc33f165503d625188d481e7193c44a8031147903be1df83bb05362322073c5e7065218e43034051846a0c1c19980510ae5039615a869909660dd44a381c7039d037e06982dc81bb135422d40db848209a411840d9877e0eec1bd89c6819f0af410283a50d7d014631c8637011a014205ec053000d02e62478976814f004c15185db10ad026e255809a81330df407482f681270efc1dc81b31191007e488843d000a007a046c5e1071501fe04380fc80fb044c0438ab480e327fc3d8406f8002001c40188991011019e2d8870710ea2f3a032c0f10815018631b862b0e761fc202dc32d0f39007e00f800e80b30d9c186816b0c29012e1948c068087011c40180010f2500d6239847a80671554552882f06e500be1eb83db0ad900b62f38606804b1ccc43a8b83141228fc0fc834f09aa1e1a00dc6110c2e097c580401185760c6a007cb9d0245001e003862b0c1a2adc008839d020200cc432801b001e02e444c81bd143e1cf401287e105461e7c051802d092a0b344d58a2d0d6a01bc142865902920624172402d8c56178430388dd0ad20914123824b081a26ac017821700fa081c3138a250b1100962f0833300cd003e0088007003600cc306862b10ca040407c80250fc205740168a1f0096)))) (q (q (ReplayFast.packedGroup 6 0x80c00187888033149c2ce872704fe21d452b83b88007000c00b80fd0032007614b83be8033014c00e8019002e023407e800d059e010c11787e10bb6000c3f9879f094a015408085cb044e11940c380df143601f400587d303ee16cc1b1802b113616a406e408d80a60074001801700321fcc23280fd001a02543fc81310b9e15542448b69150a2a442c784150e3a1d243b983c30fa602e45498a4f1472049c13f816280ab005c2d080d480a7005c12c87fa8087090453140178fd2005c02187f9001a02dc063820b0015010e00b8047156e006400187f30002010c3c8825504422f2c2f0808d054e0f742428053090d005e00e801900061fcc0068095094600042aa85ff0ece1bfc3c484a3008e2adc4b285cb08ba266400b40038032015405d80430fd2000c16587d2817701543198789017a1fa202ac003001a031c05b8bc303e200ac3f480470ff61f4c35f8291019e002a00bc9a70fe9000e22980d3001a006400e81550fd2015431580030f161e4405d80170ef9000e00c87f3001a02dc095800b02aa1fa402a862b0ff207141a8801d01ea175415487610d8a0c3400680c3058a1e7c0968aa501b20f14001415581a603f416782290f1104ae069800d018e1e22069c0df01a607dc0aa812b0fc1055615a815505a904ae09580010fd200740958465001a025431981c9094617542aa819f150a2da43fd858f082a0f0c38e877306c62a4c05c836507310726000811a833f17545f4412b80321fca06fc0190572037c06a81010fd602f416b411b8fd218e43fc40df80020ae43f480d583e200aa069c101001a006406a827d059e2992006c2c300321fcc006819f0fa500365a88155044200343fc40cb878a0842006c7e900021e243f487e106a21754154801d01ea1d84362830b12261d9c39584a316a209f43cf8197025604b40978921051a0a14327866f001a07c40d0886f05b1003600686470392148a00cc01901fa037a00cc0190fd100ae07e82d48033011c3fd8277019600ac1598018819700ac15b82b90016034c00e811b0b922b62015c01d04ee046c16d80cb08e6096c42d802b08810b6e05e878884ef08843158255011a2f2c25b864a8033011c55b883b0031014e575861e803300643c4401780a6005a12dc0cb05b106fe5d781be846b1fcc0b7c0010f1100760b7801d034e16ec12285cb0fe6071c3c480010fd105be00e81a701fa096c0b7401d846a09dc00e82c282e715542e585a10b5a0b542ba81d902e61cac57942cb81fa0b2a13bc23505b61fa200ec0fd03e209ac14b83bf0492007413b821681ef178c07b42e58aaa02c216dc047156e09142e581c7008507be02a87e8805707bc01542d780861faa11ac7fb038201fe02387e880fb01fc03e844d089e2a7a0b1c1630f65063611a818c805f08d40174119846a046212dc25b0f65095612a87b284b309643d9407780ee1eca06fc0df0f6508a611487b280eb01d43d9404980921eca004c0090f650b3e4fc87b281cb08d407240f781ee1eca028c0510f65067e0cf87b285972b043d942c387ca1eca15ec3150f6500ee01d87b2855f28cc3d9416f82de1eca156c6ab0f650aae4af87b285270a4c3d942a78ace1eca121c2430f650a9611a856c845708ac3d9429b86921eca14bc2970f65094e12987b2809b01343d942998ad21eca127c24f0f650a5611a834a83e707cc3d941ef83de1eca0fbc1f70f650a4614c87b283e307c43d94287867a1eca140c3310f6509f61a187b281fb0cdc3d940938646024c07e80da8437071c10f821b07ea103a13cc98f170504ce40480470fda18e407fc0ff0265093612687b284e303a43e841278bae29e2043c125010e049a117c94102320f2c07381f70ad2090c09d822c84430d143d9413d94de0a143274137826e04f2105c8e70f65016e3f0805b1121058e1a78363130a0ee20a7c5cf0326136c2318b708237046c3d941318fe6128c3fc41238aaa048a08dc1f1029e02f40b1878908e6032c4d289c507f2046c098822e829f053c3f4416381a2151a0a7c33713f2053c0e08163066e27e411082411496002a0a7c33704e209e40a782210416172c2d0881a829f0cdc4fc8241029e1c8a13cc33701bd09c619b89d084d31374465406789b621d43998575126a019c51f820f040a05b42ed86f50da20db2133c4a30bed09962ea82a915a9095e19287b282e7173c3b3874b0eea17dc2c18611092a05ca11ec54b0ab208ce57887b2832b2c640ca86d4811f12ac0cb888680e715542ea839d00e61a343b0876910ea1cfc3fd85750b5e184c1b28367030901ee0e0824480e715542ea808f0aea043c03d840102262a84132836306ce0774039820196c20802047c5d5011e1f32112c33f0f6508562cd824484230f0c34f405996a61d843b486c510ea1cfc02c83650aea0612107c4d915f5081613383cc83f7176c186821104d907ae145892c839b15d41e786eb0dd2073448c858500e6101c1b58652839b15442af89df15f61bc207fc23d01fd06d627a858282ff123c0bf8222832b1ccc0ff41618d6e1b7c0b0819516320d6c05641918346182a0c6c2330c16168c2f183fb087106162c281850b05040e08183b8831716142c1825f030b01cc147414b834608ca0a2c71b05e904f61a980ac8247173c27e8ade824317442b88900823f0614123411981ce) (ReplayFast.packedGroup 6 0x5640968102838b0ee41dd8293049106360dc8aec82a70a740b2402f805e074a0a6c33b0c7209aa09ac1cf029a063208cc1150c0902a60fa82dd011a054c56c404f821e04d418d402384a6093c011804e8053208413685df061900061098003005200040238172800300a400087f30b420912014c119042600a424a82b3175e02a43fc41198436084c15a87e100021fcc01481c505660464037cbaf0fa601bc14489be8437000c109402984260adc00087f3017e0ae400582b5056616a401487e1167a05340ce81be843314ec1524213800e1f0a108c159101a0ef2002c0050ac1058e0968163031505960b6816500c5082e09681590335080e0d683be83ef0d04305405d80ba22ca0d3c56f0aea0fac3b2818a807f1d940d3803f063107c62ea82a3020103662ba87610ed21ccc43a873f03fe28fc06c8a088013043c115800902720c7a0f7c17f0635078609f809b00b7009402d41a787d61d940d341db8446067a0ebc19f15d6066a0b3cab70b6a059a0a0c141052906ee0a081ba83a70504116404f8282013a0adc15b0f3d055e0ab879e839b0a6c3cf41c983a61e7a0d2c1a50f3d05460a8879e82a7054c3cf41af835e1e7a0d5c1ab0f3d06b60d6879e838b13243cf41b5864e1e7a0d9c3390f3d030e061879e809b01343cf413982721e7a09ac1350f3d06c6306839a834f18a43fd419f8c3e1fea0cdc6230ff5062e31087fa82fb18943fd417b83c21fea0b9c1a70ff505b61c087fa82cb0dfc3fd4163871a1fea0b0c38f0ff5057e1bb87fa82b30df43fd41558c5e1fea099c6330ff504c62f487fa825b170c3fd412b85fe0582072c32901c904862a781208117179c04540db86060862042c301010901be023806e80130b0400440358646036a00fc035003d0196032801e824f2ce400f40c79632031a091c789000f011c00387fa8233011c08ac62b0ff5040e1598abd02060bda087c2810f3d0426196879e802b0054376410195aa17e2070c1db0ff503762d289a281a31b0442640bb82be1e7a053c5b905521c42033c79f050e0562030c4bb0f3d017625c879e80ab029405187c480a3015400f4043802616cc3de402581a21e7a010c363021d007e01287fb008e010c0e381b3003e1f0c3f4833b017602dc010805c803f01443f08025008606cc00f87fb00c201fc0db807280c306cc0e3804710f6026439380af014e1e7c4b284130b96074c3f6859b11f50146012804303661fec2d7804702020c1c11e805100c21cc435b806700e3039c3f4406780ce1f0c0f181b3038e007c0e9879f015e0b4415085cb0b7e1f4a033c1b30ff6011c04987e880c3149c0ec81e302121f0a028c1b300a208cc109804900e1010e3fd8047003e10ac01280190bb61f8402187c30bae1764030823d0b5e037402884950b26259409985af022a077c0f384db08be10b41e1882102fa1bec38380e100cd04562d785270b3a1c9c397872b0e6621d4390874b162e098448c86a30812101c26f8a070dc2059437384ff08be0f3a06ec5750b5e21ec3a782510e4e0a0c14584070e0e1ccc43a8b1709c21b843518a070dce05b41e7845f0c31010e00187e90ef2046200cc04701ba1f0c00187e90676156431c88a70032076402182dd056e2c2a06ec5af0856011c03080dd0ee61dd4412872910f60454209845f0d821c443cf82a305361f842b9823d092a149c163842e822b10ac03089650fe903762ba85af0c260d3c55180470856018406e823d0ab21f841b1803b04e103762ba85af0c22137c3098aa301ba16bc393872b0e661d2c58b820512320f3c204867481bb15d443d85270a4a079c0ef80dd0e8e062a088c25f0b0903762d78733162e08441e78857164e1b9a012c01f0ff6011c01287c3002603743fc85cf0aaa099c3b087670ed21ccc43a872b0e7e15d443d8a3f141224642c284df01bf0814204828e81bb1fe406f87fb003e00940f781c10092037206fc7fb0ff2007c01287410f85009602387e9004a071c0db87f90aea0704001817306462aac3f0827f12f6043a043c23709be1602012c0030ab21fe42e782670ed21cfc3b08087109a1fd42de87f510ea1ccc2d78025162e282410281cd0fa5021e38a87f880f300e40438ace80bb07040db85bd0b7e086c10f805d00f22c1200fc01f0fe501ce14b8225077d007e3fd80470fd21fec03980df02221fe42398639022a166c5e48607096e03fc3f0801f01ee0f72088c7fb00e6037c088822506521f8400fc473022a167c31c8965166a007c04a8098822301cc3fc40df808e1f0c3f4818306761fe2039c07308e61fca039c07303dd03660b8818480e7036406f82c50ff601cc3f0874100a5037e0e087c30fe6075c41d40d981b21fca06ec0730fc103663fd85750b5e173c2aa80d90a4a1c9c39588750ece1d2c30881b50bed03662aa85750b5e173c1e080d90bee1d843b4876b09f21ccc43a873f0e42048c05c852f0c2228241078583112e0f3c27d86e916c5036624a84ab08820316062879e81ab2adc12240d3850e1e7a067c19b16b20442063cad30c9d0226044821c817b06c43cf40bb838208ea05bc1c1047102d6293852503ca0774320408d818e05ea03ec5dd10ad01562dd80b480a70a5c03b404383b2078c45a87c28057000c3e140178546004c2ea84a310bd003607487d68007003400b80fd059e)) (q (ReplayFast.packedGroup 6 0xd041dd81530405000600087e8800b032c50a4001800e00240028055032e00042ac8289156e003c0b787f30ff209ec255808f0eda1b7c1d6834f0f122ebc37980bf1629003e00787f3030611cc0c78140801f12941448559032e1fe413d808f0242261c3b0876d0ece1da43b58409080e1ccc36f872b0e7e1c841d684810aee003c3e980f101d1003e14485b705c20d6c2ac8af30a4a225c0ee80cb0ba60402000c0070012001402a819712e6003c0b787f3156e045444c808b0fc2005405f89c50f1200040df82d90b560834419818107b615040ed40158fc205d40378788801f00dc00280070012015455b81150b96022c3f0800f022e1f4a007c289032e0d441d686db0e7e1b5c39486930daa1ccc36282a9094a156429381ff0a4a07740f2848103d60f0c2b88041013e00a2003c7c3000e1e243e18009000a0154007855910f61fe4395876704f5003e01b87c3015e078c0418ab7022a026407687d3034e1f82004c009001e038c5a888b70165003e3f487c3000e1e243f48005051201542ac87c303c600244b9800f156e04544b287d310f61d3c398856f034e1aa40c5819f02c61f8411f816102fe091c0318099007a06ac04a8156801f1fa40418004801b07e417540098fd200240068015046a00940078b50802b002400680c30626003e08487e10ff217543e98bb7152d003600487e9000a0154006800f004a0b7c07c8b5102121f8400a8791100e067406d401585be253c5d78788801f00240068025138a11cc58d80a9019100363f482350fe600243f4800500aa030c00681090fc20a242ac8bbb03b20b6415b87f903b2068415482df09461754490800b030e0234237884d17ee104c080400d8012030c16e81f503da03aa004c7e9000a01543e181e30512156443d80ed0ff21cc43958571154a00cc354874b0ba608fc00a858a800b1fa400280550062003c00187c3000e1e2400187c30026045455b8197003e172c4b287f308ba003425280af01a2104c3e986fb0e0a1bfc00486b70d2e1c7c3f089bd028e12a4151807d03ce077c13640318fd200c4091802a80631fa402a800f000a000c3e182ff032a00c401bc01f0fe500c615082ff032e129405780c104622bdc1a8835b0d6a1acc1468659109220ac03585570cde2aec34783c5056210ca007c005039a25cc007401792e60462007c1151792181430382a700c20f72004c12d12e619c415d876503de00fa002c7e904361fe43f480030f86015400b80050f1210ac2aa80090956065c2ff876d0ece1da434b872b0e7e2bcc292892f03ce0b2445883ed008a19a437283c680130bfc23980130aaa0314589841100ca07c43f0400580aa1fa400b80030f8600143c48555095617fc3b3872b0eda1b7c533876b0e421a5c35b808f051a0a140cb805703be079c215800905be03a409b80ad162214940b4850107c2241404e8640801304ac3e940058f121fa402a801700061f0c2aa805703be079c215800500ce1f82002c0c50aaa01540048ab708e60014234805d009d00162398005162610745e28037001d005e00187c30aaa1fcc587876d0ece1adc37f80170d8208c411a80e90fa5005e3f980030f8602043f0803105fe08d43e980e90826005a018c555161e1da439f892f0eda1adc36f80570142098c018813c8103000c3e1808105fe08d4032cab7021e0fac03287d28103155400187c30fe62c3c3b4873f125e1db435b86df00ae028411a810f07d6031c096806585760204032804e818f00c406387d2805f2f24302802f0c0d02ee55b818b033e259408f40b3888e2a6a040c76502720c6a033c0130546175440f87610eda1adc16680b30102215a02ac0d503a6035403381f301760cec1a0805506521f8411280990f8502ee406818d02ca25cc40683bb01ba05f40f486068113072405d808902b503863028bc9043101e65e483dc80cf1fe406a806700f103761dd83b9035224da03cc80d00f2056406e820b02fa075c1de4079873a059c2aa81d3156e203403c817d03361734098805104de0ef405e87890fea02c43f94079873a059c406815f02ca1f840c685d501c201e407e8173000503f61ce81670aaa074c5c08b87021602c40694079873a059c03c40e183e60e740b3810d0fe9019e06a817b138e019c06e821080cf019c06a817b101a0412033c14301c20354406815f02ca1f842ea806701fa06340b9c7f50217074c3f9810b036624e207ec0d5028603f4086c15f0fc20d3c0e9810d0fe503f607087f480cf03540af87e10baa05940a180e1101a019c0c680fd01a61f0c5c0830103a60b943ea406781aa050c07087f502be1f842ea816503720d3c40681d3000615540c687c301a6057403380b10d76260c3ea410584ea0824082414381aa05ec0a1880d02b2037413a414381aa05ec406814304ea06dc3c4414381c2059403cc1b90f12071c03c40678baa2074363883d108e0c342fe80950252050c24a806681f711843f940d581f605cc06a41f380a21e2207dc7e900a208d2004c3eb001103760ac880d004e04b40d48249040e22f417a80dd057e082c07080fa83af04c413741d3901a0352027c10f07d60aec3b2803f009e088a004c2c1001104ee0af818a80eb089403a824303e604ea072c1c903ed012e24281d6805b179c01680e50095033615780cd0389073e0d783be8207) (q (ReplayFast.packedGroup 6 0x1d843c483010fa602c43fa81bd0495003602880090002011c3f4800d002302f406981c10039003e0e080cc801b003400080470fd20024029400d8fc20034258800f0f8602bc036400f8012000a006c001008e1fa40048789001e00343fc400f8012000402387e900562944359882b0d6a19640528187035209240dc82ad0ff20894007849503aa052401e80110046074412640118002011c3f481a30012089413981c4801f000402387e900121fe41128191054e0a640d188fc801b068c039400b8002011c004800b0fd21fe411281a3042a052a005c009000215543f482970016000c3e1804300ee1f840ae8058801716fc03d40078012000c003800b0f861fcc00985550012000c00085cf0f12099c232869d01561d843b687670ed22a1424488750cb61cac39f83c3082a105c0cc80cf0af203cc08886128017001c3fc87f30002011c3f480090c7200ec0398177069e000c3e1800516e606ec00584a50c721f0c5eb889f0f121f8422e869d142226443b9400b801218e4039805f007605dc00081b1079601c403a8090800b002431c807300760d3c1128001052e00140d787e111d628443b98729057a054402688ff0c0d001e00585550002011c3f480090b9e003400380d9125500362aa87e9004e002400085cf04ce03643e9400b8fe6002400080470fd21fe408d801900921cd2004c001008e1fa400580090b9e00340e085af00221ccc43a8b83141228fc1a7820502e200d43f08aa5080200840ee828b0401003600080090016011c00681e10ec21ccc43a80150002173c00740158012000400580470fd2003409382df01f2011c3f481270f121fd4010814f00b5003600080090b9e002c2ac87f304ce1d843998875001a003e3e985bf0566295c0a2400d8ab2000400485cf001e099a004c00b0002011c3f4801500161fcc00080470fd200240e080510f1202dc3fc87f5001a0cec07d8413029a0294077834f005a1f4c3f085db0552029c3a886c90d16005a004c001008e1fa40058009002b05ac3fc40098002002c02387e90ff2046c00a833b07fa1f4c5078027113e07d41068009044d00560058001008e1fa43fc811b0fe600543f0802d0069002e00587c30e820002005c7c30002011c3f4800b024e006c0e087890ff204d400683290049006e3fc801b0016000402387e9024e1f0c3e9878917ae1a74083400b8f8600a400587f90002011c3f4800d0fe61f4c0578bd7003d00a63e1801b0542215418081f2801b000402387e9038202f40e4834101ca039c30385e3001a0a9200dc01b0f85003635e800c802b00041b1801480370004150825113ba21ec42a8409080e0a0c393873310ea2e0c1718a06802f0f141e181fa802b0aa400085db0b6615645088279053e1dcc3bb81fd0e1e1ce40654011800215645a7400f800216cc3b4873f0ece1cac3b088750e66173c2ac857515e628fc0ff85850b06083c043400d88060222005c7c303c6004c000855904a215d429389dd0812101c39382830e0e1ccc43a8b17041e281c00583cf09b62a8c00d859304d2117c3f9400b8dce1bac37086530bae137c51f40099146002a002c3bf077206bc4644001800a000c3e18009002a00140008055001e028c0c984ab0aaa17fc3b686b70d2e02140a381290fa6056400687e107d6095c008400d895615542ff876d0146064c34b88b1028e004c0c4812f095615542ff87690e7e1d84399839d112e0984034828e8013003c3e18789001a1e24002800100121f8409980488013005402a800500020a5c09980af0aaa070c0ec80270fa62c3c3b3872b0eda1a5c3b08733106a17544d3884d03be079c15180130012061c035855704da1a7c03e4009877a0d3c0b28039042e002409240158ff20014000822512e6055455b8017054e181c0258078801f0004002813301a60a5c0144007804e1f52002c015001e001c0008055026600c40028103005e1e2455b85cb08ba00cc3e94005805e1e240c9855906461f8455b85cb08ba1fe404d84ab0baa047455287610eda1d9c20381dd0e661a5c37f872b012e149400280b480670aa42db855900661fcc44c87f90136175408e81010ece1fd4203841b0e5602d2019c4a500661fe2017c133005d00ce2db8559027e17541548ab90ec22a9442b873303ba032a017c1b3005e0a744e38165034a0eea018c7e102be00d2017c1b300530ee41df81af02c900564b98001001e0cec0aa893d00aa0ff400a802f10ce2adc2e5800b086e2e5200ac33b07fa02cc4548b9514e5003e3e181e30026001c0008055001e00540998ab710f61c9c398872b0e661adc3b3809b0f22028c04c82d30fc2072c1db81a714d500563e18133156e156443d872b0ece00543f0881f0ff100561f5815f036a04ec0cd83bb077205e449b400f8f86001c000800f002a1e245eb80258146007e04c87e0802b21ec39886b70f1202143e9400f800225cc0aa8341156e03840c5816d02ca271c0e7400780aa0004003800f004e1f4c2db87f902662adc09385cb01261fcc42687e101ea104c132400f800e000419d815512e624f402a80e10175001e3e1805510f61cac3b3800701361fe400081550f86001c07f87e1013202bc006c00f0001001e0008055000e0034007c1270fe5003643d872b0ece156458787f8800f001c000400981ae0032003c1ad02aa) (ReplayFast.packedGroup 3 0x16001c004800100061f0c0098047000a002c2ba800d0ff2173c25589b10802044c2aa87610ed21dac12e84f910ea1cfc39080b903090036000807f001218e411285e501ee0f74000807f00120a6426282aa800b000403f80050ff2002c00085cf073a002400187c30026155400685f70ec21da43b5873310ea1cfc390857509f2282448c85850172037a006c0010aea173c58e8001001615542e784f51541002e00587f30002011c3f48009001a000c0288011002a003c11287f8802b1f0c26987888023014400480030f86000402387e9001a173c2aa8011115a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296177 : (runProg 6 (evenMask 217) (s2296177,get4 s2296177 0) p2296177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h56 h58 h64 h84 h92 h116 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u50 := (R (R (R Z4108 u36 36) u100 100) u114 114)
  have u51 := (R (R (R Z4109 u36 36) u100 100) u115 115)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2296177 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4138,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z938 u3 3) u20 20),(R u101 Z1940 101),Z3200⟩,⟨(R u1 Z396 1),Z1184,(R u37 Z2294 37),Z3430⟩,⟨Z546,Z1397,(R Z2459 u64 64),Z3712⟩,⟨(R u71 Z748 71),Z1589,(R u56 Z2875 56),Z3942⟩⟩,⟨⟨(R u65 Z66 65),Z1041,(R u121 Z2100 121),Z3259⟩,⟨Z450,(R u57 Z1239 57),Z2340,Z3519⟩,⟨(R Z595 u92 92),Z1499,(R (R (R Z2537 u97 97) u114 114) u115 115),Z3762⟩,⟨Z780,Z1612,(R u121 Z2938 121),Z3971⟩⟩,⟨⟨Z264,Z1103,(R Z2169 u122 122),Z3317⟩,⟨Z477,(R u121 Z1279 121),Z2369,Z3578⟩,⟨Z652,Z1542,(R u101 Z2738 101),Z3803⟩,⟨Z809,Z1712,(R u121 Z3037 121),Z4019⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1139 7),Z2227,Z3352⟩,⟨Z509,Z1342,Z2401,Z3620⟩,⟨(R u7 Z707 7),Z1563,(R u50 Z2770 50),Z3873⟩,⟨Z881,(R u37 Z1906 37),(R u121 Z3132 121),(R (R Z4053 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z969 u67 67) u115 115),(R u56 Z2031 56),(R Z3209 u122 122)⟩,⟨(R u65 Z418 65),(R u56 Z1197 56),(R u101 Z2311 101),Z3436⟩,⟨Z551,Z1461,Z2465,Z3719⟩,⟨Z759,Z1594,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R (R Z3948 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z70 65),Z1051,(R Z2112 u97 97),Z3263⟩,⟨Z455,(R u57 Z1248 57),Z2344,Z3534⟩,⟨Z599,Z1530,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3776⟩,⟨Z794,(R (R Z1628 u30 30) u64 64),(R u121 Z2944 121),Z3979⟩⟩,⟨⟨Z287,Z1121,Z2193,Z3322⟩,⟨Z481,Z1302,Z2374,Z3593⟩,⟨(R Z678 u30 30),Z1546,Z2748,Z3827⟩,⟨(R u1 Z817 1),Z1756,(R u124 (R u116 Z3095 116) 124),Z4027⟩⟩,⟨⟨(R u7 Z337 7),(R u71 Z1158 71),Z2253,Z3375⟩,⟨Z522,Z1364,Z2418,Z3645⟩,⟨(R u7 Z719 7),Z1571,Z2799,Z3877⟩,⟨(R Z885 u20 20),(R u37 Z1910 37),(R u121 Z3142 121),(R (R Z4067 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u116 (R u84 Z1006 84) 116),Z2064,(R Z3232 u64 64)⟩,⟨(R u65 Z431 65),(R u84 Z1209 84),(R u101 Z2320 101),Z3446⟩,⟨Z572,(R Z1472 u30 30),Z2474,Z3741⟩,⟨Z770,Z1600,(R u57 Z2922 57),Z3958⟩⟩,⟨⟨Z152,(R Z1072 u69 69),(R Z2141 u58 58),(R u124 Z3296 124)⟩,⟨Z460,(R u57 Z1254 57),Z2348,Z3566⟩,⟨(R Z621 u5 5),Z1534,(R (R u51 (R Z2616 u49 49) 51) u52 52),Z3783⟩,⟨Z800,(R (R Z1632 u30 30) u64 64),(R u57 Z3011 57),Z4002⟩⟩,⟨⟨(R Z296 u69 69),Z1125,(R Z2217 u99 99),Z3327⟩,⟨Z485,(R (R Z1313 u30 30) u58 58),Z2379,Z3612⟩,⟨Z693,Z1554,(R u56 Z2757 56),Z3833⟩,⟨(R u65 Z847 65),(R u37 Z1875 37),(R u57 Z3110 57),Z4035⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1167 71),(R u124 Z2261 124),Z3385⟩,⟨Z529,Z1384,(R Z2434 u103 103),Z3665⟩,⟨(R u7 Z725 7),Z1580,(R u56 (R u51 Z2807 51) 56),Z3881⟩,⟨(R u84 Z901 84),(R u37 Z1914 37),(R u121 Z3150 121),Z4078⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1023,(R u57 Z2076 57),(R Z3236 u64 64)⟩,⟨Z443,(R u84 Z1220 84),Z2332,Z3469⟩,⟨Z577,Z1495,Z2485,Z3756⟩,⟨Z775,Z1604,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3963⟩⟩,⟨⟨(R u84 Z184 84),(R Z1097 u30 30),(R Z2164 u122 122),(R u124 Z3303 124)⟩,⟨Z470,(R u121 Z1271 121),Z2362,Z3572⟩,⟨Z635,Z1538,(R Z2722 u49 49),Z3789⟩,⟨Z804,(R Z1654 u92 92),(R u57 Z3015 57),Z4010⟩⟩,⟨⟨(R u7 Z314 7),Z1129,(R Z2221 u99 99),Z3337⟩,⟨Z496,(R (R Z1338 u92 92) u122 122),Z2385,Z3616⟩,⟨Z701,Z1558,(R u56 (R u50 Z2766 50) 56),Z3854⟩,⟨Z864,(R u101 Z1892 101),(R u57 Z3117 57),Z4043⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z1174 71),Z2276,Z3412⟩,⟨(R Z540 u67 67),(R Z1391 u92 92),Z2440,Z3690⟩,⟨(R u71 Z740 71),Z1584,(R u56 Z2815 56),Z3885⟩,⟨Z917,(R u101 Z1936 101),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z4112 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4139,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u84 Z944 84),(R u101 Z1941 101),(R Z3205 u122 122)⟩,⟨(R u1 Z398 1),(R u56 Z1186 56),Z2299,Z3432⟩,⟨Z547,Z1400,(R Z2460 u64 64),Z3713⟩,⟨(R u71 Z749 71),Z1590,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3943⟩⟩,⟨⟨(R u65 Z67 65),(R Z1044 u5 5),(R u121 Z2102 121),Z3260⟩,⟨Z452,(R u57 Z1242 57),Z2341,Z3524⟩,⟨(R Z596 u92 92),Z1527,(R u50 Z2560 50),Z3763⟩,⟨Z785,Z1614,(R u121 Z2940 121),Z3972⟩⟩,⟨⟨(R Z269 u5 5),Z1109,Z2170,Z3318⟩,⟨Z478,(R u121 Z1280 121),Z2371,Z3579⟩,⟨Z659,Z1543,(R u101 Z2740 101),Z3805⟩,⟨Z810,(R u50 Z1729 50),(R u121 Z3038 121),(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1143 7),Z2230,Z3353⟩,⟨Z512,Z1346,(R Z2406 u39 39),Z3632⟩,⟨(R u7 Z710 7),Z1566,(R u50 Z2771 50),Z3874⟩,⟨(R u50 Z882 50),(R u37 Z1907 37),(R u121 Z3136 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4151,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u84 Z999 84),(R (R Z2033 u36 36) u39 39),(R Z3210 u122 122)⟩,⟨(R u65 Z422 65),(R u56 Z1198 56),(R u101 Z2313 101),Z3437⟩,⟨Z554,(R Z1469 u30 30),Z2466,Z3722⟩,⟨Z761,Z1595,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3951⟩⟩,⟨⟨(R u65 Z71 65),Z1054,Z2117,(R u124 Z3291 124)⟩,⟨Z456,(R u57 Z1250 57),Z2345,Z3545⟩,⟨Z602,Z1531,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3778⟩,⟨Z795,(R (R Z1629 u30 30) u64 64),(R (R u121 Z2945 121) u122 122),Z3999⟩⟩,⟨⟨Z290,Z1122,Z2197,Z3323⟩,⟨Z482,(R (R Z1310 u30 30) u58 58),Z2375,Z3596⟩,⟨Z679,Z1550,Z2753,Z3828⟩,⟨(R u1 Z823 1),(R (R (R Z1759 u97 97) u100 100) u114 114),(R u124 (R (R Z3101 u92 92) u122 122) 124),Z4032⟩⟩,⟨⟨(R u7 Z338 7),(R u71 Z1161 71),(R u124 Z2255 124),Z3380⟩,⟨Z523,Z1367,Z2420,Z3651⟩,⟨(R u7 Z720 7),Z1572,(R (R Z2800 u114 114) u120 120),Z3878⟩,⟨(R u84 Z891 84),(R u37 Z1911 37),(R u121 Z3143 121),Z4070⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u116 (R u84 Z1009 84) 116),(R u57 Z2067 57),(R Z3233 u64 64)⟩,⟨Z436,Z1210,Z2325,Z3452⟩,⟨Z573,Z1477,Z2477,Z3746⟩,⟨Z771,Z1601,(R u57 Z2924 57),Z3959⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R Z1075 u69 69),(R Z2142 u58 58),(R u124 Z3297 124)⟩,⟨Z462,(R u121 Z1265 121),Z2353,Z3568⟩,⟨(R Z625 u5 5),Z1535,(R (R u51 (R Z2618 u49 49) 51) u52 52),Z3784⟩,⟨Z801,Z1634,(R u57 Z3012 57),(R (R Z4005 u36 36) u100 100)⟩⟩,⟨⟨(R Z298 u69 69),Z1126,(R Z2218 u99 99),Z3328⟩,⟨Z486,(R (R Z1314 u30 30) u58 58),Z2381,Z3613⟩,⟨Z694,Z1555,Z2762,Z3835⟩,⟨(R u65 Z849 65),(R u37 Z1885 37),(R u57 Z3111 57),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z1169 71),(R u124 Z2265 124),Z3386⟩,⟨Z531,(R Z1388 u92 92),Z2435,Z3666⟩,⟨(R u71 Z733 71),Z1581,(R u56 Z2808 56),Z3882⟩,⟨(R u84 Z902 84),(R u37 Z1915 37),Z3158,(R (R Z4105 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1025,(R u57 Z2080 57),Z3240⟩,⟨Z444,Z1222,Z2333,Z3495⟩,⟨Z579,Z1496,Z2486,Z3758⟩,⟨Z776,Z1605,(R u121 Z2935 121),Z3964⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R Z1098 u30 30),(R Z2166 u122 122),Z3306⟩,⟨Z472,(R u121 Z1274 121),Z2365,Z3574⟩,⟨Z644,Z1539,(R u101 Z2729 101),Z3791⟩,⟨Z806,(R Z1655 u92 92),(R u124 (R u121 Z3026 121) 124),Z4015⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1132 7),(R Z2222 u99 99),Z3339⟩,⟨Z499,(R Z1339 u122 122),Z2388,Z3617⟩,⟨Z702,Z1559,(R u56 Z2767 56),Z3861⟩,⟨Z869,(R u101 Z1901 101),(R u57 Z3118 57),Z4048⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z1175 71),(R u37 Z2278 37),Z3424⟩,⟨(R Z541 u67 67),(R Z1392 u92 92),Z2444,Z3707⟩,⟨(R u71 Z742 71),Z1585,(R (R (R Z2855 u103 103) u115 115) u120 120),Z3886⟩,⟨Z928,(R u101 Z1937 101),(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R Z4113 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z945 84),Z2011,(R Z3206 u122 122)⟩,⟨Z410,(R u56 Z1191 56),(R u101 Z2304 101),Z3433⟩,⟨Z548,Z1406,(R Z2461 u64 64),Z3715⟩,⟨(R u71 Z751 71),Z1591,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3944⟩⟩,⟨⟨(R u65 Z68 65),(R Z1046 u5 5),(R u121 Z2106 121),Z3261⟩,⟨Z453,(R u57 Z1244 57),Z2342,Z3528⟩,⟨(R Z597 u92 92),Z1528,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3764⟩,⟨Z787,Z1623,(R u121 Z2941 121),Z3973⟩⟩,⟨⟨(R Z270 u5 5),Z1117,Z2189,Z3319⟩,⟨Z479,Z1288,Z2372,Z3589⟩,⟨(R Z673 u30 30),Z1544,(R u101 Z2742 101),Z3823⟩,⟨Z811,(R u50 Z1732 50),(R u121 Z3041 121),Z4025⟩⟩,⟨⟨Z334,(R u7 Z1146 7),Z2236,Z3372⟩,⟨(R Z515 u3 3),Z1358,(R Z2408 u39 39),Z3635⟩,⟨(R u7 Z713 7),Z1568,Z2773,Z3875⟩,⟨(R u50 Z883 50),(R u37 Z1908 37),(R u121 Z3137 121),Z4058⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,(R u116 (R u84 Z1000 84) 116),(R (R (R Z2058 u100 100) u103 103) u120 120),Z3211⟩,⟨(R u65 Z424 65),(R u56 Z1202 56),(R u101 Z2316 101),Z3439⟩,⟨Z569,(R Z1470 u30 30),Z2468,Z3724⟩,⟨Z764,Z1597,(R u57 Z2919 57),Z3952⟩⟩,⟨⟨Z87,Z1058,(R Z2138 u58 58),Z3293⟩,⟨Z457,(R u57 Z1251 57),Z2346,Z3563⟩,⟨Z605,Z1532,(R u51 Z2613 51),Z3780⟩,⟨Z796,(R (R Z1630 u30 30) u64 64),Z2999,Z4000⟩⟩,⟨⟨Z293,Z1123,Z2200,Z3324⟩,⟨Z483,(R (R Z1311 u30 30) u58 58),Z2377,Z3609⟩,⟨Z685,Z1551,(R u56 (R u50 Z2754 50) 56),Z3829⟩,⟨(R u65 Z840 65),(R (R (R Z1761 u97 97) u100 100) u114 114),Z3105,Z4033⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1163 71),Z2256,Z3382⟩,⟨Z525,Z1378,(R Z2430 u103 103),Z3661⟩,⟨(R u7 Z722 7),Z1574,(R (R Z2802 u114 114) u120 120),Z3879⟩,⟨(R u84 Z892 84),(R u37 Z1912 37),(R u121 Z3144 121),Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u116 (R u84 Z1012 84) 116),(R u57 Z2070 57),(R Z3234 u64 64)⟩,⟨Z440,(R u84 Z1213 84),Z2329,Z3456⟩,⟨Z574,Z1489,Z2482,Z3752⟩,⟨Z772,Z1602,(R u57 Z2925 57),Z3961⟩⟩,⟨⟨(R u84 Z179 84),Z1076,(R Z2143 u58 58),Z3300⟩,⟨Z467,(R u121 Z1268 121),Z2358,Z3569⟩,⟨Z628,Z1536,Z2700,Z3786⟩,⟨Z802,Z1641,(R u57 (R u51 Z3013 51) 57),Z4008⟩⟩,⟨⟨(R u7 Z304 7),Z1127,Z2219,Z3331⟩,⟨Z488,(R (R Z1336 u92 92) u122 122),Z2382,Z3614⟩,⟨Z699,Z1556,(R u56 (R u50 Z2764 50) 56),Z3837⟩,⟨(R u65 Z856 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3112 57),Z4041⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z1171 71),(R u124 Z2268 124),Z3390⟩,⟨Z535,(R Z1389 u92 92),Z2437,Z3670⟩,⟨(R u71 Z736 71),Z1582,(R u56 (R u51 Z2811 51) 56),Z3883⟩,⟨(R u84 Z904 84),(R u101 Z1933 101),Z3166,(R (R Z4106 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1028,(R u121 Z2093 121),Z3247⟩,⟨Z446,(R u84 Z1225 84),Z2335,Z3500⟩,⟨Z583,Z1497,Z2487,Z3759⟩,⟨Z777,Z1606,(R u121 Z2936 121),Z3965⟩⟩,⟨⟨Z247,(R Z1100 u30 30),(R Z2167 u122 122),(R u124 Z3309 124)⟩,⟨Z473,(R u121 Z1276 121),Z2367,Z3575⟩,⟨(R Z647 u69 69),Z1540,(R u101 Z2732 101),Z3792⟩,⟨Z807,(R Z1657 u92 92),(R u124 (R u121 Z3028 121) 124),Z4017⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1135 7),Z2223,Z3341⟩,⟨Z500,(R (R Z1340 u92 92) u122 122),Z2389,Z3618⟩,⟨Z703,Z1560,(R u56 Z2768 56),Z3866⟩,⟨(R u50 Z871 50),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3123 57),Z4049⟩⟩,⟨⟨Z386,Z1177,(R u37 Z2285 37),Z3425⟩,⟨(R Z543 u67 67),Z1393,(R Z2456 u64 64),Z3708⟩,⟨(R u71 Z745 71),Z1586,(R u56 Z2863 56),Z3939⟩,⟨(R u51 Z932 51),(R u101 Z1938 101),(R (R Z3183 u30 30) u58 58),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4145,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z948 84),(R u56 Z2025 56),(R Z3207 u122 122)⟩,⟨(R u65 Z415 65),Z1196,(R u101 Z2310 101),Z3434⟩,⟨Z550,Z1447,Z2462,Z3716⟩,⟨Z758,Z1592,(R (R u56 Z2883 56) u64 64),Z3945⟩⟩,⟨⟨(R u65 Z69 65),(R Z1049 u5 5),(R u121 Z2109 121),Z3262⟩,⟨Z454,(R u57 Z1245 57),Z2343,Z3531⟩,⟨(R Z598 u92 92),Z1529,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3775⟩,⟨Z790,(R Z1627 u30 30),(R u121 Z2942 121),Z3978⟩⟩,⟨⟨Z284,Z1120,Z2191,Z3321⟩,⟨Z480,Z1296,Z2373,Z3591⟩,⟨(R Z675 u30 30),Z1545,(R u101 Z2745 101),Z3826⟩,⟨(R u1 Z814 1),(R (R Z1734 u33 33) u36 36),(R u124 (R u116 Z3086 116) 124),Z4026⟩⟩,⟨⟨(R u7 Z335 7),(R u7 Z1149 7),(R u124 Z2252 124),Z3373⟩,⟨(R Z519 u3 3),Z1363,Z2414,Z3644⟩,⟨(R u7 Z714 7),Z1569,Z2788,Z3876⟩,⟨(R u50 Z884 50),(R u37 Z1909 37),(R u121 Z3138 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4167,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u116 (R u84 Z1003 84) 116),(R (R (R Z2060 u100 100) u103 103) u120 120),Z3231⟩,⟨(R u65 Z428 65),(R Z1203 u20 20),(R u101 Z2317 101),Z3443⟩,⟨Z571,(R Z1471 u30 30),Z2471,Z3733⟩,⟨Z768,Z1598,(R u57 Z2921 57),Z3953⟩⟩,⟨⟨Z141,Z1060,(R Z2140 u58 58),Z3294⟩,⟨Z459,(R u57 Z1253 57),Z2347,Z3564⟩,⟨Z609,Z1533,(R (R u51 (R Z2615 u49 49) 51) u52 52),Z3782⟩,⟨Z798,(R Z1631 u64 64),(R u57 (R u51 Z3010 51) 57),Z4001⟩⟩,⟨⟨(R Z295 u69 69),Z1124,Z2203,Z3325⟩,⟨Z484,(R Z1312 u58 58),Z2378,Z3610⟩,⟨Z691,Z1553,(R u56 Z2755 56),Z3830⟩,⟨(R u65 Z843 65),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u57 Z3106 57),Z4034⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1165 71),(R u124 Z2259 124),Z3384⟩,⟨Z526,Z1381,(R Z2432 u103 103),Z3663⟩,⟨(R u7 Z723 7),Z1579,Z2806,Z3880⟩,⟨Z895,(R u37 Z1913 37),(R u121 Z3149 121),Z4072⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u84 Z1017 84) u92 92),(R u57 Z2074 57),(R Z3235 u64 64)⟩,⟨Z441,(R u84 Z1219 84),Z2330,Z3458⟩,⟨Z576,Z1494,Z2484,Z3754⟩,⟨Z774,Z1603,(R u57 Z2928 57),Z3962⟩⟩,⟨⟨(R u84 Z181 84),Z1077,Z2156,(R u124 Z3302 124)⟩,⟨Z469,(R u121 Z1270 121),Z2361,Z3570⟩,⟨Z631,Z1537,(R u37 Z2710 37),Z3787⟩,⟨Z803,(R Z1653 u92 92),(R u57 (R u51 Z3014 51) 57),Z4009⟩⟩,⟨⟨(R u7 Z305 7),Z1128,(R Z2220 u99 99),Z3333⟩,⟨Z493,(R (R Z1337 u92 92) u122 122),Z2383,Z3615⟩,⟨Z700,Z1557,(R u56 (R u50 Z2765 50) 56),Z3841⟩,⟨Z859,(R u101 Z1891 101),(R u57 Z3116 57),Z4042⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z1172 71),(R Z2271 u100 100),Z3401⟩,⟨Z538,(R Z1390 u92 92),Z2439,Z3689⟩,⟨(R u71 Z739 71),Z1583,(R u56 (R u51 Z2813 51) 56),Z3884⟩,⟨Z907,(R u101 Z1934 101),(R (R Z3179 u58 58) u64 64),(R (R Z4107 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1032,(R u121 Z2096 121),Z3258⟩,⟨Z447,Z1235,Z2336,Z3501⟩,⟨(R Z593 u92 92),Z1498,(R u121 Z2532 121),Z3760⟩,⟨Z778,Z1611,(R u121 Z2937 121),(R (R Z3968 u36 36) u100 100)⟩⟩,⟨⟨Z261,(R Z1102 u30 30),(R Z2168 u122 122),(R Z3314 u120 120)⟩,⟨Z476,(R u121 Z1277 121),Z2368,Z3577⟩,⟨(R Z651 u69 69),Z1541,(R u101 Z2736 101),Z3801⟩,⟨Z808,(R Z1658 u92 92),(R u124 (R u121 Z3029 121) 124),Z4018⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1137 7),Z2224,Z3351⟩,⟨Z503,Z1341,Z2392,Z3619⟩,⟨Z704,Z1562,(R u56 Z2769 56),Z3868⟩,⟨(R u50 Z873 50),Z1905,(R u57 Z3124 57),Z4050⟩⟩,⟨⟨(R u1 Z392 1),Z1182,(R u37 Z2291 37),Z3427⟩,⟨(R Z545 u67 67),Z1395,(R Z2458 u64 64),Z3710⟩,⟨(R u71 Z746 71),Z1588,(R u56 Z2869 56),Z3941⟩,⟨(R u51 Z935 51),(R u101 Z1939 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4133⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296177 ok2296177)
