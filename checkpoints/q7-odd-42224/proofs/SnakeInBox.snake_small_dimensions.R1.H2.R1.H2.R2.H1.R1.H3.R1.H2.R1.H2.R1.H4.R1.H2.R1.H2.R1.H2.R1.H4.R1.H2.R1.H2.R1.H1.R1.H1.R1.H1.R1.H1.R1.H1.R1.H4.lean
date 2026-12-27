import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2459867 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 680003) (lf 811091) (lf 131951865233436)) (node (lf 10268876933) (lf 51133264076869) (lf 3514795) (lf 2031674)) (node (lf 35736342732817) (lf 123709890928845) (lf 3195211) (lf 15034122324)) (node (lf 11745452199) (lf 136904835915945) (lf 3383707) (lf 11745452199))) (node (node (lf 581639) (lf 98530627489893313900199942) (lf 8389615675) (lf 125355600674856)) (node (lf 1253401) (lf 52232775720983) (lf 3522841) (lf 13422362691)) (node (lf 11611218085) (lf 15101321437) (lf 3490135) (lf 16107962480)) (node (lf 11437260579666835849238) (lf 7449960491) (lf 13422362631) (lf 11437260579666835849238))) (node (node (lf 7379382255801213173892) (lf 876635) (lf 14093884496544902529086) (lf 16107536496)) (node (lf 32437673631771) (lf 136903762043093) (lf 3522857) (lf 2031811)) (node (lf 88858040197222780681601030) (lf 129757943210180) (lf 3408231) (lf 16913465468)) (node (lf 68723570860061) (lf 132507057823917) (lf 16912449543) (lf 68723570860061))) (node (node (lf 11879456909) (lf 909391) (lf 16980582593) (lf 16107044918)) (node (lf 2214846491) (lf 6241869907) (lf 3522875) (lf 14362001487)) (node (lf 1044931881915941000) (lf 57731273498697) (lf 3391859) (lf 1044931881915941000)) (node (lf 69823216672799) (lf 62129856946281) (lf 125354526933016) (lf 69823216672799)))) (node (node (node (lf 1089541) (lf 1613893) (lf 7852564565) (lf 11544100904)) (node (lf 14295474325) (lf 102762089264516544363790356) (lf 3244303) (lf 109964048269376)) (node (lf 123705863938201) (lf 139103322218653) (lf 3342667) (lf 16644735060)) (node (lf 62125695688745) (lf 136904835899593) (lf 3506559) (lf 62125695688745))) (node (node (lf 1630343) (lf 7896134315035445444742) (lf 2072701) (lf 138549740404776)) (node (lf 48929945346057) (lf 103367511432038939215052822) (lf 3391773) (lf 14228676692)) (node (lf 125905424130181) (lf 6913040483) (lf 3277151) (lf 126459138850916)) (node (lf 93696104730989123407757334) (lf 130857723322538) (lf 14228185172) (lf 93696104730989123407757334))) (node (node (lf 918820095555379332) (lf 1925339) (lf 115457101795695841518534718) (lf 475190)) (node (lf 10404368998033204142098) (lf 136903762043033) (lf 3326251) (lf 17047249022)) (node (lf 1384489) (lf 1892455) (lf 3539303) (lf 1384489)) (node (lf 35738356244511) (lf 130307497500845) (lf 92369177608216) (lf 35738356244511))) (node (node (lf 1812127763) (lf 1712209) (lf 16712081601) (lf 12885426234)) (node (lf 2080595991) (lf 1810525) (lf 3440961) (lf 15302516836)) (node (lf 130303739076749) (lf 57731273269289) (lf 3252619) (lf 130303739076749)) (node (lf 35738356228145) (lf 13577312605488510992432) (lf 138548666662936) (lf 35738356228145)))) (node (node (node (lf 13221568645) (lf 55531042086981) (lf 7986798679) (lf 11274838056)) (node (lf 30238247673875) (lf 102762974726248130400518164) (lf 3391763) (lf 117660629778496)) (node (lf 2617548835) (lf 69825364451415) (lf 3424597) (lf 125358687682646)) (node (lf 62125695639569) (lf 136905372803241) (lf 11274616839) (lf 62125695639569))) (node (node (lf 22541666230281) (lf 44535120453641) (lf 14020088513050138345532) (lf 12886310976)) (node (lf 84628054144109948558278664) (lf 999917878962077846) (lf 3227943) (lf 1835203)) (node (lf 15369281669) (lf 59930162520133) (lf 3514795) (lf 139653278580836)) (node (lf 31339772715033) (lf 68726792478821) (lf 1835143) (lf 31339772715033))) (node (node (lf 1433745) (lf 7315628109) (lf 17114833121) (lf 13422362678)) (node (lf 51129505521691) (lf 136903762026697) (lf 3424567) (lf 15034024008)) (node (lf 89464347826477860678582308) (lf 108203214782563847118569510) (lf 3309935) (lf 89464347826477860678582308)) (node (lf 69823350956079) (lf 69826572574823) (lf 10201096216) (lf 69823350956079))) (node (node (lf 46730922074131) (lf 132506252353737) (lf 3195139) (lf 647226)) (node (lf 10805829787) (lf 51132995575837) (lf 3211591) (lf 16107823216)) (node (lf 1062946280693858444) (lf 62129453998121) (lf 3375485) (lf 1062946280693858444)) (node (lf 11806208975238779568176) (lf 8892402629997261095088) (lf 10469457948) (lf 11806208975238779568176)))) (node (node (node (lf 13221798021) (lf 7822338331541218279556) (lf 16712007896) (lf 13892911144)) (node (lf 47832447000599) (lf 118761551593620) (lf 3227927) (lf 131954281152576)) (node (lf 1351717) (lf 12913288357382577569822) (lf 3359063) (lf 138552827412566)) (node (lf 106114751766697) (lf 1925227) (lf 1105974) (lf 106114751766697))) (node (node (lf 110512261111941) (lf 119310502125765) (lf 16980476124) (lf 14362706006)) (node (lf 84628054252200188107194376) (lf 48934106603545) (lf 3375401) (lf 15436636262)) (node (lf 30239724216359) (lf 107598678076773038304280612) (lf 3457381) (lf 139653412798566)) (node (lf 94905178124558541550600218) (lf 68726792429645) (lf 16107044871) (lf 94905178124558541550600218))) (node (node (lf 2214731785) (lf 15906480269) (lf 17114734817) (lf 14362001462)) (node (lf 720662262378037388) (lf 136904298930329) (lf 3359035) (lf 16644636744)) (node (lf 792726454291169416) (lf 1071984270166769830) (lf 3457393) (lf 792726454291169416)) (node (lf 69823216705591) (lf 110620845065368920025317422) (lf 13892780056) (lf 69823216705591))) (node (node (lf 46730922074117) (lf 6107619411) (lf 3293443) (lf 1835066)) (node (lf 35736342749213) (lf 123709890978005) (lf 3408201) (lf 16913129596)) (node (lf 7449468971) (lf 128108608659625) (lf 3473789) (lf 7449468971)) (node (lf 11806208974138999439392) (lf 1007735) (lf 117658213859356) (lf 11806208974138999439392))))) (node (node (node (node (lf 1106053) (lf 811075) (lf 13651140118578578866258) (lf 16644276252)) (node (lf 117108257235077) (lf 51133264076821) (lf 3547567) (lf 16912449594)) (node (lf 35736342700049) (lf 139103322218709) (lf 3244363) (lf 125358553464916)) (node (lf 16040452263) (lf 136905372803301) (lf 3408255) (lf 16040452263))) (node (node (lf 1122439) (lf 98531217785703672605851654) (lf 8523833451) (lf 126455112319016)) (node (lf 18143619768341) (lf 103367511432038939215151174) (lf 3244315) (lf 13423370312)) (node (lf 125905692598437) (lf 15101304993) (lf 3539287) (lf 2031840)) (node (lf 11437512784544570728486) (lf 7181459499) (lf 13422878792) (lf 11437512784544570728486))) (node (node (lf 1155085) (lf 12175328519692063703106) (lf 14093884496544902398014) (lf 2031788)) (node (lf 32437539397651) (lf 123709622509769) (lf 3195179) (lf 16912449603)) (node (lf 88859811084653856798556166) (lf 129757943210148) (lf 3424615) (lf 17047683198)) (node (lf 68723839311901) (lf 139104396091565) (lf 16912539772) (lf 68723839311901))) (node (node (lf 11879456905) (lf 1695943) (lf 16980517089) (lf 2031670)) (node (lf 2214846487) (lf 6241869851) (lf 3350935) (lf 1835087)) (node (lf 1400875) (lf 57731273498665) (lf 3424627) (lf 1400875)) (node (lf 105565935485086) (lf 62129856913457) (lf 126454038577176) (lf 105565935485086)))) (node (node (node (lf 2483200005) (lf 46734412161093) (lf 8523800679) (lf 11274731560)) (node (lf 14295408773) (lf 102762974726248130400632852) (lf 3260687) (lf 12885549120)) (node (lf 123708011454621) (lf 121510330736797) (lf 3178833) (lf 138552693194836)) (node (lf 62126769446959) (lf 136904835899561) (lf 3539327) (lf 62126769446959))) (node (node (lf 1122313) (lf 8486430125394151096454) (lf 14020088513050675347548) (lf 139649252048936)) (node (lf 18143619751945) (lf 122060287959238) (lf 3522845) (lf 14362001475)) (node (lf 11611185285) (lf 7181475939) (lf 3293535) (lf 131956697071716)) (node (lf 11437512784544503480342) (lf 1941613) (lf 14362001415) (lf 11437512784544503480342))) (node (node (lf 385041) (lf 1053962173398220994) (lf 17114718399) (lf 12885426230)) (node (lf 10404369013426501156891) (lf 123709622493385) (lf 3178801) (lf 13422420040)) (node (lf 26940786663461) (lf 108203214782563847118798918) (lf 3309933) (lf 26940786663461)) (node (lf 69823350956091) (lf 1957999) (lf 10200989720) (lf 69823350956091))) (node (node (lf 10109185061857406386195) (lf 62127843418185) (lf 16711950529) (lf 548922)) (node (lf 4228112411) (lf 68725718605909) (lf 3473729) (lf 15435874383)) (node (lf 792728653582860428) (lf 62129454227529) (lf 3449251) (lf 792728653582860428)) (node (lf 35738356162593) (lf 13577312605488510795824) (lf 139648178307096) (lf 35738356162593)))) (node (node (node (lf 10000375941) (lf 55531042021381) (lf 7986798647) (lf 13087604776)) (node (lf 47830433718291) (lf 121510330671253) (lf 3490067) (lf 15033958464)) (node (lf 2886000675) (lf 52232909938719) (lf 3473749) (lf 126458199326806)) (node (lf 62126769446929) (lf 132506789159081) (lf 11275395112) (lf 62126769446929))) (node (node (lf 40133852274697) (lf 99135754527523827993837576) (lf 114852565098911132447113276) (lf 1597612)) (node (lf 84628054252200188107210772) (lf 122060220711062) (lf 3260711) (lf 15301640259)) (node (lf 1368103) (lf 55531981545509) (lf 3375461) (lf 131956831289446)) (node (lf 35737953443865) (lf 68727060930661) (lf 15301927012) (lf 35737953443865))) (node (node (lf 1695903) (lf 14832738501) (lf 17114800369) (lf 647222)) (node (lf 51129237069845) (lf 136903762026649) (lf 3473719) (lf 125357748158536)) (node (lf 89464347826474012186542088) (lf 130857454854342) (lf 3342703) (lf 89464347826474012186542088)) (node (lf 69823350956063) (lf 69826572574767) (lf 13087473688) (lf 69823350956063))) (node (node (lf 46731190509587) (lf 5839167571) (lf 3227907) (lf 1695802)) (node (lf 14966579351) (lf 68725718556701) (lf 3227975) (lf 2031695)) (node (lf 3288719403) (lf 132506789404901) (lf 3391869) (lf 3288719403)) (node (lf 11806208975238779568160) (lf 974965) (lf 105563585773596) (lf 11806208975238779568160)))) (node (node (node (lf 73735) (lf 8412634141899923931268) (lf 8523849851) (lf 116559507521576)) (node (lf 47832446984211) (lf 120960574849172) (lf 3375385) (lf 16644571200)) (node (lf 55528088969251) (lf 123710025195735) (lf 3408215) (lf 139652339056726)) (node (lf 132503030833321) (lf 7449976939) (lf 475143) (lf 132503030833321))) (node (node (lf 110512261177481) (lf 8560262142083443769540) (lf 2089087) (lf 1835180)) (node (lf 972861642219094152) (lf 48934106505241) (lf 3408169) (lf 16107044931)) (node (lf 56628540153895) (lf 107598678058756990325784612) (lf 3506533) (lf 16644964464)) (node (lf 11585104751532957843482) (lf 13429734148749317144652) (lf 16107233392) (lf 11585104751532957843482))) (node (node (lf 3288473609) (lf 663631) (lf 17114603713) (lf 1835062)) (node (lf 990879889489084556) (lf 136903761928345) (lf 3391803) (lf 138551887888456)) (node (lf 1044931881915957412) (lf 130857387475110) (lf 3482023) (lf 1044931881915957412)) (node (lf 69823216705583) (lf 132507192090855) (lf 116558433779736) (lf 69823216705583))) (node (node (lf 46731190509573) (lf 5839151123) (lf 3326211) (lf 15301640250)) (node (lf 35736342749209) (lf 123709890977949) (lf 3424585) (lf 17046683727)) (node (lf 7449468967) (lf 136905372803303) (lf 3506557) (lf 7449468967)) (node (lf 106115624206496) (lf 974947) (lf 15033663516) (lf 106115624206496))))) (node (node (node (node (lf 1597573) (lf 1614019) (lf 8389566565) (lf 138548935098396)) (node (lf 14295441557) (lf 51132995510293) (lf 3162383) (lf 17046683706)) (node (lf 10625473221738958618640) (lf 123709890928797) (lf 3260747) (lf 126458065109076)) (node (lf 1450033) (lf 132506789388489) (lf 3441023) (lf 1450033))) (node (node (lf 1237127) (lf 98531217821735768159698950) (lf 8523833435) (lf 131952670539816)) (node (lf 18143619768329) (lf 103367511432038939215151126) (lf 3277083) (lf 1695939)) (node (lf 11342749829) (lf 15101272225) (lf 3277149) (lf 16913268860)) (node (lf 11437512784544570728470) (lf 16040960235) (lf 1695879) (lf 11437512784544570728470))) (node (node (lf 95118293049477) (lf 1794253) (lf 14093884496544365527102) (lf 16912842876)) (node (lf 50031738724379) (lf 136904298930391) (lf 3244331) (lf 16913031292)) (node (lf 95668787273862) (lf 127558718357668) (lf 3457383) (lf 139654889193596)) (node (lf 1564735) (lf 132507057627309) (lf 17046683655) (lf 1564735))) (node (node (lf 14026940553) (lf 1827023) (lf 16980385985) (lf 16912449590)) (node (lf 4228128799) (lf 6376087579) (lf 3375425) (lf 1835215)) (node (lf 1342130966160039970) (lf 62129454243913) (lf 3506547) (lf 1342130966160039970)) (node (lf 139650795946142) (lf 62129856716849) (lf 131951596797976) (lf 139650795946142)))) (node (node (node (lf 10000343173) (lf 55531042054213) (lf 8523800663) (lf 11274764328)) (node (lf 954848893111279748) (lf 102762974708232082422267924) (lf 3293455) (lf 13893107776)) (node (lf 8265006124671624773784) (lf 139103053717661) (lf 3375445) (lf 139652204838996)) (node (lf 35737416572945) (lf 128108474212521) (lf 10200743943) (lf 35737416572945))) (node (node (lf 22541666164741) (lf 8486466157489704943750) (lf 14020088513050675347516) (lf 1409078)) (node (lf 48930482233353) (lf 122060287959190) (lf 3178785) (lf 14362894422)) (node (lf 15369347237) (lf 6778806307) (lf 3318163) (lf 16644866148)) (node (lf 35737953558569) (lf 62129722712165) (lf 14362402902) (lf 35737953558569))) (node (node (lf 9961593105864873607174) (lf 6241787981) (lf 140203706269886) (lf 548918)) (node (lf 10404369013426501148690) (lf 136904298930389) (lf 3359031) (lf 116561655005256)) (node (lf 22542605918217) (lf 108203214782563847118798886) (lf 3211631) (lf 22542605918217)) (node (lf 35738356211759) (lf 69826572574827) (lf 10201022488) (lf 35738356211759))) (node (node (lf 1220629) (lf 62127843385361) (lf 16175079617) (lf 1597498)) (node (lf 6375596059) (lf 68725718605853) (lf 3522881) (lf 15436734566)) (node (lf 1062946280693907620) (lf 62129454227497) (lf 3187075) (lf 1062946280693907620)) (node (lf 35738222010417) (lf 13577312605488242360368) (lf 92369446043676) (lf 35738222010417)))) (node (node (node (lf 13221601413) (lf 125908377215173) (lf 7986667575) (lf 109962437656616)) (node (lf 30238650343447) (lf 120960776315076) (lf 3522835) (lf 125357211287616)) (node (lf 6644097059) (lf 69825364418591) (lf 3490133) (lf 131955757547606)) (node (lf 11216124826914795094032) (lf 136904835670185) (lf 1409159) (lf 11216124826914795094032))) (node (node (lf 40134926082057) (lf 99135754527527676485861384) (lf 14020088509751603462204) (lf 13423181896)) (node (lf 84628054252196339615170568) (lf 1777753) (lf 3309863) (lf 15302418532)) (node (lf 30239321546787) (lf 59930162274341) (lf 3391845) (lf 16644882534)) (node (lf 11585104751533025091626) (lf 62129722662989) (lf 15435874311) (lf 11585104751533025091626))) (node (node (lf 1695919) (lf 15906480325) (lf 17114800353) (lf 1695798)) (node (lf 85837127663781805736280084) (lf 136904298930377) (lf 3506487) (lf 126457259802696)) (node (lf 89464347826477860678582280) (lf 130857454854310) (lf 3375473) (lf 89464347826477860678582280)) (node (lf 34638576148527) (lf 69826438324327) (lf 109961363914776) (lf 34638576148527))) (node (node (lf 15944596496389) (lf 6107603027) (lf 3252619) (lf 14227767354)) (node (lf 1318945) (lf 68725718491165) (lf 3342663) (lf 2031823)) (node (lf 3288719399) (lf 136904835916005) (lf 3416479) (lf 3288719399)) (node (lf 11806208975238779502624) (lf 1007733) (lf 109961632350236) (lf 11806208975238779502624)))) (node (node (node (lf 188423) (lf 1630279) (lf 8389615723) (lf 117659019165736)) (node (lf 84023517438318590189256710) (lf 990910679573102740) (lf 3408153) (lf 138551351017536)) (node (lf 55528088969221) (lf 140202833862871) (lf 3424599) (lf 15302656100)) (node (lf 1343636) (lf 7315742763) (lf 1105978) (lf 1343636))) (node (node (lf 110512261243017) (lf 7969930299079227113608) (lf 69827243663455) (lf 15302230116)) (node (lf 972865490711117960) (lf 48933972287513) (lf 3424553) (lf 16107724912)) (node (lf 56628540137507) (lf 107598678076771388835266596) (lf 3539301) (lf 138554572243056)) (node (lf 35738222026781) (lf 132507057873069) (lf 2031623) (lf 35738222026781))) (node (node (lf 3288604689) (lf 647239) (lf 16980582641) (lf 15301640246)) (node (lf 990878240020267148) (lf 1794139) (lf 3440955) (lf 139651399532616)) (node (lf 1044928033423917192) (lf 1908841) (lf 3539313) (lf 1044928033423917192)) (node (lf 69823216705567) (lf 9372026984762365821102) (lf 117657945423896) (lf 69823216705567))) (node (node (lf 86321931657349) (lf 1744981) (lf 3350935) (lf 15435874362)) (node (lf 18143888220177) (lf 139103053766869) (lf 3457353) (lf 17047347326)) (node (lf 11879702699) (lf 132506789404873) (lf 3539325) (lf 11879702699)) (node (lf 565315) (lf 1007715) (lf 125354795368476) (lf 565315))))) (node (node (node (node (lf 13020217476) (lf 1630403) (lf 8389566549) (lf 139648446742556)) (node (lf 10537312389) (lf 102762974726248130400632900) (lf 3211535) (lf 13087801408)) (node (lf 10625612834976808796176) (lf 123709890863261) (lf 3293515) (lf 131955623329876)) (node (lf 35737416622121) (lf 132506789388457) (lf 3473791) (lf 35737416622121))) (node (node (lf 1368199) (lf 127008023060679) (lf 8523833403) (lf 16644374568)) (node (lf 48930482233367) (lf 103367511405016791359471638) (lf 3326235) (lf 14227767363)) (node (lf 15369314469) (lf 8302034753247350751392) (lf 3211615) (lf 17047486590)) (node (lf 11437512781245968597014) (lf 16040943787) (lf 14227767303) (lf 11437512781245968597014))) (node (node (lf 112711552966797) (lf 1925325) (lf 14093884494345342271550) (lf 17047060606)) (node (lf 32437673615379) (lf 136903762043081) (lf 3309867) (lf 17046683715)) (node (lf 126455515504774) (lf 129757741613220) (lf 3506535) (lf 126455515504774)) (node (lf 35738356244535) (lf 139104127590573) (lf 17046757502) (lf 35738356244535))) (node (node (lf 11879587985) (lf 1958095) (lf 16712081633) (lf 17046683702)) (node (lf 6375612447) (lf 122060556427418) (lf 3408193) (lf 15301640271)) (node (lf 15704899755) (lf 62129454243881) (lf 3539315) (lf 15704899755)) (node (lf 1581121) (lf 13577312605488510992464) (lf 16644243480) (lf 1581121)))) (node (node (node (lf 11074084997) (lf 55530236715013) (lf 8523800631) (lf 105564391079976)) (node (lf 1237015) (lf 102762974726246480931749908) (lf 3326223) (lf 116561118134336)) (node (lf 8265006124671490523280) (lf 1826911) (lf 3391829) (lf 15034138710)) (node (lf 62126769446953) (lf 136905372803273) (lf 10201653272) (lf 62126769446953))) (node (node (lf 40133852209157) (lf 1646665) (lf 14020088513050675216444) (lf 1409082)) (node (lf 84626873552489231146975240) (lf 118761685827734) (lf 3309861) (lf 1835075)) (node (lf 125905692565637) (lf 1876069) (lf 3342687) (lf 138553766936676)) (node (lf 35737953558553) (lf 68727060930667) (lf 1835015) (lf 35737953558553))) (node (node (lf 1302673) (lf 6241755205) (lf 17114833145) (lf 1597494)) (node (lf 1286173) (lf 123709622493337) (lf 3408183) (lf 117661166649416)) (node (lf 89462576903014139050622984) (lf 108203214755541699262988326) (lf 3285391) (lf 89462576903014139050622984)) (node (lf 69823350956087) (lf 62129856929839) (lf 105563317338136) (lf 69823350956087))) (node (node (lf 15944596496403) (lf 12396576851988690042896) (lf 1144052859925168320) (lf 13422362682)) (node (lf 6375596055) (lf 68725718556749) (lf 3547567) (lf 16107044943)) (node (lf 1062944631225090188) (lf 57731139051561) (lf 3219847) (lf 1062944631225090188)) (node (lf 96716463925156082222497824) (lf 13577312604388730732592) (lf 10469425180) (lf 96716463925156082222497824)))) (node (node (node (lf 13221666949) (lf 125908377182341) (lf 16712016089) (lf 11274936360)) (node (lf 47830836387863) (lf 120960776315028) (lf 3211543) (lf 126456722931776)) (node (lf 6644129827) (lf 12913148743045081579550) (lf 3539285) (lf 16644751446)) (node (lf 106114751783085) (lf 8855486620552901755048) (lf 442375) (lf 106114751783085))) (node (node (lf 92919001325701) (lf 114912455614661) (lf 16980484317) (lf 1409103)) (node (lf 84628054252200188107210760) (lf 48934106603593) (lf 3326247) (lf 15435874371)) (node (lf 56627600613411) (lf 107598678076773038304280644) (lf 3424613) (lf 138553901154406)) (node (lf 11585104751533025091610) (lf 68727060930637) (lf 15436144742) (lf 11585104751533025091610))) (node (node (lf 927837191354318982) (lf 13758931085) (lf 17114800321) (lf 14227767350)) (node (lf 85837127663781805736230924) (lf 123709622395033) (lf 3522871) (lf 131954818023496)) (node (lf 89464347826477860678565896) (lf 127558852591782) (lf 3408241) (lf 89464347826477860678565896)) (node (lf 34638576148511) (lf 69826438291503) (lf 10201194520) (lf 34638576148511))) (node (node (lf 46731190542357) (lf 5704933395) (lf 3285391) (lf 14362001466)) (node (lf 18144022470681) (lf 12839352759550854397980) (lf 3375433) (lf 16912449615)) (node (lf 7449485359) (lf 128108608659657) (lf 3441021) (lf 7449485359)) (node (lf 11806208975238511067168) (lf 958547) (lf 116558702215196) (lf 11806208975238511067168)))) (node (node (node (lf 319495) (lf 56630687899719) (lf 8389615707) (lf 15033761832)) (node (lf 86871620378758) (lf 1761367) (lf 3424537) (lf 139650862661696)) (node (lf 1315073083908046852) (lf 9371954918371161129118) (lf 3473751) (lf 15436873830)) (node (lf 31339772698647) (lf 7449960547) (lf 12886007872) (lf 31339772698647))) (node (node (lf 6198790635083801870468) (lf 8560262138234951729288) (lf 14093884496544902529118) (lf 15436447846)) (node (lf 1269787) (lf 123709622509781) (lf 3457321) (lf 2031683)) (node (lf 56628540203047) (lf 107598678076773038304034852) (lf 3359079) (lf 139654083887216)) (node (lf 68723839311931) (lf 130307900350637) (lf 2031751) (lf 68723839311931))) (node (node (lf 5436088337) (lf 778319) (lf 16980582625) (lf 15435874358)) (node (lf 990879889489035404) (lf 6376104027) (lf 3473723) (lf 14227767375)) (node (lf 1044931881915957384) (lf 62129454243941) (lf 3359091) (lf 1044931881915957384)) (node (lf 69823216672815) (lf 1974385) (lf 15033630744) (lf 69823216672815))) (node (node (lf 10537345173) (lf 51133264076883) (lf 3482023) (lf 16107044922)) (node (lf 35736342732825) (lf 121510733455517) (lf 3490121) (lf 117661971955796)) (node (lf 11879702695) (lf 136904835915977) (lf 3359103) (lf 11879702695)) (node (lf 581699) (lf 1007699) (lf 126454307012636) (lf 581699))))))
set_option maxRecDepth 524288 in
private def p2459867 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x118422f86928d0f04d43e244cd816a13343ce464f89aa1484153463384ba1d5c11146138c86191422f863a8ba711542e187448b8f06b40d785c884ab0d141a18255007d170e3ce808f063116ce20781a28b5b062c1d7877a8b5318841d986248b4b10d421682ed05ea107428145a3802a01222c0c4150b01001e2dd80068b2b16c42e945758b8615d22b7c58f0add15ae2df856a8ad316642b445678b3e159a2b2c5a90d51158e2d685648ac316dc2b1455b8b6615822acc5c70ab514c62c985588a5b165429844e38b4614b2103c029040d08b6131822c8453098c114422b84c608aa125c5a509c5088e12e822284430974110421984ba0862111c1ff044508860ff8220843307fc10c4005800a092a003c6bd000d174e35880068aeb1b14003456f8ba6001a2b5c6c1000d15a632780068acf1a1c00345658d5a001a2b1c6b9000d158635a80068ab71b2400345598c26001a298c633000d14b6351800689c71a940034207840e001a102c205000d11ee271847a896f138c25b44a789c6129a121c52d04850136296804c800314b4000452b8a5a14aa258c569096112662b4849889e715a427944ef8ade1e62238c56f08e101ae277806a898313bc26044938ad6124a27dc56b09f512462ba8490891315d424444db8aea136a246c53109191486298852089ff14c427f45458ab61562283c55b0a8913f62ad84fc8807159420144958ace100a249c563080512462b084028487141c121406b892a01aa246c49300d51226248806a809b1234026447989120132000c479000111ee23d80008f8b00743ef47af800a1eba3dac4090f69132613084c88f6f06b43e24581857216021ecc4090f6d0c6616387868283007c0a04143803e050a18bc26107b109be12f8316844b097c18c422380420892110c021044508660108220828b096c137409d803a027201fc2050431008e011803e8083008c020409f804a027a013c0270289051e0138146863f099418f421b840a086a1eec26707b908b6103822c8453081c114422b840e08aa401c3d106520d323acc22706a5160613980990549122e245804c8a9b089c33b447188e20002280c20d0465138627784e089b3160426c44a38b021d62239c0c9000211cc25144c984860f64280856f0a9911f60b2824308fa1322400c30f05551ffe3ed842e8adb0c54188877a890b121402644ad87960d6a242c4850ada12b22a7c41b085d0ac611382b08917153c24547fd844e0aaa3fdc27305151fe61e5844087ff10bc1ff82868fef09cc15340678072019a3fac08f061e0ab23f9c41b08851fc639c84130ccd1fbe38d84150ccd1fb629f85708fd70d3c29f84b88a13142412147e985aa10623f3c419071e11ba3dfc0b70f6207e23d3c32906c61e9c3df83388fcb06bc0e381ef0fc71d443ec47e187fe0a2a3efc09501221d2a3d4c1bf0f511ef610687bc8fbb101c21987db8f3e0a2a3ebc39107161f5c39f47d9813210540d247d787661cc23c2c21f069d0fde1fb804c8a731e1429c47d5880a12861d9842c893f15ac24f448389061282243c48700991f4e10f87d186520d2a3e7c4e909a21eaa25fc04702dd11fe23f84be8a170134285856d09091f3609086468f971d340ab44bd8ad612f23e4c257068d1f1e1b983428f8b071c09d87ab0efe05523a6c74d09791f0e0de87c28a07140c12147c381fe07ca3e0c45f0e4d1efe29a84ba8f7b0ca419b47bb872a1ee616d84188f6f08341b5833e8f6b0cec200828c8a4b0af401a80b881b702fc07a80da8a0b149423bc24308ee14123d9c04702e1075609c81d503451ec63a6849e8f5f1e8c094815d06860d1412a801104311eb6113837706ad1eae209813b03451ea621081c7085a1d4c0f847a786c604ec0a847a582760da40a945198b021462033c12902b9015e03380568f4704a410b834486370c6c1554447839e07c2148c74f0ae1043e20d842c821b103c0e7829080b70434027810e80b3016c02c81f6888b111c1fc84448f43109c0da479f8aee14462b585108f3b103c0ec81a48f37089c15947998a02090a3cbc1d90d3d0c36186829688fb11f428447958ed215c23c9c12302c11e46096878f878e0d0a254c57509511e361d583f08f1704840cd81608f13071c0f74787844e0aba3c2c55b0af11e0e0cc812102c112ae24184aa8a6b15d429a44c384e60a320acc1990242056224bc4970ade130a354c6a9000d1e0610a83408a6f15ac29b466d8cda167400344b38a9e12ca3bfc74f09711df60ec8442899b13342c0849a8ef7013412184870ade14023bcc4e503e51dde18282968eeb0b343b9c303052d1dc63a981f88edf0b4c20c476d8ae6155a3aec7690aa915fe3ae857e89af120c26b476b88be1b423b4c5810afd1d9e045819c8a87150c2b585848ecb0de41aa476387a20fa23b0c0ff03f11d7e2c284d18ad6134228ec56b0a391d762c084e48abf100c217855f0b0215c23adc2f3085d1d662af84028eaf13d4247c04d08fa123a1e0c3c10a2b04b41a14481890214523aac1f30ea7139c2b9c5750ae514fe2c0853e8ea313943a7c58109991d362b584e88e97000402684710ade121a23ac00108e711d423947498ab614e2276c48309d9143e2ba850e8e8f000412184730ad2140a265c42108590fde242856d09950a4609d81ad03450a2614483f70521) (q (ReplayFast.packedGroup 6 0xa62446c19d025a18ba3e5c7cb03f1221e093819c90eb085c1024827837e221a3edc39508310eb6203807705e61f6c43142f185820aaa170c7d910ea1602060c88d0c520e5436d838b0e5e08341c08737057a209c39e872500ee0d7423584550d3a1d1407f840906521bdc36185c1111e1a0c0e58809084e162c2c184ed09c2143c29a81f5051a0a2419b818b03260b8417883ad036e03043bd488f837a1a0a446c8270e7a1c941ae846b08aa1a743a2888d0db60dfc1c487370e5e06cc07f818f06520f44332840b0276073c0fb834d0a0e13aa446c18f01fe06cc43c849f09d207dc445c1cf0cc922263e281a68ee3141c269427b852e005c10d4075805a01d405c427984f209ec3a34313854e0aa413d84750a060c4c23c4097812e024c3a5476d8ee210d23b1c62f0cf604b40ce83470af3005c33643ed8b9a19fc1f6855d8cd2152e235867887db19d41f686788a17043c3b683e887db221c0c781b306ba105c22a86850836142c33d83750cfa0f4420583ed09da111c32443ed8aba162c1f6843f04d2152a285c41b06ba101c1d9850b021e19bc2bc837f0a8a1d8c33e4887838618bc2f887b5025619b2442c7490af210b21f3c42d0eda0f9a441c40700ee0bcc43688628f331e641ab4881841a0dbc43fc33708020a1a43ec1b700d203260da81b7073a032443dc4a70a1121e60d9807701fe1492435c40704ea0bac435842e90ef0e243f448758a421352098c19d025a04c429648738bfe021c2b044c38572130a3b0c18f0ec121c60d881b30c951fee15c87fa9097144429b833f066e0464200819d00da0a32285c2bd006a101c1d9820d085a15dc2bc84fb0a2214dc2a28233046a20fc19f8861066e212c01081ff04d604742008287051a0bac285486f83b21eac3af880490db15dc288828890d715dc288828683931b44113870e81c3072407081f290d3021c2b24867865a1242432c2770921218e21081c10eb5038607081b681c7038c05a486186560cda0ebc09503ad217e281832d08e921760c381d103e1216e28184f30ef60c5410c47b5907a06722a5c30f064d0eee29a850f042604743da41bb83b206ea121c3bb0486152a42cc275050d215e2dc86bb0ef521560c6810303f114161e6844085ef141417b40e981d206da429c5fb10a3021c2ca484f85de0edc215484d8322017c1f7484b84b609841f3483f865a20fa1a1c377068521260d186870349211e0818478908b00b408e81569087055c088815490830e840b2483b90760d520ebc1d7034920c64108831076a13ba285c0710e8d0516285814481fb00c407e80b8907f046c19c483d810e19b241dc133023205421e7c47108ea121c1e78502907318ec096871c906f096c13083ec851713bc127c28b049e0a323d6c3770f5920d607d81c903e5039621380e501de02ca0eec18d020607da077c42701de0772072c0e501ce110a083c485020d20ce130825f087d076e21381db07a61102418c821067e0844277404b809618a44148626905f0f2c1aa44ad8e9e1da40d18441026612b2416c5ed105718242988087096704ac0ce44a5884e103c0e381f309ca1d3c26c87690f3a068c3d081b71012110c2208091012a05ec08982e50192050c25984a49053117c30f480983962012025c04b10121992413c4670e49209622a872490470b543094809809620243314821875a0cac19c481f879a0eb41f441dd83ba110a40ec73b08c61c8a40dc40d0e2d20663ae83e8902f072c3e14815803a006c05a4813812611d2408c3cb06a5203e0e881d308f120360a581f8901703fc2fd480980960f72403c3750685201621383c28fbf0e24163841887bb117c32d418386a60d5c0c183dc8f5b089c3d6879986a6060c013475787560f2c1f446c9884e072c0f8857f07851b16163861386fe10621e1c40b07a21102025c04b0786184a358c47909e60882353c13b06520d3a309c7410d3a11ac39243c380960f0c30944c7800a15aa245c04d0916131c2528165019206ea352c03506e2055a309c69b08ca1c8a21cc1b1017202cc01887c48787012c351417f84ee0a2a0b4c40f02720f4c0d1875f0881012e025864300961d0434081c70bce1c242e381690d4a180c09580ff00ee1f0c0ce84e509d213ac009874f093e151421c87d90f5614941d583c3078e1c5c39a86d90e761cb4113818f06da0fa41e5835b004e05fc0c0816a82d3170c0ce80df02d210e22e1c0870ad5012e02586830c8a170c38545f78e320b1439245d3874201342a883168b87071c2f485c70b86181407f80770f861394274874f093e1f643d585250ba5170e2fb85748097184c02585c30bef011404380de8b87117c2ca450186de1402025c6ad0d62113c22f85c70d4a002402585c30bf5012e0e385a70d4e1b7c2fb870d037a1f0c207842709ca1d3c26c87690f3a1aa40d187a108820244025813507421b0600084c702c91af626d84e68d731da422046a983b2103c0d8879d0d0e068a352c6a50ad61aa435ac5e90d63117c2ef4497892e0272354c6a90d061ab622f86788d531aa4302845f0bf51aa60e385c700ee03fc3e184e509d21d3c24f87d90f5614942e185d38e321cdc36d85d30e49170e03b80ff038e1f0c274849f0a4a13943a787d90f56117c22786d10e1e1c7c2e187268d4b1c2c384845f0e011a1e09c86868d47) (ReplayFast.packedGroup 6 0x104c29184d7034d01be3248231107a1d8c037867505560874343866f071e1924356868300b6166c3358671046e043433e82270cee0ae4207841b036202643fb81a90a46146c28e813909da15cc2c281dd109e11043f983cd0ad908de324840f0d5a1a0c20d806f0cea0aac343866f071e06c402d859b0cd619c4267874f09a215cc2728585109e077422087f307860f341e9867d0ada1532037c7630c920e3c190867703621ab4341806f0d0e19bc15582d104d219e4233867f031e1f64267874f0ae613943c081f7038603d42f8830501120c9c11b829c8643192420786ad0d06106c134838f05561a1c33782d10362089c33e82ad011e1fac41e4269861e0e3c15586870cde0b4432481b10d5a1a0c45c867d044e19dc20a82690d0a106c33c844308ce0c842c5867f052e13b40c78089088e070c2f848b98ec61924209838f03621ab4341841b088620462c587bb89ae1eaa155c64904d21a1420786ad0d06106c4088677071e1a1c33782c703620aac157830f011e110c3dd858a90231d8c324838f0132105403781b10d5a1a0c20d867908ce19fc3f5867d102206a41abc13306ad20463568683083601bc324867908ce19fc20a84d10b0a20423f5c13b0fd60f0a343c687031e20f245ac2c1013d22261d8811b0e8d1a1e34383711079206622087eb8ebe06a23e2c4130132087c3fb46878d0e20f23ddc4d703491a1e1c7803500de19240d885a50cf21154342840f0d0e055425c87a78e9e068a343c649081e1ab4341841b026604ec33e868707560ecc33d862f0e9304b44034687905e173640c84408b4b08c432443ed80e201e4238406f8c9201bc118c1cf0ec502be175877a80df08c433e837b0cfe063c356868306ea19ec1d9838f06fe19bc01a835d0c9206c402d859b0cd619c43a48155108621142e684e709d213ac28785350ae6127c2a283ef04da19e434383ed0cea0b343ba85f101fe070c2d280af00de11d21f6c6ad0d0619fc1d9838f006a19240d880a100b609f415e8881016e0ba407a83ec8b9b0e3c118867d06f619fc324818f03621ab42e686828eeb02243bb4749846219f41bd867f031e1ab4341838f0c9206c425e84e90b9908c6118883c898307340d884d70982054c0aa811d023606344444231871e19240d8818f06ba04ec118866f006a055425c874f021a1d8a2e6c82703e108c60c786490276104c1ae838f03621ab4341805b0b3619ac338822f071219ec1d983290f4e047408d8231039a173426981a70276104c0d8809101321f14238803109e2055410c87ea84630e2433d83290d5a1a0c1d9818f0c9204ec209835d071e06c402d87ab099e134c29a847f046117361c4867b06521ab434183b3031e192409d841306ba0e3c0d8805b08fe1d24118c5070a8a05541a783ef046219e22a3c3c307a220621c7c6490d5a1a0c2a3866f0eea18342a5866904d21a1420d81cf0b9a0d741c7838906fe19fc33d867d031e0f0c1e883b3103117362e685470f7219ba3bac5470cde1eec2e6459d8f2a0f0a2a3c5cd0b3a18341348546882f016c1ae841707020e2c33e867b06521ef419b87750ce9151e32486ad0d06016c342841b081e151c45c88bb021e15c42a587690cd2073c45a48bb8a8e106444bc6ad112e1a0a45cc6ad112a1a0a44bc3910716225c33f48b78716106245ac441083222ce1c083910cfa0f4433f48b187021062455c41f085d16762e686790b3a19dc16486490d5a1a0c235846708aa19a433f8685104e10dc33e88ad116219ea2cec149045e167414f8229115619f4457867b0a8e19e4458c41908d6115433486850c9206b435686830836016c1bd867f0766209c0c7842d0ea6111a457c3750f3122b61ba841886a30f441a848ab8ec61ab4341854b0cd2209c3248679086e119c33f4437835a10da336c7690a7e19f420586ad0d06106c1e8843f0cda20023e9c35d0d5a1a0c02d8381071619f43e9867a8f03016c08783ab07661e0433d41d383a2074c3bd48a5872a2292454c3af115116b60c585ad0ef622a620e842c914f0f4c1e6877a914b0b4420c48a383e61ec405b48a1912218321acc38106b1227e16387da913b0b1420c47ed821e14e43de43518786150c1a847d387661f4c3f6810e907b20f433f489b86f610623e8c35f08160f443e8480386be200a408c3c30882204433e4899810a21d23e9c40d07a21f4a44bc3b30cf52256413855c907b119c33c47758412225414c47638d0a09a622a8678847b043c0e7875484630874015835d04d208c4337838905aa19ec11e8209066d151e16c86788553151c154409f855e0aac079809e8af30f0c1fe834a8683201c2bc83408177108c05d44258a7e13da05dc4250ef5020e0418299002202ea336c67d06ba167410e822b06960e24194867a8af3006401f414d86c20ca428d851f0a6a13f4283833b046605341a74437831e073c3e7844680b7016c44b867508121d8a02dc8970cea101c3418775107a19b4340857908be118421b805a8cdb1dd4040866c8af31a043ba8579071619ec20488950ce915e62bc867b081219d444bc775112b022c3364579824e1dd42bc8344911b1eac3a8c75103ed016e02d804a8a8f14842a347758eea19d4204888d0cf5224e092819c91230484317488f8366063c35247758d02223433d84050d061dd433c487590ea))) (q (q (ReplayFast.packedGroup 6 0x15b2351c409110116760d6888c85ff101c17f4279880a1672100c20104f11a6637788568cef0524025406780ce1eba1e2c2b70f89057e1e2815e8cdb107c435466b880e213a319c1b310a90d060d8834085bf101416f43ff86c20ffa0d5c0a103550df6010863283530df40d445a3811221a2263c6f5098d163e12b85a2845b00a4116422b805208aa24ac7d909ae12521c6c4a30a650a4621081c705210da63d880b2868304ec1b481a6848f13a40fb422983661d82033c38d00cd060e1a98183048e0e941a04063805208a2020c063008205720d5c79303561dc41c58125033a10c600b834483571e4c33d830b075a163c02c86a303561ed421a41ab8702106433684310d32016421384290f0a1e542378571058a19ac3a786770452192c206809903b20d5c0d546a38d7219ec34c8793061619b421386a30c9620242c185730f2a19943dac45f0b351a8e185866d084e1ae433d86990f2606bc0ec83c30b0615cc3ca86a30d391e563c287d48f27159c0d785688cd7106c0d7864d0b2e194c1b583b3080a043c0f485770cbe144429b838108320ad4166866f07b20834155800b10d6218419b866b00e20cb417787468d3319840d786988cf711a4233859b0cf51e163568785038201623c2c5ef035e17ca3c1c36106521e122cfc19f069d163e2cf8599035e163a2ecc68d0bb206bc32a4781802e00fa3b8c695035e19723b1c5fd010e156a35cc697035e197a201c2a70a42100a341c27305e601dc3ee46778d2206bc32c466f8cae06bc34742a98826087c04c82a9069519ae21985770a2214dc43f42e785f60b9a1ffc4090f790c2e22a85f10bbd0bfe287857307fd001618582ff0009094e14c829704a6086a2f8c45508ae166e34981af0cb510d633281af0d3910c634481af0ca10f5e21a83f50861074620581d107ae11021d6c3ad0cfa177a193c41b07660c9a1d6c6830be20eb42cd845708c21d122cdc69f089e1a721d6c5f10d06227c452859b0cde1a4434782730cd606742b38059010e0eb42f9466f913e115c38d870d04e61f340ce8059075a156404386068be319bc33b86b90be211ac45287008be310a421d83df072a17c235cc66f085210ec33b83df072a17c4341889f04fa166c235870f04e61ae43acc5fb0e971ab42ca46b9875a0162356c087112519be34187db05aa19ba285c4050766142a134c40504d11a1e090819c8d0706bc3ed82d50cb519f616a87da8cef19f4317c6770c5d1a06392867f88ba1c8233ec3950cfa06bc3f4865a8cfb179433dc4670bbd19a620387fe84d30ecc13486688cef119c23586988ce30764402466f8d461c92336c69f035e199a335c1210c6119a620283b306520d7c19c459d8766106c2ce462f8d2611a439045f18be21062306c40710c51676215840b0b3917c616a846e8b4b01b40ce459d87a215c429f832906be0d322cdc55d08d61a3c2e782b90d2115762ef87010a970ae438743db8192043a148c1bf0f560a4421741e98836102c1e8810f0a1615c40f486b881e30bcc3fd406382b6018c0ae405781e2015a1c7c2590f910c863f0842a85bf10741d8842c85570a34200833684a30cac42f423785da22aa118c17702ea0d320f5c373078106a61ed875882c30f6c1aa415f83361eca037c68100b319241c78059035e157202dc7950881016635686830ec6106c21d806f0c1a192402c838107220e2c33e867f0cf6152c334846f104e073c2ce832080b31ab434181eb005601bc3068059104e08c4334405983d600ac037860d0d5a1a0c0af80590cd211a433f83b30c5e19ec0cc879280b3057c35686830ec6106c21d81eb071e192402d859b0cd619c40e7816109ca15c4223805903e610bc33c823701f6094417584670b5a19fa0b0c7630c92073c0af840f0d5a1a0c20d81eb005601bc306805b0cd619c43a787690fe611041cd8161030a111c2738573085e094416f84770a5206a4099815d00de22820d4c6490ec6103c1c781a901320254137416183d600ac037860d112205820afc6490ec6103c3568683083607ac015806f0c1a0e3c02d842d0ae21d3c155818502be04cc2a58669039e08f405281a885571ab4341805b0ec6106c216857d09da1924223855c84631e0c31741eb8d5a1a0c2a58669104e19e40f5867704620aac33a423183d619dc33c845504621a120f5c6490cf21ab4341854b0cd2209c0f5838f08aa1a140e787e303e115363a787d8882f0b0420c432786be151a0f5c6ad0d0622540f543218d5a1a0c02d846708aa19fc34283b3021d07ae19081ea855701bc306889f0cde1ab4341805b058a106445b845506ba0e0444b867b0d0a1fb433e42698a72043a0f5c38f04d20aac33b806f0c1a227c33782bd0c921ab4341854b0cd20c9c24e8583017207ac33c82c508321154342841b081e22cc220432780de183444f866f0a6a19e41628419112e105a155c2ab0ab90c86037860d00da22440ce42ab84d20e3c15c8649013201bc306862f0b4a04843da85f101fe228a134c67908aa08de33c86ad0d061a1411b882708d619a211bc6750cf208c433b82cd083201bc3068391072a19fc3e9866e84630b34037860d0d5a1a0c02d846b0832119c3348381112e19fc413866d0ae2043a0eec139026a1d2a037c06f0ab9069e20980990576087c0ee82a70802069c3b8834e83bb) (ReplayFast.packedGroup 6 0xfd61fa87e0895b01542ef43f78bf6202c05cc2f30ea900b601680b8832b0fdc0ca405580aa1246407819d0ab204ac32344038f9a21fc2ac431f842a0a6217ec391083109ee1e8853f0ed215e202ac0550135091610f83610652124420185410b3d015602a859481e712b444f82f1055e22dc079831f048a0bf413d82948d0f015420c8391000d19fe03f86868acb01542ba44dd8c86048426e819c895b0e5420c443d8aca10f443f44978ede1bd40ce434d84c2097c22240c3880a06b40c783b310ad026e04d8085112d026e349861f0cb6026c380872301860d34378871e869b1c94203834d05e60a4433c434d914a17ea061c0c30e461a4c30f865b035a073c04d863b0fa619fc0c7810d0e3e10641bf867900c6109c0de81f1095a1392086c1ad039e0432061c723053e10a4349861f0cb606b40e7809b01420d3438e84190d020d740c7863b0cf2109c0b487d3037a07c427284eb0e9e13643b48545034606940da81b7103e04d407781650186125a3e9c8530fa606721a6c7230d26187c32d81ad039e026c33f88ad0e3e04361a6810c8feb1fd422140258836073c148842f062e016a00cc025010a0a640ce8019040922863a78769034a1fd43f940d381a61e1a05dc6b90176110204ec27304ee027243ec08109650d361a687aa8a0f109c2d9875f08850d36268858509a6141c09d8367069a0f0a3f4c0690d8104360e783d1088a162c26b810c8dfb04ec2d942db823a21f2158c74f0562034e04781a48137229c452865b0c3e1a4c38085fb0e461fa404d840708121c9438e88b31141026e16d86d105921c3c30f865b035a073c38086af0dc6034c39281c305e61d542a786fd020203e42b8807b0e9e026a069c2b50cb6073c16d87e90e020b2438782730da2187c0d688b30e3e22bc22e871d0ffe083433c8427037a07c427284e709b2143c0db828d01a60a1a459c1ad0cfe21bc33c48ab86ee1e423aac40703861d542a7401d803a007c0d048a785a61c8a10dc0150435229603f8896914322bc38f4897833a22562ca812b0c75223631388818d3606b4331411f823e088204dc1a3034a026c0ee487d84260cea324c1cf039619223f8c7f10e11206e12980190531203e04085588107023c04182528f831c4c38a86c9831e1b220fcc85d0d6207cc3e081f889bb01fc301449389261372212c425046510f60928564869b0ff421e834c8fe3102439647ef83e207cc0c681048fa704ac2ca47c1831a203a358c0f9020211e212ec25d0d611e3e00e80210fee16aa3b7c0810ad51bf620d848483070dd40c146f5824a15aa074c0e910f91bc620c837b08dd0c36044830c881b1c3420686fe842f206c3a1412f842e04bc1a346ed8e8a103c33246e98e7e103438a46e5817a0a6400882528d1b1c9c206870e87931d1420687188247048c3c743bf87920efc26341cd839a062c0f8407d80fa15aa339c34707920efc26382f9052919563f8840b081e197a30cc7ef081e103432c45f78bd6176620785ca872b0e041ca822a80530df41194025804a00a415744f587f20fcc25044af873a1f4a1ebc73108aa1c721cec46b08ae1c9a1c7c38f0f821d121c7c44f1049090e1ce824286b31b5415d871280a70eac40381230c750016029800480af014c02b42f787720bda00bc295002e0a5a19cc2bd0da1099e1c0837f0c29099600a838f007d098e1b68338849717dc3a041e38e6a0e4439940538dea014c37241c587021dba0a3c4b1101d047e23d84f480ab049443f40538dea014c440868c80030004257811e80a7209c02986e90dea071430c838b028e019c12540538ce61084029805503ce078c32a86f10852071430c83df04c609941338405076610b42b8874f0ed21bd422686fd10121bb41c08359083204cc23782d90bb216ca1dbc3b707ad07160e286f481bb021c02280dc90b7063c0f846f9830a05c2126c24d0ef507160e286e58df2117c37241c58de22204346818f0caa06b4446885b0dda209c21b86fd038a224e3e781f091231d3c3d5488d91021a3432a81ad0de2063c3748827080a1bc41d988570dfa1154372488188d61b9243fc0810339169608c85a490d7101c10683b3050e1e7e3cf842a90d301fc0ce485b86ea216a0e2c26504ce0712431c13b03411bc637a86f108ce1b9242fc18d03e9051e131805504ce0d4c0a3485b84c6099c1a941c5838a11323f2c0ff0fc9215e22388558ea6043a427c2d5058a018a425c407080a1c0a424c0f501bd20f61b68405023a084c3f5438d881e0e32418c3fb034520be396873b07661d023ffc61f031e1c823fdc7fb0ffe1ca41b3872a8fff0d8c1b687328ff71884312835f0c451fb63f6836d06e21b4a3f6c72b06de1b5a3f5c3b3067d1fa616482db00c51f761f983f908591f4e34f84550d251f2633387c588aa196a3dec7430e46116439d45b383b216ca3ddc079077505fe038817e8f6b085c14d455184560aca026c04d0aa10c8628785730641130639881cf0cb912161798273056e19a2082c4850209001614b800504a5104e09d8413006a13043dd47af826620ba252c1af09491e560ff87948b5b064c2d6479584be216a1e7c261079d1e4e0d888488f0b10244254761881220c2148c1ad05210aa615d82a8855710241554321880e0c8235cc261114d077600f81dc812f007404b456d84be)) (q (ReplayFast.packedGroup 6 0x201a13ac1cb00b1051620d866b039e101c22381cd03e610bc454819301f602ba051c1cf0836101c03987cf10ba07cc31980fb014622442b8810f085e0bbc3bd839b10221102051c40705d609d421785710e9e218c05380a30cd100c601880350289090e419875d106d051e33c805881930324314873d0e6e043433240c98836032430586250c46073c1e185830ae614c441640c9880e01cc0a386ef0d761ccc33081cf0276032419780590b660a4426782ef05d6136c2b98827083606d4121810e819301cc0e787330b8e091409d86bb0dde16e420d84070e560ca402c85b30522166c267874f05de0bac26d886509ca209c20d810f01c203222e3c13b039e1bbc2dc840700e6016428385b305221d3c17984e5104e0e5e42e81f301ce1fba15bc1cf0f9d051e20d8073056e197c1cb85e3028e121439485698c7e04b4439819c890b209c0614397831e106c41380c3088e1ca427385730c7e14c409688690bfd0ade41386c900b1091607f80b8828f070c11481418ea614c2098c147028101ce039854103ce04c4039419f880e0ecc106842d0aee144429b82aa829f079c098c1b3035e1dba039c00d0262067c0398497029d002e1b583b3041a14c417981c30aee18d42888537066e1004196800a83db042403f80bc829f079c4464073801a04c40cf82d9116200340988649033e0b6422f84670fc2225c42f887f104610641cb835d03da06b40a78649001a04c40cf81ed035a18442c8820d08360ecc2048827021e18d42bb85110a6e0cdc200832d10d22294179800b851e002c039800083db106c1d985970ca61934305818f0b9a18b41e981ed025615a20f6c18f041a106c1d98409104e21a40878635114a15f42bb811b023a0bcc27685110a6e07d419b86b1080211d4039828e833f10ec13e85c70bce19ec1c083ad0bca10642ea845f056a213c2f48183080e209c2f0820d07660dac08787850aed04c6098819f092e067c0988649001a119c16c82450c7a1f6c36a86d7048a003416c81ed08be1f6c36d4245801a1a1c30a82450eb6106c242852c848b003416c88b708ce2144330800d08ce091422f873c848b1cac20482b704e6106c12241ed883607b2343c22f0456003416c814908be1a1c39b841b0fca15c43b4880108851a1e00682d90d0e2146006845f10a2106c2b24851801a0b6445b845f0aca07b61e185830ae6101c0f685310a8d185623382d90e26117c45b8719080e21420cfc1310c9200342e585e30bce067c33d85e508be22dc2f485e1080e07b20cfc3ad0baa19ec2f28365056a0b142ee821f033e109c02c419f87860d442c4819f0a421fda098c64903ce171c446800d05b22214098839708ce217c22f841910fe0e2420381ed112d0e5e32881ad0c2904c600682d9110a08bc22f839708ce21fc42f841b0786160c2b98531114a01fc09848a58bde06b42f648978cba06b431048858cbe06b4311487f8c5206b4332485f8cc206b431245c78b8e172a428c7190e2207b438a481988c61cea407c2ef0ad90e5e20c8467072d1f9620d85310bfe053c43447e185b222b23d7c82308be1b6a3adc45f0e6d1bd6321867f825615aa133c62704ce0b6420c463d85b222da242c06d00fe12142ff4635880e08341d988850fd512160e184848c1317d433f86348b630ee42b6459d8202217a0f6c35f076607b22a3c5fd0cfe18f2298c40703861d6a0f6c41b03d207b42a343f785d610ba1c1c3d106be142a0bec6f50c4d053e0928609025614c202bc20d0e390036391843b03ce09f402b861f0c7601542ef874b0fa606ac32483f7001a1c9206ec103090d015e02b872281531d3c3b485b30f5e110202bc0a90232067402b87250876079c32d868100aa177c02c8851036605242fd880b029e06f43e187e50b3a1394274870f0e3e1d3c24f879d10f2023c18c86d080af18ec21d81e70152046432d868100aa177c0d985af0b621b8c203841b07ee033c4298595008a01640df859b0a9e10b417483ab01ba037c0b7817102fa015a054c43b03ce09f4054872500b206fc02a85df03661a041fb80cf0836101c35785af0dc618ec32d859b0a9e10b417782eb0f1a06fc0d981490d5e16bc37181f1106a217431987ff0ef60ec438e83830781166e0d985710b361d3c09a85b28f1b13943a784d90cf303a43ce459b837e106c0d985710afa1d3c26c876909da1e740ea81d70f4206dc3f984410c6601a4245c3a105ca122a0aec19d02ba181201fc015007d14ae2e18602896b0b1c3f3417782ea05dc40c402d80f200b2256c41b09ca139c3b48573088210ac1e5878c82bb021c2ba40a980aa12b4391880f0d02166c00680a8811b09bc29584b4801b196c067863b024214b433c842708ba0234390800d102e13943a7876903460f0c099871f07020572340c1cf0cb502a632d863b0c3e01dc07f80a9029f11743ff40a9885207dc274849f0a4a02a43f086808153157436884e509d212f43dd808f0152053c09d83190e3d1eee3a781a4897712e425d874f0f761e4a1b4c36903ed203e3e9863a8eff01e403880ab014607740d0877f029d1f86086871f0d5e1b8c0fb84e509ce13a43a784bd0d4a1b44455871d06da1eec0ab80310f251dbe0d5860a848f127c123459f810e001a296c19d024b0494090852c87eb143c1fa4579825a19022a0c1af0cc5) (ReplayFast.packedGroup 6 0x7c427284e70e9e13642b985310cd6043c2a7806f05d6198c07481a4833f037c0aec0450ad502be2038633015e153a0adc1bf0d91007620382ef077210aa005c3d10a16063c0554007801a119c006845f000e00740058073001a09f421d815b039e060c39b82450ad1056e0c1865e800f09f421d800d000e002c00e863d0306178a00ec00d08ce003422f801c80cf06e4404401d800e002c1c5800d113a0034003800b00ce01cc0ad815d03aa002c006801d10ee1b5a00ec00b001a067c00e88770db5007604c82b904e601cc203841b104e0f0c2c585830b1213b426b85730a4207cc0e6801d0cd6153c4548581054e040c175879483ab073c0cfc8770ca1056e31e88770ba9019e003800b001a019c16288b680cf056c050822f0016001c039815d0c92010409981770e7a16e435d8661104e0172020c38b024e019c020417786ca087c0d38351083619920aec7190b561c5437086ab0cb2106c0e788270786162c2c184ed0ae605120adc00700160e2c006889d000e002c1c58073001a057410f863d0bd217942e5841b104e049c1b281cf06a209ec09984e502b60614223415d8c7a1772005c00d08be002a0a8c0ff00ee0da2098c1cf083601cc05284e509ce1d3c3b4857305fe068422082df05de0542052c1cf0836111c0f9817703d9002e052800a82230af4106836b05560cdc038807904a1037607d80dc80030af410683d9046a0cdc155802f065a01c400040ab86be0f441d9841b021e09a41c183e70ae2064c0c5825b0a7e1da44018441003e04440e781308017001c039800b01561cf402c81cb048a18042cf852c8157002c003807300b2072c055872f048a1d8c29640ab80b2072c213800700e6003420480e701561cdc1c088b10cca213c12581d50fb102ae20480590396109c0038073001a209c12282750ae215f42bb876909da13ec22081f103e60f8c1f280ab0cfa17d435684e281570af4106819f015608d2073c059084e20242c5858309da15cc40b82750c8a04840ae400b800e0524039800d00b2109c0e5800b0e7a16e437785e5104e0b6445887330c82048443486010c1a0bcc2b8857d0eaa1da4276810101f207440ca81f08017001c00682ad0016178439482d91161002e15681cb084e001c0a48073001a102414782d90fb622c436a87370dd616d435b88270766043c00580e6851f10240e58427000e0524039800d0bd216342e885d7051e178c41380e71046002c2ea42ad800e003440485830ae60b8c33e82ac85c71cbc2f0860d0a8d0ab640485830ae6109c0038409051e0ab436d860d0c110ab621388090b0615cc204828f0a6a0ffc1d98564851f17a413ac8270941099e26b87d8800f003422f8006849b17942e5810d0bc507b6081819483bb13941cb41d589a216143fc835280bb073c20d840700e60f14291851b0a3a13b42b9858503e207cc087854f0fe611040e8805d0736203a0dcc75f0f3905fe07d877a82f311d423984c5037205e4420415182f61322003c00d08ce001a064c3ab021d029e0a580a6815b109435340a7806a139427b85710c6620d442e82350a9e0b7c12640a588ce0032025c831069d003e07d8846800f09f400680c9000e003c21d81830e5d003e00380730c52003c13a86650e7a063c02581f709ca1d3c3b48059084e1e7422187d9011e0c3c12582ad0e31012e003873d0c520db42048073001e09d433280a1031e1bdc36185c104fa03d407d8103014e133c26984d509a2143c29a847f0b0a2114052811b00b2012c21381db05d2121c1f6847104ee2194199828e814b0db40c78845020603ec204877f02ae054405280ad02720774243827702fe12341718760814f0db437b86c300b21e7435480a709762112007c007001e17a2082c8070eae0d52007c00d05b2001c39e86f70d86170431480c90fc2208c3d7872f0fda222c332805901de06f430281ed10d2003c2ba40ef884e063c03981f109ca139c275874f09b21da429a8545103e16cc0ea879d036a06dc2208443026a03bc1728069020a0ed423e410587b20fbc08e826d04d60f3a003c0c9020a189400385c7080e0d240398661039e0914133832f075615e4403432f839e1bbc2dc841b085a166c02c426780e6073c12286bb0dde16e420d84070e56051c1dc83b100b2166c0a5842f09ca0bac42e8633106a1a620a3c1cf0836101c039842d047a215c2b8857701f6040c0c3874f0ed214dc24787930882154c109811d062e0e7c19e40078c4a179400682d90d76106c203834900e61f8420c88230e560d7436b820d104e01640e58661028e0ee41d8814b0ae214c430081ed10d2003c003414b88361d3c26c876903aa06dc22087f305ca13220a3c41b085a1ea42b885770e9e14dc2d9814b067d0416082814704ea01cc122882c848706d40898142828f106c0c7814704b6098441982430b0e0d741b685450dce0fac31b83ab0a29060e4568877109e060a082c41b020a185c2eb818f04860d741b887b90d950416064814704ce1722073c41b0ae215f43b484ed08821fcc0f881f307a6039c0c9810484cf003420d82670fc218843088591080e20ac00585ec828f032413a85c7031e106c203807303e2139427384e90e9e13643b48573097a1104298866b021e10bc1e583ab07660f84175832f0cba1acc0a345c7837e0162197c3751076)))) (q (q (q (ReplayFast.packedGroup 6 0x21423380110c4a00f645b803680230b4c00888b70b262262008c01105a6021401bc297006e0c8c05e4037807a00dc12940118022021416981010c450046042882705a602ac14b82990022156a00cc0b901a60b4c21d81e7029201ec05d809b0032186205dc2d3010a119c22f86650e7a043439b87e1020101ee0a480b901a60b4c21d81e7085201ec04d80838de2195203dc0b901a610a4169843b03ce119c05d808300f616dc44c408388ce0b4c04280830e66040641182970532094c008c32300210346202840f03e2215c27283b90762052a041c0850c92209c169818f01a2103c0d680c3088e1ca427288230e9e020c0d240d188360b4c32e865f080a0ecc411842d0afa13b40fa80f50dc9004600880bc817702e4069882705a6192405d80d10b762262068c4370b32226205dc41b029203e437785b910be198439582b70276101403781f30b660a4405d84cf01a2136c0db40f9886e063c193865c81a7003405c80d3087a186a069c43b03ce195c207805501a6117c38540d38cae10ec0f3840f00aa034c38284670fc21c1c242870281a7195c21d81e7081e015408680c588ce1c1a05cc00d0bb6179c35a80c50172172406982fd0bc9034e41385c91162178c05588b70bc102e605c86b4818b0b342ef40b9904e177c2e582cd0172178c23388ad0bca030c2f040b9887617dc1a48467049902ae202840b01550086202836306520cec29c842e801b0034207802080c3000440c400d800e000439d800d00c2118c3a0408d8882110c18b824107420e7c13787a104e6124a034c74f09b21da42d987a1088205ec1d08069062e12dc2a9406180de001c3318061011a001c2f385bd0de602e430186430cfe21a205cc1bf083601cc00080b90a6203e408085710afa1d3c26c876909da16cc3d08441088e05d42e9408d80de06fc00386630de616f42f3807300c2023405d84dd0c4d02ee09d87ab03da1d3c0ee408d8836001c37985bd000201cc0e180b90a6203e408085710afa1d3c3b484ed03a2111c3d5819480fb0ee419b40618372073c010c001087617dc33186550c321984164889a8003034c08a800100cd003e007874f09b212c4034400180420d24000829f022a198c20781cf00c206bc069806f084e1f0c0de84e50e9e13643b481d7036e076c22180c5011a01a2010c11501a60084033c1350c05008608a87350cc6073c03081af00de20242bf87c280030454331840f039e01840d780d30c4e1afc2de807d04fa1c5c15c809900ce0d24037879d05c2133c26984d50e9e134418883150a1e14d427e852109ca16143fb81130c86076c09180bb00421fc439683b504d60dac0004067822a198c0308717013206bc39a806700dd04d62e1817d0339045603e8007081e0f72069c0d3001a0446207865a81a701f4069840f08be198a069c0610366063c03e8429014209f40038663039e043439a81150e2e034c301830900de19dc21380f503ee1394274874f0ed2127c25e85b3088204cc08840d3800e043439a81cf00c206cc0c780ff03ee1394274874f093e21e436c82c301a504560038663039e01840d9818f00fa10a4050827d057202640a88603061201bc33b879d01ea1d42088c3cb02221b6429285a50d490446113835a821310c412a40ef87660af443582ef022101f61ef8115081e10ec0f386550c32198c03e860b07022274237407d83ce01841ef8115081e198c0c0843b0caa19940c7864900de06fc31681f109ce15cc3ee84f507561d2432e406180fa018420783dd0cc501f6030840f0cc601f4030840f07f60fe41f983df0876079c33286550c3201ec362865d0ca20ecc1b5820d066e14dc2bb827480fb1764030407b8fc211ba030c06107be0454003800d0bce180c08483090c8601f40cf4069884e090c2d9406180c2001c12d406180de06f421380070cc61afc2de864900e6063c0b481f109ca1d3c26c87690b661e740da81b7088204d403483a100c201ec3604061800e01bc21383df0c9206f4039818f03e2139426c81b502c60454030836d01dd0186067872d0c8604b41e3834702de05b4030858e81df19240378427037a01cc0c781f109ca1da4221830f0882001c33184d9036a0e840db874f0f3a01a42d9813509ce043439a81690de61afc2de85e7001a03bc36c82d70496059438b84c505420eec23a425d8e9e04e40d1425b8c4e125c2f3412386f2048a128c1b104a1006e12d801a83db103c0f6410d88160432088c409022102ee1a680ba84a30dbc209424b881e0ac2018c4150929006e00d803084371a04393416983be05a20f6c1d90a0d03ce16080f283ab080c1284129825210c20e6c40905b5064e20287ea830321c43b74021804209720a2c4110f05050e12b821a804f06040134115800e1d0404ec007013a1cea089c103032607da04ec073013a192412280e90292001c35f85bd0de601bc0df8663094a03ec08181430e9e136408a85b302261e820a1c4e50ae2051208ac41b0e9e13643b4879d036e1e843f9844103b60244245409d81d2001c0dc809d09ba179a04ec41b080e0524003807303860bcc29887550ae2040407c874f0ed220cc1e1844107a616f423c84990962198c037879d0b6602740a181150abd06e60e780070cc503a60038741000e1cec0038627031e192441380070de61afc20d840700e6) (ReplayFast.packedGroup 6 0x106c00c837508ce020c330808509ca205c0694085881e02a2041c14f031e07c427484eb097a151401580830ca100ae0c78375006a0dc4042888e8033053c0df81cb059a10ec115865508ce00ac32f8733031e111c272874f0f3a1f6404782af003100ae0a781bf02b608ac0a786610dae04ec1a081ed00561f02042c155023204cc0824083881e004203ac89101fe1de2015c30f05e1003e00787010222001a007c005001a01bc0e581bf0056053c020861b0cae003c062404188ce00f2015c46703ce06ac1c580a1087600f436686570e0e010420781330306227438281770dfd003e0c7840f086e00443824005801e0034050800500560b0445a822b00ea22c43144075801a0284007802b000a22d4115866503ce10d421d86ed05821bc400681cf0582119c3ba873d0c0a063c07f81f709ca01bc019c7690e9e109c3fa879c8057001436d872f001e00340f38719005618a433284350c921c94166846711621cf439b821f0fa2099c2a4402b800a003400786650e4a1b6c38c8099039e00d40d982bb059a119c39e818f004203d407f860501120c1404d4021848e02da002c00f001a028400280210056188420b8395116900ae007802108761974260871d081e00340d982c10eea119c2fe872b038602ec1144021801a003c01086210e3a1c4420d843b03ce0b3423388b10e561ca432e84c10ee20f0c133858a8043209c38e86d3001a00d40d98711057610ec16680210bfa0224182829d0286197426080991092228a010c1b301fe19742608099114500164138004802f0a5400b8204800b003c00680a10876079c0028021058222d411586f1014222d411582c1080a119c45880330c150086002800f001a10ec0f3802100ea187c01582b50de20d62015c1e7087600ac1ef846e80eb01d40f381ab059a101423388b10e66197c1d9823d01fe1dd42ff4075859a10143058467006706bc2d4823d01fe00be3ba85ec8043003401086d10156003403d861f005700343ac81e7035603fc39083910e1e196c0e78099114618ec015878a804302ac01084670dad0086055802101fe0b3423380d2804302ac0f380750356119c1948361010610ec30c8405012e1c5433086bb0b7200bc01982bb0132087c0e7823d034e07cc1dc83b1027a04fc010407586520d84041843b0c3210142c886110c3a182c15d8099043e06bc0e7823d034e228c0f983b9076204f409f802f00660086272851906250016002865101861b5c23386d0800b00840068149001e028403a82c1116a08ac04280ad01721c841bd85fb0c760224002829910360ef40b08143004e05ba05cc1b301fe02f432d40858582119c04280b901a71dd43004085836603fc0428661017b073c20781f30177228427240758292018c03a80ad0e3e1c841bd8798815b030c32d407580ea0b3423380ad0173030c3ba85ee815b00d40d98601012e022418280f501370a740a180de80eb00d40d980ff010a025c233807b0d5e1c3c2d7865b01321b8c03a40978cc21c540e780990576228a042c405076621541144021801a06cc202841b001e02841a4840b045622d401086a10b42194436781cf0132218c267874f09a215cc2728585085a0b7c319885d0b621fca010c00d006a106c1b183290816101404180850042026c31c86590bf2025c12881190afa10b42b1806f0756011437c87b681370d042f780890cb60b343bb4097806a06cc32c81cf0f4a224425c4085806a0d8c0ff81fd0d56193415d80ac8107098412f86e10552194a010c0210816106c04283410b2e020a042c0ff081606cc32c81cf027607cc3d384e4804303fc01a81b3010a194c326859700421962042c1cf0f4a1d340f9407581fe06cc202841b11461efc05b818d093a15cc03a842c8107087c15d811b023a06cc20280ff010610b416f8237066a0ee42818201029a11d404982a6810715c42be853f09da20340a2407b85761c3a03ac2df046e0ee40e94021843e0aec01a8363065206cc07f87cb030e063401082ed05ea01ec24d84b900ea02dc0a98137012d01ee205853f0ed20d2c1ea856d03a61fca010c0ff057600d40d98405083600842a7820f0ae215f429f84ed090605140fc80b7026e204a007c00f0222003c02ac0070e0101362d1819c806f1c040008720801f119c01b800f08160094162841911621c1400081e2801f052400681e7000e169c36f870b0e061c1c20d84050766195c33781cf104e01bc073827510ae08f42b8818b001d00de0068467006e00f60008007081e198201bc70b0e06186c3838405076606cc0c786570f5219d2012c43b081a00043744019831e1c4c32c80118836073c1ba844709ca1d3c3b4844107960d5409981a2801b003421d81e7017200443848663010a103c02a82cf00321dcc3a040198172003400887090876079c331840f00aa0b3c04285bf003221d421d81e700aa0b3c04280370c4d006605c800d00221c2421d81e70cc6103c02a82cf0b7e006444c872c803300440f38881017200343848085104e10ec331840f00aa0b3c06184050836103c0e786f30b7a0a5c3bb82e905f20c04301842f098e15c42be839909b213b4037885d0b3a0094070804c802302e421d81e701a60064008803d00aa103c32a81c50c1500f6169808508be00f4314401185a610ec0f384290022020c02a401185a6)) (q (ReplayFast.packedGroup 6 0x1afc00584e509ce1da42b988670fe6007408782df0622140c01782130662219423a400b8876001c10b80730e2e09cc006841b0de616f435f863310ba20d4008832900160bac177800f0ef5004621d8007042e01cc203800108361bcc2de86bf001a18cc42e8835091e14bc2a98011003a0b7c05740118ae21da4046400f85be0f5402d400b880e157a003c005000e227c005800505a21f6c003400b80aa001c33e8004800f002c30f800d0016001c0078005002a117405088b5044e00443904015800e1174002800f05a2001c186800d0016202c21d814f0e1e086c3ff865b0fc607da008c71f021a196a007c00b0042001a005c45f000f0014003843b03ce12d40058005000e0034050846700321c2c008800e8017002c002800708760132008c2270105002e4138005000e0b1c309800d000a119c00380110fbe005416387fb006e002c399866101a6073c03a4011808200142338007058e186c38380110c261c12008c18f070621dc38140078876001400382d1003e0014411800d014200140a78467000e0b4413e822d007a00441c48215047e08ec032831f0116008a01ec827001d00463fd800f002200de310862301561892008c43b0c320034005806f0c921c5435d86ef0cc21cac05687d8801f00dc39e400b801603e432f80c30e51001e01e80550876186400386570c3600340a78467001e063c086870500ba209c008405d800e186c0c7884b0e060ecc3d4806e80ab10ec02a404d83ce12d201ec43b0e160f2400340378c521cdc0868664801710ec32a81cf0982199432f84050015007e0f387e6802b001400680a103660eb441186210c5216a431286230ff610140f44005803e1c8c00f800508c61cec0008709002a0afc18180258b7e005a00ac01f0e460014012830300de072c00f8717001a150433187d90e9e13943e1860301121dd4192856b0536005406f4025800a007c0308708803f00dc00f80050876117c0798005003e1924006806f08be079c0d5870f0cb6153427287c30eb1008622e8024803f008400f8005006e0034050845f116a08ac1ba87910c7500de002845d000a117c012c03d0e01007e00f88290009007e002845d001a00843248005009a01bc3f680370da21c84160830d0366063c01a880b03ee13a425e8155003e1c7435785fb037a009432d404d88be0012012c1b3084e05a40c78035088e139427484eb0e9e136425e85450f3a1e840db88451086207c3f44021800a0034010845f010900863248005001a1dac22e845f0c3e117c03d8025036600d43f68021009a04643ff815709721c3c2a6865a809b09f40264021806a06cc40587ff0042196c04c870e804b117c01240558d1a0152012c45d004a0152007c025000e1c1a002c0050c86029c02e8663081e073c00681af0e82003c413841b013a1c2405b84e50e9e1da43f98441061e0f2c0d281a3011e04cc3b28550813b1d0404e8387078102de00681f30e4603fc05c40a7801e001433186270c8602dc384805d001a073c0d7806f014e13943e187230173180c15f8774816f103c0068741104e1bcc2de86bf014602740f58734814f001433181cf0e82103c02e800d035e228415f872280bb001433181cf001a06bc3a0800f104e1b6438b8723014e017438486430a9a13940f980f501fe180c1828089033d017600687410d7e073c41381af024e103c2de8407013a017439a854d0f8e15c406440a7801a1d0433181cf104e06bc04c82bb081e189c01a834111461cd407f86030c8604b40f580e90099025e045856a80d30f0c0e88194805b0af4292802d00e211ea007c0050e46001439687410de61afc006806f0396003c0348709014e198c20780ad0fb21c5c15f8033012d02b60df81cb080a106c267874f09a2136c2b984e50b0a06dc16f810f0a9e205c3f982e505ed029e002809b8a820032034c149000a1d040df81cb080a106c36c86f30b7a1afc0068001057a0834441866d0cc606bc20780a7015203ec081809b10ae111c1dc83b109ca1dec3b481d100d1026e2078001037e072c20d809b00d215c400e82df032a11dc0ba852904de07b2054c1bf0396101420d823d03e60ee43c640a7881e06bc15e81bf041a19b444180010396026402e802f106a04c204dc00108360ca41b0819503a2150c118402f84e6101420d84e509ce13643b4850f10ce1fcc22084c3062a01c403c8178801f01bc0e580050e5a1d0436c86f30b7a1afc00686270366198c207800f0e1200bc15f88a1012f1dd427288170c0500be00286d900de189c00686630366190c01a871705760264266856b00da12ca007c1bf0186103c1b781b30396101415e820d0146051c33683b90762029a002c00f0e4a003c0028097003200bc3854097801e006438582cd000a003421d862903661bb433281cf01361dd403786050066025a04dc6650c521b6c0318719068222bc39b40198002119c39e400f800a003c00c809b07161e8c2ca409f8116165204dc019001e001400680a10876079c04288b5045611bc0f5863a80f701ec368408580c6187c45786d10e1e196c1a0871e81070b3404f4019801e001400c802f859a22da00cc00f000a0034037814f03960b3420d80190c16119c31280830c460dd404284e5005d025e27287c28107072c1e1858b09da00be40b802e8033053c0df81cb059a) (ReplayFast.packedGroup 6 0x2029c053000102163cd800081071b14000407b915a000203ac799000101ce1a1800080d30c640004065844e0002030c375000101761bc800080b70ddc000405786b6000202ac355000101361b98000801f15ec29d800e8097077c12e4041884e1df201fc09501ee02ca01bc109033900060008561011600dc0ce40018e0a1cd438f845508d6119c39c869700021cca019c537006500de31f812b0ac100ce20283b306d60cda017c2a50546024c08f402d83b200ca015c2f3085615ec03b84810511008e00c85cf035621c4307401f832206243bd4019803218c40ce812b0acd00660408566802b001438685eb001b001400a800d0d0a06fc1c78742802b0054227802f002b00544128740802b209c006400f88560ff4131400d802a00640028727003200143a1838f00320014006871b0cce006400f800500821a12006c29f0032001401f873f0e861b1c37d85c5003e199c1c78407006e00ac315885b09ca139c274874f0a7e15cc24f84bd001e22a400684ef0a1213c401686dd0432012c3d6873109ea0db43ea83fd0045012e33387390caa0d9c09d804a805b063c00286c70df617141b88035108600b40aa402b858a1f6c44e88b711621b743eb873107fe1ce2011c019000a1cfc36386fb0b8a007c42d83b3006e139c015883f066e07342b98091042222a4011402d82720374016403f800a00643a180050032119c393403d83aa140c04984f304421fda01bc01f0a7a14dc2768577007900ae3dd84e4803300dc2f88037003e006407f8077009a00fc2a5802a807f00dc02a804d000a006407f872100ae00fc3ff82c70fbe106422783d70182102417983b30ed900ae0158024807f1b4430f803f0e41015e01b889f009a0ce401b801900ee03fc00f844f00561c9202ac453006d013622a8036808f01dc20380f0807f03fc00f818f007d00ae17981f300560fd4273403780320054023873b005e00da023c4590e4500de07f801f0cc61bcc35f874105e607cc01584e509ce0fe420e841f08421d3c2548573034a00dc0078095012221ec066403f83de1ec443c402b828207ca00cc01901420c2c00c81b300cd0066015844f0c8619fc00c402b8056209401f402b805600fc023865b000a007c02c8041882a101c020402b809a00fc023870f08a6196c0a48407003e1abc37187210ffe01540f8834909ca139c27484eb0e9e15cc25e84fb0a8a22a4007800d0a0613cc1118057057a00aa02bc6d103920b1c1bf82af011e0d5c0d0402b806a0dc40158057046501560a487ff11261c7a020c4210081013602680470bf5010615c8273053e02640d282e10062133c26a825f0406136c2878521036a06dc3c78040809b0044023c455007f00fc3a0404185ca03b41d18117044a149c1f6828a807f101c01f8273003e1bcc35f85bd0cc601bc21087d90062133c3a784db0ae613940da800d085e07cc0f8883502e60e8c17781030ef500f60f981f101f600f201fc741003e01bc2108407000a1bcc35f85bd0c061c5c39187bd063a11643218041008e13640db81b5017e058c01f844b05ce131c02684e70ae610b41d583a8809b058c32181f1030a063c313812102ba05aa01fc06f003e108437986bf0b7a00143de804709b206dc05f84070c061c8c22c864300821c5c18e844d05ce00fc2634047880e007c272857103e220d401e403f8c86180c2df8421080e0e941d3803f085a20bc096816f068e0114102403f803e15f4276803f03e101062108307008e010421683ab105e04b43d984bf030a058c0f886bd036901062b8857d09b213b40db80db03e500fe0c284210ae213640da81630c8619fc0b6403d801e00342d6403781fe01dc06a402f88a21c8a012c005071d008e006874680430efc321401f80de071c00f80050ccd007e03781c70f8a198a00cc52b033900560d7814f0cc500463a5861e801b101c006400f85de0eda006c41f07ed001e00381d50676222419b400b84ae00fa003c2eb10b10016003800b001a00141818722800b001c391800d000a001c1658024801b002c003870900022072005c0070e46002c00380050596003410a8643025a19ca006c0070e821cb4202800500160b2c20d800d001e190c33181cf002a189c3ba860301fe070c11e81f3075620bc27282710726066c3b483f10796004200ac0070cc6103c0e7800f000a002c165827d0e821bcc35f800d00de02b43ec81a50f561c5c04787870e69004621d8441088a102c10b830f0ffa1cd2007c0070135002e003870900160014000873b070a0f04321400b800e1c8c003870900021cec00282710e5a1d04006800b0586192433181af048a180c00786270c860484037815f00221cd411381a90636131a008c1bf000e189c000873b0c86066c0028393001a06bc122840f080e106c37986bf0652004427284e7095a1d3c26c857310ca0bac17781d707b500460df800d035e106c00386f30b7a111c0f98835020601a40ca858b02e613840da400f801a001c33181af048a103c203800108361bcc2de86bf00de06fc2cd80a3003a153c16f80d105d6061c0c6817f0151002e00387410876001c10b8073001a198c0e787170132000437985bd0016052403781bf0f3a0b843a7831509ca0292005c0070cc6073c313806f037e10ec003821700e60034122871704e6101c20d86f30b7a))) (q (q (ReplayFast.packedGroup 6 0x222017c5350a1e10142008277039a01f200ec047016a00bc14d801d0165030612c80488007003400180808177000439640b5808e00bc14b40b3828601ca047c2930f010216187808f010902c615e803501c61492024c0cf0091006606c801880f701ec00c400980120062022c0450031014e21d81e48047014c011402d881e00b204fc40f016500ae203802a806710240194095882a0312046c2b90d0501fe092807e8117000437a4079800201e2044c0010bcd0206000870880ff039c069407981d615aa039c0df003101a6110832d01690186000869a80bf000402ac0050d35011e0448018806f0004313402f80f20062012c0370031008e00087428037070426540198002180a00ac09f0a5d000e04a808b01820672000c02500de000c0008005002a1c340458558802b0004002827d09220052000c0590c9600bc02c869d0032000c000801b01de022c2b3401b8c1a01fc2f9400180b2008c066869f081e00bc34e841b0176017c06585710aee1d3c3b484fb0f3a1f640eb81a30882076c402808f0d2204cc1e58069008e015434480f100020324347860f002f083404040038006067406080590acd000e02f8059019600bc00280030e8a01cc31587c9084206fc0c7801b0162139c2b987d501920234030801681e31a7c016864a81df005434740b1835a1e22001c003016103b609780b081d721f405840e982b202c2022c0450161039e0cc80b081c305bc05840dd82da02c206dc17101610356436843281a705ac05840d188461412066c1c70f2d02d61f684f08133026415c80b481971cfc002862e81931cc40028694818b09cc04c87d90572193a00bc0170831030e1e080b0818304ac05840bd832e02c205dc0190b9d02e60ec87a0811b018403a4033841a106c1d9886b085610040198576810300d41b582bd0a02023411a402d810200b205bc26d07dd01f603e8006816710fc22081e104dd02c6321802500b2191c0028630815f05f404b819c807b01ac39d4003807a17ac00a80ff0c0e01e4001403d90fa1562001c03d00050156030805480e701cc38687cd0ece1562039c743080617ac00684ae80c701cc1328346803706fc0e381ad0f9e216a00bc01b008e018a003c017000d02b600b87468157005c07740a9802e041a052c0170ef5028e00b84768143005c277409f802e123a04dc0170871024e00b86a8810f13f426f407f810e159c03f800d010e15ba003c405000d012e207804a8083103c020400985f60022041c2f90011020615f800880f70c1c0044079860a0022035c46d0011017e233800880b311ac004405388b60022023c2c5001100f61668008806f042c004402f88be0022012c4550011007e2328008803b0b2c0044017802e002200dc2d50011005e379845508d61bec002868a80131c8c00485df112a067404085948013002438e801700c2027c03d80470292006c04d8037047201d200dc0091071005e023809f0e02003431784af0cb6003e0d8886f00dd0026023809f0e0200340128009001e18bc31d80170bf60bcc13c813b0cb5005e06787d2802306c437e400f813e1c04006839d0d25002604f8701001a1a4c012800908360e72004c025013e1c0400686930c5e0ecc023836d080e02842d786af0dc6014c00b8119095e115c00486d101061c3c346855d04e6007410982110022148c28d851f0a3a148424185350a8a1614007883f10420bac1428747012601ac00d831501d61fca00dc6e30d5e142425385af003e032c1f483ef03b61ae400d805f0161004604f8701001a1a4c31780250766014c00b8119095e101c00486d101061c3c050855d003a0844109827308ae1a34023836d0b5e1abc37180110a6e20fc131802f062200f2008c09f0e020034349862f004a0ecc02985fb002e0464257840700121b44041870f0142157400e8211042609cc22b868d0b5e1abc371857708560bac01e8853002100f6195803c803b027c3808273004a0ecc023836d080e16bc3718785032615dc29d842b003a120417584c300b201e403881d480a7027c3808047004a0bcc20380a708561c3c2bb80830a2214dc36883390d45011e04f8701001a1a4c012861f0e9617ec02384af0c5e115c20d80530e3a02941d98083014e1c3a029c025013e1c04006861f008e12bc20d8001056a1d2c2fd8407024e014c04d82090055011e30f80470e3a0e2c44381290b29011e30f80a30e4e102c012841b0652027c380874b0bf6101c052889f0e1e09cc02384a30a19029e20382f30f3e011a052c7270e0200343498025080e1b4423480090e41028e04f8701001a115c349409f8b2a027c259863a804b1c8c05180250d25028e39184610e490236136837c80b30ecc2038287051a0bcc03685fb0023067408c80110cb60e341314009841a0dac1d985af0d5e1b8c20d822f0672002419b80a3080215dc435851105d603ba004c22f0672106c1d9820d005614ec27f85fb045e0ce4106836b002200d411a826d0bf60044299874f0d5e1b8c32d840f0362016404680090d51028e20283b308560bcc1ec8119002f214c0ce40038006005a04ec0030409026e0308344812b00142ac856b08aa1652046c42703b2081c3a787690b661e743d587d90266023c02b856305660f2c18784488007000c2ca85bf08d6000c2b380050ab211542df40019162) (ReplayFast.packedGroup 5 0x1cea010c66300de076400d86270bce06c402a80110e1200f401480210e2e0c441704029845e198c03781d90036189c2f381b10e82106c20780110e121afc01087170fb2025426784d1044215cc2c284f10cd60344050401d86e201dc15e803503620a2428685170a26012c24184fd0162026407e8028802b0dc415e807705e606c420d8407081e10ac053802b064215c4105849d0aae160c02580150039004e0178012803700cc092802d0035005620d8241075e0f3406880b7013e078400a402d8a5a00b404e400b8022005c124800b01b6038405e8166804300c403280748023000400840058042001201bc063000900ce02e80048063016c002402f809a0012016c1290009006e1a28004802f0d1c002401381860012008c097000a15ac07687b501060082003c21d0376021c119400580360204000807d000a018406480bb081201f400280610836001c331862701ce017c296812500da0044179806f038210cc2b8857d09b212ac05c816300fe037402182590026035c02480f500a2013c02981fa8023019c003c0790bce001c0d88662800f01e4000866300de00b4214807d000a0184035882f007a16f435f85e7083602ec204803906da21bc00b86d900621c5c008849b0a1a14cc2aa8571107e20f4215866b05d6001c140827f0506218405180ad0a5202443ce84cf09a212242c280c704de0102003c07d000a018401e80bb005a20f41b6842900d620bc204883f083605a42de86bf0bce00dc0178071050a001a017c40f0136213404980a909a21614072401780fa106c0b4886f03b2103c05d82bd00660bac01784cf09f2075c3ec8016805f0af4106836d005d00e601b8066806301f40ec80bb081209cc062809500d200c2017c50f0a6a00bc055403780de00b40e082f3006e01f421380bb081200040238039011a10cc05987170ae21b6433180118e9e011c03e8011010900e603e800500c200fc0164037805a0704179807d084e02ec204800500c200040238037024a198c073805f086602cc2b886d90e9e13642d980b90266058c074807f01ba00e401d80c080bf01f40028061007f02ec1d9803c805b01f400280c900c1007607e8815009600fc052401b80fa017c0648001003a198c01e807d01760ecc0238001080a02bc0d8806f03b2006c2b8874f005a1f6438b403d80b200f2064c001003e1d0205bc191016d0076012801c815f000405740c5857209cc03e80bb0fb20b8404a8031099e0c44110832b0a1e13c412780a0810b1da43a78041010a1e7205ac0010cc502ce202807705e60af410680d4811302bc384407d8046018403c800301110036006804780f2)) (q (ReplayFast.packedGroup 3 0x18401180c9016a0004002803d001e011a002c007007a01640378663000a160c2b9860d0111001e02c8066800b19c4000c001000a1a6c008800d0e1100160118055003e01e400d862700221c243a080550cc6179c01086d9001200f40458005000e005c17982090039001e02a802500421b6400d8627001200f41b880110e12179c15e803500de1d0420d86630116001401b801701c208240b18027001601ec04784c700320e9c05f800700ad002e01280288013008436c801b0c4e198c2f380110e121d0402a86bf0b7a0b74009800900160eac00a400980aa009400480298a5601cc022856a8017022c00540138026) (ReplayFast.packedGroup 0 0x470006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459867 : (runProg 6 (evenMask 217) (s2459867,get4 s2459867 0) p2459867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h48 h60 h64 h89 h90 h92 h94 h122 h123 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s2459867 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),Z3976⟩,⟨(R u90 Z480 90),Z2128,Z3337,(R (R Z4062 u60 60) u93 93)⟩,⟨Z772,Z2366,Z3663,(R Z4133 u48 48)⟩,⟨(R u71 Z1167 71),Z2682,Z3881,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1787,(R u57 Z3112 57),Z3993⟩,⟨Z546,Z2177,Z3439,Z4079⟩,⟨(R u90 Z901 90),(R u128 Z2464 128),Z3722,(R Z4149 u48 48)⟩,⟨(R Z1362 u25 25),(R u37 Z2716 37),Z3915,(R Z1362 u25 25)⟩⟩,⟨⟨Z189,(R u37 Z1885 37),(R Z3233 u64 64),(R Z4013 u22 22)⟩,⟨Z602,Z2252,Z3515,(R Z4098 u60 60)⟩,⟨Z938,(R (R Z2588 u113 113) u122 122),Z3786,(R Z4165 u60 60)⟩,⟨Z1510,Z2792,Z3935,Z1510⟩⟩,⟨⟨(R u71 Z363 71),(R u37 (R u7 Z1974 7) 37),(R u128 Z3303 128),(R Z4046 u91 91)⟩,⟨(R u7 Z707 7),(R u37 Z2281 37),Z3596,Z4116⟩,⟨(R Z1022 u92 92),Z2650,Z3835,(R Z1022 u92 92)⟩,⟨Z1572,Z2860,Z3954,Z1572⟩⟩⟩,⟨⟨⟨Z35,Z1712,(R u57 Z2954 57),(R Z3980 u22 22)⟩,⟨(R u90 Z485 90),Z2139,Z3385,Z4067⟩,⟨Z797,Z2371,Z3670,(R Z4137 u60 60)⟩,⟨Z1189,Z2687,Z3885,Z1189⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1813,Z3158,Z3997⟩,⟨Z555,Z2195,Z3452,Z4086⟩,⟨Z906,(R u57 Z2490 57),Z3754,Z4153⟩,⟨Z1366,(R (R Z2748 u113 113) u125 125),Z3922,Z1366⟩⟩,⟨⟨(R Z295 u69 69),(R u101 Z1901 101),Z3237,(R (R Z4034 u91 91) u93 93)⟩,⟨(R Z621 u5 5),Z2259,Z3525,Z4102⟩,⟨Z970,Z2594,Z3792,Z970⟩,⟨Z1556,Z2798,Z3940,Z1556⟩⟩,⟨⟨(R u1 Z398 1),Z2011,(R u128 Z3308 128),(R Z4050 u93 93)⟩,⟨(R u7 Z716 7),Z2329,Z3616,Z4121⟩,⟨Z1121,Z2657,Z3854,Z1121⟩,⟨Z1611,(R Z2881 u64 64),Z3958,Z1611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1729,(R u57 Z3013 57),Z3985⟩,⟨Z496,Z2143,Z3403,Z4071⟩,⟨(R u1 Z814 1),Z2394,Z3710,Z4141⟩,⟨Z1201,Z2691,Z3899,Z1201⟩⟩,⟨⟨Z158,Z1825,(R Z3182 u64 64),(R Z4002 u22 22)⟩,⟨Z568,(R Z2221 u123 123),Z3501,(R Z4090 u48 48)⟩,⟨(R u90 Z910 90),Z2547,Z3763,Z4157⟩,⟨Z1402,Z2758,(R Z3926 u48 48),Z1402⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z1913 37),(R u128 Z3293 128),(R Z4038 u91 91)⟩,⟨Z656,Z2263,Z3575,(R Z4107 u48 48)⟩,⟨Z992,Z2619,Z3824,Z992⟩,⟨Z1562,Z2811,Z3946,Z1562⟩⟩,⟨⟨Z444,Z2054,Z3319,(R Z4054 u93 93)⟩,⟨(R u71 Z733 71),Z2347,Z3644,Z4125⟩,⟨(R Z1128 u94 94),Z2666,Z3873,(R Z1128 u94 94)⟩,⟨(R Z1628 u64 64),Z2908,(R Z3964 u93 93),(R Z1628 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1760,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3989⟩,⟨Z503,(R (R Z2167 u105 105) u122 122),Z3425,Z4075⟩,⟨Z864,(R Z2406 u48 48),Z3716,Z4145⟩,⟨Z1219,Z2700,(R Z3906 u91 91),Z1219⟩⟩,⟨⟨Z183,Z1846,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4009 u22 22)⟩,⟨Z572,Z2227,Z3508,Z4094⟩,⟨Z922,Z2563,Z3780,Z4161⟩,⟨Z1471,Z2770,Z3931,Z1471⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1941 101),(R u128 Z3298 128),(R Z4042 u91 91)⟩,⟨(R Z699 u94 94),Z2268,Z3589,(R Z4111 u60 60)⟩,⟨(R Z1017 u92 92),(R Z2645 u123 123),Z3829,(R Z1017 u92 92)⟩,⟨Z1566,Z2829,Z3950,Z1566⟩⟩,⟨⟨Z455,(R u57 Z2076 57),Z3325,(R (R Z4058 u48 48) u93 93)⟩,⟨Z761,Z2356,Z3653,Z4129⟩,⟨(R u7 Z1145 7),Z2677,Z3877,(R u7 Z1145 7)⟩,⟨(R Z1632 u64 64),(R u57 Z2919 57),Z3972,(R Z1632 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 (R u1 Z1678 1) 37),(R u57 (R Z2929 u25 25) 57),(R Z3977 u60 60)⟩,⟨Z481,Z2130,Z3339,(R Z4063 u93 93)⟩,⟨Z775,Z2367,Z3665,Z4134⟩,⟨(R u71 Z1174 71),Z2684,Z3882,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1788,(R u57 Z3116 57),Z3994⟩,⟨Z547,Z2191,Z3445,Z4080⟩,⟨Z903,(R u128 Z2477 128),Z3724,(R (R Z4150 u48 48) u60 60)⟩,⟨(R Z1363 u25 25),(R u37 Z2719 37),Z3916,(R Z1363 u25 25)⟩⟩,⟨⟨Z247,(R u37 (R Z1888 u5 5) 37),(R Z3234 u64 64),(R (R Z4014 u22 22) u60 60)⟩,⟨Z605,Z2254,Z3519,Z4099⟩,⟨Z940,(R (R Z2589 u113 113) u122 122),Z3787,(R Z4166 u60 60)⟩,⟨Z1516,Z2794,Z3936,Z1516⟩⟩,⟨⟨(R u71 Z366 71),(R u101 (R u71 Z1997 71) 101),(R u128 Z3304 128),(R (R Z4047 u60 60) u91 91)⟩,⟨(R u7 Z710 7),(R u37 Z2285 37),Z3613,(R Z4118 u48 48)⟩,⟨Z1023,Z2651,Z3837,Z1023⟩,⟨(R (R Z1600 u91 91) u93 93),Z2866,Z3955,(R (R Z1600 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1723,(R u57 Z3010 57),(R Z3982 u91 91)⟩,⟨(R u90 Z486 90),Z2140,Z3386,Z4068⟩,⟨Z800,Z2373,Z3689,Z4138⟩,⟨Z1191,Z2688,Z3886,Z1191⟩⟩,⟨⟨Z141,Z1814,(R Z3179 u64 64),Z3998⟩,⟨Z557,(R (R Z2217 u105 105) u123 123),Z3458,Z4087⟩,⟨(R u90 Z907 90),(R u57 Z2493 57),Z3755,Z4154⟩,⟨(R Z1367 u25 25),Z2753,Z3923,(R Z1367 u25 25)⟩⟩,⟨⟨(R u7 Z305 7),(R u101 (R Z1904 u69 69) 101),(R u128 Z3246 128),(R Z4035 u91 91)⟩,⟨(R Z623 u5 5),Z2260,Z3545,Z4103⟩,⟨Z971,Z2615,Z3816,Z971⟩,⟨Z1557,Z2806,(R Z3943 u91 91),Z1557⟩⟩,⟨⟨(R Z410 u25 25),Z2023,(R u128 Z3309 128),(R Z4051 u93 93)⟩,⟨(R u7 Z719 7),Z2335,Z3617,Z4122⟩,⟨(R Z1123 u94 94),Z2659,Z3861,(R Z1123 u94 94)⟩,⟨Z1614,(R Z2883 u64 64),Z3959,Z1614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1732,(R u57 Z3014 57),Z3986⟩,⟨Z497,Z2161,Z3408,(R Z4072 u48 48)⟩,⟨(R u1 Z823 1),Z2395,Z3712,Z4142⟩,⟨Z1202,Z2692,Z3900,Z1202⟩⟩,⟨⟨Z159,Z1842,Z3183,(R Z4004 u22 22)⟩,⟨Z569,(R (R Z2222 u105 105) u123 123),Z3503,Z4091⟩,⟨Z917,Z2551,Z3775,Z4158⟩,⟨Z1411,Z2764,Z3928,Z1411⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1936 101),(R u128 Z3295 128),(R Z4039 u91 91)⟩,⟨Z659,Z2265,Z3577,Z4108⟩,⟨Z994,(R (R Z2641 u113 113) u123 123),Z3825,Z994⟩,⟨Z1563,Z2815,Z3947,Z1563⟩⟩,⟨⟨Z447,(R u57 Z2067 57),Z3321,(R Z4055 u93 93)⟩,⟨(R u71 Z749 71),Z2348,Z3645,(R Z4126 u60 60)⟩,⟨(R u7 Z1132 7),Z2674,Z3874,(R u7 Z1132 7)⟩,⟨(R Z1629 u64 64),(R u57 Z2914 57),Z3965,(R Z1629 u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1761,(R u57 Z3106 57),Z3990⟩,⟨Z509,(R (R Z2168 u105 105) u122 122),Z3432,(R Z4076 u60 60)⟩,⟨Z868,Z2409,Z3718,Z4146⟩,⟨Z1221,(R u37 Z2703 37),(R Z3907 u93 93),Z1221⟩⟩,⟨⟨Z186,Z1865,Z3211,(R (R Z4010 u22 22) u48 48)⟩,⟨(R Z596 u92 92),Z2232,Z3509,Z4095⟩,⟨Z926,Z2565,Z3782,(R Z4162 u60 60)⟩,⟨(R Z1473 u25 25),(R Z2776 u22 22),Z3932,(R Z1473 u25 25)⟩⟩,⟨⟨(R u7 Z340 7),(R u37 (R u7 Z1962 7) 37),(R u128 Z3300 128),(R (R Z4043 u48 48) u91 91)⟩,⟨(R Z702 u94 94),Z2269,Z3591,Z4112⟩,⟨(R Z1018 u92 92),(R (R Z2646 u113 113) u123 123),Z3830,(R Z1018 u92 92)⟩,⟨Z1568,Z2833,Z3951,Z1568⟩⟩,⟨⟨Z458,(R u57 Z2080 57),Z3327,(R Z4059 u93 93)⟩,⟨Z764,Z2359,Z3654,Z4130⟩,⟨(R u7 Z1148 7),Z2678,Z3878,(R u7 Z1148 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R u57 Z2920 57),(R Z3973 u48 48),(R (R Z1653 u92 92) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1692 65) 101),(R u57 Z2951 57),Z3978⟩,⟨(R u90 Z482 90),Z2135,Z3382,(R Z4064 u93 93)⟩,⟨(R Z780 u48 48),Z2368,Z3666,Z4135⟩,⟨Z1182,Z2685,Z3883,Z1182⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1791,(R u57 Z3117 57),Z3995⟩,⟨Z551,Z2193,Z3446,Z4084⟩,⟨(R u90 Z904 90),(R u128 Z2480 128),Z3746,(R Z4151 u48 48)⟩,⟨(R Z1364 u25 25),(R u101 Z2729 101),Z3920,(R Z1364 u25 25)⟩⟩,⟨⟨Z290,(R u101 Z1891 101),(R Z3235 u64 64),(R Z4015 u22 22)⟩,⟨Z609,Z2255,Z3521,Z4100⟩,⟨(R (R Z964 u81 81) u91 91),(R (R Z2591 u113 113) u122 122),Z3789,Z4167⟩,⟨Z1553,Z2795,Z3937,Z1553⟩⟩,⟨⟨(R u71 Z367 71),(R u101 (R u71 Z1999 71) 101),(R u128 Z3306 128),(R Z4048 u91 91)⟩,⟨(R u7 Z713 7),(R u37 Z2291 37),Z3614,(R Z4119 u48 48)⟩,⟨(R (R Z1046 u5 5) u22 22),Z2653,Z3840,(R (R Z1046 u5 5) u22 22)⟩,⟨(R (R Z1605 u91 91) u93 93),Z2869,Z3956,(R (R Z1605 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1726,(R u57 Z3011 57),(R Z3983 u93 93)⟩,⟨(R Z488 u73 73),Z2141,Z3388,Z4069⟩,⟨Z807,Z2374,Z3707,Z4139⟩,⟨Z1199,Z2689,Z3895,Z1199⟩⟩,⟨⟨Z155,Z1817,(R Z3180 u64 64),(R (R Z4000 u22 22) u91 91)⟩,⟨Z564,(R (R Z2219 u105 105) u123 123),Z3469,Z4088⟩,⟨(R u90 Z908 90),(R u57 Z2497 57),Z3756,(R Z4155 u60 60)⟩,⟨Z1399,Z2754,Z3924,Z1399⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 Z1907 37),(R (R Z3263 u123 123) u125 125),(R Z4036 u91 91)⟩,⟨(R Z625 u5 5),Z2261,Z3572,Z4105⟩,⟨Z973,Z2616,Z3820,Z973⟩,⟨Z1558,Z2808,(R Z3944 u93 93),Z1558⟩⟩,⟨⟨Z440,Z2030,(R u128 Z3310 128),(R Z4052 u93 93)⟩,⟨(R u7 Z720 7),Z2339,Z3619,Z4123⟩,⟨(R Z1124 u94 94),Z2660,Z3866,(R Z1124 u94 94)⟩,⟨Z1617,(R Z2884 u64 64),Z3960,Z1617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1752,(R u57 Z3015 57),Z3987⟩,⟨Z499,(R (R Z2164 u105 105) u122 122),Z3410,Z4073⟩,⟨(R u1 Z827 1),Z2401,Z3713,Z4143⟩,⟨(R Z1205 u22 22),Z2693,(R Z3902 u22 22),(R Z1205 u22 22)⟩⟩,⟨⟨Z161,Z1844,(R Z3184 u64 64),(R Z4005 u22 22)⟩,⟨Z570,Z2223,Z3505,Z4092⟩,⟨Z919,Z2560,Z3776,(R Z4159 u60 60)⟩,⟨(R Z1469 u25 25),Z2765,Z3929,(R Z1469 u25 25)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z1937 101),(R u128 Z3296 128),(R Z4040 u91 91)⟩,⟨Z675,Z2266,Z3578,Z4109⟩,⟨Z995,(R (R Z2642 u113 113) u123 123),Z3826,Z995⟩,⟨Z1564,Z2817,Z3948,Z1564⟩⟩,⟨⟨Z451,(R u57 Z2070 57),Z3322,(R Z4056 u93 93)⟩,⟨Z758,Z2349,Z3651,(R Z4127 u60 60)⟩,⟨(R u7 Z1135 7),Z2675,Z3875,(R u7 Z1135 7)⟩,⟨(R Z1630 u64 64),(R u57 Z2915 57),Z3968,(R Z1630 u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1765,(R u57 Z3110 57),Z3991⟩,⟨Z515,(R Z2169 u122 122),Z3433,Z4077⟩,⟨Z880,Z2414,Z3719,(R Z4147 u48 48)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R u37 Z2710 37),(R Z3908 u93 93),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z187,Z1866,Z3225,(R Z4011 u22 22)⟩,⟨(R Z598 u92 92),Z2238,Z3510,Z4096⟩,⟨Z932,Z2566,Z3783,Z4163⟩,⟨Z1503,Z2783,(R Z3933 u60 60),Z1503⟩⟩,⟨⟨(R u7 Z342 7),(R u37 (R u7 Z1971 7) 37),(R u128 Z3301 128),(R Z4044 u91 91)⟩,⟨(R Z703 u94 94),Z2276,Z3593,Z4113⟩,⟨(R Z1020 u92 92),Z2647,Z3832,(R Z1020 u92 92)⟩,⟨Z1569,Z2856,Z3952,Z1569⟩⟩,⟨⟨Z477,Z2117,Z3328,(R Z4060 u93 93)⟩,⟨Z769,Z2361,Z3656,Z4131⟩,⟨(R u71 Z1158 71),Z2679,Z3879,(R u71 Z1158 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u57 Z2923 57),Z3974,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u101 (R u65 Z1698 65) 101),(R u57 Z2952 57),Z3979⟩,⟨(R u90 Z483 90),Z2138,Z3384,Z4066⟩,⟨(R Z782 u48 48),Z2370,Z3668,Z4136⟩,⟨Z1187,Z2686,Z3884,Z1187⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1799,(R u57 Z3118 57),(R Z3996 u60 60)⟩,⟨Z553,Z2194,Z3449,Z4085⟩,⟨(R u90 Z905 90),Z2483,Z3752,(R Z4152 u48 48)⟩,⟨(R Z1365 u25 25),(R u101 Z2742 101),Z3921,(R Z1365 u25 25)⟩⟩,⟨⟨Z293,(R u101 Z1892 101),(R Z3236 u64 64),(R Z4016 u22 22)⟩,⟨Z611,Z2257,Z3524,Z4101⟩,⟨(R (R Z969 u81 81) u91 91),(R (R Z2592 u113 113) u122 122),Z3791,(R (R Z969 u81 81) u91 91)⟩,⟨Z1554,Z2797,Z3938,Z1554⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R u71 Z2000 71) 101),(R u128 Z3307 128),(R Z4049 u91 91)⟩,⟨(R u7 Z714 7),(R (R Z2325 u105 105) u125 125),Z3615,Z4120⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),Z2654,Z3841,(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨Z1606,(R Z2880 u64 64),(R Z3957 u60 60),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1728,(R u57 Z3012 57),Z3984⟩,⟨Z493,Z2142,Z3390,Z4070⟩,⟨Z810,Z2382,Z3708,(R Z4140 u48 48)⟩,⟨Z1200,Z2690,Z3896,Z1200⟩⟩,⟨⟨Z156,Z1818,(R Z3181 u64 64),(R (R Z4001 u22 22) u93 93)⟩,⟨Z567,(R (R Z2220 u105 105) u123 123),Z3495,(R Z4089 u48 48)⟩,⟨Z909,Z2541,Z3757,Z4156⟩,⟨Z1400,Z2755,(R Z3925 u48 48),Z1400⟩⟩,⟨⟨(R u71 Z320 71),(R u37 Z1910 37),(R u128 Z3291 128),(R Z4037 u91 91)⟩,⟨Z652,Z2262,Z3574,Z4106⟩,⟨Z991,Z2618,Z3823,Z991⟩,⟨Z1560,Z2810,Z3945,Z1560⟩⟩,⟨⟨Z441,(R Z2033 u48 48),(R u128 Z3314 128),(R Z4053 u93 93)⟩,⟨(R u7 Z723 7),Z2346,Z3620,Z4124⟩,⟨(R Z1127 u94 94),Z2663,Z3868,(R Z1127 u94 94)⟩,⟨Z1627,(R Z2885 u64 64),(R Z3963 u91 91),Z1627⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1758,(R u128 Z3095 128),Z3988⟩,⟨Z500,(R (R Z2166 u105 105) u122 122),Z3424,Z4074⟩,⟨(R u1 Z830 1),(R Z2404 u48 48),Z3715,(R Z4144 u60 60)⟩,⟨Z1210,Z2696,(R Z3905 u91 91),Z1210⟩⟩,⟨⟨Z181,Z1845,(R u128 Z3198 128),(R Z4006 u22 22)⟩,⟨Z571,Z2225,Z3506,Z4093⟩,⟨Z921,Z2562,Z3778,Z4160⟩,⟨(R Z1470 u25 25),Z2767,Z3930,(R Z1470 u25 25)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1938 101),(R u128 Z3297 128),(R Z4041 u91 91)⟩,⟨Z678,Z2267,Z3579,Z4110⟩,⟨Z996,(R (R Z2644 u113 113) u123 123),Z3827,Z996⟩,⟨Z1565,Z2824,Z3949,Z1565⟩⟩,⟨⟨Z453,(R u57 Z2074 57),Z3324,(R Z4057 u93 93)⟩,⟨Z759,(R Z2351 u48 48),Z3652,Z4128⟩,⟨(R u7 Z1139 7),Z2676,Z3876,(R u7 Z1139 7)⟩,⟨(R Z1631 u64 64),(R u57 Z2917 57),Z3971,(R Z1631 u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1773,(R u57 Z3111 57),(R Z3992 u48 48)⟩,⟨(R (R Z540 u73 73) u91 91),Z2170,Z3434,Z4078⟩,⟨(R (R Z885 u22 22) u26 26),Z2432,Z3721,(R Z4148 u48 48)⟩,⟨Z1349,(R u37 Z2712 37),Z3910,Z1349⟩⟩,⟨⟨Z188,Z1868,(R Z3232 u64 64),(R Z4012 u22 22)⟩,⟨Z599,Z2250,Z3512,(R Z4097 u60 60)⟩,⟨Z935,Z2567,Z3784,Z4164⟩,⟨Z1504,Z2786,(R Z3934 u60 60),Z1504⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R u7 Z1973 7) 37),(R u128 Z3302 128),(R Z4045 u91 91)⟩,⟨(R Z704 u94 94),(R u37 Z2278 37),Z3594,Z4114⟩,⟨(R Z1021 u92 92),Z2648,Z3833,(R Z1021 u92 92)⟩,⟨Z1571,Z2859,(R Z3953 u48 48),Z1571⟩⟩,⟨⟨(R u90 Z478 90),Z2118,Z3335,(R Z4061 u93 93)⟩,⟨Z770,Z2362,Z3658,Z4132⟩,⟨(R u71 Z1161 71),Z2681,Z3880,(R u71 Z1161 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u57 Z2924 57),Z3975,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459867 ok2459867)
