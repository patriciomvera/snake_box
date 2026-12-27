import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2482593 : Store4 := (node (node (node (node (node (lf 155653) (lf 34088820228122) (lf 1876069) (lf 10201096216)) (node (lf 3288473609) (lf 98530627489893313900199942) (lf 893035) (lf 12885549120)) (node (lf 2080595991) (lf 123709085556937) (lf 8523833403) (lf 2080595991)) (node (lf 126455515504774) (lf 53332555702301) (lf 3195205) (lf 126455515504774))) (node (node (lf 1105927) (lf 34638576148527) (lf 4353927054535982366758) (lf 117658213859356)) (node (lf 46731190542357) (lf 468418346611146760) (lf 138554371817676) (lf 15302418532)) (node (lf 53328528793625) (lf 121510599237829) (lf 572024230805094462) (lf 53328528793625)) (node (lf 3288686629) (lf 139103053717661) (lf 3342673) (lf 3288686629))) (node (node (lf 40134926016521) (lf 4362469408) (lf 7047274537) (lf 125355600674856)) (node (lf 86871620378758) (lf 5436448837) (lf 7449976881) (lf 16912449615)) (node (lf 123705863954585) (lf 122060287959190) (lf 3195139) (lf 123705863954585)) (node (lf 12819226795) (lf 140202833862871) (lf 3187075) (lf 12819226795))) (node (node (lf 253969) (lf 46734143692805) (lf 128108541542600) (lf 12885426234)) (node (lf 118757994471560) (lf 778319) (lf 1040503) (lf 118757994471560)) (node (lf 6778298403) (lf 8255152219) (lf 3293455) (lf 6778298403)) (node (lf 401425) (lf 123710025212065) (lf 1105999) (lf 401425)))) (node (node (node (lf 1597573) (lf 1581213) (lf 486445941139210276) (lf 116558433779736)) (node (lf 5436219409) (lf 7896134315035445444742) (lf 7315693645) (lf 123158187999296)) (node (lf 6375858207) (lf 6107603027) (lf 68727664902236) (lf 6375858207)) (node (lf 468400752277372936) (lf 68725718556701) (lf 3211591) (lf 468400752277372936))) (node (node (lf 581639) (lf 69823216705567) (lf 1071984270166769830) (lf 139648446742556)) (node (lf 1237015) (lf 8560262142083443769480) (lf 8523735143) (lf 16913031292)) (node (lf 53328528777241) (lf 14765695172) (lf 140754603065566) (lf 53328528777241)) (node (lf 59376446767116) (lf 53332690034775) (lf 3244383) (lf 59376446767116))) (node (node (lf 79791760605864921497911300) (lf 17248559265) (lf 7047258153) (lf 548918)) (node (lf 13745439023113) (lf 7315497029) (lf 60480388137008) (lf 138552693194836)) (node (lf 123705863938201) (lf 123709622509781) (lf 3285391) (lf 123705863938201)) (node (lf 1450033) (lf 8265145767599913156766) (lf 10470088732) (lf 1450033))) (node (node (lf 647215) (lf 97926090784102505085681668) (lf 7449976939) (lf 647226)) (node (lf 10404368998033204142098) (lf 1827023) (lf 8523800679) (lf 10404368998033204142098)) (node (lf 6778298373) (lf 14967087323) (lf 3211543) (lf 6778298373)) (node (lf 4362477585) (lf 141302345474209) (lf 14362402902) (lf 4362477585)))) (node (node (node (lf 2483101701) (lf 1564735) (lf 15571132612) (lf 92369446043676)) (node (lf 14027071633) (lf 44535120453701) (lf 893005) (lf 139650862661696)) (node (lf 14966595743) (lf 1744981) (lf 8389492828) (lf 14966595743)) (node (lf 127554691580040) (lf 123709890978005) (lf 3195211) (lf 127554691580040))) (node (node (lf 1630343) (lf 140200686117039) (lf 1908841) (lf 11274838056)) (node (lf 30238650343447) (lf 876623) (lf 69826438324271) (lf 125357748158536)) (node (lf 35736342700049) (lf 531476438915366982) (lf 140203706269886) (lf 35736342700049)) (node (lf 4228259887) (lf 53332690001951) (lf 3195235) (lf 4228259887))) (node (node (lf 110512261111941) (lf 680003) (lf 860233) (lf 1695798)) (node (lf 17593863946248) (lf 14832771277) (lf 59380607877168) (lf 139653010145376)) (node (lf 123708011454609) (lf 123709622509721) (lf 3178761) (lf 123708011454609)) (node (lf 35737416622121) (lf 53332689952801) (lf 1105974) (lf 35737416622121))) (node (node (lf 1433745) (lf 117111478853765) (lf 7449960491) (lf 15033172026)) (node (lf 414348759850500108) (lf 5436448841) (lf 7986798647) (lf 414348759850500108)) (node (lf 30239724216359) (lf 53332555816989) (lf 3178785) (lf 30239724216359)) (node (lf 105564995960976) (lf 9445746397715736690848) (lf 15436144742) (lf 105564995960976)))) (node (node (node (lf 4630814725) (lf 69823350956091) (lf 61029808136231) (lf 13087506460)) (node (lf 15944596496403) (lf 44535120437257) (lf 8389501005) (lf 14362001475)) (node (lf 1318945) (lf 50583239802900) (lf 140754468831452) (lf 1318945)) (node (lf 3959775267) (lf 139103322218709) (lf 3342667) (lf 3959775267))) (node (node (lf 40133852209157) (lf 35738356162593) (lf 57731273498665) (lf 13892911144)) (node (lf 47832447049751) (lf 1794243) (lf 140203773452463) (lf 14228774996)) (node (lf 87046200935750735069642768) (lf 122610110881943) (lf 141304224555201) (lf 87046200935750735069642768)) (node (lf 7449600047) (lf 105784551419033653416149022) (lf 3285391) (lf 7449600047))) (node (node (lf 110512261243017) (lf 1613893) (lf 128108608659657) (lf 15301640246)) (node (lf 87971199107208) (lf 13758931085) (lf 1007715) (lf 87971199107208)) (node (lf 2886000675) (lf 119311307448473) (lf 3162383) (lf 2886000675)) (node (lf 3288670225) (lf 53332622934048) (lf 12886007872) (lf 3288670225))) (node (node (lf 927837191354318982) (lf 7822338331541218279556) (lf 130857723322538) (lf 17046683706)) (node (lf 2214846491) (lf 53331750363153) (lf 8389615707) (lf 2214846491)) (node (lf 88859811084653856798556166) (lf 53332555767885) (lf 3326247) (lf 88859811084653856798556166)) (node (lf 64875347238934) (lf 6778806307) (lf 85772107743256) (lf 64875347238934))))) (node (node (node (node (lf 286725) (lf 67074370527274) (lf 486445941139456068) (lf 13087473688)) (node (lf 5435957257) (lf 98531217785703672605851654) (lf 7315742821) (lf 13893107776)) (node (lf 6375596059) (lf 123709085524113) (lf 8255266875) (lf 6375596059)) (node (lf 1384489) (lf 68725987057693) (lf 3227973) (lf 1384489))) (node (node (lf 73735) (lf 34638576148511) (lf 128108608413863) (lf 123155772080156)) (node (lf 46730922074117) (lf 110514274869385) (lf 1957999) (lf 15435874371)) (node (lf 53330676293663) (lf 120960776315076) (lf 572024230804963390) (lf 53330676293663)) (node (lf 7315267621) (lf 9298167940976811278492) (lf 3277149) (lf 7315267621))) (node (node (lf 40134926082057) (lf 12953575585) (lf 57731273269289) (lf 138549740404776)) (node (lf 117658348609670) (lf 6241787981) (lf 7449747505) (lf 16913129596)) (node (lf 123708011454623) (lf 118761685827734) (lf 3227907) (lf 123708011454623)) (node (lf 16040452267) (lf 123710025162911) (lf 3219847) (lf 16040452267))) (node (node (lf 385041) (lf 55530236715013) (lf 128108541313192) (lf 548922)) (node (lf 32437673631771) (lf 909391) (lf 974951) (lf 32437673631771)) (node (lf 2751766533) (lf 6241869851) (lf 3326223) (lf 2751766533)) (node (lf 35737416572945) (lf 123710025179297) (lf 1695879) (lf 35737416572945)))) (node (node (node (lf 13020217476) (lf 2072769) (lf 130307766132933) (lf 117657945423896)) (node (lf 2951695242168969035784) (lf 8486430125394151096454) (lf 893029) (lf 125357211287616)) (node (lf 3468267126628559306774) (lf 5704933395) (lf 8389607532) (lf 3468267126628559306774)) (node (lf 468400752277356552) (lf 68725718491165) (lf 3227975) (lf 468400752277356552))) (node (node (lf 1122439) (lf 69823216672815) (lf 127558852591782) (lf 11274731560)) (node (lf 17044108140563) (lf 647245) (lf 7449927727) (lf 17046683715)) (node (lf 35736342732817) (lf 120960776315076) (lf 140754603065534) (lf 35736342732817)) (node (lf 59376849420300) (lf 69825498701915) (lf 3277151) (lf 59376849420300))) (node (node (lf 84122371432581) (lf 1153027620231053472) (lf 7047258185) (lf 1597494)) (node (lf 18143619768329) (lf 5167947789) (lf 495455339618631728) (lf 126458199326806)) (node (lf 106113677861009) (lf 119311441764553) (lf 3293443) (lf 106113677861009)) (node (lf 3288719401) (lf 9371954918371161129118) (lf 11274616839) (lf 3288719401))) (node (node (lf 9961593105864873607174) (lf 97926681079912863791333380) (lf 7315742763) (lf 1695802)) (node (lf 1286173) (lf 1958095) (lf 8523800663) (lf 1286173)) (node (lf 1368103) (lf 1810525) (lf 3227927) (lf 1368103)) (node (lf 106114751783081) (lf 9445746397716005191888) (lf 15033491552) (lf 106114751783081)))) (node (node (node (lf 4630585349) (lf 35738356244535) (lf 15839568068) (lf 10469425180)) (node (lf 1543675923) (lf 40136939708425) (lf 68726792429645) (lf 13422362691)) (node (lf 10671579287) (lf 46734814781461) (lf 17249050861) (lf 10671579287)) (node (lf 1044931881915957384) (lf 139103322218715) (lf 3244363) (lf 1044931881915957384))) (node (node (lf 1122313) (lf 140200686117023) (lf 7047274597) (lf 13087604776)) (node (lf 47830836387863) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 138551887888456)) (node (lf 53328528744465) (lf 531476438915366934) (lf 141304359002337) (lf 53328528744465)) (node (lf 7449485359) (lf 69825498701855) (lf 3342691) (lf 7449485359))) (node (node (lf 92919001391241) (lf 811075) (lf 860201) (lf 14227767350)) (node (lf 17593863929864) (lf 15906513101) (lf 1007735) (lf 138553766936676)) (node (lf 7084274890716363292816) (lf 119311441666201) (lf 3211529) (lf 7084274890716363292816)) (node (lf 3288719401) (lf 53332555735073) (lf 475143) (lf 3288719401))) (node (node (lf 1302663) (lf 125907571875973) (lf 4501501009324950700074) (lf 15301640250)) (node (lf 14832378013) (lf 6510223437) (lf 7986667575) (lf 14832378013)) (node (lf 56628540153895) (lf 68725718605909) (lf 3277089) (lf 56628540153895)) (node (lf 34638307581975) (lf 9445746396616225063072) (lf 16912449543) (lf 34638307581975)))) (node (node (node (lf 2508919334607006007301) (lf 35738356211759) (lf 4353927054535982596166) (lf 109961632350236)) (node (lf 46730922074131) (lf 468418346611163204) (lf 139104127639781) (lf 15033172035)) (node (lf 18144022470681) (lf 46734747664404) (lf 2089087) (lf 18144022470681)) (node (lf 7181131819) (lf 123709890928797) (lf 3178833) (lf 7181131819))) (node (node (lf 40134925950981) (lf 4362584112) (lf 860263) (lf 116559507521576)) (node (lf 84022336846697872777953286) (lf 1925315) (lf 1076488969238724782) (lf 14362001487)) (node (lf 87046201075363972919820304) (lf 119311441649815) (lf 141304291885248) (lf 87046201075363972919820304)) (node (lf 11879702695) (lf 105785658228184424664121374) (lf 3309935) (lf 11879702695))) (node (node (lf 1946296333) (lf 46734412161093) (lf 128108608659625) (lf 15435874358)) (node (lf 118757994471574) (lf 15906611405) (lf 1007699) (lf 118757994471574)) (node (lf 441375855776923683) (lf 123709622395033) (lf 3211535) (lf 441375855776923683)) (node (lf 401449) (lf 53332622835744) (lf 1105987) (lf 401449))) (node (node (lf 1187857) (lf 8412634141899923931268) (lf 1941613) (lf 12885450816)) (node (lf 2214846487) (lf 5436416017) (lf 8389615675) (lf 2214846487)) (node (lf 88859811120685952352403462) (lf 68725987057749) (lf 3277119) (lf 88859811120685952352403462)) (node (lf 64874877337622) (lf 7181492323) (lf 10200989720) (lf 64874877337622))))) (node (node (node (node (lf 9518817198302440767492) (lf 67074370527258) (lf 486445941139456036) (lf 109961363914776)) (node (lf 3288604689) (lf 98531217821735768159698950) (lf 8389501035) (lf 116561118134336)) (node (lf 4228112407) (lf 941365585509941392) (lf 8255135803) (lf 4228112407)) (node (lf 468400752277372964) (lf 68725718556749) (lf 3293509) (lf 468400752277372964))) (node (node (lf 188423) (lf 69823216705591) (lf 130857454854342) (lf 125354795368476)) (node (lf 46731190509573) (lf 7969930299079227113608) (lf 7449960551) (lf 15436636262)) (node (lf 18143888220177) (lf 14765719765) (lf 572024230268092478) (lf 18143888220177)) (node (lf 26391097933836) (lf 9298154428528259072156) (lf 3162463) (lf 26391097933836))) (node (node (lf 79790579942186610048679940) (lf 17248559295) (lf 860261) (lf 475190)) (node (lf 1253401) (lf 7315529805) (lf 7315529777) (lf 17046683727)) (node (lf 88521223381137) (lf 999917878962077846) (lf 3252619) (lf 88521223381137)) (node (lf 16040452263) (lf 140202833862815) (lf 10200743943) (lf 16040452263))) (node (node (lf 647185) (lf 55531042086981) (lf 128108407095464) (lf 1597498)) (node (lf 32437539397651) (lf 1712335) (lf 974935) (lf 32437539397651)) (node (lf 6778331173) (lf 8255168603) (lf 3195157) (lf 6778331173)) (node (lf 4362477609) (lf 123710025113761) (lf 14228185172) (lf 4362477609)))) (node (node (node (lf 1089541) (lf 2072733) (lf 129757943210180) (lf 138548666662936)) (node (lf 14026940553) (lf 8486466157489704943750) (lf 8389501005) (lf 126456722931776)) (node (lf 10805829783) (lf 6107619411) (lf 8389607516) (lf 10805829783)) (node (lf 96768366002312) (lf 105180088500219139439820828) (lf 3342663) (lf 96768366002312))) (node (node (lf 1237127) (lf 69823216672799) (lf 1071984270166769830) (lf 11274764328)) (node (lf 30238247673875) (lf 745549) (lf 8523735087) (lf 13422420040)) (node (lf 53328528777233) (lf 1761367) (lf 140754602934462) (lf 53328528777233)) (node (lf 3288719403) (lf 53332690034719) (lf 3318163) (lf 3288719403))) (node (node (lf 92919001325701) (lf 565315) (lf 7047258153) (lf 13422362678)) (node (lf 17593863946260) (lf 7315628109) (lf 60480387940400) (lf 138552827412566)) (node (lf 123705863905425) (lf 119311441764505) (lf 3326211) (lf 123705863905425)) (node (lf 4362477615) (lf 1843297) (lf 11275395112) (lf 4362477615))) (node (node (lf 1187975) (lf 112713432342661) (lf 7449960547) (lf 14227767354)) (node (lf 18143888236565) (lf 1712209) (lf 8523800631) (lf 18143888236565)) (node (lf 30239321546787) (lf 53332555817045) (lf 3277079) (lf 30239321546787)) (node (lf 106114751733905) (lf 9445746397716005191840) (lf 15301640199) (lf 106114751733905)))) (node (node (node (lf 2483200005) (lf 35738356244527) (lf 1892455) (lf 10469457948)) (node (lf 1812111379) (lf 44535120453641) (lf 8389501029) (lf 1597519)) (node (lf 12819095703) (lf 51132995510293) (lf 17249050845) (lf 12819095703)) (node (lf 127555161366664) (lf 139103053766869) (lf 3260747) (lf 127555161366664))) (node (node (lf 22541129293829) (lf 105565935485086) (lf 7047274597) (lf 109962437656616)) (node (lf 47832447000599) (lf 1679555) (lf 140203773485287) (lf 139651399532616)) (node (lf 53330676293657) (lf 531472590289027094) (lf 141304359002305) (lf 53330676293657)) (node (lf 4228243495) (lf 52232909938719) (lf 3211631) (lf 4228243495))) (node (node (lf 110511187435657) (lf 1614019) (lf 7047028777) (lf 14362001462)) (node (lf 88520954929289) (lf 14832738501) (lf 974947) (lf 138553901154406)) (node (lf 8265006124671624773776) (lf 123709622493385) (lf 3227913) (lf 8265006124671624773776)) (node (lf 4362477615) (lf 53332622934096) (lf 1105978) (lf 4362477615))) (node (node (lf 1433735) (lf 125908377247941) (lf 16040960235) (lf 15435874362)) (node (lf 990879889489084556) (lf 53331750395921) (lf 8523849851) (lf 990879889489084556)) (node (lf 56628540137507) (lf 51133398294557) (lf 3227943) (lf 56628540137507)) (node (lf 34088551759894) (lf 6913040483) (lf 16912539772) (lf 34088551759894)))) (node (node (node (lf 13221568645) (lf 35738356211743) (lf 4353927054535982596134) (lf 13892812828)) (node (lf 46731190509587) (lf 468414498119122952) (lf 139104127590605) (lf 15033983072)) (node (lf 35736342749213) (lf 414377900465750036) (lf 69826438225983) (lf 35736342749213)) (node (lf 1425579) (lf 139103322218701) (lf 3211601) (lf 1425579))) (node (node (lf 22541666230281) (lf 4362584096) (lf 7047274569) (lf 117659019165736)) (node (lf 84023517438318590189256710) (lf 1925339) (lf 1144045712696787118) (lf 15033172047)) (node (lf 88521357631641) (lf 122060287959238) (lf 3162371) (lf 88521357631641)) (node (lf 16040468655) (lf 105785658223678075989245982) (lf 3342703) (lf 16040468655))) (node (node (lf 1946263557) (lf 55530505183301) (lf 128108608430249) (lf 16912449590)) (node (lf 118757524684936) (lf 663631) (lf 811091) (lf 118757524684936)) (node (lf 2751766563) (lf 1008925627905638600) (lf 3244303) (lf 2751766563)) (node (lf 4362477585) (lf 53332488618016) (lf 1597575) (lf 4362477585))) (node (node (lf 2214731789) (lf 1630279) (lf 7315742821) (lf 13087801408)) (node (lf 4228128799) (lf 6510223377) (lf 8523833451) (lf 4228128799)) (node (lf 127005338443943) (lf 53332555767837) (lf 3350935) (lf 127005338443943)) (node (lf 531458844581478422) (lf 6913024035) (lf 10201022488) (lf 531458844581478422))))) (node (node (node (node (lf 1106053) (lf 67074169061402) (lf 468429893160960036) (lf 10201194520)) (node (lf 5436088337) (lf 127008023060679) (lf 8389501029) (lf 117660629778496)) (node (lf 6375596055) (lf 5839167571) (lf 2072701) (lf 6375596055)) (node (lf 468396903785332744) (lf 51132995575837) (lf 3342661) (lf 468396903785332744))) (node (node (lf 319495) (lf 69823216705583) (lf 130857454854310) (lf 138548935098396)) (node (lf 10182728842672787832836) (lf 8560262138234951729288) (lf 8523735147) (lf 16912449603)) (node (lf 35736342732825) (lf 14497259716) (lf 572022031244836926) (lf 35736342732825)) (node (lf 59376849469476) (lf 1826911) (lf 3211615) (lf 59376849469476))) (node (node (lf 79791760533807327459983364) (lf 12953460897) (lf 7047258185) (lf 12885426230)) (node (lf 18143619768341) (lf 6241755205) (lf 60480388137040) (lf 117661971955796)) (node (lf 106113677893785) (lf 122060220711062) (lf 3260675) (lf 106113677893785)) (node (lf 16040583343) (lf 140202699612375) (lf 10201653272) (lf 16040583343))) (node (node (lf 647199) (lf 55531042021381) (lf 1925227) (lf 13422362682)) (node (lf 50031738724379) (lf 1695943) (lf 974903) (lf 50031738724379)) (node (lf 55528088969221) (lf 4501428942933745877018) (lf 3277077) (lf 55528088969221)) (node (lf 3288670225) (lf 123709890896033) (lf 14362001415) (lf 3288670225)))) (node (node (node (lf 1409359877) (lf 16913006748) (lf 15839592677) (lf 139648178307096)) (node (lf 11879587985) (lf 1646665) (lf 1024109) (lf 138551351017536)) (node (lf 12819112095) (lf 5839151123) (lf 68727664902236) (lf 12819112095)) (node (lf 127555161366694) (lf 105181121517887267174711324) (lf 3162443) (lf 127555161366694))) (node (node (lf 1368199) (lf 96111964126363120197550110) (lf 130857387475110) (lf 105564391079976)) (node (lf 47830433718291) (lf 745551) (lf 69826438324327) (lf 117661166649416)) (node (lf 53330676293661) (lf 52232641372183) (lf 1153061708313116862) (lf 53330676293661)) (node (lf 3288719399) (lf 69825498701911) (lf 3342687) (lf 3288719399))) (node (node (lf 110511187370117) (lf 581699) (lf 57731139051561) (lf 647222)) (node (lf 13745371906056) (lf 3984911095072614285324) (lf 60480119504944) (lf 138553498501216)) (node (lf 123708011454617) (lf 123709622509769) (lf 3350935) (lf 123708011454617)) (node (lf 401455) (lf 53332690051105) (lf 442375) (lf 401455))) (node (node (lf 1302673) (lf 125908377215173) (lf 8255299691) (lf 14362001466)) (node (lf 18143888187405) (lf 53331750395977) (lf 7986798679) (lf 18143888187405)) (node (lf 56627600613411) (lf 68725987057755) (lf 3326235) (lf 56627600613411)) (node (lf 97318457376912) (lf 9445746397716005126304) (lf 15301927012) (lf 97318457376912)))) (node (node (node (lf 4630683653) (lf 35738356244511) (lf 61029808365639) (lf 105563585773596)) (node (lf 1812127763) (lf 57729796874309) (lf 7315693645) (lf 14228676692)) (node (lf 14966579351) (lf 50583239802948) (lf 16980484317) (lf 14966579351)) (node (lf 3959808043) (lf 123709890928845) (lf 3293515) (lf 3959808043))) (node (node (lf 22541666164741) (lf 1581121) (lf 57731273498697) (lf 11274936360)) (node (lf 47832446984211) (lf 1925325) (lf 140203773485231) (lf 14227767375)) (node (lf 53330676293649) (lf 531476438915268630) (lf 141304358772929) (lf 53330676293649)) (node (lf 7449468967) (lf 69825364418591) (lf 3244399) (lf 7449468967))) (node (node (lf 110512261177481) (lf 1630403) (lf 7047028777) (lf 15033172022)) (node (lf 119307817394327) (lf 15906480325) (lf 974931) (lf 139654889193596)) (node (lf 2617548835) (lf 123709622493337) (lf 3326217) (lf 2617548835)) (node (lf 4362477609) (lf 436900847076114464) (lf 12885426183) (lf 4362477609))) (node (node (lf 1433759) (lf 125908377182341) (lf 16040943787) (lf 16912449594)) (node (lf 1302559) (lf 6510223433) (lf 8389615723) (lf 1302559)) (node (lf 56628540203047) (lf 68725718605853) (lf 3309863) (lf 56628540203047)) (node (lf 64875347238950) (lf 7181475939) (lf 17046683655) (lf 64875347238950)))) (node (node (node (lf 13221601413) (lf 69823350956087) (lf 4353900032388126785574) (lf 116558702215196)) (node (lf 15944596496389) (lf 468418346611163144) (lf 130307833233612) (lf 15301640259)) (node (lf 53328528793629) (lf 50583239688212) (lf 572024230805094494) (lf 53328528793629)) (node (lf 15704899755) (lf 139103053717709) (lf 3244369) (lf 15704899755))) (node (node (lf 40133852274697) (lf 35738289045536) (lf 7047274569) (lf 123156577386536)) (node (lf 118208171548823) (lf 1053962173398220994) (lf 7449976913) (lf 15301640271)) (node (lf 106113677910169) (lf 999917878962077846) (lf 3187075) (lf 106113677910169)) (node (lf 11745452199) (lf 140202833862875) (lf 3252619) (lf 11745452199))) (node (node (lf 5167620109) (lf 55531042054213) (lf 128108474212521) (lf 17046683702)) (node (lf 972865490711134344) (lf 647239) (lf 67078128943186) (lf 972865490711134344)) (node (lf 55528088969251) (lf 6376104027) (lf 3260687) (lf 55528088969251)) (node (lf 532529) (lf 123710025212121) (lf 13422362631) (lf 532529))) (node (node (lf 2214731785) (lf 56630687899719) (lf 8389501035) (lf 109964048269376)) (node (lf 6375612447) (lf 101553310987325458780586000) (lf 8523833435) (lf 6375612447)) (node (lf 95668787273862) (lf 68725987057741) (lf 3178821) (lf 95668787273862)) (node (lf 67624193450011) (lf 106993846205060452603936802) (lf 105563317338136) (lf 67624193450011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc8a36cc1df0475 0xea41ec46db84de 0xe041ee46dd86e2 0x8740fc46df85e6) (w 0x12ac20e46e18172 0x5cc0fb46e382ee 0xaee15d800a8dcb 0x164a373c4fb0a15)) (q (w 0x1415985430b7e 0x1bc03882348dd3 0x142a285428dd7 0x15042e1855a8a87) (w 0x8f22a2c00500d6 0x153c2b146ed826a 0x158e2c6854f80d6 0x1542377c4f103f5))) (q (q (w 0x1ac02485590b82 0x1bce1c4850c8de3 0x107237ac47b0a15 0xe9c28f46f782e6) (w 0x1bee22d84268df3 0x156c37ec5c30b21 0x148a37fc06b0566 0x117c0c84701844a)) (q (w 0x1c161ac80dc8e07 0x2a383c5330d11 0x1e2332c6650baa 0x2a35cc5e50d72) (w 0xdf418f46978d2e 0x1c2e183831a8e13 0xa9a386c1eb00f1 0x1c3e005825504ae)))) (q (q (q (w 0x1c461fa8435080d 0x142a389c4fb0a19 0x1c5e27a8715892a 0x146238cc2870685) (w 0x1e238dc47b06d6 0x2a38ec2310466 0x1442301c5c70c06 0xebc291471f892a)) (q (w 0x1c8e1d083248e43 0x14b2392c2250d21 0x1a3a393c5330782 0x16441594729841a) (w 0xd1e14383468b23 0x7e2395c4a9098d 0x80a396c4ed044a 0x134c292472f8a02))) (q (q (w 0xc1c19944d38a4e 0x11a423684028a4b 0x149e27a850a88d3 0x1cc6146845d0511) (w 0x7a4399c2fd09a1 0x1cde2e185408e6b 0xaca39cc3f50809 0xa9a29fc53f0b1e)) (q (w 0x8ea2c7c04f04e2 0x9dc208473b843e 0x9bc22c84108e7b 0x157c2dc857a8e7f) (w 0x52c0f6824a8af7 0x10e40b981848e83 0x101426c850a8e87 0x9401381fa8e8b))))) (q (q (q (q (w 0x1d2624786e68e8f 0x10aa372c4f10dc9 0xa7a3a5c28708b2 0x9e23a6c45505ee) (w 0x103c20882d7003a 0x10123a7c73d0322 0x143e287875189b2 0x7da3a9c2730821)) (q (w 0x16523aac1710442 0x168c2a4c2b30a92 0x1d5e0b1818a8b2b 0x9023acc45b081d) (w 0x97c18f475b83be 0x1c2e12f870a8ebb 0x1d7e20384dd0635 0x1d861fa848b0809))) (q (q (w 0x111e12f84470811 0xaca3b1c3f50805 0x84c36c45938b26 0x1d9e17b83dc8ecb) (w 0x9023b4c2130dc9 0x84c11d476b83ae 0x1dbe18383188edb 0x9023b0c4350ec1)) (q (w 0x49c3ad4771825e 0x1dd610686290ee7 0x1ac2cd85c10ab1 0x1dde0eb87708b37) (w 0x1dc23bcc3f50835 0x156c035477b83be 0x4a405a80cc8ab7 0x1dfe09483dc8efb)))) (q (q (q (w 0x7e23c0c27f083d 0x1e1605a878389e6 0x1e1e12c847b0825 0x15123b1c25f0ec5) (w 0xc623c4c0b1015a 0x164153478b89b6 0x1e3e27d87148f1b 0xc923c8c2f9053d)) (q (w 0x166415947938696 0x1e561c1850c8b33 0x16fc2aa479789f6 0x64e02c81928aab) (w 0x122c1c5bf0b05 0x148a29ec5c10a7a 0xea4198479989ea 0x11dc0cf479b861a))) (q (q (w 0x11de2ea8078833f 0x6422eac4f50a19 0xbdc268405180a2 0x1e7e18383348f3b) (w 0x14343d0c4db062d 0x1c360f6870c8f47 0x101a3d2c3690679 0xc5a189c4dd0626)) (q (w 0x3ac1d247a7860e 0x1ea60f98334874b 0x1aa2afc5b90abd 0xa1c1a2457b8af6) (w 0x15642e08570868b 0xc4c18b457180d6 0x1eb627a85088f57 0x11da3d7c05901c1)))))) (q (q (q (q (q (w 0x15f42d944778cd6 0x16ce00283ff0a9a 0x61a3d8c37b0a11 0x150400247b382e6) (w 0xacc37e85a68a83 0x1ed605a81fa8dfb 0x15a2117c57b045d 0x15ee05e80050e6e)) (q (w 0x1e322afc55f00d5 0x2d41994737850e 0xa1c212478d860e 0x1ee63c5850c8f6f) (w 0x67a3ddc3f50839 0x95c145419f8386 0xa2612b82888387 0xf22145c2570519))) (q (q (w 0xbac25e428d85d2 0x9ee12a827a8793 0x602174c2e90795 0xbc0bf4181805e) (w 0xbae17584ba82ff 0x30a060c02d0181 0xb9418240c3805a 0x9e612a827885cb)) (q (w 0xbfa05ec0250179 0xa414042ff85ba 0xa0e01482828503 0x112142c0290509) (w 0x8c02340458046 0x1260118048808f 0xeea134c24d04d1 0xb841dc430585c2)))) (q (q (q (w 0xeee17083bc8773 0x9aa1dec2e30965 0x94c1ff426b849a 0x5e601381788797) (w 0x5ea05dc0250175 0x164381417b804e 0x95e12b873087ff 0x163a259c4350e71)) (q (w 0x13c437144bb86b2 0x163e01186f0897b 0x1d3a370c4f30dc1 0x943c446e38012) (w 0x15362a680048de3 0x122a3c5470009 0x157403540058a96 0x15662ac806a8a97))) (q (q (w 0xaca035c56100d5 0x16c41e542b38b2e 0x15762e085a48797 0x15922acc5c10ab1) (w 0x170c2c045618b86 0x15062e185408acb 0xf2a2c0c5c30b21 0x16fc2c543cb8b86)) (q (w 0x15ae2df856a8b17 0x151a2bac5bf0ae9 0x16b42c245478b72 0x162d680048b0b) (w 0xaca035c5ad00d5 0x15f42ab42b38b5a 0x15be2be856e8aaf 0x15322bcc57d0af1))))) (q (q (q (q (w 0x954005454d8afa 0xad615a800a84ab 0x2a15cc2b90015 0x18cc005457d8d2a) (w 0x165e350800a8b23 0x2a2d2c6190015 0x19f400545ad8d4a 0x16e6325800a8b63)) (q (w 0x2a2dfc6a90015 0x2415f400b8d3a 0xafe2ee82be8013 0xa0a140c24f0501) (w 0x93c1424283849e 0xa0616f8280850b 0xa12141c2df0505 0xb9c0e1428585be))) (q (q (w 0xa2617382888387 0x15f2145c2e70515 0x178c15f457d8bc2 0x95e1738256857f) (w 0x165a173c5cd0b21 0x17242d245918bde 0x16962f885ac8b2f 0x16c22d6c5e50d2d)) (q (w 0x17442dc45b18bb2 0x16fe2fa85be8b73 0x1e32005c5eb0015 0x95419445c189e6) (w 0x3641a680c28b87 0x13dc2c945c981c2 0x144428583770716 0x178e1fc84de8bbb)))) (q (q (q (w 0xca22f2c3f709bd 0x1bfa2f5c2db05ae 0x30a2f7c1d508fe 0x12d421241138226) (w 0x186627681f68be3 0x9e2319c48b09a1 0x192e208840f05ae 0xa1233ec1df09a1)) (q (w 0x61a2b1c2df0ac6 0x62234ac16d02ba 0x1a5e37881710396 0x151234ec16d0de1) (w 0x5c434e46a1832e 0xec0b1801a8d3b 0x1a96052805d04c2 0x8ea354c0430e99))) (q (q (w 0xbcc37f470383ae 0x1ce624584468e63 0xc623a6c0090b61 0x79c0c5474f8616) (w 0x76402d81aa8f13 0x6641fe815a8f1b 0x10c22a818a82b7 0xf409980d28f7b)) (q (w 0xeac1d986fe8267 0x1f0600486648f7f 0x1f0e2a5858b0505 0x1f1627484a90a41) (w 0xa6a275c4eb0e41 0xbbc3df472184fa 0x13ac32a47c785f2 0x1f2e28087c48f93))))))) (q (q (q (q (q (q (w 0xc623e6c50109d5 0x16e23e7c0a106fa 0x188a3e8c6510012 0x1012311c135024e) (w 0x86427547d382ca 0x8c06747d58a02 0x242cb47d7804a 0x1f6e18387ce8fb3)) (q (w 0x148a3a6c6830e99 0xdb418c47dd8452 0xfdc20247df8612 0x13a428f447d88fa) (w 0x2417347e18952 0x1f9625184268fc7 0x160231cc6390fc5 0x1f8e23e840904ca))) (q (q (w 0x140411384ad0a41 0x14041d987dc844f 0x94412984de8fcf 0xb8c170851e8fd3) (w 0x4ee2b8813a8fd7 0x1fb607e80ff0a45 0xc6418d82c704d5 0x156c2bf85410616)) (q (w 0x41c3ee47ef8ab2 0xeac1b347dd8a02 0xc623f8c30906da 0x8ea3f9c30906be) (w 0xc6a0e8c1d1042a 0xd9a10ac251049a 0xc2407383750fe6 0xc64163831a86cf)))) (q (q (q (w 0x1fde0ed84c88feb 0x1fe6179837907a9 0x6123fdc1db0311 0x122c26447fd82ca) (w 0x200609a876a8fff 0x200e16e82e107b5 0x11f22f1c5e304d5 0x4d4401480582ca)) (q (w 0x201e08082049007 0x133a404c5bb0779 0x1a42405c2dd05c6 0x14e436847078e0e) (w 0x83430b45398a6a 0x107a407c20b101b 0x864381481187fa 0x61400881889027))) (q (q (w 0x2056097823c8023 0x33240bc12d07b9 0x57c2024819820a 0x206e105866082bf) (w 0x2076116822b0ab5 0x34a40fc4e50a49 0x16fa410c03d024a 0xbfa411c6c30012)) (q (w 0x132426881b70b36 0x26c05580cc8b37 0x1f8c24485808157 0x88c0fc47e388fa) (w 0x7dc34e81f8904b 0x5740b68184904f 0x1d5e01b87569053 0x106a415c8290a86))))) (q (q (q (q (w 0x4d43ad482d894a 0x1a7c2f686fe905f 0x85437f48318d7e 0x123c28547d78fae) (w 0x20d622c840e9067 0x131a0afc3f902bd 0x173a41bc2dd05c6 0x93418b45cf8e8e)) (q (w 0xb841ea483984a2 0x1234284483b85ba 0x16541c6483d870a 0x16562538520871b) (w 0x90214ec0430539 0x12c429041318262 0x20fe18483168963 0x1d7a420c2250a41))) (q (q (w 0x622421c26702ce 0xfe42a141f383e6 0x137420f48458b26 0x21260588824908f) (w 0x812425c3f70805 0x13ec37940f981f2 0x6dc0d981848de7 0x85c07c823c909b)) (q (w 0x3ec08383d881f3 0x213e1c487b8842f 0x1fc2428c37b0a19 0x8842a5485381ce) (w 0x8943e648558446 0x11b623684de90af 0x11ac074856f0b31 0x81404b8203040a)))) (q (q (q (w 0x100c26e8316812f 0x15be0e2817e81d3 0x1bfa42cc4950fa5 0x216e18f87df04b6) (w 0x154a42ec2090c29 0x1d0a42fc2690aca 0x152a3a1c16503b6 0x34a1dac593076a)) (q (w 0x164a430c037013e 0xa6a431c2810b16 0x140433b44bf897e 0x15042c4828090cb) (w 0x4142b680bc90cf 0x151e0fd81f70a8e 0x21a610e81230479 0x21ae32284fb0cb9))) (q (q (w 0xc9a436c27704a9 0xe9c1a0486f86b2 0x21b419348718152 0x21ce25e86f090db) (w 0x21d617b8455099d 0xc9a398c2fd0e61 0x13fc28f487784e2 0x21ee1ca832490f3)) (q (w 0xcfa43ec4dd0835 0x13fc37f487f8152 0x134c27e87be9103 0x37a441c4a90f8a) (w 0xcc2442c1890066 0x13f44404887860e 0x222617b83da9103 0x1422445c2590805)))))) (q (q (q (q (q (w 0x12a43bc488d89b2 0xa7a3bcc43309d2 0x1bfa447c43d04fe 0x142a448c4ad094e) (w 0x17bc37f889389ee 0x11fc449489583aa 0x224e12c832888ff 0x1bfa44bc4d90805)) (q (w 0x30a44cc3b10752 0x4dc120489b822e 0x4dc37f41e383c6 0x8ec12088690436) (w 0x227e27c850c913b 0xb0437f48a186de 0x7ce0f980d09147 0x33c04d80a30a81))) (q (q (w 0x2d413f879e914b 0x13c43da48a789e2 0x30608b80c09153 0x45e0b8816d0a89) (w 0x17ba2a2c5a70609 0x46412545ef891a 0x144427c85ee9157 0xdfc44a45ef8a1a)) (q (w 0x17be10e85ef06de 0xf6a423c8470661 0x142a456c08300fe 0x20c26848af912e) (w 0x15bc3db48b18102 0x43406e456f8e96 0x15fc134410d81c2 0x97c3af453d8a7a)))) (q (q (q (w 0xdc41d583d48e97 0x227e1bb889e86e3 0xf52422c3f71089 0x137420148b385ee) (w 0x1e2c28448b58636 0x1174143842c916f 0x138410f8522885b 0x187630e87d89173)) (q (w 0x6523ecc4f50f29 0x93418e405780ae 0x8940fe48bb84a2 0x156c1d98522917b) (w 0x1f2a45fc4ed103a 0x77c34248c1844a 0x23160ef86869187 0x149a463c20d0c25))) (q (q (w 0xb5413d48c9891e 0xc9a465c327064a 0xdac288488b9116 0x12940cd8472919b) (w 0x233e27a851e88e7 0x1e0621b83f50f01 0x128217cc2f907b5 0xc414448d188ea)) (q (w 0x234e24385088513 0x235624581cf0991 0x218a028c45f00a1 0x15a431c3af0756) (w 0x21f419a405783da 0x21c04284cc83db 0x10f413f81ec90fb 0x14c06180de83db))))) (q (q (q (q (w 0x5cc45448d780de 0xbdc21e829a91b3 0x236e1378326887b 0x20b246ec10d0185) (w 0x15342c685990502 0x70a416c3090616 0xc414541c38062 0x95e01882568517)) (q (w 0x1c1a3e0c66b0f81 0xa42b145398a72 0x1c1e27f87f08ac7 0x1d8a3f8c4ed1179) (w 0x14144294437886e 0x15be22c856e8ec7 0x14f2028c0510dc5 0xb84431453d849a))) (q (q (w 0x1efe17087be8dc7 0xed21b3c50506cd 0x9c08b43b585c2 0x214e1708898822f) (w 0x2242398c2dd0e61 0xb843e3486385c6 0x166e405859a8f8f 0x1fba42dc8bb10b5)) (q (w 0x7a444a47ef842a 0x22461bd85d483d3 0x1e42371c24f0dc5 0x9c2cd4895807e) (w 0x226602980d88b37 0x4e23f2c16b0fc9 0x6e428f45718ae2 0x97c45a48bb8a46)))) (q (q (q (w 0xca246fc44b117b 0x26c3a748e184ee 0x210e05188428e9f 0x1e4230cc2250c31) (w 0x115435847918082 0x1f2432b44558892 0x1f2627a84ea8d63 0x7da471c59d05fd)) (q (w 0x2b40fd44d589aa 0x7340ee855a91cb 0x77437f48e78b02 0x23ae04981fa91d3) (w 0x1602476c25f0811 0xd3419e44af895e 0x23c60b981f491df 0x1cea479c2131029))) (q (q (w 0x4a41ec473b83ca 0x23de0ed818491eb 0x22da361c20b0d85 0x19aa45bc0a10712) (w 0xe2c28848f98e92 0x123428848fb891a 0x23fe13f833091fb 0x3e4286836303d1)) (q (w 0x21b207cc2050476 0x23e43614901869a 0x23e62a6858c8d87 0x133a481c2fd102d) (w 0x1d9433549058106 0x194636186830ca2 0xe841ca839f0c39 0xf6416183da8c3b)))))))) (q (q (q (q (q (q (q (w 0x9ce13982548cd7 0x1e2341c4490809 0x194438e40798ca2 0x2632880088d87) (w 0xeea328c6510e19 0xcf2386c3dd06be 0x13bc32a40c18182 0x196c27986ca8e3b)) (q (w 0x1b2c278871c8d97 0x1c761cf874c8d97 0xd0a483c10501a1 0x952484c02d0062) (w 0x242e13b8275057e 0xa6a486c0090015 0xe7c486490f858e 0x243624d8412873f))) (q (q (w 0x12e42178257084d 0x24460a2807884af 0x75610d81d50475 0x38405f805300f1) (w 0x9cc153491381b6 0x116c1a9828700b2 0x245600e88ca84e7 0x245e0a5813f00f1)) (q (w 0xf6204bc807012d 0x1eac3ae48078246 0x1f5430a475d84be 0xb7c3e147ab8c42) (w 0x24661d788868f87 0x246e08e812b0a95 0x214217cc12d05f1 0x204c33b491d89f6)))) (q (q (q (w 0x1a12409c5d50c86 0x247e106868f1122 0xcda490c2110e05 0x15c2491c0250052) (w 0xebc198492580fe 0x249e12782510d32 0x8f2494c20d0f55 0x2244347492b879e)) (q (w 0x244609e8910925b 0x24be029814501b1 0x24bc06c813d00f1 0x2241ed492f809a) (w 0xfd421c88589263 0x1c761ca871c90b3 0x1f82499c02b01b9 0x1d9a49ac41d09b2))) (q (q (w 0x864322493786fa 0x24ee3818939843e 0x18ec448820d0c85 0x224432e463b9276) (w 0x18ec48f493d8ca6 0x247e28088b88c77 0x101a232c4650855 0x2dc08b493f84ce)) (q (w 0x24b24a0c1f703f2 0x2144984943901e 0x24c64a18684810b 0x18fe31f873b0d11) (w 0x195a2b8c0870ae1 0x18ee31d863f8c7e 0x22e247cc8f90505 0x7c13d494389ea))))) (q (q (q (q (w 0x19543ea8644803f 0x1f5639d834d04f7 0x18f432183af1285 0xd3410687d50c56) (w 0x89433047d58c76 0x1a3c4a2c7c91287 0x1f543238687041a 0x18ee31f863b069a)) (q (w 0x1cec3eac7770c25 0x9401381f4928f 0x252e3d085209293 0x8f24a3c63b128d) (w 0x253e315894d843e 0x18ec4a38611025e 0x1a1449b867e928f 0x1344248886292a3))) (q (q (w 0x175c33d81db10ea 0x115c45983ab12a7 0x47c45983d10cfe 0xdf433f8951025a) (w 0x25024a8c6850c2e 0xc6400b812d023e 0xebc18387a707b2 0x1a044a883530d0e)) (q (w 0x185c1be86470cf6 0xdf445949418d0a 0x185a4aac6850c2e 0x254a49bc685126e) (w 0xeac49b812d07a2 0x8b430b845712aa 0x147a1e8c6471282 0x20743e18707095e)))) (q (q (q (w 0xb0409680ed1102 0x24641ec83d50632 0x1a1c1d783070f4e 0x8ac1e8867f06a6) (w 0x19ec3408941045a 0x185c1be86470bae 0x18ec4a3862f0d0a 0x12be052876e87a3)) (q (w 0x22021e8c3d10c7d 0x2e40fb81b70702 0x1e0c27584d31166 0x19fc4a183af05f2) (w 0x175c32386170d0e 0x18ec4a386810cf6 0xbe61e8834d06b2 0x18fa1cfc395073d))) (q (q (w 0x231c49e42f985f2 0x18ee0db81f687a3 0xd161a280a903f1 0x1e6440ec8651171) (w 0x8f41e78799843e 0x11a409c21f1026 0x83440948658022 0x59c49f481387a2)) (q (w 0xcfc13e841e9233 0x77411f49378152 0x1cec308493d826e 0x1ddc1e8c81307a2) (w 0xf461e8812f129e 0x5cc3dd47779262 0xc5c0b888a28f77 0x13fc0fb812d023e)))))) (q (q (q (q (q (w 0xf641ea84db09fa 0x24da409c37d0a46 0x5cc22088f109aa 0x1a341a289509147) (w 0xe9c1d786871146 0x175c33d86811026 0x250c34280eb0c8e 0x9f443f43458c8e)) (q (w 0x5cc22084210dde 0x18bc1a287769027 0x2f21a2c2f907a2 0x22021e8c3070616) (w 0x134c29184ad0ff2 0x218c44085208eef 0x21fe25489348ff3 0x228e192836b0ba9))) (q (q (w 0x87c2ea892b1171 0x1c8c3ea492b89ea 0x1f561a282f90e76 0x87c39188150c21) (w 0xd1417c87d50c56 0x1cec451865c8c23 0x1cee308834505f2 0x184439d88a30c85)) (q (w 0x1cc2308c34505f2 0x1b8426983db036e 0x22e427e84ff03ee 0x1a1a39dc3af043e) (w 0x21c429147d5928a 0x1984438c5010e5a 0x191c17c89430c8e 0x1cc41ea48a38c22)))) (q (q (q (w 0x13fc0fb836b02e2 0x13ac19280b909fa 0xebc2eb867b0f06 0xbe445186871286) (w 0x18443178647068a 0xd1612c840885f3 0x1846221827f108d 0x231a17cc2f90c7d)) (q (w 0x191c31fc939102a 0xb8c17084d2908f 0x6dc00b894a9147 0x15b42b0855f014e) (w 0x228c04980bd0ad2 0x15b40db855e8ac3 0xc6426d83d10a42 0x7dc2b0c8a30ac2))) (q (q (w 0x87c4a48217127a 0x22e41e7891e9173 0x22e611e812f0c2a 0x1cb411e812f0c29) (w 0x31410688b9043e 0x187a45cc32d043e 0x231e10f820d102a 0x8fc48fc08907b9)) (q (w 0x4dc3bb4931826e 0x25241d7873b0dc2 0x201a09bc21f1146 0x15840fc46e18766) (w 0x9343d3456183ee 0x20542b04137826e 0x252409b86e11262 0x22e43d54137843e))))) (q (q (q (q (w 0x83410f823d025e 0x3b442d4561908e 0xdf43e383dd025a 0x10b43e2868c81db) (w 0x1a040b580ed0cfe 0x128c29185d70cf6 0xbd440b40ed8a42 0x15a42b685810abe)) (q (w 0x31407687f1017a 0xdf42eb867b0d02 0x1f9c34382250a02 0x1cbc0cb819b01ca) (w 0x8942808763040a 0x8943e68661101e 0x211c17c85610cc2 0x1a14463884681db))) (q (q (w 0xf3c09b40ed81da 0x197410f823d0f32 0x55209bc0c51122 0xbd6070810d011e) (w 0x4de07681371259 0x194c342892b0d91 0x24a2076c0ed026e 0x253209bc0ed069a)) (q (w 0x9ec09b83cf825e 0x95209bc0ed069a 0x9ee070802b009a 0x652088c11105d1) (w 0xbd40c681c30846 0x242412a80d510ee 0x9ec088833d0682 0x1c8c1938325072a)))) (q (q (q (w 0x8341e787aa81ab 0xbe409b80d50c7e 0x3cc107411181da 0xd34193832504f6) (w 0x13d449c86b0826f 0xebc40e427b8cba 0x4dc13d892b0d9a 0x44607682f90222)) (q (w 0x11a213dc45b0821 0x1f3434342e98896 0xbd21e7c34d05eb 0x198411283cf01aa) (w 0xbe407681110c8e 0x1a3c09b87d481ab 0x3b4088864701aa 0x1d9433840d585f2))) (q (q (w 0x354076c6570d12 0x106020811681ab 0x83431488f30cf1 0x35432f86910da2) (w 0x11fc474889c8223 0x227409bc1cd10d2 0x144427b84f90932 0x1b1435585f70a1a)) (q (w 0x44436b865f0da2 0x1db20e6c0d50d22 0x1aac2fb8679026e 0x7341bf836f0d8a) (w 0x1a4408886d70cbe 0x227206ac0d50da2 0x9a2088c86911ce 0x155c2d041378b06))))))) (q (q (q (q (q (q (w 0x1b6410c85fc839b 0xbe6227875c85eb 0xf3e30c87e50a41 0x10b61fa84390fa5) (w 0x1432227c1650ec1 0xc1c47f446986e6 0x93c129841a8ac3 0xe1c13283168bef)) (q (w 0x1a260ef87fe8c7f 0x1740b480390035 0x8c01381888037 0xee62d783b88d57) (w 0x100a358c0430311 0xbfa368c24d04a6 0x1422370c047039a 0x2492391c3850926))) (q (q (w 0x86433b473b8046 0x28406642198476 0x4ac120475d824e 0x133c16282fe8ec3) (w 0x114c0c447638992 0x9c2e581e50eef 0x137418e40278046 0x1e6649c86d8863b)) (q (w 0x7a0dfc1bf02fd 0xe641cf401f85b2 0xe7e0a5889885b3 0x1f0a3c0c4ef0f01) (w 0x13bc2b047ab8052 0x1cde1a987368ac3 0x24ba21cc4390f75 0x140c23947bb800e)))) (q (q (q (w 0x7b627781ec88e7 0x21fa3e1c2531089 0xb742b847cd89d2 0x184627786108ae3) (w 0x1fe200dc2630035 0x135c41642639146 0x1cde22e873689af 0x11ca21cc4f10871)) (q (w 0x27c00d44738902 0x1f5627888128037 0x7e226bc30709ad 0x5c40fb41018202) (w 0x3ee07d81f88fcb 0x1ef23f8c7650c29 0x14043f447bd82ca 0x15e42de47f98cc6))) (q (q (w 0x16402688ca8af3 0x204e08980f4900f 0xcaa020c03b0081 0xc34198481584ee) (w 0x8c14f430d86be 0x13b41e740238052 0x205e1fd841a879f 0x81240ec2cd0719)) (q (w 0x1bc2416c50101c6 0x7dc0fc817702ea 0x211e0038602908b 0x1cba41fc373107d) (w 0x1f0c20341998332 0x1fac27a86c090d3 0x11a627c84688fd7 0x152243bc38511f9))))) (q (q (q (q (w 0x1e8c41c84f70592 0x21fe234850d0a22 0x1442249c4930a21 0xa5c17f4899891e) (w 0x18c0dc84cd0992 0x1a642f386fe852f 0x179e2728886899b 0x21dc0ef81310dfd)) (q (w 0x19a42e9846908fe 0x191410d821d0cc6 0x123c26441318e92 0x190638a86408cd3) (w 0x2062266c6bb0999 0x2314120469981fa 0x1c9c41786709033 0x4c410886770cde))) (q (q (w 0x84c098865c910f 0x5bc0ad4887910e 0x11243fe415b82ba 0x1ff6184831882df) (w 0x1c9c3ad820d0c45 0x2062311c8870422 0x188c1068621024e 0x19da311c237110e)) (q (w 0x206632e87278426 0x1dcc30948878262 0x2d43ae86149147 0x221c10688a30426) (w 0x84c32b46158c46 0x1dd436b46238ce2 0x1b6430a87990262 0x22f438d831e8263)))) (q (q (q (w 0x8d230ac44b04be 0xc54434410f821e 0xe3232bc37906da 0x10f4351471b8586) (w 0x10f6127824d0d26 0x1b3216dc2db0941 0x17bc37646a3816a 0x77609a824103ba)) (q (w 0x1e122f7c2130f09 0xbec13146ed8e4e 0x3f4483426385e2 0x9fc21f841e85f7) (w 0xd5c070472789ca 0x3e627d80f88ebb 0x143423583631039 0x13ec2858203040a))) (q (q (w 0x16fc42c82e686c7 0x19ca173c5a50b22 0x1b52235c6750e22 0x1a2a2d2c6d30e22) (w 0x1c4634786610f1e 0x1c7c3394775847a 0x190240ec50d09f6 0x1906316864309f6)) (q (w 0x5943a2c4950e89 0x1c9c33a4859889a 0x136427d866f0cce 0x84c38148698a16) (w 0x1d1432c8673110f 0x197444386768e8b 0x1c4432084550e8a 0x18b43a4864288ab)))))) (q (q (q (q (q (w 0x17b435f81108e8b 0xdbc3f484950cb2 0x207427d850b08fe 0xdbe365846b0b4a) (w 0x1af4367862306c5 0x11ac388836f0d36 0x3d408980d886c7 0x17d43a4866481eb)) (q (w 0x95e0be82568227 0x170c48888130f75 0x1b40f8818c86df 0x95c1b7802b005e) (w 0x1dac32041f18412 0x1a2c0b2862e84af 0x172408c825706df 0x5fc2e18077003a))) (q (q (w 0x7c422a8465005e 0x834104834d0512 0x3d20bfc329003e 0xb9c00e82570232) (w 0x7c600f845506de 0x95e015804d0b85 0xd8c40c81a310d1 0x71429883a70cd6)) (q (w 0x844311818d02d6 0xc4412087750392 0x8243dd820d01d6 0x16443c785be8347) (w 0x1c4410681a30cca 0x46406b820d0412 0x5fc0f8825701ea 0x8241a68357003e)))) (q (q (q (w 0x7e1948259041a 0x7c13b811304a9 0x24ca00fc329041a 0x237406e40d7805a) (w 0x7e00f832481eb 0x147c26981b11101 0x5be0ed816e8227 0xccc19880b90f55)) (q (w 0xcc405b88f882ff 0x1df20d1c307103e 0x129440b41f18142 0xb9e072854284af) (w 0x132426884ab0ae1 0x814081852286c7 0x130429341038452 0x13d427085210476))) (q (q (w 0x11962c1859e88ab 0x11ae0f381d30dfd 0x1622260c4430d61 0x1eac141803d114a) (w 0x5b40b981710212 0xcd42e081fb0f0a 0xcda291c0b5060e 0x13ec26f45918762)) (q (w 0x188e28088408b4b 0x622320c22510e1 0xb2c204466b83ce 0xc8a165c4970356) (w 0xafe15f800904aa 0x18bc346842d0d15 0x18bc3a1868c8d37 0x1d82358c68b0c8e))))) (q (q (q (q (w 0x227c47d86ff03d2 0x41405e41e988fe 0x1a8205ec1fb03ee 0x81439780e301ca) (w 0x9dc20946a18a02 0x150401d829e8d7b 0x1e4437f855b05de 0xa7e1c188988077)) (q (w 0x1b2e0ae81630dd1 0x64602c845d0321 0x7ec0dc80b70075 0xec41fe83fb09aa) (w 0x1844393879b0842 0x115c272817304fe 0x18463a486608077 0x2bc47c47118d1e))) (q (q (w 0x1cea3b0c3330662 0x6140c580fd036a 0x1a5434b41b58476 0x13e41e9871a8d2f) (w 0x11fc285851109a2 0x8a4416471b891e 0x1cee1be877e8453 0x23523bac11f07b1)) (q (w 0xe2444c477f895a 0xeec11584b08f37 0x15fc2ae85590a7e 0x2c400982c104d6) (w 0xf6439d82990106 0x33438487df0f16 0xdf427380a101a6 0x123c37386748963)))) (q (q (q (w 0x33229fc20b0daa 0x1c0208dc0b10236 0x8ac3f2455d8a02 0x1b560ed87568aff) (w 0x1a3432d87650ce9 0x1c6c3b5453f8a7e 0x19d61a683248cb7 0x1322346c04d0329)) (q (w 0x1dd2089c8630226 0x1640ca470186fa 0x1d5e019818c8e77 0x9022b8c21d0ae1) (w 0x15e41de41b5836a 0x1dae1ab80d68af3 0x3323bac20d0b2d 0x17d23c5c0b10242))) (q (q (w 0x7c41bd8597041a 0x17a41b583250b5a 0x35c42385d11212 0x165a0f8c0070016) (w 0x82433285f50f2e 0x2c3ddc0070416 0x1fa62ec87e5800e 0x1b4409c21308ed)) (q (w 0x7e42e8807500e6 0x35c42380b50fd2 0x17623f4c5d109ce 0xf643ddc1350f76) (w 0xc4016833f074e 0x2c06b884703e2 0xc63f485e9000e 0x35e25980190805))))))))) (q (q (q (q (q (q (q (q (w 0x17d20f8c445099d 0x1eec00547e98416 0x1eca3ddc847000e 0x204c11e47b38086) (w 0x174403a807300da 0x1f9400385b10f76 0x554079801e847b 0x1b4015802d01b2)) (q (w 0x354018835900e6 0x174427387e5047a 0x6140408186803f 0xac01680d88063) (w 0x1c3ba4081828e 0x29c43f856681ab 0x17d406285e10126 0x29e2fa837b0f72))) (q (q (w 0x1e8a079c7b90be9 0x51e00f85ad06f6 0x1c00580d50bea 0x29c00b80f28acf) (w 0xdec11e81f90ace 0x3542fa801f0b5a 0x174427380070016 0x1c0a3800a814f)) (q (w 0x1bfc11c891e81e7 0x144427b82c9113a 0x874079885108d2 0x842d880a70436) (w 0xdec2e885db0bc2 0x7c2d680d50bea 0x165c04080070016 0x362005c007047a)))) (q (q (q (w 0x1b4015802d02aa 0x2c075823d00e6 0x6342e6400b8fca 0x84c3b687030392) (w 0xbc01580070cca 0x1bcc2cb401f8ba2 0x82c10486650bea 0x7e003801f0bb2)) (q (w 0x1ae400583491211 0x1b403a8073003e 0xb60a7875c8043 0x139c19984db1065) (w 0x1ae40168847016a 0x1b403a8073003e 0x17a42e8802b0016 0xe2c37e402f8042))) (q (q (w 0x11fc44f850d060a 0x165c39684fb1092 0x178400382090cca 0x139c01785d10bb6) (w 0xb442380b5079a 0x1cc00f86b90bb2 0xac005806d00ea 0x1fa401085e90ba2)) (q (w 0x17bc23b40078bb2 0x17a4036807500e6 0x1e2e880070042 0x2c003876b0b8d) (w 0x1d4039801f0d72 0x1054231400780da 0x7e20a81c28017 0xa2a010c41508c1))))) (q (q (q (q (w 0x109429f402b882a 0xbe215853e805b 0x14fa036c4270a7d 0x10bc29f40738852) (w 0x20620a818080eb 0x14fa053c41505d5 0x117429f40d588b2 0x51e22d853e81e7)) (q (w 0x14fa0c0c4b50a7d 0xa1c29f41c38972 0x8f6211853e8473 0x14fa0bec17d0a7d) (w 0x1cfc29f42878e32 0xbae2f8853e8517 0x14fa182c8350a7d 0x1edc29f44238ade))) (q (q (w 0xd1e1a3853e884b 0x14fa213c7370a7d 0x9cc29f44298df6 0x9ee13d853e84e7) (w 0x10f21e7c3cf0a7d 0x64429f442b882a 0x10be20a869a8323 0x14fa20ac4150d61)) (q (w 0x3041a1443d8eb2 0x187447985b88183 0xaec09885ad05b2 0xaec2e187c1000e) (w 0x4c42d682b50572 0xdac38942b5800e 0x4c42d685c30cca 0xad42df42bb800e)))) (q (q (q (w 0x1fb41ec42b58576 0x1a5c06742bb8766 0x204216cc8210086 0x59422344598502) (w 0x11761c1851088b7 0x1e2230c37b0a21 0x1c3614079800e 0x11de003870e88c7)) (q (w 0x95215cc0070571 0x1c4364255800e 0x12e60038650896b 0x244a29fc0071201) (w 0x1c48b4567800e 0x9ce00382728adf 0x1e2003c0070b85 0x2d4396408f811e))) (q (q (w 0x170e10586ce8b5b 0x3b2143c34b050d 0xe2446940ed8b86 0x171e11287c48b87) (w 0x19c22e6c3890a21 0x123c076850b09f6 0x117c3a940ed81da 0x641c481368ba3)) (q (w 0x101428888fb0bba 0x111428584d90806 0x114c098865a826f 0x119417f45d983b6) (w 0x152a232c2c104d2 0x176e4158189007a 0xa6a1e7c225079d 0xb8c46745dd84be)))))) (q (q (q (q (q (w 0xdec41d45e185c2 0xbe11c802e8bd3 0x3b22f7c0090af9 0x14dc076435586aa) (w 0x14ce29980ec8a6f 0x3b21ccc39901d9 0xf7c076435786ae 0x5260a480ec87bf)) (q (w 0x3b21cdc39b01d9 0xe7407643018602 0xe5e1cb80ec873b 0x3b21e0c3c101d9) (w 0xf1407643bf877e 0xf0e1e180ec878b 0x3b21f0c3e101d9 0xf9407643038606))) (q (q (w 0xf9e1f380ec87cb 0x3b21adc35b01d9 0xd44076434f869e 0xd261a480ec86a3) (w 0x3b21f1c3e301d9 0xe44076414f829e 0xfa61f480ec8723 0x3b21c9c39301d9)) (q (w 0x50407641438286 0x5460a880ec8283 0x3b20a6c14d01d9 0xfac07643f387e6) (w 0xfb61f680ec87d7 0x3b21f7c3ef01d9 0xf3414640ed87e2 0xe8e1e683a2851b)))) (q (q (q (w 0xd720aac3cd02a9 0x13b42ae435d879a 0xfc62768622879b 0x4022aec4ef11fd) (w 0x13b42bf410189da 0x110e22187b28aff 0x40a07dc0fd01f5 0x6c414b41038a02)) (q (w 0x5fe279817e852f 0x4da2f8c4f11089 0x13cc0d14137890e 0x12c609484b08347) (w 0xfca089c8370225 0x181a1f9c35b029e 0x17d61ac83551006 0xc941b583d50731))) (q (q (w 0x1a042fa82e105ba 0xb7c2f345f58416 0x9b42f7461d85c2 0xcf417582a7078e) (w 0x13c30e84cd0472 0x1a403380650afa 0x1b1415882af0556 0x17d435b81310c0e)) (q (w 0x1afa136c20b0d02 0x7c631b81e503e2 0xd4c153c61d0d75 0x1adc098860704da) (w 0x9b610586810bea 0x9b410587990d01 0xbae1cc832484db 0x9b407980d503e1))))) (q (q (q (q (w 0x82c34082e305ba 0x11440ef880a83e3 0xb7422585dc84db 0x9b4340457d85be) (w 0x7c60f886ad0416 0x133a136c61d0d6d 0xb8c16e843b03be 0x7c60f8820b0d02)) (q (w 0x2461f6809107d5 0x13d42eec4e10a3d 0xb8636082e105c6 0x1ab22f0c5e10d89) (w 0x17be21d828b08a2 0x17be2f784450d7d 0xb8c16e848f098d 0x17be2f781f10d82))) (q (q (w 0xb7414d8787098d 0x17822fac2e305be 0x131a2f0c6c10782 0xb8c16e8487088a) (w 0x1afc16ec1f10d82 0x1946273864e8c47 0x1b042f785e90d6d 0x11442fa465b83e2)) (q (w 0x1942be88310beb 0xabc155806900ce 0x15f62f786b70562 0xffa332c2390679) (w 0x1f54210863702d6 0xb8c16f86650876 0x181c1ad82dd1062 0x187426683c10262)))) (q (q (q (w 0xaac15785ef0d6e 0xac4032806900ce 0x1ab432d853b0c9e 0x194434081f10afa) (w 0x18763f586c48a77 0x194432d853b0a6e 0x17bc136453b83e2 0x19461e0833c84db)) (q (w 0x7c436085e9069e 0x133411c85ef0d6e 0x19c15582af04da 0x9b6158806500d2) (w 0x7c413682e10d89 0x139c0f887ea84db 0x9b42fa86ac85c3 0x544076426d8c46))) (q (q (w 0x2fc25c44cd8606 0x1640a780df0496 0x14b436245e9869e 0xb8629d864f05c2) (w 0x17d622081730841 0x133417084630c39 0x9b4271853b03e2 0x6ec04042e1869e)) (q (w 0x16422f83ff032a 0x1adc09886070c6e 0xb84340826d0bde 0x193c16e88310bea) (w 0x19c03282e305be 0xac415782ab00d2 0x1ab2032c26d09c6 0x7c42f080650afa))))))) (q (q (q (q (q (q (w 0x1adc153826d09c6 0x95a032c65b0bde 0x169c2c585810502 0x133a033c0650b52) (w 0x1d32034c4ab039e 0x114431a40818f32 0x215c0b6857a832b 0x163a0b6c6190e5a)) (q (w 0x19437841f180ca 0xa9e032854a84db 0x1a72155c0650b25 0x1942ac42af80ca) (w 0x1ae032806a8563 0x157a16ec0650ab5 0x1942a742df80ca 0xb8e032859885c3))) (q (q (w 0x1522231c0650b01 0x19415944ab80ca 0x14ee03287d68567 0xe322a4c0650fc5) (w 0x19437f438d80ca 0x153e03287ee8a97 0x4ea2acc065104d 0x19442a413b80ca)) (q (w 0x157e03288728ab7 0x25a2bdc06510b5 0x19444e409780ca 0x45e03281168afb) (w 0x22fa2c0c0651105 0x19426b458f80ca 0x164e032891a89af 0x1f0a117c065045d)))) (q (q (q (w 0x194440459980ca 0x44603281108bc3 0x17c2020c0650081 0x19437445ef80ca) (w 0x77603281dc8be3 0x3e22fac0650cad 0x19436540f980ca 0x7a603281e88c0f)) (q (w 0x11aa30ec0650d41 0x19401d446b80ca 0x6d603281b48077 0x12c2311c0650e35) (w 0x19416c44b180ca 0x4de032813685b3 0x176a2ecc0650bb1 0x1fc09d406580ca))) (q (q (w 0x176e251802c80ff 0xc3c1d88543054d 0x223c19a83370072 0x7a201cc27f05ee) (w 0x123c26486230372 0x1220f4c24101fa 0x2454193462390be 0x13d43e2463581c2)) (q (w 0x193e1e0852c8c6f 0x58c0e581d904d9 0x10c22184c10d2a 0x144325465782e6) (w 0x1a0a028c14707fe 0xffe243850909b2 0x196e0a1815100f1 0x22c4009829908c9))))) (q (q (q (q (w 0x76c0c5840909a2 0xa66222848b02ca 0x39607280e70be1 0x230c11d82130ca5) (w 0x1d2436444658d0a 0x382232c4650416 0x15942c742438486 0xbf400984d904d2)) (q (w 0x1f4c20482f705e6 0xa642bf84d10316 0x76c0b284450916 0x9a42c285ba8b1f) (w 0xbdc1798013077a 0x62c42688050812 0x122c14c84d10992 0x1d0c0ed8165088a))) (q (q (w 0x19b22c7c58f0b0b 0x9f403a446588ca 0xe7428c466582d6 0xfb416880ec8cdb) (w 0x17be03d85ee8ce3 0x50e0a183c301d9 0x38408681bb011d 0x104400e868d00a2)) (q (w 0x7a411d401d828e 0x79c01a818a811f 0x6ee1cc8518806b 0xf0e10587650d21) (w 0x19e41e187490dad 0x125444b43c38cbe 0x170e225825f0b86 0x100c052809d0b31)))) (q (q (q (w 0x19e60b085f08cbf 0xc2418580a50626 0xb8a189c317063e 0xc5c2a68375070e) (w 0x13741fc8015013a 0x100c45e84091096 0x19e2340c44b04be 0x10da33cc4970906)) (q (w 0xfd412f841b097e 0x82c36b441b84fe 0x19ae01e866a897f 0x1a4613688a505b9) (w 0x246234bc56f01c1 0xc760528267063a 0xa9c136858b08b1 0x132a22cc0b50162))) (q (q (w 0x76c260469b877a 0x1a8625585aa8d3b 0x1fe066807f019d 0x1342042c3af0109) (w 0xf542c48463059a 0x13f419887310506 0x13ac04284db09fe 0x1841d7832d124e)) (q (w 0x21e04383d480c3 0x150c0ab81590349 0xaac2d1838f04c2 0x1f415082c70956) (w 0x18404288ad025a 0x1cc21880b70f92 0xf6c0b584a304fa 0xcc420c873107aa)))))) (q (q (q (q (q (w 0x2e40fb81b709b6 0x249c26984fd0f06 0x13ac27f8949065a 0x5e2030c3af09ce) (w 0xa8402080450006 0x17842a88577058e 0x184158806b02fe 0x1cc398843107aa)) (q (w 0x5ac0db827d0832 0x13f425181f70662 0x2e405b84db09fe 0x249c3c184eb09a6) (w 0xebc19684e71292 0xd6407040038f0a 0x21c1ec404180b2 0x89410f881a80c3))) (q (q (w 0x217433040738006 0xc112821f00fb 0xc1128676810b 0xe04287d900e6) (w 0x1eba039c21f08a9 0xc0c076408586b6 0x50403c4087829a 0xb1414d4141829a)) (q (w 0xd24328414d8592 0x56635e800682af 0x37a0d2c48708b9 0x107210fc05906b6) (w 0x98625487c509b2 0x982141c1990c39 0x152a130c4e30876 0x1512158c0e701c6)))) (q (q (q (w 0x1fd43f982c788c6 0xe3e1a483248663 0x17602e805b0505 0x157423180b30a89) (w 0x2ce13f830d066a 0x131a141c3490645 0x12a43bc84030522 0x154070432387ea)) (q (w 0x110437b43af86b6 0x540c3441d89ce 0x13e4155400f801e 0xe9c2ae401589ee) (w 0x212c1fa83bc8863 0x176c26344558806 0x158a205c47b0816 0xa8414d803f0832))) (q (q (w 0x6dc22582e90f8e 0xfe1e6861907e2 0xa6e3e683a70fa9 0x84c285848d01f1) (w 0x4c0c540f989f6 0x4041d9810a85d3 0x21943bb41018162 0x5dc10d84d48217)) (q (w 0x95c2f84419897a 0x5fe429817e88bb 0x48e091821d047d 0x11b210ec21b0c75) (w 0x1114457423f88de 0x15434b446d890e 0x1236094876688df 0x40204bc0970e59))))) (q (q (q (q (w 0x64a080c121045a 0x5cc14d412182fa 0x68a0c9c4530952 0x14041e741a38752) (w 0xf3e0be818c8537 0x194a269c1db0c65 0xaaa275c6c70006 0x120424886e310f2)) (q (w 0xb8411685808903 0x1cac264808905e6 0xa042c6858b0902 0x78439942f38952) (w 0x964080803e8903 0x19d433f83290bfe 0x175c00186870f26 0xb9c2db403f8cf6))) (q (q (w 0x73c0d083bd040e 0x19fc17b84d1098e 0x175c29c800704e2 0x1342003c3290cf6) (w 0x684073867f04c6 0x1cbc113820506aa 0x1c112803f0206 0x5840b484d907ea)) (q (w 0x964204884b0806 0x191c27383250652 0x175c40d848b088a 0x145410686170cf6) (w 0xca413b85b0800f 0x144c28a8158807f 0x12d2003c0070d16 0x40620985190642)))) (q (q (q (w 0x146201fc517007d 0x5cc47b4103800e 0xfc28a810082b3 0xc5a01fc03f0206) (w 0x392080c30906ea 0x40e28082050332 0xc4a0ccc3490c81 0x120c225825f1072)) (q (w 0xc242f84207892e 0xc5a113c3170616 0xd7c1ed427186da 0xd941b083d485cf) (w 0xb9e17383dc8627 0xc8630483490c15 0x203a1b0c3490679 0x99426b4365846e))) (q (q (w 0xa9a241c3f504be 0x5dc01c44d78b16 0x13bc45480b502ea 0x9b201cc27f112a) (w 0x13c437b86ef07fa 0xe142cc417582e6 0x18416e41778136 0x89439744f19176)) (q (w 0x26c34c807e8a27 0x1c8c1c483730be2 0x2284088407f9086 0x4462308499090a) (w 0x136426d87a90e4d 0x92a242c27f09ce 0x1e7224cc14f0a6e 0xfec239451588a2)))))))) (q (q (q (q (q (q (q (w 0xecc3c882e088e7 0x1b9c45080968767 0x175204bc22509f6 0x18d204bc09706fe) (w 0x131a1bfc351029e 0x17f20d9c4d10366 0xd5436d45178eca 0x154606a87528a8b)) (q (w 0x17fa17ac2f50bfd 0x145e2fd820b0a2e 0xbca2b1c1db0ffd 0xfd42768779097a) (w 0x160623d87f685e7 0x17e22d1c4d90a19 0x168c1c185b78412 0xe0e105860d083a))) (q (q (w 0x161c13582c91119 0xc5c00788eb0a9a 0x13742e286010632 0x42135c28f09ce) (w 0xa0405b85f108d6 0xdcc1c284630b12 0x1714300828f04d6 0x152a135c4e703f6)) (q (w 0xa4c0c481b103b2 0x15a405e80930636 0x4141b9838508c6 0x1104372817303f6) (w 0x151a049c27f09ce 0x24c18c800f11d6 0x139c220817304fe 0x24c13586048127)))) (q (q (q (w 0xff426e85c50c02 0x5cc0fd810507f6 0x24e27384410dca 0x2f617f82e10b41) (w 0x132416180890362 0xa3c247888d098e 0x1be430740898b8a 0x182c19081570faa)) (q (w 0x1824044860504fe 0x41413e83830126 0x136437281fb0842 0x82c3068439083a) (w 0x2260b9844109ce 0x2242ff87690bf9 0x7cc0d8826c8113 0x24e06480c7001e))) (q (q (w 0x31e260801110cd 0x23940fd80b503b6 0x1a7c0b9844109ce 0x139c21083fd0bda) (w 0x1d0c20e81730882 0x19ac00881748193 0x7940b984190bee 0xb84007813283e7)) (q (w 0x3e2c4858d0a82 0x1a72064c0c90111 0x64c35a413382e6 0x7c35781570692) (w 0x4ce1cc81330a8a 0xa0405881d309ad 0x1bbc1fe8029018e 0x23942fb841d0842))))) (q (q (q (q (w 0x11040b9866b09ce 0x192c00681748053 0xa3c260800b03a6 0x139c09980290bee) (w 0x5cc33580c90306 0x1bba005c4410112 0x2240b980290cae 0x2e00586a70882)) (q (w 0x13142a583770a11 0x5d400c82a105e2 0x24c06981d30276 0xfec02184c10886) (w 0x9405884d907fa 0x1074372866b0052 0x139c0f986ef0bee 0x22400581730882))) (q (q (w 0x3c32b82808017 0x2c41fe80c70362 0x107421086e5004a 0x139c47286ef0bee) (w 0x236400581730882 0x236c00f400b8112 0x19ca007c34d0686 0x10e4105868b0426)) (q (w 0xb342a540198dca 0x142c450850d03c6 0x9427385f70436 0x13640b986ef020a) (w 0x1104372841d07f6 0xa621c80190da6 0x1a2c3ca82090c49 0x10e400c86d30052)))) (q (q (q (w 0x104a00cc41d09b2 0xa61be831704b2 0xfc2c08685101e 0x107426e84410416) (w 0x11042c040898032 0x1c1401987fa8127 0x3c366803b0d66 0x189c04980290d92)) (q (w 0x2c044868f0412 0x2a401284e70bee 0x137422081730dde 0x13644198019083a) (w 0x155c0854019883a 0x133c14082fd0b1a 0x1c341ed402990ea 0x3140eb80288067))) (q (q (w 0x5cc27384210016 0xa9a014c4410032 0x440c48543115a 0x2dc19781e50113) (w 0xff400c821b0052 0x10843728025020a 0x139c37785f7083a 0x241200cc1730882)) (q (w 0x7343b1402583ce 0x9426782950216 0x110427381db0842 0x6400580c502e6) (w 0x2e0b984410ff6 0x18a200cc2130e49 0xd5c06d40258412 0x1052014c465029e)))))) (q (q (q (q (q (w 0xa4342868f007e 0x14dc34740298306 0x72444240938a72 0x1584359849906b6) (w 0x11040a7820b0d9a 0x7ec0548029074e 0x24c29783c109ce 0x1da40b986190e92)) (q (w 0x1b94108800b0946 0x17c1c380f0818f 0x61444286070232 0x137c28281ff03b6) (w 0x179c33f841706b6 0x2dc1838561047e 0xf04063867b0d0e 0x24c29783a70052))) (q (q (w 0x1da400584a30882 0x1b9410885cf0c32 0x139c0b981fb0152 0x12fc00c40298e92) (w 0x1b940b986190052 0x1ca430b40298e92 0x1d2401480c70193 0xa406484bf0ed2)) (q (w 0x1d240b986190ed2 0x31e351860c8053 0x2d4049864f0d0d 0x3c610885ff0032) (w 0x14bc1e0820b018d 0x139c0fd86190126 0x1d2401480f1097e 0x18643b4800b0946)))) (q (q (q (w 0x844273817303f6 0xbdc17340298dca 0x19ac36f84590a96 0x21840948173094a) (w 0x183435380938252 0x7ec3aa800b0416 0x1b9411185cf02e6 0x139c22080290f2e)) (q (w 0x17fc33d8092818f 0x1da40058441018e 0x173c0b981fb0eaa 0xa4372822309ce) (w 0x4600884588127 0x19ac1ed88890986 0x32c3fd40c782e6 0x3c60b984410197))) (q (q (w 0x4161278253083d 0x1d5400580f1018d 0x110408285cf03f6 0x31e01484e702e6) (w 0x31c078c3a70a61 0x1b94108800b0946 0x4ce105860c818f 0x1da406385b70bfd)) (q (w 0xbdc00840938126 0x5cc33581050986 0x4406580328023 0x2c33582df0b56) (w 0x1b9411185cf0eaa 0x139c0fd80b50882 0x5cc30c80930c1e 0x1e5c01240118052))))) (q (q (q (q (w 0x640b980290c32 0xeec03040258dca 0x15b42b582df0b52 0x1dbc3ef831907a2) (w 0x1b9410580188127 0x5cc30c80250dae 0xd6401d86b28033 0x1b4c00784b50d9a)) (q (w 0x173c364815902ca 0x5cc08281fb0152 0x3e27384410f2e 0x150c04481d90ab5) (w 0x96111816302ba 0x76c0c2803f06dd 0x1a140b984410306 0x4400787690416))) (q (q (w 0x3c4012400f8052 0x1d5425181db030a 0x41437282110b9e 0x23ac00c800b02e6) (w 0x314007837d0126 0x1b9411180290022 0x1d5430c81fb0b9e 0x3e27381730882)) (q (w 0x3c00cc80d0e21 0xa8c00f40258ed2 0xd341a180dd064e 0x1c1402785968113) (w 0x224310803b0c36 0x7ec05485cf0c3e 0x139c2208173020a 0x4400780250412)))) (q (q (q (w 0x247431340118052 0x9410580110412 0x1652007c029001e 0x178c2a1401189fa) (w 0xa9c2b28017012a 0x1f7c13888b300c2 0x12b438382bb09e2 0x13fc15684e10a3e)) (q (w 0xc9a00bc3090756 0x12ec23b402584aa 0xa611c805901e6 0x6340c780590041) (w 0x1dc09f85668043 0xfb416882e48077 0x1dba030c0ed009f 0x71c05340778142))) (q (q (w 0x150c17d82a68113 0x58c47881d90396 0x110c32b84c10d2a 0x192049c1730086) (w 0x7ec058826d03b2 0x5cc47281630372 0x2d4140406582ba 0x19426a81f5083e)) (q (w 0x58c0ae85410b12 0x7ea032c17311ca 0xc4426803708b2 0x2c0498065030e) (w 0x139c0b9844111ca 0xde01e87888063 0xf618c84dd0fa5 0x180a032c2390d0d))))))) (q (q (q (q (q (q (w 0x28c3af4093856a 0xfe4113409584ce 0x1d7c20384890bea 0x120a051c47d0812) (w 0x4c42fd40a784ce 0xc62058c6470ca6 0x2092063c30b013a 0xf9c15240cb842e)) (q (w 0xd6c02c808504b2 0xc1c20d867f062e 0xae1b5832d0056 0x3c630681310d91) (w 0x2be05780990199 0x1f2082c1070775 0x4fe247813b8dce 0x55e1b28627046e))) (q (q (w 0x1182083c107058d 0x1fc43094159891e 0x17920abc1570c2e 0x1ac404415d8a06) (w 0x5d60d185f080d7 0x11da0c6c04d01c1 0x21f20c7c0f300b2 0x16ec09c8063077a)) (q (w 0x12ac15980fd0ae6 0x11fc11d824108c2 0x123c0ef846910ee 0x75c22981e88273) (w 0xb0c48741938e06 0xcd20d1c30d071a 0x77c0474107820e 0x14f20e5c43b011f)))) (q (q (q (w 0x1014201816902c2 0x1c6038846e839b 0x102a0ecc26f10dd 0x1b320f1c2590e42) (w 0x5ea0f3c60d0f0a 0x2134402815f0af2 0x7a6245816502de 0x113424a83890a1d)) (q (w 0x8343b9815683e7 0x68e13f81a283eb 0x63a0fdc39b02ad 0x7c4067418f86a6) (w 0x5260a48156819f 0x1a020ffc0030c79 0x1d243164207840e 0x18b43b2862a8427))) (q (q (w 0x83e075820e8447 0x1d12113c1610a85 0x88c11fc62f0416 0x9ae3cc86468447) (w 0x38406c83391135 0x1d32138c04d04df 0xafa13ec393073a 0x22aa14ac39906ae)) (q (w 0x65c15842a38392 0xd9a152c203040a 0xe1c16742ad8142 0x5041a885668563) (w 0xace0b486788283 0x101400d830f044d 0x3c4347422789be 0x127424d829481e3))))) (q (q (q (q (w 0xc32e42958376 0xd5c25a42b58d9a 0xafe0df84788577 0x30a104c20902ad) (w 0x15415480df0472 0xc9202ac06f0606 0xb0e1ab80df8722 0xa200bc36d002d)) (q (w 0xf041e1402986b2 0xb041628408858f 0x83610681568583 0xf0a162c5330785) (w 0x123c35942cd877e 0xb4626784c905ee 0x11e217dc3570655 0xd6c043430b8936))) (q (q (w 0xc3627a8520810f 0x158a187c0130c45 0x112426943178892 0x3ee27680fa8633) (w 0x16ca18dc4530fed 0x13cc3da432184a6 0x35e1fa80d68657 0x148a0ccc4ed0331)) (q (w 0x854198432f89e6 0x42e229810a842b 0x2ca198c9230ec1 0x14d41e140b389de) (w 0x70e0e183c28673 0xf0a1a1c3c70785 0x8cc1e142318462 0xd4e25b83c28467)))) (q (q (q (w 0xf0a0c0c1810785 0xf141e143658a6e 0xdb629783c286cf 0xf0a1b9c52b0785) (w 0x14a41e143778a5a 0xe1629883c28707 0x55a1c6c51b0791 0x5140ab439b8742)) (q (w 0x4f609e8156828b 0xe8a0a9c0eb02a5 0x3ac0aa415781d6 0x9fc12b80b281d7) (w 0xe0c04483768167 0xc1c3d583348113 0x95e1a9838282ab 0xe0c03a82c70511))) (q (q (w 0xe9c1c143358302 0x11d416d439d8946 0xe8e16680888743 0xd1e1d380a9068d) (w 0x167c3f680ab0a85 0x57c16082ff0b36 0x76c0b783190ea2 0xdc421848b0e72)) (q (w 0x2ae0b2844d09c2 0xbfe1a482c70681 0x1a2c1d5c25f08d9 0x17c12e82ce877b) (w 0x1e202fc4970702 0x1972118c2330462 0x921c0c6430016 0x961c883570012)))))) (q (q (q (q (q (w 0x190c369845b0d65 0x1acc05088de877f 0xd821e0c60d0da6 0x41c2ae4361858e) (w 0x13e4272827f04ba 0xe0a083c4db09ee 0x49c0fd425d858e 0xf0e0988464824f)) (q (w 0x15ba1e2c3110531 0x15442df41218242 0x1114369843b078f 0x1aca1e4c4510d66) (w 0x7ba1e8c6d3078e 0xf6e1b9824b0386 0x604016825d0511 0x1d21f3c40f0942))) (q (q (w 0x197215fc181057e 0x19ca1fdc6770eca 0x23841fd874908da 0x314049832904b2) (w 0x24e0fa813108ca 0xdca0fac6eb06ed 0x6760ce819f0382 0x4c42328135024d)) (q (w 0xdda049c0930eb6 0xbbc02f4127858e 0x67e273865c80bf 0x15f20e0c7530b7d) (w 0x1e8c27b82c903ca 0x11a41bd885108c2 0xbbe3a486728593 0x1962203c36b1131)))) (q (q (q (w 0x822205c6730eca 0x12a43344415853e 0xd6403844178876 0x7f411087aa80e3) (w 0x3dc06c80a90f3e 0x64425c824702d6 0x1b4a07bc0590e76 0x102c34582ef0416)) (q (w 0x7f611883768323 0x6d2110c4750849 0x1114111816503ae 0x4fe0628191027e) (w 0x62c26888b10dc1 0x1134204826504ce 0x122c1df41b583ca 0xa3c0da42ef8322))) (q (q (w 0x122c0b280c505de 0x4fc34782990322 0x190a0dac20d0322 0x4fe09f81b5041a) (w 0x1134259815f0661 0x145c30641b589ca 0x1564157807e85df 0x20a40c2884d100a)) (q (w 0x7a442184e7006e 0x125425983ff0ea2 0xde22681650cd2 0x19ec2eb81db0532) (w 0x32409f85ff0322 0xbbc098829880ff 0x1fc09f819110b2 0xdbc1ff407f8446))))) (q (q (q (q (w 0x119403f83890322 0xd0209fc191078a 0x54a0c2c0cd0152 0x1a6a0a9c3ed0122) (w 0x16d402380630106 0x2743fe40638aa6 0x18c2a4854106ea 0x2014204815f0026)) (q (w 0x1134223842d0316 0x314031c48b02ca 0xabe0ed867b0bae 0x20842a488e30995) (w 0x1dbc1ba832f03d2 0x994245842d088e 0x59422680a10ebe 0x9f408a8152865f))) (q (q (w 0xd3c1bb8181067e 0x1a1c163825d0472 0x111c216867f065e 0x19ec2eb82af0a2e) (w 0xb1424581db02ca 0x11341a282fa82a7 0x11941cc848b02ca 0x160c1da42af82a6)) (q (w 0x65c26e82690662 0x201420482cb02be 0x1e340d386d50fa6 0x1a1c21784e50f7a) (w 0x594226867b0bae 0x145c1c781910916 0x11941cc881b055e 0x4fc34781db02a6)))) (q (q (q (w 0x1c7a09fc19100fe 0xc0424f41538712 0x9a61088372834f 0x113434484a30e06) (w 0x18a157c13f0322 0x1a9c2f981e50262 0x1fc15782c502a6 0x1fe0c88465027e)) (q (w 0x124a012c3970049 0xf140c8413f8716 0x21203fc22300fe 0x139c32341e58292) (w 0x5041f48256855f 0x3d40708025058e 0x961ab8807064a 0x7961de81e50cfd))) (q (q (w 0x7941c48207026d 0x79633d85d70322 0x45410f425780fe 0xddc0e3810f046a) (w 0x37208ac2c704ba 0xd6c1d383330152 0xe0a06ec30700b2 0x9f4015821f8302)) (q (w 0xe0a015c445055e 0xfac169849f08ea 0x1a1c06e802b0a32 0x1a0433f835b022a) (w 0x95c347848b041a 0xabc0c8867b0bae 0x1a3a015c46500fe 0xac03f82c503ca)))))))))) (q (q (q (q (q (w 0x9403f402b88ca 0x5da015c02b004b 0x237c074840302d2 0x112c24a883f088e) (w 0x28410640dd84be 0x37434782c50c2a 0x125409d40dd8bae 0x83408ac1910d1e)) (q (w 0x37433d81368277 0x49425e853a82ef 0x61423381810b32 0xdac13e874f0ffa) (w 0x284222811b0bae 0x43c1f64185858e 0x9741bb81c7030a 0x61632382c7069e))) (q (q (w 0x119c28c81a707dd 0xe9c10a836b0232 0xc1c2e0876f019a 0x19fc0c28687016a) (w 0x99c132811b01ba 0x1114323848b116a 0x64401585ff0142 0x4ec0bb868f058a)) (q (w 0x119401585ff0322 0xcac14b817881bb 0x1a1c2ce8785020e 0xa0c23181610aea) (w 0x13dc3a8801506d6 0x4fc288825909f2 0x111409b846d0e2a 0x5634784950cf6)))) (q (q (q (w 0x17fc03f81830322 0x4ec06e802b0c8e 0x784092808a820f 0x156c149829100b6) (w 0x136c26e82270806 0x16e05a8333066e 0x84402d83a706ed 0xe3c343881b0f0a)) (q (w 0x17fc33d85d70cfe 0x4ec32384e70056 0x3740dd847b0732 0x16e0c88107088a) (w 0x41c02d835505d5 0xb1400a405b81ba 0x191c06e813b00b6 0x17fc03f81830322))) (q (q (w 0x86c2b840158056 0x177c36c82410cfa 0x52404283ab0c9a 0x4c40ef844502a6) (w 0x5403f8191092a 0x16e3b286768057 0xae00a802b07f5 0x177c34980f90ccd)) (q (w 0xac232407f8c9a 0x1c5427d85fc8057 0x644232813105de 0x197a015c0150056) (w 0xc1c38581010c7e 0x9a411d408b84be 0x111434484a303be 0xac0c88015058a))))) (q (q (q (q (w 0x23a012c0250057 0xac1888015088a 0x1714300860d0322 0x9600a8093004a) (w 0x23e1cc83570649 0x83404787730a2d 0x5600a802b004a 0x30a012c23107b5)) (q (w 0x36c037807106fe 0xfca015c14f06ae 0x6041b940718606 0x406104801481bb) (w 0xf140b281f308c9 0x18b2083c1010322 0x41e0c881070f1e 0xfb418082cd1045))) (q (q (w 0x53c1b2835b07e6 0x17cc03186c8824b 0x6440ed81010d4e 0x92031c1070c86) (w 0xd943a180630056 0x540a781910c86 0x642015c10705de 0xac32e822310b2)) (q (w 0x18e1a784cc8057 0x174c32280370b1d 0x1b9c0ed82370cc6 0x6440158015092a) (w 0xbfc36440378446 0x7e40b380950152 0x1ec3c286cd0ab2 0x113435382110462)))) (q (w 0x13740da407b89ce 0x122c36a87bd0d06 0x1b34226816503b6 0x64435383a7058e) (w 0x41e01580370c86 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,69825498636343),(2,14942159955973048942596),(3,1157564206750892096),(4,128657491853445),(5,60480052191273),(7,56628808704041),(8,69826908086334),(10,125357211500640),(11,4685909893919564906502),(12,12885426204),(13,454903696485195781),(14,69218973121233402782064742),(15,13423403111),(16,8412508024065846616167),(17,57179973951495),(18,77378373655241427061293158),(19,11274821639),(20,7933059328927998353510),(21,9298185926232087724056),(22,130857454583910),(23,1044953324540182630),(24,3800326546998895517702),(25,105785658232683075817701406),(26,468396903650959365),(27,9298185926232087961696),(28,2109625643747527700349786674896902),(29,7969961819876625735833),(30,32644834507276464907690004),(31,1139536614101876800),(32,959377232891216025),(34,9740061028098951421956),(35,9740205143287027277828),(36,9740205152083120300036),(39,633892403467038114794095902816),(40,8449563641799851057254),(42,574469467638987415222617948256),(43,1044945627421941905),(45,138546787131447),(46,38385830022237820393988102),(47,454916893846347805),(48,77379443782592475635515488),(49,77379443778089427978559584),(50,7416487439517048553536),(51,7119417956166879413181154668904514),(52,57181517512751),(53,311994441502579271313374969862),(54,130857454321766),(56,77379369928058337626300512),(57,69827377504311),(58,130855172620390),(59,414379000178384921),(60,11678236816),(61,41874596845209535514442316671380430873),(62,4295442460),(63,109959551975489),(64,1053962173263904895),(66,905316444572688480),(67,9445732875367754113120),(68,1153050162366496871),(69,267426484283586282527807217670),(71,139102516355168),(72,9445732885817342435424),(73,532505),(74,3837377677625611460613),(75,38388006895668355383353372),(81,17282012708759934970547346048739753988),(83,2109625644956379778025767290814470),(85,314467298897589563618234671110),(87,391830761713639443),(88,116561118691382),(89,1405107578066669211977185711996571610190987289),(93,10256632915856673923090),(94,237708971094869592689223008262),(96,118761685827736),(97,14362591383),(99,50583239368723),(100,105561438289948),(101,4353868501140803870751),(103,1460447394036899638902293786656772),(106,128108474212454),(107,486445941273698309),(110,1153050709974827110),(111,120411020501088),(114,2150123604822501335320604474130436),(116,3984965149814021595204),(117,7084274890715557535773),(118,9445732883617782431840),(120,1135023667216056444),(121,128106594902118),(122,118761618350216),(123,21194015228916614949455458594408235903045616459792),(124,4611983291740882132998),(125,69822679621663),(128,125352782069788),(129,2576128485924116466610877944086532),(130,12913288357382577635351),(131,9298185956471476306016),(133,79791760641907464358526992),(134,118757927362696),(135,105565935485089),(136,37782510914149717935316998),(137,172883050699532324084148913799870445387782),(138,1135032463308357660),(139,163424709428498568361369796612),(141,247715023881969684),(144,574464933872088021575065084006),(145,436884901674221599),(146,5111746642556943044004445141565536),(147,1153039714858549344),(152,5704785945),(153,106113073643544),(156,311998672595297419729609916440),(158,88521357598748),(160,968369588738924640),(161,77379222417164391754752096),(162,88520954880028),(163,128108473950310),(166,490949539156009030),(167,106113677860960),(168,106113677795424),(170,2393576899296184174997034198286352),(171,9298154428527721324573),(172,8389402709),(173,56628808589347),(174,531483586680471611),(175,486445941138989091),(182,172879560624070758934241969925280336232452),(183,6778331174),(186,9683585817366372338850920081747791491992215666692),(189,10847144912193109418018),(190,96218610196582),(191,1182078346846480990967247469579196805022875654),(192,131407411134566),(198,972870438983245957),(199,7933005268139209949286),(200,1867876),(201,4612064357084333154310),(202,109962437926952),(204,7933059288241168408631),(206,17181270142),(207,16912449655),(209,160630891567252748335546459586648802344988),(210,68726255525917),(217,59380607877167),(223,11476992167),(224,1135034664815763580),(225,131403384602726),(229,4612149935372925149190),(230,2190757759251544650335470863138822),(232,35738087710761),(234,4362526767),(236,125908377215129),(238,37782510828580774588129286),(241,71637304308218845618372681),(243,9298122867041077018679),(244,38085258963475625641689129),(246,495452589698654230),(248,21762362033678585266511876),(250,1153043563283619966),(253,121510329843740),(254,1153043563350720638),(255,7895963138110584709160),(259,30528771529025054149156870),(260,1581084),(262,2072604),(263,16913006621),(265,11275313192),(266,311992929976338367799290478612),(267,53332488216599),(268,1134976933407760432),(270,531485783287586863),(271,1153050712122310758),(272,8744815164408538407014),(273,1376296),(275,36264869882361362900187306999186433810715698733062),(276,69822948040733),(279,158475367750253137817556353030),(280,106115691053182),(281,106115691176062),(284,118210990497894),(286,128106460668006),(287,11274813480),(289,972883635203154056),(298,1613956),(302,1153052360919990368),(304,69825901084710),(305,21103887980272460892195515005181083654),(309,12885942326),(310,163424709612943488351884935172),(311,122606285168776),(312,1004395636374839429),(313,8449577170191120539750),(316,954875284611965060),(317,125907236102246),(320,179226167279687),(322,179227241136199),(323,968391031363125350),(324,14362935495),(325,125908377215078),(326,1004422578033639521),(330,77380587539281739945025632),(332,55531780341801),(333,1044904939383906359),(334,3837251568591855493145),(335,8389402653),(337,1153027620230012961),(338,2474716437905858114491141687738374),(339,1783450743219552262),(341,1783483732595408962),(342,409874299294556185),(343,12885876800),(344,32644133436417824291790860),(345,32946955232161787170406406),(346,1135024762365378657),(348,1794180),(349,125908376821856),(351,8707921657566266900582),(352,468429892020183076),(353,120410818682976),(354,141304223744096),(355,122609975935072),(356,309514329408714489326117134342),(358,122610244370528),(360,9298059793555207757872),(364,2109551357974814739763668157890564),(365,138554371817693),(366,1765436344710070278),(367,1805968741356404742),(368,1841997538375368710),(369,1837526928123854914),(370,114912656949392),(371,53332421509152),(372,3837233542096906125317),(375,10201563160),(377,21103604058730496304861333066420248582),(378,105563317854232),(380,3726656680789190975524),(383,968391027940376672),(386,129757741654118),(389,1139541563380900010),(390,572025880072536126),(391,25390246441303525526994953),(393,67626475413584),(395,7382802473),(396,6778650665),(397,7382859817),(398,31435797966661145585754117),(400,262474119626695481120495026180),(401,4685959440663499808841),(410,77379923325862104066211936),(412,141304224292990),(417,122610245099646),(419,968384427649130519),(420,119311441764448),(423,119311441666144),(424,119311441272928),(425,131407411535998),(426,119311307448416),(427,119311307055200),(429,119310501748832),(430,977398781112287329),(432,968391031161602144),(433,17946687568739808141420639915704778758),(434,141300197212256),(435,122606217838688),(438,1153052361390276734),(440,572010485097562141),(441,140753461821566),(443,140752388079742),(448,1134999473396498535),(449,140753462083710),(450,130856783429758),(454,131407344418943),(455,120960709206112),(456,121510733455456),(457,139103053766752),(459,121510330736736),(460,139103053717600),(461,139103053717532),(462,140745944981599),(463,869287647083937937),(464,138554506059997),(465,9445786928457074925664),(466,9298154428528259072029),(471,905311496300535904),(473,67959357408044335892045904457857572870),(476,15052975561944064507934),(477,12913288357382577635358),(480,623990695950931937216267198493),(481,14227611673),(483,1135033013668642918),(484,16912449641),(485,14499618279578013556770),(486,69825297080375),(487,792729753027149926),(488,1134975282664210504),(495,122610379333728),(496,122610378874976),(497,122610110439520),(498,122609573568608),(499,5192920850440774525467580198338656),(502,9445732885817342558304),(503,9445732885816805687392),(504,69826370822199),(509,16912449601),(511,563005484932866084),(515,1810557),(522,12953034849),(523,69827377815600),(529,1031442525658087526),(530,1071984269093052518),(531,7933005282983690838118),(532,1071982616738316390),(533,109958075785283),(536,1004359347591594057),(539,486445391383535689),(542,129757741391974),(547,486444290798067748),(551,6913040425),(554,906210194015879852349821845550),(558,160630559239939200016427400420168933883908),(560,68726725288021),(561,1769972933713297474),(562,1736788),(566,8389435460),(569,7181492283),(574,58830852235300),(575,1024107),(576,59380608016401),(578,4538362960727824130103),(582,436899746289000473),(599,414379000178384901),(600,2028481146727829771642927361236998),(601,59380540940324),(604,106114751733918),(606,468430992672481327),(618,54429986775078),(629,963886877013450836),(649,69822948237354),(650,59380138057776),(651,16979787800),(658,531476438915391510),(659,8523849836),(668,1157564200911634496),(671,125908511531161),(672,14499438098204019703812),(673,14647012050793696116740),(674,1031445275242733664),(677,262470491963644309505084358662),(679,16617074130405028361817667588107321348),(680,125907571351654),(682,3252489),(687,17282053276049279475056317852958195716),(688,463922444504834121),(693,3252503),(695,106114550341785),(701,17614238565688349123615164721960976390),(703,69822679736361),(704,130299510718505),(706,567509084023480361),(709,3252551),(711,454909745544110086),(712,4353868498392762802198),(713,14610114065644726231046),(716,30529029805961730265759748),(722,563014831184691259),(726,572004985391734809),(728,12885983296),(732,1081398),(735,16912515196),(736,423386199433338905),(737,563005484463366173),(739,572024229798043703),(740,959354692164591752),(742,68726725189661),(743,966663),(744,125907571646597),(748,4611983291739673952281),(750,69827176546398),(756,633890287293379403890761605216),(757,15906545869),(759,43827361287581155708837892),(760,262470491963644302907209203716),(776,12885925952),(794,8412688192242479005849),(795,69827377815614),(796,1053962173263708200),(813,106114550341728),(818,130848729391143),(820,68726859563056),(822,1153060608667132000),(824,9445732883617581105248),(826,120960709206169),(830,59380607877185),(832,32644723754743981976821766),(836,60480119676993),(838,1044931881915850885),(840,115706971999730732094931335204995917201412),(848,1580821749363736642),(850,382846103252606981),(852,436889300727308313),(853,57177826205703),(862,129757741752453),(872,59380608049219),(874,57177356312581),(877,1031445275444158665),(878,436899197472735261),(879,53331481591837),(880,237708971094869580593655521284),(883,8389492795),(885,12886466705),(886,9297717507336526290969),(890,15905824890),(896,436900846605951005),(900,436895897662758932),(904,16913006656),(906,8389607525),(907,8523849829),(910,9335106465120168443968),(911,8389435484),(915,463924643527991334),(918,69822948237334),(922,486445940870750225),(924,55531042054180),(926,127558718496901),(928,9445602264932320223377),(931,7919296519),(932,1024059),(933,3837377677628094578708),(934,1053962173263904832),(936,554002134774620196),(938,531457195314110505),(939,96768366002185),(941,532512),(946,4362559543),(947,53332488560672),(950,35738087776304),(951,50583374045204),(952,53330676416541),(953,4362313753),(957,6510092317),(958,3579060193705750372372),(959,69825968513071),(960,463926292795432998),(962,47832917008409),(965,436879402505281556),(968,3837359656632314044433),(971,68725986779165),(972,1040449),(973,8389304349),(975,531472590490353686),(976,67626139820100),(978,995415928669397190),(979,50583374045252),(981,3763460089245669244944),(982,69827377856604),(984,563017030879158357),(991,2576128492272046993798200480104454),(992,128657491853370),(994,69827176489022),(997,69825901084731),(999,436895898602283033),(1000,128657491853366),(1001,486445941139456041),(1005,436896998315237401),(1006,572022027821768727),(1007,53332421550100),(1008,69827176489054),(1011,572022030372134943),(1020,8523792451),(1024,53330676359193),(1026,58830852235305),(1027,8412688192240398573705),(1031,16979066908),(1034,1031445275444158597),(1036,138546787131455),(1037,16979066938),(1039,51682885672982),(1040,184663529318678545),(1041,1135035763589218428),(1044,468404601037856803),(1047,6510092313),(1052,6174711875),(1054,68727664713805),(1060,531457195313979417),(1063,68725181227028),(1064,68727664812117),(1077,16912441398),(1079,117111478845593),(1085,139102919524565),(1091,35738087776297),(1092,53332622778400),(1093,7969952765943764263010),(1096,69827377766485),(1097,14765695045),(1100,1024092),(1103,8389353501),(1107,3800421139085892444185),(1112,59380607361033),(1115,563009332753702937),(1120,69825901060151),(1124,1040509),(1126,14832083052),(1128,138554506059980),(1130,60480119676975),(1131,7969957303082254803089),(1135,486444290798067732),(1136,125908847075461),(1142,3984965149813551734820),(1143,999917329072046233),(1145,436884901942714397),(1146,436900847075696665),(1149,8389238813),(1153,53332488200209),(1157,1053968221517553861),(1158,139103993372868),(1168,12818325545),(1180,8523358271),(1181,8523358249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482593,get4 s2482593 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482593 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd9432e807b06ed 0xdc08381910c86 0x13a015c0150056 0x1d041a881430bd2) (w 0x7b406e4037829e 0x5441ab88d6809f 0x41e3a485fc80f7 0x12542e6846500f6)) (q (w 0x21ac3c2866e826f 0x4de09b871509f6 0x8440c882c70202 0x4ee00a82310056) (w 0x642048c8cd0121 0x170c3024137826e 0xd3c1a48465116e 0xd9409b809106a2))) (q (q (w 0x5411882110056 0x4040c884950276 0xdb425186688123 0x92c0e484b906ce) (w 0x244015801506ca 0x17c2080c191088a 0x174c2fe866f015e 0xe2c0b081690cc6)) (q (w 0x1d4427c84fb09ee 0x111416387150e3e 0xddc0a78119090e 0xd940c882090202) (w 0x22a048c091002a 0x1b2422285f30916 0x21403d86b30d9a 0x844366878505de)))) (q (q (q (w 0x8c4104865d02a2 0x14c1a8824280f7 0xf04159874a80a7 0x1a9c2f981910d66) (w 0x18c30686c90142 0x2b417f86c9055a 0x14c30681f90152 0x1114104807b058e)) (q (w 0xd9410882310cee 0xac048865d09ce 0x1b22029c191002a 0x1acc03083570116) (w 0x21424584450be6 0x12e41b380370d9a 0xd940a787410496 0xc9436440378412))) (q (q (w 0x92c1f083e30a4a 0xd941d383670972 0x1acc027882280c7 0x1b241aa83970722) (w 0x3b41f7836b00ee 0x111424584cb05da 0xdb4251824b0392 0xd9427380b500c6)) (q (w 0x7143ab80d0809f 0x13c08c865b048e 0x139c05a806306da 0x49c366404f86ca) (w 0x82401b860d009e 0x2441b2865d00a6 0xae0c880150056 0x5201bc4450321))))) (q (q (q (q (w 0x1d200ac02b0416 0xbf4251817f00ca 0xc6418b816b02e2 0x201433d85d702de) (w 0xb0426e867f089a 0xc6422787390fa6 0xae2c7848b089a 0x5ec08b83ad0e01)) (q (w 0x11c0c5818703a6 0x15042f885770aa6 0x240c259815f000a 0x28c132847d05f2) (w 0x11341be831d018e 0x87423e806a800b 0x7a427387470246 0x594259868903ae))) (q (q (w 0x11e226848b0e6a 0x175c264802b03d1 0x76c023844f0916 0x540c88165089a) (w 0x1184232402b8446 0x17f407c85fa808f 0x131a027c5c50c02 0x14e17b8889073a)) (q (w 0x1e2031c26501d1 0x1492032c145027a 0x11a035c2170762 0x1fa03ac3fb0916) (w 0x11b428a825910de 0x1db432e40798322 0x77c03a80790cee 0x540c8848b022a)))) (q (q (q (w 0x1d6c09a804e80eb 0x13c417860c809f 0x83400a8075022a 0x1d63c580ce809f) (w 0x5203cc1f10d21 0x55203dc04f0ef6 0x6ac0d480a9035a 0x46409680ef01b2)) (q (w 0xeec04183d680ff 0x20e2a985a70092 0x9942f8850509bd 0x3a423980a7018e) (w 0xdf4259816102d2 0x138c1fa84450916 0x2461ac888a8117 0x175c40d808b08ca))) (q (q (w 0xfd4222848b0cf6 0x28e05387ce8117 0x734187809901a5 0x100c36f84810146) (w 0x122c09484b302c2 0x1a3a051c3f5088a 0x28c2ff808b034a 0xa3c33d85d70306)) (q (w 0x1fc36e85988117 0x1fe1be806b080a 0x584323815d02e9 0xc1c3b7866100fe) (w 0x99413384270d0e 0xdf407480c704b2 0x164147867b0bae 0xa340fa407f855e)))))) (q (q (q (q (q (w 0x21ec086800701d6 0x11941ac80290082 0x1114245805900fe 0xd1c34340298116) (w 0x4a43ed88f5019a 0x17fc04580a106fa 0x8e4060407f8052 0x27c2cc40a78696)) (q (w 0x191c057877d039a 0x29c34386df0dba 0x17fc094807f08ca 0x122c14785d70052) (w 0x1a3a014c08b088a 0x540c88029053e 0xa603d804f0056 0x1152015c19d08f1))) (q (q (w 0xf542de836b1126 0xe0c08f83a705c2 0x1194251800700a6 0x1a0424084c70366) (w 0x19ec2eb81a50d1e 0x19fc17b848b0896 0x644027807b0052 0x52c46b4029802a)) (q (w 0x14e1058028809f 0x1ac1d6828108b9 0x15042c482dd0e02 0x12f406382651206) (w 0x17cc353865d01d2 0x12cc0d2816102d2 0x10cc24583f506fa 0x244364406b89c6)))) (q (q (q (w 0x10cc029806b034a 0xa400a82090916 0x1ae147819107ea 0xd0c19382d502ad) (w 0x541a6867511de 0x1fe104802880f7 0x14c03586b3034a 0x1b32045c0150322)) (q (w 0x8240d286c900f6 0x724010816b0f02 0x22c17b843709a2 0x1ac00f80150916) (w 0x64421a80530052 0x860c8844f0446 0x802035c5410105 0x684072854b0212))) (q (q (w 0x13440d98677094a 0x22241738481098e 0xbdc00d816100be 0x1a9c09480a30966) (w 0x122c21a85f30c1a 0x8400a807f034a 0x644227819100a6 0xc5408483d88037)) (q (w 0x1e403a81f901fa 0x6e426a402184da 0xfe401088d5036e 0x111c2048405012a) (w 0x7a2010c48b0902 0xffc1bd831b0b0a 0x1d62268165092a 0x7342a983f90a81))))) (q (q (q (q (w 0x34404f80990092 0x3dc33b4049819a 0x109c36686b301e6 0x3a435982591206) (w 0x17cc245837d040e 0x1ee32e819f0d4e 0x1042b781eb0241 0x8cc1c2408381e6)) (q (w 0xf3c2b785c904e2 0x128c0e485bf009a 0x1acc17b84c709a2 0x122c03d84650106) (w 0x12e41e7856e80f7 0xd34403803b01c2 0xdc14f807a8077 0x6c0c88053002a))) (q (q (w 0x1aa014c07f0052 0x1e2c069816102d2 0x1dc06380210fbe 0x139c094837d0142) (w 0x2d414386cc8043 0x8436480490152 0x1b7c35385f3051e 0x8624584810252)) (q (w 0xfdc28182270775 0xb7c153854b0b56 0xb9c0d986771092 0x8435982f71112) (w 0x4a427386df0902 0x17cc353860d0cba 0x54014829f0916 0x14c01b807f0036)))) (q (q (q (w 0x362010c2230322 0x31400240298186 0x1a9c2f9848b02ca 0x1834050803c800b) (w 0x14c364837d000a 0x840c884490916 0x1972002c07f002a 0x14188858500a6)) (q (w 0x8403a80210322 0x1600a81910036 0x5610885ef0461 0x1b200dc3690111) (w 0x125c03140218302 0x11c4081403d86f2 0xf341a3872c8093 0x1438b819080a7))) (q (q (w 0x144c02483f080c7 0xec3664049844a 0x3c33b403b8006 0x137a035c20b0446) (w 0x7141c6406d8a02 0xbe2128221005e 0x1411287cb0009 0x78415882a480eb)) (q (w 0x38c073826309a2 0x80c0cd8197040a 0xbc416740778a02 0x82c359407b870e) (w 0x22c400986e080ff 0x1e411681f88027 0x13240b081e10abe 0xfd425980d7097a))))))) (q (q (q (q (q (q (w 0xdc270848b0952 0x4a03cc0050322 0xc640c584090582 0xdc245858f0156) (w 0x76c0c88165000a 0x155404d80448027 0x5a415585f10542 0xf412f88df02c2)) (q (w 0xc6424088ed002e 0x64424584c7094e 0xf6002803705ee 0xbcc022c0531035) (w 0x19ec2eb867f0d0e 0x1e6401b81910d1e 0x20e10580050006 0xbcc045c0530ced))) (q (q (w 0x17cc35386b30d9a 0xdc0c880030106 0x9ac0024083800a 0x20c32e820b0106) (w 0x246105865c8107 0xaa40c683e50679 0x1641ad8239031e 0xd6c03a80f501e6)) (q (w 0x206c33f80590106 0x143cc868f0c5e 0x143cc804480b3 0x13240f087aa808b) (w 0xedc28e879f0456 0x1d62e080b50f0a 0x122c03c80450d0e 0x19fc2eb867b0d1e)))) (q (q (q (w 0xdc02c82ef0f32 0x1160c8800509c2 0xe3c34385ad1035 0xbbc02284650732) (w 0x1e64347808300b2 0x143cc8647000a 0x21202cc20b008b 0x22c0024095829e)) (q (w 0x22c03a86cc8117 0x122c04a82ef00f2 0x1401b84e10322 0x1a9c2f980450106) (w 0x1d602c86b30c86 0x1b32020c14f0081 0xbbc3c287c500a6 0x19dc28082250082))) (q (q (w 0x190c35980750d92 0x114041800500b2 0x10402c865c8083 0x19ec00986468083) (w 0x1043cc80830bae 0x4c32e4045800a 0x20c10585f30d4e 0x44a009c0450082)) (q (w 0x17c1b882290f7e 0x19ec347880f1036 0x6cc24087990bae 0x122c27084c7094e) (w 0xdc00982f70322 0x23c2324041800a 0x175c33d880f0d02 0x19ec340820c808b))))) (q (q (q (q (w 0x1e64245868f0bae 0x16600281910026 0xdc0c8848b0645 0x6643434075800a) (w 0x1dfc0c840798b5a 0x1982041c005006e 0x119403cc64700f2 0x1a3c02282ef00b2)) (q (w 0x4c3cc80410916 0x82c020c0050322 0x119401d865c808b 0x1142f98643007a) (w 0x64424580750da2 0x1040098005006e 0xf634082088077 0xf436483570c69))) (q (q (w 0x53c02285f30d4e 0xa3c0c8848b0076 0x152a01dc0410026 0x1204041837100be) (w 0x122c17b84c7094e 0x82400280370322 0x17cc02086770fce 0x138400980450d4e)) (q (w 0x6640f34037800a 0x16632e8677044a 0x1a9c01b803d0d92 0x10401d80450be6) (w 0x4c00281910916 0xa6417b8318800b 0x4c00281650e72 0x1192002c0630322)))) (q (q (q (w 0xb941f740138f62 0xee2008004806f 0x51c208827507cd 0x18b201ec0050516) (w 0x123c01e850b09f6 0x824464829f06ca 0x17c404c82d8807b 0x23ec44f85d30cce)) (q (w 0x1d2436a847f1052 0x14145845303b6 0x1043a486448083 0xb6a01ec03d0412) (w 0x18aa020c3df043e 0x10f2022c62f00e6 0x1427a80450dea 0x17e4008710808b))) (q (q (w 0x11402f893b00f1 0x174c0ee4045807a 0x11ec2dc86e70cc2 0x140a3873d087a) (w 0x18ac2e581dc80bf 0x128202fc05f0c5e 0x104401682750302 0x84c0028147087a)) (q (w 0x7ec145838f0512 0x184202fc00500be 0x114107805f0bb2 0x23842df403d807a) (w 0x19940c44045800a 0xb4402186a90946 0x16fa021c1db0d66 0x17e00281470e7a)))))) (q (q (q (q (q (w 0x10a031c4230009 0x1b3403186b308ae 0x1ce321865d0006 0x17c03980c500b1) (w 0x114c1e3804280b3 0x1041934043800a 0x16fc13b84130652 0x164021800506ca)) (q (w 0x1a3a020c05f0c86 0xf601e80410126 0xf408384150575 0x9542084041800a) (w 0x10e00281470e7a 0x64a02cc28b0009 0xc441118611004e 0x16fa020c0410086))) (q (q (w 0xbdc268847b0d7a 0xaec00281db08ae 0x16435980430c86 0xf4020860d000a) (w 0x10622f8004807b 0x1202fc4130009 0x10340024073881e 0x20e24e800480eb)) (q (w 0x12045c4110009 0xec1e5408f8936 0x25601d854e8127 0x1204cc53f0009) (w 0x2434002409b9216 0x28e40a8004813f 0x12053c6bd0009 0x1b6c00240ab84f6)))) (q (q (q (w 0x2be06a8004815b 0x12060c03b0961 0x10f400240cf860a 0x34e214800481a3) (w 0x1206ac1470009 0x14400240d78ba2 0x7600e800480a3 0x1201fc03f0009)) (q (w 0x151400240e38aa2 0x39e0ec800481cb 0x12074c03b0641 0x238400240eb83c6) (w 0x3ce185800481df 0x1207bc2950009 0xf9c00240f98576 0xee01d83d08203))) (q (q (w 0x12081c2730009 0x1d2433340058382 0x4362298194820f 0x44e06880eb0115) (w 0x198a075c2f701d5 0x139c12982510b4a 0x115c14e41158c92 0x45c0218630822f)) (q (w 0x93412780590d26 0x35408941178c02 0x48617b84510227 0x82c1068773007d) (w 0x45e08b803d0a2e 0xf601e81150d4d 0x45619a80af0041 0x18aa069c17d01a5))))) (q (q (q (q (w 0x82c01e412383fe 0x4de04c8116826b 0x4ee1068771007d 0x206041808f0101) (w 0x10c09181db0275 0x48e09a803d026e 0x28c15c808101a1 0x20608b839906ae)) (q (w 0x3dc003893b0445 0x45c09180810586 0xafa003c135007a 0x3bc15c4081811e) (w 0x26c19440a3872a 0x26e02180810146 0x26c1cd877b0e39 0x16402182890102))) (q (q (w 0x1c09a803d026e 0xb1406f80f68087 0x45c003804306ae 0x2bc0174007807a) (w 0x21440038464805f 0x3ec444403d89ea 0xa143c883b305ba 0xaac17184630b16)) (q (w 0x133c26884a70922 0xbdc0ed857f002e 0x1acc068864308ae 0x17cc353865d019e) (w 0xcb4003803d0d92 0x1c27a8012802f 0x190a009c01708f6 0xbdc26881db0226)))) (q (q (q (w 0x4c01783c90d66 0xad2009c01708f6 0x4c00384eb1122 0x12e405f80d88027) (w 0x38c346804d06ba 0x22c2b78255031a 0x5e003805102fa 0x33a01ec7990d1d)) (q (w 0x82c0094043805e 0x19fc22880ea80a3 0xc3cc8687005e 0x354068808b04d6) (w 0x19fc352816c805f 0x175c34380530182 0x1fe41be80c70452 0x83411187990cc2))) (q (q (w 0xbc003846509c2 0x9ac001801300a2 0x70c069400380a2 0xbe25185808027) (w 0x1460578425019e 0xec306837d0919 0x11ec02380070d92 0x5c10480d1000e)) (q (w 0x1e843d8401781aa 0x1cc12c847b06f6 0xa7c36440478116 0xba43844053800e) (w 0xa9c2a180a502c6 0x20a433b87550196 0x17cc32183c903b6 0x31c41c89031132)))))))) (q (q (q (q (q (q (q (w 0x14e273805306fa 0x14c32e87970c89 0x5e10580170412 0x3c2029c25900bd) (w 0x11e0038465008e 0x364468833b0059 0x83c04582d700ca 0x38c00e804d06ba)) (q (w 0x22c068800704aa 0x354009804701aa 0xb22001c0170006 0x9c31686770cc6) (w 0x1c4400384650eca 0x1972001c003002e 0x1c232800302b2 0x199a00ec20d0007))) (q (q (w 0x954071867f11e6 0x1932013c0ab0242 0x195409781030ece 0x1e9c01380b10c8e) (w 0x11941be80ab04b2 0x12bc2a04027800e 0x32c02882dd0d0e 0x1d5441480c71206)) (q (w 0xdf440d845303b6 0x19ec273800708ca 0xb6013862f0bae 0x150c15387551035) (w 0x4b43528829018e 0x19fc0ed8767023e 0x175c317802d021a 0x1c232837d0cf6)))) (q (q (q (w 0x9e3bd84e7004e 0x74013877b0c8d 0x372001c003002e 0x49403880178462) (w 0x11ec293401d86ca 0x82401e402781a2 0xf2402e8076805b 0x138433b82250076)) (q (w 0x22c12c80d108f6 0x17cc00386c901aa 0x9c016865d0d4e 0xb60578004804f) (w 0x17412d849100f5 0x19dc01dc2250092 0x82401686b30d4a 0x1c36486a70be6))) (q (q (w 0x232401e865d0c86 0x5c2504027804e 0xb5c1b2810100ae 0x5e06880d50116) (w 0x1b9c03e81310bf9 0x822016c465091e 0x1c01ec4650f36 0x1e6c003802c808f)) (q (w 0x4e2016c00708ca 0x142c27d86610cc6 0x11c2478465018a 0x1e6c0038027005a) (w 0x1a3a016c00708ca 0x197400b804780b6 0x2543aa8676802f 0x28441082d90236))))) (q (q (q (q (w 0x17cc41486d50412 0x139c36483c90d4e 0x5c321800703b6 0xb6c03a40498cba) (w 0x8c43d380dd04b2 0x7402a86cd06d6 0x1b24057835b00c6 0x53c1b28017000e)) (q (w 0x38200ec0490c1a 0xd4403080ed011a 0x12c0144051858e 0x1442df802500de) (w 0x1243068365029e 0x19740238017003a 0x5e0018027005a 0x19b200ec6a50075))) (q (q (w 0x35414d40258106 0x82c3cc881b04d6 0x43c01b4027802e 0xe4c16683770dd6) (w 0x4c12a80e30012 0x20c0478027058a 0x5c10580d10156 0x58c01a40138006)) (q (w 0x1f74074809305ba 0x1cb40368011016e 0x1a1c1838661044a 0x138402181db1052) (w 0x9ac2bf84530bae 0x1c23287990c5e 0x198400e820c8023 0x175c31780110cfe)))) (q (q (q (w 0x11943cc826b0cf6 0x5c1058013000e 0x14640178382800f 0x114c1628393059a) (w 0x840df80f28023 0x443a6401d8302 0x4616280250c5e 0x20408a823d0039)) (q (w 0x2484111401d858a 0x8616282cd06ee 0x18e43e888870f81 0x9400e80110042) (w 0x82c0098007058a 0x7f2001c003002e 0x1e1b282cd010e 0x8ac11681e10179))) (q (q (w 0x12a420b883d098e 0xa008c4f50c6e 0x7ec05640139182 0x10ec008401786aa) (w 0x1972008c003091e 0x7635385f30062 0x190a002c0410009 0x197200ec003003a)) (q (w 0x14321402180d6 0x60c0104027882a 0x8620a80270006 0xf4010840701c9) (w 0x19c400383a4804f 0xd6c10482c707da 0x1e0108365029e 0x74002c0270009)))))) (q (q (q (q (q (w 0x197200ec0270c1a 0x9c33b85010b8e 0x2a406d40298006 0x6f41b683a7103e) (w 0xebc118824b03de 0x1b2400386cd000a 0x53c014836501ce 0x84013801d06b6)) (q (w 0xaf400d40058416 0x6c413040078006 0x134200dc003035e 0x10ec0a686df0546) (w 0x164200ec00305ee 0xb841dc40218172 0x73c0f0810906be 0x105c3e287e10f5a))) (q (q (w 0x9e001848f09ea 0xdb2014c3610cdd 0x1c9c10884dd0862 0xb600184e303ee) (w 0xc35981ed0d99 0x128c0b9802c805f 0x1acc1c086430d9a 0x1e941d240318006)) (q (w 0xb1c1a883ed0ce2 0xde002807e806b 0x232410580130ced 0x10600286668077) (w 0xee01d88c90121 0xa2020c7490081 0xe2426d84650166 0x2264247850b11f6)))) (q (q (q (w 0x1400f86630412 0xc020843b09c6 0xec3a484150bfa 0x1b7c35080328053) (w 0x11cc104812905ce 0x138c01d86771092 0xbdc011842b0072 0x1421d8029006e)) (q (w 0xa4099820b0006 0xce0c1806a8047 0xd941b683a7066d 0xe4251802e8073) (w 0x9fc05a87850422 0xc27180050d9a 0xec1b2825c805f 0x3413c805e8073))) (q (q (w 0x22400a82b708ea 0xd841638039024e 0xd9400f86a7005e 0x8c01b82ef000a) (w 0x82c001803b0052 0x137a006c0290122 0xeec1fe83090626 0xa9c05285af0a86)) (q (w 0x1a407f857b05c2 0x31c48183d507ba 0x264232837d08e6 0xbdc21d84e3065a) (w 0xe841c240158006 0x16fc02280a704e2 0xce412282490446 0x6342df40238076))))) (q (q (q (q (w 0x92400a802306ba 0x1acc2f986a70cee 0x82401d80050672 0x8e20a800d0446) (w 0x29c00385eb02ad 0x1e10485bf008a 0x7448180690a95 0x13c1ea82310752)) (q (w 0x1c232835d06fa 0x1b3413f84730042 0x1a9c33b82f7002a 0x138c00286b30be6) (w 0xc11182090876 0xec20a80230416 0x3e401e4007801a 0xd9c1bb401d801a))) (q (q (w 0xd940a7824b0972 0x30c1cf40218446 0xd401082330462 0x824105814f01f2) (w 0xec1b2800d0446 0xc0038005003e 0x7620a801c800f 0x1e003820b0cba)) (q (w 0xc00384150065 0x1e9a010c4150122 0xd4018402380a6 0x53c002801f0412) (w 0x340c180f9003a 0x1c01d802106ca 0x74048820b0006 0xc15e83a2800b)))) (q (q (q (w 0x191c04b807c800f 0x1e2006c0050cf6 0x14064800d000a 0x8bc4538010801b) (w 0x177400d81e1076e 0x105c013830d0e92 0x175c25484f51122 0x46002800309d2)) (q (w 0x1194008820d01e1 0x3600282f5001a 0x24e410686370431 0x36001800d03be) (w 0x232400dc03f0d1d 0x4c40d401d800a 0x119417a801101e2 0x143238005003a))) (q (q (w 0x1417a800d0ee6 0x460028018801b 0x6a00cc005007d 0x6e0028011053e) (w 0x334033810511e9 0x1b7c1be87670fbe 0x4409480a10fb6 0x19ec006801b08ca)) (q (w 0xc21d84e30bfe 0x64388401d800a 0x96404f4019800a 0x23c28c836b063e) (w 0x14e401280070e9a 0x1194050884f0d1e 0x3400e80110032 0x20bc006c0050bfe))))))) (q (q (q (q (q (w 0x6618881ca8023 0x442e28601001a 0x834306401d8006 0x32008c011003a) (w 0x1432008c0110ef6 0x192443586550346 0x76001843f09c6 0x8ec28584850cdd)) (q (w 0x740ef848f0e92 0x11fc1c78311020e 0x83400881fb002e 0x197200bc003001a) (w 0xe3c00b86cd0dda 0x3400881fb041a 0x62008c00d0ee6 0x4417785c50c02))) (q (q (w 0x2c2008c003001a 0x171430084650222 0x1400680110786 0x8ec07e8362802f) (w 0x10ec0ef848f0eb6 0x441e185c50006 0x11943cd8017001a 0x341e182ef0022)) (q (w 0x46062800d8022 0x144412083d30cf9 0xc0ef848f0876 0x5e00285070e22) (w 0x6600283fb0d1d 0x77c3b88017041a 0x6e00680f90036 0x119200ec0050e21)))) (q (q (q (w 0x1433f401f8036 0x9e00286468043 0xa014c43b0005 0x14343402f82e6) (w 0xce04e801e8063 0x9e201ac0a5003d 0x142eb40378036 0xee002867a8073)) (q (w 0x3201ec0110175 0x138c001403f809a 0x10e183801e8083 0x7a022c0050b61) (w 0x11cc0014047812a 0xc2b0801e8093 0x441b180028097 0x6e00d835c809b))) (q (q (w 0x7a027c0850019 0x440854051842a 0x2e00580028023 0x32007c00f0005) (w 0x9bc00640538282 0xe0ad800280ab 0x32002c005041d 0x54006405781ea)) (q (w 0x56011801e801b 0x13200bc0170031 0x10440c848f0b9e 0x3f400e81df0052) (w 0x77c120823b002e 0x834002c005003a 0x3400d8056802f 0x11401f80d70042))))) (q (q (q (q (w 0x8fc01c803b002e 0x9c002881b0026 0x540298030801b 0xac28c835306d6) (w 0x1c0228009011e 0x141628025047e 0x9c002881b0026 0x3c40d4007801a)) (q (w 0x1e0138007000a 0xfc23d803700bd 0xddc25180550992 0x90408c804f06e6) (w 0x88c11d8211004a 0x77c3b88799058a 0x1400380170052 0xb42aa80108013))) (q (q (w 0x754251866f0b26 0x4ac005802f110e 0x8ec10881270482 0x5c3b88005058a) (w 0xa400486ab0f32 0x12a005c00703be 0x150c019804700a2 0x144199400d8086)) (q (w 0x340008035007a 0x1240e885930ad6 0x195432280430006 0x4ac08e800b0c92) (w 0x84409380410482 0x1dc400282c50476 0x243558799002e 0x381df0052)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h56 h58 h60 h64 h89 h90 h92 h94 h122 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u82 := (R u94 (R u90 (R u89 Z1319 89) 90) 94)
  have u74 := (R u94 (R u90 (R u89 Z1320 89) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482593 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1468 u25 25) u30 30) u157 157),Z2541,Z3946⟩,⟨(R u7 Z340 7),Z1787,(R u56 (R u22 Z2757 22) 56),Z4068⟩,⟨(R u7 Z716 7),Z2048,(R u57 Z3118 57),(R u7 Z716 7)⟩,⟨(R (R Z969 u81 81) u91 91),Z2344,Z3633,(R (R Z969 u81 81) u91 91)⟩⟩,⟨⟨Z88,Z1564,(R Z2619 u179 179),Z3972⟩,⟨Z453,(R (R Z1844 u44 44) u164 164),(R (R Z2803 u86 86) u120 120),Z4092⟩,⟨Z765,Z2154,(R (R Z3233 u64 64) u191 191),Z765⟩,⟨(R u22 Z1077 22),Z2374,Z3696,(R u22 Z1077 22)⟩⟩,⟨⟨Z160,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2656 60),Z3993⟩,⟨(R (R Z540 u73 73) u91 91),(R u37 Z1906 37),(R u56 Z2863 56),Z4128⟩,⟨Z791,(R (R Z2219 u105 105) u123 123),Z3319,Z791⟩,⟨(R u71 Z1169 71),Z2414,Z3866,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z304 7),Z1727,(R (R Z2694 u120 120) u124 124),(R Z4050 u93 93)⟩,⟨(R (R Z598 u74 74) u92 92),(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3000 57) 60),(R (R Z598 u74 74) u92 92)⟩,⟨(R u22 Z871 22),(R u37 Z2284 37),Z3388,(R u22 Z871 22)⟩,⟨(R u56 (R u22 Z1198 22) 56),Z2465,Z3919,(R u56 (R u22 Z1198 22) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u94 (R u90 Z1538 90) 94),(R (R Z2567 u58 58) u178 178),Z3951⟩,⟨(R u7 Z344 7),Z1813,(R u56 Z2765 56),Z4072⟩,⟨(R u7 Z725 7),(R u57 Z2070 57),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u7 Z725 7)⟩,⟨(R (R Z995 u28 28) u148 148),Z2348,Z3644,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1569,(R Z2643 u113 113),Z3979⟩,⟨Z493,Z1869,(R u56 Z2811 56),Z4100⟩,⟨Z771,(R (R (R Z2168 u74 74) u105 105) u122 122),(R (R Z3258 u123 123) u125 125),Z771⟩,⟨(R (R (R u22 Z1101 22) u30 30) u150 150),Z2383,Z3753,(R (R (R u22 Z1101 22) u30 30) u150 150)⟩⟩,⟨⟨Z164,(R u94 Z1648 94),(R u56 Z2660 56),(R Z4036 u91 91)⟩,⟨Z548,(R u37 Z1911 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4138⟩,⟨Z797,Z2250,Z3324,Z797⟩,⟨Z1182,Z2430,Z3898,Z1182⟩⟩,⟨⟨(R u7 Z316 7),Z1734,(R u37 Z2703 37),(R Z4054 u93 93)⟩,⟨(R Z621 u5 5),(R u101 (R u71 Z1999 71) 101),(R u57 Z3010 57),(R Z621 u5 5)⟩,⟨(R u22 Z883 22),(R u101 Z2304 101),Z3424,(R u22 Z883 22)⟩,⟨(R u56 Z1202 56),Z2477,Z3924,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1553,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3960⟩,⟨(R u71 Z369 71),Z1819,(R u56 (R u22 Z2769 22) 56),Z4078⟩,⟨(R u71 Z740 71),Z2117,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u71 Z740 71)⟩,⟨(R (R Z1020 u82 82) u92 92),Z2356,Z3663,(R (R Z1020 u82 82) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1588,Z2647,Z3985⟩,⟨Z499,(R u37 Z1880 37),Z2821,Z4108⟩,⟨Z775,(R (R Z2191 u44 44) u171 171),(R (R Z3263 u123 123) u125 125),Z775⟩,⟨(R u7 Z1137 7),Z2389,Z3767,(R u7 Z1137 7)⟩⟩,⟨⟨Z183,(R u37 (R u1 Z1677 1) 37),(R u60 (R u56 Z2664 56) 60),(R Z4040 u91 91)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 Z1933 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4152⟩,⟨Z804,Z2256,Z3351,Z804⟩,⟨Z1187,Z2444,(R Z3906 u91 91),Z1187⟩⟩,⟨⟨(R u71 Z321 71),Z1753,(R u37 Z2716 37),(R Z4058 u93 93)⟩,⟨(R (R Z676 u30 30) u142 142),(R u56 Z2023 56),(R u57 Z3014 57),(R (R Z676 u30 30) u142 142)⟩,⟨Z922,Z2333,Z3469,Z922⟩,⟨(R (R Z1232 u86 86) u120 120),Z2486,Z3930,(R (R Z1232 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1557,Z2613,Z3967⟩,⟨Z441,Z1831,(R u22 Z2773 22),Z4087⟩,⟨Z758,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3205 u122 122) u125 125),Z758⟩,⟨(R u22 Z1028 22),Z2367,Z3670,(R u22 Z1028 22)⟩⟩,⟨⟨Z156,Z1614,Z2651,Z3989⟩,⟨Z512,(R u101 Z1898 101),Z2850,Z4115⟩,⟨Z780,Z2203,Z3306,Z780⟩,⟨(R u7 Z1149 7),Z2404,Z3823,(R u7 Z1149 7)⟩⟩,⟨⟨Z187,Z1712,Z2676,(R Z4044 u91 91)⟩,⟨(R (R Z593 u74 74) u92 92),(R u101 Z1938 101),(R u57 Z2923 57),(R (R Z593 u74 74) u92 92)⟩,⟨(R u1 Z823 1),Z2264,Z3382,(R u1 Z823 1)⟩,⟨(R u22 Z1194 22),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3910,(R u22 Z1194 22)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1760,(R (R Z2748 u113 113) u125 125),(R Z4064 u93 93)⟩,⟨(R u7 Z707 7),Z2029,(R u57 Z3111 57),(R u7 Z707 7)⟩,⟨Z940,Z2340,Z3506,Z940⟩,⟨(R (R (R Z1364 u25 25) u28 28) u155 155),(R u57 Z2497 57),Z3939,(R (R (R Z1364 u25 25) u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1469 u25 25) u30 30) u157 157),(R (R Z2562 u58 58) u178 178),Z3947⟩,⟨(R u7 Z341 7),Z1788,(R u22 Z2760 22),Z4069⟩,⟨(R u7 Z720 7),Z2055,(R u57 Z3123 57),(R u7 Z720 7)⟩,⟨Z970,Z2345,Z3635,Z970⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1565,Z2630,Z3973⟩,⟨Z455,Z1848,Z2806,Z4093⟩,⟨Z768,(R (R Z2164 u105 105) u122 122),(R (R Z3234 u64 64) u191 191),Z768⟩,⟨(R u22 Z1089 22),Z2379,Z3746,(R u22 Z1089 22)⟩⟩,⟨⟨Z161,(R u94 Z1635 94),Z2657,Z3997⟩,⟨(R (R Z545 u73 73) u91 91),(R u37 Z1907 37),(R u56 Z2869 56),Z4129⟩,⟨Z794,(R (R Z2220 u105 105) u123 123),Z3321,Z794⟩,⟨(R u71 Z1171 71),Z2415,Z3868,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z305 7),Z1728,(R (R Z2698 u120 120) u124 124),(R Z4051 u93 93)⟩,⟨Z602,(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3001 57) 60),Z602⟩,⟨(R u22 Z876 22),(R u37 Z2285 37),Z3390,(R u22 Z876 22)⟩,⟨Z1199,Z2468,Z3920,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u94 (R u90 Z1539 90) 94),Z2579,Z3952⟩,⟨(R Z360 u136 136),Z1814,(R u56 (R u22 Z2766 22) 56),Z4073⟩,⟨(R Z728 u143 143),(R u57 Z2074 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z728 u143 143)⟩,⟨(R (R Z996 u28 28) u148 148),Z2349,Z3645,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1571,(R (R Z2644 u113 113) u123 123),(R Z3982 u91 91)⟩,⟨Z494,(R u37 Z1873 37),(R u56 Z2813 56),Z4101⟩,⟨Z772,(R (R Z2169 u74 74) u122 122),(R (R Z3259 u123 123) u125 125),Z772⟩,⟨(R (R (R u22 Z1102 22) u30 30) u150 150),Z2385,Z3754,(R (R (R u22 Z1102 22) u30 30) u150 150)⟩⟩,⟨⟨Z178,(R Z1657 u92 92),(R u60 Z2661 60),(R Z4037 u91 91)⟩,⟨Z551,(R u37 Z1912 37),(R (R u56 Z2882 56) u184 184),Z4142⟩,⟨Z801,Z2251,Z3325,Z801⟩,⟨(R u22 Z1183 22),Z2432,Z3899,(R u22 Z1183 22)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1735,(R u37 Z2710 37),(R Z4055 u93 93)⟩,⟨Z652,(R u101 (R u71 Z2000 71) 101),(R u57 Z3011 57),Z652⟩,⟨Z917,Z2329,Z3425,Z917⟩,⟨Z1213,Z2482,Z3926,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1554,(R (R (R Z2592 u82 82) u113 113) u122 122),(R Z3963 u91 91)⟩,⟨(R u1 Z389 1),Z1822,Z2770,Z4079⟩,⟨(R u71 Z742 71),Z2126,(R u94 Z3199 94),(R u71 Z742 71)⟩,⟨(R Z1021 u92 92),Z2358,Z3665,(R Z1021 u92 92)⟩⟩,⟨⟨Z141,Z1589,(R u56 Z2648 56),Z3986⟩,⟨Z500,(R u37 (R Z1888 u5 5) 37),Z2832,Z4112⟩,⟨Z776,(R (R Z2193 u44 44) u171 171),Z3293,Z776⟩,⟨(R u7 Z1139 7),Z2392,Z3774,(R u7 Z1139 7)⟩⟩,⟨⟨Z184,(R u37 (R u1 Z1678 1) 37),(R u60 (R u56 Z2665 56) 60),(R Z4041 u91 91)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 Z1934 101),(R u57 Z2919 57),Z4156⟩,⟨Z805,Z2258,Z3352,Z805⟩,⟨(R u56 Z1189 56),Z2450,(R Z3907 u93 93),(R u56 Z1189 56)⟩⟩,⟨⟨(R u71 Z327 71),Z1754,(R Z2722 u181 181),(R Z4059 u93 93)⟩,⟨(R u94 Z694 94),(R u56 Z2025 56),(R u57 Z3015 57),(R u94 Z694 94)⟩,⟨Z926,Z2335,Z3472,Z926⟩,⟨Z1358,Z2487,Z3935,Z1358⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1558,(R Z2615 u179 179),Z3968⟩,⟨Z444,(R (R Z1839 u44 44) u164 164),Z2784,Z4089⟩,⟨Z759,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3211,Z759⟩,⟨(R u22 Z1032 22),Z2368,Z3689,(R u22 Z1032 22)⟩⟩,⟨⟨Z157,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u60 (R u56 Z2652 56) 60),Z3990⟩,⟨Z514,(R u101 Z1899 101),(R Z2855 u120 120),Z4116⟩,⟨Z782,Z2205,(R (R Z3312 u120 120) u124 124),Z782⟩,⟨(R u71 Z1161 71),Z2406,Z3824,(R u71 Z1161 71)⟩⟩,⟨⟨(R u22 Z261 22),Z1723,Z2677,(R Z4045 u91 91)⟩,⟨(R (R Z595 u74 74) u92 92),(R u101 Z1939 101),(R u57 Z2924 57),(R (R Z595 u74 74) u92 92)⟩,⟨(R (R Z833 u25 25) u145 145),Z2267,Z3384,(R (R Z833 u25 25) u145 145)⟩,⟨(R u56 (R u22 Z1195 22) 56),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3913,(R u56 (R u22 Z1195 22) 56)⟩⟩,⟨⟨Z334,Z1761,Z2753,Z4065⟩,⟨(R u7 Z710 7),(R u56 Z2030 56),(R u57 Z3112 57),(R u7 Z710 7)⟩,⟨Z943,Z2341,Z3610,Z943⟩,⟨(R (R (R Z1365 u25 25) u28 28) u155 155),(R u57 Z2499 57),(R Z3943 u91 91),(R (R (R Z1365 u25 25) u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1470 u25 25) u30 30) u157 157),(R (R Z2563 u58 58) u178 178),Z3948⟩,⟨(R u7 Z342 7),Z1791,(R u22 Z2762 22),Z4070⟩,⟨(R u7 Z722 7),(R Z2060 u120 120),(R u57 Z3124 57),(R u7 Z722 7)⟩,⟨(R (R Z992 u28 28) u148 148),Z2346,Z3639,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1566,(R (R Z2641 u113 113) u123 123),Z3974⟩,⟨Z458,Z1866,(R u56 Z2807 56),Z4094⟩,⟨Z769,(R (R (R Z2166 u74 74) u105 105) u122 122),(R (R Z3235 u64 64) u191 191),Z769⟩,⟨(R (R (R u22 Z1097 22) u30 30) u150 150),Z2380,Z3750,(R (R (R u22 Z1097 22) u30 30) u150 150)⟩⟩,⟨⟨Z162,(R u94 Z1636 94),(R u60 (R u56 Z2658 56) 60),(R (R Z4034 u91 91) u93 93)⟩,⟨Z546,(R u37 Z1908 37),(R u56 Z2875 56),Z4130⟩,⟨Z795,(R Z2221 u123 123),Z3322,Z795⟩,⟨(R u71 Z1174 71),Z2418,Z3895,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z306 7),Z1729,(R (R Z2699 u120 120) u124 124),(R Z4052 u93 93)⟩,⟨Z605,(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3002 57) 60),Z605⟩,⟨(R u22 Z877 22),(R u37 Z2290 37),Z3413,(R u22 Z877 22)⟩,⟨(R u56 Z1200 56),Z2470,Z3922,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨Z35,(R u94 (R u90 Z1545 90) 94),(R (R Z2588 u113 113) u122 122),Z3958⟩,⟨(R u71 Z367 71),Z1817,(R u56 Z2767 56),Z4074⟩,⟨(R u71 Z736 71),(R u57 Z2076 57),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u71 Z736 71)⟩,⟨(R (R Z1017 u82 82) u92 92),Z2351,Z3651,(R (R Z1017 u82 82) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1572,(R Z2645 u123 123),(R Z3983 u93 93)⟩,⟨Z496,(R u37 Z1875 37),(R u56 Z2815 56),Z4103⟩,⟨Z773,Z2170,(R (R Z3260 u123 123) u125 125),Z773⟩,⟨(R u7 Z1132 7),Z2386,Z3756,(R u7 Z1132 7)⟩⟩,⟨⟨Z181,(R u37 (R u1 Z1666 1) 37),(R u60 Z2662 60),(R Z4038 u91 91)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 Z1913 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4145⟩,⟨Z802,Z2253,Z3327,Z802⟩,⟨(R u22 Z1184 22),Z2435,Z3900,(R u22 Z1184 22)⟩⟩,⟨⟨(R u71 Z319 71),Z1751,(R u37 Z2712 37),(R Z4056 u93 93)⟩,⟨Z653,Z2011,(R u57 Z3012 57),Z653⟩,⟨Z919,Z2330,Z3427,Z919⟩,⟨Z1225,Z2484,Z3927,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1555,Z2594,(R Z3964 u93 93)⟩,⟨(R u1 Z392 1),Z1825,(R u22 Z2771 22),Z4083⟩,⟨(R u71 Z748 71),Z2135,(R u94 Z3200 94),(R u71 Z748 71)⟩,⟨(R (R Z1022 u82 82) u92 92),Z2361,Z3666,(R (R Z1022 u82 82) u92 92)⟩⟩,⟨⟨Z153,(R (R Z1600 u91 91) u93 93),(R u60 Z2649 60),Z3987⟩,⟨Z503,(R u101 Z1890 101),Z2843,Z4113⟩,⟨Z777,(R (R Z2194 u44 44) u171 171),Z3294,Z777⟩,⟨(R u7 Z1146 7),Z2395,Z3820,(R u7 Z1146 7)⟩⟩,⟨⟨Z185,(R u101 (R u65 Z1692 65) 101),(R u56 Z2666 56),(R Z4042 u91 91)⟩,⟨Z577,(R u101 Z1936 101),(R u57 Z2920 57),Z4160⟩,⟨Z808,Z2260,Z3353,Z808⟩,⟨(R u56 Z1191 56),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3908 u93 93),(R u56 Z1191 56)⟩⟩,⟨⟨(R u71 Z328 71),Z1755,(R u101 Z2729 101),(R Z4060 u93 93)⟩,⟨(R Z700 u74 74),Z2026,(R u57 Z3106 57),(R Z700 u74 74)⟩,⟨Z932,Z2336,Z3501,Z932⟩,⟨(R (R (R Z1362 u25 25) u28 28) u155 155),(R u57 Z2490 57),Z3936,(R (R (R Z1362 u25 25) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1559,(R Z2616 u179 179),Z3970⟩,⟨Z447,(R (R Z1842 u44 44) u164 164),Z2796,Z4090⟩,⟨Z761,(R (R Z2142 u58 58) u170 170),Z3231,Z761⟩,⟨(R (R (R (R Z1070 u69 69) u81 81) u86 86) u93 93),Z2369,Z3690,(R (R (R (R Z1070 u69 69) u81 81) u86 86) u93 93)⟩⟩,⟨⟨Z158,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u56 Z2653 56),Z3991⟩,⟨Z515,(R u101 Z1901 101),(R Z2856 u120 120),Z4118⟩,⟨Z785,(R (R Z2217 u105 105) u123 123),Z3317,Z785⟩,⟨(R u71 Z1165 71),Z2408,Z3825,(R u71 Z1165 71)⟩⟩,⟨⟨(R u22 Z264 22),Z1724,Z2683,(R Z4048 u91 91)⟩,⟨(R (R Z596 u74 74) u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57),(R (R Z596 u74 74) u92 92)⟩,⟨(R u22 Z865 22),(R Z2270 u124 124),Z3385,(R u22 Z865 22)⟩,⟨(R u22 Z1196 22),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3914,(R u22 Z1196 22)⟩⟩,⟨⟨(R u7 Z336 7),Z1765,(R u56 Z2754 56),Z4066⟩,⟨(R u7 Z713 7),(R u56 Z2031 56),(R u57 Z3116 57),(R u7 Z713 7)⟩,⟨Z950,Z2342,Z3613,Z950⟩,⟨(R (R Z1367 u25 25) u155 155),(R u57 Z2503 57),(R Z3944 u93 93),(R (R Z1367 u25 25) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1472 u25 25) u30 30) u157 157),(R (R Z2565 u58 58) u178 178),Z3949⟩,⟨(R u7 Z343 7),Z1799,(R u56 Z2764 56),Z4071⟩,⟨(R u7 Z723 7),(R u57 Z2067 57),Z3158,(R u7 Z723 7)⟩,⟨(R (R Z994 u28 28) u148 148),Z2347,Z3641,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1568,(R (R Z2642 u113 113) u123 123),Z3978⟩,⟨(R Z461 u26 26),Z1868,(R u56 Z2808 56),Z4099⟩,⟨Z770,(R (R (R Z2167 u74 74) u105 105) u122 122),(R (R Z3236 u64 64) u191 191),Z770⟩,⟨(R (R (R u22 Z1098 22) u30 30) u150 150),Z2382,Z3752,(R (R (R u22 Z1098 22) u30 30) u150 150)⟩⟩,⟨⟨Z163,(R u94 Z1646 94),(R u56 Z2659 56),(R Z4035 u91 91)⟩,⟨Z547,(R u37 Z1910 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4132⟩,⟨Z796,(R (R Z2222 u105 105) u123 123),Z3323,Z796⟩,⟨(R u71 Z1175 71),Z2420,Z3896,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z315 7),Z1732,Z2700,(R Z4053 u93 93)⟩,⟨Z609,(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3003 57) 60),Z609⟩,⟨Z880,(R Z2299 u173 173),Z3417,Z880⟩,⟨(R u56 Z1201 56),Z2476,Z3923,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u94 (R (R Z1550 u86 86) u93 93) 94),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3959⟩,⟨(R u71 Z368 71),Z1818,(R u56 (R u22 Z2768 22) 56),Z4077⟩,⟨(R u71 Z739 71),(R u57 Z2080 57),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u71 Z739 71)⟩,⟨(R (R Z1018 u82 82) u92 92),Z2354,Z3661,(R (R Z1018 u82 82) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1574,(R (R Z2646 u113 113) u123 123),Z3984⟩,⟨Z497,(R u37 Z1879 37),Z2817,Z4106⟩,⟨Z774,Z2188,(R Z3262 u123 123),Z774⟩,⟨(R u7 Z1135 7),Z2388,Z3757,(R u7 Z1135 7)⟩⟩,⟨⟨Z182,(R u37 (R u1 Z1672 1) 37),Z2663,(R Z4039 u91 91)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1931 u166 166),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4151⟩,⟨Z803,Z2254,Z3328,Z803⟩,⟨(R u56 (R u22 Z1186 22) 56),Z2439,(R Z3905 u91 91),(R u56 (R u22 Z1186 22) 56)⟩⟩,⟨⟨(R u71 Z320 71),Z1752,(R u37 Z2714 37),(R Z4057 u93 93)⟩,⟨Z663,Z2022,(R u57 Z3013 57),Z663⟩,⟨Z921,Z2332,Z3449,Z921⟩,⟨(R (R Z1231 u86 86) u120 120),Z2485,Z3928,(R (R Z1231 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1556,Z2606,Z3965⟩,⟨(R u1 Z398 1),Z1830,(R u22 Z2772 22),Z4086⟩,⟨(R u71 Z749 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u94 Z3204 94),(R u71 Z749 71)⟩,⟨(R u22 Z1025 22),Z2366,Z3668,(R u22 Z1025 22)⟩⟩,⟨⟨Z155,Z1606,Z2650,Z3988⟩,⟨Z509,(R u101 Z1892 101),Z2847,Z4114⟩,⟨Z778,(R (R Z2195 u44 44) u171 171),Z3300,Z778⟩,⟨(R u7 Z1148 7),Z2401,Z3821,(R u7 Z1148 7)⟩⟩,⟨⟨Z186,(R u101 (R u65 Z1698 65) 101),(R u60 Z2667 60),(R Z4043 u91 91)⟩,⟨Z579,(R u101 Z1937 101),(R u57 Z2921 57),Z4167⟩,⟨(R u1 Z814 1),Z2262,Z3359,(R u1 Z814 1)⟩,⟨(R u22 Z1193 22),(R (R Z2457 u44 44) u176 176),Z3909,(R u22 Z1193 22)⟩⟩,⟨⟨(R u71 Z330 71),Z1758,(R u101 Z2742 101),(R Z4063 u93 93)⟩,⟨Z705,(R u56 Z2028 56),(R u57 Z3110 57),Z705⟩,⟨Z935,Z2339,Z3505,Z935⟩,⟨(R (R (R Z1363 u25 25) u28 28) u155 155),(R u57 Z2493 57),Z3937,(R (R (R Z1363 u25 25) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1560,(R Z2618 u179 179),Z3971⟩,⟨Z451,(R (R Z1843 u44 44) u164 164),(R (R Z2802 u86 86) u120 120),Z4091⟩,⟨Z762,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3232 u64 64) u191 191),Z762⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2372,Z3691,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩⟩,⟨⟨Z159,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2655 60),Z3992⟩,⟨Z526,(R u101 (R Z1904 u69 69) 101),(R u56 Z2862 56),Z4120⟩,⟨Z790,(R Z2218 u105 105),Z3318,Z790⟩,⟨(R u71 Z1167 71),Z2411,Z3854,(R u71 Z1167 71)⟩⟩,⟨⟨(R u22 Z267 22),Z1726,Z2689,(R Z4049 u91 91)⟩,⟨(R Z597 u92 92),(R u37 (R u7 Z1971 7) 37),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),(R Z597 u92 92)⟩,⟨Z868,(R u37 Z2278 37),Z3386,Z868⟩,⟨(R u56 (R u22 Z1197 22) 56),Z2462,Z3915,(R u56 (R u22 Z1197 22) 56)⟩⟩,⟨⟨(R u7 Z339 7),Z1773,(R u56 Z2755 56),Z4067⟩,⟨(R u7 Z714 7),Z2033,(R u57 Z3117 57),(R u7 Z714 7)⟩,⟨(R (R Z964 u81 81) u91 91),Z2343,Z3632,(R (R Z964 u81 81) u91 91)⟩,⟨Z1463,Z2511,Z3945,Z1463⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
