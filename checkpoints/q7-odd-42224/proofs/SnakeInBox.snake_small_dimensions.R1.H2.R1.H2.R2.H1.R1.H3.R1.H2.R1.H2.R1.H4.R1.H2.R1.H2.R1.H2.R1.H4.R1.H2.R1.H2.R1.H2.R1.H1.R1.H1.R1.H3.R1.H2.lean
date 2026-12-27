import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1226583 : Store4 := (node (node (node (node (node (lf 286725) (lf 1044931881915957384) (lf 103367511432038939215151174) (lf 3178765)) (node (lf 11879456905) (lf 1540260) (lf 7181475939) (lf 3342663)) (node (lf 84628054252200188107210760) (lf 69823216705591) (lf 7315742821) (lf 3375485)) (node (lf 864779649745617040) (lf 8560262142083443769540) (lf 7986667575) (lf 125357211287616))) (node (node (lf 11074117765) (lf 24741897609229) (lf 48933972287513) (lf 3473689)) (node (lf 46731190509587) (lf 35737953558569) (lf 107598678076773038304034852) (lf 3391829)) (node (lf 10404369013426501148690) (lf 1581121) (lf 1135037413930598572) (lf 94568200896536)) (node (lf 24741763391493) (lf 7315529805) (lf 17114816699) (lf 1884262))) (node (node (lf 92919001391241) (lf 11745452199) (lf 14832853147) (lf 3375401)) (node (lf 1237015) (lf 35738222026781) (lf 1071984270166769830) (lf 3293535)) (node (lf 121508719763613) (lf 55531042021381) (lf 13577299093589848621104) (lf 94569274638376)) (node (lf 8412490009117514285188) (lf 5436416017) (lf 16980353213) (lf 8412490009117514285188))) (node (node (lf 253969) (lf 4362477613) (lf 121510330736797) (lf 3473719)) (node (lf 819742003801809042) (lf 16980091053) (lf 15638257833) (lf 3285391)) (node (lf 14966579355) (lf 14362935495) (lf 811091) (lf 126455380754476)) (node (lf 127005875364007) (lf 51132995510293) (lf 2089153) (lf 127005875364007)))) (node (node (node (lf 1335443) (lf 58827026571307) (lf 119311441748119) (lf 3162383)) (node (lf 14027202705) (lf 12617810068) (lf 15504023779) (lf 3490121)) (node (lf 119307280507017) (lf 96114251522628260181950494) (lf 59930565189677) (lf 3473789)) (node (lf 6644097059) (lf 8560262142083443753096) (lf 8523849851) (lf 1638472))) (node (node (lf 13221798021) (lf 95119232770189) (lf 14564368585) (lf 3244315)) (node (lf 46731190509573) (lf 1531963) (lf 1062977070778040516) (lf 3539285)) (node (lf 981886983952621714) (lf 96716463925156082222497824) (lf 7449960551) (lf 138548666662936)) (node (lf 11342749859) (lf 5167947789) (lf 2072701) (lf 138553766936676))) (node (node (lf 756688309946753156) (lf 16040452263) (lf 1810525) (lf 3506473)) (node (lf 47830836387863) (lf 35738221912093) (lf 57731273498697) (lf 3375461)) (node (lf 8117414155484147122316) (lf 125908377215173) (lf 974965) (lf 116559507521576)) (node (lf 56628003282983) (lf 1728595) (lf 14093884496544902529118) (lf 56628003282983))) (node (node (lf 1433745) (lf 3288670225) (lf 1826911) (lf 3391803)) (node (lf 1253401) (lf 1564735) (lf 1049465172316979368) (lf 3441009)) (node (lf 1318945) (lf 44535120453701) (lf 2056419) (lf 116560447045686)) (node (lf 1384489) (lf 102762974708232082422267924) (lf 3187075) (lf 1384489)))) (node (node (node (lf 2483101701) (lf 10994736881380318601250) (lf 999917878962176198) (lf 3293455)) (node (lf 10403094675) (lf 93696104730989123407855654) (lf 15504007331) (lf 3260747)) (node (lf 972865490711134344) (lf 140200686117047) (lf 7315693613) (lf 3383707)) (node (lf 11476967587) (lf 181426532859980) (lf 8523833451) (lf 1736788))) (node (node (lf 22541666230281) (lf 7449485359) (lf 6376104027) (lf 3440925)) (node (lf 14295408787) (lf 105016045559979) (lf 65428391796839) (lf 3473751)) (node (lf 51129505521677) (lf 11806208975238511067168) (lf 8523735087) (lf 102265050841116)) (node (lf 95119098552453) (lf 15906513101) (lf 14020088513050138345532) (lf 95119098552453))) (node (node (lf 24740957921293) (lf 3288719405) (lf 68725718556749) (lf 3375405)) (node (lf 10256777031044749778962) (lf 12953559227) (lf 57731273269289) (lf 3506533)) (node (lf 6375596059) (lf 1026932878649892996) (lf 958515) (lf 138549740404776)) (node (lf 10847144907794660253730) (lf 14430150867) (lf 14093884494345342271550) (lf 10847144907794660253730))) (node (node (lf 3288473613) (lf 864788446912544912) (lf 1576312102422495262) (lf 3408193)) (node (lf 48929945346057) (lf 69823350956091) (lf 109412288176133265261609002) (lf 3391859)) (node (lf 35736342732817) (lf 44535120437257) (lf 8389566565) (lf 138550679928886)) (node (lf 89464347826477860678582280) (lf 119311307530437) (lf 3285391) (lf 89464347826477860678582280)))) (node (node (node (lf 10000343173) (lf 1053937981860438178) (lf 1777753) (lf 3211543)) (node (lf 945840594210685075) (lf 93696104730988573316399126) (lf 107598678076773038304280644) (lf 3211601)) (node (lf 32437539397651) (lf 140200551866527) (lf 68726792233005) (lf 3506559)) (node (lf 1351717) (lf 15705260236) (lf 16980599019) (lf 125358687682646))) (node (node (lf 9740205152083120300036) (lf 7449468967) (lf 6107586587) (lf 3391779)) (node (lf 10537312389) (lf 1126003273486385306) (lf 108203214782563847118569510) (lf 3277149)) (node (lf 103914654638235) (lf 1613893) (lf 140203773452463) (lf 125354795368476)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 16980599005) (lf 125905424130181))) (node (node (lf 9887797121270329483268) (lf 35737416605737) (lf 12839492372788972978204) (lf 3522861)) (node (lf 118209782161559) (lf 103916399599773) (lf 7047028777) (lf 3424615)) (node (lf 10805829783) (lf 179226167279687) (lf 974899) (lf 109962706092076)) (node (lf 100617059377319) (lf 14430134419) (lf 17114718399) (lf 100617059377319))) (node (node (lf 5436088337) (lf 3691405331) (lf 122610177982622) (lf 3547567)) (node (lf 84626873552489231146975240) (lf 69823350956079) (lf 16846282987) (lf 3252619)) (node (lf 88521223381137) (lf 119310502125765) (lf 8523800663) (lf 1523770)) (node (lf 128104447402149) (lf 972894631594852500) (lf 3514795) (lf 128104447402149))))) (node (node (node (node (lf 141839281831940) (lf 1044931881915941000) (lf 103366625961301253300994070) (lf 3195149)) (node (lf 14026940553) (lf 1540244) (lf 6778806307) (lf 3408201)) (node (lf 84628054252200188107194376) (lf 69823216705583) (lf 8389501035) (lf 3391869)) (node (lf 864779649611399312) (lf 7969930299079227113608) (lf 1908953) (lf 126456722931776))) (node (node (lf 13221601413) (lf 90673421238059478307651620) (lf 14564384981) (lf 3490073)) (node (lf 15944596496389) (lf 35737953558553) (lf 128108474425509) (lf 3424597)) (node (lf 87421711769747) (lf 35738356228145) (lf 1135037413930401964) (lf 102264782405656)) (node (lf 55528357437477) (lf 5436448781) (lf 16846250171) (lf 2064508))) (node (node (lf 110511187435657) (lf 12819226795) (lf 16846151899) (lf 3408169)) (node (lf 30238247673875) (lf 68723839311931) (lf 1071983720075411622) (lf 3318163)) (node (lf 6936696433977169445004) (lf 11953868503918762827780) (lf 1657385143260282928) (lf 100066832859176)) (node (lf 1368103) (lf 1513254010118275088) (lf 1139548160517701820) (lf 1368103))) (node (node (lf 385041) (lf 3288702993) (lf 139103053717661) (lf 3506487)) (node (lf 963857191877664914) (lf 16980091037) (lf 15638241481) (lf 3309935)) (node (lf 12819095703) (lf 15436677319) (lf 811059) (lf 138550008840236)) (node (lf 819750800968704162) (lf 102762974726248130400632900) (lf 2072769) (lf 819750800968704162)))) (node (node (node (lf 10872832132) (lf 32438613270563) (lf 122610110881943) (lf 3211535)) (node (lf 7674638256168252833928) (lf 1499191) (lf 15772459235) (lf 3162443)) (node (lf 720660063086346376) (lf 106115691405495) (lf 68726792478765) (lf 3506557)) (node (lf 6644129827) (lf 745549) (lf 8389615723) (lf 125357748158536))) (node (node (lf 1122313) (lf 103915460010125) (lf 14564368537) (lf 3277083)) (node (lf 10268876947) (lf 94902964506261946789871642) (lf 1062977070778040484) (lf 3359063)) (node (lf 1286173) (lf 11806208975238779568176) (lf 8523735147) (lf 92369446043676)) (node (lf 11611185315) (lf 7315496973) (lf 14020088513050675347548) (lf 139653278580836))) (node (node (lf 900803498022609028) (lf 16040583343) (lf 68725718605909) (lf 3522857)) (node (lf 47832447000599) (lf 68723839311917) (lf 57731273498665) (lf 3391845)) (node (lf 8117414157133615890572) (lf 125907571875973) (lf 1007733) (lf 117659019165736)) (node (lf 56628540153895) (lf 5839167571) (lf 14093884496544902529086) (lf 56628540153895))) (node (node (lf 1433759) (lf 4362477585) (lf 69825364451415) (lf 3277119)) (node (lf 18143619768341) (lf 35738356244535) (lf 1925227) (lf 3457393)) (node (lf 35736342749213) (lf 57729796874311) (lf 2056403) (lf 117659958689846)) (node (lf 89462576903014139050622984) (lf 102762974726246480931749908) (lf 3195139) (lf 89462576903014139050622984)))) (node (node (node (lf 4630585349) (lf 102815948431523) (lf 972895731106496662) (lf 3326223)) (node (lf 14161191059) (lf 93696104730989123407855638) (lf 15772442787) (lf 3342667)) (node (lf 972865490711117960) (lf 105015911309487) (lf 8389501005) (lf 3408255)) (node (lf 15235063971) (lf 1794253) (lf 8523833403) (lf 126458065109076))) (node (node (lf 40133852274697) (lf 4228243499) (lf 6241869851) (lf 3522845)) (node (lf 10537345173) (lf 855787295844155546) (lf 108203214782563847118798918) (lf 3490135)) (node (lf 51129237020685) (lf 11806208974138999439392) (lf 69826438291503) (lf 109961632350236)) (node (lf 125905692598437) (lf 14832738501) (lf 114852565098911132447113276) (lf 125905692598437))) (node (node (lf 24740957888517) (lf 35737416622121) (lf 51132995575837) (lf 3391789)) (node (lf 100615582834835) (lf 12685107373) (lf 7047258185) (lf 3539301)) (node (lf 4228112407) (lf 1026937276964839556) (lf 1007735) (lf 139649252048936)) (node (lf 10847144912193109418018) (lf 14698586323) (lf 17114816751) (lf 10847144912193109418018))) (node (node (lf 5435957261) (lf 864788446778294416) (lf 1576329145188302878) (lf 3440961)) (node (lf 18143619751945) (lf 35738356211759) (lf 16040960235) (lf 3473779)) (node (lf 35736342700049) (lf 99135754527527676485877828) (lf 8389566549) (lf 139650191573046)) (node (lf 89464347826477860678565896) (lf 121510599237829) (lf 3326211) (lf 89464347826477860678565896)))) (node (node (node (lf 11074084997) (lf 1053944579064422562) (lf 48934106603593) (lf 3375385)) (node (lf 1220629) (lf 12752183462) (lf 107598678076773038304280612) (lf 3260753)) (node (lf 50031738724379) (lf 140200551833775) (lf 139104127639781) (lf 3539327)) (node (lf 24741763391523) (lf 1679437) (lf 16980598971) (lf 126458199326806))) (node (node (lf 92918464454789) (lf 7449600047) (lf 8255135771) (lf 3227941)) (node (lf 14295474325) (lf 1126004372998013082) (lf 1071984270166999238) (lf 3162463)) (node (lf 121506572230805) (lf 55531042054213) (lf 131407344877742) (lf 126454307012636)) (node (lf 11611185285) (lf 1712209) (lf 16980598973) (lf 11611185285))) (node (node (lf 95118293082253) (lf 26941055115281) (lf 139103053766869) (lf 3359031)) (node (lf 100615985488019) (lf 12953559213) (lf 15638257893) (lf 3457383)) (node (lf 12819112095) (lf 179227241021511) (lf 1007715) (lf 117659287601196)) (node (lf 127005875314855) (lf 14698569875) (lf 17114587327) (lf 127005875314855))) (node (node (lf 10805715085) (lf 3959840803) (lf 139652943790238) (lf 3178821)) (node (lf 84628054144109948558278664) (lf 69823350956063) (lf 15772442795) (lf 3449251)) (node (lf 106113677861009) (lf 119310502125705) (lf 8523800631) (lf 138550948364346)) (node (lf 1044931881915957412) (lf 990909030104334484) (lf 3547567) (lf 1044931881915957412))))) (node (node (node (node (lf 1204357) (lf 1400875) (lf 103367511432038939215151126) (lf 3244301)) (node (lf 11879587985) (lf 1343636) (lf 7181492323) (lf 3424585)) (node (lf 119307280507029) (lf 69823216705567) (lf 7315742765) (lf 3416479)) (node (lf 1335331) (lf 8560262138234951729288) (lf 1900760) (lf 138551351017536))) (node (node (lf 11074183301) (lf 90673421238059478307651596) (lf 14564384969) (lf 3522841)) (node (lf 46731190542357) (lf 31339772715033) (lf 125909316706469) (lf 3473749)) (node (lf 102814874558611) (lf 35738356228129) (lf 1135037413527748780) (lf 1245208)) (node (lf 55528088969221) (lf 6241755205) (lf 16846119099) (lf 2080894))) (node (node (lf 110512261177481) (lf 16040452267) (lf 14967070875) (lf 3424553)) (node (lf 47830433718291) (lf 33539064438813) (lf 1908841) (lf 3342687)) (node (lf 8117288054694580748428) (lf 11953940561512800755716) (lf 1657385142991847472) (lf 102265856147496)) (node (lf 30239321546787) (lf 14027423944) (lf 2089087) (lf 30239321546787))) (node (node (lf 148437157003280) (lf 35737416572945) (lf 139103053652125) (lf 3522871)) (node (lf 963870386419859607) (lf 139100905906333) (lf 15638241449) (lf 3375473)) (node (lf 14966579351) (lf 15436792007) (lf 679987) (lf 139649520484396)) (node (lf 1035923583082487970) (lf 102762089264516544363790356) (lf 17047716032) (lf 1035923583082487970)))) (node (node (node (lf 1089541) (lf 58827831877675) (lf 119311441649815) (lf 3244303)) (node (lf 82814444134824463330082835) (lf 31339772698647) (lf 15369789603) (lf 3195211)) (node (lf 972865490711134356) (lf 106115691372719) (lf 8389501029) (lf 3539325)) (node (lf 87650737709102135901454371) (lf 876621) (lf 8389615707) (lf 139651399532616))) (node (node (lf 22541666164741) (lf 8707655931444491223180) (lf 14564270233) (lf 3326235)) (node (lf 10537312403) (lf 94905178124558541550665770) (lf 1044961022799544484) (lf 3408215)) (node (lf 51129237069845) (lf 11806208975238779568160) (lf 8523735143) (lf 94568469331996)) (node (lf 15369281699) (lf 100344827939109294114897932) (lf 14020088513050675347516) (lf 139653412798566))) (node (node (lf 900812294115631236) (lf 1450033) (lf 51133398294557) (lf 3195179)) (node (lf 47832446984211) (lf 68723839311901) (lf 7047274569) (lf 3424613)) (node (lf 1302559) (lf 125908377247941) (lf 958563) (lf 1376296)) (node (lf 56628540203047) (lf 6107603027) (lf 14093884496544902398014) (lf 56628540203047))) (node (node (lf 11678236816) (lf 97318390276241) (lf 69825364451359) (lf 3350935)) (node (lf 18143619768329) (lf 35738356244527) (lf 7315742763) (lf 3482023)) (node (lf 35736342749209) (lf 48933703852101) (lf 1859795) (lf 1490998)) (node (lf 89464347826477860678582308) (lf 102762974726248130400518164) (lf 3227907) (lf 89464347826477860678582308)))) (node (node (node (lf 2483134469) (lf 129205167038635) (lf 999917878962077846) (lf 3358995)) (node (lf 10403111059) (lf 93696104703966975552176150) (lf 1053968771944571042) (lf 3490125)) (node (lf 1269787) (lf 140200551866551) (lf 8389500973) (lf 3441023)) (node (lf 11476983971) (lf 1925325) (lf 8255266875) (lf 139652204838996))) (node (node (lf 40134926016521) (lf 7449468971) (lf 6376087635) (lf 3178785)) (node (lf 10268876933) (lf 1126004373065261226) (lf 108203214782563847118798886) (lf 3539287)) (node (lf 85837127663781805736280084) (lf 12953575613) (lf 13503584176538450182190) (lf 117658213859356)) (node (lf 11342749829) (lf 15906480325) (lf 14020088509751603462204) (lf 11342749829))) (node (node (lf 42334217805837) (lf 3288719401) (lf 68725718556701) (lf 3440941)) (node (lf 118207768879251) (lf 12685107357) (lf 7047258153) (lf 3359079)) (node (lf 6375596055) (lf 1630279) (lf 974947) (lf 100067101294636)) (node (lf 100616656707747) (lf 14295916691) (lf 17114816735) (lf 100616656707747))) (node (node (lf 3288473609) (lf 3959873587) (lf 1576329145188270110) (lf 3473729)) (node (lf 31338296188949) (lf 35738356211743) (lf 16846266603) (lf 3506547)) (node (lf 10625473221738958618640) (lf 99135754527523827993837576) (lf 7852564565) (lf 109963645616186)) (node (lf 97318121824421) (lf 990910679573217476) (lf 3350935) (lf 97318121824421)))) (node (node (node (lf 13221568645) (lf 1417261) (lf 48934106603545) (lf 3408153)) (node (lf 15944596496403) (lf 12752183446) (lf 107598382910851810972958756) (lf 3342673)) (node (lf 10404368998033204142098) (lf 140200551833759) (lf 139104127590605) (lf 85772107743256)) (node (lf 55528088969251) (lf 5436448837) (lf 17114816747) (lf 139652339056726))) (node (node (lf 92919001325701) (lf 11879702695) (lf 104576584825608357357961242) (lf 3227943)) (node (lf 14295408773) (lf 1548349) (lf 1071984270166999206) (lf 3211615)) (node (lf 121508719730843) (lf 55531042086981) (lf 139654017663150) (lf 138548935098396)) (node (lf 15369347237) (lf 5436448841) (lf 16980484317) (lf 15369347237))) (node (node (lf 95118293049477) (lf 3288703017) (lf 121510733455517) (lf 3408183)) (node (lf 118209782145171) (lf 12953559197) (lf 128108608659657) (lf 3506535)) (node (lf 10671579287) (lf 179227241136199) (lf 1007699) (lf 1409068)) (node (lf 127005338427555) (lf 981902380739747986) (lf 1148555359906676926) (lf 127005338427555))) (node (node (lf 11879456909) (lf 3959840787) (lf 1859683) (lf 3227973)) (node (lf 84628054252200188107210772) (lf 34638576148527) (lf 9224444023324234498218) (lf 3187075)) (node (lf 864779649745649816) (lf 128106595147913) (lf 7986798679) (lf 139650460008506)) (node (lf 8560081976655523119240) (lf 990910679573102740) (lf 3178761) (lf 8560081976655523119240))))) (node (node (node (node (lf 1335429) (lf 32438747504683) (lf 103367511405016791359471638) (lf 3326221)) (node (lf 14027071633) (lf 12617810068) (lf 7181459491) (lf 3457353)) (node (lf 119307817394327) (lf 96114251527134608856825886) (lf 68726792478821) (lf 3441021)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 2056315) (lf 139650862661696))) (node (node (lf 13221666949) (lf 90673421238059478307602444) (lf 14564384921) (lf 3195163)) (node (lf 46730922074117) (lf 35737953443865) (lf 128108474179749) (lf 3490133)) (node (lf 981871590655615122) (lf 35738356162593) (lf 1957999) (lf 125354526933016)) (node (lf 10773348921001831055364) (lf 7315497029) (lf 9372081034554964132026) (lf 126459138850916))) (node (node (lf 110512261243017) (lf 12819226791) (lf 14698569883) (lf 3457321)) (node (lf 30238650343447) (lf 68723570860061) (lf 7047274597) (lf 3514795)) (node (lf 8117414157133615939732) (lf 117111747322053) (lf 1657384043480219696) (lf 109962437656616)) (node (lf 30239724216359) (lf 14027423888) (lf 69827243663455) (lf 30239724216359))) (node (node (lf 1302673) (lf 4362477609) (lf 1135028616763703500) (lf 3359035)) (node (lf 963870386419851410) (lf 9298023808194401632412) (lf 15638012073) (lf 3408241)) (node (lf 14966841503) (lf 1646665) (lf 111830139851395718072385586) (lf 105565330604086)) (node (lf 1035927981531652258) (lf 102762974726248130400632852) (lf 3162371) (lf 1035927981531652258)))) (node (node (node (lf 872488965) (lf 10994736874783114616866) (lf 118211661586583) (lf 3260687)) (node (lf 10134659219) (lf 93694038668630720082395158) (lf 15772475619) (lf 3244363)) (node (lf 972861642219094152) (lf 106115691372703) (lf 7315693645) (lf 3359103)) (node (lf 11208532131) (lf 876635) (lf 8389615675) (lf 117661971955796))) (node (node (lf 40133852209157) (lf 4228259887) (lf 977398781112287384) (lf 3391773)) (node (lf 117108525670547) (lf 94905178124558541550665754) (lf 1892455) (lf 3424599)) (node (lf 18143888187405) (lf 11806208975238779502624) (lf 7449927727) (lf 100066027552796)) (node (lf 11611218085) (lf 14027432133) (lf 14020088513050675216444) (lf 139654889193596))) (node (node (lf 900812294652502148) (lf 35737416622125) (lf 68725718605853) (lf 3309867)) (node (lf 47832447049751) (lf 68723570745373) (lf 7047274537) (lf 3457381)) (node (lf 4228112411) (lf 954875284611965060) (lf 958547) (lf 126455112319016)) (node (lf 10846928735012546469922) (lf 5704933395) (lf 14093884496544365527102) (lf 10846928735012546469922))) (node (node (lf 1140957193) (lf 864788446912544936) (lf 69825364418591) (lf 3375425)) (node (lf 48930482233367) (lf 35738356244511) (lf 7181459499) (lf 3359091)) (node (lf 35736342732825) (lf 57729796874309) (lf 16779067602) (lf 126456051843126)) (node (lf 89464347790445215167578120) (lf 121510599237843) (lf 3252619) (lf 89464347790445215167578120)))) (node (node (node (lf 4630814725) (lf 837765199746654370) (lf 999917328870719638) (lf 3522835)) (node (lf 14161207443) (lf 93696104730989123407757334) (lf 1876069) (lf 3178833)) (node (lf 32437673631771) (lf 140200551866543) (lf 68726792429613) (lf 3473791)) (node (lf 1017906985415508131) (lf 1925339) (lf 17114833147) (lf 1753174))) (node (node (lf 40134926082057) (lf 4228243495) (lf 6376087579) (lf 3359011)) (node (lf 14295441557) (lf 1126004373065261210) (lf 108203214755541699262988326) (lf 3490139)) (node (lf 85837127663781805736230924) (lf 12953559217) (lf 140203773485287) (lf 1277980)) (node (lf 15369314469) (lf 13758931085) (lf 16980599021) (lf 15369314469))) (node (node (lf 9887797112474236461060) (lf 4362477615) (lf 68725718491165) (lf 3457325)) (node (lf 100615985504407) (lf 16980091067) (lf 57731139051561) (lf 3408231)) (node (lf 6375858207) (lf 56630687899719) (lf 974931) (lf 102266124582956)) (node (lf 127004935774371) (lf 14698602707) (lf 17114718431) (lf 127004935774371))) (node (node (lf 5435957257) (lf 3691405347) (lf 140202699612375) (lf 3522881)) (node (lf 48930482233353) (lf 69823350956087) (lf 16040943843) (lf 3539315)) (node (lf 88521357631641) (lf 99135754527527676485877768) (lf 8523800679) (lf 116560715481146)) (node (lf 92919941079177) (lf 990910679573217428) (lf 3482023) (lf 92919941079177)))) (node (node (node (lf 10000375941) (lf 59926672416811) (lf 48934106505241) (lf 3424537)) (node (lf 46730922074131) (lf 12282282134) (lf 107598678058756990325784612) (lf 3375445)) (node (lf 10404369013426501156891) (lf 9371810785588751483038) (lf 139104127590573) (lf 92369177608216)) (node (lf 55528357404707) (lf 6241787981) (lf 17114816731) (lf 1867876))) (node (node (lf 110512261111941) (lf 12819243183) (lf 14967087323) (lf 3309863)) (node (lf 7822122132367603810436) (lf 35738222026797) (lf 1044962122311188646) (lf 3277151)) (node (lf 103914654638221) (lf 46734412128261) (lf 1657385143260479536) (lf 139648446742556)) (node (lf 15369281669) (lf 5436448785) (lf 16980484285) (lf 15369281669))) (node (node (lf 112711552966797) (lf 35737416605713) (lf 139103053766813) (lf 3424567)) (node (lf 118209782210711) (lf 12684992669) (lf 15638257865) (lf 3359083)) (node (lf 12819095707) (lf 127008023060679) (lf 1007667) (lf 125355869110316)) (node (lf 127005875298467) (lf 1744981) (lf 2089213) (lf 127005875298467))) (node (node (lf 10805715081) (lf 12684927125) (lf 6913040483) (lf 3227975)) (node (lf 84628054252196339615170568) (lf 34638576148511) (lf 1941613) (lf 3219847)) (node (lf 864779649745649808) (lf 128106595131529) (lf 7986798647) (lf 1572928)) (node (lf 1044928033423917192) (lf 1761367) (lf 3227913) (lf 1044928033423917192))))))
set_option maxRecDepth 524288 in
private def p1226583 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18b6336862c8c0f19b430340658d86019235bc6c30d811a6e370869a8c7b1be431e463b8df218ea33fc6f90cfd1a3637f868c8bd71bfc2f546038dfe180a304c6fd0c1119e637e86ba811b19e4046464b8cf2192a32cc6790cb11a1637d86848c2b1c1430a46118e0a1842334c7050cd110f6363843c875b1b1c1d646b38d8e1aca344c6c70d111a5637686ea8d0f1bb436d46398dda1a1a278c71109e10636388818c8c1b1c4430645678de6159a31bc6f50acd185e37b85668c2b1bc42b344f18dbe13c221ec6b708790eb634a83ac831b18dc0c646118c720632046c6170119183630a808c80cb184403246098c1201922f9c60d00c9000e2f98002918f177c3d2430784ce0c1a437c57510dd215e16588568f830afc3e048c3883a230a439c57510e507362bf81cc90b7109442d483b84ea20ea404c31510112316296847f0969230e1e580cb0809183e3078064901316842ee45eb8bd6000a3e6c33b06e9199e3888666810b021440446298e221f32109c213056917b608e80030bda18a2460c0df053922fe44c85ae917b11bc23587f48c6b18d403248bb8a4e130a31ac6090dfa18d245cc5890b5d21260e18290860f0954134830710920192307c6e10c1d016e02d8142916f16242e648b581820a52413c3cb07cd0c3e14e829b01ae209a186c30f061a01b2405c31b063a01b2353c6a7101616d2459c3cb080d179e37e85e7000519f637c867c916303041aa8406915f030420345ff8df217fa456c413082a0f5c23d48ab8f5a15fc3b946938f3a16043b943918d260e4241cc551107122a6169828690ef04044308332909f11fc265884f10ee126a403c29f053a091c40348a78d9e126a452c42d09ce011c1c248a385460bac13a83290f7e2242450c55d07cd227e06380c30f71215616188548b330cec2cc489d85be0a0244dc5730b66226641e83e6912f16b444ac7e90a8d224e0ea87f29123032c2c0829290230d5c25b46cf90221b3a447c2db0501188e4058622911b15c4312c50d0b59187e37d861e8bf717ec312460b8c160192445c35708fe12ca444c0b70505221e05d82828c8f19cc32f88588bef17dc323488580ca1a5c37e86089107076c14d4881811e0a0a43fc7bd03e5191637d864490fb06dc140487b83e60cc43dec7bd0c89165e2cb87a490f30b0443c468f8d1e0e4243cc16f06591f4e32386ed0c411a863e986a090ef1b2c321459988fe12622b4c5990b2e15a4434c4bb10d212fa43ac42d0b0921ce19d84d3094121c626a802b03e5219604a886490df127c2b083e890db036414e486b884200dc0814869849214f2433c1d5053506860d081f28d230afc19545f1872217c434842fd838e0bf4148486582ba04a2431c6c70c450d2e1a584ac90c31ef430f485f8b66156c24d485d89120d7c26e84be90b7137c1b948598afe072c148485784c2145442a48298b1e0c042bd88290b5921562c782eb0b5a1f1c1954853893621462ad85ac902b15c440a484f8996072c0f647d78abe15643eb46ab8e221aaa426c2d10501212e03283091093183c370866a908f13940dc81fe908b035c036484385ee0caa3e8c7d10ccd1a2e32d87008bd313e42b745d18bd21a2c1c843ed8b1216b2122c4f30a7a092c12282b486e70d7c40b856d097d060e2bd82f70a5a133c1f6417d82fa019c0c1407786ea01dc1b945cf8ba2154c2e748418b260ab241fc5590abe173241ec7070d471bec351483b8af60c0414948398abe16ba346c68d072120de16982b6906b0afc3bd48338f460b2c3ae4831836e0a12417c317063201b2416c46307a20fda415c315053920a62e687e30e011b96100818f04051b5637286d4904f07640364825891212a2411c2e103560a1a28fc1bd0a3e12aa410c1ab103518be382862e903f0c7414e481d83b607fa40dc2e1050120662d082ba902f0d7c20948158b12145c2d648138f8a127a408c6ed0e11203e0ea829e901b1b3c37686a490171b1c3854809847e201e0ad806c8c6717ec31946578dda195a402c6e70d971c14365480383520a02400c387070a0ebc1a947ff87960fa2313c6ff0c4d194e38286528f9302ac141464d8f921b2a30cc6190dfe19323fec3d501311b3637d86cc8ff7152c2a487d78fae0caa3fcc70f065d1f0617587c08fef196c32046e58e221b923fac0650722182c37f868c8fe70a6c14f816301c51fc62b683f109591fbe3e38332894f160c25383f88fdb10ac2c247eb87a2104a3f4c7030dcd1f9e3f186e48fcb02c414147d78b961c3e3eb870e8db31bec36c46658bf619923f1c7110e1d1f8636c86fb0e291f7e2cd856e8fbb05bc19947db8e2a197e37d865e8fb3076c14d84bf0982123c125853c8d5f1bec35747d78e2219ba3eac3d108211f4e382861c8ddf159c2d786ef0fa31c4438047cf88aa16ba3e6c6ef0acd17f603280390c121bf42fe461381760a1a2fac0650bea184a2fcc5f90d4d1f2e3e3832c8f931c1433847c78ce21c0e38287028f8b1b243e1c7110da91f062bf82a104b2072c19482910f7f19bc32dc7110cb51ef637d86728f77046408b87b9800601942f586ff0c1517be00185ed8bde17b23dbc6ed0d9d19de2fd86768f6b1c1435047b381360a1a2a7c003072217b437c868e87db072c15084b50ac60a421f2c3e50a9e0fb20e6c1cd0a5e12d23d8c2610655) (q (ReplayFast.packedGroup 6 0x14ac280853e8fb70c142e647cd8fce14fa02ec05d0f211f0617888788f77103414f45b78b6e104a3d3c2f905f617ca341c375093e1b2c34147998346126a3bbc1f303e206640e18285053e026c06080fe8eb70a6c14f81630e7b023c071473582de1cda02ec05d0ef11bf619887bd03d917de355861a8b7f091c1a5c18f03c9017602e834b0b2916ee402853e8b6f037c23d84108b2f02b4005434b8e4a1db41a587a68ad30a7414f824703c90d2e1a58199050216fc3bb83798912136c255434b84ce1cf42ef834b0eb6099c2ef85f70f12137c2c28419054e1bf433786730d561f8c32285690796165c1bc87aa8b2f164c2bc85cb0f3e149c26a81ed03860a7c45884c08ad31e641bcc4d503da070c3f9829f000a0024047828505060b840e0434b8912136c3dd837905d20bc414e829b0b2e077c2b78097001606fc1a543798bbe136c2c282a70dfa19bc33887e30f6a15a43d2859306f115a626d858509120a0414181ad037e15a400543798832122415e85bb0b7e0b8c2b784a907920ce41bc84bb0a4e1fec2e583e90af2029439a4569812615bc2db856906f212a23ddc42f0b091cf639e87a78bbe1d6c13385df0dfa19bc3f187a50f421df62c987108ec3138c21285848e7b1cf43b0877783321e7c0d1877590361d723b0c5f70e3a1e222fbc2a704ce177c01b84d903e617dc33a86fd0eb70bc43d246fd854e1bf41958879057a1d1e39b837386e602e4141473d8912136c38e87890e7a066425585bf05011cf615382670bbe00dc26c81f30bee19d43d282f10dfa06f440d473386be122442e84bb049214f40f184f3031e12aa391c4ff0a4e14fa38fc59305e20cac387c70f0e211c7621284df0b091c462bb852d0b95017602e87a28e0b1a1437446f388fe12da378c1930add1bb626f84bc8dbf00dc26c81f28c4f0a9408180fd0062227a02ec05d0b2918361e780c30c19096e12d8051044d18662f185df0f0d17b62bd81c70a620a443ed85ca80bb01743d1443b8a2221ca172c4150826175c17241dd83560a0202ec1dd00ba1862172c56d09750176172837300ba02e40a5437385ca20841a2c00b055702b4141420989ae1f320eec1dd04120b8c05c814b00420a22104c34505560dcc39887570eee1c8c0b786df014a10ec10486f086e7077400683450e4a1d7431385df06e61cfc376879486e70bac13a86fd0cde196c42c88910fc6199c155857b10760a4406080c3018e070c2f686ed06e61e3c42d87928c4f1b7c3c8437385561e4439b83730de507760ee87790e4a0d1417585df0dfa19bc32d87e30f4a1d741758275112215ec2c9883b0b9a030c06386268dff15b420846278b2604ac37f8437023a189c35e84708dff096415f832b055e19a433846fd8eba1a4612c869083bb0a2c0ee46f9860215ec13a82a51076184414846198f221be439240d18c32034237cc6f90ef11bee1af83828df31cdc1a287a30ddb02940b782eb10f219cc30f886b04ea19bc32d889110b2177c3c487970f421bb43d241dd8e9a1d743b681dd0e4a1e4436f85e68c23071c30846df8556106436f84250e6e096415280a502de0ccc339861f01fa1bde06587968dbf0aac15284190de61cda2f6c2750af6164c42082af0b9a082c21b85ec83bb07742f3467b840e1ee2308c1c5113d179e3d185958bc61dfa284c25d0a8d07763c8876d05560d140ee8737068a1d3421dc75d0e4a1de41b9c25902de0ccc33986450c3e19bc333865b08420bac35d87890f46107436f8275014a0dcc149828f01f2154c0e2802d00621eec1574373818203c421d85df0f2e1e843d283730af6212221dc4c509be138c0f981a30f4d0d1615082a30e3d0aae2ca872d057e1cc20eec43b03ba1cb4398871d0e561cf412c827505d60cac337865b1122216439a873b0bbe1bb439f41dd8e9a1c94052816f04121d8c3ab827505d621e433786730cb6187c4488859020603f43ad87610056030426f881706be216c2b683d9001620040c781dd0bbe12ec25584f30a79082610482eb05ee1dec2ef877c841305bc0528259066619cc30f8103006200b407e86710f6a19bc333865b04121dec15582750c210826052816f04b20ccc339861f01fa040c018802d0ce21ed4329866f0cb6082413b81c50ded08260618259014a0d9c44f85ef0bce071c33d86f70aa215941f383e908a611341a2868f0346082428482228def0a442bd88c6887710ec39687310e3a1cac399825904ea0afc1758037065619bc339865b0c8a216439d84d903e606640d187390deb136c24483b5895a12ac1da834e887710ec2cac2c105921d5a21dc6f50e821d143a3871f0ea209d41758879014a05bc33786710ce6199c3da861f01fa040c01780330556082c42085df0ea50aae06180a504ea000c44f820705560ab421d854b0aba16541f3845307211bd639286f3814a05bc378c6f105d61d5c3ba8259006e0ccc43081028de30cb433786710ce6196c333861f01fa040c016803700621d643ba86df04ea227c308c1c50336082c14885550c211bb62bd883b052203040e1885a8dd7068c0f946e18af60a4236fc275038e081c148855305591b6e2b583f68a6f14dc24784fc8917122c2b746c7862a2062361c03b01151b062da85ad089e115c2c5868e888311042d282b88d7709d43e0466d8b02230a001c66d0005) (ReplayFast.packedGroup 6 0x1e5c2bc80cb053219743c888e30e0615cc47845e38bc61e8a4ccc5ab0aee2682022c999008a26942f187af0e0a257c3ce879507960a0416e82d10e7e269e44c8778934b1e1c13087650502268e17085e4808b139c1268203007e07ec02285e10efe0a8c3b681d503b2202c036829d01b6002a4d0c52d0e021f0c4cf429984ea0c0414c499f88fe131c25a499d8e4a1e444cdc41d0f2d1d56130875493331064497404589ce0114101415d82ba038a4c9c2750586216434585ae92ab077c14f45e988aa23ea040c1fb010207fa247c1db091d14f614d824b0bb20a7c04b848f0bd214f2247c48f0536176429e486f8f6a1b2c437440d83b613844aa84bf09220a7c14d800b02c6092c01d806c862713842c281db053e0a6c189881d081a25542ec87d8903b076c14f84e10b0a1fcc084881d12a706d4400c1a900150c4e0ed829b053e058c2708585011e03740698285050620040d78995132608044cc89550626254a4ccc37b06c10c4e27081db053e034c06e88010536023c14281af050626544c9820102c60c4c036804506c21f624cbc5790f2d26562ef831505cd264e0ed829b053e058c11f808f05060c7c16b85e4929f16242bc850d09a61f3429585310ae216b44a78701077a0f043f188bd0b9926460d68280931f0b14157498d914216aa283c58b0a0e16b24b2c3e90ac21262475c48111d5229e4538814889f113c4b2498b8abe16b24c4c11302b2043a31ec63d0be5261e42c81cb0ac612d24c2c55d0b65012e14280190095260e211858493030f4421183f692ff162c28585ac92fb1b3c1f6491b838e07143dc45658afe032c20f835712f6101c2b28561052a246c25b497b8afe1ad435886650d0e0a542b184b692f30b3448741838e361c5c3328687030525de2b2840692eb0f4421189270fd622b40b283f712e710fc23d47cd8f9a172a4b8c09f014e17aa309c2df0c2525be388852d0f9925b626f887492d7139c43a496989ca16124b3c4e10b0925962c685ae8faf136c2c244b98a5a12e2323c2f70542191c29682670fad258e38186ac92c31a1c3524895912a16d24afc4e712bd140e281858b0b59257e214858492bb14c429587f492b7006401281fe92b3131c24d49578c9a0cba4aac4e10981254e2ec824b063d253e28684d3112d1c16212892e806b00d41e0894f0e0a15124a8c52d05f2072425cc7110fc212e24a7c4cd06ae0dda20ac0d9082a176c14e48c5898e2312445c5790a5a222a4a6c2850506066415e849b0d9e16d2460c52d121912ae165832a850f0664143434f891a12b4255851d069d22b6209841102ca023c070435387660d4a0b3c415115a059c460494b835e206a4a4c365084a0d8a49ec489072a146c254c379127a12a24a3c6090c02015a4a2c3d107e9250e05982829283123c2b7493f88b60fda49ec029069d210e288853e8dab1b54259480d901a0f8a350c16f07ce1a8407e464784ce0bdc3238842927702c449cc0bd001524de20c85848dbb1acc36e49358ce60ca23dec7bd06651f4e0f987d3020124ce2e0828292630a9c13386de90ff21fc199473185861cc2497c4e70b0922662b980a508aa2264478492d84c21454197892b8f8e16b2494c65b0521249e21187d4924b049415b46639122198c3364923835e0b4c1404921835e0a0248fc2810506009405f491d83860ba414d4059826a04dc0a780590c06182a48dc6870cc124661fb802706a1028e01680a30205245e2af85ca861b0c34422c29b053a078442240c9819203143dc491583460974288884e922709dc13c85ea92230d24256856d07f1243e3f785b4921b0fb43f4c7e90a7d1cc615e82cb059a1d5c40287309217234c14149099206145c483c7b70e1216b2482c1010206030404d829f050a070c0cc81ea91eb15cc052845511ea23c2481c5170f31240616e8282849312fc25d81e38492078a47fc33b09ae12642b083e291fb2394276c75d05020a0c0d588e2823b0ab415784ed023a18b41c848f3854e02940b7886a8e7715cc1e6844b11e616ba331c6b30cc50d161a2872c8b2f1cec05c85968fff10743ff47dd84ce1f7247dc41d104d20161408805050523e604d83e891ef1fbc2d748f58e0e1a8c1f248f38e0e1a8c1f1435f8f120d7c3cb45978b2e1cea478c58f058e1f3a17ec27505f90bfe13a80c705fd23be2b084b691db070c14d48eb8d1e120c2f7425384a60be4195488f837a223a474c6cb0f6a0d040d2886e91cf0c042e548e58e6e0b7c3ae48e391a61cda0cec48303392386130874091bf14a425941a191ba17bc01681a091bb066c0e281ec8c230a44308829291b705cc2f948d9805a06940f942ff85fe0a4a46bc53f0a8e08e4442c885078506760ce849a91ab00c40b9810288b310c41f383a508b100460f6801103e1234e05688d18172002a467c75d037a1e7a1cfc2f10d210e761cf839d07c9233617082e30e591ae634683a587ce0e941f444598be21ae422c48cb886211c2399c4dd0e6523260b682ef0659231e0b6815501f910c61e6843107cd1f6e2c981550fb5230e2c98303117714c42e548b1868217aa02ec05d0e99220629384bc90bb196c3f186290522172c23e81c3117520660dd8288902f0bc43be405d80ba1e8a402c1bb0356165a400c29b053e1fcc19a88808b9314b42bb85c88a031404240849a8fcf))) (q (q (ReplayFast.packedGroup 6 0x1bae26b86ea81c30f443ea88ad02ca00fc00280e08d43070c440460d814a1a8201ac26900691496165892c8a43027c30642738a420e54292426f84de01a413941a1854a0682308c2a50c211a862b986a092a315dc4a8403589b200d2478c2a111e125962ba8964930f15cc4c6497d8afe261a47fc57511fd24262b889088a7315c429c49618ae226621a7c007069d222e263888a920715c4481473b8b1a1cea46ac2a711a9183613c860c8acb0a942b245078ae2141a1bdc4c906f50a662bd82988a6f167429b4359879a0f3c001835891bf06540f243598d020e441ac88de908f133c13381ec8c2f224433286168d431154350423d88fe15d41e5835708360cec25b896107d1079e01e8847040608f40f34963816a256e0da828492af2624073494980fe013210ac215057123c62c782eb132523be36785b29137218407e4565839613442b248938ce60cc23eec2a70fb9204623f84c909350c2e185829a8db314543d4422d8db21c543be421b843608b2254c489097621a41ca84f309511bce23e81c3097d1b760cc89a48c6f0b5c401459989921bca040c0091125012e040804a89f70b640928148851b132423f881083ff0a3425b404b809607fa0b1c29f02c60a6a217c9630b59105e39c80b911e102c615e82d50161102e20386b30c6d10261e58455014a226a1d9c6b30da10dee2ba8598807700ec39241f987aa254c14240b186f616b2042c6cf02b900fe1fc83f707660d4201dc03b007e10240fc84e109ca160c26285df0f460d8c1428281057a17843c48417010a1e7c28680b1132a102c433855d001602f4471879108421a9a058c28505020af43cf850d0ae2021416a80b90ef2002c2c781d510ce224c2d682e90bb61c0438384110cce1b342b68197040a0ab42b18499067602c220bc2bd12461de42c7879f08171e842b8850d0b5a1c1c366859901631e4405880bd0816002a042c28505021784138808483f3138427285df033207e40d481b5053e0a6c18a800b0ef2023c14182bd0f46163c0d8440b90ce224c2ed87d4881317844d7403b8bc200fc01d89ae84e302b4142403b8b0a177c01d8199035206d40db840b053e002c36e80dd012e0a0c1b082bd081209c43d1440b836a06a40ed89490016102c21780dd07b20a742ed84168817177c0d481b50016108c3f283d5057a1e8c0ed81b703520664138c271036306c42b8879e84e3161c2c7856f0ef2125418a84fb053a025436341b18f3e14e43d0403b83b216142f082850dba06c401d8423017a1fcc0ea800a83630a040ed831305be07ea01dc585085e0a1414081d90bc206c401d812b05be07ec0ea88e283f707ec040827083b3076418d829a8077161421782850dba0a0405f895b03b200ea0d8c3150362102c14e403b8bc2177c173803b11de037e06f806c91df202c14e46dd8162024c04780ad085e0a7418985db1292105a2dac57d0ab6157425b86dd080d14ee2ae84068a73143448389a48813076c26084bf0a72123a0d8c5a1062a202414d829d03b2102429d84f70add00ee136803b0362080a2d8c8ef080d05762da854b0b61025604a815c8a6715dc17c85330b9500fe01f872486f7163c3bc403f86f600fc4a6c77f103b17843d2437b86f626c22cac5a90b8a17921bdc37b0b5217142f2870507be26742c487970796165439b875585ba179e155840d1006002a2cac9b311320b3c3bc89230eb9103605c875486f7179c01fc03f136108fe2b8850d121903d62b8840c807f1c1401f8796810b023c4ca829c80fb0b54141403f92ae177c1e5841d05460c84382803f129a1db43d182bd134e087428a86a70e6e0b543bc858f12fa165438687a10cee076c1bd881d053e0a6c11f808504e202b404a82e900fa0cbc0a280f5089214f2353c573014a115435383e68b2b15cc4be87070d9a26cc39b89b50b2a0a124dac199036e25643cf49b3814a115429e49a78eba239449189a692fb15cc2d785ad08aa145447e495785460c8401f87a5129a0af42f282d705c61db43bc83130e6a164c178870f8f421c3c197494d8eda0a041418199035206d40db81af11c6002c3cf875d025605bc164808f0aea1444189829d0f420ba44ab895891e3002c0568738917f166c16b82b68eab06d41444619859620522cac8e3015a224a29ec573117d00fe01f81af0a7a178c30c85c50b2a179230cc75504c218643c247558ec6177c3b2453d8eaa00fc0d781b703520664478879f049a0dec27385850832257c3d087910a7a115439b88e3120114f6263847f0a1a15c44a6853c91e323c43bf494d8136253229ec50d134a1b4436685f90e0e2632206c50d12fa26921bdc4e70b0a076c100837b098214f420647558eaa26c6273858508521e424d4c3f70162002a3aac4e70b0a00fc0d78725083210944d487550bcd26a60d781b7035226a43cb83cb0eda0a8c3bf82dd05a2269c39b475585461d524d4c79707961db43ae879f0546145c3bf82830bc2026c47187a508aa26a24d7c77f135b0a8c3b649ab91c60a0a4d4c2cf0b12226a4d2c5710a1a256623f895893431b940f3403f807e1c924ccc50d0b122662462c577118901164718284807f01142e2803f0bca206c2cac59511e309843ae403f808a257c273824d040600fc0fd81c30bc61c14426877905020a1416e8335017e0024047829d0eda) (ReplayFast.packedGroup 6 0x20020cbc1d510ce123412182b1032d072605580d3021d04be2f2877f0e9a00d42c289d5009a1cdc3c881b90ef207243eb84df07ba1e7c3c487970796106c097875d05c2208440d8283004a02ac005412f867615d44ea873704ce068c21d812f0da20a0c2fc88f883930b04178859304ce13143d0852d102e25bc38d87190e2e19dc35986870d2a0cbc2a2817102d60e84132836709c60f0c3cf8697133e072430442658f4214b43c4836307ce1e5c1e5841b06ae10044a884b3090a22f2026c9d50b0a02dc49989bf050a0ff41fb802907aa002c0c7816305360c7c0ad806902260dfc02641b984ca27c416b859b03720024140819303220ef2223c2670e3d0f9e06c816687bb0364084c10912aa27a2132c9f105ae166c1408009000e12440c88265077b15bc15c844707b9099606c89ea84a7094c4f7832d04ca0cca116c47f0996240a0dcc0d90ad20a7c0c789a682130364087810d00fe201a01ac7a5006a253c213842d08561e843bf87970f121e44084880f053e070c0dc820193d20a120dcc199036e1e7c2ba847f09920cec409828c8213109c3cb842d0f120d5c215879108320304069810911661ac435786870d2a1c540bf81b9049a133429684b30a8a156c24283c1077a14cc45e85c883731b9410082030016070c0dc828d0f3d05fe272888b0f3d05de23f888b0d0e159a0adc15b02fe0c7a020c04102f2042a083c177115504162ad85c7096900d63d2877f084e10b421587970f121e444fd8035057a1e8c2c48105050a026c059892d0e6d041601a87a30b1227ec15e894f0f42109c3cb842d0f120d5c21587910832041422a873711ca041c3d380c101a622cc3568703102a1e7c0a6c1bf035a002a082c1990ae60f2c3d083570e9a13442d7880d0e021e7c35581ad116603042b4403593ee1de4178894f0f42109c3cb842d0f120d5c3a684d108561e4401a854d0aea1e7c0a68105053e070c11684b6829b27b414240358e9a27ec170875d04b227dc3bc82f10b26275439b894f0f42109c3cb842d0f120d5c268842b0f2210641f3844d08a627f41428105053a0a7c123831f029a14b44a8896f0a0a00d43fa49fd8f420d5c40b87190d6622cc06085bf853a16fc14f43e793ee1de4213879708561e441e5894f0f4210b420c89fd01360f9c34f87e3102d27f63a6878909a20a140cc880d0f3e27b60df81ad0016034c14e829f048e27b2406c47f0676203424f49fb85020a0c05580b5020a27e64fc800a8f4f0a7414f82470f4d27e60c7829e93ef0b5c1418281020a0a7c0c789f091bf266438f4241856a0a6c036c24111bd016e092805b00d927d612c832a93e700a41fd49ed853a27c418f89ed050927c616b828313d302ac05a800a8f4f02cc14e89e90215099613287a693df05ac0b885f2929f123c4a749ed80ce056c085801b009927a60598635050a0c7c00d89e8929f1dfc2168993085612a44a7842708321e943cb87890f221cdc3cf8999079627b41428283033204bc3d1858908aa270a097c2bd067615d416b82e10ef21d74178851108761b4c36886770cb217e41978227025e0fa24f6c0ab016a04144f5c9550015253e2158993085a109c4a182e305aa0af43bf894f0ef127a6033804c929f12a43d287970f121e7c3d1899905e2253a247c1db13261384247482d8b1224b2254c4db0951041e0838179100d06d614281b5007d1e5605d882c8f1f1e542bc878e83bf00240ef49e785c6242a4f1c1250131167e2ce859f07311ebe2d089248ee31ebc2bd8770932f265c3d2425785e6095c19548ab82f201b22ebc56d0bae10421a6c59f06990c3e405830e82ff01a40bf448b89160d32422c80b1089010e021817902251fa623c85dc8f0f1fa42d6476f915615dc2bd876e8ecf1e1c2bd87668ed701a41e346938d2615ec2bc876a8f3713842738362891f12fc260829b0496123a312c9e30aee15e43cd41498b3a122a03dc1470292056403d8180869b0d341cc41df83be1fca2a9c5530a9218924f2c79f06f61e824f1c7ad0afa1e724f0c7a50bbe1e8a4edc57f0ed913fe27f89da93bf1e844eec57d0f2d13fe2bf84fe93b71dbc2c0879a89ff15f43b543f588461e5c2c0876c81c30f440708412836713fc28a837903661d72013c3f5004e0fda4ecc4210f11275e04180890401126e26a849a8fdb13843f649d585c6250a340c0030d0127160da89c493a70d5c20045138a2605724e8c1870529273e1df8546939b099c19549cb8a26115c0ae41d38c7a074a3fcc7f90ef9129e05b87ed050a129c0d681bf13930f5400549c781360a124e2c0b505110d2e26f834a938715cc19d850d07c6270641e85aa937f0b5c14149bd837a22a237fc6ff098526ee0e5828e937306bc14446e184ea1b824dbc0bb120126ce38185ac936305bc45149a785ae0a024acc46508be0e6237dc42b022516ee16584ab0f8e20522acc5bb12b10a5e16c81dc834b13542b881a506822652147c2970ab20a3a118c239046207ba1c4c4250df50e0e1c4838309be0d924ccc2670e99184e0d586128f17135426c878a932b14342504993884e10b41b0498d8a92154c2d646e186021b82474c0a711d116ee29685ba93131ba429f49878f6a1c0c4c3492d88aa0f2c20d853c8487058c14d819704860c7a31ac0b300f905d631a8174910306ac3eac1bb0015)) (q (ReplayFast.packedGroup 6 0x24f41cc424588ca0ac207fc0cb116617dc07f4163866219bc339865b0fc6187c3228245006200b430881630abe22ea122c10103d6030406581c303961e5c3d0885b0dbe1e220b1c6730c8a19bc3f1865b0c22110441f82770c16227c23789bb0f2e1b7c3d0878906be1094054413b8e6e0b8c14182810556238c0c8818f032606b414f816305361fcc3cf85750e9a09642d4813b063e01a4125818100ba25642dc85bd09f904ee171859b05721f7c26a85110276103c2ac85c30f42091426144a991360cc224fc73705c61d1c3ae446d814e027c07980eb12360a3c3fb81ea874f04143d083310cde19c4339865b0fc61b2c30f86450dbe1e2426e879f0aea135447481ed03e614040e381c50062189c4b88611013e182c2b1883f0bde11b424d849f074e1a3a11cc0a7013e03ac149828f0abe09dc2e582390f71116e40189aa86e7116c3a083730e5512861418091093b0a040128191001511ee30f889288cf1cac3a0829711a5116e14188030502252c012834488b31ed4205444192261842209c00f128d102e2a588a0878f24a434f437f806a1c921a7c08f031e0d0e012800a856314742e142918186000a114c7370e6a115428241fd8cde19cc32d861f0522040c0e1802b03f9083e016810283ff1a1c31041e78cfa0d0a0bbc55d0b22116201ac0350f49051e2708491028d02ae0e58846806b00d42f2404788aa1cda01ac0a1006a02ac21587ed0562011c0da40ab8efe00d43b682f7014205dc15889670f4208a43c484cd078e0f9c055877905c21e7c2c9820f0eb905de3bf80350eda028420c8427085a264c3cb83c70ef20f9c15e82e10eba02ac3cf87890f220f2c2c982750aea110419d82f702ee079c3d0826109a614443e68527097611f431486c90931079e1ab84c908fe185420586d703fd02ae27281b709520d3c0f3800b01560a120bbc2750b261e441e5878908261e7c2ba844104ea164c17b826102ee0cac3d0866f0ce2196c1bf444189c205dc3d044138952104c3d043c78c6e0b5c1e3441384c21c7a0f3c4e503cd0e1e1e9893e84870af414141b5816e090c1ea8089850a06dc0da40478856011c27388a5070e0d1c04443ff85620f4438289270fd625a40b2847b0726116c48c894487cf200c1e3c9c50f92002a158c79b0b0908a602384e7114a0e1c1d78089878e01a404489a113ad083e13081d78a2225ba0b5c3d901aa16143cd8412828f075c25f40d185920cb2050c5e501a202dc3bf874d006a1db405082b10ef205ac3ae82590542051c3cf839f034619bc339865b0c8a20ec0608871021d05ae170882305121f943ea40d18bca1e44068879707961dfc3a680350eda0a8417b80a1028e1e7c2ba816b0eba0b84410844104ce04143d0858513e2137c3bc83610b2609d4160832b10ba19ba082c2a105ee04120b5c77f0542068c0b587a10b0a144426f878910e612dc114416b8aea24520a3c2a105ee051a068c3ff0f221dfc3a680350eda0a8417b80a101d205ac3cf8585098a099c1f3875d05c220844f887790b2609d42f6844105820cac33786750cb6199c3f1869505220a4c15682af0fce07143ed820f02320342220c73711c60aac21dc7d505110f9e2ba82a1034624543d0871d0f1212dc21d82298e6e1b4c33b83e682d71dfc3a680350eda0a8417b80a1028f1f5c3d08105820a05aa0a1c143028e017c114844108cd11a64c083f906920d8c493841302ca25ca1bec49d0a9a1282158c0b7137d094e05b8933130108f61d0839f0ef5078e3b182c30ead057e26d848903c621a428d8378824f049c00489f0824f166c16b89f10502064c0c8856f056a0ae41eb815f024d0416082823d0abe216211ec52d099e1c4408287e112f9041632f87150cc21a1c0e584cf020a1c420c1c4d50346144446e88b1094105ae17b852d0306173a096c125042a0e62066c917052102a614782930386157c41f85cb08d2149c37f40a188560df401a876d0e9a1dfc3c88737085a264c05085730aea1e8c3cf823d089902862168789084e1e5c3a6876d05420bdc3c8812d0f460b3422a8505117220b40b8816b0e021c3405480a10cb619dc066825304ee17ba096c4190eda0bdc21689930f22109c3cb83cb0f121d34150823d0f420ac43cf8999067612dc3ae882113e21de413a859305820cac33786710cce1ed415783e9025a0f8a25bc1a308761934299423d885a1e242138797039613442a284b70f3e08f404d82828a8b0a8417b82d705c21de43ae86910f7e1b8225bc647059212dc3ae44dd89ba122428f453384b20b2419545058ae60b343e588b8896f06f4140437d88560df2011c02306a10df609580350eda1d343bf82f7054210b44c989d50f4602cc14188e505aa0df412c87790cde16ec13a865b0f3e2164226c2b10f410f9e09580b306fa0a0a158c4db05610ef6340835a87430964255437f84ea164c37086f30c29078e25f84bb031e078a0bac07902e90df615e89f511c90ac62448249097e001c0c786f4819b0a4414980cd1235099629381c3098107260df800a83530f644f1417f807e00a41fc4035806a1e92097c37d06c500d601a812f007a24bc4b489670b0a0d8c1f385e50f3e252c3d087910f121e5c3ae817f0a221b5c36589e4807b00f40e48242807b011c01e80b7050a06a40db89c9007d090e05b828512c6) (ReplayFast.packedGroup 6 0x1a8c34a81f101e6151a018c4d50ae61c3438387090c961a8c366869511b207c40ce8547006209643058451067a25c42f583cf07d503ce07b80f3073a096212fc3c30a8509660188037110904b609685a30731093e31180fc806705cc019887684971ce43af82d5052e105c1414245859a1f7411fc7c703a108f6069829c84730ba4436422985e20b043fc412381b6048c04c421f89a6087a110c2611085087e2b9833b0a1a241c4ca41d18ae60b343e7419788a21a320bbc3cb0836274a090c44b0b5d047604780be81df1f7c4d389bf01260d0a068c52d098e08fa063c1a30a221562061c74505aa1caa03dc1c109d200a41c1405d88720f3c090404592a622043a0402d80f6171419083df008a1e8c16b87790b2600d439282e30e6a1cdc016805d0e9a05dc11e81d10eba0af4068866f0ce2196c33387e30c5e173406180c70ed9030e052859304ea0bfc4c788911082046c238820d04421af409b84530d19011606180450ed9030e2e2832100f600d4392805d0e9a05dc11e822905aa1de409585890ae60af413a80ef0cde19c432d86670e0620ec17f82af0b5e16b4061843308a20472077c5c5064201ec01a872500ba1d340bb823d04520b543bc82750b1215cc0e8875d057a12ac19688c9049e097c2fa86c5032e1974389883b112222dc11c80ef08e210d4225853c832f162433487031082087c2d6404580ba1d342e28321006a1c9403d8177047a08a409581d10eba091433887030c321e7c0db8197008909162e2832100f600d4392805d0e9a05dc11e81d10eba0984255423d83a21d7415e82e905e20bdc17c82fb0ef21db416b82d50f461cdc39a85730b12115405285af0e1a19dc2fd8633066604dc12f8053053a030407e80f9084217f20e8c2d3047a0bc43bc4177857a1c942e28321135e05dc13085950f4602a416b82e30ef21cd418985930e1d05de4d1875c81db0cec3cf407b8b8a0c841ef807b0f4607ac01640d18e6e1cd4068407b83a201ec02e874d0b8a0c8401a85730b121c9422d816f0a4901ee02e874d12421d7202ec3210b8a00d439283df054e05dc03d823d0eba096415e81e9048a1e8c16b82e30ef21cdc0be8735065219bc339865b0c3e23cc3c4805d0eda20ec37089b10d7603040e180ed0f2d09162e28321006a1c94153817700f608f43ae82590ae608a425586710e061454058424382e6182a11ec2e105be08a43d1420f8cb61f8c37086a10b9507b6148839080f701ec0f5c199050101ee2e2832107be05dc01a8725054e00b43d185730b1207ac3bc82c303da01ec11e41ed8b8a0c841ef802d0f4600d439282a702ee08a409584ec83d70c842e280350e4a0a9c0bb83df005a1e8c2c4857303d60e84165807b8ce21c0c28a85ac80bf049403d84fb0132017c2b583db025906a606080cb03521e5a0f5c75d0642171401a8725054e05dc1ef802d0f4608a414b890a82ef0c842e280350e4a0a9c178877903a20af416b82d305aa1e8c3ae87370e6a15cc2c4817683a30bdc3b682e902c505de12c845511ed058e140829d05060d3c14d415f835e2272078c2bd05960b3412187310502119c01280f082770b4c491828105061d2c3a18025035603fe14e80dd001503c649188030689028e053820e805b00d41bf802d025605bc0be80a9014626bc153874d12960c4c3ae87a104c20b24197866f0ce21f8c329877d0ef20b5c07f40a3814603c413082c902de0cb433787e30cce196c063876d03d2057c16b813a82bf0b240b7832d0ce2194c33787e30cce196c0f480ff02771de42c982750dc20bfc42089b1102e230c15785cd0416046c0e884710d6e18fa07fc59b137e0a044a981b701221e7c15c8511040a088a078c94b0eb9031e095894b06261d743d082c904c21c7c29683290ef21fec33882d70d960a040db89b50a221e7a054c2e905e21de42cd82d7117e128415a40a38e9a05bc054876d01fe1d741648259065205bc05286730c3e21ac33887b50cde1f8c32d80f111aa028c25484410c22031c06586bd0aa2232c41f40ff8e9a02940b78999066219cc30f886b074e03c64ce841d01e102a60b7812b01520176095821d01fe0b5c2d485c100b903fe2d482830502009405f8009011e024c0e0829d053e091c0f284890fbe15bc2dc805c81531d343ae82e110360a0c4678025017e023c14f81c31332135437e402d86fe1cdc17180a90bce1d34153802c81530b8c17482f10ef20a0c2cd8925093a0ad2016c37f006a127c09d876d0e9a09640168419133a108420e878901e20cc407780f70152190408281f30f421354399879e81e31e2420c866f0ce6191405480c101e207ac0e181cb01db216c3d040a98fc6196c4dd87a106be02a2016c76d0e9a096439b85a902c605a40b9816d08da00b43bc805d0b260afc34882750892117c232866f0ce20e6432d86670fc61ed427582fd0df20abc2e683e50bea10dc19f8390805b1d3412c876d0e6e058c0b9816d08da16a408287a1005a071c29880ff0e361994325828f01da07aa07fc5cb0b9e152c2af83c702ed00b63b6874d0be6182c016879f0aea135428880ff0dbe23640f681a108820f3c32e86610f6a1a541d288d681ff1904321865b11d21102016c59b0eda1d34171815f09120d543ef824504961e5c06580ff116600b435a86650881092e26d873307ae)))) (q (q (q (ReplayFast.packedGroup 6 0x49e22a80a503a2057420586a90bf618cc081813700ea003c1d5805881ef093c2ae860c81df0ba40168127054e03dc077412785d200b407b80ef04ce0ccc33886cb0e061d740958281033206f412584d50a1a0dca090c58d08960e0a082c39f074a1fd207bc12b1246200c1a2840d0e5903be095872b0ea61ebc02280f6815315cc05440cd88a2144a054c58d0241028613d820b1081023e1aa83a68107168c10a403d83c60b2c41a402d811e00f4382808f005a00f6041808f0e3a076c1d080ef01060f4404784290f2a0a0414187e5017a00f439a89990f42002c39b81930fbe08a43bc4083807a03a404781db01de10a404189ad0e9a041405483a10b8a1a4c3cb89990eda028419881690e6a118c05d83c704a60fdc0a5838707fa1b6c1ea8021068e170c005812d07310286065866f019a196c093879f051e149c24480a0820b00f4074808f01de076c21480830209012621484e3009104163d081050ed9020e14082830b0a1d6c123834a80930d241c283810106012400d80191221033626a80cc84a715b42488370819b19bc33986750cb61f8c09380cd0c8a1a54448852b11b209dc41f82790bde11ac23785f30d1e143c4e742478eb601ac123873d0539076e04781db084a24bc01e83a105ae1de404781db084a0af43a682a70b0a137c20941db811e076c016c92f085200b20edc253011e00b421483a1057a0b5c17085850ef2137c0ed425387ba00f20edc1db0f41083e2c4888c83b7111c470871e82570b54169872c811f03bc04783a10b8a0d0c1d0808f01de02a401e80e9064204ac02581b70386269c1e3877903ae26bc3b686e10cb619bc43c873683af0204178412b8742023c07780a9007a076c3bc878906c2083c0eb84e1064226bc3cb876d04a619bc43c87370256179a0ebc1d705c206bc41087e512720a22107c3610b8a252c0eb84e10fb1075e2c9879f0eba134c13081d70f41076e16b89a70fca254a047c74d03b6105c1d080ef007a0a9c07485c5011e1de42c9841f12ea0d8c26d84890a3e083a20fc423004e1f5c1b1408f87a2023c3ef897509120d8a20bc74d007a076c05483a10f1603bc3c484230f2a0a9c13380370e6a0cc443d81990f3e04243ba41db81520e8401e87890e9a0ae401681db05c6221a1e3c2e30501076e01b82a70e6a266419883c70ce6187c32289050dee1db2016c1db0059023e1e884230fbe122404740a981520e821e6c5190a160e421cfc44b079a14f2178c1b712760a12107c2f10eda1d343ae820f0cde0e7a013c3d10fd6249c2db80dd087e110c013408f87a20d8c23487eb124e16dc047843f0b4a009e013856f091a002a15cc2b90f11104e46f87a0881f1e243cb876d0aca1e821ffc48509650e9e06583a6841f15ec107429184ce122426d803709b224c40f8819903860a421d3c65b0d560e9a1eec2a70e990f6e3a683d791061e821e7c55105250f1e23d8100874f25dc4484371804e26a217dc2d5110d0be621180e08573107c3cb402d805a1e42077c0ef0f2109962b88517114d094e065865b024e099414741f392561f720edc5c501de1e3a0dcc029001504b6279818f0dd902860e186ec809b017c230845d025900f6392803d0b8a0c8402680a1006a15ec3b787ed0e85059e0d7828481431c94026803d0b8a0c840f4816701421a4c1298770821314440d186710ce619d436586450d2a0df40f983710a8d01360778725007a171419087690af600d201ec725021203bc2e2832102ce06e4215803d009a1d420dcc5c50e920edc0dc879282131c940f480ef0b8a0c840ed83a101420424215804c82131e4c084878e83b7171419081b98aee00d20b3c5a9074104be13984fc82570af43d888cc81df03bc09741278af6196c3f18917112103be07783a1024e03a42e2802d0aee15e40b381b902560b8c14182b90e9a13840ed89670f761f6215cc74f1006165a0dcc7a106261d320b3c74b0c4a077c4f3831281df03bc097c02d0af61db2077c02d0aee1e840b3871d0f120e84093802d0aee15e4077877905e20a9c09782fb057e127a0b3c5c5132e00b2077c2d7134e26fc0cc809b0f421e5c38e81670912264407741678f120ae43cf415b8a1a10844e1845105f904be09382a70842136401b82f8824f00b42bd85790b8a0e843928127074e0f7c09782d707ce06e2093c1e907be049c3b6812f864227543cb80d9084e21b42c2816707ba056c09741278c6a06e40938692876f123c4b343a78ede1a4c3a1842712cd04be09781108213036421381088743171419085e4873b157c14940cd8fc6196c29881c701990e0e1e6843c86b30f2c1ac418384ba060a063c25d018d04162bb810486b3155c1ac41838aea060a17ec57505f90dfe2c0861686f315dc25c40c78996031a1b9c57110a50d3e46683728687108c1ff406f80de104a02dc2d900b502ae15080aa85830b044d8433f8ae226520b5c42702d505de2be8176851b15f4146412d85b204b218fc2db1371008e1db802282e309ac0b8833285ff231c21887f4809713940db804a85fb108419d84d312ca126404f80a711d5090e0b6824285f723cc43087c085f3099c19582b10ce5093e0b780a5049e074217bc16d11b50ae626a8421067624c443786428563187c322877685230de439184bc81ef1d0423388a881e71c3438387090c96) (ReplayFast.packedGroup 6 0x1be14e80c110ce220c2b580e901ba00ec38283630baa10444a98419050a03dc47140658002015e02b8778803f007c031c02d0f49018631c8376803f00043bc82eb05de0bb417483df01d2015c14e80c1003e0a9c030899d01ee0144022873680a30f7c074899d054e163c161857304ce1d743cb851507960142030c29b0386163c018821d048a23940b1404585be01c2018c2a70b1e0b0c2b982670eba14542d680310e1a1e7c33b876106661e2426c80f2803f0a740608061003e018c3a683df01d2267401d80f70e6d007e10e829d07be0c8407480dd008a0a0414282df017e05f400f874d000e1c140ec80df04da1b0c1e283b1072a086a030c5a90642018403182e700e1018e3a6805d853a220c433805d012e036c138856f036e12541cb84f70fd1018614e85a907be0c8407480dd00c20b9c48f4061853a03743a6805d90ce002c468895a80af0bac3b640518b5a1fbc2b9858f058616b438386a30e1a19640b982430c06015c112805100e5015e2c78573041a082c4b88104804b02e440c400f85020a0c0dd8091017d0006016805705d2000416582cd00490006016800f02de000402b82e90049015e2d087a4804b04ac3ae801584261cdc471892508750006007832702e605b40b7802d00020054012405188a20ea41f140258552212c119823b0ae6145401280a912fe033434683910d32181c03986530dce14fc26c8062804b1c2434a870d0cb2089429f854309b20e8c1e180730c0e1a7200ac001001e0c94193817302da05bc15482e9005a0bcc00a806101521604065860f00ca182435f864f0c0211cc33686b50cca196428a857312fe16b40ae855f08a20a5403981c50421005614581e90ae6183c30485f30bea182c35f860108ea00542c385a10b46169439f879d07320b541cd85150b5a1c0438687070cb2192c3668073040a0acc08a85210342060c26784d90f561eb4399878c802b03bc15b82b5022a08140288573004a09dc0cd81c50446194432b818d0e122142000c00f064e05cc0b6816f055215cc01680010a2a01741e5841d10960054054897f019a2634119823b072217442f886070d2e1afc03984730ca2194c35586e70802150c29f836b00c50056119823b083a0f2c28a85730e021c3438387090d5619643518695044a088c2a1853f002a0e8c02b86010c0619e434c807500c61cec3ff836b08e603ac201405d85d2017428a82a90ae603bc42582b7046e08cc08a806f015225fc06685ad0d1a17442af855b0aba1a6430080730ca2195432986a30dce01d4031807d08420fa203ec09b013e029c2a78287031901ce1128223002a015a037c23304761454380870d0e0e1c2438586590d461b3434a82250446150c00a83a300ae181430086030c7619e434c847500c6048417e85d1034e162c24384f080c30bcc0b9816d005a1c04355866d0c1e1afc239838b071e0182000c2e9001e0c9c19282f3000101862c080cb083a0f2c179832502e615cc380870d0e0e196c35585fb0d4619b403982ff0486163422580a712e2244c03086ee800300b40b7805d02e605b417b8001048501762d087530e7e015616a85e6800314542b980ef056e0ad408a8205004a0004054897f019a1a32000c2770002145403286e30ae61c0438687070e12196c32c86a30d2a08941118947030e0e3422883a3075222542a184c50a6a12c42c28295083203ac1f24051879a02a4090870a804b15cc01280a912fe065c0ae40258e021c3429086590bde089400a8222801f03a401682e9001e01bc15182a7135a004c1918455014a0aa428a815d0e1a1c243198695026a04dc0a7805100aa212c11d853f098a24dc0a7845502ba1c2434a87070d46029435383e500ba01d434d862a8027004c03e82b7056a0a0c14d8091032a002c012828080fb0aa416a80c300761cfa031c0630476097a03ac0630476150c29f836f0785004e2d080130ea61dcc39f80ad10ce2342037c06f08aa003c2b980750a2a243a037c00f0ae601d419986710e0601f428a85ad0b0e01ba039c02d05ea19b4239868d0d7901be17480ef00e20ccc338865305d203bc15a8205044a088c00a86750d2a19cc30f82f305ea01bc20c894700e6151c262858481df0b5439b406f856a0814112822300de06643d9810280fb15cc2288519121d01d6130800e80e3058c3b640618aaa062414a40398bce1d32009c5a100fa1cfa007c57305d200b407480ef014a115400782a3054e004c03080390e0d018622a80a50ae607442c38837022a04d431880398d4623ec09d40138eca00ec3a0400f85d203bc0098671001e08bc1994013814a04b2007c2a901de115405282e9005a04b4338833300ea003c3868633026a04dc0a780711095003e01682e901de0294007812d0ce20ccc03a861d084210640e885870aba162c133845501520294154857305d2049c41b80cd022a04d431886a307d617c4347866b0bfe0c24030815301f2004c01c412d88aa18bc381813503a204542c388370eb901d617a802d05520c1c077800f0842106422a80a505d200b409380750e1a18cc09a8115106e16843a9892f0f19049e3a0892f0eb101d607781d10b1602a417a826b00b303343fa400f88aa029400783330ce21ed4381840b03a1003e22a80a5024e1c3438385fb0c661a8c081813707ca01d400783a900b1)) (q (ReplayFast.packedGroup 6 0x70427b85dd005e0fcc497835080d70e642ce80630ade13dc249800b12b60a1401483f9084610ac3f981e500d60c6c3f4406f88c211740a4839880cb167c378402f81760f541fd80bb0506118422e839907aa02ec142819900c6118c0048005062a0ba44db82bd05be04f40e087fd01a61de401787850f021e0c2c78538805f00ec0f482df057a00bc39487210e4e15c403a405f80be0f4c1ea8013017626dc17d8283050a1fcc17182df028204fc005802900ca06040ac880680cb01a404381e5042e09cc1dc85370731017e009805e80c716744a0405f81760a0c14282df028227cc0e04013817626dc14181d905be041c009404588f2110c1cb8044802707a401d877f00261c9202ec7fd13f1016e0a2814b10ca0b7c14e829f1016063c0e081f503ee022a02bc18f0535015610c86c6809b177c017874c807b0b64026402f80b600f40748055005e020449d8166805f257c21183d113061e6c0174055807a01540d789c680ab1e8c02d803d00aa1de4398805d035e057c4af87350572017c2c180010eda00cc02b83f504ea228c196824d03f9017e39a873112d2259c27f876d00ae1e5c3cf832d019601c202ec0e9084624bc4c189690f36038202ac9230079014617482eb0ef2168416988a9042624ea01ec74d0027004c074803d00b601544af83130e6a075c39b875d0b8a0984164833313c21e5c3c489df0f421e7c337851506ae15c43e1859900a223b202ac31312be0d8c21183d1005f249c2ed886712760222009c74d0bbe00f439b87a30eda1d7402d8515059a05bc13083330ce21c0c0ae898d0cde1aac32d895f0f12004c4c187970572032c02a82f305ea00ba009c78901d213943cd84e10f3e0be43d0888d0f2e0ae41ab801280671e442118796805f05bc16483330ce6187c33886530cde196c43b80fd006600bc04e81330c16244c2f589d1044d01561e7832d0cde19c432d8703131a0e742d6403d8bbe00f43ae405185d20c5419687790ce2163c4d9403d8e9a014401e80550a2a14443d4403d80a2016c02a805d0b0e168401e87a30f3e15c413085ad0e1a1c1c33b86cd09560ba41ed80bb136a0a1202ec05100b601543d188330f3e15c44af80bb007207e4044807508460ba402e40558642015202dc0010f21015627281b703b20a140fd81d511a501462ef874d00aa1de401e876d000203a43d187910eba09d4175895f10ae09842a4857106561e7c337804b0cb6212200ac26104421b6429f4013819614ea000c06300de00b4074800105460a9c4d68013059a0192009c0130ef20b0c15f834f00a1004e18a8012801f176409740018bbe1e8c03782bd07be03a416682cb05861de42d0800100e60c54396800f056d000603782c30ef20054056876d00de0b340008736804b16ac2ad849a800301bc15e80a7004a0a5c4cd80b90152168416582cd0ae600041ef80e90f2e2664471800b0b0222a409289250332233c0a183190a1a05a4072884f066202643d0866f0ada137c0478248802b01bc161877900de0b3439b80b9014e01bc16682bd07be0c840748025052e168400a88e3001620bc18b8319137a04941ec805f00b6020c2b7808700fe12541a98388817301bc05482cd057a276405680a70b421cdc3b68789002a266414b802509b200dc18b831911c6002c02d88a9035205a40cc87d2815b03c403740a983d203c2053c83300dd0246286809080df01bc031409f91d61a3c062867f06b622ca048c4210676134c39d84990ab61584446883d02b501c633786710cb61c0c149855f111901be03780e900e101be000806f02de0294048806f02de029c04f89990ec2177c3cf87a30aea1154286890e8123266c0488030813f1e2404f874c814f1c144ec806f014a05bc00085df01221e8a051c0a50ae617a204fc16f0002099c04f409188aa0cb404884590ce1027e194886111e5024611f832c80df03a40378071854e00ec3a6406f8bbe1e8c038806f0e6e15cc00080730ef2163c47e851512561a42039c5a1062a0b5415a892505020a0c0c888d080df01c42b9800101221074037872f0196273433786710ce6196c381861f11220a3c28180cd015209e413b81c70d1e1a342f78243014501be04880710eda15cc0168001064203a4037877900e6273416a875d0cde19c414b80250cb61c0c471800b1122017c224883880df16042b9806e812301c43cb876d03d215cc000899901220cac257866f0ce219cc33a865b0e06191434286950a060334054868f0cfe0d740538421013d029e3c4835f084a137c17280c1051e070c25f85d70981027e01b84d9052203b41ba409183d215cc4cc87a10656133c0e5866f0ce219cc32d87030c8a216428180cd0152004413c82770a9d01f618a829a80df163c03740718e6e15cc000807111ca01d6130851506561f1c058406f883a0f2c06582750526198c1bf865d0cd21ed4156806f055d01ce1308515065619bc338865b0e06262c448407188b61d32037c43702a213bc0c584730d7a25c435c40658bbe014601d8750808b12542b74031805a2782000c02d0002278200fc161088a11e2000c06300021de417582ef05da007c2c382e900ca01bc14d81c30e9a091439b804500620142037c01f05d2019400087790586161c1ef80e91106219c14e80c100de267401d80f711c60a140cc81b70361) (ReplayFast.packedGroup 6 0x21c0c280a10046012c32186e70e261dfc4a686eb03de005c29f8589102a099415281c3078208c438085630aaa1db418581d30cce015c3bc40a180620af416788870e6d021e0248585015a1e2426280ed004e24ec142817f07a21e5c15c80868093009c3cf83df0062108c21480330f120d8405780a101d6045404a893b0efe253415e833505a20a1418f84d307ae1de40cc875d0eda0994065847d00910286214878907be00cc2118419004e1e7c074874d09ae028404380e501861db2050c74d0eba09743ae80af004e1e7c3a681a30062145c214878909ae108c1b083df006610640438009017a028404e86450a4e2622057c42308520d843c483df0066106401880270f3e15c407484c5015e1d342868037010e02f4072876d07ea032c15280c30eba097437586410c86191432d86ab0d961ba43cc85630ac20a5420381c30152149c0d1837d06d21502061c21d03ba0b4c47282db0ef21dfc4cc82c0810f1d3401b80270f3e24ec142828303320af404381c105b60b7c3bf8735054e266443f408785060af41428199006e00c42868571000a00340dd875d04ba012c3bf82d105ba1de439b80a10c86192432986cb010e218c12d8223044e06740998131040e032407d40a1806e03a437581ef054a070c3f9876c809724c4011864280931db4013879f0062028406181c3022a02544a682bd041e1a2c14c4027804e108c2148361009202e404c809d009615bc1ea814d0fe1012e2e984f901b101261ef8027006610a43c48357084603a40188049036e075c025876d038604543bf894d109a1624266877906020de208ac0e9005a00ec3d2404987be009c01984290f120d5c21189dd083200c43a680f1006e1344024877f005a0a9c3d2800f0e6e1cd4166803d05d2099c03ec2a7056224d2024c74d13ba00c44db888f0e6e1d74167851504ba178401880730f49009e0748115019a009c03e8117125e012208bc115004e1e5c3d2802d0efe0334018878906ae16144db888f0e6e1d7416787a50aee00c426284e50e9a097428a8072804f03343b08053004d045606685e10efe03a401d874d054e266401884cf022a01f40248789057203c401b800f05621cdc39a8673059a0cca08ac3d10ec2014c49384770baa15bc245848d12760fe2018c5e300621dfa01dc1e9007502563f2800b12a60252048c57307c60fa422a809b12021cda01cc33b09a614342c4836713b200e424c81150ac21c1c4e186a30896056a01cc36713b21624286833b00ca024415e86d10d121cdc1b389d909a600e401b820906aa045c06388fc822f0a0439b803905061b3437488e3017a063c0d580a90eba03e629380f8822b143444682bd03d621ca048c57101221b3c107410786ae15f445983b306f500f614e829b0182070c080861b0d561f0c2d8402788460f44013803d094e22b2040c2c501010416213841481fb026405c84ac81b3160c06c40f984ba14fa07bc4af0b7d03ce4b687a080db12bc036405b895e016a078c4af081d03be1db87a081db259c3d040eb828e1e8201ec4af007903960ef87a081c721143d040e183661e8206fc8250f4103763f687a081b71bd43d040d990d21e8206bc71d0f4103363eb87a0818709243d040bf861a1e8205ec4910f4102ee25784e88173136c3d040af89c21e82056c4df0f4102a626187a0814f12f43d040a1897e1e8204ec4bb0f41026624487a080fb12bc1b24053895e0d8a01ec3d108d1009638586d10049004e21580b700fa07e400940178a2a1422001c3010a2a163c13a83ed10520134380870d0e16045c08c811b0cce1f8c32c84711082028401e86bd0d7e1b1410680030d1a183c029845704c60efc1d68017044d025605e82888083034c020830e809b0abc3e885ac807700ec02640238e061b2c0d18022811f15c428684d3093102262028401018a0ef2043c6cb0e06217a041c311047901fe2b8807f045902062c982af1082045c08c867a80ff145c4774013807e0fe4002801280fb10ac497407b851a1f14408406d80d60c5441585a100fa035c0e1806d096a0aec2938809088a1fa203ac3c9115e0a7a039c52d121a14fc2a686d480df164c473406b81b220aa032c4550b561c2c05285f907c900760ff828c8027007400940638ece00d202fc26904aa1fd202ec515059e057202dc5a1062a090202bc305055e05442e640458a7e151c2978174808714a41ff403d86060ab411a85ca805f1f0c3f188c5123a1c42014c0af0079008e28b83728027255c087400f8176003c142801307f60ff41e883d50046063c21587f2804702ec142800f00260fec1ea814d03f20a0c16f81c100420f4c1e883fd05aa10ac02f8145012a207c094401381760a140078013035a12940dc83d5005d004e05d828500520a0c16f82d5001e2604021802306a20e4c1d7805b002604e40e0805d0012015c0ac80e30636041a021c0bb050a00a414182df12be07041a380bb050a002402b818f00ca0c74405829f07a20fc402180e2805f0fec0a4834d0add003e230845d005e15ac1cc83ef07aa0f442b6888702820b7c16a8463017601141428057032206b400740458016256c1428585003606fc08982730fe6011429b81e1042d011603d876b03c900be443813d05be118422e80bb00de01ac002800902460e643fe859d00c60374142856f008a))) (q (q (ReplayFast.packedGroup 6 0x22c0b48179065e0b9c174806b0b4220243f4801f072e015200cc0030f3e00c4286857103320af400087250b5211fc26380f5134a1e9436486cd0f861c1c009876d004a006440e800b016226340dd806d05cd009613f80010e4a00c42d481af12a6034c041804110560b9a009c0310f3e06644d286cd0e0e1b4434486c90f861aac07a84c708fe14340008725051615fc0e6801d12a605ac3cb80130f2225ac3c483570676106c0bb80430e7601dc083815500b10076018879f134a1b4c325874d01562532001c1bf001606dc00180010e4a00644ed876d0e9a125c46781bf04fe066415e8031004a00a421684270f121e5c2688357003a033c28a825d005e01cc015894d021602ac15081690f7900be0e580310a2a097403981ef129a190c32282a10ca61c0c374887f044e0574098804480531614086810f09c62522012c03100021c9425387910ae606dc001801913b61db43a68497119e0af406080d5012e1e5c00e858509c6128c3c4856f08360d5c28a8587085e22ca00ec03100021c9425387910ae6072c15e8419085a1e242688357116616d4356897b0e060a843bf82dd0e6e115428a85b28033034c07b400380021c9407980cd017202642538993084e113404e80d3053a0cd42ec899700690006018801d0f2215cc000877f004a1e7c01480cd0832253400c82bd05a20b7416d83350ef21cdc3ae88f511320ce42ab83cb01fa1e5c00181bf035a03fc3b64019850200743c8802f014a00c422a80250f3e00043bf8991005225342c485e1019a106404c80b9003215cc2d48199037e06f4467800b0a2a09741418093006601944c3856f0f2e0ce4321876101be1e2427a803709b21b7c29181ef054a0e4c0e1876d0616169a017c0250f3e264439b828105560722014c019003a1e44000877f006215cc4a6852d099e00a415e82db0eba145412e890c8053006400e87910002133c4a6852d00621624012879f0ae626441408283119e238c28a825d059e1e1a012c019003a1e44000877f006215cc01280290b12009c063850d0eba201439b84550b56258438081cb005e1db2013c027006100a600e879100022532013c2bd05ba0b6c39b875d08aa01fa012c01d0f2200043bf8031004a162440e4025806200743c880010efe143400c84d50ae603a4013873705ba0a040cc894d0bc200e43c480d70f2e265c4ce83cb00520d0419e803b0d6a1ab435886af0d6617ec36586950e2a00940ce849b0a02112c1f085630a9e0314046803d08de053c45b403d872218b402f811f0a7e151c461895d04b201e407d403b803a1e44000877f00621434013873705ba0a040cc894d0ae600e43c480d70f2e03a44ce8029067a0d041e585e1132e006426a803d0d9a067424d808908d600ea01ec01d0f2200043bf80310a1a009c39b82dd050225342b980390f1202b400c84d50dd2240447180bd03ba063c3ae80f9014d00ee240809e805300743c883cb0062006426a80010efe0cfc36885f90121009e00e8791003200c422a8573006616ac3cb870701ae1a8c366878913b223fa00cc01d0f2200043bf80310e9a1d5439b8019129a17842c480270f3e00a428680d700661e5a013c031003a1e44000874d003225342c4877f01da10643aa87370ae606dc07080fd0672019200cc01d0f2200043bf874d0eaa03a4013879f09ca06dc43e803b10620cdc19a8203053a006408e403b803a1e44000877f10fa0b6c3ae80310eaa1cdc0db884d0ef20b1c2f087a50aee16242b9876d000614540194027803a1e44000877f0e9a1d5439b80a50062115423f8027007624bc3c489d906760f9435287b7011d00ee3d280310b1200743c880010efe1d5439b841900521c143cb80a30d4a1edc01d82bd05b6102428b875c807700c436e8280806715cc22a89c1014500a63d28791006215cc01c8788804f00743c880010bc21dfa00ec0270f3e00743a68049007604544a6401d87be00a4019804908521e241ab80270f3e132421189dd083203a401885a903d203c401b804b057a01443bf802d054e1e94007817d0e6a00f4174880b062a01f4173824d009e0a1404d875b0206070c00e404f81d203dc11581bb0182013c080808b0c420eec030405180960af41ab84c913ba11fc018857105a20b6c3bc875d0b1e145c0d1822d00fe01ec34186c90892070c19c86ab00ea1d6c1fd404b8fca0a0c14087f3031e24ea014c0490062009c3cf857100521e94016877f0076031c3ae82db0506077449d403b8a5a00c4286802d0efe15dc2c485710e9a00ec15e82d105b603441f685390ef21d7413182510e02067c3e187e3118a1c4403785c9039e055c31e403b90060252014c0270f3e012407485e10efe00ec3a684cb08fe0f7c01880290eda161400780bb0e6e1cd41b382cd04ce143415385710fba243c338867308ae1b2c381864509321b0446c81e6805300c43bf82a70ae224543ae80310a1a1dfc2b8826710aa1de4074804b127622a40dd800b07aa00a41b887370e6a11244bc404b84ce135401687a5006215c40c2861303561cdc39a8051059a0cb433886730e06191422785070aa6272c03888d903d9012602480ed0e9a00c4013879f0ae21434025875d010e077415e82d311ca0b6c3bc877f0b1e07ca025c04901da1d342c2825d004e1e7c0d180ad0f1200dc018850d098a) (ReplayFast.packedGroup 5 0x2dc21581b5094e0a1401f874d0f3e1e2c0d5818f07a214343ae8361004602a437380f880130004392800501e6000c00383df00121e7c0d680da801300c42b9800500021c9407987890a1a0cec269800d0e0e1a8c3668873093206642b08285013602cc02383ea800b00043928003001200143a68953050a02dc3c8803101661cdc22a8007057a003c24684e510ea0ed2007c79100021c94018879f12d614343c4808506f5001600182bd00021c9401885a9000a1e4405b8285033206b40d5818f00261e7c3b680f505361e9440e8315001e0b9a002c003099e07a415e80010e4a00c42b98015035a0a1404d80b30e6e115400c877f133200142ae858f0ef20b4c3ae851500ba225438386a3002e102c1f5858506da138c3c4400580321dfc01687a503d2000c4cc803100021c9400a81ad050a02cc39b8455013615cc2678185057a16bc380870d0e0e196c33b864b0d46005c2c284e30f12014c4968797020a1db44ed81cb054200140088257066605c40f882f502d200ac3dc811104f222d200bc0310ae610642138016803300c42b984cf057a0b6c3ae851504ba230440e4017904e1e5a00ac0310f3e00542f080270b121e9200ac01706ce1e7c23f8003006214342b984cf03d2061415e80010e4a1dfc4cc800d0e021c3438387090f8618cc3668695034a269424c822d0a7e066419e875d11ca14a4297828506b20b4c22a809b0ef2163c00a876d003209f408c8629009a08e44ee40198bde153c4f7811b026900360188573057a003200bc0310f3e14342b982bd0f120dec3668707001b00340ae400380021c940018200802b00c42b9875d11ca0b6c22a88f10efd001615089cc80070af4000872500620664001879f0ae2143400c80f30f12001406e80ed0f221064439833b043e1b44366855d0bf21c1c1f1800d8162011a002c0170eda000c3cf80010e4a0064079878909a600c42b8827f057a16a43a6801f000a00340dd801b0eba097401087a5103a1dfc150802310ae0424373877906560ccc00a85a105d205a429385dd0226042c0b2842701cd008612e876d09a600c42868571057a000439285c5005a16241f680631212225c38082d105ba158c24183c10cce1de439b83010101005e0008725003203cc3c480030f3e09fc0cc82bd006203bc00f801b002e00b42c4877f043e02fc0bd86fb0f21007e0008725003203cc3c480030f3e09fc0cc82bd0062070400582d30ef2163c10f879108560f540bf40178032000439287a501c603bc001879f01e61e2426981bb0042006c2f0874d0eba097403380690f3e0af401885a90efe09bc01186710dce005400b85270776)) (q (ReplayFast.packedGroup 2 0xa040008725000622243c883e70e9a1f240188199000a002c4a182831322077439b809b0f3e1d7422a82cf0a2e001c3c480f301ea01fc00e87a50b1e1db402d8778800f15cc19d84d706fa1b4436685f90e0e26141f5400580021c9400180b50505000e000872500620af40018007000a03cc05e80090f22) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1226583 : (runProg 6 (evenMask 217) (s1226583,get4 s1226583 0) p1226583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h56 h89 h90 h92 h112 h123 h124 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3925 u48 48) u112 112)
  have u67 := (R (R Z3926 u48 48) u112 112)
  have u33 := (R (R Z4089 u48 48) u112 112)
  have u97 := (R (R Z4090 u48 48) u112 112)
  have u39 := (R (R Z4118 u48 48) u112 112)
  have u103 := (R (R Z4119 u48 48) u112 112)
  have good : Claims4 f s1226583 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1021 u92 92),Z2191,Z3372⟩,⟨(R u71 Z366 71),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u57 Z2493 57),Z3651⟩,⟨Z571,Z1566,(R u56 Z2754 56),Z3873⟩,⟨(R Z809 u112 112),Z1865,(R u57 Z3015 57),Z4073⟩⟩,⟨⟨(R u65 Z67 65),Z1082,Z2238,Z3436⟩,⟨Z447,Z1399,Z2567,Z3708⟩,⟨(R Z625 u5 5),Z1606,(R Z2801 u120 120),Z3941⟩,⟨Z876,(R u37 Z1908 37),(R u121 Z3144 121),(R (R Z4148 u48 48) u112 112)⟩⟩,⟨⟨Z184,(R u71 Z1167 71),(R u101 Z2311 101),Z3508⟩,⟨Z493,Z1503,(R Z2645 u123 123),Z3755⟩,⟨Z694,Z1732,(R u56 Z2882 56),Z3980⟩,⟨Z913,(R u56 Z2030 56),(R u128 Z3200 128),Z913⟩⟩,⟨⟨(R u7 Z304 7),(R u56 Z1197 56),Z2373,Z3577⟩,⟨(R Z540 u67 67),(R u90 Z1544 90),(R u124 Z2682 124),Z3823⟩,⟨(R u71 Z746 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2926 57),Z4012⟩,⟨Z961,Z2135,(R u128 (R u124 Z3297 124) 128),Z961⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1027,Z2200,Z3382⟩,⟨(R u71 Z370 71),(R (R (R u90 Z1340 90) u92 92) u122 122),(R u121 Z2516 121),Z3658⟩,⟨Z581,Z1579,Z2760,Z3877⟩,⟨(R u1 Z827 1),Z1870,(R u57 Z3106 57),(R (R Z4107 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z71 65),Z1108,(R u124 Z2263 124),Z3445⟩,⟨Z458,Z1447,(R Z2588 u122 122),Z3715⟩,⟨(R Z651 u69 69),Z1627,(R u56 Z2807 56),Z3958⟩,⟨(R u90 Z892 90),(R u37 Z1912 37),Z3158,Z4156⟩⟩,⟨⟨(R Z188 u67 67),(R u71 Z1174 71),Z2329,Z3514⟩,⟨Z500,Z1514,Z2650,Z3775⟩,⟨Z703,Z1752,(R u57 Z2914 57),Z3990⟩,⟨Z924,Z2064,(R Z3232 u64 64),Z924⟩⟩,⟨⟨(R u71 Z321 71),(R u56 Z1201 56),Z2382,Z3591⟩,⟨Z546,Z1553,(R Z2696 u120 120),Z3828⟩,⟨Z758,Z1819,(R u121 Z2939 121),Z4041⟩,⟨Z970,Z2141,Z3318,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1049 u5 5),(R Z2217 u123 123),Z3388⟩,⟨(R u65 Z418 65),Z1363,(R u121 Z2529 121),Z3666⟩,⟨(R Z597 u92 92),Z1586,(R u56 Z2766 56),Z3881⟩,⟨(R u65 Z843 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3116 57),(R (R Z4133 u48 48) u112 112)⟩⟩,⟨⟨Z158,(R u7 Z1139 7),(R u37 Z2278 37),Z3454⟩,⟨(R u90 Z476 90),Z1475,Z2599,Z3721⟩,⟨Z667,(R Z1631 u64 64),(R u56 Z2815 56),Z3964⟩,⟨Z902,(R u101 Z1934 101),(R Z3182 u64 64),Z902⟩⟩,⟨⟨Z261,(R u56 Z1186 56),Z2346,Z3527⟩,⟨(R Z515 u3 3),(R u90 Z1527 90),Z2657,Z3782⟩,⟨(R u7 Z720 7),(R Z1761 u97 97),(R u57 Z2918 57),Z3997⟩,⟨(R Z940 u3 3),(R u121 Z2093 121),(R Z3236 u64 64),(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z337 7),(R Z1232 u120 120),(R (R Z2404 u39 39) u48 48),Z3615⟩,⟨Z555,Z1557,Z2722,Z3835⟩,⟨Z772,Z1831,(R u57 Z2951 57),Z4048⟩,⟨Z995,Z2145,Z3324,Z995⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1072 u69 69),Z2223,Z3424⟩,⟨(R Z436 u89 89),Z1367,Z2562,Z3690⟩,⟨Z605,Z1595,Z2773,Z3885⟩,⟨Z864,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3136 121),Z4141⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1148 7),(R u37 Z2294 37),Z3479⟩,⟨(R u90 Z483 90),(R Z1498 u89 89),Z2619,Z3746⟩,⟨Z681,Z1712,Z2850,Z3974⟩,⟨Z906,Z1957,(R u128 Z3187 128),Z906⟩⟩,⟨⟨(R Z270 u5 5),Z1193,(R Z2353 u48 48),Z3534⟩,⟨Z529,Z1534,(R u56 Z2666 56),Z3787⟩,⟨(R u71 Z736 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2922 57),Z4005⟩,⟨Z948,(R u121 Z2106 121),(R u128 Z3246 128),Z948⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1251 57),(R (R Z2430 u103 103) u112 112),Z3620⟩,⟨Z567,Z1562,(R u101 Z2740 101),Z3854⟩,⟨Z795,Z1846,(R u57 Z3011 57),(R (R Z4058 u48 48) u112 112)⟩,⟨Z1000,(R Z2167 u122 122),Z3337,Z1000⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1022 u92 92),Z2192,Z3373⟩,⟨(R u71 Z367 71),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u57 Z2497 57),Z3653⟩,⟨Z572,Z1568,(R u56 Z2755 56),Z3874⟩,⟨(R Z810 u112 112),Z1866,(R u128 (R u124 Z3095 124) 128),Z4074⟩⟩,⟨⟨(R u65 Z68 65),Z1098,(R u124 Z2252 124),Z3437⟩,⟨Z451,Z1400,Z2571,Z3710⟩,⟨Z626,Z1611,(R Z2803 u120 120),Z3944⟩,⟨Z877,(R u37 Z1909 37),(R u121 Z3149 121),(R (R Z4151 u48 48) u112 112)⟩⟩,⟨⟨Z185,(R u71 Z1169 71),(R u101 Z2316 101),Z3509⟩,⟨Z496,Z1504,(R Z2646 u123 123),Z3756⟩,⟨Z699,(R Z1734 u33 33),(R (R u56 Z2883 56) u64 64),Z3982⟩,⟨Z917,(R (R Z2033 u39 39) u48 48),(R Z3209 u122 122),Z917⟩⟩,⟨⟨(R u7 Z305 7),(R u56 Z1198 56),Z2374,Z3578⟩,⟨(R Z541 u67 67),(R u90 Z1545 90),(R u124 Z2687 124),Z3824⟩,⟨(R u71 Z748 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2927 57),Z4015⟩,⟨(R Z964 u67 67),Z2138,(R u128 (R u124 Z3303 124) 128),(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1028,Z2203,Z3384⟩,⟨Z386,Z1341,(R u121 Z2519 121),Z3661⟩,⟨(R Z593 u92 92),Z1580,Z2762,Z3878⟩,⟨(R u1 Z830 1),(R u37 Z1875 37),(R u57 Z3110 57),Z4108⟩⟩,⟨⟨Z141,Z1119,(R u124 Z2265 124),Z3446⟩,⟨(R u90 Z469 90),Z1468,(R Z2589 u122 122),Z3716⟩,⟨Z652,(R Z1628 u64 64),(R u56 Z2808 56),Z3960⟩,⟨(R u90 Z895 90),(R u37 Z1915 37),(R Z3179 u64 64),Z4157⟩⟩,⟨⟨(R Z189 u67 67),(R u71 Z1175 71),Z2335,Z3515⟩,⟨Z503,Z1515,Z2651,Z3776⟩,⟨Z704,Z1754,(R u57 Z2915 57),Z3991⟩,⟨Z926,(R u57 Z2067 57),(R Z3233 u64 64),Z926⟩⟩,⟨⟨(R u71 Z330 71),(R u56 Z1202 56),Z2394,Z3610⟩,⟨Z547,Z1554,Z2700,Z3829⟩,⟨Z761,Z1824,(R u121 Z2940 121),Z4042⟩,⟨Z991,Z2142,Z3319,Z991⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1054,(R Z2220 u123 123),Z3390⟩,⟨(R u65 Z422 65),Z1364,(R u121 Z2532 121),Z3670⟩,⟨(R Z598 u92 92),Z1590,(R u56 Z2767 56),Z3882⟩,⟨(R u65 Z847 65),(R u101 Z1891 101),(R u57 Z3118 57),Z4135⟩⟩,⟨⟨Z159,(R u7 Z1143 7),(R u37 Z2285 37),Z3458⟩,⟨(R u90 Z478 90),(R Z1494 u89 89),Z2615,Z3722⟩,⟨Z670,(R Z1632 u64 64),Z2824,Z3968⟩,⟨Z903,(R u101 Z1936 101),Z3183,Z903⟩⟩,⟨⟨Z264,Z1187,Z2347,Z3528⟩,⟨Z522,(R u90 Z1531 90),(R u56 Z2659 56),Z3783⟩,⟨(R u7 Z722 7),(R Z1763 u97 97),(R u57 Z2919 57),Z3998⟩,⟨(R Z943 u3 3),(R u121 Z2096 121),(R u128 Z3239 128),(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z338 7),(R Z1234 u120 120),(R (R Z2406 u39 39) u48 48),Z3616⟩,⟨Z557,Z1558,(R u101 Z2729 101),Z3839⟩,⟨Z775,Z1839,(R u57 Z2952 57),Z4049⟩,⟨Z996,Z2154,Z3327,Z996⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1075 u69 69),Z2225,Z3432⟩,⟨Z440,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2563,Z3692⟩,⟨Z609,Z1597,Z2784,Z3886⟩,⟨Z865,Z1905,(R u121 Z3138 121),Z4142⟩⟩,⟨⟨Z179,(R u7 Z1149 7),(R u37 Z2296 37),Z3491⟩,⟨(R u90 Z485 90),(R Z1499 u89 89),(R Z2641 u123 123),Z3750⟩,⟨Z685,Z1726,(R (R Z2855 u103 103) u120 120),Z3975⟩,⟨(R u90 Z907 90),Z2011,(R u128 Z3188 128),(R u90 Z907 90)⟩⟩,⟨⟨Z287,Z1194,Z2361,Z3572⟩,⟨Z531,(R u90 Z1537 90),(R u124 Z2675 124),Z3789⟩,⟨(R u71 Z739 71),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2923 57),Z4009⟩,⟨Z952,(R u121 Z2109 121),(R u128 Z3247 128),Z952⟩⟩,⟨⟨(R u71 Z362 71),(R u57 Z1253 57),(R (R Z2432 u103 103) u112 112),Z3632⟩,⟨Z568,Z1563,(R u101 Z2745 101),Z3861⟩,⟨Z801,Z1853,(R u57 Z3012 57),Z4063⟩,⟨(R Z1018 u92 92),(R Z2168 u122 122),Z3339,(R Z1018 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1023,Z2193,Z3375⟩,⟨(R u71 Z368 71),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u57 Z2499 57),Z3654⟩,⟨Z576,Z1569,(R u56 Z2757 56),Z3875⟩,⟨Z811,Z1868,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4077⟩⟩,⟨⟨(R u65 Z69 65),Z1100,(R u124 Z2257 124),Z3439⟩,⟨Z453,Z1402,Z2577,Z3712⟩,⟨Z631,Z1612,(R Z2805 u120 120),(R (R Z3953 u48 48) u112 112)⟩,⟨Z880,(R u37 Z1910 37),(R u121 Z3150 121),(R (R Z4152 u48 48) u112 112)⟩⟩,⟨⟨Z186,(R u71 Z1171 71),(R u101 Z2317 101),Z3510⟩,⟨Z497,Z1508,Z2647,Z3757⟩,⟨Z700,(R Z1735 u33 33),(R (R u56 Z2884 56) u64 64),Z3983⟩,⟨Z919,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3211,Z919⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1199,Z2375,Z3579⟩,⟨(R Z544 u67 67),Z1546,(R u124 Z2688 124),Z3826⟩,⟨(R u71 Z749 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2928 57),Z4016⟩,⟨(R Z966 u67 67),Z2139,(R u128 (R (R Z3314 u112 112) u120 120) 128),(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨Z35,Z1032,Z2205,Z3385⟩,⟨Z410,Z1349,(R u121 Z2523 121),Z3663⟩,⟨(R Z595 u92 92),Z1584,(R u56 Z2764 56),Z3879⟩,⟨Z833,(R u37 Z1876 37),(R u57 Z3111 57),Z4113⟩⟩,⟨⟨Z155,Z1125,(R u124 Z2269 124),Z3449⟩,⟨(R u90 Z472 90),Z1469,(R Z2591 u122 122),Z3718⟩,⟨Z659,(R Z1629 u64 64),(R u56 Z2811 56),Z3961⟩,⟨(R u90 Z899 90),Z1931,(R Z3180 u64 64),Z4161⟩⟩,⟨⟨(R Z190 u67 67),Z1182,Z2336,Z3519⟩,⟨Z509,Z1516,(R u56 Z2653 56),Z3778⟩,⟨Z705,Z1755,(R u57 Z2916 57),(R (R Z3992 u48 48) u112 112)⟩,⟨Z935,(R u57 Z2070 57),(R Z3234 u64 64),Z935⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1220,Z2398,Z3613⟩,⟨Z551,Z1555,(R u37 Z2710 37),Z3830⟩,⟨Z764,Z1829,(R u121 Z2942 121),(R (R Z4043 u48 48) u112 112)⟩,⟨Z992,Z2143,Z3321,Z992⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1058,(R Z2221 u123 123),Z3401⟩,⟨(R u65 Z424 65),Z1365,(R Z2537 u97 97),Z3677⟩,⟨Z599,Z1592,(R u56 Z2768 56),Z3883⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),(R u57 Z3123 57),Z4139⟩⟩,⟨⟨Z160,(R u7 Z1145 7),(R u37 Z2287 37),Z3469⟩,⟨(R u90 Z480 90),(R Z1495 u89 89),Z2616,Z3724⟩,⟨Z675,(R u128 Z1636 128),(R Z2832 u39 39),Z3972⟩,⟨(R u90 Z904 90),(R u101 Z1937 101),(R Z3184 u64 64),(R u90 Z904 90)⟩⟩,⟨⟨Z267,(R u56 Z1189 56),Z2348,Z3530⟩,⟨Z523,(R u90 Z1532 90),(R u56 Z2660 56),Z3784⟩,⟨(R u7 Z723 7),Z1765,(R u57 Z2920 57),Z4000⟩,⟨Z945,(R u121 Z2100 121),(R u128 Z3240 128),Z945⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1248 57),(R (R Z2407 u39 39) u48 48),Z3617⟩,⟨Z558,Z1559,(R u101 Z2734 101),Z3840⟩,⟨(R Z780 u48 48),Z1842,(R u57 Z2954 57),Z4053⟩,⟨Z997,(R Z2164 u122 122),Z3328,Z997⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1076,Z2227,Z3433⟩,⟨Z441,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2564,Z3696⟩,⟨(R Z621 u5 5),Z1598,Z2796,Z3939⟩,⟨Z868,(R u37 Z1906 37),(R u121 Z3142 121),Z4146⟩⟩,⟨⟨Z181,(R u71 Z1161 71),Z2299,Z3501⟩,⟨(R u90 Z486 90),Z1500,(R Z2642 u123 123),Z3752⟩,⟨Z688,Z1729,(R (R Z2856 u103 103) u120 120),Z3978⟩,⟨(R u90 Z908 90),(R u56 Z2023 56),(R u128 Z3198 128),(R u90 Z908 90)⟩⟩,⟨⟨Z290,(R u56 Z1195 56),Z2362,Z3574⟩,⟨Z535,(R u90 Z1538 90),Z2676,Z3791⟩,⟨(R u71 Z742 71),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2924 57),(R (R Z4010 u48 48) u112 112)⟩,⟨Z956,(R Z2112 u97 97),(R Z3263 u123 123),Z956⟩⟩,⟨⟨(R u71 Z363 71),(R u57 Z1254 57),Z2488,Z3635⟩,⟨Z569,Z1564,Z2748,Z3866⟩,⟨(R Z807 u112 112),Z1854,(R u57 Z3013 57),Z4064⟩,⟨Z1019,(R Z2169 u122 122),Z3351,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1025,Z2194,Z3380⟩,⟨(R u71 Z369 71),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u57 Z2506 57),Z3656⟩,⟨Z579,Z1577,Z2758,Z3876⟩,⟨(R u1 Z814 1),Z1869,Z3105,Z4078⟩⟩,⟨⟨(R u65 Z70 65),Z1102,(R u124 Z2259 124),Z3443⟩,⟨Z455,Z1411,Z2583,Z3713⟩,⟨(R Z647 u69 69),Z1614,Z2806,Z3954⟩,⟨(R Z888 u26 26),(R u37 Z1911 37),Z3155,Z4153⟩⟩,⟨⟨Z187,(R u71 Z1172 71),(R u101 Z2320 101),Z3512⟩,⟨Z499,Z1510,(R u56 Z2648 56),Z3763⟩,⟨Z701,Z1749,(R (R u56 Z2885 56) u64 64),Z3987⟩,⟨Z922,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3225,Z922⟩⟩,⟨⟨(R u71 Z320 71),(R u56 Z1200 56),(R Z2376 u112 112),Z3589⟩,⟨(R Z545 u67 67),Z1550,(R u124 Z2693 124),Z3827⟩,⟨(R u71 Z751 71),Z1818,(R u57 Z2929 57),Z4035⟩,⟨(R Z969 u67 67),Z2140,Z3317,(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1046 u5 5),Z2211,Z3386⟩,⟨(R u65 Z415 65),Z1362,(R u121 Z2525 121),Z3665⟩,⟨(R Z596 u92 92),Z1585,(R u56 Z2765 56),Z3880⟩,⟨(R u65 Z840 65),(R u37 Z1885 37),(R u57 Z3112 57),Z4132⟩⟩,⟨⟨Z156,(R u7 Z1137 7),(R Z2271 u112 112),Z3452⟩,⟨Z473,Z1470,Z2594,Z3719⟩,⟨Z663,(R Z1630 u64 64),(R u56 Z2813 56),Z3963⟩,⟨(R u90 Z901 90),(R u101 Z1932 101),(R Z3181 u64 64),Z4167⟩⟩,⟨⟨(R Z191 u67 67),Z1184,Z2339,Z3524⟩,⟨Z512,Z1520,(R u56 Z2654 56),Z3780⟩,⟨(R u7 Z719 7),(R Z1760 u97 97),(R u57 Z2917 57),Z3994⟩,⟨(R Z938 u3 3),(R u57 Z2074 57),(R Z3235 u64 64),(R Z938 u3 3)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1230 u120 120),Z2401,Z3614⟩,⟨Z553,Z1556,(R u37 Z2719 37),Z3833⟩,⟨Z770,Z1830,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4045⟩,⟨Z993,Z2144,Z3322,Z993⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1070 u69 69),(R Z2222 u123 123),Z3410⟩,⟨(R u65 Z428 65),Z1366,Z2541,Z3689⟩,⟨Z602,Z1594,Z2771,Z3884⟩,⟨(R Z859 u89 89),(R u101 Z1901 101),(R u121 Z3132 121),(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨Z161,(R u7 Z1146 7),(R u37 Z2291 37),Z3477⟩,⟨(R u90 Z482 90),(R Z1496 u89 89),Z2618,Z3739⟩,⟨Z678,(R u128 Z1647 128),Z2843,(R (R Z3973 u48 48) u112 112)⟩,⟨(R u90 Z905 90),(R u101 Z1938 101),(R u128 Z3186 128),(R u90 Z905 90)⟩⟩,⟨⟨(R Z269 u5 5),(R u56 Z1191 56),Z2349,Z3531⟩,⟨Z525,(R u90 Z1533 90),Z2663,Z3786⟩,⟨(R u7 Z725 7),Z1773,(R u57 Z2921 57),Z4001⟩,⟨Z947,(R u121 Z2102 121),(R u128 Z3245 128),Z947⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1250 57),Z2420,Z3619⟩,⟨Z564,Z1560,(R u101 Z2738 101),Z3841⟩,⟨Z785,Z1843,(R u57 Z3010 57),Z4056⟩,⟨Z999,(R Z2166 u122 122),Z3335,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1080,Z2232,Z3434⟩,⟨Z444,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2565,Z3707⟩,⟨(R Z623 u5 5),Z1603,Z2797,Z3940⟩,⟨Z871,(R u37 Z1907 37),(R u121 Z3143 121),(R (R Z4147 u48 48) u112 112)⟩⟩,⟨⟨Z183,(R u71 Z1163 71),(R u101 Z2304 101),Z3505⟩,⟨Z488,Z1502,(R Z2644 u123 123),Z3754⟩,⟨Z692,Z1730,(R (R u56 Z2881 56) u64 64),Z3979⟩,⟨(R u90 Z910 90),(R u56 Z2027 56),(R u128 Z3199 128),(R u90 Z910 90)⟩⟩,⟨⟨Z293,Z1196,Z2365,Z3575⟩,⟨Z538,(R u90 Z1543 90),(R u124 Z2681 124),Z3801⟩,⟨(R u71 Z745 71),Z1799,(R u57 Z2925 57),Z4011⟩,⟨Z958,Z2117,(R u128 (R u124 Z3291 124) 128),Z958⟩⟩,⟨⟨(R u71 Z365 71),(R u90 Z1331 90),(R u57 Z2490 57),Z3645⟩,⟨Z570,Z1565,Z2753,Z3868⟩,⟨(R Z808 u112 112),Z1860,(R u57 Z3014 57),(R (R Z4072 u48 48) u112 112)⟩,⟨(R Z1020 u92 92),Z2170,Z3353,(R Z1020 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1226583 ok1226583)
