import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (lf 99517145063557) (lf 110514274869385) (lf 139104127639725)) (node (node (lf 647215) (lf 13892780056) (lf 647215) (lf 647215)) (lf 130304812916909) (lf 12544308438262509879316) (lf 974935)) (node (node (lf 7822230218758660702340) (lf 123157382692916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 93696104730988573316399126) (lf 139103053717661) (lf 3514795)) (node (node (lf 6375612447) (lf 15301640271) (lf 6375612447) (lf 6375612447)) (lf 516127) (lf 1071984270166769830) (lf 3375433))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (lf 127005875314855) (lf 1925327) (lf 131407344681134)) (node (node (lf 10805715085) (lf 13892812828) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 16711852233) (lf 1007675)) (node (node (lf 2214797335) (lf 136351656640566) (lf 2214797335) (lf 2214797335)) (lf 8120606761) (lf 1585320401457348640) (lf 3211543)) (node (node (lf 2214830097) (lf 15435874390) (lf 2214830097) (lf 2214830097)) (lf 499745) (lf 66527500738601) (lf 3539285))) (node (node (node (lf 1368199) (lf 1597447) (lf 1368199) (lf 1368199)) (lf 792726454291169416) (lf 14832738445) (lf 958563)) (node (node (lf 14161191059) (lf 13892911144) (lf 14161191059) (lf 14161191059)) (lf 401453) (lf 14832853203) (lf 139105067180253)) (node (node (lf 10404369013426501148690) (lf 1695811) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1126004373065261210) (lf 15369789603) (lf 3227943)) (node (lf 2885984291) (lf 46734143692805) (lf 1117020816129196200) (lf 3490145))) (node (node (node (lf 7379382255801213173892) (lf 15435874311) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167055019) (lf 6510223377) (lf 1859795)) (node (node (lf 117108257235091) (lf 116559775957036) (lf 117108257235091) (lf 117108257235091)) (lf 4094074931) (lf 68725718556749) (lf 141304224751841)) (node (node (lf 51129237020685) (lf 16913031292) (lf 51129237020685) (lf 51129237020685)) (lf 103916399665309) (lf 1062977070778040516) (lf 3359035)) (node (lf 55528357437477) (lf 98531217785703672605851654) (lf 8389501035) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 125906229502117) (lf 13490495625) (lf 139104127393965)) (node (node (lf 1695889) (lf 125354526933016) (lf 1695889) (lf 1695889)) (lf 8707655931444491223180) (lf 14295916741) (lf 7986667575)) (node (node (lf 47832447000599) (lf 138550545711156) (lf 47832447000599) (lf 47832447000599)) (lf 12752183446) (lf 53332690034775) (lf 3227913)) (node (node (lf 6375596055) (lf 16643981391) (lf 6375596055) (lf 6375596055)) (lf 4228309039) (lf 66527500755045) (lf 3490121))) (node (node (node (lf 13221601413) (lf 10200743943) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 7449976881)) (node (node (lf 11879587985) (lf 125354795368476) (lf 11879587985) (lf 11879587985)) (lf 11745452199) (lf 15101141145) (lf 16980599003)) (node (node (lf 84122774184073) (lf 109963645616186) (lf 84122774184073) (lf 84122774184073)) (lf 991257) (lf 17248821469) (lf 3408153)) (node (node (lf 6509830169) (lf 126458870415456) (lf 6509830169) (lf 6509830169)) (lf 565315) (lf 7047028777) (lf 3473751))) (node (node (node (lf 40134926016521) (lf 13422878792) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915957384) (lf 647239) (lf 974947)) (node (node (lf 1220629) (lf 125355600674856) (lf 1220629) (lf 1220629)) (lf 401425) (lf 1810525) (lf 1153060609606910140)) (node (node (lf 120409073885339) (lf 14228676692) (lf 120409073885339) (lf 120409073885339)) (lf 4094124077) (lf 8634112179769926238370) (lf 3391789)) (node (lf 6644129827) (lf 125907840344261) (lf 7315742763) (lf 3391845))) (node (node (node (lf 24740957888517) (lf 16912449543) (lf 24740957888517) (lf 24740957888517)) (lf 1053944579064422562) (lf 6107603027) (lf 8121131093)) (node (node (lf 86321931657349) (lf 126455380754476) (lf 86321931657349) (lf 86321931657349)) (lf 3557072917) (lf 105180088500219139439820828) (lf 3162371)) (node (node (lf 103914654638235) (lf 13422477384) (lf 103914654638235) (lf 103914654638235)) (lf 139100906021021) (lf 1062977070777794724) (lf 3375425)) (node (lf 55528357404677) (lf 1646665) (lf 68726792478765) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 745551) (lf 7449960551)) (node (node (lf 927837191354318982) (lf 92369446043676) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 990909030104334484) (lf 17181909224)) (node (node (lf 87421443301523) (lf 109963377180726) (lf 87421443301523) (lf 87421443301523)) (lf 450601) (lf 6510338079) (lf 3162383)) (node (node (lf 12819095707) (lf 14227783764) (lf 12819095707) (lf 12819095707)) (lf 105015844126878) (lf 7047274537) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 11275395112) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2751782921) (lf 5436448781) (lf 7047094321)) (node (node (lf 1543675923) (lf 94569274638376) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 123159531028632) (lf 1135045110511911098)) (node (node (lf 10268876937) (lf 12482953274) (lf 10268876937) (lf 10268876937)) (lf 94905178124558541550665770) (lf 1859683) (lf 3277083)) (node (node (lf 123705863954585) (lf 136354743648356) (lf 123705863954585) (lf 123705863954585)) (lf 1614019) (lf 136904835915977) (lf 3178845))) (node (node (node (lf 92918464454789) (lf 14227767303) (lf 92918464454789) (lf 92918464454789)) (lf 58826892337187) (lf 1958095) (lf 1007699)) (node (node (lf 46731190542357) (lf 98967589650476) (lf 46731190542357) (lf 46731190542357)) (lf 97318457376912) (lf 68725718605909) (lf 8255299679)) (node (node (lf 981886983952629915) (lf 15033983072) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860061) (lf 107598382910851810972958756) (lf 3375413)) (node (lf 11476983971) (lf 117111747289221) (lf 16040960235) (lf 3539301))) (node (node (node (lf 86321394720901) (lf 94568200896536) (lf 86321394720901) (lf 86321394720901)) (lf 59926672416805) (lf 14698586323) (lf 8389566517)) (node (node (lf 117108257235077) (lf 102266661453876) (lf 117108257235077) (lf 117108257235077)) (lf 12617949332) (lf 121510733455517) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 136352864600136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905906333) (lf 108203214782563847118798886) (lf 3506497)) (node (lf 99517145063587) (lf 57729796874311) (lf 8389501005) (lf 3391859)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 1679555) (lf 909359)) (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (lf 7449468971) (lf 12618104422856248573974) (lf 8389615707)) (node (node (lf 711652314142883974) (lf 12214517814) (lf 711652314142883974) (lf 711652314142883974)) (lf 434217) (lf 1843297) (lf 3293455)) (node (node (lf 2214846489) (lf 136353669906516) (lf 2214846489) (lf 2214846489)) (lf 4228358177) (lf 8121032805) (lf 3391829))) (node (node (node (lf 319495) (lf 12214255623) (lf 319495) (lf 319495)) (lf 92919941079177) (lf 7315496973) (lf 1657385142991847472)) (node (node (lf 3422773267) (lf 11274838056) (lf 3422773267) (lf 3422773267)) (lf 401455) (lf 6241869907) (lf 14020088513050675216444)) (node (node (lf 32437673631771) (lf 136351925076026) (lf 32437673631771) (lf 32437673631771)) (lf 138001528627387) (lf 7181492323) (lf 3211553)) (node (node (lf 1008894837821505680) (lf 138555109113976) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1613893) (lf 136904835899561) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 15033171975) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 6510223437) (lf 679987)) (node (node (lf 46732801122309) (lf 13087637548) (lf 46732801122309) (lf 46732801122309)) (lf 3959873587) (lf 53332555767837) (lf 1720442135784570942)) (node (node (lf 51129505521691) (lf 15436636262) (lf 51129505521691) (lf 51129505521691)) (lf 4094009373) (lf 128108474425509) (lf 3522871)) (node (lf 1351717) (lf 8412634141899923931268) (lf 15772442795) (lf 3457383))) (node (node (node (lf 253969) (lf 10201096216) (lf 253969) (lf 253969)) (lf 130303739125925) (lf 1744981) (lf 991351)) (node (node (lf 117110136348821) (lf 12080242740) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 139103322218701) (lf 3350935)) (node (node (lf 1302559) (lf 704591) (lf 1302559) (lf 1302559)) (lf 4228341815) (lf 128108608643239) (lf 3227973)) (node (lf 125906229436579) (lf 12101532526851584983048) (lf 68726792429613) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229469349) (lf 128107132035271) (lf 139104127590605)) (node (node (lf 9961593105864873607174) (lf 116558433779736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739076749) (lf 12544308434414017740820) (lf 974903)) (node (node (lf 7822230220957683957892) (lf 125356405981236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642742935) (lf 139103053652125) (lf 3547567)) (node (node (lf 2080595991) (lf 15302516836) (lf 2080595991) (lf 2080595991)) (lf 4228341815) (lf 1071983720075411622) (lf 3408201))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (lf 127005875298467) (lf 1794243) (lf 131407076245678)) (node (node (lf 11879456909) (lf 116558702215196) (lf 11879456909) (lf 11879456909)) (lf 11879702695) (lf 14295834777) (lf 8255266875)) (node (node (lf 1677910025) (lf 138550679928886) (lf 1677910025) (lf 1677910025)) (lf 8120606745) (lf 1585320401457250336) (lf 3227927)) (node (node (lf 53328528777233) (lf 16643981398) (lf 53328528777233) (lf 53328528777233)) (lf 401441) (lf 57731139051561) (lf 3359063))) (node (node (node (lf 1630343) (lf 1105987) (lf 1630343) (lf 1630343)) (lf 1044931881915957412) (lf 15906480269) (lf 958547)) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (lf 3288670225) (lf 16846135515) (lf 141304224653501)) (node (node (lf 87421711769747) (lf 1597519) (lf 87421711769747) (lf 87421711769747)) (lf 1126003273486385306) (lf 15772475619) (lf 3309863)) (node (lf 3422855203) (lf 55530236715013) (lf 1117020815994978472) (lf 3514795))) (node (node (node (lf 7379454313395251101828) (lf 15436144742) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167022243) (lf 123709085524113) (lf 16779067602)) (node (node (lf 99516339626131) (lf 11543429164) (lf 99516339626131) (lf 99516339626131)) (lf 3557187621) (lf 51132995575837) (lf 17249042680)) (node (node (lf 85837127537679366701088780) (lf 13422420040) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 139100906021045) (lf 1062977070778040484) (lf 3391803)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 7315742765) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 15638012041) (lf 1067481769849749676)) (node (node (lf 1433759) (lf 126454038577176) (lf 1433759) (lf 1433759)) (lf 8707709976289488486540) (lf 121510330785989) (lf 2039929)) (node (node (lf 47832446984211) (lf 102266795671606) (lf 47832446984211) (lf 47832446984211)) (lf 12282282134) (lf 6510338139) (lf 3293449)) (node (node (lf 10805829787) (lf 16644694136) (lf 10805829787) (lf 10805829787)) (lf 4228309023) (lf 57731273498697) (lf 3162443))) (node (node (node (lf 11074183301) (lf 10201653272) (lf 11074183301) (lf 11074183301)) (lf 8486322024707362447494) (lf 1679437) (lf 7449944145)) (node (node (lf 14027202705) (lf 126454307012636) (lf 14027202705) (lf 14027202705)) (lf 12819226795) (lf 16711950489) (lf 16980598971)) (node (node (lf 10268893333) (lf 12482895930) (lf 10268893333) (lf 10268893333)) (lf 8120508441) (lf 17248821457) (lf 3424537)) (node (node (lf 6509830161) (lf 136354475212896) (lf 6509830161) (lf 6509830161)) (lf 581699) (lf 66527500509225) (lf 3490135))) (node (node (node (lf 40134926082057) (lf 1695751) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915941000) (lf 778319) (lf 974931)) (node (node (lf 46730922074131) (lf 126455112319016) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 53332555817045) (lf 1153060609606779068)) (node (node (lf 102815008776339) (lf 704579) (lf 102815008776339) (lf 102815008776339)) (lf 4094124061) (lf 1876069) (lf 3457325)) (node (lf 11208532131) (lf 125908377215173) (lf 7449960547) (lf 3424613))) (node (node (node (lf 42334217805837) (lf 16912539772) (lf 42334217805837) (lf 42334217805837)) (lf 1417261) (lf 5704933395) (lf 8121131061)) (node (node (lf 99516339658901) (lf 136350985551916) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025196665124454420) (lf 105181121531399715726917660) (lf 3187075)) (node (node (lf 121506840682651) (lf 123158724870216) (lf 121506840682651) (lf 121506840682651)) (lf 103915996946589) (lf 1892455) (lf 3408193)) (node (lf 88253503491431971867082756) (lf 44535120453701) (lf 8389501029) (lf 3506545)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 56627600613411) (lf 876623) (lf 909419)) (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 12618104422856248672326) (lf 2056315)) (node (node (lf 100615582834835) (lf 12214460470) (lf 100615582834835) (lf 100615582834835)) (lf 450585) (lf 6376087639) (lf 3211535)) (node (node (lf 12819095703) (lf 123159530176596) (lf 12819095703) (lf 12819095703)) (lf 105015575691422) (lf 66527500755017) (lf 3293515))) (node (node (node (lf 1105927) (lf 11543830572) (lf 1105927) (lf 1105927)) (lf 3288670245) (lf 6241755205) (lf 1657385143260479568)) (node (node (lf 1812111379) (lf 98967321215016) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 136354475868312) (lf 2072701)) (node (node (lf 10805780617) (lf 123157785346106) (lf 10805780617) (lf 10805780617)) (lf 94905178124558541550665754) (lf 6913040483) (lf 3326235)) (node (node (lf 88521223381137) (lf 138553766936676) (lf 88521223381137) (lf 88521223381137)) (lf 1630403) (lf 136904835915945) (lf 3277149))) (node (node (node (lf 92919001325701) (lf 14228185172) (lf 92919001325701) (lf 92919001325701)) (lf 58827831877675) (lf 1712209) (lf 1007667)) (node (node (lf 46732801155093) (lf 100067101294636) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 51133398294557) (lf 7986864191)) (node (node (lf 981886983952621714) (lf 15301640259) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094074925) (lf 107598678058756990325784612) (lf 3522869)) (node (lf 15235080355) (lf 125908377182341) (lf 15906726059) (lf 3359079))) (node (node (node (lf 95118293082253) (lf 98966247473176) (lf 95118293082253) (lf 95118293082253)) (lf 90673421238059478307651620) (lf 14295916691) (lf 7852564565)) (node (node (lf 117110136316053) (lf 12080144436) (lf 117110136316053) (lf 117110136316053)) (lf 12148048020) (lf 139103053766813) (lf 3285391)) (node (node (lf 8117414157133615939724) (lf 138551887888456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 851282596235411612) (lf 108203214755541699262988326) (lf 3522881)) (node (lf 125905424130211) (lf 44535120453641) (lf 8389500973) (lf 3424627)))) (node (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 100616656707747) (lf 1794253) (lf 7449960551)) (node (node (lf 5435957257) (lf 13087506460) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 15101239497) (lf 8389615675)) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (lf 434201) (lf 53332690051153) (lf 3326223)) (node (node (lf 6509830175) (lf 138552693194836) (lf 6509830175) (lf 6509830175)) (lf 516145) (lf 7047258185) (lf 3424597))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 15906480325) (lf 1657384043480219696)) (node (node (lf 5570256915) (lf 13087604776) (lf 5570256915) (lf 5570256915)) (lf 3288703017) (lf 6376087579) (lf 14020088513050138345532)) (node (node (lf 50029725442067) (lf 138550948364346) (lf 50029725442067) (lf 50029725442067)) (lf 138001528610971) (lf 6913024035) (lf 3309861)) (node (lf 1008894837821472912) (lf 46734412161093) (lf 128108474212521) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 15033491552) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431523) (lf 6510223433) (lf 111830139851395718072385586)) (node (node (lf 83418980840614172431630340) (lf 109962706092076) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 3959840803) (lf 68725987057741) (lf 1720442135784439870)) (node (node (lf 51129237069845) (lf 16643981379) (lf 51129237069845) (lf 51129237069845)) (lf 8389107757) (lf 130307497681093) (lf 3211577)) (node (lf 55528088969251) (lf 8412670170696942895236) (lf 9224444023324234498218) (lf 3506535))) (node (node (node (lf 647185) (lf 13087473688) (lf 647185) (lf 647185)) (lf 130303739125901) (lf 46734814781461) (lf 8121147495)) (node (node (lf 117110136283269) (lf 13893009460) (lf 117110136283269) (lf 117110136283269)) (lf 3691405335) (lf 139103322218653) (lf 3416479)) (node (node (lf 2214846491) (lf 1695830) (lf 2214846491) (lf 2214846491)) (lf 516155) (lf 1071984270166999238) (lf 3227975)) (node (lf 99517413531813) (lf 12101532530700077023240) (lf 59930162339885) (lf 3375481))))) (node (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 13490512009) (lf 139104127590573)) (node (node (lf 1302673) (lf 10201251864) (lf 1302673) (lf 1302673)) (lf 6936768500368374268044) (lf 102762974726246480931749908) (lf 7986798679)) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 9298167940976811344076) (lf 3383707)) (node (node (lf 6375596059) (lf 15435874383) (lf 6375596059) (lf 6375596059)) (lf 4228341807) (lf 1908841) (lf 3424585))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 1925315) (lf 1076488969238724782)) (node (node (lf 10805715081) (lf 10469687324) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 16711852185) (lf 8255135803)) (node (node (lf 2214797333) (lf 12482797626) (lf 2214797333) (lf 2214797333)) (lf 335897) (lf 1585320401323032608) (lf 3277079)) (node (node (lf 6509830173) (lf 16912449622) (lf 6509830173) (lf 6509830173)) (lf 1441185969645944864) (lf 8121032777) (lf 3408215))) (node (node (node (lf 1122313) (lf 1597575) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 958515)) (node (node (lf 14161207443) (lf 11274993704) (lf 14161207443) (lf 14161207443)) (lf 401449) (lf 14832853147) (lf 141304224522429)) (node (node (lf 102815008792731) (lf 1695939) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 15504007331) (lf 3522857)) (node (lf 2886000675) (lf 55531042021381) (lf 1925227) (lf 3539297))) (node (node (node (lf 1155085) (lf 16643981319) (lf 1155085) (lf 1155085)) (lf 1053937981860438178) (lf 1728595) (lf 8389599349)) (node (node (lf 117108525670547) (lf 123156845821996) (lf 117108525670547) (lf 117108525670547)) (lf 3557187605) (lf 68725718556701) (lf 17249042656)) (node (node (lf 85837127663781805736280084) (lf 13893173320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399599773) (lf 1044961022799544484) (lf 3522875)) (node (lf 55528088969221) (lf 927851487757353094) (lf 68726792478821) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 8412490009117514285188) (lf 8560226109437932765320) (lf 1135037413930401964)) (node (node (lf 1695903) (lf 136349643374616) (lf 1695903) (lf 1695903)) (lf 8707709974640019669132) (lf 14832804037) (lf 1693419988264583272)) (node (node (lf 47832447049751) (lf 12214362166) (lf 47832447049751) (lf 47832447049751)) (lf 450613) (lf 6510338135) (lf 3178765)) (node (node (lf 12819112095) (lf 16912449615) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 8121032807) (lf 3195211))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 13221666949) (lf 13221666949)) (lf 8486322024707295297670) (lf 6241787981) (lf 7449747505)) (node (node (lf 7674638256168252833928) (lf 136349911810076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452267) (lf 16711753881) (lf 16846250171)) (node (node (lf 10805780631) (lf 13893058618) (lf 10805780631) (lf 10805780631)) (lf 11511308763640348606488) (lf 17248821409) (lf 3522841)) (node (node (lf 87046200935750735069642768) (lf 138553498501216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 680003) (lf 136904835916005) (lf 3539287))) (node (node (node (lf 79790579942186610048679940) (lf 1105999) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 909391) (lf 974899)) (node (node (lf 46731190509587) (lf 136350717116456) (lf 46731190509587) (lf 46731190509587)) (lf 97318390276241) (lf 68725987057755) (lf 1139548160517701820)) (node (node (lf 120409073901723) (lf 1597526) (lf 120409073901723) (lf 120409073901723)) (lf 8389107771) (lf 107598678076773038304280644) (lf 3522861)) (node (lf 11476967587) (lf 125907571875973) (lf 7449960491) (lf 3457381))) (node (node (node (lf 9887797112474236461060) (lf 85772107743256) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 59926672416811) (lf 6107619411) (lf 8389566565)) (node (node (lf 117108525703317) (lf 138550008840236) (lf 117108525703317) (lf 117108525703317)) (lf 103915996881045) (lf 139103322218715) (lf 3195139)) (node (node (lf 121506572230805) (lf 125357748158536) (lf 121506572230805) (lf 121506572230805)) (lf 139100905971885) (lf 61029942616135) (lf 3440961)) (node (lf 88255274378863047984037892) (lf 57729259987013) (lf 7315693645) (lf 3539313)))) (node (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (lf 56628003282983) (lf 12175328519692063703106) (lf 909415)) (node (node (lf 1140957193) (lf 98966515908636) (lf 1140957193) (lf 1140957193)) (lf 7449485359) (lf 12618104422856248672278) (lf 1024123)) (node (node (lf 100615985504407) (lf 13893025846) (lf 100615985504407) (lf 100615985504407)) (lf 991287) (lf 6376054815) (lf 3244303)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (lf 516157) (lf 66527500754985) (lf 3342667))) (node (node (node (lf 73735) (lf 12080021511) (lf 73735) (lf 73735)) (lf 89464347790445215167578120) (lf 7315497029) (lf 1657385143260479536)) (node (node (lf 3422724115) (lf 100066832859176) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 1794139) (lf 14020088513050675347548)) (node (node (lf 720660063086346376) (lf 125356808634426) (lf 720660063086346376) (lf 720660063086346376)) (lf 94905178124558541550600218) (lf 7181475939) (lf 3391773)) (node (node (lf 123705863938201) (lf 136354877866086) (lf 123705863938201) (lf 123705863938201)) (lf 1728707) (lf 128108608430249) (lf 3318163))) (node (node (node (lf 110511187370117) (lf 704519) (lf 110511187370117) (lf 110511187370117)) (lf 10994736874783114616866) (lf 53331750395977) (lf 811091)) (node (node (lf 46731190509573) (lf 102266124582956) (lf 46731190509573) (lf 46731190509573)) (lf 3557187619) (lf 53332555767885) (lf 7449862207)) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (lf 4094074909) (lf 107598678076771388835266596) (lf 3424567)) (node (lf 15235113123) (lf 8412670172896167502018) (lf 16846282987) (lf 3408231))) (node (node (node (lf 95118293049477) (lf 100065759117336) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238059478307602444) (lf 14698569875) (lf 7852564533)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 103366241058964) (lf 139103322218709) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 14227767375) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1135011022429847708) (lf 108203214782563847118569510) (lf 3547567)) (node (lf 99517413499043) (lf 44535120437257) (lf 7315497005) (lf 3473779)))) (node (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 127004935774371) (lf 1925325) (lf 7449927727)) (node (node (lf 5436088337) (lf 109961632350236) (lf 5436088337) (lf 5436088337)) (lf 7449600047) (lf 16711950549) (lf 1007723)) (node (node (lf 13745439023113) (lf 125356540198966) (lf 13745439023113) (lf 13745439023113)) (lf 991285) (lf 53332555735073) (lf 3326229)) (node (node (lf 2214830105) (lf 15033172054) (lf 2214830105) (lf 2214830105)) (lf 516129) (lf 7047258153) (lf 3473749))) (node (node (node (lf 1122439) (lf 12482723847) (lf 1122439) (lf 1122439)) (lf 97318121824393) (lf 13758931085) (lf 974965)) (node (node (lf 10134659219) (lf 109962437656616) (lf 10134659219) (lf 10134659219)) (lf 3288703017) (lf 6107586587) (lf 114852565098911132447113276)) (node (node (lf 50031738724379) (lf 13422362691) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844155546) (lf 15504023779) (lf 3326245)) (node (lf 1335331) (lf 55530505183301) (lf 136904835670185) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 15301640199) (lf 110512261177481) (lf 110512261177481)) (lf 129205167038635) (lf 53331750363153) (lf 2056419)) (node (node (lf 86321931657363) (lf 11543371820) (lf 86321931657363) (lf 86321931657363)) (lf 3959840787) (lf 53332555702301) (lf 1720442135247568958)) (node (node (lf 18143888187405) (lf 16644595832) (lf 18143888187405) (lf 18143888187405)) (lf 8389107741) (lf 125909316706469) (lf 3277113)) (node (lf 55528357404707) (lf 1630279) (lf 1941613) (lf 3539303))) (node (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (lf 103915728511141) (lf 12544308438262509879364) (lf 8121147479)) (node (node (lf 6641530511650192507012) (lf 116560312827956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228309015) (lf 139103053717709) (lf 3449251)) (node (node (lf 2214846487) (lf 15033172047) (lf 2214846487) (lf 2214846487)) (lf 516151) (lf 1071984270166999206) (lf 3260743)) (node (lf 95119098552453) (lf 12101532530700077006856) (lf 139104127639781) (lf 3408249))))) (node (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (lf 99517413499013) (lf 128106595147913) (lf 130307497500845)) (node (node (lf 1433745) (lf 123155503644696) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 12544308438262509764628) (lf 7986798647)) (node (node (lf 47830836387863) (lf 136351522422836) (lf 47830836387863) (lf 47830836387863)) (lf 12752183462) (lf 1826911) (lf 3178761)) (node (node (lf 4228112407) (lf 15436734566) (lf 4228112407) (lf 4228112407)) (lf 4228341791) (lf 7047274597) (lf 3457353))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (lf 6715398561535624495238) (lf 1925339) (lf 7449976913)) (node (node (lf 11879456905) (lf 123155772080156) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 16711950537) (lf 16980599019)) (node (node (lf 10330320810210796666888) (lf 13087752250) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 991273) (lf 17248821471) (lf 3326231)) (node (node (lf 2214797329) (lf 125359358771296) (lf 2214797329) (lf 2214797329)) (lf 1597507) (lf 8121032745) (lf 3424599))) (node (node (node (lf 40134925950981) (lf 13422362631) (lf 40134925950981) (lf 40134925950981)) (lf 1044928033423917192) (lf 663631) (lf 1007735)) (node (node (lf 945840594210685075) (lf 123156577386536) (lf 945840594210685075) (lf 945840594210685075)) (lf 3288670225) (lf 9224371956933029675162) (lf 1153060609606910172)) (node (node (lf 102814874558611) (lf 14227767363) (lf 102814874558611) (lf 102814874558611)) (lf 4094124085) (lf 15772442787) (lf 3195179)) (node (lf 3422904355) (lf 97926681079912863791333380) (lf 7449976939) (lf 3375461))) (node (node (node (lf 24740957921293) (lf 16644104312) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064430763) (lf 5839167571) (lf 8121131109)) (node (node (lf 117110136283283) (lf 125355869110316) (lf 117110136283283) (lf 117110136283283)) (lf 4094074901) (lf 105181121531399715726983244) (lf 17249009888)) (node (node (lf 85837127663781805736230924) (lf 116561655005256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100906021037) (lf 1062975421309026468) (lf 3350935)) (node (lf 55528894341157) (lf 1035941177349128326) (lf 59930565189677) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (lf 8412526040113556504708) (lf 647245) (lf 1957999)) (node (node (lf 1695919) (lf 138548666662936) (lf 1695919) (lf 1695919)) (lf 8707709976289488437388) (lf 14295802005) (lf 17249018089)) (node (node (lf 84022336846697872777953286) (lf 13087719478) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691421721) (lf 53332690001951) (lf 3326221)) (node (node (lf 10671579287) (lf 16913129596) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 7047274569) (lf 3244363))) (node (node (node (lf 13221798021) (lf 11274616839) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 7315529805) (lf 7315529777)) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 136354475966664) (lf 16846119099)) (node (node (lf 10268893321) (lf 116560715481146) (lf 10268893321) (lf 10268893321)) (lf 1531963) (lf 9445746397716005126304) (lf 3195163)) (node (node (lf 88521357631641) (lf 126459138850916) (lf 88521357631641) (lf 88521357631641)) (lf 811075) (lf 128108608659625) (lf 3359067))) (node (node (node (lf 79791760605864921497911300) (lf 1695879) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32438747504683) (lf 1695943) (lf 1007715)) (node (node (lf 46732801122323) (lf 138549740404776) (lf 46732801122323) (lf 46732801122323)) (lf 97318457409680) (lf 53332555816989) (lf 1153060608667254972)) (node (node (lf 981871590655615122) (lf 15033172035) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064438813) (lf 107598678076773038304280612) (lf 3522863)) (node (lf 15235063971) (lf 125908377247941) (lf 7181459499) (lf 3506533))) (node (node (node (lf 9887797121270329483268) (lf 92369177608216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59926403964965) (lf 5839151123) (lf 8389566549)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (lf 12617949348) (lf 139103053766869) (lf 3227907)) (node (node (lf 6936696433977169445004) (lf 126457259802696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971869) (lf 108203214782563847118798918) (lf 3473729)) (node (lf 95119098552483) (lf 40136939708425) (lf 7315693613) (lf 3359091)))) (node (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 88858040197222780681601030) (lf 1695949) (lf 7449927727)) (node (node (lf 3288473613) (lf 100066027552796) (lf 3288473613) (lf 3288473613)) (lf 3154468903) (lf 12618104419007622332438) (lf 8389615723)) (node (node (lf 100615985488019) (lf 116560447045686) (lf 100615985488019) (lf 100615985488019)) (lf 8120623129) (lf 105784551419033653416149022) (lf 3260687)) (node (node (lf 2214846493) (lf 126458065109076) (lf 2214846493) (lf 2214846493)) (lf 4228358193) (lf 57731273269289) (lf 3375445))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (lf 97318121824421) (lf 7315628109) (lf 1657385143260282928)) (node (node (lf 1812127763) (lf 102265856147496) (lf 1812127763) (lf 1812127763)) (lf 3288719405) (lf 6376104027) (lf 14020088513050675347516)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 6778806307) (lf 3522845)) (node (node (lf 123705863905425) (lf 138553901154406) (lf 123705863905425) (lf 123705863905425)) (lf 1859779) (lf 136904835899593) (lf 3342687))) (node (node (node (lf 110512261111941) (lf 1106006) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318601250) (lf 5436448841) (lf 811059)) (node (node (lf 46732801187861) (lf 11543273516) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 68725987057749) (lf 1720442135784570974)) (node (node (lf 18143888236557) (lf 15435874371) (lf 18143888236557) (lf 18143888236557)) (lf 8389107765) (lf 107598678076773038304034852) (lf 3506487)) (node (lf 1017906985415508131) (lf 7822338331541218279556) (lf 16040943787) (lf 3424615))) (node (node (node (lf 112711552966797) (lf 102264782405656) (lf 112711552966797) (lf 112711552966797)) (lf 103915728511147) (lf 981901281160872082) (lf 7852433461)) (node (node (lf 117108525670533) (lf 109963242962996) (lf 117108525670533) (lf 117108525670533)) (lf 103366241058964) (lf 123709890928797) (lf 3326211)) (node (node (lf 8117414157133615890572) (lf 14228774996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1564735) (lf 108203214782563297027211302) (lf 3178821)) (node (lf 125905692565667) (lf 12101532530700077023300) (lf 68726792429645) (lf 3506547)))) (node (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 1794255) (lf 131407344877774)) (node (node (lf 5436219409) (lf 10469629980) (lf 5436219409) (lf 5436219409)) (lf 91277957943850287122169894) (lf 15101239449) (lf 1007707)) (node (node (lf 1677910037) (lf 126456051843126) (lf 1677910037) (lf 1677910037)) (lf 3557105689) (lf 1585320401457348688) (lf 3162391)) (node (node (lf 53328528777241) (lf 15301640278) (lf 53328528777241) (lf 53328528777241)) (lf 499761) (lf 66527500738633) (lf 3490133))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (lf 128104447402121) (lf 15906611405) (lf 1007733)) (node (node (lf 10403094675) (lf 11274936360) (lf 10403094675) (lf 10403094675)) (lf 3288702993) (lf 104576584825608357357961242) (lf 14020088509751603462204)) (node (node (lf 10404368998033204142098) (lf 13423370312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1126004373065261226) (lf 15772459235) (lf 3211559)) (node (lf 2617548835) (lf 55531042054213) (lf 1049465172316979368) (lf 3473761))) (node (node (node (lf 110512261243017) (lf 15301927012) (lf 110512261243017) (lf 110512261243017)) (lf 102816082649251) (lf 5436416017) (lf 2056403)) (node (node (lf 99516071190675) (lf 13892943916) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 68725987057693) (lf 1720439936224313406)) (node (node (lf 51129505521685) (lf 16912449603) (lf 51129505521685) (lf 51129505521685)) (lf 103916399665325) (lf 130307766132901) (lf 3309881)) (node (lf 29140078370853) (lf 56630687899719) (lf 7315742821) (lf 3285391))) (node (node (node (lf 647199) (lf 10201194520) (lf 647199) (lf 647199)) (lf 130304007577765) (lf 12544200348022960848916) (lf 974951)) (node (node (lf 7822122132367603810436) (lf 12080300084) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691307031) (lf 121510330736797) (lf 3482023)) (node (node (lf 4228128799) (lf 15034081376) (lf 4228128799) (lf 4228128799)) (lf 516143) (lf 1044962122311188646) (lf 3342663)) (node (lf 125905692598437) (lf 13490512069) (lf 130307900350637) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87c0484a7d8906119c4424a7b920e19dc4cc4a6794ce23f4339890294f307cc1234a778c0a158a53ac31d116529ce0fa8a6c8e6b204439a4a71862a21d2537c221048d29b61b682ee94d70c744b84a69861a2482533c6750cee2652532c30d122d1df63ef877c94c7037c1794a618df6297e3fe868c94bb1a542fc86b694b70c5448b4a59862a246a52bc69b0d7129564ee855294a7194435c474b84ea1d2c35b4a518fd22052527c3cb0ac9293610d830a949714cc2c4855294931f343f4879c948f086c1824a45854a290e0c680908e6f1c0c39b474b902a1fa43a54a418c76155c51fc7e30f9320443e44a3d83e20bba37ec6fd0f7928ee23384828e5f202c397474990221d2251cc0df05e128de2928a25944a1e624f2c9e50f9128d635586050d911d1e4058746946307ec47349499292005a50ec8f7040625b250bc4ad094626624eac473018d1f2e40087ca924f249c41f8016927b12b44d147058b76080c123450f8a1e259c3378973127a0dbc44e89d506c624a41b688db068a19cc4b687050c7e18f4515869112de16e445e82bb06f62872501c9f1074927560ce81a510fa12ac4b5471f8eee202438f493d8a1e1c1434882f1127e21244b3867312da19bc4b9870512ca24f435382ef1406157c06f86cf13aa12c2509c6d7141f286c3dc493d92ce19cc4b6866f12e61c14364855f05dd143e287893d10fa272607982f0927b24fc4248a130a1e046c4fd8a2f05de0bc40e58a0e8c2f20743f0450f927e284c4248a3101f6005c07c889d01e621f417687050d221274247896b12d2067c287897306c624a43828a168a1f16141a287050c7e258c49e88470cda137c4b68a2b0a8216e44b78567117a177416286bb101e1bec3dd87e3138e14944e485210c6a118428786170c2228ce04184150e26202c3c64a319426212449f82f3094a272c508887c945f0c1c1858193023128b628086ca9427284c4b989fd06c624a4382849d094a25ac43e8969142f1a442c2837b0a1a285a515c5ad0d21284e07382f30cda28ac4b647058e0a25cc33289710cda25b43378967142619c447b8a2b840628ac45e47c18f861f02515c4a5064a21f2514c521144f203c512c8110f75284e49f88490e0a25cc336896d0cde259c33888f705e6039c07d80170a82284c511c48f0ac9284e38289730cda25b433789670ce223dc332897105e603cc509887c943327843f146ff8dfe1f9c5024a0194361f824fec0e705e11c16382887d13fa0ca44b849fd93fa1c1443e8a01142716e45084a018e0a21f450988f713fa28041018a10940327f450988f714321c1443e86e112d606a431f863d05de28041a2836d0a7a236c4b782c1143b18541d289f10db12866424893f06ee0dec49486ab06c60bc41778341017e280a4f8c9f11035284e382831b10f91c163828a128faf20043eb47058e0a27f4424893f143a037c5018a1905dd28761788a1986c60dec494470594321c144b54a198dc225c4334849f12cd1d6638187588e0b1c14509c8f70cd619dc50c89708ec716e42b1470592d2284c31f863d0a1a1b6c41086fd0f4e207c37d876310361c143dc851913fa190c37384a512ce12540828a1d01d62274510c4d9143f06942904a1d8c8a18fc424893f05e20bcc1a28363140624a406381370665284e4fe8849127e284c4b886690cd6259c47b847301e6280c1794a138c7e18f428686db10361c143b489fd142623dc33b8a19894a259a509c849127e284c1a2836d06de236c44e82c1034a0e92509c2f105de030450149fd92da19d4333867311ee25c44b386e112d6284c32f847313fa2864252887c9437207440d4a1992d21434424811b0626244450b837706f60c24494811906c6063c1a04a1786262444321863f0c7a1b6c41086fd0f4e1254082830b142e2842509c96d0cce25c43398967094a21f44fd8a1112da199c4b886e112d606a433989670cea23dc31f863d109224fc5098a19068a0db446d82c1074a1da4382881b0db614344b44a1985de0bc407389ca942f190431f863d042208844b786150ae21b6450ac7d710022082509c93f06ee0dec18389290442086c3558363067e198c2ec854894230c9445e4a0f8056005a506c6ab0cc5282e40087fe941314f42d7857c940f276c3fd4a058c2a18d2501c1f90416005a500c56313ff1b0c17749fd8b0a21244b2893f0ce6259c2ce8587117a25bc252887d07ca27e44fdc31312211d56400875493f30884183857f0b02150c159862093ef12544fac82113e720043d349f1903a1da23a9c7030ea51fbe32d86b90fde207440649ef89ca1ae24f6c1b701211c1e3f7865a809f020c027871110121c1a4f5c0f905e927a63bf871b81061be438d49e789be14823cfc3b909051c06380879e93cb20443b549e38ed62786408880e93bf11d433149dd8f8e276e40e87d28de3000c04186ed10161c4a377c0030de21bba4ecc7e90f991dce381877293af20443cc49d589da13e421449d38006105437787f90f1d27460a48342939f203c40887fc939b07ec17745a18b1216844b782211179272e0f88201002d121e4948935125e0efc23e4425884a005a23fc47f0c86121a4e4c45909ba14924e3c4cf0a1214824e2c5990b1a26ba4e1c2ef05e2037c07781f1002d270618689bf862a241a4dec31510cd26ee186831310e5) (q (ReplayFast.packedGroup 6 0x10a64228428802b0054214400b801610a2009c0130851005e4a880169017258400b480990f6005a400c95d002d1fe648780168fef23d400b47f5929a005a3f9c959002d1fc644d80168fd3255400b47e79176005a3ecc8d9002d1f0e49f80168f6b251400b478d9286005a3b3c841002d108e211801687670ecc00b43a7874e005a1dac3b5002d106620c801687630ec400b43b7876e005a37bc7670ded1cf63b3873c8e671d9c39947278ece1c9a38ec7670e391c3e3b3870e882b1ed420a40838f6a020a001c7b500051c2e3da870a8e831fe43a047238ff21c8a3bdc7f90ef51dd6405878c8ddb202c376471190121c4214fc775053d1d163ba87448e9b1dd43a6471990021c623c2c8010f091c5640887148f571f0c3d547898f861e223d7c7e90fcd1e4e3f487d88f0f1fa43c344bf903a12fa32dc7f50cb51d3e3fb865a8e331fcc32d47158fe2196a25fc7af097d10563c98414853f1d3c14f40838e32020a388c71101051bd638a808280071bd400146f78dee000a598c5d10c412bbe3428b30804b002c0124ad18cda2b4253ec67315dd14ee2568a7c875f0ebc29d4b218ce62c8255ec4511579270e33489c2809f00d4027447b8c8611ea5a0c64516812bd63398af4966b199c59a4b2788e22c9a4f6c60113d92b062c48ac0957f0ecc55f4ad38cd228ea382c05f0e09292e3338a4a8b43167c2d042178072085a087c037021d086601c8218878f0ea41e345178896145a026c03500990f8e01d83e287c300ec1f043d787620f5a031c03d00c5018601e8060823300fc08c422b808208aa114c0410451089e0208226845b01041164477876a11da1eac3b107a90f661d883d887b70ec41ed461f88a2187a310c4510c41188e22886228a930edc2a443e787660f9a1f2c3b307c91896228862482db05b45694b7b8c2a14cc2b84b7988ce042424a47178e2e020a376c6ed00052dde028824096eb0ccc3b2c7750ec91d8640e8760948b02a45224b738a82075a5b8c2cd01211c1e40e870696df096c19f4b6d8d5a0cfa5b5ca1b0ff52da621f844105152c5e58b86b896cf00fc020830496cb1ab412e833e96c7273c35a4b618cf62d7e2c6868c96bb14542898a3287d7147c1f5849296b7185449b47df8d2a1ae238bc7df0e2d2d660ec828e8987130c262834096af24cc286893088f7195423d855296ab119c2404a6188a2113c2c0480f94c2203a53fc309060e045453f4b53822604d25a8c21f060d2d3e30786d8969b041424a41df83ce077c4644b4b8082010c2c045958b2a16ac2c988ca8b2b22f42ca896e96931e8c3fd4b4788ce125a5a2c02302692d0e29e857a959b015c5664b418cb20b942414b3f83de096c1424b3d84b6075a284c46d0a12124a59dc6950db52ce633e868c966f01cc0d981768dd3202437480028ef31fe43bc4b358cfa2cce2cc868c8fff1ffc40087e48e131fe43844b318b1e0f7c1fb84930f461e023d3c5210dfb1bf43d344c182e205bc26084410a092cbe34d8b2d89be1ae23cac79508292cae1af82f4965317743664ae58cee2b92593c4ef098d2c9622e83fa94870c2c18482af14852c8e58f8ab70d712c8623383bf090629242a646118c22274a29dc5390a76274a58fc66f09ae120258ec65109012c6e108830a95ef0efc57b4b1986d60bba58bcab709012c561118a2e96271adc588ca190c752c3e10d8a2e94a30f7c2b947cd8d6a1cb652887cc8e57200439547038e061cb2389c71301052c361ef8b0b8a6615ba584c0f905e12c1e3d08b058ee60e92581c2a104cd2c06110830695ff02f41784afd820a2a3257dc45b0a492be6524848282a306440a8478f8f1e105251bca3715d52bde299854c958f1a9c32e8ac695eb0efc2cd855682a7030c0a94af381ae2bc626c8aea95df154c32a848295db0efc51d4aeb877e11fa574c377060d2b9e2d7856295cb034c2414ae384360c1a570c3cf0acd1e463d986f3882a1bcc3c84153831e054a56fc3cd0ac927b61b3825d051900965648205048e158c2b2843b004a0f5a0d8c1b113d92b762d4845b07f52b6e2d7824295b31a0433786950a1a135c36d8a830d7129763368a5c95af0cfc19e86af031e053a565c4ef15952b5634286150a1a18e424987e10f4720743d14ad3817e13140a74ad18b3217ac34689cf0d6d2b3e2dc8acd840a091a565c47109212b2610283d30ac92b1e2bd857f0562188240dc81b103a1d42562c5d50cc51e2e29f85608dd71bac3c584149587185428686dc9583199c299854e957f0f9c2da83e4957b174431082b3055a0cfa36fc4670929026e1fc809b07ed1b7636f86470db92aee35083309573241c0f189b0956f204c3cdc8010f352ad60758798954b2a940488ab3828a0e3c1a04aa584b22a92558c6150c652abe0a389d4955b15042b14aab947e18ea3c6c78d08292aa634a86b6954f0c2443a4aa5871a0cfa551c345154303ac1784a9f84060bca3ccc36f05e11bee37d879909052a7618a889695370c7447b4a9983de090254bc6e70d952a5612d83428df31c9c20a86f90f292a4e28686da95230c7444a4a8f85960242546c37706112a2e10f838d06092a2607182f0939720ac43d89cb05dd270e4ae88670cde270c1b789b8950f0c744394a8586a60d1c46a4a8394362032540c2490396092a3e9c4d70a49185e30b87d294ff) (ReplayFast.packedGroup 6 0x30561958882908725dc42149598d521a9c440800b12b1304e1088570982319f436f438b8d4e1aa45bc438987160e2438941db83b6153a607c0e301ea249a606c32702a5256644086a70d5225621c2c63b070a11843894c0b85a60d1c1994bf397e6120437984ea9813038c07a8808980f132c2904c05888e113431c4c0386da0dbc4494c01876a0edc33148458f2a1bac37b877705b621141e34bff888e112c29147b388b2135428f46f3890210cc24144eb8de61ecc27545cb8b961b5a5fec3ad0752120a5fdc6050d992fce23484b7090112fe28c86e6830311a4265850b097d05fe0bf81810db52fc6226844b0dad0e1e3508511070d2e2e0ed853708f61c1a1c2c63b0c6a11645c541618d420e1430c86d882a7058446788cd02a6250c45a4b978c1e15f2552c7191041054e45b8bef1166230c4378bfb0d222fdc0a98891033a2a943398b9711912a965f788b317ee1a4443788c317f22fcc45e88c508ce1614350837b0d022e5c46483bf09061e5c3d0879d14361dcc4ec86d9074a18a4160855711620764536415391820dbc0a982f114e62a945f84bf3894e2fca5fdc8b70dc22fce46381a917e623125cbc37b0b5a232c5f588270ee60e941608b9711612fe606480d105e20dbc4484bf7868a0d241a58bf585de0bc445888910056038c53987e697e7119c5dc850d0d0220943d587c1092a148408284d9061622441b782ef05e2072c0158bf181c61f9a5f7c31b10dd2fb61bd86da97d70dec5cc416182c22f9a5f4cba50c712f9e192888e97b30d141a4834b05de0bc447688af040e07d45ec4be58bde23b25ecc0e3101505860b08bd897c7185433f86d697c3148c31686dc97bf177c29a854e97bb11a4265848097b7184c2ef8634870f0e1c36d4bd9864a22325ebc68113452f56045808505a12f4e500863497a30acc3104bcb8d4e17f4366416182c22f2a421c00b10852f3e3b48bcd94362ee25e5c32511052f26375870c978f160c4c3494d801625324aac37112a92f161bf83810de92f0e1298a3297831e744ec855295f32be457a41538d221b3c36582ef05e21a9c354855f0056182c10684430022072c07f830b02a605ca5dfc6030bfa2de25decbb911fd2eee08386de97731a841bd8a9296f323ec5bc4bb783c2153a5dac3070616064c5d9c0bd02312ec60d4819d114d2ebe48a80150016004c3fc4bad8f92153a5d5c2af039608a20b0c94302c12ea62a78ba7947e18d25d2c7c10fd52e8e06884d909010586192816097430abc1144b9f8d422a4a5cec53d0b5a158a5cdc36d04190ffe1ff856097331a845c44b97841229b25caca9312312e4e2bd857f056218820b0c31902c108c611883f8971b1b5c4fa84928efb0af42f7845b14811c8e26584d50f2914be4f88b8882c321dc43987231726221c253887d110a119c3488585058a05844448a2b11160f7c34286a106f618545c4882510461eac3d784930c72141c229852e82c319cc1df877d171a2bd43e887cf0e9a1c04241847d01920bc41a2836d06de21c4436816104e92e4e34885850a3212c42d885b71116222416286730a661df45c6854f17231f243f18a04971f117422a8b7e971b07640f08a6d10e11df62ee85ef0d9e0db4438472390ea21dc37088870d420dec44284670d02143436d8827104a208c3b287ab0f821ebc36f8493020a0c2418582af072205e4391856b0452004400481cb05de0bcc1b780fe8e470b141bd86a110ea21fc414888b04462e3408787250e461df41f085a908b6148c31c81ab0c321bd25c6c0af05ba02dc4048333068a0d24177820710e12e2e309877495271a045494b898cfe185436c4b878dea1dec1f04b858f0a1f925c1c5330ae529f62d183bf14f9009e013817692a3002c4a84b818b6215f24a4c00b129125764c58aa512b92dfe285851114652df6500863a96f30054009800b0fed2db607a80e3100125564968954967317bc57a4b3183ea0bba4aacaa512a92c9e5448016957f11645194aa58d961b3c35386a90c12002a4b0ca1b0db1257636586cf0d4e1aa4304894892b30054009880892ab1b2c36786a70d5218244a8c0150026249a4a6c01500261fc2421c0151085252600a801310010f8e22489e907c52516160863a92870c44189886e91b323644498349113124fe2d6853d121f15942b188f588760f5a46cc34b06b2235245dc36500e60a123b3c2b90bc228ca378c71b0f6d0e9e1d387670de1226e0f7821b06160c1c08a838d01220164166824090f703840898111026a2a2c02c809090c7096c5b680148987130c27f814700261ab41a0446388c602b2263c6af098d09ee13d82790061217e16a82d70ddd213e21f843b092121360a2838f0679212602880ac908b14dc383414b8bd62322088c4730222052c06344c5898a1abc1a14843802620b2420c3b1092120ce1b28aa48d131a245bc48318cca2ce200bc85b002d202e435880a901320ac404480190ce20023fcc83b0ff11fde41b87f6905b214c4a447f590ae1fd23f9c8630fe51fc641687f08fd3217c3f447e790621f9a3ecc8330fb11f0e42487c2903b1aa4593478d889e2afa214c84f08511d9e426878c806700cc3b343b380860eca1d3c843074d20461598b3087cf113c1f343e5889e0f923dac84f0f690f8e22483e287c311241f043e387560f8a1f0c3ab07c1))) (q (q (ReplayFast.packedGroup 6 0x31ee4948643077212ac4998c7b1261321e2ac8c8711e219d449a85b7125216b449b86430c7e18f430a849d12622d5c644c3df1719321e1b98c8581e60f461e888768ab30f4443b8373190a03cc47881230ab132161e88877190624e4004892f0cee19cc47889350a8207e42b28563087612b41eb4c8386e619a4335892f01e623c21e8c48d02470dcc09189390cd219ac49788f101e60ca443b412386e6190c31e83d10b0a16cc2dc85bd126e24d4494866d0cea19cc49d88f1125e03cc07380fb10ee249c53988d50bde0b0424e893112660f7c22d863b0fc21f943d18785092e048c1fd43d187a224d4339892f0cea23c41b980f301f6039c4938877107e0c4c587890a98fb074c12182470942029c03043d18d220dcc32183d111e219c433b893b125e1b844998c7d1446181446a82c119061594250853d125224c449b845b07be163c56a4c83891e0dca63ec02b03e6249c0708c69863621da511c48f0ad10f461b9820305de0f4449d866f125e039c07d89270a82288a1e8c6e112660dcc064863f0c7a0dbc36188990ac62e742b48541126e0ee401689270c2a123c05e892f09b211fc3cb8a1b0db20ddc1be8c7c86e70dcc49786770ce623c449a8c6906e624bc337893b0cd224e433b88f10ce624d41e889330c7e31b4188890b05e60bc410581f9095a0dbc493892912622d5c44c811308b60694184852306ee1ee450d8a9299031eac3ed4c7f82262e861858ba1061131c61ef8ad487a30dcc497866912720f44635c4ab10ed0f461b9892f0cee23c43398935153e12321b9c373126a19d44788c6b12720f4423982f318f231c263ec309121531e610081f1124d31ce1008424974b14945d2863a87a30dcc49a867511e231ac49c8c73116e19b449d892d07a22b2c24884fd12a21a9c49884a112521274499864305e6198c0fd854311aa24dc2c583df08b60b0456a4c7398d631bc49c43d198d624e425083d08d8b1e1c3df43d18d8a20fc1f283d118d624e42528877125a1a3c58ac313121627e4246c325116d0f463628373126a19d447883d107b200bc17943d198d624e42528877091a0dcc49a866d127619d4478883f109e0f44367836d0626242c17986910b6608340088b148d8b31ac49c849d126e24a41dc8c7c86e731ac49c8c730d8a0ee41e5892906e611c424e8c79126e31f649889330c8631ee22d8b5715dd31e6478867112761aa4245c53d0cc50dce36283cb12520f3c1e983b918e623c4338893b18d624e4321892d107e31dc4a886a70a7e0dcc239848b12620f941d886c70dc22d5c499845b15de24dc2d68b9d039615fa1b9c92d0d8a0f3c4a8853f18e623c4338893b18ee31ac49c83730ac616e42acc319116d0dce635893918e623c4338893b125a1b141e789510d4e0dcc280855917950dce49683cf12a223c4338893b094a123443b8bcb06e60c940ff88b68d8b31cc4788671127631ac49c8acb18ee1b142b085b9116e129418f88768d8b2b2c49686610a7e1b142484c77925a17f4301895098e731cc1794c758a7a15fa639cc6b1272080c638c8b718df1294636c32510ed31ae33588f10cce24d41938c69953e22da362c4fd12a1157619388b68ab3198c2ac855d0d221b142484c6786ae0d344784c51869a3142631c3a50c761ebc3b749e3858217cc1d289e30d6d2f665ec834712110aa61548c6298cb051c1a04c6383a20992630c67f07be14342b785230f821f6a62ec3bf0ce614cc34283df164228ec3cb879d13b61e1c2b7862707ed12e619288cf0b7a25cc2dc89b3077e19cc2d989b70a6603442c2819d0c2a0c6c48484b911da17bc1608ba70a9912e63398533131a257c4348c5d18be24ec1bd8beb0d42209c40f87730eca275c3e483a5090611fc2a682b90592196425c84e30bbe0ccc09c8a3298bf07ec1af82ee98bb0d141aa89cd1211084e1d7821298b708445744611864a233a109c5730ade084c3084c338bce30ca62cc6590925315e36b8c55940218ca629caa9143218d2628c34506ae0d6c1ae88f111aa226417781f5185f303c1784bdd86d60bc417781f5185d0ac615885f91717276440a86b695d71a0428686d68def1adc50c86328c97082458c45f788fe2f741dd8a3288f7135c33786b910261f2c3cd880d077e168c5758c51189a11f42fb85e50cb2192c235847b0f2a2e2c0f286f6987719bc06884e5187630aa158c5f9176d089e2bf857b0562089a628c3bf0b46313e2a6865508f9172619980b706620ccc2e4813f0e661e52626c66f08d21344625cc390d7131262f982bd162523d65ce88f50ac9311e50086389427284c28f4c4591262a243ec4c43915603d461b4c41912e03d43fc4c3f8f361f2c2ab854d03b2195417b80c9090530f64f086b8830304f40c04c3b90261e6c23f4c3990261e6c23e4c2192fa308261bc8ab01c61fca61ac46b090530ce29a8bb6986305f40c48520985f03d4071882c85b70b6c29b8714985b0b74235871498571a6c1a889ee985314d42a64c278f1e14dc37747478e8e1c4a612c545044615f2611c72f027d308642c894f14651e46453836b11c913a63c884e88307060c1994c1f914e038c07a8016981b0eb41d4847c83b714dc0ed485d9302254c42e8a3282a7054c606832910dd30762a0856698371a2c3714c198c6a183c2ed4c17931e005400580131015) (ReplayFast.packedGroup 6 0x15042b285630c060f5a3abc45b0a451d5650d8b4e8e1b2e24327856e8d1318b455f869d0db117163d189f30f7220845f043738eae1d543d5882115dd041e08388d480f301e449b867f06e61714494858f176e0e742c7893308b619fc30a8931176e0f7c630839b0caa2b522e2c079126e19fc30a83731266048c25684a110ee24c45ab892f03520c94189831b08ce22dc48588f10912086c2e2889909b22e8c51285208b8b0dbc6174489860e0c2c1bb810513ee1b7203cc079125216c42568877064a0c4c57f88b7121610141108249060e0c2c1528193072101e603c878506e624cc091892d107a249449583e908b61a3c3bf8ac7091224d42cd8aff10ee12944988b57125e1a042338c47191a1a242bd8b930c1e17146438a330d3e132c50946898f0a1a3c1f4877f15fe21dc4968ac7091224d434488d50a86041c478830d0632242c45b82210b022f4418344898a7a1e14347857b1726174438685610912198a344c59b0d112bfe4968b148eff20fc1f2471184420c2a386c53d083a17f4017cb9d005e1582344c2c106e624cc22d81230bde18ec3f187e50fd61f243e08689125e2e9457a83bf1132079c478836f187d1a2649984a510ee2d5c0d4852280db1c44386806c820f29b41038a7306da28e449340798f0a0dcc49980790f721e8c50d851107021b7430a89370c1e1a3c647851107021b7430a893712621a04549865102f224c424a8105021a242c112807d87220c2203cc10706e624cc0cd851100f201f441f85230a42116c22c877f125212b42508877126224bc19283130636136434488b7121623c444c893704420dbc1858aff145d041e1b98933033614441c0807900fa301c36e88250f56148c22d8929020e12b4250867f10ee24c45dd892e980f18ac291477f8a16116c3bf89290f7212b42508877125e06a46034c4786fe186415c8c470db9323626a83bb0f6627a6512847c820f24a44988681094224bc2568877107a24ac64686df07c2041c4f446898d0220f4492892b0c2a324441288230f561e4c34486df121604140838a330a722c6c2b84c918c2a2b0c57583810d3a28ca3bfc45b125224c434084a1125e12b443b845908c220f4492892b0f46286c64686df020e1dfc1f0861515862bac1bf8c718d3a31c23bfc77f0ef61c6c5e286190db9323e41f858107ba0f94646c4a1126224bc3408c8b88ce124a643c46103560b245f48522990718545c486dd0d3a2dfa638c69f14652ede30a893312622d5c56183df104a208c3d58793092619542b74b5b8a86198a55fc461157d2bbe24a8651152500be01783d68f0b0dcc4998785116e2edc494845b18da1a4449b85b9126a2d6c43b84a5125e24c41df846718e22bba5adc785116e2d6c16088d5063623c463dc1fb14d931c61b9850d12652d6e1b98933176e24a422d8785116e31b449b858f16b618e43f089db18da24dc34885b9126a24c4299868518df0f7c2b74b5b8f0a22dc5ad8c6d8b661a425dbc785116e2b762de8690949317bc31a47858f0a25562c286908f0b0b141b98933024620f4492892b12aa177419288770d221294256892f125224c422d8467063223c4524834506da0dbc46a88990bde178c2fa84d9034a24d429285ad0f721f143de87bf126e1e8c3b987850f5e1a141ef83a50c722b7424b850909260a7402481891465292623386cf14920bc426487bb01922b964eb848094931b3c264850d0a3d255634882c506e624cc5db88d5064a21dc25284ad125e24a44988ba508b6226431d837112aa1f8c57284c914912ede5db8c6d12512ede16281230b6e16c449a89370a662e445db4c6d858a0dcc499845b0c761f8c3e48c6f126a16b4636893708b61294497893108ce31c2637c1e115ea31bc4974c778c2a2ac430b856e98d715bc3ed87d70f5620842498b218ca22baa51bc0d1033e136451b4ae595ca1b2c36786a918ed2b9649684f30a0631dc4a886a70d9129264eb8c8c86e71b841b98690823b162c08e45c7949211f21b9c373190e24da1b9c5c7093a24bc49885850bba129c494811d126a16e41b9411d87be1a1423381230a660efc590854d0f8e1f3c3d18789092e0fe408e8c6a8b8f171c24e892e8b8f31ec6418c850dc224d4091892d1262119c25584a710ee24a41df8c8b0d8e1aa435389510856171c2418ae501920bcc47845c7877e24c42338585024620f4492892b0b8e24dc2d9848c8b8f1e744ec87870f2e276c3d186810a660f7c2a684930ade026c2e3861d16b9322e49489310b0a24d427d889901a2321c62e893699071b846418c7b0d22076449a84ab094e21dc49483bf191622641b7831b11e1322e49884670246322c0688482991b119c23c8123090d322e2c281230f3a276464389370a66154c1df84a71251321e2d9837386e622da642c6e10d21320e49686c90d9e1aa435384f912a131ee3708373116e0f462dc869086e70c94635412387a2048c1b98c7b11e219dc49780f101c2249a63dc12306e6156607780df124d0cae07380fb124d048e2ac8939190621dc091832b116d15662ac893b0cde24bc1b98671190a23c22accc87125e19dc33988f1126a07e41778559190e24bc33989350b6e24a42d689370cee23c40fc85410b0a00240088123116e0dcc1b7889901fe0b1463d85670bba2e942558932974b136422d81a51749)) (q (ReplayFast.packedGroup 6 0xc645f74caf86320c3445a43ff8a7a15fc2be881107fe0f92053c243014e091a652c043194a28bc1238249000e0044166820e994f088465383070b662d2c11082b30e0615fc0218cae969708842d98c61169632be1f284ad145d329e65385b304422984003800d00220c2c1838193195e31842be8ca50a7a091c124820f16e30a945b84caf84420312562c4df107d031618382b3061603143818ac50c410ece29e820503e60ecc2bf4cad86362402655c31b11f900f601e82210b662984630857f0cba151418583071802064c15980510121329e6538ca984420c2c01f85b3145e12b409783e514de15fc10081f1076d329e110830b007e16cc5308ca3049227e4652c40507c9328e11083070616064c15280bd05e231b42d989f907220f941b18ca1894e1b924a6c8a11299327e36786cd0d1e2b1a64ec9e90a3d326e34a86810bd6166c58886130c3219b435b8be1101a115c22f8a1b16ba1b6a64cc7d710421f6c3d586810926194436b4c6b87be1a042868c6b0c9e19545c64c178d561abc60b4c9785560abc0eb4c9583f20bba1a7c34f0665324e58e86b48d2f0dac4f545e58d2e179435b4c8f890619542a64c69899e142c2904c2788b6147a5e9c535184d281e00e831d127101e65038574803b0074485831300f117a634b85e90d6d2ede2c3848c94a727844eb84d714a62c7a3b3c2c90be21d9a5c2c6db141e14825b1c3df168d2c465e986d8924b13445194559970a0ff2246cb890c2a2f4a03cc079125212b443b407980f221da08ec6990a12047435c407980f224ec25584a516c624ba243c6b90d6e10dc266878e863f275c23e42bd8bd6155a144c615176d04764f087a4812b1e4c3ce401d803a21dc144848c803b047447880950d22161403c893b094a12b4255892f125224c4499846708b6121c49a8a2b126e0f7c00e83f707720af42ee85f311aa082460e8558857b025408e88f1095624cc2568929094a24bc14488b70d22161415e80eb11320b145d242bd80f224ec08e88f1012a12ac49984ad12521294497893108ce121c49a845b09ae0a2445b86910b0a048c17982f104120d1446a82bd063d0a26091811d11e2025463689370d2216f449483d1126a01e449d85eb0b0a0a244978af70f96204c3e787010f8e1e8c1df8c8f01920bcc178823b068a0c2c35b81050c8e194449883df092d0a2604a83d1126a1a4424e8931051224ca08ec11d125e1294634411d823a12ac634411d823a24a403c8b6312750c7e58886be823b047449a80950b6e1a4208ec0791276048c2f5811d125212b4253893110ee24cc49284d70f36204c62886be823b01e449d85eb012a24c42338487126612ac43b831f116e31b408e4487877e166c1f485eb0a9611e409184d7090e1e743cd89d91026153432786b4991f048c51d893099131f2c644411d823a24da644c813155111b623685130d0218546444c7786fe303e1c08a3297930ee42484b2385721d9c51986970d6d2bfe30c8613146528a623384d71645249623380d3163d20fe51486b88e07150c310432b804200ac123428980f224ec2f586810b0a16cc2de8937125214cc22d83df18ed09a60cf89e6812b24c457f887700f224ec0918c5106360c9447888b71792025418583090436087c647837705de0bcc064832b181e24bc44c837509ca06745aa87a10f361dcc39b8813074a059c35c86bf056a019434985dd0cc60a242ec8268812b2bfc43b8325116e0c6c4788079127631444988123124a24ac082883f0436088449b8685191e0bbc17980c90656303c05e892f11320dd407f84e5033a09ac00c8b550f2e1e843cd87a30e061cdc40986df024e05940b386b90d7e12ec04a4c8f95fe21dc19288b7044224dc18d88f100f224ec62881d903f6080c46a89350bf214cc03c893b02462aa440987cb180f161c2a7483f95fe21dc603807912763144091883f145e0c1c08b80bd06ee0bcc0fd820311aa24d42fc8c2f18c224dc34a8aa9101a321e50d8b8893cb27941d24c618b661602617c2b30721301e03c893b18a2048c41f83e707ca1e3411084a7080a0c1c1248247126612841bb82b503f606a449783a511aa17cc26b876b13c21afa5e4caff10ee0c6c4788325116e30bc23280791276314457f8877024620fc492892b020a031463c8b0f124e0bbc1798c070032032407a892f08ee22641ba84b509ca067413584810f421e6c38187371026049c0b386b90d7e025604a843900de1a5c5e44c2f8cc22bfc43b831b11e20c9445b807912763144091830b061208841bb89370d2a2e2440f89e1155217742f589350b72080c2b14c0788e60cac63c82f295cb2b943dd4be18bd6166c5894bd193c22aa257fc4ab15fd2dee024845f16f62e1431c4bbb8c2a0dfc10a8bb7971228542ba4b6398a22d8a5d1c0b1021d2dee2c783df07f52d8e49884671266135c0918b570d2a1a0435c880d1026205c3d1879b169f1f041f5847c944f1ad4513851e9617161c33f861516152c562c38b7a961b1a0430a8b0c95ff01e43724ad596c61a32512c2f305e207641a2854f0e5a1afa2acc55905e527de26f87de907b03cc17942138c2a314a00ec079127624bc26b846712520f7c3428585024620f4492892b0f021e0c3d189db13ae2d1c2848487163e11f42dc80b10776007410988b68f0b1b3432e85628eff) (ReplayFast.packedGroup 6 0x1ca4442850d0d02152c17e887310f221fc1f484a1110619dc2338ccd0ea21da43cb87b90fc22034173888f13761ecc43a803d1116185416a86930d421a7434f801d0dd61ddc244821f04362024170848108fa03641e342e18992136443682d786d2051c3668bcb0686181413242d58b7a185417e89bb10ea221428684a1110621cc3d984670cee1a042a58879105221fc2e283e915d6207c41288210f561b7c082871f09b2132c43682e50a760ee416a801f05ae1c54175853106a615940ff887085af132416982e1061200741bb86ab06d20e94366851d0bba18da16ac3c70eee1bac29c871905ae0b5437442e58cee036406782e5075e1c5238fc677090211f461880d9019e0f1c38f810e85cf19dc34a84d705cd33362508883110a143434087a3143632a436f8875020a221401e8cdd111532a617e89ba8e53015c102824a85fb1ca444285c505fa223c25388870a1a2c7c1788bb7111228f4604886d0192221c44282ef04022024073888308ce19cc572c1a509b22b925dbc20305dd2c7e1b78ccf034a21b217ec72905fa2b662538886954f1a542f58bb6949f080c52742fd8e52221417e84a111050bf6286868108ce328c3cd89f3163e1b7c064810505e20d1456c837705fa2a9a651c4d70cde143434a88130f7a208435a851f0c4e2baa61bc34505dd2ea62338cf88fa71a043e9485381ea33ba3e9c50d19cd1ca62e283130e52214c3e94b218cda17ac6294a258cda337a429c4a1122e129c4c981a910a6265c666899b199e0bbc0fd88e10c2a07641018995164214cc2c385ef0c862ea242bc6b30dc9214e250897710a600f46518ca88fa712844c847298b8a30dc66c8ca7094e26742de81a919ea34044d284d70cde0d1442b83e71342289417980c914a61dac39487bb074a1f4c1bb845306120c1c08280bd0436049c3fa8045005a1032512c1d9040628944cf4cf585e20bbc01581d903e2080c0fd87f5133e238c05e8a890ce617bc18488a5194e0ddc1ac8cf5134134061a28363003a329c350837b0a5e268267fc3e7081933f61b082f099f303442728b16986f0c4c2e285bd186e33e41a28ca1094e0d8c1b7891b003a329c5d886a106f633ee4d4852f8a5e0e9267cc4a712360bbc17881d903e2080410181fb183e005c4d388e5033a0d6405e86730bde329c18489a906ee33d64f28c06986f06a42e285bd19ea328461b8ccf868a0d8c00e8bb906f6280a61bc2ef05e207c41008203199e33dc6718ca7186d33de3f480e31151333e286868108f2055426c80ff0c6202f431f8cce99eb1a042868ce703520c4c4918cf101a2136431885210c7e1f145c2873706ee0e541bd8165003a04dc679c6ab06c60d02678c89706de3102677c20105ed310644b8a8905de0bc40f88c40954b1a845dc82d9154933b6350837b0e6133ae1ce883e99cf06a46734ce986b62972673c66f09ae18c258bc66f162d336e3d18b4c8c6314843dc87bb0f46275c36f811f16a917162e28cdb094e18c40fd820309420ad401e8cb719c2324c6728ce305822392672c2c111c5338e2338b218d0a1434590861504221222649c2c111c128962c385330bd619b45128c9299c30b044744a258192289265bc2c111cd171666d8add196e18c418d85c4992717ac66987cf0f961c044098c9299bf17ac6448cd2964318543408cbf16421f5c082882119bb0c24660c377158500f62de8221049210142c080c50079171625088fd199a2424370839b07460b0448088d111fe07fc286868108ce240c2e28495020a0c2c10882211982241266dccb7198a18c40fd8cb719730c4c65c4cd98626246266bc313123533563dc87a30dbd334e33685eb180d32de3188cd3196e21d21c4c68307121c4c28886da980f14cc6034cb7996e26ea669ccd519a6222265bc1fb196d335631881ff196d334e250888315ba334c44786e1110e22141cd83a30d02119c28685c5092a041418582110442222c660c61519822b0a669c6310942220c66a84a7110e334c4424cd58ce619dc444820310e52b96572852099a7135c31742e7963e0b9c35c4a29937621d2317c6950a1a18bc575862d0c52289a317c81f104a27843e086b50c5e147a318c631094e221c25088830b7a0ad41258409110a090c108839b073e0b044388cd31116088443a89bb18be0bcc536801d0192223c34d866f1451334e16088710d0a328430a8ac310461e4c65f888919a318142b44cc38d422e12318c4a10b7a3284253863105de29b41b1836f003a1a846614ccf951a2e12661c39b07460b0447088e311ca224c340850d0e6313645c246318b7a0ad439882430496129c2508057008208446628cc70436087c1108091198605e408b830906ee0e3c00e8ccb0d421a0418d88f3106a23e447e8901120a143454983a305920ae430a882510462e1438d87c10f261c8c29185390c6215c2666c5bd0d663286650869099970c6c47f4c2b8cde30aa664c36b05ed331e18d88fa998b0c6c65d4cc386361fda590c50d0c2a32fc3ed87d70f562084590849487070b641c183009983285465fc5330b0e15c265ec313124532ee4dd88ee99730b044694cb7858221c265ac3ad07521212398c5bd00ba092a351c7170e6228cc09f86a3066532ce1b1837b1271063e0c781189963088c18549618d2a19fc30a8aa918a620341cd896097df)))) (q (q (q (ReplayFast.packedGroup 6 0xbca63ac7c70aa5318e174855298ab23dc27088fe989f25b4270899e989b14cc2c5854e98830c6c1074c29936a304e1108bac9797315436e4b7783fa2dda107c20f177f0ca44834acd8b762b323c5c3cb0b761e2a5d6c5af18e92e962fe86c8972f1a542f584db099a2bfc62b420f8636083a517c7d7143320845cc479f8a6219543cf85648d7f0ebc517402f8a7a15ec5c9841d0ba200ba1f2c04307c9029e0538061048d083e192820f0d7e046c50c88b2946f087c1c68306943320dc1f488ff07ca138448285b3044216040628a2e93f71f3c4f8c7c10ead26ee286875691eb276c6098306841f083c415c82b064a22ca415c11b17dd083e08d803d041d0c8e33a81e70bde301a187c82b061e0c8c490482b920e0c5c47746bf82361dda065c03d13f6032c63686bf07a21d3c4158cd709c23362415c58f0cfe336458683df175a19cc1df882a89c3163c30a8c6a81971ddc270820101961d3c2dc82f300120084195802d04961594151853d0459032e3bb84e1040200f44fd854b019632f43708cd708b623d40aa8a370d7603ec66c82f706da32e44dd48f5862633c2065c9fb0d662e5c06586e489c31ddc01e84e08a772a0c5cc44e193f60c4c50c84e10dca335c678853b0e9e166c63d8cb911a617bc1ac8631174a0dec3fc801d0b8b0d8c51e453b85de0d14361836d06c62e7465c801d0d7e2fac4f8853a89c327ec3708cbd186e032c3a78bad0b720c4c1778c3713f611e433784e10d7e163c4b085dd0be615a446983b918be0dac00e8c3b1705138629e88f481971a54189890d1072244c2cd85eb0cda2aa4409879b0f96127435d8af5077e323c00d8c4d185215342e280cb0a6e13844e94a19862607640f8820303f61fe43a78cb911a6166c2f78a19174a335c3708cbd14ba204c3e58af5175b127435d4ba58626146431886e506f633c400e8ba506c627f435d4b97840230da351c24f0d452e0e189889696a3162c5c14b0f80222c3a5a5c3d909212bde41f87b90c861e8c2494add88ba06ac2924ad988ba148a37ec6fd093129462c5853314a128a617f857294330d141ac8c4093bf2204189891493a314345498651092526ee2868345062606a448e8897199e32f434a866d1589215e1858193060d20ae3ea87db13ae1eac51d811f168d1e1666388808eef3314514474f86262472394c88f06ae21ca38fc6950dad1ba645480f519ed1afe189891e8d7b125c3d5874e8d770c4c48b463788ee198a318c1a908b6318a30bc0d118b9171635e88130f361f2c627455b8b360efc3cd87cb191e0ba457a44898ce62bda23ac47305e60f360f8820107690f2618d8908875f00fc020830a85fb038c17942d78fc6193c5d6427d8486029c167423d819208de0ec82f2841f0c6c47b41178bd62e2c6694051859a01440fe824a80bb1afc31f86ba80af185c31a403d822e0bf466281170c6e0bf42de80570d2a2424253890111fe143441b86a1003a194434986470c7e128447e81a90c62132426c889506d21b3455e820f010e017401e80ab0152028c0bb8173017e04045a5802d19fd00f61b486cd0b7a128447e84a7120223fc01e8a810a3a338c481860517962efc13289d0841f0da425088fd094e240447f850d11f620dc419820f007a14746718615120612245e5821f043609944268090841f0b3c1528b5080af045c17e8cc5022e0bf46658117075e0bf431b81a9106e171456e84a119560b5c66385bd0d02143423387d31212083c481855b0a3a0f9c30a8aeb104e20943b987ab0f821b7c2908523020a13242298057047a122202bc057081a0f2418583090716087c10d823706ee1fdc1d2834517961e14009847513bd015e02b83cd0819083e31b82fd15ba045c1d784a11956119c2868681035220dc2e282d7198e152c33986310992136444a820f19c61472107c5bd04420ffc3078b4b184a16040038405060e0c2c1238a45018602f4107827d02e118de18d81168ab7088429e8b9707fd0b5e28c855b003a215c18d8ccb08ce143434085bd121206a4355803d0a3a18546718aeb0912240c412821f04361ca43e087f70a42132426c82d71129156e2de855b19961a0418d89091772209c4118773007a1e4c29d851d06921854468863703fe338c16a46378486092c1088409197e3344481455b8cde135c1a686b910321dcc29dc37b03520e920c7c5f31551030e061818e8a3b0c6c48243af822e0bf42538cac85cb19fc30a85eb0b0e2a9c31a83770fc20c1c4ed8211197d0b5618d8902822f2b6417e82d505ca22241d7888b044212844418881105616f401e88850a1a119c1ff860f16961604652830b060e045c152809087ff1a0424443af8942220c671888485cf17ac26b863514321ad2172c2fd14510b8633f837f0c3a1b6216ac5bd195221d417e887305ca1284441867705c22214233850d075e0884445861515d6209c40f882510461dcc3a989d713c21f043d782e705aa223a1d7c68110561224183861507fe222a170c4a1110616f441586930d2a1a8434f888f003a0b8411083ff060d0b8644284670a1a1a0443c882b105221fc44583e70c2a122411b823d0546086c1d784750ad20ee41e6880905c211f464e879708c2116450d8c9106fe2b0a23ac6050ab60b3c055840c875f220433185650ac60f241e685fd101211d400942e58b7a) (ReplayFast.packedGroup 6 0x440b981770202325c1c6833b01222af46128583061604a41f284030159325e11183068a0b2da428240ab81862ae40ec81cf03ea07bc05583db8bba1acc1ed83190b3a23f457088f715ea1f2c3f286350c1e325a1edc5b1194102ae0618365152a096c14181f703ea07bc0e781d915720a2c15a8be70bd6167418c8695060e0ddc15282d101560f6c2d8857d0c1e2c4460cc68111fd0f6e47e85eb001223dc1ed8af5002a1f2c35687e518311f3612d828306ca0a2c54a8cf510c5111667a833e87b723f42f58a6707b623dc2228af509921f325f3c1f506430c641904ab986ca0a0c54a8ab91a12096c5f3828503ea2cfc6854be786ca003c54a825b05062ae4684827f17ce233c45d8145067a0d0c522878d1a4b10fc0b94be78632242459580eb17cd342e68588ce9a47096c1b282a71a3a0cfc0088cf5095a1afa68ec6ad0c412ae655c83650506096c14681ef119e07d4685c319121133f6153862095730d9412d82830d560a340e780c3152a004431b4a75920e0c644664697864e0c644834321862223ba061c321048a29d4061869715722dc6193890695730c84122831914e90a0e54a836500ee0a0c4314245843a091253ac0c30d2e13fe53a88cc8643342c061869704b62a541b2832116de218c19e865d00ee181c0a284ff117622cc46488cb16e2233c55c858911992dc61b28a950642218c03b825b067a051445d84ff16de19743038d0b0d2e0a140ec8cfe95730ad41ab8a8f8c2a2c8245dc00f167e0b3454744ff864e0c8406189b501860d945b7865d152a218c30386971572342c4dc890719fa26c2190c3211a16030c371432185060d940078d1f117613fc0c8832116e22cfa190c69705060d9468f8a9504b607dc0618d1d03b20a1415a832115722332190ca7506ee0c844818909154e241268ec69705060d9468f8a9504b607dc0618d1d06ca2a5412d828303ee1a5c691890306322322691c0c306ca2a5412d828303ee34842f58327119d34864d885eb137134761b28d1f1a39346e68d8319120922ee1b2800f152a096c14181f701861a5c52288bb05160a142ee81d91a3b0ddc68e4d1f8d5628b268eccff1a3a0c9c4dc4d1d99fe339c68d89b50642241268dc695058a1232061c4a10185345628986da9767286c68b45ff91922a9c46540c3893a030a0fbc1f70bfe0a32061c4a501852b8616288b281870d945d9869704b60cf40618d148c0f07dc3038ae09a33116c5c64d1586121dda689c2c5118d2ece1b2828304b6344c14681cb1766003c52284ff03220a9400886bf0725344e5d9800f0506291427f8191054a0244166833b1a162a541b285ff1a2a1b9468985bf0d21344e2a282231a25345e34a8a92841f083c4394d158d2e1dda682ccd90b36232227fc25b152a0d940b98c5d09fe00522ffc5ff1a0934464638d0d8622246a5d9c28304b62a541b28d0d11760a2c142855f0396073c2df8d11002a13fc21d8d15010e0214689865f09220e4c5d9830a9a2b344c19d8173031a06ea689cabd192d34462e88c9787ca160a141c25b001e2a541b2807700e600542a38c5d0d5a06444198393192e0acc14185da9177096c0078a9506ca07bc59f88bb00ee00542a38c5d192e06440484d0f89c226da686cd071a172a541b286ab0a021b34684c6090c020052683c6e50d211a5e0fa86969a0b181c00a4d03918e22f446284e1119534065c48904972b2e5448d4cff9166232446788cb19fb0d5c5124cf5854a0e4a673cce70b3a16444d74ce79192161c4654cdf992e0e4a66ecc5d002933662ce85a912d9334618c8872999b231c18c8900998f12b41f24b258d9210fc365404980922c92662c005001e1f0a54ac36502921abc54a4cb58d3e142c36b86270a3d323e3f286348ef719cc1df877a939f273c52e4ad589ae2b5263ec66d0bf207843a54c5d8d5a0d0a61fc2590509305e038817697ef137c0d2850d17092fce2728467162d2dee42b830703ae0aac1c84b3d9802109421186b093c703ac67e489b83ea081c40542458a8a07bc59e40a5814a0912263c149098d1a26223868890f72ff45f942e78ce60b9a163c2c716f51df60048bf68ef707843be43eb86b6278a1f0c00d10f50a76007889a830f135c33786950d72203450d8aeb0f46119c340850d0926204c3cd847d102e1f041f58a93053a1b7c0c3844d006e148428f809d0dea1dec30a83e0908b0ea44224b2385922c8a2fbccb50bed2fce2258bf2977719fc5dd4b7b8b522dea5fbc1cf18f92f863398c3e8efb16a43be479f8c821e7a552c68115492e3e2258b8e93a31a044e84bd98ce6323a2adc6750ab52bfe2268afe957f111c55f4b8d8cda2f825aec44b16b90ac633682b0874f1a045c6403380660e9a5bfc44b16fd045e33681168c2f161c30b477f80121dfa236c69f08d9294e3378a52965f163c62e4acd97ee2f62521c3af148500965668024876716bc1d94b0f801e2c3a586c351165d293e2dd8a4e8d4b161c58641818d4a06025bbc2cd16ed179633685e48913162c24443838d060e0a065c11b01952f661a68bd887c700ec1f14c0981d630224a8c92d12a125264c5894882230384088478d8d5a305a021c0430f190f9e02183e69273007449c446380e6118a65fc71b0e45025604a84829973146c23e4ca980a62b3c12582a3045932960778c918402)) (q (ReplayFast.packedGroup 6 0xac08b81f7192a073e11481d2822f076422784511306083408b81cb039e2f1a2dbc0ef05ed157e0ec811688c7108420b836f15121b3c17786910abe0a14305444388c6110c2a3c4ab12fd110e221850586222452222c66f077e17ac23e8ab70d69110e4bd8691088a259425085b70b62110c4bb4445863223ec270898703ee260c23184a5088a19cc4bb4463864a2202222c4e1130e07dc4c1845b0a1a107c2108417094a25dc23383bf193a136426b894d156a263a221c98319c6261a0fbc5ad03ed10fe20f8421082e0d141ae8c37129a2a241424407820a1262201c35b05610cf61d0839517090cee089830a85eb023c0468421067e0d04132816d039a0bd2191c36305e10b461048b2a858706ac38d428583ea081c3da428383ee107c0478307045200442a081cb0aca198c179848f08ed098e1ab8aa884b70b0c1d241f7889e11445a141d3861602f43da41d1863a171447d41bb81be03bc3da410181ea1ed2052c30d122901b6355836902020a0c03686cd0a02140c27981d5037607442a382630bb6029419f41bb884223ec4c3897f12ee260c0dd81d283ab15040fb41bb99c625ea036c6ab06d2040403689870d560da4080897f050623ec20f8421082e06ec0e9c30d175d06ee20b8421011e06ec302898312f613846718965094225da0ddc21b050905160f981ef0c15040637084fb0d950296159862280db1aac05281d10a8e198c213801108ee02940e885fd0d56151c33184270bba016c141806d09420a2c15188e9120a33844d4896f03ce19d422c859b077a2902052c05b06d21aac141841b08562c9428186e10d9a1774301844300da198c0e981cf03aa0cfc1a18145014a1a3c252877c814b029412d828a814b003c00480110b7a12b4080817703762914052406d85060554008806d094211da036c46500d9096e16885870c2a096c1608c9311b612243e587e511ca116c558425b8b0e18d43f187c90646096c470848911b50c8e47e848911ed0b46474890519c2265c4d4896f03ce2bd40bec59b08b62aaa036c28b0546261443088e9120a33844d489a112de0d4c0f386750d0214342cd845b0c76311c3f087ed0fc61fac3d1874d0f921f0424a82750aae1d5c0be83c3035601b2151c6150546240447282c104b50a8e30a8c550546096c146c28d11c50a8e1608ce5051b138446d428b935e313c4d341d180b60da43558015029213cc1a186cd03a2097c142c22b0c15096e2f7825a85070d8451e425b8646161c5d3422b83e616e413e41f783e61d8a0f2c5ef058228120f1c857146e02420b9c4a707c902ae3728c6c815333f4121405b86ca02a4122805b015605cc598832082e722d445981f50675030e45a8315119902b64df88ee81530d945988ab906ca096c1158283109a079454a81f71176030c142825b06ca0024141822b109a22ec05681e50186078c1bb8b6f0cba00440ec828d02e610fc0548177020204ac184428594ce0ad467386b319fe0c6448189050bd609fe5c88c0683cb0d9412d82830456078c1bb828503960c1a0f1c3650506096c115884d11762ae454a81f716621acc0f18cff04fe17ac18c890283c70d940ec8285056a078c0f2427f99ce1acc68d8cfe845702b455c8365001e2a5412d828303ee08ac14582a3148a09fc0f788bb051a0514692427f85160d941418a9504b607dc55c822b06ca09fa151cb3f04fd0a2e1158ab90d660d9454a825b050607dc19e8145117622d41be81e505a20a12115c22f06ca096c141832103ea0a145ea822b03ae1974222422b854608aa056c365152a096c141801510c6151c35680ad0516176c1528623015a096c1b28a95002a31740a2805b0f990f6e4108b88815b2a5400a83650506096c62e81451176218c2a381f7157202b413f805b015622cc0fa8cde8677250c07582f684ff1acc13f82d183b207d467f427f86ee096c14281e5856a17fa056cab9152a00542ee83650506096c62e81451176218c1bb81f7015a339c0f282ef1a35078e0f18319154e240a0f1c9af03c624120f2c3650506096c54a801518ba051445d81f7015a339c55c85dd10c60ddc0fa8d1a82eb167433681e5078a0af20b9c28503ae0a8c16840ad86ca096c14180ab00b602b45f38284815b09fc18882ef11dd02ae02d8245195d016e122854506ca096c426822300b602b40558173063a23346918b8082e70c64055416b86ae061a055c36504b62a5414181f70a8a088c0eb81f5048a240c45980ab16e102b61b2825b0a8a088c0eb81f5048a2a5414181f702d602b448180ab116502b61b2825b0a8a088c0eb80c3152a0a0c0fb81f514ce07641228ab90632052c056416b86ca096c2a28223152a0a0c0fb82450b860f942bf40ad9192230c45e835719122bd202dc05b015a096c2a2822303ae07d41b2884d01860a0c0078009152a004423b8663192e0e3419d809102ea06cc08040ad84b62a541b28b6902d6337202dc25b05060d9414582230a8a2ae435980c3001e2a540568b690a0a005435685d1106630942c1805b080e118a02dc365001e2a5412d828303ee0914111854501862ae435980ad0a0a2da400a86ad10660a2c2e88c250b06016c2e18bef04b60d9414585450446075c0fa81d9048a240c1ed88b280b70f9402d8462815b0d94007800904b6151411181d703ea0a0c145884d0186) (ReplayFast.packedGroup 6 0x25ec044898f0ce2113c047808d0842105c228850d03aa261c0fb82b118c216cc2bd8983122a0e4c10e85310cba074444084ad094a25941ea897708b60efc2338673193a2a9426484d9125a22841b48c650d9a0cfc3da860b00a603a413d41d183aa261c158891512f604240ea8987056224541be8671089e1144630821112f608b40e88383125908b6286837283ab25ec33884e112ca12b401e416d891228fc3194117822e262c0b6892d03aa261c15881d1922a022420b878d131e19c4047808d07260c3447d8c5f06c6074417a86cc83d70eec23e41d5822e262c0ea897b095625fc27084ad12c9075608b898b02da24b430a8089131e200c3d788050f8219c444081d50dc225fc0d481eb007a25920f5c089082e1e344c7858f08b618e431985250582177426488df06ce1b320eac11713161fec4ed867107a21a444c185bd161625941ef897a82db045c4c586a10ff6286c1bd8beb0db6261c15889df095625ec286897e822f0c7447d816d022e151a0e8c089131e0d8c3388421082e317c0e841178112263c3388421082e31ec08b892d0f1a0d8c36681d185de080c30541178ff6286c197811682db0c7447d87fb143605b418a8915022f24b4047808d17d60e4408b898682db05b446f8c5f0ce105b61358089131e0d8c20b878d0ce2023c046842103a20bc4132816d068507063a08bc4837719c42da855e822f2c0433840bb8d4a277424440898176237c16086b103aa260c0448987014b161c54740898d620294116898b011219c4227845118c2087417e81bb13bd02ee3588671045a262c04486b3083e1ac404489150ce2029462f892d06f21a6c16c81d5130619b42f586b7101a1d84198833310261f2c13582df022e250442585330b0e334c343854d0e0e007c0e080bb0007000c39d81ea845b1ac42ff41d58ce21ab404489150b8619c405282030112245435981f705e6261c34a837d17120754177881f18be0dac4f0892d114230ac4bb80f313bd07560fb86710b72023c21084170c1a09f40ea822c8d6319c4356cc5106ae0d6c47d8c5f11bd19c608b88c08bff02242a3c31512290bf605282fd0a8e260a2e1c3151315151e08b8a9f11810bf617e892d0d36022448a86b3022e230433685eb0d6e203450d831513162fac20fc98718da1b9425589de85fb1a54052811711820bf454f898285fb029408b88c1083e108420b82f118be0d8446f894d0cda022448a837d062a0fac4ef898b034a151a044c0a5022e230420f8421082e02244a88c5f05fa237c17982c10be6080c4c1866d19d20b9440989870f96170a17ec6b305fa16142af89870b1a163c4c58ca112c9157e08b88c10442298217ec11711820294227845105fa261c11082b10b060c2c4c58545017a1ed419480ef11010bf608b88c1014a108420f84170112254462f88df0be60b04359860d0c2a0b9462989830cca19bc101898b12ee16e45114101858217cc62940898d660294197855f1306045c460820305e6032434a841f0842105c044821b020225342ff87b501f60bf22ffc0c90d2a029407382fd92ee2fcc4bd410185fa0402044c5ff022e230410182f305de023c210830b017a02241b580f504ce2dcc3da40899102045c460820305e60bbc1ba8089065616e413bc3291315022608b88c104060bcc17780890f6a03fc2a081d7149e09dc03082408bff045c460820305e60bbc07780eb01be0dd43da85db843615040eb830b04ee04a4120455f865e1a54052866d0bd61adc40987cb0bb6262c19488810bfe170c179855f130d17fe08b88c1011e023407780df0f6a086c09583910609176e33686950bd61adc4068a1b05622fac4c345c3822e23042278451044229842d8c5830b0a14c411b854e8a0b0f7c24944438dca0f42052c8fb0d66045c46080a506fa24542d88987063a1e141cd85051315029647d869508862e244c380a50b630ac418e898a88871a5447d86710d66045c460881f13c21adc18e87850bd6110c4c5450585ca110e4c183d107eb12ac37242b1822e230411085b314c10a0e1b58aa0839f13245944117822e0c9c4c54117822e0c6447d41178886107c2108417058a045c1a281cf130e0a0c4c7836f0dc20d8c4a6897f125a06941bd828594062e62141c1cf130e164408b8345058a107c210841705060d841af894d11be17cc1928881094a25dc272805d0dfe2052141c28513061acc221822f083e023c04684210d620e4418889150d1e0a0a142c1cf130e164408b8345058a2a3a0e9c0c905e5073e08b8345058a07dc4c1859d039e237c1b6835f131e24b42f5866d0d362c4c1928881095a259422d8546839f045c1628443083e108420b81cf131e0dbc370894d12fe0694667897a839f07dc4c181e10bde167408b8345058a113c228866d0d2a1adc1588c491032204c29887450f96160c2bd8557042216c411a83f512c9045e11781d311be073c4c7835b0a0a023c1778695022e0bc20e7c22f011e0a140fb850505de3254178820b039d0a160e9822f0a0a108420b860b011e023417782f1005608340e681cb060e0e44355834302da1b320e9c443083e108420b81d3131e1b844bf82ef05e20a1410480c901ce038c4c1897712f62534339843f88ce143457241d3883e108420b82ef0d2a10fc178828501ce037c071897712f622045d4894c822f))) (q (q (ReplayFast.packedGroup 6 0x7d417880df105902362568cc7094a074431782f1068a19d4046885512f2252c46289a5133e1a5423d408d868a1434046818706be22bc00e81a519d919d6178836d06c600741bd8675020a1ac446288e30ef6267a358c50d173e27d436f467585e20d8c1b682f306160c241128223072208340c68b448c5f0ebc06f80ef02560c2c184822306ee30043f487f10fea1a4c33984d90a1a01cc54940a3894a331c2568aa106de0d841b5834501460072305c72d0aad045e042806281470744051899d12fa253c42c896b134e26b4689837b1935028e350837b014621544bc894b118a25a44c889a508f6267a051c0a312ce061c4b940a3811a25d44a388511186266c4ca82c5193502360c388cf11da1dec4d9402f805e088415889071356028c25189a307ca25c42868bad011a22b40d287570f721e8c50d830b060e04141bb8aee811b03b44d8867513561434432895b13121b9c22d859b011a045c34a8b8d0bd60b243178263172e20341c08bb2822f26c44dc811706e20da44758939058217bc5be8bb8822f26e40aa8479022e28b44ae86cf0cbe1a9c427860a81470ac44d580a3115a1ac449e850d12911ac615884ae8a872bcc3cd87bd15f5028e158899913560884257805f0b6a092415889a308ce14344338221063e0f7424989f31042328c5dc89b912720da4044830b06820ffc051812b0c1e05dc021854309f50c7e2bf85810a8633f2158c221198e16cc358402f94ea12b466384a5005e0c7c48088ff11fa22542868467034a136429087b90f8a1e8c50d87730dbe041418483771a2e0ac41a28ae107490c7e01788c1063d250634a8bf29183129418c838a8efb25a43be889c8fc7267c454877d8a1a25021c5c8c5118622440efc50d0cee2502017c4a5198e12b4017834503be240445988ff11ee23f40c3890906e223440e8877b1205077e18f834503be0c641a9c8c5030e230a0efc319118a22f446188cf06e20da4458801d03a2077c5dc88c9103e1f2459c402f805e333218fc319118d00be2528cc7095a00bc47f88f711fa143423382b1030e19bc26b80731a2e0ddc1cc83090a42041466a42b191fa23dc459890915c2074422d85a91206299c1df877b193a234426483e10bba1824300863b07161f8c36587c90d1e15342988b9282930efc18f407388ce207c41289d70f562d3a017c4a5198e12b418c88c5118600bc0b588ce805f231446184670cee143445e882f117222fc22d802f188e01cc00e86a105a60d1c1bd8bb9104e207c41287650e2a1f0419883330b9e1d5c28f817b035632fa039c8c50a1a116c62388c30cee119c646882f117222fc35583af156601cc458814906a60b041bb838d0122024c15883a503361c6c6388a93104a208c3e087af0a3e18e43098722805f16140178d04856314343b4877114361f0454986dd0eae1a7434f861905610d0609688fa8563066c51940738d56016c158807301ba1df2039c0730366016c3558b3702de13cc281814708ee3004460800a8553037407487f482931aac6328341060e0cfc0a482a908ee2302260c113028e031c47d84c09293241c4cc8a7b1283119c41944c788e2131a496c14702dd24560898aae91f706cc17a45c983e2080440041838306172246fc2210a8a07c45bd47ed947a0bc43f682ee91831a9c5ad47638a8a1d8a45dc6811321113e008844e91431a044b448818d022292431c0e701f63002426c3251189212e34087f4907b185c60c43f987f2026c026483381ae2b923dac4fd001600543da46178cf2185a3f6c02b10011fae340899c8d0f0d5c34389b88f9b07fc53b47b5802620223c6c13501d20374400478596ee0b3454c88008efb03a46004763844615fa39dc21b14f11c0e04381b88c2f185c37fc6830d02246230bc61717ae0c6c2be85b3044219c466386b18afe160418382b30e0505660ac83328d5b1d8455d4687868a0d4c1a388eb146a24e2338c6811109185e3408319118915f633f86811341010e2c180430af9170e1ab85c28c1b0d541a388988bff003400287f28b870d1c49d45bd86ae266a2afc347124d151e2798503175d13ee27985031291130e2fe856688c716942cc896c88a3087c048434186d20d02214c00b002600543fa43cf87a60f3c2148013002a0ec2227c2230d7d10864d384891351107e10883770609078e09e8a32811302240f1405b8112016a20bc08915710f860448c9e8017022400540138112004a1c1c08909850de604483e0853b022414e4015811200521b9c08914890d9e0448a7e85fb022456342f58112290a0d8c08903610ac6044883284f702244fc40918112024213bc53d0ac508b61ab89b683ef0ecc56d40258b5e14f41d98025014d07562d985ad119107462d6802e83770d141a38353127223ac3558bfa822f266445685011371034e290842d0a4502361a2835706aa0d1c4dc88ad1a3e24e2044c089011a262c33f8683130e0ac448a408d8cf2022608b8089131602344bb86690d1a2d842d2898712ca06ec2a3408d8112262c08b8671011a2204251897b12ca2cd42d289830d1a19ac47d808f840620f2046c277011302344bf8089093a25da044c089131e02344bf86e10ce231b44c3897b011a25fc0478089190a263a047c4ab110202244c786e10ce216e42de898312ca185c59788a101a613ec23188fa811b) (ReplayFast.packedGroup 6 0x4ac53b87f488c30c640178a6108c229bc2868327136a26e450b89990d2a25c4079859718d60f7c178861b0c3a0d145428a4f151f069426f8af713cd2a161a2886512b62624286836106d624e4475804986f62ee415d8827103e20943b989e10f121eac1d280490a12124c0cd8a330c86136c3ef4a7f868a27241a2899b06ba2a844514461956a29bc1938999149e03cc0d2846105e129e617882ef01be03bc079812b105a29de0e5830a94eb0d1417880df01de03cc41688a314e60d644704a618632298453783271372061c1ae8aa3115929be19389a294c30c6455a8327115a06944d1850d08ce118417882ef019205d457281f913bf19cc4d8439986c60bc4177812b073120fe1a282f105de04ac28fc30b17560c221ccc30b0396277a18ccccd0e5a00bc18c8907120a12b462a41ab830e135c1cc411d8d2a14343ef883f023a205c0cd81ab0f8228cc22a851e845b26dc116818686331cb40178319119a12b46814a4f915a129445148338cee20ca522c67706aa22b445584ad114a1df6270877c9487268c252899088531b3c36484f30a061a9c2144a4189c2259a1cccb3b0732148251fc3ab075a252c2868492944f22ac1ef889c931f00dc01d849893170c7447f49778a021aac1b48a968c1b1834478402f92ee0ebc017822106160c1c089812b0b42010c1598621131607c4639498b84420c2c09582f28b43151464883b687e30884185811310ae0c1c1d782f105e60d8c0f8820107220edc1598042805f00bc4c7802f0b4225dc4c583f1064e233c46288910d2a1994511c50d13f306941ae8ac487e327e4082812b05e20d8c19388c5112222dc2868bb9034a0dec358882511861eac3e084a30932125429188bd0c860fc434649f986160c24658822506ee277c19388c5112222dc28681a50d422e1426c88c3094627e24c5c02f0b4225dc3fe89e11446289c089812b13160c9c46788910d2a0d745964a358a1a3042513c02f12ee288c3fd8a1b06120ddc51388cf1a2e2312513c327005d288e3fd8a1b144e04ac17883631445289e3fd8a1b1962277c511c327118a2ee445b4a058b4a1a32501c30913be27a41c849f98612277c1c889e901be03bc19387e693d3008c17949df875e0d8c35582f101be03bc60045a1805e263c0178977156a16842518aa1068a0c9c4c1c353119d16864c18223044a00bc4bb8ab5068203ac1d7868b095e2c2417989e306d602c40898b3d041623044c585a091831fec3fe8a1b13c225344608ce9133e27765dc8934816303ac18480b10269168634683270b4223224c1c02f1306263e19388c6930700bc4bb80eb156a0c2c08989831317199433382f3136607e4105880a930725dc18383770616041442b802f156a260c34683270b0a233c462850d1a2e20943d5849907ba16044f18c2e930725dc0178ab50ff61ff450d89e113062a844f18345129a0c9c1a949878db21b7434a850d1349260e58489e3068a0dac4a6818f118125de017897712ff0c74480497b8f822bea4bbc02f12ee08844bd88ff0a1a25fc47f82210d1612bc47e805f0b6a19a44c18a6f0ff61a34110830b02260ecc4c3497f894623dc1f28bad1206199c2cf868d0ff61e8c50d897f0ca22d3418549878b32240a4c1c50d0f463044082830a92ff08845748a9292f70c7401741a383462b624bbc72d005d1bd60cb81a10de925962868c8a92bb11245c34951806e00ec5a38854913322945dc8898929b26945dc893a9183238c5dc88d48ef72f343fd472d863a0c9c4594675863a1fda2e1ca8511e20d24468455f8abe1fda260c19b0a4100ce63385c3121100be017803304420ac41858113025602362e482f2806700bc04689ab006622b40d284c1127a285c28684d90a421ee43d18a1b0dbe2ee4082893906160c24111837702ea345c19189b8898300bc04689ab006622b40d288cd05ce266407982f113460d14286846113721a5426f883f17ee279c32183770f72336c1844461868a32cc1b6836311d624e415d8a0317710b9e23c84ae804702140c681350046018a0bac0df01de2002019c02f011a00cc4664117868a0bc2058c0eb13c60bcc1c88023022d00ce55a89b913560b140198a17133225c4584845b0b52278c4d1836b127223ac5dc85f316f900ce1628ab513721a5407589ab08f219d433784d713621cb4690859d05ce24f435a86190a1a119c0c38ca3102e289c1a2835b069a1e6c4f987cb0f82118417b88eb1272120436f817503b6081c0fa84c1016230c4019472d936226ac4b8877b050623aa33ac34101d62a844f182f3068a0dbc49c81d903f2082c4dc86a1100219bc0c384d70d72044c49e8819061604d44b88745042201142d48234888b14342338187115e25cc4d981a509b219cc1df89e90a41028e34a8bf6811b12b466384a503a2028c046899d12d6264c45389a71a26119c33a82f305e2076439689ad0d2a1394222472d868a0efc339836306da0074472837b02bb17bc59c87d10f9e1dcc3a68701074a09d40ae84828ceb037c077812b1962005a046c4a5095a0234287896912ce22f444e850d08ce069426c82c515ca148406487bb05e227841a28ccf0fbe25ca046c4ad198e12940e8808d1322230c4ca88a30a1a3364162845b034a1d5c3dc87bf14361ebc5dc863b003a17bc2f588e113360d7c317ca6d040e)) (q (ReplayFast.packedGroup 6 0x28744cf836308f62ee40914111804e012425780f305e6080c3fd87a313b6286c088894906ee0dec1828931125224d41088a508223009c3fd87a3147e20143e08a1b009212bc07982f303f6080c01782df0bfe21ac10081f105e20d8c420837707020dfc5b3878d06f204440ca81b917fe034c04986d69083286c3d18b3b12e621044d2486b956a278c46086750d1917fe2ff896f0b3e26ba33ac6650cce26ca2ffc5930b12287220fc7a313b6124c32886550db6107c2b9457780a603a42b6813508c306bc0484027804e11842bb45c78a1a2a3459d4577948600bc4da8a1709c225c2149c355034a14341ef86a106f62ee41698b85104e209441184dd099e1dcc3b287ab0f821e4c1d283330932124c0d18139016e195408787210e4a1dd438b861b052615da230c027005e23ec4bb8461020a19d4435831d120a23dc47f859307be1a345a4849888c323ec024802f095e19d443584610bfe171a435c6650cd624222ffc0ed0ada2a2c48a830906ee0e3c0488005001e21ac66287f5167617fc23dc59307be11ea4c7cc551209171e4c785c688c328bc23048fb804e23ec4bbc4a309f523ee33a8027005e274431f86430cd620d447988f9120a23dc47e859311fe23ec1ef8c6b12ee11ec249861b0c3a225436d87a3034a0e043dc80d318d2068c51949d1805e118451a898f863a274236bc6d7131e287a36bc0d317fe21544528c710e3631a436b861b0f29274641a88f311f223dc44a88ff07be164c0d2847b0d1a31ac3fd88050c3618743d187c113a214240d180d3181d287e6388be28f1b1e343f884c9143d28d62578977145f0c7447d49498db61a844948841126123ee47b88f111fe0f7c2c9847b177121061ef89d08f1b0ed4420456d80b206cc09a44fb863a23f2013c027145e241c4dc8357030e268a173cb4916c10a861ae818684c323ec09a402788f2012401782e700be15b4082803f02260454095812d145e26d449e850d12921b7c45687a313e61ee44108bb912721aac1b4878d0122087c1c6833f04be0a841308801048213ec013478d8a1a21944ad898901262b0c5f187b30f1928be2b68105145e00bc2e38b610ff61e8c51a898a8f1b1a7434f8c768ceb14344c5456d809228bc173805f08f215b449e850d129222b4185834104361e322b6c049005e15b22cac5850d1a1fec50d859517d62d5a228cb6708a20c122cac5850d1a1fec50d86150db915b602f830b043619d44c585c70a1a119c2b6813501922b94548456d86120ddc28684670ada06542ca85208adb1ee43de87a31436282c24986dd0ada1a3233ac341026a03740748674945f11e43348a7a93e32a4445649838db20b8430d8b7e907f13640d28b850ca220ca2e3c31d1209165626c8a908a3f19d44004461920a0c744da431993e22092058c9370fe6014c350837b026a06545c240498632012423084a5133a264c2ca851f068a26b434a80b105e603240758bf3114d02c6024851f135a1a5418c84610b2a0d1401789a9133a12b44b583df094a264c2e384e5114e1e441a080b1020a044c5a387a513c229744d3820b03f2005a2e3c1d90cde119c4d483df118e165c35c85c7101a269c3d181f9168e04145d0451f88c21a2c18c839912720dec024802f13522674256896b07be231c2cb84a51326147c3208673134e20fc095830b042228bc2b9483f907e0bca28fc049118e0c64230859506da239415d868b073224e41bd86a1156a229c01789a9133a12b44b583df0b2e12944c9898309a6138c28f82f302560c2418582af072205e430a8bbb091a178c1638c208a3f26a41ef8beb104a1eac5a381050a3d260e230868b06320e6449c8049133a12944c98467005e26a42568983019212043cb8a0394362faa4c1c8c712d6165c17981d90b8e269c41fc20b03f2005c089830906160abc50145c78a660efc2e385528b2b0bbc17880df01de04ac53b801688c3012446383271355012618c802f0092232c23088cd095a129446288bd1186143423383df092627cc4108bb912720e6441f898288c300bc02488cb0632118446184a301e623142ca88bd05e214341ef834508f62ee445b836306c2233c44886950cca0694562447b904a20843d58a0b0926190c346446180920c6423c8461119e0d4c1a6835d116e278c44844618cd2012418c8ab51122069426c88c50a1a119c2908ae50f72032450d82f117720d8c45b4049863200bc230868b095a129423d8a4314f2259c4cb850d068a165c63583df0c361874537899b0d2a012454788a2809314344a3885112ea1a2c4f18bdd127201244704a6f956a0db445188e1034a0aec667447b895a1a2c537847b0a1a261c41f8187136e25cc4578a6187be069426c87a712c9261e4f18aa112720d145dc8187104a26dc4b987ab07be259223dca6f095a269442a8979129626844b48a610d2a19bc26b8597068a1f7c23d880d102e267c4ed8a1b0f820b8454288a5034a279c2928b8f0a72186c4c38c5b0ae12a1625680eb06820bcc10581f90fea044c058c30906160abc0584a6f895a1a2c55a839912721a841bd8a6f0a1a2ee441287ab12ca289c398c1a50e6129be345839912720dec3508ab5095a20fc42a894b134225a445281a509b22e14530836d11c60aec1d287690ee2286c3e082e10db2149430d8b8e94c30bc417780df01de) (ReplayFast.packedGroup 6 0x1a3c2dc899f07ce116c30a816d0bba17ac4d283710851003601384a5009200bc050830906ee05e40068905132e268414788aa801b05e418483770616003425284ad0836011405b8135032a02c205bc21f05f2046c02c809106aa0e3c4b3897510a2251c45182930039011625684a502f2106c1848377001a22940d28045026a02c617a8373012602da022c68b148619dc18483770616087c0068007094a12b40228059047208fc048838f0322007406386a105a61984232890f0161106e47f88f711fa22542868a60816f129425680b7049616e40a883fd19c629021fec4ad0d16290c4b488a509b2150a05bc4a5095a1a2c0ec80b7078b29041aac6770ef90a8e1aa8a45114502de5218855129625a445280b70cee20fc06b84d9054611fc24083bb0cb21944175881b13050a8e3cb87a10f36286c3a987370f7a0bac0b385250ca610c44c1417986120ddc185821f015e003400384a5095a0be408d856d083e024409a8179071e050c0228239047e007406386a10cc211944878a67054624144ab8985132e25bc4d082d3068e1ac42868bb9021e209c40f80730e4e1d9438a87230b9e0cc2151c4a514ce0074256868b05460b4c62a42a38d4202c42868bb9103e209438a87ab0a66124c1ef896c8163290c4b4899f0a66162c1df87150e0e1e0c40f879707fa32e436d40a18092009c52684a5005e02c415180530142077e48289971342077c45542a38fee1fd441681df0fe10286058813501420c240e4c18d0e060e42050c049026a02c40138a4d094a00bc1d7830905ea0ddc1b980a103921fdc3fa882d0fe20a3e286883e8393129425681c90062092c2dc83d502a2106c20e843b08ee15243318339051e0a8a0e4c4a5095a08140fe82a302a3299c48187e3132902de47f8355114902c60248027149a12940178151003a1a841bd83c508c224144308957130a265c4d087f30cee0b4c23386b10a1a2ee400c80b1104e207c26a84cb0eca1c5419983310b9e072405b89d288c3009c0248151003a293425284ad04c2014c3fa882d0f862ee41ef88250f56259221ac4e10f850f9e151899e878b157c2e1800500a615dc16581fd043e09020a8c56d15160c241c783af0121009e024802708c20544089812b095e0bca0a8c461004e01240a880df01de293400b4151804e00bc024846102a22674251899308ce26ac1f383e910b225f44d482f303b207ec10184af11ca269c05785890d1a1fec3fe8a1b0f9227845608a4b19d210d42f383c5135a0bc41b189330d420dec68a8844895f07c4100801682a326ac4d4896b0b26267425783df01e60bc417981d903e207ec100820311ca005c4d389d50cce1a343fd87fd13b61f244f08b51149633a410883b9135a0c1455a8363159605422cac0df01de005a230c02712fe26aa046c0e90119107e2b6846082470e3c523411d8dda1cfc10b40db9436107a046c0dd002d009e0138049005e036c082803f022604ac046811d0cce0bcc0f8820104061fa208ec11d0946171c2ca86430a1a119c60887a313e61ee43fd882114421a3445588990b1206bc09186d68b8f2ad42ca85c70c870bcc30ec1f1040220b22e3c50d182227cc4108bb9035e278c49d459585e610360f882010fe9047616f84af05e607c40fd820104061fd42ff886b0a1a1a343c687c11009036e0138049005e036c08e840d142e017c33989b10b76080c39d817505e5103608e86430c7e26d44b8840d115a06944d184af0a1a0f7c079849305e21e8c4f987b91042279c5498453996626e2206c9c313321034521411d823a285c251893d0a1a114c4568a210f72286c5dc893902460a844dc4453956a2a8c0c389b8823b26d4432895b131225c44d184af0a1a0f7c23c80f305e20bcc1a281fb0406172447589b113aa162c09b8c6b0c3618742068a4f023a26e41b18cb312722e7c3508827104a1d943d58c59069d047626f811c881b03cc1798203136207ec4758ab51372171c088ca8319d1036e0138049005e036c251805f07ce04444cb89a10a1a103449b871d17722104455440d8a1a265c4f1812311560a844db43e780be19a433389950b76080c39d82f301be03bc41641118092017c01783e7022214342068b5706f61654229868d0b12267c101873b11820bca229ca030ff51036251899100be278c45281a509b224d44d2869506ba1ae440988170f36282c3e0868d0a4a16142c48453081a267c1dc820303a611fa49ac36311f70bc451e88c181be03bc3fa411180be128c0888b609083283c510471d81d6098236bc8af13662b9410181d2835f2cec1ca818682231fec4028a1b0f821b5c0d7811111322ee4510892e835f03ac55a856d026a25340d78b3b06ee114236bc8050f821ff44f089e30222048c36b899b114629fc4fb46d7900a1f043fd8a1b144206ac457412386c60bc451e80c901be03bc3f8882d08ce2b92088c9911442229206dc02705be0124017811b095e11e407982f105e60d140ec81f103f6080410185ff10d6048c088844b0a1614344a5896911c61fd44cf88a5015e11cc4ea8667034a04dc34688070ffa1cdc3e48a4b189a0ee41de83c30bce12443ca84c90e3a036c0b24123934223a44d786670d1a1fec3fe8a1b13c22ee4674893706c626da088c02f0092009c16f84af01e60bcc10185ff05e2044434686670cea))))) (q (q (q (ReplayFast.packedGroup 6 0x28f41918ca501be1fe21e2c1f104021fe21d0c31d12410e2e1ae838b18a10e4e272838b93c6229a1aac5510c82155a190c9210cca248a154c4d9034a2e1431f865106410976350890d10720e943b4877114361f0436c81610c26096655f852482e31aac1b18323067e0bbc06f80ef039a1fe20b7c1f50fe1051e1b7837111a101de355836901ba051c632834304ba0964154816f02e201dc279801286a71a541a9839519d50d4e34a8b3b170a207c1d08c3c867b143451041df8d4224e20adc1f90416200205bc33d016d030e0ad847c816f02dc463800d1a1902de05b800d03be22d4461889106fa13640d280c3095a0e2c46288bd11661434233828f170a233c31f83218d422b9400e80c90645077e05b800d06a61a2c25681df044e0c44161c91712460a8448c4227912e293c45788a5113a0df414741df998e12b41888321122e225c48c89110a1a28843dc87bb0f46286c4eb896517720f7c00e891f06c6089c17881df1239066e0cd82c286a7003418140b7816e0cf6252833c805300a41ec40b7801a02dc68841af886e12dc5e940b7801a32bc19e84ad035e02dc4598ab5119d06be190831101d6245c48c89110a1a1e6449184d70cde01cc0d7428f8cde0a3a113c5ad044d0d0648881d109c2247a19ec00d066f030c181c311064e2482154c18d07250a8e1058016852707642a9428f8a1a135c0398d16844f14f4113857f0012072c49f42198e820862146c20b03f21f9a130c37d06f6242a11fc3bf149508b64ef899884572484334891683bf03240e4c67315d906ae10d8ae30a822dec19b81d682a3164c1ef8150832b183c1ff417985820e920a8c1510d1905de4c589a282a3036c3fd4143851a23a2098c8a3144e259206dc7a3080e036a095c2c51a31044616282e480e3278403841038c1e1b72069c6690cd623f205bc695118a1434461835309ae0cf2058cbbd11e102861af88ec812f034c4e38a32811b0d2c30640718be60172036c327112101261b182ee807f0c9c461402f901e1ae2013c1ef04820b2c1668090801b01240178027095a129400689a9133a25ac4c9806d149a00fc185821100ae1654179405783b2080c4d386730a66162c1df8a5514a100fe0248027001a00bc4d4806d149a2674252899308ce12b44b583df129e25f417c811b120219dc01f80c902620234038858f0c2a11b404a89a700ae02840814057865600ac0168211049615a42ba82b50bba015a01fc027094a00344c98677009200bc4d4806d149a267423384ad12d60f7c42d894f12fa0be408d803f114e035c038858f0c2a11b404a89a7012e005c050c0af06160c2410883770aea1f543ed87d71932275c3d588210a2a1bcc5a386d9021e1a7437c409780a6025c09a409588ce0efc04a86a4812f08141258373061101c623385b900a2269c3ea83bf0df501b64ce84ad12d60f7c252899310b2253c0828113025e2d1c3d489f30f261ebc410805100da0ad42c786150ade18e4327853908be115c1708b5d17c501b654082490496005c108820514a2269a028c5b90d4a269a01fc027094a00344c98677133a119c256896b10b600bc4d480490ada0144003834106160c2409a8211043e08fc11c8091071e050c49980c70d420b4c330890f134e14cc01f8a5080a30124526800d002e014c130404d8a661a9401fc7930cb500360138049005e003401f850d094a12b403682f305e201440f881fb0402080c1a289970fe60134222811311560e6418481a509b200741bb8cc280db0ebc25280df01d603bc0958309149a0ddc4168c010fe21a4c3984051894a12b41798203148212b4058404d8d162ad44f18987003a23844ca899b008b04445dc403f934200fc06f80ef025629343fa403f895a25a43458a4305e607640fd8203081a238c4cf81130ce614cc2c583bf06120c2c2a982390f9604d41308813039233a41cc89a4801b009c024802f001a04ac52684a5007e24144cb89a108ce143441988ab01d203743f9403f894a12b401f8045078a106a022c0e901ba10d201fc0c9094a12b43458a4312f223fc42a894b12d20aa415188a5034a13642c7845b0c2a2bec3dc87c50f7e286c39b87af02ce2ac431c809708720e6c15c8c82801b003401384a5009200bc01f81df094a12b420d83c5025e045408984ad0d16290c4b488a5034a136402280a115c61fd4028824b056a163c22d861517d22bea022c8a5034a12942dc83fd02a100fe006812d022a044c01f8105004e1294256868b009200bc0228905132e25bc4d08467045a143424a87a313e61ee44108bb9127228dc1b48091184e01b42648c170fe501160068027094a12b40248045148214340968115022600fc08284ad0d16119c36f87a50f4627cc4eb87b910422ee449c8a370122024c0268ae3158602dc27088f7108e258c3e189730cee2f1400c807106d21de40bb84c919c61ecc1e3847c816f14340d540b199c60a2a026c1050a1a1b7c4f98821198101160978115022600fc256868b148601140508ae3009a1fd2028c1fd016d013600c896910aa25e4117811b060e0d9c108809300a201c405b824b00620ad405883b9178a163c22d86150e1218e40268558816f08141f340b1856a163c22d86150c721f844ed8a1b0ae2193c5c440a1807e0c0c12482a501220b341f3822b159e1fd2022c9690b0a) (q (ReplayFast.packedGroup 6 0x17a455d83010932121c14b81c507be0862085c315137102b607984a312462484190891912221a5428689f9112e045c4f18261172a207c410847b13c2282c48f8aa9106217742c2859f123a080c13b4073806212940068073015902ce0b580ac812f00c42528097006211e405b800d094602cc1be810b0a1a04340d2813113820c544c4895b10ca25c40f3836d06c623ac49c86a105b22ee45c28827104a137426787730eca1f041d2834f1576068c15b8139178504c60868155016e00c423c8097094600340598a75137d043600680b70062025c25180b308f2043418a8a4e821b003405b8031012e128c05989c106de1b9c28080ed145a1b3c32f86a90d4e213c5508b7882170c5452140b391de246448883c70a1a33c448581a501630c645dc409780621294039c30d074100c6039800d122e0df4018899b016e0c544cc809711fa264468b881f13c207bc05188a306d6238467484431329025e039800d14c901ce14a84ad052a02c41a28031001a025c1be83e100e61a5426b866f030e1f7c42a897912d223fc1a9880d1026205c28585110ec2286c3cd87c115ba02cc34a866f068a135c3ef880d14361b6440b87c110321dcc288850b030e252c42a81a5026102ce1be86d90d160d141138361003a0b6455d8333053217340594073812e02dc48480730ce6110c4d94073934a119c2868973131a257c1be8417003a253435082d90d622a944138073021604343b284d909962aec19985cf027e1ccc391441788ce14344f184450a961b5a1f0c03101620d141868097801a025c4914295816200c4006834506e2061c14a893d07130c5448c429586e2135c33783450fbe205c3e0834110261e6c6068695101a286c40c877307120df459d86d90a160f8420b81a5074a149418a829510ca1a2220bc31513820dac45643e18cde0d1426b87df06fa20643b989c107c2069418a83a5058223aa1f0c66f068a135c3ef880d14360df459d850b102e1f041a0869517e2204c3cd8761062a21944b888eb115a2b741b0893905b22aec199824f04a602ca1c4c3710cde0d1426b87df1026282c4908a0512210dc64dc82c3862a248a0b5c31d14d102c605b80b1006200340b542a1901a206440b8a1b0ee61f04147c6d9074a18b429240b38bee0e240598c2282d705ac161830d06e20a8420b416b895a1a2c113816b06fa0f8420d830d082e061c1478c5118be23da20dc37d095a0c3420b8187051e0d6c46d441791f623fa1f0c30d06e3242451e833d1472202a0b5c923123205ac0c388ef13c63142058c031016e003405842d3901a206440b8a1b0ee61f0436c813185a60e92058c0b102620b0a1b4c0c905ed02c609880b0868f07ec17b419b862a22b2098c9c1062a079a058c9231242225c18e88ef01d60bdc0fd88d306b6025e0c38918806300c4058834702620d141be8975128e21444c8850d061a23f41b7836306da228c00e88e1034a1a8416c8bb9199e209c41282bf056e1d943e08abb0666094c09c8096826300c405880b703de0c3447e40b1833600c41a381310161052616081478bde1232098c37d034a0c3426c8345095a0524154836d0a1a238c1fe89688163066c0188347095a331c18680b106de0d8c601889d114a226441288230f561ebc09881d105fa22a2058c89511fe23dc0a383690162209441187ab0f5e25941ef890503a2240c17ec59b0bde116c4a2419b80620df41a380b7033628f451c833d05fa1fc4154850d0fe90bf625682fc867b03bc67742fd947228f4075885305ee1f0c0ec81fb04061f6403a87e8829313640aa84ad198e106c47f88f7120a119c19e81d10f76299c0a48902833700c405b834706fa12b4663830d11fe23dc0cd8693152620943d5896507be24142d982fc833723fc233850d11ee23e44798835131e116c2d981d114ce240c64683bf0b36327462384c909961b342ee8bcb0c1e184c2bd87950a62066c4fd854c868f00c412e8031016e0d1c18a817d03ce22b41b1836d12720dc447543d5971226d21b8c1a503ce0d141be837103ce0d143b4817886e31364350837d034a2e1416c87611576093c12985110a1621944ad82c1074a1dc43e08258868f270401843418a221302169c525052a1a2212ec315133107be51e8a39105a18742db41e7947a06060ba82f082fb0dbc0758a890b920bda067c677019e30d203bc44d08961b72018c0b7001a245c214803111de0f1c678801d04c201dc160843080ef0d2c26c81a5074a1da450d8181070e0972018c429001a00c44698917095a331c48c8911068224740f380758bde0b040be8b38806310a405b800d122e19dc489890d107212b46638919122214342338833112e07bc1a0891d0062007435082d31772207c03989d70e2a135426581c901b2033c5e94031895a331c48c837106822444359841700ee1fe402980e900ea13844f68031123e151c1ea860907c107be48c84670a1a20cc44b84ad122219dc489890d107207640ff81fd03de24743fc80af00ee007435082d3068e2ee4413881f00e61d4c38a84d509960bac06c8bd28853003448b80b7124208ac1d088ef085210c663d88d2885333c426c83c704c233c40d2890b0d420d2c20fc2c1074a1da43b687711436282c3e086d90d1a18ac29243a1801a0e82203c2cb187d0ff616083e7874a25ec3b843c786c6) (ReplayFast.packedGroup 6 0x13c150800904ee042c03a82d288670dac17782f1151200ac0fa8b3c80eb223c19288cf007a25cc372869107a212e44d988af00ea23b40fd8b18854311e408582d300120a840c3c30d030d10a61af820905dd0a8626b86950cde11e413b810b009e0b4c19281a906a610c419e82a10d710cf61a2835b06ba045c62882ef067a00ac2144431864a1f4c26b86950cde1a2c1cd837b072a1b5449c86b9086220543d788e30be618d437289548863317c462442998be28f4622441b86c20bc417781cb18110c361ae886d06b6314408b829510e10b4e004820e84ef013c085800904ee0b4c1bb837d072a0c3419489b9082f1f4c4d1430d911e223443a84d70cde0c9c3ef886f1026282c183868d0442163444542d385a60c340d4832913721a5433783ea861b0b4c004888f06b6061e0c3888485a70c340d48329064a256c43289b90d2a135c3378b850a16144420b82d31271105e4758c5f11990e4e02d8b6c861b0024447888d10e2135c337832706a621bc285851103f60c340d28b1910d90c36437866f09ae1a54438882910f2317c43b82d3869a0b4c3ef429580b6302213bcbbf10e5013e13b8295009e0c341c9819d07c2335c19288c718f6329c47289a905820d641d287690ed6286c3a48b99003a0d8c355832305de12bc10180bf134e0d0c2f7824d04e50f861bb837d06f6246c1a0c01d0d560d8c6798341067d0e4e027829504ee229c1b7839307530c944634393947a214c593430d809e09dc180c329135505ae378851681a328f460f82f0809f0a5413b80090352013c1b6836302d60074350837b05f6034426c8b850896142c1898325071600de01b88b1007a329c46d88e915f6283c5c442fb86c600741bd86a106de0d140d48c03064a2e0c4488ca711560b04297416b852a013c1b1836d06de09dc0d4812701a213641948325131232cc49c88eb0d4204fe5c2850b006d049e19488ac809f09dc14a800906020c4c192838b05e20bbc064802b05f6055407f80bd06120ddc154844b0a1614341c9801d07c200de1a586a10352136418682c107fa0e943b4876b0eda1dc450d873513ae1cac3e0816102ce11fc0b5806900ce0ea409f804f006e049a1f0c84d074331ec471439385e202f4184830b055e030405f80110d560d0c50685d904ca317c42642fb86260c941c5832105f600741a4837b06260c941c582f103520b041d2876914362e7c5f5884d147a329c621438b819622d217dc32305de00ac35583af05f628f4101803d180233dc071807511390bee191802b1122038c17d87e686430c845fa434185e202fc17783af00560734600433d912222c402d80e301ea1f9a190c2f1147a0bbc63d802b18890c362888341170a1eec4eb8318860309dc14a8301061a22b40688325119a0bbc101822d087e268a18cc63f16390c36194827686030a5413b8329064a2a243f688cc852b042c4808c4104ef042c0048873110e0a5444682b7019209dc4378219007a21b443e81a509b22bec3dd89d708fe2bc41dc8889040616e41e889ff0ad109de0048295111a042c43981c5110e0c041b78276860300240858873062221d414a888d056e0714443830104ef21b413b82a886030bbc60480e305f7072c35f42b7838a221c15b886f043200f4178886d10fa0d141b681a509b20ff443842b7910e0bc41b7836d10da21c40d282bb052f333c44242958012042c4398887064e0c54437887504f2068c43684d9052a0ddc1bd830910ee02f41b189ca852b31ec4388669052a0d141b7836310da21dc0d286a1083d0a560648669147a3024436843f110909e619182f110ee0dbc350837b10da069426c8b8504ef1434442422783e20804404421986de068c17841c586ee0df41bd8875003a0c24183836306460bbc05e81cb005620220d1c36f147a30220c1c6ab0d921b2c59282790c021314009413f8db204fc36d416b89aa1164292413f8a222bfa09cc88b09c22212085c00902162fbc01e84b082631824366410d8bda2f4a085c009063a0c6c44640d38e260ae457f863480af034c53d4051886610dc1aa404d81d63322018c0ef04160bda004c00d0062002452c813e801300c402689ad001a246c05b831513560434480899d12360df434a899300a2203450d86d90c1e204c3cd84670cde12b4663896b001226a42d9857b0a6214f438c89a705b20efc499839308f90146098838b0cde1f7c55484e50be61e42004c96b07be15ac4c9846712361e8c4ed8b4700a20bec17f870702d6015c29889a7121e0024085404d8062013409c813f894a26aa09cc00d0062296204bc61513b6286c386404d8062003448d80b7012e12b4663899d021a240409c893302620db4472813f134e25ac4c984670d420b64339804d077e0df40b589a90582166c2f78b110c1e15ec29887070f8e15320b5c3df0b1614cc38a86bd0faa28a209fc5b9040607443bf810b14c6005a026c5b3009a26a2098ca3d026104e62e2836302630cf451c8016821b0034018830d1235042e2dc8ca8815b14fc26140978062003448d8315135501ce2d78564806300c405b800d012e01cc25280ad01e6045c23c84a302160434332866d153e26c2086c69506fa08bc18a898912b6290c0f389710a1a028c68b8353115a209c40f882509b613344f1836b0eb21d944f087ab127223ac55482d90306))) (q (q (ReplayFast.packedGroup 6 0x5c03284ab05de0ddc1bd8453064e034445b82f3194a037c571892681a30d8c46782f301de037c571880a81730f7c5a38c810ae901ae2f7827e80cb21dc024888e806b00dc1ca839b06fa005c337869501a200d41308839122624340a088b50172076410183c5123a02bc06f8a5d0bf220643a5874d00ca09cc035889706c206d4496406b8d2a19bc1c0837f09ca01a40358067178a1bbc29b8251038e28cc23487ee81730e541ce82f306fa243448988390d2a19bc1c0837f002e146406480eb01de037c44b87f909ca06f435c880d1032204c50d87370f36059c0b28b5500d201ac0338bc50e361bbc3db846b027602e451985170b961fba0a0c01709560c0a01ac0d1006e0e5400b80350282068c1788a3901d608cc13c8a3d112109362e488cc834700d4177414186ee28e41ca839b06f60c9c49c82ef03b212ac0ad89b114ba17e440c874d04e609341848aa115ad00d60688695006e0e541cd838106fe0df41bd8377002e050401a81a2854322dc1b08890852f044c1828a8b04720a3e0d88134834712ac16f8309060e044c0e581d304ae068c13c836118f222da13cc89104021fc212bc2030519068e33784e50d72204c505868d101a1e8c184810503b2095c0d1827884af0c1c11084a90bfd074e4c482568347052c033874a806b1a54337839507360e041bf837b06ee005c193893906c212ac45684e50d722064409874d0e8a1f2c4c48309060e044c10881cb1002082c01a89b082830344359803704d605041ba80eb05e50506068866f006e0d840d181d3051e2244179837701de037c3f8821b148e04a4123858502810a3e068839504660bca13cc951118a23245a385890b3e257212bcb6710ca233419683670eba024c38b42338d2a19bc27286b910261e6c1bb80c901de037c5aa88c515c61fd20e9c395073a0c9c45681d305e500d663e85f900ce167401a41d38cde1a5427286b910321cdc4c4886512b60e041bf8377019205d40b38165037a325c034806b00ce26d45e2871b0dde11ac09d80b90f2a14e43f741a381a205b6255801682830e541bb87f1192e17cc4b088aa827f25844d0403583c230cc0ed823504e6095c01a874681a31a543378037072a0df41bd837708f221dc43a813f06c221b427286b910261f2c0a081d902da0b4c446886f040622242fc80d082db05040ec83950cde1a541bd887708f200dc09f836110da139435c88130f960df443a839b06ee0c1c108816d10de00f4101887d030f2ce4444416d86ee0df443a8309020a0764337869509ca1ae4409879b10321d1440687a3002e129c442887d08ce11f424b83ed07de08d20a0c3950cde1a541bd887708f200dc09f836110da139435c88130f36206439b81d310fe20a41ca839d07020dfc1bd816702ca019c389872f090212f42358140827f0dec43b837d10ea0ddc050c0a105dd03465608b011115028618482f1060e02f4015841b01fd00de1bd8017006e04fc06880a112760db446a40a186c60282068c4ab01a104fe438888f038a31ec169886e806f0df41bd8037009e04fc130835f11a504fe1bd8377027e24e446a8327116e07ec17980df16ce03bc493821b148e04540948026827f1a543378395002e0d7c1b0889309ca1ae44098a0b095623ac19388b111c6119c58b868d01920bcc101859911cd013e43b835f10e100de1be8377002e00dc02780d185de28e406883270217042c0fd81f104021f62085c8b1040e07d43f340d191d607d40c0404f802e0ddc1bd837d006e21dc43882d318be21ba01bc2f105de12ac015887510e20c240fa80bd1011005e01b800908f2042c480813f002e231c1a2888719ae0ca44d5803d12d6013c16080d1135a0f841b1836f003a2ec465386a119f50346359866f0be61b945548c6d07a2204c3e58420809f23943c8836d06be26b4372801d07a230ec1df89a6802f00dc23c810b1202005c4d6804f03b20bba00bc01702da00dc09f88c708f2042c48080090cde1a5444380d1033a0faa00bc03708f2042c480837706fa005c48d416d88f2042c01b8901027e231c4e688e4827f00dc0048325110d049e12686ac80eb07e4556401785de0c241788307005602f40e58016806f11e40858009041e061c03a8009054200dc0d1816d035207641a983290726262446686a118f60bcc17788eb01920dbc09384d9027d068e01b82a1030e01d4004816d10de2234334888f03b20e4c02486a104f231ec0d1887111b221b40d284d9083d05b600482d3006f08cc147801d0d420a840c3807503b2002414b81a906260e2c17782f3019205b453682fb09b20aa4225850b006d05b646786e5007a1a441e88c6d12e6161425c89b3136e116c457861506d62f940b6429784660a3c00e82a1030e002444782b710de068c01e886d10fa0d2c0d284d907fa31ec4384233830e01d40ec8009064a08cc44782ef06de21b40d28296851f061c03a81d900120a3a150c18700ea00241508430886b1f045ff443186f6105e0ec839386a6012443b832912710d4e447832913710b4e192832711190a861bd801d03b20a3e177836306c2223c45784b91a0d061e00484790216061c107427791d60e4c456418784ee061c194841684ef135c34a866f0d6601d40ec818703520c941a9843105e60cf40648a530ed61eec40f828e830f00240c3407588f2) (ReplayFast.packedGroup 6 0xefc5258489114a238c3508c2d03d2077413882e10dde1bd41d24261846208bc10a810d05be00d417c80191372256c4c4832d18f61d7c0f388eb06c624e435089a30b1e0b04236848d0bc617d420a4231821a00641308231064e2314334868d0ff609961ef809684c71c8439287750e2e0eec04d4231842a043401a8019137208c40c088eb156a22b446682610ad60fa42e0861506b20aec4c4886512b6268c1ef82c708da025c3b487e1074a18d40cb85dd0bea178c03a8a3302ea2eec19181de8463060447588cd04c211e411682350a660efc0f085530f8e1f3c4ed878913460f7c1188a5083030db45398180842b043401a8019042909862c985971199096e0d0825a84a30efc193868d116222443fe804d0f920a4a11ec8ad11d606d4075804d06d6081c0fa8b371002018c5a9423591920c9c4d842338cde1adc40987cb1416122434689b0842b1a543378b89103e20844f08a0b037a063c5af81b083d7161c2f5817083a722a447381c783f601320c7c35b031d06f6337835d13dd06c64758283115905c634a8961073e12320a9c6b31a420c9c0a5410d82da00d206ec8a50506238a062c2ef1472226a04ac2e50bd60e7c4b04035806a0b4c446886f063a21cc04a888f18f621c4062888b04420c1c06e8889040616bc50482b304f90376110830b020a037443e85b504f60f744428b3516922d1a06ec5ef0b3219a41df868d0ffa275c3e48bd9047a2ce2062c095006a223418e887305a621bc4478c7b10e219a400c858d017222241018393173203064108a0b0d1902e616085ef091a09fc3508416812b00d4446831d10e60b4c4378019012a222c110830b020a1a5405c887d0b6a09ec1ee8885168e1e8c4f987fb10422cd436c88890c1e282205cc6950cd2169434687fb0ffa286c4eb87c90db2183c50488890bd62b441df835517b20d140ec8368812b1a5401a888d063a21cc33480190b1a2e2440f89e1075e1a54359830d12c21ae42f985eb09ca21c4444886d085210ca01ac019002e00d4439867717de00f443e80b9111e1b8463683d10d22222c44288890b0a0f7c29983bf012a025c1748c7481732fbc1ab80b9111602ee110817318c2031435f40b98d2a00f443e86150b1e2e244b088230bba17cc2f5879310e222240ff85b90ac614c46378884806b1a2c17c8019002e0b7c01a822f007a0cb443e875b00ca222c05c888f0dc231ec1e88871110a22242f780ba817321fc43c830d008d01962d9817304f5011e34a866f0b1e2e244b0881f0be217844f0877509a21ae201ac019002e11e44378035111e1b84253888510fa119c032888b1456113c44482c50172011c18586bf0182001c5cd82f0808f21bc44784a710fa1b8444284671456222405c81d9077e19cc22786910b0a0ebc43f8879105211e410882250af201e443b86a101ba0c241c8818d02a6132427c84ed08fa25643cb87a10f3a198c50d874513b211dc36d823506aa154c0578513008e043206ec1d908f2041406082f106da21c42f78b390f8e1f443e587a30e8a1f945a3823507e618ea060cc09005602f407f40b9877e19cc53682f310e203242f781e115f101e650680490646030401583b480cb005c3708885094e21f41ef856b08ce1a442c2886f10fe21e441482c50c2a025c2df87e100ca0c2c1ff81050a2a024c5a382150f521e4c06e40658c2a0f7c2b58211017215d408287d7061220841578b99045221dc1b18c94806b006400b8479061a00d444584a7058a21f443f8879105222141f28c9b03a2222201bc46703d62d7201ac30d0d2a19bc35983af00320b145c485910c2a00d4629881f10ee17cc4f08c2b10e210cc4364035861a0b1455385911112258421485f310e1006600b837d006a00dc00c803506ee019403c830681bb0f7c30a858f08da18e431a856f085e117c29c8a3280f30ddc0b6814102ee005c1088221095201e418e89b512e20c2408280938c2a163c05c407988f2015c483890511ee05442c983df0daa01e43464065802e21cc447831d17de223401e86e106120c1c43e8c6d0d220414108888b110a16140324019806a0df400b8019006f1ddc477831d0956248200cc035006e05b41bb814102ee119c34b8b670d2a19bc1ca838106fe0df400b80dd060e084410d8221043e06c40b8851f0032014c09a810509520d9c0de8093063a256c4328989136a25c45e283df10be2d1c35e87a50a72278413186b9086e24920dec37703a6241447b81510b261b5405c417182260c2209dc13b120903a650388f081bb05dc183846701921a5407480dd02e103a60a0821b08ce032434a851f01d205c658b817109ca068e18e88ac82e3250444a41418d2e13fa09dc615017223da068c5f30425019630a80b8806f00d41bb8873063a2fbc446803d06120c1c43e81050422088444586150b1e02e4442403586fa0ddc01a803704c221d40b88922806f00d401b826b06f60ddc00b806501a212ac09d8a39028224e463c855c828328e45b382f1005603ac0d18327028207c4405842508461aac679833f029e022c1324141919e05043f341a3937205d40a0c6ab039a0cfa09dc37716ce0dec1768453064e04ec45b8c7902260c1411c821f051d04ee1768b6706c6233c0f88201052e202a068c877111e0c8c1b186ab19e600ac19f80bf039a2022032c03506f6)) (q (ReplayFast.packedGroup 6 0x33e1608a4880af008c000831d006a005c02b8099895223da02bc001063a008c48280010cd2164c34687fb0d16008c00c826502ed000603b8023006a006400b8001095602641f48479002e12ac02b8907075e08840bb83e508ce304c4d883bf0b36033c3d180d30d4224e41858089020a044c09786df0f0a1b4447582c10bde156c64740cf87d20f9460989b10b360efc233898910ca256c11087970f8e072423e80cf05d2036457a85530a6206bc0ca804281a7286c36c860f008614c438382e317822d02000c035002e00040c04047934a07ac4cf4001821a26d402382750046005c0bb83df08ce26e423c80571312256c48380770032146412886530c9e1a7434f82630ea21da43c087970f8e1f840d689b1037600041fb848308fa035c21684ea80030f7c233898910ca256c11782f9002e14641e083bb0eea1e54390873d0c2a15bc3ee87db19321eac28a8b471746041408782eb10f60c2c00081ed04620844160871301a609bc14f42638c9e276c13180da84eb163c4da4251804605dc00c83df04a106ee34385290375094630a8b89104a208c3d58793168e15d40828b1a835b14cc1df8c630391011e011810d120e0d5c23c8057136a2624432895b02ee0f7c23386950032005c28c86150b1e05c42368047012e0e9c2f887390ed21f844068515037a2c8c1d28639013a06b211ec4a7117901de011810d0281008e01a801908f201dc011823d0532005c254896e82af0b04582880680d30d643b987650e9a0e9413a86f502ae01a437782dd066508f600c803500ee008c00b823d064e12a445e423d803200d403b8023002e06060b68098806f081c0fa880080470fa401b83270302008c1018bb7194a0f9417980df182606ac3f94023806e0fa44658023119e073c12882f3047a095a128c53d01de037c14687e704462dea011c6950a7a19a41f483e5118a094417982f104ae044c1858309004608941c8832f054206f440688131436282c36c868d0c1e16142bd4251819203ac04f8890830300dc23c818104a20a4c14cc221075e0c1c18588570226096c02182b30722188468e84270c6d0a4e3348861130a255c4d789a1136e0efc2cf8ab50d1a22ac3fe81b593ae1f240da425187d20f9401b86690d2a094411083af0616044c12d80430afe183c2c280c10db1096e32e8545194a3002128c6950cd226bc4d083bf0b3e119c34682970ffa22ac4f08ce9038e23a20c0c3270cd220bc45c88bf11920efc2cf868d0ffa275c3e48181119e2ad444888c5036b19a42338ad308fa032406a80cd09c6134c1798bd305250606334859f0d1a1ff44f089d7077e0c9c1f480170d2a06f4674889104a222c40da80eb0caa01341b5847d0216081c2648113166e018c09a403787d2005c01b83e5030212ac6144181895626d44d88221077e0c1c1858857022617240c089b907e2012446f8174830317244d1846710ce1a5414b82a9115a168417b8361185e010a01bc3e9002e00dc0c084ab136a26e412d832305e608f40ad425b8a7a037c0ba815b044601245bd4181806e005c23c84ab136a23344d889b9045a060447581e105762ad445683590b460efc4c4886512b60fa44d183e508ce057c2a98c330aae14c432b864f0bf60adc1918939057a1e5c3d0876114361dcc55d86d90db6096c14c8b5c857b168c1df855314fa11f406a80cd09a62f4a15bc0c902ea072411187970eaa160a11ec11306120c2c01182250721057e3e887cf0ee61c041d2848302be11f201bc23d02da26d4466886512b61a541f489a30552045c179815b02260c2c1848023044a0e444f18037115908f634a866f002e05b446689b1077e168c15b89a30cde0fa42338297115a2a8c11e84c918950ade67485f903c2182a14bc66f052d0aa606480eb013e22b214bc4e5187206f201bc6950cde13940de880d1032204c50d87730f362cec36c825b0c26186401b42158cde0efc2f58b8b0579027e1ae8bf280ef00d400c8017021a085403b8099064e027c14b8203194a0bcc06f82a9039e12a449486a10cd20982154c9731016086c38242978cd2233c0e788b704e31a84130cb8916d62d820e7c363009228e412b409f802e02640e7809f0d42098465284a904e10a3e49a893084e324a41b18a39147a1f0a130c4a912e508fe0f8880a813f19a42b589c5013d08c61ac81a1051d073e00b8099064e19a446782350b1208c434686930d421ff445b89d70f920d8c024832303b2032456081cf063108c62c48669013f1a3464387fa813312a44b84077842a00d400c823104c219a42c9868d0ff6201c3fe88050f46276c50d877313ae1e244a8823f04062edc1798345019209c4233815107be144c28a82970de62ff403b80170a321b64170861b146621ec0d083a5013e02641fd4271934a24d45cc8930847f19a42c9868d0ff6276c3d182f912a209c40a883df047e0a5e32782638da215ba11fc5150a260f7c23386690b261a343fd87a3092e286c03b88050f121ff43e489d7100e1dcc00b85190db20b8430d83df08ce19a4652823f05e6032414b887a847f164c0ec81f1047e254c3f480af04c6043a14bc4670192037c0e486f30fd226cc42e8a73147a06844738345051f0afc1d242718cd2164c34687fb0f46254450d80770ffa1f244038773134a24d44cf894b156a31ec46c89310a66) (ReplayFast.packedGroup 6 0x332c28e82d507be2cbc352811f006a1f6a023c01d0002046c192831b11660c4c1c580170176000400e851d0d2a0c6c08d8325116600f447b83130716332c1ef804704220c1c1858377020a34044fa8b46808f23dc1ef858f02762bf4144401d802e0134370807907a231b463d86910b0a129c023896f0a1e236c4b68615058217bc067827f0fc2076450d804917d60072023c001064a0c4c1c58017009a1b8403c83d118da31ec348858501260bcc19182f103b208ec00e834506de0c2c1bd8105008e26bc4d088e919c222ac33983bf08ce0572023c37b1732209441187ab0f5e2d8c023409380020c94189838b0236005c02686e100f22c3c1e88c6d18f61a442c280c9176a084411d82ef00920d1400e837b012626bc4d08c4319c207240ce8b0681270dec3508b990512208c1ef87af008d01e60008325002e0c4c1c5804d094e22f4370884d17f21a4408d809303aa07243ce89d900f20bcc17881d906da2ce4458407980020c9400b83130716013425388bd0dc221345fc86910236024c0ea81c90f3a27643d087730f2e286c22783af176a15e403c801d0d420dec56686d9013207641768af516720c84314809481330bbc536836f116222441608095833a0e92049c8bd0b0a232c2df83df013e0ddc049830b176a04141918b47003a27cc50c409386ee0844157828904521a840fc804900390136000832506260e2c1d7831b0236005c011803d00ca01344b789730a1e1a5419e809512da287417982ef035625a42338cf90126227204ac5870129024e1b080e301ea2cf2026c0010236005c011803d009a080c2dc832506260e2c17980a704220bbc1a280c900ca0264434895f136e26942c7861508ce0f7c04f8377012e1da43cb879f0ade024c1448c99024218fc34e83a50de60b2415c8b5c814f0cac053409f86120c1c082821101250266000832506260e2c10182f30192005c17781ab0236019433786950132268404f8c4281331a5410182ef068a06ac17985b9007a0ebc2c7861512c217742b185690a6219740168c01014e02f410883090ae20ddc3eb83da809b005c0008023064a0c4c1c58065009a0bcc17881d903f60d1404c89b7136623b42c78673058201aa04cc66f0d2a02644d78cb711ce163c06840998b360852026c001002e008c19283130716019402640898cde17ac1df86b710261e6c3e58bd8809b032408d832506260e2c587804d134a26dc59789b2809b03241928695067a01344cf809f0dd1013634a866f0bd60efc2cd86b7027e2adc51d4023864a11e44678695067a008c253804d02e60742026c8bd0cde23240a58d05077e085435b81d910260bcc3cd87cb01922f62011c32511960cf4337802312c2163c11e40238d2a052c2f988b10c9610a4448801d003706f41bd853a8003005c00c80010046006c04480b3066e005c23c804d095203a2026c01701a6030c18a804d06e20cdc0f3836312720db4475817d115a11e411689b1058217bc04c40cd8d422c443b4876f0ec2286c3d7834f0db618ec09e818508be115c57f40998b360efc16c8337062a079c1a2809908ce057c57a854d03b214c41798345019205d40e4821d03ae049c3cb404d802e034c0618315009a26c2001c59b0bd60efc0de84e506ba204c10a879b0f96153432a8537090a035406680030dde1bd41f5404d866e1a5406c83bf01ae026445682a9009903662cd81d903f608541ad88ea809b2624432895b009a0bdc47583450582326a061c01701a611e41158921121a244c41c83370ad60fa42d2868d0ffa278406c8371078e33c448580c3123a03a610185af0a7a329448740c38b4a1a343fd8a1b0d421b640b0834b100a1e243fe87c913ae201c3b98761077e06d406186290c4e0e941fb817f03420f8a061c54d17b2195c32a80c30665036634a818f037a234c0e388968113005c00c8001004612ac00d40778d2a1b64588881f073e2f4202bca390215006e23c882910f221fc43a877700360c54446803d18da21f43708173111e0744442866f0d2a0c344448c9b077e17ac2cd82c101b22aa4438886d10260dac5f04023800200640118057011203a403b80b281d3247c18a89b481b3119c14b40d7852e119c04c4077802e01dc069c4a9016b244418a897080ef1854117858f00ee080c0698371039e02d418a895b10ca26240be81e7127222b41a2836d0d422e6416c88eb104e208c16087730eca1ebc31a83a504622aec19985e30bea065c12781e281a7163c337869502e22e242f9881f1042278450581bd0d1a22b402688ea80ef163c03b8371016a0c544d881e706da23ac16085ef091a0d8c0ef40b588f2248411583c704e2242a04cc389134502260b6805680ef1a545c4881f13c219bc0f581bd031e074a023c615133e19cc06783a1008d015e01180010032005c43a877711160c54446803d10fa163c44283df012e1f1c02b86950d42223c43b86e118be01241e8887103b2061a02bcb890512209417f80358f562d1a011c001003605b419b401b928621d2000c019002e00d4011807700020c7402b809907d2088418e88f3106e20d4334868b02ee0f942338c131206118c1df868d0ff61ff44eb87c90392006c32786a10a9a03a42f7830b011223440898b77053a1fda00dca1b045e1b6430780430a621c1c2a68553016a17bc0e1801b0005)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc3408a42808f000c04f84ab093e2662001c003013e220c446888b061a1a54359849d110e1b942508a2b10fa04ac44440038216000c04f8107008e0bcc10481010362129447040478216040416282e5008d042e001856b045e027c083810b05e607e41058ba10226056c252882c8217027c001810706ba19fc2b58695045e339c080810b12720dec30a82c516222c840a984a51329042e2b5822f19ce18541628b2111ce0d7c17841078cfe002407984ab1331000e04f8883000621b4584836b10e2040615d859101b9000e186867f0ad61a5435980030b22185416280dd10e2082421482f310ee03ec073837b1732006c4048827103e208c2a08b7b0eca27843c982110ae2190432b81590d71037630a867f0d2a00742f986410c6a2c443f0837711e90316077820b05e502ae100823e807700ec01c8572813f00cc1948034813b0c4c490406983f62caa01ac0350dfe000201ac03517ae000202bc36f15121fb201ac03500021a04034404f86ee0dec1a04035864a00ce00086790d0219fc01a8033013e2f5c04e883d0dfe0e6402782c100ae23a415888b0813b20f416280ab009f24e42558ab51102267404e804e81570e6437f409d869613640d283e68067000433c868100662f5c37f80698afa329c4624033813e00d400086790d0219fc30b86490c8e193431e82c5018a24e405589090d2e241447c88350066040448185eb0b3a01a42018b211626203440c88130c2618643b087730f960ccc55d83a503b605ec12a809d0e8d02ae1628bd70afa040405584ad19b102ae08086490c8e02ac4d280dd0806267a080c3f51455031641e8bd713c6220416280ab81560d141ae8359018a23b2055c9a50c8e06f440c8773074a069425587ea813f19c4000406580ca02aa01ac0010cf2185c1bb837b127200d404f86ff014a20f204fc88d038a21ca01ac00106ee1a0433f80350dfe0c1c04f88c4806b000433c8681006a16a4338804f934612b44b44035800219e41bd83950da60e6c1bb86830c2e18f423c80350dfe19e4340867f0c2e18f41848307134a268c47f89a10226088c629801d1642212c2ee88e3133e081c5ce40359272223c43a8873003a013c01a408d86960d64046810710ed02e62d780b881ff088432e804280af0db402b8a6c81eb07cc0d540e98cde2b52071c19313d1036633f828881af161c13f40a38d02028a04bc67f012d009e342847a800b00142bb400f801e009a06ac325071501ce29e807281a7039448a40d18d0a2942046c1550119030e2a08606805310f401440b98a7a1f32059cc7b10e5029655a86ab06c633cc178833f14722d9c02480ef039a108c0a78115061102860278872813f08844d0409986ba241c475893904ee0b4204ac35d06b60d1418682f1154228e417780ef02de224a049c61516420b1400b40898dc20f4203cc5b90406029c179407786ae0df41cb82e511dd005e2c386150bd61a545548a25014a1bdc40682c90572111c4ed8a1b162a1b6401c81bf06fa005a035c741042d01a62f58c510d6d019e5c48a150d4901361888874808f239c454836b05de0bc410381f519ed00d60508872804b2fc45008c04803b0d6c08040178382085a001c88f111604444444001803a0004194802512e20c94466831b120e0c4c490800318f623ac4c4886512b6046c23c82c1006a26d411085b504f60c1c1858857002e0f744d18377020a0c8c17882f308ce24e41c8836f03b2080c5a386a1052222b44d8822d0f5a1e942f782db00d100d61948325119a0c6c4838c7b11d60b04359811b006a0b044d8822d0bde161c13f843101710096000801d00060ca419288cd0636241c63d88eb0d660b0401282f105e60d14229836f03b2080c45689b1033a279459c402586520c94466831b120e0c4c490811b08f2009400b403584060e4c177836f115a067400d402586520c94466831b120e0c4c4908c7b11d60b04359811b043608845b689b5115a067400d82750726076410189b1045a01aa00dc37b06960a1200bc3070616215c05e85c90fda01241b7839101fe0a9401082408007000408d801d06a60c4c19489210636241c19288cd002e14640018971004a080c2dd82f3003626d41108bb480370ca418d8907064a233410182f301920bbc19e86950cde2624432801b0d6e203440c881314361cdc3cd8beb17122f8c170893907020e7462f836111d622b4272816502ce2d5425d806702d5006e34a85dd0be601d44758b6d0852006a012c01d00020ca4001897102360d4c337831312420c6c4838325119a26c46908025136a08842da830b04f6268c5da810507ba2d1c3d289e119d22aa44758345068d00962c381eb072a2582001c00106260ca400e89210636241c19288cd02360fa401a89b504420c2c0018025040602f4179400380020c4c194801d124200d44da831b120e0c944668221060e0ddc08d83530d2a19bc4c4886512b626c469080d90b3601dc30c8003115a011c17b834506d60224475812507d5011e456859b01922db404488df06b609da01ac001023600741a986950cde0ca418d8907064a23342c7803504060cf417789610be623ac214836b003724e400d88ac806b163c000811b003a0d4c34a866f065226c469081eb072a08ca00ec001064a0c6c08d8017003a22cc01e88f7008e0f243708c6d07a2) (ReplayFast.packedGroup 6 0x265c04b89390d42019a04bc6ab06c6012419186cb164a1b2430e84ed017e004c2e9834280cb013c0018065064a02c446381a9012d02c64628681000212744614097918a231c28688bd07ca340c3ab85ad0a7a15ec3dc8a1b020501960118003012e24e450880b1064a0192058c49d0221029e450800112cd025e41586ab06c6025c08d80bb01330bbc17883af176a072c431409780c2046c05d83630d560bbc17883af176a00ac0e58c01041a060c37084b0809f008c027800280d7050c472404f82360c6c05d804f041e240424e8061821e000465540238006008c04e8023137201ac0308093869a0262030c0230006028c035802312e2024c03089a307ca304c4da809f13320f7c001811b04060bcc07d80e701f22004456821b033a029c2c280970ed20e9416080b111d502661ab809880c30dec49c8377012601ac011800302360c6c04f89071332080c21482f301f6039c400821b0a82291c0eb811904be021403082cf048102661ad809881870b441af80fb01ce2d9440080c301ee2dba035c023000601ac08d84b2815f080407d82f280d7008c5eb8023137226c4001811b00d624e41bd834d0126027c4cc831312420c6c48380b111d617e467488130f9603541ba84f701f2219c23a8491077219b417981d90aaa195c10083d9085608bc12680af10321d344068a1b0ec2268c4c4886512b6036c0ce8199034e0e8c59d82730a261a8a06dc023012626c40358939013e2664001831b120e0c4c49089b906f619b434a811b01620fac47540d593fa1fb2058c1fb05e603ec0738b0f100101ae0118003013a008c4d880930006008c03580a38636241a035c0a305f208bc01189b90cda1a544b8898912b6000c08d89a317ae0f9462f88eb0bf233a4406881313b6286c3e58b3b0db2144c307806b136a08845da85b10b0101ae299858b05c20344626861b0a9a07741de806a8147008c4dc897113460ddc58089b50b1614cc33f83df18be23ac674880d13b6041c06d4093804601de09388cc808b0d844f54023804601dc049804480ef008c04f849d1335011601186110005008e02280d50886008a026c5b904060bcc24780fb01ce0edc2b2402381aa008c0228003009a24e419288bd00cb231c46281a90a1a02c2026c0bb06360f9402685ad0a7a15ec307832f00ca049408f40658752213434a850d15d6283c134404d80ca0554097898f00990196032811f064a213405188c680cb15f403b80dd02aa01340d4812f106a23cc47b88b311fe241402585970a1a0f7c635813b0272186c22a8064824b0554192882b05422c2206ec0dd023f0c9444840dd86ee15f4192884d061222f446388cb0a1a0f7c08286fd04d1035624e802281770c4c06a402380460114221811e809b2404453836115120bbc64a82a280470114001804d12720dec18d811b0045013618d811b01ba008e01180cb0d2a02ec2be800112ce23f44c88997009a01e206ec37d01ba027c48b40dd8236008c05d857d0002259c47e899718be163c4708c9301b9033e04f88c280470c9441580231185024e4d289ad12e61b946368d0e808b000c18d804480ef1a545f8897d104a06a421a406588ba31da022c045000632f40228127119e26944b98077135a01946874077808a242409388cf134a25cc4d98003023602ec2cd89b707be185458589db0fae1f8441080cf17d623b462f8938808b0114001874f0126049c464849d00ca0a2a022c09300060114093811b067a32ec08d833d06ba0d6c03b820f024901de19e88b311fe23dc34a80bb120a01dc033413b8a1213343d341398a461b141fd4045808a049c00180cb062622d2097c361161101160938045117a005c653896e808b049c33680930006005c24e812f008a19b42f586e5155231b440b88c7118a1f040d489ba808b24144d088ab13522c241b0836b12720114474412f825e329c463812b118904be4d089a902571a545114127864a000a092c901114e1e44584409380060c6c08f80930cfe1a0c04f899700ca245a049c093023d048604f89968127000c00088fd12ce26542cd86bb0002266c336822f00ca0cf40498996823f000c088c09f064a230a087c09f117504361bb8b01002e26d2001c0b7111a000c48386170012127c05b810b813e2662083c6d50add02de00180d9016d03de357801480d701ac3c740e5813e23f206cc4ab107a002205bc00319a221bc43986170002220c0858776808f039407b8808801b0d341ad887705a221c2001c09f00060034023899912421a0c0864047801a129404f800d0006245c3418046801b000c04f8883001a2232026c21107be163c06c400d809a21bc43a837d093a1284443888510fa1434006888f043221b40d280b7016221da05bc0490646039c113400d893a221c442830d1a2e028c40f886d13c203e4178836b10e2297405b4003813e043c0018999093e2f5c0064003813e043c00184a511860ac40838996821f000c04f8883111a21bc085c4a110fa12746538139110d005e336867f002d02de54f88888007027c11780030216266424f8bd7016d043624f80088217000c117809f095602dc25288ba820f19fc023c4ab0011000e04f800311062234447804711160b1424e8887110a113c0808b1f05e1040607d80e71011011e24e888709422214270887c8007000c117809f008e)) (q (ReplayFast.packedGroup 6 0x112c226802506c624ac1bd80c10db90096012818705de23e2012c003004606dc4b1859f0cce19e40ec818711f2112c2268447064e22fc0fd88dd0bde315c16b86328047104c03d8081081e104403f885d036e258c0c388f90186008c2d280b9004a1a8449583270652073c43f40b9858a0b0445f80b911b906ee05188f8836f000c04f81b712e906e655a889e836f128c0dac32910fd05460ce86ca823b19fc0a84039807204720d8c6850a09029e34080a6835f13c426341ad8a3206e2004c52d001106ae2958008835313e400441a78a4e00220d0c49f0011067627a8008833312740044195893600220c3c03d063a26220c2c1ff0175060e225844d088e1a5462b417f8f46276c249865502fd060604f897482ff1124226856e82fb0b341658090816f1a2c05b40098012221c01e830082f716ec56f4009807a26ac33c800882f3273c03041438222052c23981428233046433140db88ca124203cc0db00f1057e06d815e82ef036c23a415581b605520bac0db10c505ce06d83cc82e3036c1d8416f81b610920b6c0db083105ae06d83728123036c04840d782ce20240618009093e035a0b3c3290005059627087f4818719e400140118ad60042022c56b008902ee05d80c2817f02fc06140ff81fe030a0afc25b0185057658080c282b7304c06140b98172030a039c0730185056618f80c282ab1684061415391be030a0a7ca090185052e24580c282931d8c06141478e22030a021c0430185050e0fb80c2827f0914061413b98da030a09cc3b30185049e56d80c2824b08940614121843a030a08fc223018504662a280c282230884061410f8b5e030a086c5830185042e2c080c2820f15ec06141038ad6187a07dc56b0c4503de29e80c281bb15ac2e040db80061a2c4de83af1075035e04f882c809b086c02640d58d32133435a40cd81f60bda065c0df16a5030e09080c31352032c24f888a819700f419489b4818700f44da85190cf20024194888a8023004463f40bf80be16d412340bb8a7a2b9a058c66b0cce240a02dc05b10e1029e2868498812f28f404b40a593fa089a051c31d000502760238490813313bc3da403d8d1600f204bc10105e1024e33385ef01ad022626f802e801f086c0074079841607e41da40778bca17a4473407186520c9c437406b836e0022033c3ab075a125a032c5eb132901360f98242808b175c1568624801b223c394800d06ba0d6c1a6886d10e20a5443b40178006027c441801711460064461804509f60dbc0f74045813e006446180171146220c4cd80450b7a0d6c47e81c711c1011604f804d1329005e04f8883002e006402289951186000c18a831d122e23f463d8ca511c207bc1b1892f0d4201944cb80030b120522032c71111be044c4164045932a266c1ae804480c3199c02bc59f0d1901364cd8045800619e4020c69515a100661938002802f000c1bb837b06fa005c04f8883125e245c05284fa8003000c33c80011105005e001837d06ee19e41938019072a230c4ca891713362c0400b400380ae000c026803d008a22b402b8041000600d41b7804c808b000c02b804d007a26ac01a803d008a23ac1b68040808b00f44d18035008a000c0ce8359008200d401e8cb306c60e945e78938808b0b1416088cd18f623aa01bc6ab06c61b3201ac00300ae01340278035007a26e40018057135606a434a89a317ae143401b8b85064a137c46688ad040603e41794037809e008c01a83cb007a0ddc1bd8939018623ac01b88ad01f201141b0815b08e60e0c2484037807a015c4d589a30a1a00d44dc8093000606a426f89e700e21eea01ac003007a015c4d8804d007a000c04e803d00c226e43368065007a23ac027800300ae26ac4dc8695064a00d401b88cd06d624e40fd88ad161a0bcc40680fb01ce286c40088df07a9019601e806111d6013c001837b12720d7c01a4061807a26e4336800300ae26ac0d4869507d600f400189b9064a23341ad810c806f0d7c4fe803705dd015e027849b0045013e085803d8046000c08d803d009d005e00b8996809f008c00184a102210126024889506ca2342024c36106be224a020c003013e266401ac32501aa2332011c0491272008c01a83e50082000c1898325063624844668907182631ec02b89b511d622b40ce82c1003501260208bd70082008c001832506360004466890713320d8c06a40358082000c0518049006a24e4027804101aa01041bd89710d4226c44d18067136a166c011804f17ae21944ad800302360d141b6836f11d622b416085ef033a0c4c1d280cd12421dac322865704421f242a78bb5046d00d6011804f00820d8c01a80d51331013e02080768093042c020c04100060124026c11b0636083c6564049893a0122020c0650092000c08d804f00f201040658b0f0099013e011806500921274027800300c224e4035896912d62ee40d488270ee631ec46d834902f101ae24e80cb07ca31ec03585b304f501ae350828b00d6166c1a485ef0582051c31889a880c3046c35583630132032a024c04900c2000a024c0650046000c04b808907a2080c0248939013e264c053899700e62e7449f86c3005a0bda053c0b1114606a400d8c7b1925025e04b80a681630dbc4298a89147a20b2053c003023612c204bc065009e008c3708c6d014e15f40008991132a) (ReplayFast.packedGroup 6 0x2ddc00787f680630c2400280d302221a1410f80e500d6000c00280d302221a1410d821f0fee036402980f1071e00c409a40d381a6293419d87f680d703844ea819101220e44035837881b3001428688f11772009c25180fc81a7014c1bb8005107a0364072890701e204d40b5818d00d609041248091040a16141c680b101de23c2039c0e113a901063338b610ffe0bf2002c0031316001445280c3000601cc0758ab5133e269408b8040800b000c061811b014623fc0398017133e03cc4e4866705e60d1425181a103b207ec2068969034a238c08989d50b3e00140a381370d1a24c43fd88070ffa1a841bd87610ee61f2419a83a504da2b02039ca9f01e60472002c1a1000a2294001832f094625a405188ff028e03cc14789a5022e1a5403940059516034c076856d000a024409187f4823b027c4c8410b8d420dec605410981fa163433d811b02120c7447b803512da005c33389690266068434683790ff62f34494410981fa046c08480170cf603f408980e113aa04d40c581a1063a23dc4fe816900d606b2084c035153503f604f896701fa1f0c0788c91153503f604f8967063a23dc07981f105e503be0d0805b8d1a2dac5cf404790ee21b402d8046814f1fec3d180a6817f22dc448812f118502b607b8562811704440a58015021e050c42b8473054e05f409c827c80e7199433f8593011101762fc805c809b080c1e580f70ac900c60358090805b199c2cf80890341008627d802119262384018899b06b617cc0018665005a16341094031800601340018021027601cc52d820314c600c41b18a9f018a20b410d870516e6021c20e83d70159021e58182670482021c04582ab02521142016c02d00e70064461402d827602fc07b8203021e01cc487802d153d02fe09d80030032230c10180f7017e043c2b280bb01de091c200810b0ba233f409340ef9106044418b89168063325451c8031105902fe07b820302f602fc531812110590196286811c809f07a41e18552809b0ca4441402190a2251c0a2892f0042177401e899900ca266c1b686cf0d921a9c35484c90016210c4ca86790a0606a433388a3009e177c0268883033e1a343fd880514361f041c38161196a0962032c065007a26644e6803e80cb00f44cc80fd00420194104832706520bcc461888301de037c2ed882c81fb059448b40218006008408488a280430514497802113361a6c33283510d6e204c505880d14360c5448b801911862fac0fd811110ae05f4093814f1329013e2d385990b1a230c4ca81fb01750086010836d0d92002c4ca859906da008436486cf0d4e1aa442181a90a06228c220800b132a13240a2892f10a2251c02688830cce19e40cf868d0ff61ff4402880314361f243e087af070e05842928c69157e03f45ef82b516b100860108003133631ec461804f182905c6333854f0a62198a027c99b009b0db43174021828a24bc09d804f1332059448b8171007e082454f89cd0502092c0268021105a0ca406f888282e3199434d834d0d6e203450d832711862fac087416584ba013e345804e829f2cd44c84145885204ee0018329002d04261938329063a230c44181c711f9004e33e80608017004c005800301460c9c067c0e50406033a011c02318ed03f6011838481cf008c51940db804613a205ec0230dd5027601187748107008c3ca408180461c4a03dc023010500ae0118766802b04440a740138006004c005809f09f5004e17983270cba004c3018567005a002c177809f11860ca418a8883122e037c07a817080271aa435380b880171aa4353865d079e036c03d86a70d520f3c32f800b002613f424880150e5a000a00ac1f901ce05b2009c6a70d520f3c0058013002a035a005c6a90d4e197c015800b09fa124203dc6a70d520f3c32e854b010201ec2dd809d143a036a04ec08100f616ec2dc8a6a80f7020435386a9079e197c32e85610aca2b2430186c1028a080c00987c300f6128c0ca8c410139020635386a9079e197404085610aca2b2430181450179020635386a9079e197404080db8ace030630180b98026005400580d68103043c2dc86a70d5208140f9823b040602e404084fd017b004c06b40b98d4e02e40ce8c41013102e635386a9079e197c2488003063a1fdc43980bd06160c3a040c6a70d520f3c32f8491034203840b2407b8d4e1aa41e7865f0c061b040098015001612443e184a301f9012e1018a30806b080c531402581ee080c08785628047060401a8679004a2604011898d0bd616640c140258376012c0128023131a112c2268449088e1a5450984c909be227c4bc80f901b60e9a025c0250796258c1dc8023131a112c2268449088e1a5438f8a13104a137c3c4889f07ee03e42d58a9f117d00960118025183600d2012c023131a112c224844712f201ec04081991312199433e81a1032a1a3443f896307ca1fec40287a3004a1e2424c83fb0212012c489815b117d02064c08081004626342f5807b12f219f40c1407b80f61634040c199131101ee0ca89630b52169445f813b131100d601a80238006008c2c6807b12f2008c05188f9004a1ee41948bff10fe06940dc407b92f2000c01186850896112403d89750cd2119c173849280ff1fec5b0407b834206d2012c685089611240bf4023804606dc4b180030b3e199c33c818711f2))) (q (q (ReplayFast.packedGroup 6 0x28c439837b0d261ff43e4819d002a0044193886f04c20c542f7887500520bcc0a98100802b0054001400980062a1c00080091112000c00f863f004a17742fe86050c06004405c82c108e2065443e85a502961acc246837b0045009600f86450c7e00040ce80091112000c061882910f2012c01b834506da0dbc43b801110da0dec1608327004a21bc413882304061dcc3b287af01760e941188333066218542c68197027a094c1278639162210bc073401f80021acc00180c3032a0f9443e85a50d1a1fec50d801f17d6008e0118876803f0004004888900061a2c53880f702b6198c01f84710bfa0302004c02b003e0022011c363004500a60ec81f1044e0d5408084731791008e16f80030d16000403880a500a1007e2f780c30006199c2cc868d0ffa1f240008315063a01c443a887300be04640b88101046d0026001801100120db454340098022030c00186670b321a3440187af0ff6286c3b08001033a20a443c804b0262177430080b9096a002443b86a106f6058436d86d90a0e184c40e8137021621cc0ca888510fa008c31d82c518f621ba004c0010022012c300819d026202e42ee8151005600240ca887c80130fa425a80110186000c33385990d1a200c3d787fb143600044148879034e002444281ab103a053400f864f0a6a00a431a863b0c32008a014c00108e2152c15a82c5006621bc565804f005207f420388490121008e061845708be2d7401186da803f000440e8137035e21b425a80110186000c33385990d1a200c3d787fd0f92201c39b86b308f220a443c854f0a9a007c1dc83bd15960324019863517b618ec30c809d010602f422f80810e1e1ec40cb806f09ce058a019c00300020b14437813f02022a1a015c0030cce000406185890d1a1fec4ed8195110a1a9443e401d81ea040200ac31d016601c2006c0010006030c4478695001a222418e887315a20d6c1a6835d0022011c0348876801b000c44786650d2a030c00a800d0c1e00ac2c6804501f6040c130801d01120a9c2e8837b002221b443b81ff06ca0a1a015c0150006043c18e8315006621cc43a85d504060444054401b8036002c01580338002000c18a808b10e900ae00586b30036005400080030d1612fc08185fd0d8e1e2c264850110fa21b422d81a50a4a1ee418e8a1b10e62fac1018392803701c400140158006030c41488790036223c00686950cca00543fd87fd100600ec50d89e10f5e1f7c554818f0bba00440c286150b1a09845f183810a3600ac31c4015800619945b080148037000c34584bf0002006c01980490131006e001801b10da0dbc543401b80062a1c0d2800306da0d8c00888770582006c00ac01514e1014e00180c30cce2ccc001831d10e60d8c43b837b06da00440d2834502ad009606180030db21854193802510dd013e0ca819d1695012e0ce86cc801f00f4483832910e600f448383150e5a003c477403b900a1f043fe89e10ff6286c2668cb501a900e61178a3d13fa09e406687f0805b14cc33d86670b3e00b401c804e805b14cc33d86670b3e00b42a980398f92297a016c3df0a6619ec2cf81e103ba00e401687a90f0e0c54194804a8073199c4ed807e805b0f7c33d86670b3e00b404d8789100a1a32016c0d10b3e14cc0ee81e1062a0f7c33d856f053600ec01680390e860eb4033807b031206c2027c6670b3e013a028c39310e500e633d83df0ade0a6c01d802d00721d0c237807b092e0624282404b805a0fe43858742807f1984239847100f2158c2b383cf07960f4c0b783e501ba047c01f8b7280931a9c5d240118006004418a88d2807f175c086403380161b2a008c003063a0042016c56f0ae60a6c10b40118006014c00888ed00aa236c04f800311c2234407982f3005a012c019402f82560682016c6950006238446880f311c619f417981d902360254178866511ae152c2cf8061005e1fec3fe8a1b0f9227840288077005a012446a837b17722cec28980da805b000c08d809511c619f434a802c8023015446d809f11c2000c008800b0d56239c46a86790cce167c1bd803f065221c407780048023234404f88e100060044019805f88e605cc17980f3161e05d2008c8d1013e238402a88db0006198c0b3887101e600fc178805f000a2a7c00880650341017e01f815f00b3044419d40558006027c47084a300a70ca4438403f800600ce19388b08063300c45740118cce19d41b688e6800f000c08a8309000e03cc04f803e800f0634003811502360bcc071813500aa128c04f801703f220b2003c115010a046c00380df006204d40318409080a102c2518309002206440638661020e005c40885608063021417a400f801e046c01981a111f9003e072800f09460f9462a815a801f001401e890700620454082890300a6024402c805f001e04441248159166a0f74053405f800a143401e8907016219f401881050b0a1a343fd87a3143612543288aeb0db60ddc02f4053800a1434481803d120e02c433e8031022a044c08280530b0a1a343fd87a3143612545dc865111e22bac1c6805f8c2a0572029c00500d6017c02983e511ee1fdc032814880d7087c123824903b20ad40be82a511a2024c0ae400f920600f448380b1000a19f407280310b121a343fd880313b61ebc25188f701a2084400782fd11a1003e08a811300b2) (ReplayFast.packedGroup 5 0x1a2c3718020801300644618009125e266c001831d065223f400b8363176d0026001868b003612fc001899b02ce0c9c00b80030d160cbc00d800911860c7418a88fd019e245c01a80c503de004454f80d70d86150460e80750436075c2dd8029083a0f5a00dc0211331002e07c801c800f1a2c0a080710016007455a88cf000e2324462867d013e230c05f84a3069a00940bc88bc800f1a2c0a0800b00e20cdc00e80eb05e6001c18e88c5019e03ac019811313c62ad446786650946068445e80650676049403e400b8d160cdc0a080710652002c31e863f0c8a19943348667119e230c46481cf011a03cc0d088b7006623140898073026e14345f6837b0061002e3458337028201c4462809f118603cc25181a1117a006c464803308e6002c09588ce8017002c032814a80371a2c0a0809f118601c407981a1094622f44e488c50cfa015c2cf87fd13c2006c4678323116e0dec02d401b89be008c45b8037003500ce12b82f280632dd4413402386a2295a00ec023115200c401e88ad006600742c488030f5e079201bc35b00b900ce01e88ad004622a4333801d0b1219ec34640318062027c451803d115a0ca4193886d11220056079801505e500c601e89f08047008c44a809f114600f44568329064e21b40478890804700f40d1401d807a22b4548803d115a0074036401f81e6059c080401d813e228c01e88ad003a005417980f3065221b200ec01f0d66007200fc01f115200ec01e88ad013e228c01c88af00620d8c2f782c1062a225c0ae811100461f9419486350002183c079833b02aa010a011c1470326027c451803d115a1f2c0198391056603fa00fc03d115a027c451801f115e002c0458a9c803f080c04f88a3021e02b401c803d115a1acc00e801f024e0c540888896803b027c4518039003a008c01b88968077027c451803d115a16142cc85a51152013444e4023807a22b404f88a300720d8c4578665004617cc0ae8339031e022c40988a90f9616640194037807a066a019c05f023205c40ba82368057027c4ca402984d6021a008cc7b0021009614180108047317c008401f8502004200ec26b06e9006e1af8010802b07ec008400d86da0042000c00300e200340518873012e0002006c0a310e60034447800906de21b4029801b1111003600186b30012003403840098002000c004888f0d2a199400a8011063a01c418a887310ea07ec00e8c5f05e60dec080826102a5007600888730142273200ac009111e0d6c00186950002030c18e8071062a21cc43a801515a2222200ac203153e0074177400980121aac43b80c30006002c44486670002065443e859f0d1a)) (q (ReplayFast.packedGroup 4 0x3cc003800b00660012005c035000b005c00580050002005401040018002000a002c0030002002c00281a1002d002e0038002800b000c002800186520002002c00d0006002c01085ef0cf2004c34a80e90012007c00585ef001a000c33c80130d2a03a40048021068a006433c800b068a29744098a0b00c2203450d80110946003c4948bb90009004e2cc800a801f0c54488400b8042000c015800b001a199418a80070046247401780048017000c011800b003600ac00784a500262472007c2f3194a07c43f4833b0472003c065401b846a046c05b4013862a26c2005c00b0055003e096801d05e90036001800f002e000c01283290002128c00b8003000e007c00d8363001a009c0ce81a509920ca400080f3002602bc179800503e2143406b852102261ee40a38a1b021201044ee40278006001c00b8329000203cc0bb84910772068400980af05e600141ec81f10a1a05b40898147021200b401389dc8027000c18a868b016a242c48c891d0ef6004a00fca3d13fa007c67780d6804b000c00380030cea005c34583530586009407982f3000a06844b980ab00ca0162012c68b09460d4a011c329111100860078002803b06cc00e401b86de007200cc6650111001e1938006802f027c004400f863a003a008c3610039002600480030d66) (ReplayFast.packedGroup 0 0x9f0012000c19380010042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h63 h89 h107 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,Z904,Z1848,Z2788⟩,⟨⟨(R u7 Z316 7),Z3950,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1117,(R Z2140 u44 44),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z490,Z4027,Z490,Z490⟩,Z1367,Z2374,Z3337⟩,⟨⟨(R u7 Z714 7),Z4120,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u63 (R u32 Z1563 32) 63),(R Z2645 u123 123),Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,Z952,(R u101 Z1896 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u71 Z362 71),Z3970,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),(R u108 Z2263 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u28 Z552 28),Z4047,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u28 Z1409 28),(R (R Z2458 u44 44) u64 64),Z3424⟩,⟨⟨(R u32 Z772 32),(R Z4142 u107 107),(R u32 Z772 32),(R u32 Z772 32)⟩,(R u32 (R u28 Z1618 28) 32),Z2662,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3912,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1017 u92 92),(R u101 Z1940 101),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z422 65),Z3989,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2307 101),Z3192⟩,⟨⟨(R Z625 u5 5),Z4082,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1496 u89 89),(R u121 Z2523 121),Z3501⟩,⟨(R u1 Z817 1),Z1727,(R Z2698 u120 120),Z3762⟩⟩,⟨⟨⟨Z189,Z3929,Z189,Z189⟩,Z1064,(R u56 Z2031 56),(R u121 Z2942 121)⟩,⟨⟨Z470,Z4008,Z470,Z470⟩,(R u28 Z1289 28),Z2346,Z3302⟩,⟨⟨Z670,Z4100,Z670,Z670⟩,Z1532,(R Z2588 u122 122),Z3589⟩,⟨Z877,Z1788,(R u56 Z2755 56),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,(R u108 Z1859 108),Z2799⟩,⟨⟨(R u71 Z322 71),Z3954,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1125,(R u108 Z2145 108),(R u57 Z3015 57)⟩,⟨⟨Z503,Z4032,Z503,Z503⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2383,Z3353⟩,⟨⟨(R u7 Z723 7),Z4126,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u63 Z1571 63),Z2649,Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,Z966,(R u101 (R Z1904 u69 69) 101),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z368 71),Z3974,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1167 71),(R u108 Z2267 108),(R u121 Z3137 121)⟩,⟨⟨Z574,Z4053,Z574,Z574⟩,(R u32 (R u28 Z1413 28) 32),(R u108 Z2473 108),Z3433⟩,⟨⟨(R u32 Z777 32),Z4148,(R u32 Z777 32),(R u32 Z777 32)⟩,(R u37 (R u1 Z1666 1) 37),(R u56 Z2666 56),Z3721⟩⟩,⟨⟨⟨Z160,Z3916,Z160,Z160⟩,(R Z1021 u92 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z440,Z3993,Z440,Z440⟩,(R u56 (R u32 Z1202 32) 56),Z2329,(R Z3206 u122 122)⟩,⟨⟨Z635,Z4086,Z635,Z635⟩,(R u32 Z1502 32),Z2537,Z3528⟩,⟨(R u1 Z830 1),Z1750,(R u37 Z2710 37),Z3776⟩⟩,⟨⟨⟨Z264,Z3935,Z264,Z264⟩,(R Z1075 u69 69),(R u57 Z2070 57),(R u57 Z2949 57)⟩,⟨⟨Z477,Z4012,Z477,Z477⟩,(R u28 Z1302 28),Z2351,Z3317⟩,⟨⟨Z681,(R Z4106 u107 107),Z681,Z681⟩,Z1536,(R Z2593 u122 122),Z3614⟩,⟨Z883,Z1818,Z2762,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u37 Z1879 37),(R u56 Z2807 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3960,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1129,(R Z2168 u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z520,Z4038,Z520,Z520⟩,(R u32 (R u28 Z1399 28) 32),(R u63 Z2392 63),Z3382⟩,⟨⟨(R u71 Z745 71),(R Z4132 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1603 u96 96) u127 127),(R u56 Z2654 56),Z3666⟩⟩,⟨⟨⟨Z87,Z3900,Z87,Z87⟩,(R u28 Z978 28),(R u37 Z1909 37),(R u56 Z2878 56)⟩,⟨⟨(R u1 Z389 1),Z3980,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1174 71),(R u108 (R Z2271 u107 107) 108),(R Z3155 u127 127)⟩,⟨⟨(R u108 Z587 108),(R Z4057 u107 107),(R u108 Z587 108),(R u108 Z587 108)⟩,Z1469,Z2488,Z3446⟩,⟨⟨Z791,Z4155,Z791,Z791⟩,(R u101 (R u65 Z1692 65) 101),Z2681,Z3742⟩⟩,⟨⟨⟨Z179,Z3921,Z179,Z179⟩,Z1030,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z453,Z3999,Z453,Z453⟩,(R (R Z1233 u96 96) u120 120),Z2335,(R u63 Z3225 63)⟩,⟨⟨(R Z649 u69 69),Z4090,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1510,Z2564,Z3563⟩,⟨(R u65 Z849 65),Z1756,(R u101 Z2729 101),Z3783⟩⟩,⟨⟨⟨Z284,Z3941,Z284,Z284⟩,Z1089,(R u121 Z2096 121),(R u57 Z2953 57)⟩,⟨⟨Z481,Z4018,Z481,Z481⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2362,Z3322⟩,⟨⟨Z701,Z4111,Z701,Z701⟩,Z1546,Z2616,Z3618⟩,⟨Z892,Z1824,(R u56 Z2767 56),Z3835⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,Z940,(R u101 Z1890 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u7 Z340 7),Z3964,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1145 7),(R Z2195 u44 44),(R u57 Z3111 57)⟩,⟨⟨(R Z541 u107 107),(R Z4042 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,(R u32 (R u28 Z1405 28) 32),Z2435,Z3388⟩,⟨⟨(R u32 Z764 32),Z4137,(R u32 Z764 32),(R u32 Z764 32)⟩,(R u32 Z1609 32),(R u56 Z2658 56),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z999,(R u37 Z1915 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u1 Z404 1),Z3985,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u56 (R u32 Z1191 32) 56),(R u37 Z2281 37),(R Z3181 u64 64)⟩,⟨⟨Z602,Z4062,Z602,Z602⟩,Z1477,(R u57 Z2499 57),Z3470⟩,⟨⟨(R Z808 u96 96),Z4165,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1712,Z2688,Z3758⟩⟩,⟨⟨⟨Z184,Z3925,Z184,Z184⟩,Z1051,(R u56 Z2025 56),(R u57 Z2928 57)⟩,⟨⟨Z460,Z4004,Z460,Z460⟩,(R u57 Z1248 57),Z2342,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z656,Z4094,Z656,Z656⟩,(R u32 Z1514 32),Z2571,Z3579⟩,⟨Z864,Z1761,(R u101 Z2745 101),Z3789⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3946,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1109,Z2117,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z485,Z4023,Z485,Z485⟩,Z1341,Z2369,Z3328⟩,⟨⟨Z705,(R Z4116 u107 107),Z705,Z705⟩,(R u32 Z1554 32),Z2624,Z3635⟩,⟨Z899,(R Z1842 u44 44),Z2771,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z905,Z1850,Z2796⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3951,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1121,(R Z2141 u44 44),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z491,Z4028,Z491,Z491⟩,Z1384,Z2375,Z3339⟩,⟨⟨(R u7 Z716 7),Z4121,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u63 Z1566 63),(R Z2646 u123 123),Z3653⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,Z958,(R u101 Z1898 101),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u71 Z363 71),Z3971,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1161 71),(R u108 Z2264 108),(R u57 Z3123 57)⟩,⟨⟨(R u28 Z554 28),Z4048,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u28 Z1410 28),(R (R Z2460 u44 44) u64 64),Z3425⟩,⟨⟨Z773,(R Z4144 u107 107),Z773,Z773⟩,(R u32 (R u28 Z1623 28) 32),Z2663,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3913,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1018 u92 92),(R u101 Z1941 101),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z424 65),Z3990,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 Z1199 32),(R u101 Z2310 101),Z3199⟩,⟨⟨Z626,Z4083,Z626,Z626⟩,(R Z1498 u89 89),(R u121 Z2525 121),Z3505⟩,⟨(R u1 Z819 1),Z1728,(R Z2699 u120 120),Z3763⟩⟩,⟨⟨⟨Z190,Z3930,Z190,Z190⟩,Z1067,Z2055,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z472,(R Z4009 u107 107),Z472,Z472⟩,(R u28 Z1290 28),Z2347,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z674,Z4103,Z674,Z674⟩,Z1533,(R Z2589 u122 122),Z3591⟩,⟨Z879,Z1791,(R u56 Z2757 56),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z910,(R u108 Z1864 108),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z330 71),Z3955,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1126,Z2148,Z3052⟩,⟨⟨Z509,Z4034,Z509,Z509⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u63 Z2385 63),Z3357⟩,⟨⟨(R u71 Z733 71),Z4127,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u63 Z1572 63),Z2650,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3896,(R u65 Z69 65),(R u65 Z69 65)⟩,Z968,Z1905,(R u56 Z2865 56)⟩,⟨⟨(R u71 Z370 71),Z3975,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1169 71),(R u108 Z2268 108),(R u121 Z3138 121)⟩,⟨⟨(R u108 Z576 108),Z4054,(R u108 Z576 108),(R u108 Z576 108)⟩,(R u28 Z1414 28),(R u108 Z2478 108),Z3434⟩,⟨⟨(R u32 Z778 32),Z4150,(R u32 Z778 32),(R u32 Z778 32)⟩,(R u37 (R u1 Z1672 1) 37),Z2667,Z3722⟩⟩,⟨⟨⟨Z161,Z3918,Z161,Z161⟩,(R Z1022 u92 92),(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z444,Z3994,Z444,Z444⟩,Z1209,Z2330,(R Z3207 u122 122)⟩,⟨⟨Z637,(R Z4087 u107 107),Z637,Z637⟩,(R u32 Z1503 32),Z2541,Z3531⟩,⟨(R u65 Z840 65),Z1752,(R u37 Z2712 37),Z3778⟩⟩,⟨⟨⟨Z267,Z3936,Z267,Z267⟩,Z1076,(R u57 Z2074 57),(R u57 Z2950 57)⟩,⟨⟨Z478,Z4014,Z478,Z478⟩,Z1313,Z2353,Z3318⟩,⟨⟨Z682,Z4107,Z682,Z682⟩,Z1543,Z2594,Z3615⟩,⟨Z885,Z1819,(R u56 Z2764 56),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,(R u37 Z1880 37),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z334,Z3961,Z334,Z334⟩,(R u7 Z1135 7),(R Z2191 u44 44),Z3105⟩,⟨⟨Z522,Z4039,Z522,Z522⟩,(R u32 (R u28 Z1400 28) 32),(R u63 Z2394 63),Z3384⟩,⟨⟨(R u71 Z748 71),Z4133,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1604 u96 96) u127 127),Z2655,Z3668⟩⟩,⟨⟨⟨Z88,Z3902,Z88,Z88⟩,(R u28 Z981 28),(R u37 Z1910 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u1 Z392 1),Z3981,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1175 71),(R u108 (R Z2274 u107 107) 108),Z3158⟩,⟨⟨(R u108 Z590 108),Z4058,(R u108 Z590 108),(R u108 Z590 108)⟩,Z1470,(R u57 Z2490 57),Z3449⟩,⟨⟨Z795,Z4156,Z795,Z795⟩,(R u101 (R u65 Z1698 65) 101),Z2682,Z3746⟩⟩,⟨⟨⟨Z181,Z3922,Z181,Z181⟩,Z1032,Z2011,(R u57 Z2925 57)⟩,⟨⟨Z456,Z4000,Z456,Z456⟩,(R u57 Z1242 57),Z2336,(R u63 Z3229 63)⟩,⟨⟨(R Z651 u69 69),Z4091,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u32 Z1511 32),Z2565,Z3570⟩,⟨(R u65 Z853 65),Z1758,(R u101 Z2736 101),Z3784⟩⟩,⟨⟨⟨Z287,Z3942,Z287,Z287⟩,Z1098,(R u121 Z2100 121),(R u57 Z2954 57)⟩,⟨⟨Z482,Z4020,Z482,Z482⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2365,Z3324⟩,⟨⟨Z702,Z4112,Z702,Z702⟩,(R Z1547 u96 96),Z2618,Z3619⟩,⟨Z894,Z1825,(R u56 Z2768 56),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u101 Z1891 101),(R u63 Z2817 63)⟩,⟨⟨(R u7 Z341 7),Z3967,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),(R u108 Z2260 108),(R u57 Z3112 57)⟩,⟨⟨Z546,Z4043,Z546,Z546⟩,(R u32 (R u28 Z1406 28) 32),Z2437,Z3390⟩,⟨⟨(R u32 Z768 32),Z4138,(R u32 Z768 32),(R u32 Z768 32)⟩,(R u32 (R u28 Z1611 28) 32),(R u56 Z2659 56),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,(R u101 Z1937 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u1 Z405 1),Z3986,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u32 Z1193 32),(R u37 Z2291 37),(R Z3182 u64 64)⟩,⟨⟨Z606,Z4063,Z606,Z606⟩,Z1489,(R u57 Z2503 57),Z3495⟩,⟨(R Z809 u96 96),Z1723,Z2689,Z3759⟩⟩,⟨⟨⟨Z185,Z3926,Z185,Z185⟩,Z1054,(R u56 Z2028 56),(R u57 Z2929 57)⟩,⟨⟨Z464,Z4005,Z464,Z464⟩,(R u57 Z1253 57),Z2343,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z659,Z4097,Z659,Z659⟩,(R u32 Z1515 32),Z2573,Z3582⟩,⟨Z868,Z1762,Z2748,Z3791⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3947,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1112,Z2126,(R u57 Z3001 57)⟩,⟨⟨Z486,Z4024,Z486,Z486⟩,(R u28 Z1344 28),Z2371,Z3331⟩,⟨⟨(R u7 Z707 7),(R Z4117 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u63 (R u32 Z1557 32) 63),(R Z2641 u123 123),Z3645⟩,⟨Z901,(R Z1843 u44 44),Z2772,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,(R u108 Z1853 108),Z2797⟩,⟨⟨(R u71 Z320 71),(R Z3952 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1123,Z2142,(R u57 Z3013 57)⟩,⟨⟨Z493,Z4029,Z493,Z493⟩,(R (R Z1388 u89 89) u92 92),Z2376,Z3341⟩,⟨⟨(R u7 Z720 7),Z4122,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u63 Z1568 63),Z2647,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,Z961,(R u101 Z1899 101),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z365 71),(R Z3972 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),(R u108 Z2265 108),(R u57 Z3124 57)⟩,⟨⟨(R u28 Z558 28),Z4051,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u32 (R u28 Z1411 28) 32),(R (R Z2461 u44 44) u64 64),Z3427⟩,⟨⟨(R u32 Z774 32),(R Z4145 u107 107),(R u32 Z774 32),(R u32 Z774 32)⟩,(R (R u32 Z1630 32) u64 64),(R u56 Z2664 56),Z3718⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,Z1019,Z1957,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z428 65),(R Z3991 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2311 101),Z3200⟩,⟨⟨Z628,Z4084,Z628,Z628⟩,Z1500,(R u121 Z2529 121),Z3515⟩,⟨(R u1 Z823 1),Z1732,Z2700,Z3764⟩⟩,⟨⟨⟨Z247,Z3933,Z247,Z247⟩,(R Z1072 u69 69),Z2064,(R u57 Z2947 57)⟩,⟨⟨Z473,Z4010,Z473,Z473⟩,(R u28 Z1291 28),Z2348,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z675,Z4104,Z675,Z675⟩,Z1534,(R Z2591 u122 122),Z3596⟩,⟨Z880,(R Z1813 u107 107),Z2758,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,Z913,Z1867,(R Z2803 u120 120)⟩,⟨⟨(R u71 Z331 71),Z3957,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1127,(R u108 Z2154 108),(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,(R u32 (R u28 Z1395 28) 32),(R u63 Z2388 63),Z3372⟩,⟨⟨(R u71 Z739 71),Z4128,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1590,(R u56 Z2652 56),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,(R u37 Z1907 37),(R u56 Z2869 56)⟩,⟨⟨Z386,Z3977,Z386,Z386⟩,(R u71 Z1171 71),(R u108 Z2269 108),(R u121 Z3149 121)⟩,⟨⟨(R u108 Z579 108),Z4055,(R u108 Z579 108),(R u108 Z579 108)⟩,(R u28 Z1418 28),(R u108 Z2480 108),Z3439⟩,⟨⟨Z780,Z4151,Z780,Z780⟩,(R u37 (R u1 Z1677 1) 37),Z2675,Z3724⟩⟩,⟨⟨⟨Z162,Z3919,Z162,Z162⟩,Z1023,(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z447,Z3996,Z447,Z447⟩,Z1220,Z2332,(R Z3209 u122 122)⟩,⟨⟨Z641,(R Z4088 u107 107),Z641,Z641⟩,(R u32 Z1504 32),Z2562,Z3534⟩,⟨(R u65 Z843 65),Z1754,(R u37 Z2716 37),Z3780⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3939,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1080,(R u57 Z2076 57),(R u57 Z2951 57)⟩,⟨⟨Z479,Z4015,Z479,Z479⟩,Z1331,Z2358,Z3319⟩,⟨⟨Z685,Z4108,Z685,Z685⟩,Z1544,Z2600,Z3616⟩,⟨Z887,Z1821,(R u56 Z2765 56),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,Z924,(R u37 (R Z1888 u5 5) 37),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u7 Z335 7),Z3962,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1139 7),(R Z2193 u44 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,(R u32 (R u28 Z1401 28) 32),(R u63 Z2401 63),Z3385⟩,⟨⟨Z758,Z4134,Z758,Z758⟩,(R u32 (R u28 Z1607 28) 32),Z2656,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z993,(R u37 Z1911 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u1 Z395 1),Z3982,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1182,Z2276,(R Z3179 u64 64)⟩,⟨⟨(R Z593 u92 92),Z4059,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1471,(R u57 Z2493 57),Z3452⟩,⟨⟨Z797,Z4159,Z797,Z797⟩,(R u101 (R u65 Z1703 65) 101),Z2683,Z3756⟩⟩,⟨⟨⟨Z182,(R Z3923 u107 107),Z182,Z182⟩,(R Z1046 u5 5),Z2022,(R u57 Z2926 57)⟩,⟨⟨Z458,Z4001,Z458,Z458⟩,(R u57 Z1244 57),Z2340,(R u63 Z3231 63)⟩,⟨⟨Z652,Z4092,Z652,Z652⟩,(R u32 Z1512 32),Z2566,Z3575⟩,⟨(R u65 Z856 65),Z1759,(R u101 Z2740 101),Z3786⟩⟩,⟨⟨⟨Z290,Z3943,Z290,Z290⟩,Z1102,(R u121 Z2109 121),(R u57 Z2955 57)⟩,⟨⟨Z483,Z4021,Z483,Z483⟩,(R (R Z1339 u89 89) u122 122),Z2367,Z3325⟩,⟨⟨Z703,Z4114,Z703,Z703⟩,(R Z1550 u96 96),Z2619,Z3620⟩,⟨Z895,Z1831,(R u56 Z2769 56),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,Z947,(R u101 Z1892 101),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z343 7),Z3968,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1149 7),(R u108 Z2261 108),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z548,Z4044,Z548,Z548⟩,(R u32 (R u28 Z1407 28) 32),Z2450,Z3420⟩,⟨⟨(R u32 Z770 32),(R Z4140 u107 107),(R u32 Z770 32),(R u32 Z770 32)⟩,(R u32 (R u28 Z1612 28) 32),(R u56 Z2660 56),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1002,(R u101 Z1938 101),(R u57 Z2914 57)⟩,⟨⟨(R u65 Z415 65),Z3987,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u56 Z1195 56),(R u37 Z2294 37),Z3183⟩,⟨⟨Z609,Z4079,Z609,Z609⟩,(R Z1494 u89 89),(R u121 Z2516 121),Z3496⟩,⟨Z811,Z1724,Z2693,Z3760⟩⟩,⟨⟨⟨Z186,Z3927,Z186,Z186⟩,Z1058,Z2029,(R u121 Z2939 121)⟩,⟨⟨Z467,Z4006,Z467,Z467⟩,(R u57 Z1254 57),Z2344,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z663,Z4098,Z663,Z663⟩,(R u32 Z1516 32),Z2577,Z3585⟩,⟨Z871,Z1765,Z2753,Z3792⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3948,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1113,(R Z2138 u44 44),(R u57 Z3002 57)⟩,⟨⟨Z487,Z4025,Z487,Z487⟩,(R u28 Z1347 28),Z2372,Z3333⟩,⟨⟨(R u7 Z710 7),Z4118,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u63 (R u32 Z1560 32) 63),(R Z2642 u123 123),Z3647⟩,⟨Z902,(R Z1844 u44 44),Z2784,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,Z907,Z1854,Z2798⟩,⟨⟨(R u71 Z321 71),Z3953,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1124,(R Z2143 u44 44),(R u57 Z3014 57)⟩,⟨⟨Z500,Z4031,Z500,Z500⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2382,Z3351⟩,⟨⟨(R u7 Z722 7),Z4123,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u63 Z1569 63),(R u56 Z2648 56),Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,Z964,(R u101 Z1901 101),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z366 71),Z3973,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),(R u108 Z2266 108),(R u121 Z3136 121)⟩,⟨⟨(R Z568 u44 44),Z4052,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u32 (R u28 Z1412 28) 32),(R u108 Z2467 108),Z3430⟩,⟨⟨(R u32 Z775 32),Z4147,(R u32 Z775 32),(R u32 Z775 32)⟩,Z1659,(R u56 Z2665 56),Z3719⟩⟩,⟨⟨⟨Z157,Z3915,Z157,Z157⟩,(R Z1020 u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z2919 57)⟩,⟨⟨(R Z436 u89 89),Z3992,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u56 Z1201 56),Z2325,(R Z3205 u122 122)⟩,⟨⟨Z631,Z4085,Z631,Z631⟩,(R u32 Z1501 32),(R u121 Z2532 121),Z3519⟩,⟨(R u1 Z828 1),Z1735,(R u37 Z2703 37),Z3775⟩⟩,⟨⟨⟨Z261,Z3934,Z261,Z261⟩,(R Z1073 u69 69),(R u57 Z2067 57),(R u57 Z2948 57)⟩,⟨⟨Z476,Z4011,Z476,Z476⟩,(R u28 Z1300 28),Z2350,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z678,Z4105,Z678,Z678⟩,Z1535,(R Z2592 u122 122),Z3613⟩,⟨Z882,(R Z1817 u107 107),Z2760,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,Z915,(R u37 Z1873 37),Z2806⟩,⟨⟨(R u71 Z332 71),Z3958,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1128,(R u108 Z2158 108),(R u108 Z3095 108)⟩,⟨⟨Z514,Z4037,Z514,Z514⟩,(R u28 Z1397 28),Z2389,Z3380⟩,⟨⟨(R u71 Z742 71),Z4129,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1591,(R u56 Z2653 56),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3899,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,(R u37 Z1908 37),(R u56 Z2875 56)⟩,⟨⟨Z387,Z3978,Z387,Z387⟩,(R u71 Z1172 71),(R u108 (R Z2270 u107 107) 108),(R u121 Z3150 121)⟩,⟨⟨(R u108 Z581 108),Z4056,(R u108 Z581 108),(R u108 Z581 108)⟩,Z1447,Z2485,Z3443⟩,⟨⟨Z785,Z4153,Z785,Z785⟩,(R u37 (R u1 Z1678 1) 37),Z2677,Z3733⟩⟩,⟨⟨⟨Z164,Z3920,Z164,Z164⟩,Z1025,(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z450,Z3997,Z450,Z450⟩,(R (R Z1232 u96 96) u120 120),Z2333,(R Z3210 u122 122)⟩,⟨⟨(R Z647 u69 69),Z4089,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1508,Z2563,Z3543⟩,⟨(R u65 Z847 65),Z1755,(R u37 Z2719 37),Z3782⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3940,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1083,(R u57 Z2080 57),(R u57 Z2952 57)⟩,⟨⟨Z480,Z4017,Z480,Z480⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2361,Z3321⟩,⟨⟨Z699,Z4109,Z699,Z699⟩,Z1545,Z2615,Z3617⟩,⟨Z891,Z1822,(R u56 Z2766 56),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z938,(R u101 Z1889 101),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z337 7),Z3963,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1141 7),(R Z2194 u44 44),(R u57 Z3110 57)⟩,⟨⟨Z531,Z4041,Z531,Z531⟩,(R u28 Z1404 28),Z2404,Z3386⟩,⟨⟨(R u32 Z761 32),Z4135,(R u32 Z761 32),(R u32 Z761 32)⟩,(R u32 Z1608 32),Z2657,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z997,(R u37 Z1913 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u1 Z398 1),Z3983,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 Z1184 32),(R u37 Z2278 37),(R Z3180 u64 64)⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,Z1475,(R u57 Z2497 57),Z3458⟩,⟨⟨Z802,Z4160,Z802,Z802⟩,(R u101 (R u65 Z1704 65) 101),Z2687,Z3757⟩⟩,⟨⟨⟨Z183,(R Z3924 u107 107),Z183,Z183⟩,(R Z1049 u5 5),(R u56 Z2023 56),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4003,Z459,Z459⟩,(R u57 Z1245 57),Z2341,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z654,Z4093,Z654,Z654⟩,(R u32 Z1513 32),Z2567,Z3578⟩,⟨(R Z859 u89 89),Z1760,(R u101 Z2742 101),Z3787⟩⟩,⟨⟨⟨Z293,Z3944,Z293,Z293⟩,Z1104,(R Z2112 u107 107),(R u57 Z2956 57)⟩,⟨⟨Z484,Z4022,Z484,Z484⟩,(R (R Z1340 u92 92) u122 122),Z2368,Z3327⟩,⟨⟨Z704,Z4115,Z704,Z704⟩,Z1553,Z2620,Z3632⟩,⟨Z897,(R Z1839 u44 44),Z2770,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,Z948,(R u101 Z1895 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u7 Z344 7),Z3969,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1151,(R u108 Z2262 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u28 Z549 28),Z4045,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1408 28),(R (R Z2456 u44 44) u64 64),Z3422⟩,⟨⟨Z771,(R Z4141 u107 107),Z771,Z771⟩,(R u32 (R u28 Z1617 28) 32),Z2661,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1006,(R u101 Z1939 101),(R u57 Z2915 57)⟩,⟨⟨(R u65 Z418 65),Z3988,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1196 32),Z2299,(R Z3184 u64 64)⟩,⟨⟨(R Z621 u5 5),Z4080,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1495 u89 89),(R u121 Z2519 121),Z3500⟩,⟨(R u1 Z814 1),Z1726,(R Z2696 u120 120),Z3761⟩⟩,⟨⟨⟨Z187,Z3928,Z187,Z187⟩,Z1060,(R u56 Z2030 56),(R u121 Z2940 121)⟩,⟨⟨Z469,Z4007,Z469,Z469⟩,Z1288,Z2345,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z665,Z4099,Z665,Z665⟩,Z1531,Z2580,Z3586⟩,⟨Z875,Z1773,(R u56 Z2754 56),Z3823⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3949,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1115,(R Z2139 u44 44),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z488,(R Z4026 u107 107),Z488,Z488⟩,(R u28 Z1349 28),Z2373,Z3335⟩,⟨⟨(R u7 Z713 7),Z4119,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u63 (R u32 Z1562 32) 63),(R Z2644 u123 123),Z3651⟩,⟨Z903,(R u108 Z1846 108),Z2786,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
