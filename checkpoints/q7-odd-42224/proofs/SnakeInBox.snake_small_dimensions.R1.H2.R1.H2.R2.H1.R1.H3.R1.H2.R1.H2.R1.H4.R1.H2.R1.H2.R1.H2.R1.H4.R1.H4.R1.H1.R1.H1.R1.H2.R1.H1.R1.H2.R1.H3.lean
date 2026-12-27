import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16644472884) (lf 286725) (lf 286725)) (lf 125905692565637) (lf 647239) (lf 141303956250817)) (node (node (lf 1433735) (lf 131955623329876) (lf 1433735) (lf 1433735)) (lf 8707709976289488486540) (lf 6376087579) (lf 3424567)) (node (lf 10256632915856606773254) (lf 93696104730988573316399126) (lf 128108608413863) (lf 3285391)) (node (lf 14966579351) (lf 141300197744817) (lf 62129856716849) (lf 116558433779736))) (node (node (node (lf 13221568645) (lf 1597498) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 132506252353741) (lf 3514795)) (node (node (lf 11879587985) (lf 16107159664) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 14832803997) (lf 3211591)) (node (lf 88520954929301) (lf 4362412057) (lf 7584161833) (lf 3219847)) (node (lf 106113677910169) (lf 5704884293) (lf 958515) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 128104447402149) (lf 102762974726248130400518164) (lf 3408153)) (node (lf 29139004497941) (lf 97318524526761) (lf 106390194929469984315408416) (lf 3424597)) (node (lf 32437539397651) (lf 106115557138605) (lf 7315742763) (lf 12080021511)) (node (lf 11208532131) (lf 1035941177349128326) (lf 17181909224) (lf 123156577386536))) (node (node (node (lf 112710479126669) (lf 1597566) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 6510288981) (lf 3375401)) (node (lf 99516339658901) (lf 3691421747) (lf 107598678058756990325784612) (lf 3375461)) (node (lf 121506840682645) (lf 69823216705567) (lf 15906480301) (lf 16107044871)) (node (lf 55528357404677) (lf 1679437) (lf 14093889002893308969022) (lf 126455380754476)))) (node (node (node (node (lf 1335429) (lf 12214362166) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 1695943) (lf 3227907)) (node (node (lf 927837191354318982) (lf 126458870415456) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 53332555816989) (lf 3440955)) (node (lf 100615985504407) (lf 12752183446) (lf 1071984270166769830) (lf 3441009)) (node (lf 35736342749213) (lf 1153027620231151792) (lf 111225344864161882050265136) (lf 131951596797976))) (node (node (node (lf 11074183301) (lf 15301640250) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 1080987069898670284) (lf 3211535)) (node (lf 1204243) (lf 35737416622125) (lf 69825498701915) (lf 3408201)) (node (lf 119307817394327) (lf 11584834533905444192282) (lf 136905372803303) (lf 3408255)) (node (lf 106113677893785) (lf 6778560517) (lf 811091) (lf 16644276252))) (node (node (node (lf 1677860873) (lf 1597519) (lf 1677860873) (lf 1677860873)) (lf 1044931881915957412) (lf 990910679573102740) (lf 3244315)) (node (lf 29139004465157) (lf 132504104607919) (lf 9445746396616225063072) (lf 3359067)) (node (lf 10470252690) (lf 12953559213) (lf 62129722712165) (lf 1105978)) (node (lf 1351717) (lf 12101532535098593296452) (lf 2105581) (lf 16644374568))) (node (node (node (lf 918820095555379332) (lf 15301640271) (lf 918820095555379332) (lf 918820095555379332)) (lf 59926403964965) (lf 15101272277) (lf 3522857)) (node (lf 117110136316053) (lf 3959840803) (lf 129757943210180) (lf 3506533)) (node (lf 8117414157133615890572) (lf 106115691372703) (lf 69826572574823) (lf 1106046)) (node (lf 125905424130211) (lf 7315496973) (lf 2105473) (lf 100067638165556)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 6510223437) (lf 3326211)) (node (node (lf 3288473609) (lf 126459138850916) (lf 3288473609) (lf 3288473609)) (lf 11879702699) (lf 53332555702301) (lf 3350935)) (node (lf 12282159251) (lf 3691421737) (lf 7047274597) (lf 3539313)) (node (lf 53328528777241) (lf 1153027620096835744) (lf 9445818464107210014928) (lf 94568469331996))) (node (node (node (lf 73735) (lf 1032250) (lf 73735) (lf 73735)) (lf 2751782949) (lf 1744981) (lf 3408145)) (node (lf 10403111059) (lf 26941055115281) (lf 123160269275294) (lf 3539273)) (node (lf 119307280490633) (lf 35738222026781) (lf 132506789388457) (lf 3539327)) (node (lf 123705863905425) (lf 125908377247941) (lf 7852564565) (lf 100066832859176))) (node (node (node (lf 92918464454789) (lf 15033983072) (lf 92918464454789) (lf 92918464454789)) (lf 1400875) (lf 14564253847) (lf 3440925)) (node (lf 83417800140907063963435012) (lf 106114751766673) (lf 7181492323) (lf 3342687)) (node (lf 15944730714125) (lf 12685058205) (lf 62129722662957) (lf 1105999)) (node (lf 55528894275619) (lf 12101532535098593280008) (lf 1941693) (lf 11543199788))) (node (node (node (lf 647199) (lf 16107823216) (lf 647199) (lf 647199)) (lf 59926403915789) (lf 15101272217) (lf 3375413)) (node (lf 117110136283269) (lf 93091568025196665124454420) (lf 1062977070777794724) (lf 3424615)) (node (lf 10805829787) (lf 105015575691422) (lf 69826438291503) (lf 98966247473176)) (node (lf 99517413531813) (lf 15906513101) (lf 70926084087873) (lf 13087703092)))) (node (node (node (node (lf 2483101701) (lf 131953610063926) (lf 2483101701) (lf 2483101701)) (lf 96218610196643) (lf 7584096337) (lf 3449251)) (node (node (lf 11879456909) (lf 131956831289446) (lf 11879456909) (lf 11879456909)) (lf 11745452199) (lf 15101305045) (lf 3473729)) (node (lf 2214797333) (lf 3691323417) (lf 7047274537) (lf 3506547)) (node (lf 53330676293657) (lf 811075) (lf 9445818463007429755056) (lf 105563585773596))) (node (node (node (lf 1122439) (lf 13893107776) (lf 1122439) (lf 1122439)) (lf 3288670217) (lf 102762089264516544363790356) (lf 3211543)) (node (lf 46730922074131) (lf 62125695672337) (lf 70925010313249) (lf 3342667)) (node (lf 972865490711134344) (lf 35738221977645) (lf 1080992019110461608) (lf 11274616839)) (node (lf 8265006124671624773784) (lf 954875284410613892) (lf 8523800631) (lf 13087604776))) (node (node (node (lf 756683911430455428) (lf 16107044931) (lf 756683911430455428) (lf 756683911430455428)) (lf 10994736874783114616866) (lf 14899937430) (lf 3277089)) (node (lf 99516339626131) (lf 132503030800529) (lf 59930162274341) (lf 3473761)) (node (lf 85837127663781805736280084) (lf 69823350956087) (lf 16175177933) (lf 15033491552)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 17248788669) (lf 13892943916))) (node (node (node (lf 1302673) (lf 1695870) (lf 1302673) (lf 1302673)) (lf 90673421238059478307602444) (lf 136903762026649) (lf 3506485)) (node (lf 7822230218758660702340) (lf 12617949332) (lf 108203214782563847118798918) (lf 3359083)) (node (lf 10671579287) (lf 96718788228421268288176160) (lf 131407076245678) (lf 10201096216)) (node (lf 125906229469349) (lf 15906611405) (lf 17248952545) (lf 123157382692916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080627764) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 778319) (lf 141303956119745)) (node (node (lf 1433759) (lf 16644735060) (lf 1433759) (lf 1433759)) (lf 8707709974640019669132) (lf 12765570287955625000986) (lf 3506487)) (node (lf 87421443301523) (lf 105015642742935) (lf 130857454854342) (lf 3342703)) (node (lf 14966841503) (lf 141300197744801) (lf 70926084186193) (lf 123155503644696))) (node (node (node (lf 10000375941) (lf 1695802) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 123709085556881) (lf 3522821)) (node (node (lf 14027071633) (lf 2031742) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 14832738461) (lf 3227975)) (node (lf 84122774184073) (lf 11584834534455804051498) (lf 132506789404901) (lf 3416479)) (node (lf 123705863954585) (lf 6778626117) (lf 974947) (lf 125354795368476))) (node (node (node (lf 1140924421) (lf 131954281152576) (lf 1140924421) (lf 1140924421)) (lf 97318121824393) (lf 121510599237781) (lf 3473689)) (node (lf 46731190542357) (lf 106114751783085) (lf 9445746397716005191840) (lf 3473749)) (node (lf 50031738724379) (lf 106115557138589) (lf 7449960491) (lf 12080701492)) (node (lf 11476967587) (lf 5436399685) (lf 17181909208) (lf 125355600674856))) (node (node (node (lf 112711552868493) (lf 14227767375) (lf 112711552868493) (lf 112711552868493)) (lf 26941055131685) (lf 53332287332377) (lf 3408169)) (node (lf 117108525703317) (lf 3959857203) (lf 107598678076771388835266596) (lf 3391845)) (node (lf 6936696433977169445004) (lf 69823216672815) (lf 1080994217999302828) (lf 16107233392)) (node (lf 55528894275589) (lf 5436448781) (lf 14093889002893308837950) (lf 131952938975276)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (lf 8412526040113757855876) (lf 1827023) (lf 3252619)) (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 51133398294557) (lf 3473723)) (node (lf 10671562903) (lf 12282282134) (lf 130857387475110) (lf 3457393)) (node (lf 53330676293663) (lf 1153027620231151776) (lf 111225898279995991730552880) (lf 16644243480))) (node (node (node (lf 13221666949) (lf 15435874362) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 1080978823360118928) (lf 3244303)) (node (lf 1812127763) (lf 62125695688749) (lf 69825498701855) (lf 3424585)) (node (lf 119307280507017) (lf 1548349) (lf 132506789404841) (lf 3441023)) (node (lf 106113677893777) (lf 55531042086981) (lf 811059) (lf 10470015004))) (node (node (node (lf 2751602697) (lf 1695939) (lf 2751602697) (lf 2751602697)) (lf 1044928033423917192) (lf 120960776315028) (lf 3326235)) (node (lf 46731190509573) (lf 106114751766697) (lf 6913040483) (lf 3277149)) (node (lf 10604470418) (lf 12953559197) (lf 62129722712109) (lf 12885426183)) (node (lf 24741763391523) (lf 12101460473105837752328) (lf 2105565) (lf 11275321384))) (node (node (node (lf 918828892453707908) (lf 15302516836) (lf 918828892453707908) (lf 918828892453707908)) (lf 59926403964941) (lf 16711885013) (lf 3309867)) (node (lf 99516339626117) (lf 3959840787) (lf 129757943210148) (lf 3539301)) (node (lf 2214846491) (lf 105565935550638) (lf 62129856897071) (lf 85772107743256)) (node (lf 99517413499043) (lf 100344827939109294114897932) (lf 70927023743073) (lf 12080070708)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 56628540137507) (lf 7583965261) (lf 3350935)) (node (node (lf 82209907429036952849055752) (lf 131956697071716) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702695) (lf 51132995575837) (lf 3375425)) (node (lf 12282224791) (lf 3691421721) (lf 57731273498665) (lf 3359091)) (node (lf 35736342732817) (lf 565315) (lf 9445818464107210014896) (lf 98966515908636))) (node (node (node (lf 188423) (lf 12885450816) (lf 188423) (lf 188423)) (lf 3288670245) (lf 46734814781461) (lf 3440913)) (node (lf 84672462880915) (lf 62125695672361) (lf 1843297) (lf 3195211)) (node (lf 720660063086346376) (lf 33539064504365) (lf 136904835899561) (lf 10200743943)) (node (lf 123708011454617) (lf 125907840311429) (lf 7852564533) (lf 11274764328))) (node (node (node (lf 92919001325701) (lf 15301640259) (lf 92919001325701) (lf 92919001325701)) (lf 32438747504683) (lf 14966907031) (lf 3490077)) (node (lf 86321931657363) (lf 132504104607917) (lf 6913024035) (lf 3375457)) (node (lf 51129237069845) (lf 12684992669) (lf 62129722466349) (lf 1695879)) (node (lf 29140078370853) (lf 647245) (lf 1810621) (lf 105564659515436))) (node (node (node (lf 647215) (lf 2031695) (lf 647215) (lf 647215)) (lf 90673421238059478307651620) (lf 16711884953) (lf 3391797)) (node (lf 6641530511650192507012) (lf 103915996881045) (lf 1892455) (lf 3457383)) (node (lf 10805829783) (lf 1581121) (lf 110620845065368920025317422) (lf 100065759117336)) (node (lf 95119098552453) (lf 14832738501) (lf 17249018097) (lf 12080242740)))) (node (node (node (node (lf 78582687194285503361908741) (lf 16644489270) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 100616656707747) (lf 6510223377) (lf 3457285)) (node (node (lf 10805715081) (lf 16644882534) (lf 10805715081) (lf 10805715081)) (lf 12819226795) (lf 15101305037) (lf 3506497)) (node (lf 1677893641) (lf 4362510377) (lf 7584161893) (lf 3252619)) (node (lf 53330676293649) (lf 1614019) (lf 974965) (lf 13087506460))) (node (node (node (lf 1237127) (lf 116561118134336) (lf 1237127) (lf 1237127)) (lf 89464347790445215167578120) (lf 102762974726248130400632852) (lf 3227927)) (node (lf 29139004465171) (lf 62126769446953) (lf 106390194929471084095537232) (lf 3440973)) (node (lf 972865490711117960) (lf 35738221977629) (lf 1117024664621465768) (lf 11275395112)) (node (lf 8265006124671490523280) (lf 1026932878448541828) (lf 7986798647) (lf 11274936360))) (node (node (node (lf 24740957921293) (lf 16107724912) (lf 24740957921293) (lf 24740957921293)) (lf 11678351531) (lf 14497136790) (lf 3359011)) (node (lf 117108525670547) (lf 132504104607889) (lf 107598678076773038304280644) (lf 3490145)) (node (lf 85837127663781805736280076) (lf 69823350956079) (lf 16175177901) (lf 15301640199)) (node (lf 55528088969221) (lf 1695949) (lf 15906611389) (lf 116559775957036))) (node (node (node (lf 1433745) (lf 123159530176596) (lf 1433745) (lf 1433745)) (lf 130304007577765) (lf 136904298930329) (lf 3522869)) (node (lf 7822230220957885309060) (lf 12148048020) (lf 108203214782563847118798886) (lf 3391851)) (node (lf 12819095707) (lf 106115691421873) (lf 1974385) (lf 13087473688)) (node (lf 125905424130181) (lf 14832738445) (lf 17248952513) (lf 125356405981236))))) (node (node (node (node (node (lf 1106053) (lf 12214288438) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 909391) (lf 141303419248833)) (node (node (lf 1695903) (lf 14228111444) (lf 1695903) (lf 1695903)) (lf 8707709976289488437388) (lf 1810525) (lf 3359035)) (node (lf 100615582834835) (lf 104465886920854) (lf 130857454854310) (lf 3375473)) (node (lf 8191210140627843104918) (lf 141300197630113) (lf 111225898279995991999184976) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 14227767354) (lf 11074117765) (lf 11074117765)) (lf 100617059360931) (lf 132505178579089) (lf 3547567)) (node (lf 14027202705) (lf 8781505959783715651750) (lf 1008927826794610844) (lf 3342663)) (node (lf 119307280507029) (lf 11584834534455804051482) (lf 136904835916005) (lf 3359103)) (node (lf 123708011454623) (lf 6778691653) (lf 974931) (lf 126454307012636))) (node (node (node (lf 1677795333) (lf 16644571200) (lf 1677795333) (lf 1677795333)) (lf 128104984289445) (lf 119311307415701) (lf 3490073)) (node (lf 46730922074117) (lf 106114751783081) (lf 9445746397716005126304) (lf 3490133)) (node (lf 10404368998033204142098) (lf 12953559221) (lf 13355938164705535475754) (lf 12214255623)) (node (lf 11476983971) (lf 4765294601) (lf 16712007896) (lf 126455112319016))) (node (node (node (lf 95118293049477) (lf 14228774996) (lf 95118293049477) (lf 95118293049477)) (lf 26941055131661) (lf 5973385241) (lf 3457321)) (node (lf 99516071190661) (lf 3959873587) (lf 107598678076773038304034852) (lf 3424613)) (node (lf 8117414157133615939732) (lf 69823216672799) (lf 1957999) (lf 2031623)) (node (lf 95119098552483) (lf 7315497029) (lf 14093889002892771967038) (lf 16644407340)))) (node (node (node (node (lf 1204359) (lf 12214460470) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 1958095) (lf 3285391)) (node (node (lf 5435957261) (lf 16644833376) (lf 5435957261) (lf 5435957261)) (lf 4228243495) (lf 53332555767885) (lf 3506491)) (node (lf 12282175639) (lf 104465886920854) (lf 1908841) (lf 3482023)) (node (lf 18143888220177) (lf 9445602264933595480224) (lf 111225898279994892218925104) (lf 10201579544))) (node (node (node (lf 13221798021) (lf 16107044922) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 6107603027) (lf 3260687)) (node (lf 10134659219) (lf 62126769446959) (lf 12913153249393756454942) (lf 3457353)) (node (lf 88520954912905) (lf 35738222026805) (lf 136904835915945) (lf 3473791)) (node (lf 123708011454621) (lf 46734412128261) (lf 679987) (lf 94569274638376))) (node (node (node (lf 2751668233) (lf 14227767363) (lf 2751668233) (lf 2751668233)) (lf 1044931881915957384) (lf 118761551593620) (lf 3375389)) (node (lf 46732801187861) (lf 97318390276241) (lf 7181475939) (lf 3244383)) (node (lf 1286173) (lf 103915996946589) (lf 59930565189677) (lf 12886007872)) (node (lf 29140078338083) (lf 12101532535097922191368) (lf 2105533) (lf 98967589650476))) (node (node (node (lf 647185) (lf 15436734566) (lf 647185) (lf 647185)) (lf 59926672416805) (lf 14564368537) (lf 3457325)) (node (lf 117108525670533) (lf 1482805) (lf 127558718357668) (lf 3359079)) (node (lf 6375612447) (lf 105565935550622) (lf 69826572574767) (lf 92369177608216)) (node (lf 125905692565667) (lf 14027432133) (lf 70927023743041) (lf 105565196386356)))) (node (node (node (node (lf 1597603) (lf 125356540198966) (lf 1597603) (lf 1597603)) (lf 56628540203047) (lf 62128917192781) (lf 3391749)) (node (node (lf 9731940489) (lf 16644866148) (lf 9731940489) (lf 9731940489)) (lf 12819243183) (lf 12839366271999406604316) (lf 3408193)) (node (lf 6715326495144419672198) (lf 4362526761) (lf 7584161895) (lf 3391859)) (node (lf 53328528777233) (lf 581699) (lf 9445818464107209818288) (lf 100066027552796))) (node (node (node (lf 319495) (lf 13087801408) (lf 319495) (lf 319495)) (lf 2751766537) (lf 51132995510293) (lf 3490065)) (node (lf 1220629) (lf 35737416605713) (lf 53332690051105) (lf 3244363)) (node (lf 972865490711134356) (lf 33539064504349) (lf 136905372803241) (lf 10201653272)) (node (lf 123708011454609) (lf 125908377182341) (lf 7852433461) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 15302418532) (lf 92919001391241) (lf 92919001391241)) (lf 32438613270563) (lf 14899937478) (lf 3522845)) (node (lf 99516071190675) (lf 106114751733905) (lf 1876069) (lf 3408225)) (node (lf 51129505521677) (lf 1564735) (lf 59930162339885) (lf 14227767303)) (node (lf 24741763391493) (lf 745551) (lf 17248919773) (lf 13087637548))) (node (node (node (lf 9961593105864873607174) (lf 2031823) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307651596) (lf 136904298930389) (lf 3424565)) (node (lf 7822122132367603810436) (lf 103366241058964) (lf 61029808136231) (lf 3506535)) (node (lf 12819112095) (lf 4362592305) (lf 132507192058031) (lf 10201022488)) (node (lf 125905692598437) (lf 15906480325) (lf 17249018081) (lf 13893009460)))) (node (node (node (node (lf 10000343173) (lf 12214845494) (lf 10000343173) (lf 10000343173)) (lf 127004935774371) (lf 7583965201) (lf 3482023)) (node (node (lf 11879456905) (lf 15436071014) (lf 11879456905) (lf 11879456905)) (lf 16040452267) (lf 15101304989) (lf 3522881)) (node (lf 2214797321) (lf 4362510361) (lf 62129454227497) (lf 3449251)) (node (lf 87045020344130017658339344) (lf 1630403) (lf 958563) (lf 13892812828))) (node (node (node (lf 1368199) (lf 123158187999296) (lf 1368199) (lf 1368199)) (lf 97318121824421) (lf 102762974708232082422267924) (lf 3277079)) (node (lf 46732801122323) (lf 62125695639569) (lf 106390194929471084095537184) (lf 3375445)) (node (lf 1269787) (lf 35738221912093) (lf 1117024664621449384) (lf 11543085063)) (node (lf 1335331) (lf 1630279) (lf 141303956185305) (lf 13892911144))) (node (node (node (lf 24740957888517) (lf 2031683) (lf 24740957888517) (lf 24740957888517)) (lf 11544125602) (lf 14899789974) (lf 3457315)) (node (lf 117110136283283) (lf 7084346957107568115856) (lf 107598678076773038304280612) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 69823216705591) (lf 15906676941) (lf 15301927012)) (node (lf 29140078338053) (lf 1679555) (lf 140753327849660) (lf 123156845821996))) (node (node (node (lf 1695889) (lf 125358553464916) (lf 1695889) (lf 1695889)) (lf 6936768500368374268044) (lf 1117015867454554264) (lf 3359031)) (node (lf 1237015) (lf 103366241058964) (lf 108203214782563847118569510) (lf 3457387)) (node (lf 14966579355) (lf 106115691421857) (lf 62129856946257) (lf 10201194520)) (node (lf 99517413499013) (lf 15906480269) (lf 17248821441) (lf 126455917625396))))) (node (node (node (node (node (lf 1204357) (lf 105565330604086) (lf 1204357) (lf 1204357)) (lf 8412526040113757855906) (lf 1712335) (lf 3195139)) (node (node (lf 1695919) (lf 125359358771296) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 53332555817045) (lf 3391803)) (node (lf 10268893331) (lf 12752183462) (lf 127558852591782) (lf 3408241)) (node (lf 1318945) (lf 869299194305052832) (lf 111225898279995991999184944) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 15033172026) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 132506252353681) (lf 3162383)) (node (lf 7674638256168252833928) (lf 1450033) (lf 1826911) (lf 3375433)) (node (lf 88520954929289) (lf 11584825526706189451290) (lf 128108608659625) (lf 3383707)) (node (lf 88521223381137) (lf 5704818693) (lf 974899) (lf 131951865233436))) (node (node (node (lf 2751537157) (lf 12885934144) (lf 2751537157) (lf 2751537157)) (lf 792726454291169416) (lf 120960776315076) (lf 3522841)) (node (lf 46732801155093) (lf 132503030849705) (lf 9445746397715736690848) (lf 3539285)) (node (lf 10604478619) (lf 106115557073053) (lf 1941613) (lf 12214919222)) (node (lf 93469629776035) (lf 5973352519) (lf 140754200363224) (lf 131952670539816))) (node (node (node (lf 112711552966797) (lf 15034081376) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416811) (lf 6510288921) (lf 3506473)) (node (lf 117108257235077) (lf 3691405331) (lf 130307766132901) (lf 3457381)) (node (lf 8117414157133615939724) (lf 106115691372719) (lf 69826572574827) (lf 2031751)) (node (lf 99517145063587) (lf 5167947789) (lf 14093884494345342271550) (lf 11543756844)))) (node (node (node (node (lf 1335431) (lf 13893025846) (lf 1335431) (lf 1335431)) (lf 56627600613411) (lf 1712209) (lf 3293443)) (node (node (lf 2214731785) (lf 15033417824) (lf 2214731785) (lf 2214731785)) (lf 7449600047) (lf 53332555767837) (lf 3522875)) (node (lf 100615985488019) (lf 4362526773) (lf 62129454243941) (lf 3506545)) (node (lf 35736342732825) (lf 1153027620231053472) (lf 132507057856689) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 2031674) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 5704933395) (lf 3326223)) (node (lf 10403094675) (lf 35737416605737) (lf 15101321375) (lf 3490121)) (node (lf 119307817394325) (lf 35738222026797) (lf 136905372803301) (lf 3506559)) (node (lf 106113677861009) (lf 55531042021381) (lf 13651122103079349665842) (lf 98967321215016))) (node (node (node (lf 84122371432581) (lf 14228676692) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915941000) (lf 120960574849172) (lf 3391773)) (node (lf 46732801122309) (lf 132503030833321) (lf 6778806307) (lf 3318163)) (node (lf 18143888236565) (lf 12685058221) (lf 62129722662989) (lf 1597575)) (node (lf 55528357404707) (lf 12101532535098593296392) (lf 1941725) (lf 100067101294636))) (node (node (node (lf 385055) (lf 16107044943) (lf 385055) (lf 385055)) (lf 59926672416781) (lf 16711950553) (lf 3522861)) (node (lf 117110136348821) (lf 3557072917) (lf 129757741613220) (lf 3408231)) (node (lf 6375596059) (lf 105565935485086) (lf 69826438324327) (lf 94568200896536)) (node (lf 125906229436579) (lf 14832771277) (lf 70927023611969) (lf 12080144436)))) (node (node (node (node (lf 873787397950718084) (lf 126456051843126) (lf 873787397950718084) (lf 873787397950718084)) (lf 88858040197222780681601030) (lf 53331750395921) (lf 3416479)) (node (node (lf 10805715085) (lf 15301853284) (lf 10805715085) (lf 10805715085)) (lf 16040468655) (lf 123709890928845) (lf 3440961)) (node (lf 1253401) (lf 4362526745) (lf 62129454243881) (lf 3424627)) (node (lf 53330676293661) (lf 680003) (lf 9445818464106941382832) (lf 10469457948))) (node (node (node (lf 581639) (lf 12885549120) (lf 581639) (lf 581639)) (lf 7046766629) (lf 102762974726248130400632900) (lf 3277077)) (node (lf 29138736029715) (lf 62126769446957) (lf 70925010329633) (lf 3260747)) (node (lf 972861642219094152) (lf 33539064438813) (lf 1117024664621465828) (lf 10470088732)) (node (lf 8264866511433774596240) (lf 1026937276964839618) (lf 8523800679) (lf 11274838056))) (node (node (node (lf 684626317392527492) (lf 15436636262) (lf 684626317392527492) (lf 684626317392527492)) (lf 58827831877675) (lf 122060287819926) (lf 3178785)) (node (lf 117108257235091) (lf 132504104607913) (lf 57731139264581) (lf 3440993)) (node (lf 85835946946058649289785356) (lf 69823350956091) (lf 16175177957) (lf 14228185172)) (node (lf 55528357437477) (lf 876623) (lf 17248919741) (lf 11543371820))) (node (node (node (lf 1187975) (lf 1032271) (lf 1187975) (lf 1187975)) (lf 90673421238057828838834188) (lf 123709622493337) (lf 3473717)) (node (lf 7822230220957885309074) (lf 12617949348) (lf 65427854647335) (lf 3539303)) (node (lf 14966595743) (lf 4362477601) (lf 131957436039342) (lf 105563317338136)) (node (lf 99517145063557) (lf 13758931085) (lf 17249018049) (lf 116560312827956)))) (node (node (node (node (lf 11074084997) (lf 12885426234) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 62128917192721) (lf 3490053)) (node (node (lf 14026940553) (lf 16644964464) (lf 14026940553) (lf 14026940553)) (lf 12819226791) (lf 14832804045) (lf 3547567)) (node (lf 84628054144109948558278664) (lf 3557105689) (lf 7047258153) (lf 3187075)) (node (lf 106113677910173) (lf 1613893) (lf 958547) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 125357211287616) (lf 1630343) (lf 1630343)) (lf 92919941079177) (lf 102762974726246480931749908) (lf 3326231)) (node (lf 15944596496389) (lf 62126769446929) (lf 106390194929471083827036192) (lf 3391829)) (node (lf 32437673631771) (lf 33538661785629) (lf 7449976939) (lf 11543830572)) (node (lf 87650737709102135901454371) (lf 12027736546106338197510) (lf 140754200363224) (lf 116559507521576))) (node (node (node (lf 42334217805837) (lf 2031811) (lf 42334217805837) (lf 42334217805837)) (lf 11678343330) (lf 1777753) (lf 3211559)) (node (lf 86321931657349) (lf 8855234388183685070992) (lf 107598382910851810972958756) (lf 3539297)) (node (lf 103914654638229) (lf 69823216705583) (lf 15906676909) (lf 15436144742)) (node (lf 55528894341157) (lf 13826097346) (lf 14093889002893308969054) (lf 125355869110316))) (node (node (node (lf 1302663) (lf 126458065109076) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 6376104027) (lf 3408183)) (node (lf 10256524826167014998022) (lf 1499191) (lf 131407277777063) (lf 3539307)) (node (lf 12819095703) (lf 141300197744829) (lf 70926084202545) (lf 13892780056)) (node (lf 125906229502117) (lf 663631) (lf 141303956250849) (lf 131953475846196))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170c1d289a70ad61b9c30e86c3128a02d417c83510f56030c4d8c4730f19251622f843908de121444785dd091e0d443d5456b8a1a0e942d889a70ad6072448d87e703ae1f2c45e852d114222742a888ad8996136a2b5c5c308be1104423850d074a16c44d3887910c2138427284cb113a14a445085510fce0d3c17c88ad0bba02d444784850ad6273c2f884190f561afc0cb8944888314341d285b1134e218443c83df0ed217dc1a285c305f20bdc22f80b5039200a44b988ad0bba223c24289cd0d7e1b0c30b861d0d521b9c27084e50996227429685290f96228420c855107a21f9c026895b08821e324b9c45f074a16c43b488610a8e156427288a10dc61b9c30b861d0d521b0c21c846f111e1064247847307a21eac3c68973009a1f2a4d3c86110f20f7c418880305c616d445189b113b6277c3c6831f063a031c3e588470bee17042998897074a11bc44789a70dce187433b86c305e227340ef84850fce15844e049a78a5a22742998897099614344d384e10ac20d2416581c913820fec14249df93b6277623988a29337170428185070be6266a11ac23505e1276e40188a310f21da443085c30b8a17dc423831b063a0c3c4ecc7cb0f1a207429683c113af043422d4179874a146c27240b1816205e24eac0cd13a7123c4e649a78fce077c28689a709c2154426588a10a5222724e8c2670645273e27085a90879273623083a5087126c619689b1139717dc42349c986aa0c1a4e3c4730b8527160fa84ea938711ec2e149c1869217dc2ee49bf835205a24d9c10d0611267643c89b307920ef44ce49b3873e0e944d949bd8a4e13aa4ddc0c7087926e611189a8936f01840b349b585ae1662093c127048d26ce2748896936321e4430832b066a0ccc3d587e70ad615842ee49af8aba13aa35bc21b060d18361ec860d0d6d071614c81c504bd05e60bc814a8c8b1b7432249ad8b160f242b283bd0a1506c64cf81fb049613ac27683f500420ee20d1c1a3036126ae2908419079d26a6086830a91b70d1446d88ad915a17724d3c50d09b6139426581df03b21f8429687ac837706ec1f983de934b14bc105c6010b81081e10380090415268e0d782d5071d268629981fb0495237646e8446933f07ec1da84ec933b140c283899b854215da4ccc1090111265e3ce879b07bd265616380889327088c28242c985b60b240444991883e16320ddc5dd0ab20f7a0dcc1b900f206ea4c7c17d0961263610682231136132c2db84fa9317169c2f149899002076444a46c18e3a1b024c3c2cb12f5261614f824c930715a42c24967925e1632359c6b307b1194e07789668c431884329498183f20bea4bfc0e106a20be24bec83f0aae210a4bdc1e5048d184e31f83d90c261ae24bcc0e105f125de06c82f892eb0d444b9c2f905ee036445549458c2e25122cfc85f0ece0d442cf4971865a1e5a4b7c24d0382093a4b6c21f011125ae265894691ab235421e496981c6259e250844a92cb23541784963900216d4441496192aa1fdc2d887fa92bf17a42e1495d8aa21eb44adc1eb1235193e391864e92b30d3c4abc55b0bb925562d985b510f9254e0f8891a92a317cc2e0494f8aae13aa4a6c5f70b81252e23c89498bee170a4a3c8b709c1251636a84c0928707c448e49418dce1c343614937843e24da49fc295127b05d4044493b8bea20f249cc21b061524de1b38304926b0b1410f824c8cab189432a466d8e1a19b2499c2c5011124c62c684e5125f1c1c496c7230dc5167e2cf892b83ce0bda494c12f05f1249e1a282f6924b0bdc17c80d511c9248e26088fd91fa1afa490c0d505f1232e46586e2923f247c16582cf1085247e3e982d70fc524761a082f692370d3c17b45c78be6171a427c84f002d24662fb85c6922f1d5c43280888dcb1c74372482190421d2400b491583f20bda489c2d7049924463f685f71001243e2ef890d91d61b4a485c4e705ed242623585c2920f0d742f1490580ea0f6431487210d65240e24c844a920314942e048ff8d361b6e36e86da91fb1c8c36a48fb91d61c12470c0dd05f1235e0fc88e08e4b235c39246f18e3a1bc247cc0e911ef0d1417c48f5893211dc22548f38abe07d4478c53309d523be2478197097923b623c80e90896176417c48eb8e4e1c92474c2f705f2037445546ed8dda13ea473c5270a0923960f78203002d238e25385de91c313ac2eb82f68d031cac38e8680916322c421c48df8b9213a446ec3b107bd236e2ae83de91b3084427d48d78e4e1a4a33dc6250cf52356362867891a7035c22548d18392093a0d8c1b101111c4e38985ae85fb03bc17e46a58d4a18be03a86130c5d233e0e2822c919b0e7c21e46c58c421b120e1c2850502070c12f48cb8e461a52464c4790b85231e2dd84cb03ae084426e84fb0dc2231639386ec8cfb1c9c33e48c3802e08ac460c0ad061522fe0038011041122f629a85c0917705740ac805d028204fc45cc00300ea181c39086288c17000c304c60b0c1122de33b88b58e1a1b9a34ec6250d3922ce24f83de91631a54457c7230d7d22b624d83de8ceb000c1ec86090e361ad230cc6190ce919ce39186729157079c0fb8016915314ac111824c8b3f0bdc17c81f70883035400b44398872167c220456b89460f7a10ac2150ad613ea248c41509221302453c30f1001229618783170ee1) (q (ReplayFast.packedGroup 6 0x1a9408047f1862a0c5c3b6479b8f361e4419787968fab14943dcc4ed09d60fd41dc479b86620cf43e8477b84aa0c8a3acc5f30a5216fa3a9c3450bee17744a6838b0722163c3a8c29506e21d3e03c82de8c3f016c20d861e8e7f0b2c1c3473787f20fd4227472780a2029a391c0130e351c86009870a8e3b003446140178ec6005a38cc7590e311c5e39a87168e2b1d9c38a470d8e8e1c32385c74d0e151bfe3a186fe8e371d5c42746fd8ebe1bf237dc7370df51be63ae86f88de71da437946dd8e761b72367c73f0d9d0f7e3a983de8d231d44348439d807e0e7214cc03d05310f0620483c08d671d4c359410188020e5408043df8e9e0f7a00ac01507bd002e00583de8027004c1ef401790b6005a38cc851002d1c5e3bd80168e2b217c00b470d9016005a385c835002d1bfe3f880168dfb215c00b46fb8f36005a37cc855002d1bce43080168dbb1ee400b46cf8faa005a359c84b002d1a464248016873b0e7400b43dd87ba005a1cdc39b002d184634886108c971a44325463f8d2218fa001c6cf000518ee38d863a8d471c6c351469f8e421aca303c7210c0d006e34f801a8cd31a7c334466f8d3e19ba32ec71d0cb91aae38e86aa8cb71c8c32d46318e4618c2307c7230c1d1a1e39186868c3f1b7430f46158dba1852357c6dd0d5d18ce38686328c571c34315461b8e1a186a364c70d0e151aee38686f28d5b1c3435645458e4e1512241c727090506fe39381be8b5f1c642d7465d8e2e16ba32dc7150b5d151637c85448c6b1bfc2a246338dfa1512318c6fb0a89120e364848287d71aec1f541bf8cb606fa315c65d037d024e31980928c4718c4049461f8c6a024a03ac62b00e9006e311801a8c37186c00d46158c3e006a307c6150035000e30780028c23184400148bb866e22ea461c013118506c600581b0918f16c44e741bb873606ea2b9c513118d05e62d88178892f125c4ed42158b76085210bc035042d12b62028572877f100c2564101806e0efa019c033020103fe01980fe87730e6c1dc40598072016202bc03900ad10ae203842a8853101c21441158076045214cc299119d08ae01e822a845b00f411644b1881612c21dbc39b076d0eee1cd83ba8aef10342bb4579881a15e21e0c39d0781263e205898e945f15a4516c4cb09f518b631680748c0f181c0014a2b80a2091a15ec5850b1a159c15e89048d1f1a7c34746858e4e1a1249fc0a1127d1c4e08883088c931c9c389460988e213221b6c14500061824324436b86da020c1b5406b80aa285409d83fb004601aa514c5df144f129c22a4a2582260c22511c3f907f60a02510c10d08ad1c7e3b681d90f090fbe1f783f90b29195e2168674886710cc21b462780ea0674313871f0cad287e03d807906e11c0608584af08ad18b6380862c8ddb1c9c37644338b5210cc2704a1d820e1162284c40d081214224b6c309060e04244b64a1b86d20d9c0444a1983be074c3e14a1785aa24ca50ac055014d284e2d184dc9423129c22c4a0f83f613aa506c89d0b762072505c2cb0711171e29a85c69413112c44246b9868a0bd21ecc6b907b1281e2208884937716d44dd493d86160c2414f893c828f051c0594a05843e0c1a501c4a1089d280636b84c093ff01040e48246915b0e9445649fd894e11724fdc60313f311bc2e149f78c0222f24fac2d1058602224f9c19109812766233861691d311d446fc6030b8511163b4886113da110422285cd110a03a43c688a30bee211c47488b386421f2a222c80311461104442886110f222cc4f685f7108e11143b4831b063a0c3c4ec85c4916727b443c8861088222144598447114617dc23c88dd908e0c743c6464793da21e44308441110a22cc46f88dd0b7a228a312c6250c8d27be23a85c293db228c43c88610882221445989ed13de27c6235844a93df11142e149ed90c221e42208885114622cc4f446298c5201d24f5c3f513d311ac22349e7899613e24f2c31b0f95278e07482f88d7f071c1aa86be916f22dc17849e186a2277e07782f893b713241f684468ccb05f40a5461d8c3a19924d8c5f50b85269e190878c85231b1c34e837884b70a4412d499d84460c1a461c011015a230c185829f061124961f883ef0bb9236e1aa838a8883269c3b488610882225c46d85cd05ee24940fc878d0f960c8442385f7114525d61fb84ee91b7236c45148e58a4613aa46dc441112e269c43088790ed2170429985250a5e0f044ba8847068a236c17b82f911ca07fc056845d096201e4041818305be0e224bac441112e17042e185330f960c844d8494591fe1302220c4410a36147c45188a10f9615ae2f988bc8883110445189450ad6117c23085bf12e717d44474945914611044d380b50dcf17042e682f88c2f1064260456b914611041d285b1134e1da443085c10b8a17242e685f70be617d417b88471142223c0e484190ad6185c354899d113a132c27086e708e618743c686c3064210e43e5848f12ea1eaa455c1110615110622088a28dc7072417d46b58d6a0f6235fc251064515ae2d886bf0dc6273a220c9a70882211c2b585e90b9a17cc2fa85bd05f20bdc450888f016a106423088ab0f960c843c680e10f56065c2478923139922ae43c876910c222ac29680ad0782116a2b5c50d134e218443c83df0b8615ac2e882f905ee02d40e489728ad7) (ReplayFast.packedGroup 6 0x14a406187fd074a132c27086e90d8a10e4247846f0ff129a6265851309b909ee0688a69150609ec2e185c10a1a184c1a2835110861f4c3cc852f0a52030c41f88410996075c545c5b108de20f424789cd15130e94543c6c3116a1382309c5c104f6177417b82f9150a163c2ac84e700520e441048839002914fe37584e087d317742ac8a788157145c26980d114d20fa43f687eb0e421f342e185c10566143429f832b06961e4c061845f0fe61fbc23780ab0ff114fe2e0850d0b861f342ee8a8112c21fec0eb846f0ff20e9449843e994d22a0c2bd80d104f6170c2e0850d150a0cac1a283510fa61e64159881f018620dc419845f08de20f4055c191091e013420c84c10dbe1b6432a86250d9205640ae811f0b1a162c055813f02860fa4019853f0c252a162e085dd05ee0be427380290ac608241fe8011038203d418580b102cd2a0e3f488070ea709ec3a94a818aba28e63fa8a3894ff075c26e4a7d874a0f4253dc199031e1e8253cc80f002a002c009870c8a2f134c06885f70be6145c190884294e70c8440f4a57915e10e2526c30b053e070411545178bee134c0688a69100e244452b89cb0bee21042b48517106a118c539883f0b62132c526834f0fa60acc0eb855109ba29de4978586949b272c2fb82f705f2072405a8029149a294c1aa8309060e04440e0870a949b1ca4457892d149929d608984b108a929ce4e585f7108215a428b883508c6106453782f712360d443e98799056606442478a6594ca162a538c6db0e1d29be0f782030e1604445334a6d81b21c2a535c4630186123c21d4a5794d620d4231804d14ad29ae2fb81c905ee246c2eb87d314c6075c41f4a57906a17dc20c852114ae20fc2d883a512620f443e986a9069e22bc49682f9016a231a52bc8350bee106429088390a4a29642e2845114ae0c2c358820d0b9a19a417b823b03fe0acc3e94a6986420342533c30906160a7c1154a638a4a13aa530c35708810a860ff891a846f140c28382a10aed03463ba823701a128c605e80cf0ce9236e1a5816890af14bc2e042378b6a08dc17182ed0efe0c6c3bb88570ede170c2e0833303a611bc286878314c21e141d289310f1214a43c384cb09c21b8437586850cf60bc4066876b0696236c51849318566154420c893094c3170428688570ede074c199852f12021e243c382b308321e3417185b50ad2162c382871111d619ec52982f106aa03341c5834b0ed5296e1d284e0928b121c24683d892171c9452942378bee0c6c3bb40d18eea1dc411b87710b8214342e1845f08de1e0c48587890a5214bc3c387850b620e942658a5b09c21b8437488eb0d5e1b1436d80d10eee0d142ee858f07210346286877d0e661de43c683570b6e178c2f085710ade034431bc41b082228d2068c4ab074a16c41e8804b008e18b451a8637091a273421b84c1085e065c068490b8b8611bc3c185c10a1a106453189450f0a29843bb834512161772530c5c10a1a170c2378783083225143c289010f0e15ec530844094cb1c3c36d84c094c30dcc1ab8a60928b251452d858d125e05e2531c2b3057609ec3b74a5b8392075c48d876e928b151c2a885dd069e1dba11bc7730eea17dc3bb878d06ae17dc3bb85f30f120aec2fa8a610f0e25140e4823712360bec3b780b503ae296c3c24a618eee1e2415d878d0f0615a428b8a530e5a1b2420c858a928b17dc3bb85f30f120aec2fa87830832118453080b505f20cac1a8876b091e065c4a2837894c317d43c185f70be61e1c2308789083214843bb82bb0f1a1df4399877914b61e142d883a514be1c3c374872f0b1a162c46384e10a7e153c2b686c30b461ab42f183d1009628d252fc3a50b62118420c86af0d8a0f244e688c7087a0404243848d0dc2169435088eb0bc229762b3869e94b717d43c185f308c21e2420c877f0a4a171452a86c314b2114418582270b9a172437382f709d200a41cf871708720364247876a94b314944cd4a57877a0f241cf85c909d1295635686c90b1a162c2a3856509d2140c1cf83bd0791294e2db85690bc129463558708949f147c526c3a5118d292e2468a3490a3002c42844d389a62912524c8750bba291e2ac884892af0d244ab48498016212242dc8751276216a522c3190f1528d625484ab1209134e3f88319146906fe12a84d3037d0ac6158805b04f11c8e432834912761c8a521c7d90fc61564430c00b10c1290600986f8947f10bc21d4a3d939627b251dc7f50bba156451cc0150026002c37f4a37802a004c005870a8e431fb448887f50692270449d8561002a004c37f427b869e1774390839104f6246a390c5dd0ac220e449d80150e4128d617f87770bee215c3a983110ee128ce33c86210ce21a140ae805b0ef622ea518c34b0bba0c9409e816502ce008c1fe801301f1215e3bf834910ad276e07580d90e29273e2a88178935707ac17b46438d5a190a42bc93b10ad19ae4bb871884b310544824003800619ac12c493b8bba158400548cf84ae19d2461c5f3117314a42e0486180260054367485f83920bda42dc5dd0ac2212242bc5dd0ac2215600a80130e2d214600a80131041213e026846713551c8e2ee85610c1f005439141d5819601741d3804703aa183a425c48106d9212600a80130e2920d62fb893a9017094c45c45738b6215442b946a58802))) (q (ReplayFast.packedGroup 6 0x1e54075870c8d970ffc20086cb14a20f3a56dc6ad0d8529b61a68a6c95b30c64190880694db0bdc17c802903d629b256bca1b07152b5636086e509ca136c0e485a905ea02d421e46818d02294a519c14314652b4e3d280d90df92b46217843c94ff133453f4acf85d610bc32d46b5899a136a1b1c6b5099e182a131c69f06c6098c4824acd844e14121d7c1ff1239076e49688af075e076c4634acb86ba1782564c5670bc12b1e1a183410f212b163d080d901d61c62561c3ff080a1612560c86910a61d6c4824abf8bba15741504abd868a17742ac82a08ccf0e44333838a9577153c2a484d907b2184421780b908792ae62b0860f90ca183a42ac77f00162152558c39f09dd29065588a40956f28dc2ac8842956b156c2b08a5c9563155c2ae8a5d90e200540058a5c9483224c4358559002a002c5204aad94f215843e7436585660aec3e9436386ca0d8c3144a9f81b203ac41048558efe2152542c1950981184e2c68613083e18a2530c1c1060d297e06c80eb0e2d2976009801694b30d141a887988d970ffc202858a8c1b0d3c1a88790882b105424684ba892b18343658494890710b40a1848b08fe120a525c397072610f223fc42d08fe10ea519c42d090e12a42414a19880a100c2ef475389562a7a309c58d0b0e105452e429186be098e2b685e0815702ac3e4826305221fc43d842a18f7a2862148c2630f620a443da87530eda0c4c3d742918bee1fc43da426d83fa0bd2131c7bd0f7e1db43d982630f5e292c14887c70be617042e186130a1a14bc2948ab50f861f142d883a509960a8445883510f1e28cc530826c9467117c21c846f091e1f02458c5f30b8214bc2ee82f705f2156c2ac8029002a0822136c6c70d861a7445a837909b613841368a5e8543066451942918f66098c3d787bf0eda15ec14885c10c262ad452c878f031e22c42d887c305421102458c2630f5e2ad42e185c1116228ca52fc7ad0392246a52cc7bd06a22a1417c895b12762ab2458c45f0f7e1db4220819914961ce452c46138c261ed2148ca4b0f6e1ce43dd87b30bee17d43da87c10f962ad40cc846306ae106414885a10b621f0c15088b10b890a462fb87b50bea1f043e5819908c62ad452587390522171452cc2a10f86297c55842a186ae14943e2896b0e621a741bc82b705421eb2525c0b501860be41a8878e852317dc3da8ab50bea1f0420c87cb0332118c1ab87b70e721eec14885ad14be1f0c458c8b10f8a14544b585690e621cbc396869d0d1e1b6c3648379064612fc2608a4b0b0922c62de85f50f8217dc3da87bd0e762964228830b0b9a172417b86e7044e13a410181ff073e0e6c3d680d9056e1e3c1bc848f1161297e2d485ad08320d5c23181990f6e1ce43dd83a50a36297c4b587310e521cbc34e868f115e24b436d83790646273426d84bf14970afc15685411495297e28d83a50b5210641ab846303321edc39c87bb156e0de415b87ad123607242708a5f0dd12ade2d285ad0d261a5c34288eb0d560c8c19285e30bc20f441e4828b02de01243524ab586560cbc1988ab385ee0be43d6878f005203644ad86dc852317d43e085f70f6a1f2c1ab873915621f0c2de85f70f6a17342e482f709d207fc1cf87ad087a0adc1484ab188320d5c1d2851b087a1af436386c3115e23ac34e86ad0daa25ac1bc83c9097e0afc15684ab0d492abe2a786b4955b036436e42638f7e1db41318aa7863a1ed2532c55709d12866005801500261b724b5c35714a5098e17180c70b6a1ef439d85f70b8214345328a910f5a098c3e389a50a521f0c50c87c5074a25ac17842638bee170c1318a3388de1f02390c3a50e420bc2131c2e30bee170c532873b0f7a2a443d6845f018e16d43db87390f76106455382a705560e441c7834b06aa1e3c2478191098228cc36982f10d0a098c1914aa785c617dc2e085c314ca1cec3de8a910f5a106422f850d018e16d455387050e2223ac33d82f1143224043e287cb0ad2294c26983550f1e0d2c1c54aa78b1a162c2a887c313da24042b487c495230d245494a658f7a1cec195833307160e4454887ac8ccf0da416444d38322123c20c8a648157134c0558667154d2aae18f878a955315a42db85de954f1e2c552c31f1001160625f85810bc92a8e2a484cd09b92a86216848708752a7e1b085e2936f21d42ae88488ccf1e2c333834506422112333c78b0cce21d4424881b0bba216c2ae8321108a0be417b8029041226dc00880f48ccf206c43a878b11062a7442283450bfa17ec17c82f7111a227c0e4802908c62a7c3f282b3109226dc3d480f50322123c056830b041a148402684190476130436d8666936f1d9c43a89db03820c1c1858a1b016226da54fc34505f20bdc014876710ea256c38a80ad0b921c741858309109208a41c08a1b00c7018c0e14a9d86421e2a54dc56914a62a6647d8586952f0a8c2bb40d18b9213aa055c4d301561e0440880d1063e1fda307c00b0c1d03463c080d1064220ec309c3450c2503462fb8321107502ae26980d1063e02aa54ac141064d2a4e1c8838b15230da44fa4a8f88a20c2a546c30715070d545294a37907228da53ac46f10791c8633c86c51375145e53a845a84f723ac52940ab89a6034428b80ab04f61ffc51d83210fda1c844d2834b0f9a170c2e089610ff61e4c0eb845f0a1a) (q (ReplayFast.packedGroup 6 0x20b42f480fb103e246441386e70b8a1434292852d10521ecc190831b0eea1fac58f87d103ae24c41cf83a5104a03a45848448963f246c0fe895b069e24844104b1d879213e446286a696371a8c557c549155d2c6620c84cb0a9e0e8c460892f09b52c5e13d8704962328d435283a307912c3e378872b14a52c36394872f0e5a24b435786c909c20f442c581c900820a9c1234aff889a112c24f83ba95fb039c2268afb804204da577c45f08ce275c3ba4259883e0962468c8d109c1214607d881f10a220b44e38775064222f43d94ad78b32164414b857894d307645344a31890e12345184943805a0ee2428c5c310a222c6239877490a3250c3d980fb103e214415b87d115ae254c3f5485192861ecc45887eb15c220ac28a8919104e106407d881f0be21b9c2e085c30a66117c41489c70eea2bbc2c58707125a242441284d3115a1e5c2a3835110a122c656b88b095df250c3d98ae1161e20aa570c52d0b812b5e07d831d103d2a1e20c85210b15260e23084c0928703ec40f89c7161903ee2fb80fb1163271c3ba40fb929a17dc2e1890908be20944588547130620a4543853501f620b4402855106261f444a187ea950f20944c18829074a045c4a6850d0bee246441387b306320c7c02688050fd62bf41a282f705f217744288029090a03d44e6871d0d8614a43568a869307045c4c1894c916317dc4848825022e25344588829130714cc3d98319063e20143f5834515f62b82458c5f70b86117c4a6850d1232209c37388b10a6a14b4416882b0832260c45648b1874a25342868919104e1b9c41187b3063e01343f58afd068a0bdc0e484e5132a1ba424286af11622a1e1e884191059260e3728709106223062f5898290a3208c42885dc81f725342998829074a14b441584cb0a1a246441386e715fa23043f580fb06960d243cb87d1091e077c54389cc81f72bf44a685331052246441384670a6a20b420c85f710461d2449987970322123c4e686c10dae2bbc26040f781ee001c07d493395fe2b5c50d819f12660e2257fc1ab05aa0e42460c34505ee0be412088c116012bf605a80c715fd2bee1a582f711ee07bc54f4aef8bd620c2428c4a310a129ce26d8a67928210da4f7c5f513dd24662fa89f891af14cc2e046e791ae1ecc4178b170eea2c6457788250b6220a437385f515fa2bea373cb1915de20942d888290dce246454f8797105e2c5c3ba8b11105a235c3d9882708c629cc53383af0b82240441887d10a1a20ac2f582b30ad2134a533cb1714ce1dd2539c82f162e1dd446b87b30bee29ca58cc7eb11ae1ecc58b831f0ee92c4658b8b110ee92c5e48c86e7162e1fac2da882501ce035c4104b1792321b9c07280d510412c464178b11104a16c44148b158be6215a588c8d70f662bbc18f87ea95df246437380dd01e2208248cc82f162a209458888310bee207c2fa88270be620b448c85e911ae1ecc373841915de20ac29288290b661fac0748b0c95df235c3d982bb123214342ce859b0ad2162c38288c511d60c5427d85e115de201258acb110be620b446b87b30bee207c15d88310bea209c48c85e90a1a1b9c05a85b50b621fac41481ef0a4a0bdc41583510bae15a420c84610f2e13bc2c5848f073e295c3834b11921220942da85b10fd620a40f782f7121220942da87eb001200443738351138e03d2538c48f083211842f8819714e12bf61a28a7292332bf43ba8919103e2c4437388d70f6603a418d87ea9623002441285b50b621fac41481ef0f71246657e8775123220942da85b10fd620a41a28b0783de0bda48cc82f08f2246257ec82f11ae1ecc19085c10bee207a533c81f11ae2c1a2a0c5f50a8128a61a2891491af20bc373874911ae143429685330a6a20ac414882d078216cc2d887eb104a0374078882112b61f442a8846b0b36170c2f485f51062209c2b484190b0a1c144758a2891af171446b88290b6211ac41248d78b821b9c46b87eb0b6a20942fb881f01a200a40f4882101ae0c743ba46e795fa20942da85b1105e1fac41486e7105e299c58884730b892c4e2ab81bb09d12c463ba8afd104a16d43f588f714e52c3e2b4883094cf2bf441285b50fd623dc40f8a67161b0c843ba4a6795fa20942da87eb14ce23dc40f4a6795fa20942d88829105e149411785b50fd60c5440282fb040607bc410810514cd1b9e3d985330dcd2bee4118afb10a2126c2ee4b0183ee079c4104afd90462c0457e4a71898229c42c64b0985f217642e14b01905e2c0441485b30fd62c2422583f3077600b42e185d905e92c2e35686d8961311ac4174b0786421eca582c46b08aa116c581c18109612bf657e844e95f7208c57d4b0190462bf4411844f0762214257fc8f70fd52bf624f885095f71574428494f8a62253a57cc3790b1a1b2434c4af794da1f4a57ac46b08a92bce51c831b054126562d883a50a3e27344a084e485b30b644ca4af1805203d2577c20d13912bb627d85a914d52936526830895d705cc08a4ae9888e112c01583ba9333286c18383090452266253fc54d14fd23ee47d858495cf118421c8aa107422412325c2d306820e422dfc34305f1150623785be828b0c8c1928541028a192c1ec490f921e12ea572c793068e1f32571c9fb11112b8629282f705f2080c38e80f495bf1e444bb86ce95a71e940758ad295bb) (ReplayFast.packedGroup 6 0x17a418b835d14a61cb435d8b67041a17d441a8b0508ce10645dd85b1074a2c32155c56b114a1c942f48bdf16f620d44a987d316c20aac15c89f10e1624ac0f385d714b203ec5d1880706ba064423385b9106e1d2c4198551140212443a48a350ace095c26685e10c661cb2500c6d30dae23ac3558a7c93e315ac5ef883508322dec40385b90bd222945d68bc90a3615445e985d914b228045dd80dd13e128060c884670b62123c5e18a0097a70be417b897711c202d40e48bdd1776274c4a0c94102f12d862b58bdf114a1c9441a841916f6201c2dc85e916c21c2c5d68bc90a3615442c687050e1223ac35580fb14fb146c20c8467100e16e441b874b10660d7452982910ea617842f18bc70ace14b458f8b111776012453e4bad914a15ac5ef841908ce17a45bd873503f22eb417b82fb17ba175c06e80ad14c62eec1e08bc7091e11742b484a7121d2d862dc85e91256079c2eb80fb06ba2d845d1c8f117912d8628d855115362a645e385650a5a0874282472597be2dec18b8bd30bea2efc5c787251792146c4a98b610f9e154419e8be08e4b17a45ef82f70656175c1a78a6316c203ec5e3896b0e4a2e8a5e9c31717be07e40f88bc916c21f3c28d855117a62f8c2fa8bbe97c72f7c5bd8be197222ee25efc819062e210a5eec795062e1e625edc2570a8905ee0bd836e97b3044422e4bd78836066c2604bd588360f425e9c32b067a2e2a5e8c3a3075219d239ac74d0e8e0c5c39a4bcf90721dfc18b880e979b0e942d884e097970c2c0bf830697632ec439a4b6583061172452cb65114a1dda5e4c83f062e2052418c3a5023a046441845798af2165a5c9c7a301d62e4a5e3c841062e205a5e2c7fd0626205a5e1c6e50d820e940618aba97832e343594bbf90260c5c41e4bbd874a1064418c83113992eee408831710752ee62f8819908322be25dbc55103be22dc5ba4bb58a360e9436086e515760bbc0bc48ad8b6222b25d9c3490edd2ec60068005001e2dba5d7c03b007a0c2a5d6c0d905f51b8e28884cb074a1b0437289cd09c202d43714bab8492007c1264ba9859a01440f9824e974f1fe418e883c974b15945a14ba386ae06641bc4b7796ee1fda5d0c7fd173f0c744204b9d84461414183830b173705fc1514b99841a2d9a2b8c7fb063a20fa1adc5b706b615c42f04b9783ce07dc3794b8d81d62e325cac8891217242c1bc4b938df203643d14b9186ae03ea5c7c79506a22e2a5c6c1f705e92e2e3ca897705ee0be40f38adc971320ec15b87da970f0c745c2c5f70be6210a2ffc5ff0c06210a5c1c5f70e152e062fb883a96ff0d745294b7d8896111c06e839a96c30c5c5b04b7b908e0c5c40e4b7990220c4c3fb4b77863a20ea5bac4cb0a1e1372452c8a50ee51f462db87d096e7210c18e87fe96e31fd4189880e96cb2d8c5b2880696c70c745b14b6f8dfe0c743854b6d81fa061c08f4b6b90320c4c3ff4b6985ca0d741804b678996143c27d4b658fda0c4c3bb4b63914a1fa25b0c7cf056e20621cbc397072610fa5afc345105e0d5c42241bb8aae06ec277490388d2240a5aec36909612d6e113830a96b3016409c4b57826a007409c4b558a020f025a9cb510f6a0c743b64b5186360c7c3bb4b4f969a1ed418787b0969b0c6c18888069697092404e824a969303340608780968f2a5c1834b45951e141a5a1c2230a5a14125a0c1fb03d20e742834b3f8a5a17141118a8f044614b4283499b8bba16f44cd4b3d8a5a171259dc46909322ba2523c875148d2ce6042808706e125d61fe8974966f0cdc1924abb887a16a426d44d989b22aec216843c966b106425d4363899a0d8a599c2d5058a286c0448b3182120c32597c10d08da116a244c489095212ea596c13b02e604da595c0fb105d2ca629184e8964306ac5904b2783f2253a087c10f06192c9650d83069643067c0444b1f88d61712581c187071d2c0603d805695df11ac2e2852d07822c12486c5e3121a12f254cca990bc129462c68a5107a12b6e29985c4953f14942e247978356067c50d879695130e240d58a1a945f132c54449e78ada159c48248cb803a00a412548b188321454460485191960de2151c2a306dd20c656d83d0905b0e841e4482788b20c2c14f818306dd208628785b70ad2279a3e8c50f145d1ece0fe88208f2f27d41c44749883212fa387c45b08aa060405681148dcf116c5818af481f7214441885f3105a17a407d881f1232209c3a48b21105622c428683c108321c3c4028315062e0d6418787b30eea1fac29988290dce2c7c3e846e78ad21b9c15b85510b161c1438388eb125a179445684a715ea2092387c91901f6207c42885e90be620b4590882b1162143441384190e920f042de88310ad22bbc22d810d02221dd40cc8321063a1ecc3f58b0112360bdc3e88351056e1e5c2c584d30e1e209436d8af5094e12fa458c0fb103e17145928805153e1fac18e88b0964b0c5c4584a9f964220ac07d85c5103e2a7c183830b02fe0dbc2398111052a1dd419087b31602092254fc0fb103e2a7c3d9832111612a7e42885f3105a145422f88310ad217a407d881f1232209c10d8a9f0f2e11cc2358775104a134c15b89530fa12a7e1a88a9f05f12c8642880fb103e208c59085bd13361144239877506420c5c3d988051647088c1854943928613a2590c8510be6)))) (q (q (ReplayFast.packedGroup 6 0x132c58c83a509b227344f8843d163a23042c5842f0802152414385df128a28d425584b50c7e012401983d10c86047a3aec0c70a2a15a42db84f30832119c2f5875d10d62f0c1e085a9161a1e8c0c8848f098210e448786d30dbe129c462862508ba13e407e83c5023d1bd628a85690832119c2f586c30d821ab445a86c90dae162c15386f50eba21ac4e4819117752726435875d0982123c5dd46f589960e944e445718dda14542b485b7119a0dd418e841908ce12442f584b3022e2ec42b885b315de20ec1d289f10de927261e889ff09c11bd62f58a8c89b316cc3838709115e24b435584d917691bb628a8569119a106424885eb0a6622ac5d186f5054e162c4e486ec8deb09245d581e916dd1bb62b485b70bd61c1447585e0861b03f408f4021919a0dd42488aed061a2e8c24888cd06ea2bb418688ab0a662c7c28a831d0832119c41d80c70b6a00845b781e90f710c3618e85eb0dda1bd4186894d107d1bb62b485b700761d741828b6706aa2c3a186c515063a106423386f510d620fc37682d5058a286c044811306191bd627983c10a2a15a42db831d0832119c2598bad16ce1bbc37a8aef125a1abc41d84d911591bb627983c1096620fc577886b0ad216dc2f5895510fa2f0c2d484fb0de21cac2ef85e1094e0d5422a85bd071e061c3768bba978721ac5358bbb961a1e8a576c5690b6e233424885eb0d7a23ac4e485e0919b106424885eb007a088c10d83c106ee16dc2b4851515da14cc5dd88cd0d7a1b0c47586c91182151c2ef8a0f094e2f645b748cd86ea0c745dd849115da235c259803d15de2e042da80c70a660ddc28a82230782086c106841908ce00845b7811117b20c240c184b0804315a42db85eb03f6233427d88c50e0a23042c58547054e008427848cd8b52233427646ed891e29ac26085a90dda1b4a5ddcaed174714cc4a64aed86ee14542b485b7007a08341ba831d0832119c24885eb09662e8c435883f161a2bbc3d1895510fa064424784c10da61b5446288af15d92e8e1bb8491044600f41e0820d06ea2e8c5d6c51b063a106423385eb096616dc2b48b4716ce1bbc37a88c5115e24b435786db0e0a230426c872303222bbc5d4c865161a1e7a391c41909821d2424284a715ea2e0439187da89b3132c2d9851b018e0e945258b1d07a2231c01b840109b12e8e1ba85b30a361244111803d041a0c7420c8467096620cc3a58837174216dc2b48b6715de1bbc37a883b115e24b435780c7074a22b41e888c709b301140e884d893272ea44e24935926a087c1628993003e09221bbcba3092212cc2bd875f17422bbc43f8bad112214cc1bb4bad90da1d7c20c84670bd61cd458687a497472cfc2484b478aa22c6c49788c0944b14341ba8117144a25345a94a258a2a1434248857b06ed264e03d805712690dde1bb82231325271650d8a2501110dde1bb8993929a2e822c0cb4b00ae092a1bacb61092215ec3d783750a1a14543fe822306ef2d1c4c94375938a1fec1ba85b70ad212445b087af0fea1d0c20c84670bd612cc57787f712c20e9439a89f10f262c345d187ec86eb27143fd849116c21ebc3a087ef0fe6106423385eb0ffa14b44c98b1f0aca1fdc08d86d70e121cac2e0858b0b0a24441568375057e0ddc2a4854f146a1602010c021049d27165b087af11ae24444e28373083212442f5857b17762e845d688c0938b12445b087af11ae24441b9857b138a2e845ddc223168e2d0a4e2c54716c21ebc46b8533122210642f58569138a1f3415b858b175b1c144758ba392d603ea5b0c321063e1fb44a6831f06421fb4290804d045e106423384910bd615ec48885c317461ff448087fb14722d845dd830704522eb42b085d107120e2c05082de975b119c5b187930e6a2eb25ddc7f50e860d9c1b48a1b1776151c2a887cd069227d40314b618fea1d0c15382b316c21f341b38a1b069215840314bbb883217ac52883a5175b11ac3fb4ba3845e15ec279853912121fdc2b485210832119c2f58a3915022d8c3c98191091e134c2608b6117331b4c5b8c35504f52d8e1a584a30bb92d8615382b307120d243e64b1b8b66077c2a88b74961b17dc1a5893294170d245054aef963e11ac29683c10a2d12462488a7d90020c4c40d4491822e22944a6841908ce0e545b88117114a17ac259850d0a6614b45e285b70ad229f41898747102a2bbc2d98b79074a1cd44f887950bee0d2c541849094fb0e542968bc50ad216dc299850d0832119c08b8b6316e222942f584b30e861fec577896116f20e9439a89110f260d2c24883551403294c4f8c4cb0e5a2c3435d8b9889230e241c582c516410e561ca87e906321eba1cac313063e1ec2155c56b114a2dec5ef82ab11ae2f244fc8bbf08ce10642f5890917761cd45c78bdd062e0d444958977072a1c2a155c8a5055612445e4853313e2175c50749f183ee0bda248c8a5055617a42b58bdf01f6124429685c508be17d45df8419072a1cd458f8bba8e6b064424789230e490e565c7831707291c9606189d2872b2f7452c8b8c82370e942d884190a361aac36086e507a20f2408d83950802040455d8aa1163512465e38735078215ac5ef85e916f62294248880712d61cbc36d85f5171e2efc582819108ce10645dd8633891e1302248cb7b178e132c2b58bdf0ad216dc39a83c10a36) (q (ReplayFast.packedGroup 6 0x9f6140827d0a8e072426e4a3f8af6289428d87c2946b158400a4a2b8ffe294c3fe4a258a42147c44949ff893e29e20edc0c70875031606281da8ea302e451f43e987d2277c40843e9829a25dc17c8add160e20545c587b107d2206417b80eb13fe1f3c3a881ad1026207450cc5eb13cd284e2b48a768ea30fa40a682f705f22e2c07589ff14260e443a8838a942717dc40d49e78b620e9449843e98bf6279c1f44a038a5e13a24ffc0d903d61c324f3c4a314f120161ac835710091c3e5e58307038e0a6c1b7411588aa1c3c0c08aff000e04524e4c0550265098e2dc8262934307e4537493183ae24c24b5c46112d5266e2d98a6884c7286413142bd95860af21cbc39715cd184e2f586128dc716c437149938b622b52269c46509a524c6290893087270e4c5e8496b8a362ef231bc4030c6d255e2d88aba92ab16cc5da4797868e1e5a4a2c40513cd09661ff8258927b100c51a473588ca1cd2004c0090f7124d611780aa8c3f065430f48cd975e24f2456c527168121862fd8abc837f0ba40df471d800e1c7226cc2cd09b1212628888ac906316e45b442ab822e0aaa352c5ed12d500de01b86a4905f2ad4521475d954a1f223abc55716511c8e5638ae48deb038452f46ed8bf6255a36cc7d910c1190e43a88488bab00f45aa43c1807e0f022b8c3451625134602989a1049e0a4c116449181ca07dc17d442b8dc213821bac09b00b10cb62d983a903c61382186c32d01f504764bb892b171a1bca08cc3ed085502de265851109b901461a282f9061602d41864033804220bc028802106ea124455287c9016e225418e88450bd615ec08b8033113604642db85691552083410d87310e5e1cb433d868f0d5e1b6c35d86c909a2119c20c85150e92230408e854715620f42268c2e3039207ec0fa87150fca0444199830906aa0c9409e80b3016a0bc42ce851509f501461ba802109222a943e480b7112a1d9c18e88450bd615ec08b84a70066046410d805103f615c2028c021154a1f2424885eb06ea0c7442280b7112a045c2bd80330232087c43a8767138a045c248802106ea21d42538aa50f9202dc44a831d108a0b542bd80330bd6046410d8051049e1d9c5aa8bd90e2a1064286808b041a226c2b485b710e61d9442e85d5076a13bc2a388c10e0a231447584fb0522134451a83e1109117560108aa50f92124425985eb06ea0c7442280b7112a045c2bd80330232086c25382d500a2093c3b38b5508fa1152028c76700a215c61e08bd90e29046644d82e310ea1d9c08c86b703d20d5450d81c714a60b541288731048e1a3c04a832306560ccc3f285458abe0a1208cc8ab10ea1d9c38a81fb164a0b545154033844600ca05bc8730eca217418e8845022e106428d8119094e15c4279882f016e1f9416585d4816f15440ef84ab0952146c20c84670b6617ac17183330a8a02dc2c2858d0ada0ae45888a350d52190c1d1892d099e137a05bc5b30e221c1c33d892d05e2137427280b7099e2f422a2c5510ace133455182570a8a1b82321c55103be146c2d986b10d5219ec49682f11546139405b8bd08bab045c20c851b094e15c411188ab08ce21d43b3857b105e0b8c32187150d6e07944c3835514360d9c0e38041012a026c12885770a160ef41e786a70d0a0ca4191813d06560cd414283910f5217540b34643844621d43b384d9164915c626a88750ece15ec44d83c10a6e2d1c5ec89350fca0b2c1e2821b13261c5208cc51b083213542f5857b02321cb435d86c90ae2226c29b8569168e26342c587e5054e177e45583c48ae3119c28d872f0d5e106436d8749023a0f441d28883079e0ef41cf81910f520c74422857b1406036c2b880ed81da1c522b8c2230d6e0d9c2bb850a8233146c20c846710ea1d9c18e88450bd604643f282cb105e0b8c554889b044615c41aa8a1b0bca159445584d90e2a07944c3850b038e010404a809b077a09441e786a70d561a1436b8323065212ec1a48335027a12140b387a88ae317ac554899d113514161d2843c823320bc2a881df0a36106423385b30bd60b8c19985710e92046428282f106aa19dc2f188b5142515c619982e30aa2077c28d85b30dbe1b5436b867b125a2ed417884e5110602d4060839f14061ea2282c2e3063a21140c3819102321ea4178867706961b241c382a70b1913660f98a2a878b2eac12481e50e290dd601088008067149c49a85770a090086248811716c20dd40108b530066289439d841908ce17ac08b894d0bee14943e283c112121efc06385b509b202ac0c38abf06961e3c24783c50981136620c84670bd612141e284c103221e3c25182a0878b15a42db841908ce17ac36986df0daa1b6446288eb0c4a22bc36484390876162c2d482a714a6243c27c8355094e0f141c78b6d08b900ce08b8b530af600cc2798539129900ce3e18033022e2d4c1bbc5f71211046e235851680671f1428d811716a61ef439d841908ce17ac3df87350f1e25342fb834b0b86046c36b870900660ddc242899b0a8e163405582a715110dde2338831098100ce5aa8a8e80430ddc4668375092212cc01086ed0ae200cc2358aef050f00ec01f845a80671454279831d0832119c2f5895500661d5c43e8b8117520f045a381910fb61c8c5cc8a0a806700d428a85690b6e106423382ff0bd6031c37a8a4b0eba) (ReplayFast.packedGroup 6 0x860108a6e915b008450b4571804215c243cc021146921d60108b32837700840dd487180422c32436c021138921ae01089328f2f00843cb486780422c82432c021152520e60108b12904700844cc42d980420b62333c0210ccd203e0108a908017008400540138042004a3fac02112751f6601089f4802b008400a47218042286a2f2c021127d125e010896c881b008446642c980420b220d1c02103450226010808887b717dc4f643c586660bc20d8c4a70bc9057e1e287e4810f16e4043881b0b6e226c18f87c90446045c2d285a70b36057c063872108ca22ac0d8889507b61b1c33d831d108a17f4595840d05e2077c24b440d86560ccc20687e48363149c0d8472182be031c2dc8087103616dc44d831f0f92088c08b85a50b4e166c446846311561fd444f852b16560c7442282d7078a09240d887e503922254199872082bf16e4043881b0b6e226c18f87c90446045c17688830fb211a424c84471156190c1d8815f0bfa0c7442247d98b6e16e4043881b11360c7c3e487d9101e1fd444f480f844614ac5a247f5810e1acc44647d9810e223404385b9103616dc44d831f0f92088c44188ab022e0bb418e88450d66227c29585fb05ae06c44548bab00ae2bfc04d80f30f7b0d2c1c8479d888e00ac225458f893e190a043c5b70f3a163c2378889063e1f1417687bd0066021a3dec5b70f3a25345cf479d8b1e11bc3ce852d0b822e1c3ce852d129a0bb418e8033107906c645681b10b011e7618f87c10f3a1f1c294820b154d1e7618f858f08d61efc22f85a50b46166c2f58419063a1ed42fb894d0a1a14241ed83a50e6a1b0c3c788b509b6151c5b182a08b1f26c42db831f0b1e1f143ce85c711311e762db858f0d6622222cbc5f71081163e2cb831f0b1d1dfe04f80a50499165e08b8597167a27ec5a946b385da00ca2cbc2ed063e2cf401987c08b1f2cf43ac87c68a1314b429287c28a070e0c18444f58a3a137224bc7e50692103642d840b8936190a0afc903167600ac1fa849701e6057c2ee44098942127c4cb43db874a26ea043c89b0a6a2262010c02110ea21e42db85b910da0f6c407402190ea10242058021010b11cc22a407d909224bc2c2402189ea17d4433877f0812102c57a886510f201f404388390bda021420685690a2a140c5ec802112a61f6415b84d30f3a0d444958bc08a07021c5e7440d88120214206850289eb1dfc042850910ce13d4570886c8a131024205858e89eb01f420c85150812102c57a886508c621e42b48087107217b404288d710d616c41d289f10d4a208a043c879010a01f4204840b0bee2b84436882315ea27ec4e3886511ae2534433877f08c621ac28684190b6214241aa80871416203c3ec84f5168e1fd2284c07d10f217dc0428ae110da15a4204840b15ea27ec4328867074a17ac20c8a00855b0afc15685490a9e24f2281c86d0a5a140a20fc41f150913d60428345125610242058bd905f2165c17b440783ee1642042c0850f790f6e04287bd044614b42844085810a21d2043c35d10f1021604287f509ea17dc18d8838810b13d42f4807d07b621c441c82bb010a0cac043886d06a217d44cb886710f2208c0cb83571215021e0428087069e1f62043c40710d601f427a85e90812102c2fa886715ea279c4324085845e021c0428407154a0bdc58382f9040629da042c6b310e220e41178a89010e021417b82f9005208240e08a788d6710242058aa505ee2f643594aa590e220e4544c315101d29de1158a7690e317dc27a459181ca0bd22c7c46f08a913d627a89f910cd13de1a2839089eb13d44078319157513d655e87f500fa102420585c10b86143457a8bd908e621943bf8321107221e42f584f510d6279c3ec86b3123913d603e85eb07b6101c1d7886d0fb215a415984d3132e0d0c2df82f7160e165a25cc3571655101e2928a8880fb21d403e8839080e27ec433440790e221d420684070b1e01f441c86010b2214d43de8abf10d6165416987d903ae14a443684cb054e1434204840b07b62a943bf8467009a2bd443285b1074a0c7c27087f50dc21bac37488eb0c4a19a435786c504760f34392820d042213dc27a8997101e16fc43c8307061602d41aa80fd139a178425c811e954b21d4438807d10720b7630089c680fb0dcc43a887107b62ad429a85290f7a2bcc18a880f10ea163c438808700fa101c20685f30b2a0b741a78aa4956b21d42c78871080e103455a4abf90e221d420684070b1e14bc55ac5f30b212ac607489808d6707ac0fe86b2951b0d1417b8af105f1190607085be8b1f163c43a459780521aca2c7ca41151a151c4388ab50be6165c2c7852910da2ac455f85d10b86117c26a822f0812021c042840b05ee0be4014820903820c1c185836f024a0e443bf8187009a2bd402888650c8224b44244abf8fea2af618f8abb8b8611cc3bf4ab1901e2ac418887f49563203c558831510712ac62f9834516720e222cbc5f3045e021c03e8407081a165c4a682dc954b0bdc0fe81eb05f21c743594a8d951a1ef2547c0e905f52a3643a856b10e12a26204840d0a0529e61b7830694ef0c2c05686b294df128c00a49678a3610644b348f183d223c2534c1790a361b9438484190b09284e5098b7494bf089c1834a4b8622206a2bbcb4d0fda0c543f44297852e15da521c0c70f15))) (q (q (ReplayFast.packedGroup 6 0x2d762f7884496ab128c51c4b4d86ba207a5a0c3a50fbd2cee10181ef0db92c3658688829673014c57f4b3595fe00b42264445888a27b2599c5690832154403e4b2196522c845924b2980a603a417d81f915fd2c96074813705f6124401d81e707361132387c21b0e1d2c8606a8105026d2c660738714927f01fc040836f127d2c4e00583b8962303a4508cb090895209e1de88210de21cac5088aa8803f007c4134b0f821a277422d8b5b01aa03941ce4afd821a27745ad8af086770cc419d4827821a209c1844af38f920c6c40049dd821a04dc09a809b0819007e4ee8473003d197e0f381f70e31007e00f888c842f181c32f821693fb079c0fb870a8fd7079c0fb871a803f211400f8af2845310c44b1401f8452007c3f5810d0782117c18483550f5227f44f24a678bde17841ad856f1279279624781970bde24323f5c10d0fd6034c06f830b04361c523f5c3c1021a2ebc184830b13ca0a7c099805516ca022200fc01f0fd6228c00fcafd08e6007a51ac4cb074a299c270401f911a28c42398af3146a08a44bf87a9091e007a586c5b11129007e4bf87a9032e226c3b2885d10e617bc22f8b0d021a0c2c1848b2b053e0d541b7822b003e06f44ad80b50fca0abc1bc86930d2a1a6c475864f0db60d6c5eb88ba961b0cac17c82f7024a293257ec47310892b9e25183de946311cc3e447eb88f2281a19dc33b0fd5007e00f82fa897b0e9449688af03b213842198a4f099a133c5184433874a24b445784331399062e0c584bc84532b9c114822308e60c2c082812512620bea114cae708e608a2579c46d110508a6086805986160c24114822715e20bec1b7801f80f205d4099801f00b12bc606a80e50e292bbe17c80d50e352b9e4dc8a3495cb1b0436b861695bb17ac59a4a55920217cc11bc525046d279609489e4946b11cc51a880093cb069c206498f822202cc4c78bd89263079c0fb871491cb0bec0fb8afe91ab088c0f3870e86ff24ac17c837f05ed21d6583895b0f0a279c3b747bd83be1f723abc10d08da2cbc57e839c8c3b127c42a46098ac20a122d3c06102d1021e498808715cd0dfe0148714813b154c02f8278810f0dfc04389310f161d9c4f285a50b4e166c45185b9103604345958757101e18243f288950666077c30e845f08da220c1d28ae50e42027446a82f08c3b077c4f2808712621e2c2dc881b16560ccc08687570ece168c2d3859b061204e409a83550e42010402a80b50f920c2c178820d0ce219dc28f86850c3a22d426e832304ce08ea3abc767035e1c84184460993ca24c4043878b114616e440d8af108620dfc3048471111a1d5c44f85eb0f791d5e3b385570eae148c472802d0772208c21282db0b311ef64f28931010e1e2c1bf88a30b72206c578810d0ece2b74390809d14aa1f24293805510e9027605a80cd02661ea404e87bc94ab24c4043878b114627941bf85b9103618242908767101e1f9415981d315ba0da4238888d0832117c59583330b4e166c178867715de2952304c10d0ece0c2409c83690e42027404f839108b2174c30484b095e30434441846d061211645378b5c86ff24c41bf8ae791362b562db88a290eb088c43a824c86ff27942fe8931010e1e2c4518ad508da220c22f888d0b72206c4f282ed15ce0dfc56e836915df0434185850115db12c422e4add9262021c3c58add11452b9e49889e50bf6227c20c80870f1616e440d810d05da168c2cd8895074a146c572838315ce1ba4270898916461f22573c5a50b361abc36283d1087a010405a813295cb24c40438add0f150dfe2dc881b021a2b741b3838106fe1724185864309d213ac113822307660fdc102825f05012b762dc89b310352b5649889e5010e1e2c45185b910360434184836909621162563c1af03420222498c9e5010e2b1c49889c7119924c604389010b8611cc3c289090f020e943c6846f0f06117c2d2859b129a2b84294876d0e3e1e2450d85eb12621ba43b786c5069210dc24285dd0ac22152563c5f713c92b0e4fa87a8957f07ec0f48714957b11b44b44abb826a04ec085805501112ad60058013002a1be24bdc1a70266037c069871491530b6445442cd89b20b344bd8714954f089c283404f809e04ea4f2c9e5154e228c2dc881a954f28340438a7908e62cf45a74a0d941a16dc2dc8816954b211c2dc880694f31e342dc877293cb021c4f28a7911461e2c2db89b911352a4e1e089d694f329e4239810d1523116c544c5c5150b14b41e04a79810e2cfc4664a77812224f250dc5a30b36286a537c49914b70ec422349e593ca28d6422831b0f91286e28f8a5a9413282458f49e5943628d42db89e4946b1f1418d8840943725c45a94a178bd21ed45c08835170a20fc4f387d293cb2794423497188e604342e2897108b5282659789718a0226a2466c78d0b6e1e1a043c087119a228a076c7130e29036e06d80ec8677282419d89709413207c19a879894030d2c43549f58946190a4f8c49f07bf004c00580150e310ed6005820487630ed41d883df002600541cd49c58026005400586fc93330d2c3d4496d8782115249fc03b007a0c123cbc79710c924ce44388491111185e2f88616919b23340438933110a2c7c49dc5bd088924ce0438440925f050c4824903893e28da08ac11508b5233604389ec888b110422285cb1411) (ReplayFast.packedGroup 6 0x8440a78052834f03a412c4053805e08440d38053042a09bc50e8b29164909be0bb84b084b30bec0fc88e4842b03a4594813a834f11b4017415b829a0cea029c801005e0844029814f88f20212098c47912d1021654486e680a70c3c5b7402f834e00bc41d83590bde08440988053065611cc2e38881167a21fc2ce87f706a20d3c3cf8b89032e242a029c1a7005e20ec108826f061e1fda017c1310422069c042883710661d2c029832b065a171c0178843167a1fb42f58841069e29642b4881f0fa60d741728a530e621ca4397868f115e1b6c191832504a6095412b813f0282050c12c8461091e243c2608195029e24f403a8439075a182a029c0850422056c3f6832d005f021410881310b8e210c59e88410ad217ac3a58833034e171456d850d107e106403e84cb168e15242a787d3005e1e6424780cd13aa25ac35e86c30d82231436486d7042a162c53b882c805f08442e38b3d10822b6c41f84cb0b8a143427e88430b6a0b843a6874b106620dc017881f0e160d740de8a530e5224b45678052865b11cc098408588c2069c1088131010a11cc59e832c882f0adc485432d86b20f0451389e483e70adc2a88a9a810b084409881a7010a11cc2e38b3d0bde171456d850d061e07cc3c987a70f4a1e8c599860c83e70d440f987fc810b11840d3835902620844196892b1242101c1ce89790df627942538084865b069c1ac813104220cb40cb848f061e11cc2e38b3d0ffe17bc30b86d311d628aa196c1a7042204c42398b3d065a1ff43c981f38b8e1ffc2b487f30fde1d043a185ef09fa171456d850d12c21fec20c807d074a132c2a885490a9e1f3401780fb0dfe0b9435281bd0e521cbc4968acf0cb61abc270842d07a20f6400c8610805f07cc0174131910621140988b5d034e084400f85770ece167c38687a9069e0dac59587e508c2123c0cb870d06560d6448684a7143a24c42c8867d082d1646498870d06561d9442e88730c9a1a4c1bc82b50552124438a82fb037a02d445d4417891e0d640cb890d095612a4172876510ba21cc08b868511d62cdc19185e102820944129825504ae15942c8820d106203fc31c863d0d3e181c316805f075a032c02182b5082e295c3114591894e1d9442e859106f21a6c36d86370981164615382b7048e0924152889f00aa02242958b9e8aef229c0d3418b8956062a098c131110509be49589210e361fac2c84131826221120adc92b1242101c38541318aee08440988801069e1c32098c1a716ba084445387e50e1a2cac172859f0f520cf424781970eca21741ac845f022e195c44f8b27161a22541d2890d0956056c098826f041a19fc41885af06f21a4c34d86850d1916be3b28873054e0ad4154824f00ea14ac31d889b176a132c21b86c50b5d19fe33f86830d0e1a3636d83230982094c12b863684df091c12582a70a560de444d86e30d2d04c609882fa82b70cf40e4893105e6041c059813d166e1a2434686850d821b943108693086e056c1bc85a904de138a386c92b0d032bc417c4657856e185c47f83788c1316d405e8ad08b3b0c3c41d4577834e0c3c42244df890e0d8a1dbc6c90b150cb618781a78422007c403881116de069c3f48b8f01f6201423985c710320cb415b84de865b0cc424781970bde0de434988eb14661d4c4c141a796de084400f88070bde20440d387cf08e6171c40c8adb102a077c160c551056e259c4e741a796de084400f8811100e11cc2e3881915b620540d38795032e123c4ea88fd1761069e00f821116de11cc56d88150b8e206440888070bde1d1c2bb859d005e1c340de80fb100a0b8c2da880d10121d142e2850d0a5a106440b856914a6132c03e8729159e15242a7892d00a7196c1968656805f0d4c56d805301be0194596813b005e069c04482c10c120eda2cec1f303ca1c322bbc21109fb041c54844e5950a116a26fc9530f9d0afe3ca835105ed08461088b6684c7137c2ce84e484232db41088a31003e098c5a78b110f5d098e5b682111462007c58885768423007c1318807169a2db4518895f16da098c41d87b5003e201c51882bf17761fb45cc8b65094e28742e185c50a1a207c1088841153e285c1a7895b04da1c2a108c4a7042215a43408a5310621cb407e86bb08ae0ef427e4b99970a170a5b2c48f0bc61cbc36d882d88c22b7215fc2630f322eec3f68a5912f1098e5b68a31003e2e643d88b650f7e123c0cb87390f6e2ea43e38bad095212ac2e2850d01f60cc417283590bde118420c8bb10da61b7c36b868511d61a74355832314a6178414883790a860afc131803710592eb63df835917592ef64a285e096cb2e643c78b651777007c5a74bb5885e03fa5ccc31517312ec6230861697332e645b68a31003e20445d884a90956123c0cb85c30be6206415d80fb066220144c1c8090e8a17bc1bc86930d3623ac36d85e10522159c12c89829763007c4028bad891e065c2f7846112192ea62f985c284db03941364b9f8782042c22b44bd88c212f25aac5f316aa28ea5ccc315003e1e5400f897f06361fa241cc5f3107128b61088a2c96db2db43e44b8b83de080c38a4b8783de080c37e4b6f803e206a41cc52f107128c6518847316db007c5b042bd88320af25b4c1fd0e19009e01383ba96cf20f400f8813062a1f025b2c97f0f5d2d8642283151035)) (q (ReplayFast.packedGroup 6 0xbdc20b89e501f60bec0cc848f06a2246c0cd8623094e17bc20d856b167e216444c83c117b203d401584b5072e224a25ac8d70a66175c278441b88c60dcc218841713ca123c2f787b701561f1c2ec88c310ae1f143e183978dc61cd4395841b0822299a146c23301f612e42f78373003e10c41cb876d051a15ac3b587890662065c24784610cae254c3b7423389720d6c0e485ef06e6007c218832104660e5c17b80b512360cac1a8876f0ed606e40eb8197091e24d43c283790bb2176c34a869b0b8622bc36d845f0969062e0c587708953276c3d4435b86e610c400842ef8b6213f20c5c03306421ffc2b587ae80230bbc26f801103160d6c0c78b91177e0c843e0856b12a62cfc44587dd111217b415b833d12150fbe252829d94460fec1f7829d03850d6e00884df05de1e841a8824b06421f02125c92b171a19aa0c5c88d0023137c177801f0bde118c0cc801106560d441a781b906b603ec1ab84170186123c48684a708060c5c19085c70336188c2bb856b167e1d8442c83c111322f6430b82fb01ea0074254824b049e0834153818b06f112a628685330952224a30bc1f703ce005a2bbc0c301561f1c2ec88c312a2215c3e2850d0f8612a62d88a2f13a5066e2f787ad0ad62cfc3f187e10336185a20bc0fb06ae0d4419581990bde18341908bdd0f1e15ac59f87a7082e1e921adc4df00220d3c1a882ef0332118c2f7801f0f52123c18b832110362d7c59587e50f9224342538623113e0084179835b003a03d44558bd904460f021adc76702f6088c23e896c83171a4c34a88eb037e193c1ad88bb00b605720bdcbcb05b2091a010c2fb03ee079c49880ed022222ac059829f02f5004617784630bde137c00f818b062e0c842e382f905ee00a4010814d01ea0044056830906160d5414f89e5094e03ec25482610c4615dc10488390f8d188e19884630332123c2f78656895300442bb822b0952230c3e34577967e15da254c7ad03fe1f0c197c4190e69008619082f905ee00a42d780fb065e12a43c787c701b217cc36e8021061f0c3c00a432f865e0d5c18b83210b8e0bdc17c81990bde0adc1bc869311d61a94311892b167e2b4a311c3210f1e036459d82c10f85171e15587b08b5f164455944a9925615ac25480168b3b036407580168b230be449582f712a600a456f44a981b21e9a132c5ef095624320c5c4b905de066423185ef09be12a4439885d0eca1ea4061848f062e0c8440d87c912a60dfc17b87e5015207e419e8b0d112a22ac10682231136132c2c887310e521cbc396869d0caa22bc36d837902ba10ec0c582a9056a017413285ad0c5218ac3034591867a123c2f7859106f21a5434d864f115e1b6c0ae843911de0f9c02d8a668b230cf424785ef056a164436f86d50caa22bc0ae843907ce299c48645918bde23bc253857787822f622a4c97706fe1f22254c4df095225dc1bf44a989521f2227ec51f0865137e00c87f905de12a43d784df0ad600cc3ff44df80322002254c32105df006400f87710f061e2c1cb80b509521db42b582ef0f121dac0cb848f08c22ec436a88af0872274c1cf878503f214cc27644a9803e1e0c230801f0f1600643b88397016a2e443c185ef09520cac1a8834f03721dac3b78935032e0abc2ed83790d2a1a6c45786db13a61e1424784b588722ec41cf8a030f1112a600f80190ee20c543b9878b045e0e5c5c887830bde0bdc014832d03721dac07a89e5002202b4253830906160a7c22e822b0a0217041d5c5cb12690cb63c186f5065a21d43c4439797221e0c2f783970eda15ac17782f90f121dac195834f032e123c23086570edd0e5e5c887830bde1ccc3bc82f906560d441a781b90ed61dbc49a8197091e0abc584837908be1a4c34d89e511d61b6c260841917ae10443c48a6711861e1a1acc8ab01e90cb62f9885509460c3e2ac85dc85df0d4417c828d86a224ac37a427b851a13ea00cc01f003220f410ac77705da00cc5a98b73042315ac422414f885e192200cc2ed003e00645bb87808033007c00c831d0f05006618e801881a30eac21c4019829e2e44108814f01a2007c5a9856b0f12106423082ed114a1ccc3bc877d0bde16d43ba82e3061e1cc4394872f0e5619ec45786af11e61e141d2851b12aa0f442a782150c12152400c82ef03a22a8433a4215874a24b423085b505e2033c05e84e109be10ca0cdc27b0da5034600f814f04221dbc399877d0b6a1dd4171831b0eda15ac3c4821503360bc40e481df0f0a14cc06888d6861f294c2f08ba50f0d066e15b85ef0ce219e430c868511d61b1434b83230ea6178c148837904ae12d40cd8396842b007c2f7831b0eda053c17688a5127e15ac3c480b505de0b043c2853311ae21542e48a0f173a23c410a83dc861b128c42a42158782263a108c30d029f007c18e878a805f12a42f1401f805e007c401814f03e7110444281a788f22c420a7c02f1145007e00f802f103a0c3c423402f805e08440a7832d0ff2223423c81a6829f00bc41e801f10260d6410884fd029e171c544888b167a17b44448515065a1fe41d68215069e221c0f987dc89fb11cc0a742158a6607e452a8009042a1c64268c0d505f50eb649584070677248438c432d803e00bc41e830f1025085629984d0829f00bc44640538a4e13b2017c02f042211b40428845005e) (ReplayFast.packedGroup 6 0x25dc5b4415b865a00442db80870bda10ac44d8afd043208944d9847102b60adc1aa8379111910ae21f832d802216e43b988cd0f1610ec00880870ee21e2c48c878308560cb221fc10d08e6116c58783c088772cfc3b6432d8bda0aec59584330ed60d4419682f888670cc41bcc48f032e0de447f8bb088572e443c543e98f921e2c386880084331ea44bf880082b7053419583310f3608640ad42bd8bd60af20c9c5b107d105261208148817f02fc0c9441b83d21c3a1b5c46106d50d8e2888362882f18342c842b58b760ad2205c5fb0ae1056e1b9815a857b148415e43e98a3e12f20a4c2230291064e1d48192877317c432b43978a1e284a0bdcbaf02f50dae2d8843286c716c451a407d8a2a01f21adc60d0b5d0b062f882c0810b11ac042435787320d8a18ac50f168d0ad62898a2c83b716d40ed42a995b2171a152c34307d109c60d789c884bb12644f8425b868a24aa013c3f7004d08963f284b5100108664ad891b12421eca01dc03b022602220f0c5f511ad071e41785dc83470c543b94189863220520c2c43b0b5213ea0a4c21f047a15e2008c06b05520c843e4831d10020c5c40d89530fca1d9c08b801108620dcc0c2889f0bf22c9c0c48895161a0cac5af83510f522cac0c781a305f60a340fb814904460c1c5e588a916020dba0a4c0c3074a1194218889b056a132c0c981491155068e08b84310346088c00e41a381860e9423289530fca045c218889b056a132c0c981490039064e02e81e1008a006c29f4149874a08340c984cb10e61d9442e81490d7a1b1c36188c50caa22d44c6884909c215bc2aa827102ba055c24581410ce905261d2820d032621cc3b2885d087210f4249848b0b5a10bc0a486110dde0f642b7898c8327132c0e781bf0855061619087c9063a20044a987e50bda0adc0c282f905f60cac5af8351039207e43d48895031e21444e7418586421f2418e8801062e206c08b843106e6007419087c9063a200418b881b12a61f9415b821b0446276c44d87a9031e2cac0aac5ed06ae0cc4485401d860e0c2c5e580ad12620dfc1a8836f01ea0a5400e8246828f1adc076410391961602035c41b044a0ee40aa85ed113e01ac008881b114e1e2c386837306d60d3c5b08767028e11c412d81e702060a320a3c81b114e0ee438682f3038d01ae035841b044a206c45383b90f16167c008837316c20f04238870105f60a34083814682930e942658687032501ae0aa841b044a206c45383b90f161c341a7837306d6167c00885ed113e17a406a8af105e60f042388767029201ac1638219048e048c22d406b834601ac08584af030901ae0d182d90112109c03584c88313102c5244155802212e4112818906b60e5c22b83b90862105c1dc870d06e60dac1a78b610ece00440aa889f087e096c0f3828d05e6040e08182210aea0b1c12e82a48207068c09d813500aa040c044425b87720bec0e3c52b0e1a0d3c578821d038e096c124443f88e200420aac81b07721c3459582e5069e1f94195859f0f5210c458688950eca21741b98b610022146c15b855108e210fc1bc818702aa0a341798107026905561d283b90e1a055417d443f95321a4c34c868511d61b2459b85e30b1a050c0b7841d082625120aac32b016a2bc410e81c704a20c8c344868b0d0a1b04372866d0d26136c13a83790b52055421f441783f2149c24887b887730dcc26f4397802208940c481b906b70ee41ad878a8313089425c8417072e106c44d818908af229c40d41898312115c593889e88af06243b3801108620f0440d8895161a227c15a870d0bf20cac1a78b2b0fca0b9423884fd0bc6129c22b8a1d0216124438a893105b20bec0908123098e091c2138219011113f61d284cb0e621ca43478193925a0c8c424826909c106262b48515103621743b288730b3e1c3459587a906560d3c52982e50fca1cc439682b70d3a1a3c364858706f2064c19183250a96154c0c48253125d105e11283730772105c26fcb610f910ee63f88772844b08941cb89b9072e0f0426f89d6856b226c28685110a2a225444f85f90aae0ad450783b908422b5a26fc01108e20e5a15ac53114c908961128397002206e45794225872e089400881b9113611c457e4193867a064c15a8378844b13cc1e0841b072e00441b98471021a28844ee830b061212bc578822506dd12d61a7895b0d01106e1cb8417837200421cbc2a90f150d6e2378b3c85532464008428d92621f22132c78f03ee1bea119c1f9167506e623d89b08317062c0f881e703ee1b3a0c5c7ad03fa07ac36e4011831600441b9843100321fe400f81b90f820cac3c18373177e22342b5888b0bda08cc15b8b9106a229ec59f8b9484670d3c3ee401183160dcc21880190ff2217c00841b986e6062c00f83210f05066e17b830905f20c1c01480ad03821c620c5c3730862006400f819b031620020cdc35b0972066c11981b908c606640e485ef08622cac42e876510e61f244a982fb05ee1f9405a832b06a21ea424782650c46227c4a78b0d112a07840e7828d06f21a544578724851b0aa415a86291176181c32886c10ea108ce0cd8373003e1e2a0dcc373003e2a740cdc23301f612e41ad81c906e6007c146819908c60c5c2e382f712360d440dc8417091e066c31183970e7215ac3b0439788c60dcc21883170b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1448444338ad6210a196ca6d058213843748a590d8a2734242832c88571ddc18c8806879f0c7c4e38776877316cc4a382f086bf0d7c41e839b970a27e21b7c0d505561dda1afc02b005202d41af836f01e203ac3cc883b09aa2e1442185c105ee22f42e188c30a1a0d3c42082c109962a2a1b7c4b30fda021c00f87ed0422210a1afc843107e25f429784f085570aac56c87b481ab03540dc801f154a11cc4ee40d581aa039438581b9108e007c2db8aa51082089c4d4435b86c20c940b785e2837717ec0dd421184222d4a00cc087003227b218dc5f50636272a1abc02103362212198c47315b5092e12589ef1089092e12587ed010e20f400f824b0fda085610a884685170d7c191828b0bc10c8643c85dc85e70bc437285ab09e9092e481802905e6037438581ef03d60cc42bd83210bd217744f685630bd60fd441e824b10890c8642283210f6a00a406e870b03d60bcc0f787d306620d9441f85510a3a03a43bb89ef107a11ac223839f009a10642338a508663240c1968b8510890cb655b85dc864303744fe431780421f942fb87d285d311e457f42c1907e1f4c0eb87b4855b11ac43d424b88ea111a119c1df016d08962468487086a0162107c8fd087107861e0845c8397089440041a7863e1f020d1c1df02f1034624680d083370084220411d86a204720ccc1cb041e06fa0bdc85d0eca21cc32183e1120905560cd88128207092c3e0405986ae1382029c94309d500ee0d185dc804301640298155003b014c00e8059062e0c840cc881b0f9200ec441401d80b2014c08180210039044e09f84ab13162cda010c373062e0c8440d87c90042106c1bc4103803a014c02c811706e60c5c190881b0f920d6c01080f101ba0bcc38a893904362354089810306de14dc03d805702f500760298059022e0dcc4418011064200743e441998642065e16387c883170ba43bd401d8b6e16e444d801d1035055618e880080a7014c196818a80a7062c1cd818b00b2065c0f088d703f217cc59581a710f622040aa887f00a6298c3ea85d700560bd20aac2ad0f3e06641b9815512a62e220cbc18b097201641b989190ad60ee40d3887d0eaa213443d88810332119c119887f032e0aaa156c35105532e344bb892b0e3508ce28d84190ad2294c397872d0db61b243a488b1055a162a0d3c37302b600440d385b71132065e5a1899d17362c8a0c5c18b079e10ac3df819700b20aa42358517153e0f020cbc46b14dd062e02c8233079e016425c891908561efc59582c108d6194c3c783310f8e28fc23587c10f861cec1548b1f1212046c2ea88ab0b9a172c17b81970316257415b8bb88857056c00887c70b6e230c3e243cf864201621dcc5ef0bda222a1cdc3730736021c48c801887371fdc0ad856b0ffd0de607880dd0e290d6e02c831d0076051c400888303ee03c417d42c791c20dfa01dc15b113e08bc02c831d002220042db889b1646088c295803b02220b1c1468248807708bc59182230a56044401d828d16950cf6013844e85530dcc18b82a88637021c00c41a782b600442dc8818832f1e745be40e7897e2c2c1e7406b81ae2c6202cc06b00b2065c22b406b834e01643c580e700d50afe2ad8594834f01640cb8af281cf2cbc0868b23078102162b4851509f100b6016839a80d7065c02c8801010e01ac4414059832e021402c81a7010e0dcc15f404f81ce013a0d3c373034e0afe00f85f51191069e2db85b90ffa28243f44059810a01640438373057501660cb80590fed02160cb8771010e00443c081a70eda0afc4d88084857f1dc4043801108d61e020d3c31b0ee1068e2ac8854832f0bb402c8373032e068c0d38883103603a42dc833c834f068c0d382ed00b2068c0cb8373102216e415d41a3832e0bb402c87810f16068c1ad419785da01640cb8379057e220c3e4846d16410afe15f8379832e0bb402c87810f160d6e3b6832d93de02120cbc2ed00b2065c196888306b6226c2368afc86b703a41b985b7067b23d400f432d832e0afe1768059057e069c4b8887e857f0dcc2db82bb8372007a0cbc2ed00b21e043c58b9113de1e0c2f782bf0f0e230c3c482bb08d6194c58f8a9f0ed614343c2819708320cf41968a10867b256c3b7879b0aa22be2196c0f101ba1c5a15fc2bf0f120b062f98908857f27bc3c182bb08d6194c3b5819702aa1dd20c7c0e504060bea02cc373002216dc2dc818f10021e2c44d881b021a2c8c02c418f802216e42db815b031e0afc46188cd08e62a4a15fc78912e222620c7ca791036283440c84730eb1056e0c7815b06e600cc18e8ba712322002119c321063a1eba112c7a906a2152210cc5610c85063e112818f10360c5c0ad418f8432056c008859b0b4a16e450687b10a5a2e3c2a085c5031e204c22f8a6b091e2b92112c21902b6045c2188373044a1f2400885b711360076111801d0041089610c815b0bda00442cd85a50b6e2e4448c8225029a0d444bb835b05ee0be411981c9057e2cfc3e082c10f850afe3e2892b15a5089653d8225167e1f043c78465083229ac2478922844b29ec3e288890f4a254c231848f0fc20cf41dc42198642056e00880870b6e16e4196815b10021fa44b887fc82b70cb400885b90bda056c506881b08e626c459e8a9f10261ec440a82bb100a2cac4f384330f9e1e5415f860d12b6) (q (ReplayFast.packedGroup 6 0x25dc17b8ae70bba190447b83df0f062b141fe81c10632204c0aa8bcb06ce052c2f2433b8a762a320d3c1a7034200f2090c34505ee0be4014833b117e082454681210b5d0fbe1a2855b05a60fba19dc5230815039600887f901ca0cea2ecc01111ee1fe22cbc18b001d0f1602a8138855b0e1c2ec838e807f01fc01f425f87822cba0d3c2c907120d9c27c40bd80fe0e3a008c0111119000e17180cf019a02f4001884b065100661c08b3109e5004604382ad10f6006441a801112e5006615681a706e600620d3c2ad10f617fc4e38783018e221c41e85b5074a11940d38571099614441e2848508721b0c45a859709c2151c0e481df0fba0d241658a0b050a09fc1fd829b04bd0f1628884cb074a16d407d82e30c1a17742a3884906421bac3ee867b03be0f12306c32b06921ef41dc4607866a0bc22ffc5ff138e1e0a156c88f004220d421882ac86430d2419087f513821c642b08012855b0ab42e145ff91ae069a08dc7ed13f61fe208ac9d91616213a085c10b163e2a1448488a1023600842ff410b88d62c7c48484e515b62a1408a8af50216228401085ff096108ce2d9823289cb11ac2728b1e8be30e2c1498173014200e22f7c0e51242005a16ac2d51429179621a81668917127c52e4005800a122a2a9c005140104a600281288a0f00143cb402d800a00b227cc005158d13d60028aba89e7001445644bf800a21c224bc00510d9115e002886a886b001443343dd800a21921cdc0050aa50b6600282d8859300143334287800a203a044c0050fb1020600283dc80ff00143904077800a179201fc005092d00f600282c880730014044400f866e0e6a006c9d7021a11c45764005850e12fc3b3800f001a001427a870b09e61c6401c84f9083214cc37c803d086a0bfc040807f00ee00fc2de84570ad217ac582891700fa15443678371141513e627c894d0ecd00f625f8767007e00f42968506897f0014007800d097e1d9c27a8b82897f003c002800d097e1c5c2f784730ecd17be2e18766897f0014007800d097d13ce3b3846f001e001400684af11be1d9a25fc4bf0db900e601c876289b713cc26d417f917205fa2f6c9bd02fd078627981e08af313cc2bc45db967a05fa11bc23702fd171e461817e8b5f2d6c0bf459f91ce05fa2cdc99d02fd165e27989328b232a9c0bf4581964605fa2bbca5f02fd1426284817e8aeb2d140bf457195c205fa2a9c82302fd152627989a08a83298c0bf453f959a05fa29dc4f30e3914e64d6817e844308840bf45018a0205fa10ec21d02fd089e113817e89ff13fc0bf4223844605fa29bc4f30a711496292817e8a5714ac0bf45278a4e05fa296c52d02fd0a662798298845713cc115422d89e608b2285c50b02fd141e283817e8a5313cc29b43c189e60f02291c52302fd145e279853a89fb24040bf44f9801e003400284ae8073003c002800d00721c2c27ac0210ed112fe18c843480731d9c29a803d0072244a257c70b08b700843794457801e001400686f2886b2ebc3a3425f802a097a057c0af0cc905fe21a884102fe115c44485fd1386226a0bfc78708ae05fc5d08ae3113504a65638129126d115e44d84af138e115c43f819b0b2d115e44d845b0bee115c4648786895f1e1c22bc457113205fc019889c88af10d442085fb105605fc3fe84bf0f4a0cd41718457095e1f140ec85b3063e1e1c44d88c910fe03344b289d4897f10d442089c5097b15645b144af8ad6226a22bc435108222444d2889a889711b4225417f88b60d140bf443f8086186a0bfc17f08ae205c21f84af122a2242257c89b15c612bc44c889b02fe115c40b89f7087d12be0bf8457102e10fc25f87e10aa205fc25e887f095e1e9417b81c909bf250439244af92ee12ba25fc17f08ae205c4a9843f86321f120bfc89b0bee1e1c49084bf113610fc26a817f09b714e42e0417f8f0e226c0bf89290b8512462a3899482ff248425f889b0ebe12441c882c905b605fa25fc92b080e1bf221fc891124210fa25ec8e112561bf40fb84b981e20bd2257cb8d12561bf221fcb87160e10fa24cc48f13e5124624c849107150eae2f483aa8933115c40b82f905ee12641c284af0f8a09142e0889a895f0c6444d8787025e170a24cc389092317dc44d448b87220e2c1b488ac88af226c22d85f70922122c17b82f9005217042e184570932053407a80ad0616090452644998916170417c82f70ebe1e94569886b14c22c1c39081ab0cce14e2248c909113a00842cb411386c2044a245c34508b710d4420445785ee0be44908029024a1bf44958a4c887f0bd407286fc8877038c46d44358042227217ec1e705f910ce28d83e7818a21121e7c08705c619221ddc58f14910e6e1928323027e050440542dd85ba0e6a0bfc17f08e62d5c5ac439b9296220212cc0dd04b10d7e09080ad15d50cb62aa827907ce098a108c5dd089e1cdc00583ba818b2e1421985c3065a21043da884306be14bc41f80c5121211bc41e883b074a16c406a87770996146410882fb05f2072427086e914b21b14392435f92a2210a196c8b9108503163da83cf0fd902e628f80c50b6224b445782ef149e02e411242ab946e128c3cc421186be02d45c28843073620f442b883f173210d441d85b1074a170445e850d0a52210426584730eee084415587ed0e3a03d40a6832c886b) (ReplayFast.packedGroup 6 0x191c01083d70806244440089c7072a1dc2201c9270c8e008442287b501aa10aa1ebc64700420f5c493884505ee100c2e684fc8807191c2db802101b60bdc17d85d1068a0d4429d84ef057628dc1d980f487af191c01080db12221fdc5408a390fda20043d78b6309de13ac29785250b861e4c1f9850d0ffe27042b487cd0566046c2f584d308e61dc21eac2910ea610641e483d1009600da16ac2d5007d0ec6086830906160da42ea800c849726a4280800c81e7020c3a740db8c8e0ec406d80f309de15742e88021146e0f5417b8a8081e70ec4079824b093e113c1eb84050805101e0198770880b07bc06e80808807036c323880100420f5442243d78496127c1d889e884970ec4079824b09ce036c3238013002a008438583d514720d141eb85dd0b1e23dc22185c287af17dc321424b876213a42e485c1136d03ce014800b093e113a06dc3b10c8e03cc27484ed133e15742e781f90026113c540802104960f5c06d40f38762191c20184ef0aba17442e78013002a002c22783d700421c2c48a8a8101b703cc0a680da880714c429981fb03d209040fc84030b1e0f5a201c6470806097424580330c39100e1d8844f0f161c54056830b14f90f5e2368a5a87ab0ec417683d5080610141eb40db880e0ec4204844f01c60bb406d83d50806102e3ae878a880f0ec420340db8762036c203c9970aba13a420187a881b70ec4204844f05da038c1a580db09d215742e4885511ae115c53e40db87621024227840301b626dc27740db83d2036a1ebc2ed07ae1f241d8878b1496163c52d844f024a16bc035440585da1d72201c3b105da14cc29283d7063e0a8424f89e88803100418f87be88030bb41eb8781075a220a1ebc3b107ae17dc464861d13d10f5e1d883d7003e155c277878b07760ec41a485d314b6113c0928029040a070418583ff90360c443e443d78762145c1eac4e909da15742af83b5802a0ed219dc33b05f1069e0d382c8848b00743ef851d0e7a2d04026841901721aa41e840eb8336091406c80eb12b61c2a1e9c0210f1909160cd87d2842b069401c41b983f2134200ec583003a0fbc43980e788de170a039c49b0bb90076439801d00e615f441b89f7037221ba00ec0e70efa007412287f300e615f441b840507fe21cc2fb89f711ae2424437886910c601f439a8551082d039e00e82450fe601cc2be883704b60d1449084070d2101ce3dd840110e601cc437857d106e17dc4e3877d109e1a9c47580e7037317ac43b40e7842a0072039c873003a17cc42b85c3121221a422f8863081616dc4f6407188f6170a036c3ef0b85007643b801d03721fcc0108927106d007600e81b90fe6100c20083ff039221cc0108837068a17dc2b885c3129a05fc3dd845f0a1a21bc23785eb00da218c464877d009a1b2c07382a7030e0e42036c40508020ffc4f383a514d21f5c1e4854713821aa424282ee803b0f5c036807307a60f540388ac1003a17e441b401d837200743f945f990e6165e2fb84fc842f0cdc2cb41938372064a01ac035042d10ee0d4843a834715440d140858b6e021216ac1af05a9131e2dc8aca896716e4483401f8bf6007a23ec4b308f906de25981b6894b12cc2524429896610a2258c4b3096100462638010898b131400844c389860042264c4c9002106d60da8010834b069400841b383660042234c469002111c623880108847108c0084427884e0042210c4210021126e24d8010893b127400845f58c0a004223bc477002111ee23d80108bcb17e400845d98c060042237c46f002111d623a8010835b06b4008452d8bea00421f7c5fd0021007e2fc801e837321cc29687bb03720c7c3be41b983720fbc4e3452d848a0cc6296831d929a17042fa801e848b160c12283ad10e50916122886910e6021c176877d063e0c743dd88370ad621bc43b8033002223a42ec8862848b21cc17682450efa0c7c18e87bb106e15ac46b886f10ee180c0198010848b21cc19887bb062220341e0824486630cc443945d988ca102a2c1c8370afb008443b440b880a10041ff84cb0a220e9458e43ef8bee007a10ac403155221da00fc215010e007c01088dc842b0044043801f04290f7e1998b2a8643052c01c80a102cd09be1a082f8848b11cc4eb412789f2087c093893683c30b2c1a08388820701fc2cd4011802220f4010888e802322342fb89c7002103960eb89ce802322342fb85c302061e843c1824510f6030c22f80e5090a00443fc888d068a17dc2e0850d03c214cc2968887099616c41d284390d8622d442f84e083c300443fc834505ee1e0c122888d0bee00443fc85c10f821764026850d02061e8443d80c308be039424281c9005203d405681e1110e22fc1d283ef0872222c35e86c311d61ab445a83d1079a286c0bc857d077a160c22088e308b907862fb834509fa078413784b103060e2a122c25d01cb040c00887f9111a0d142fb85dd129a23dc17b832109ce039440983df0f060914470865f06321f02122c0290bee03d445f80ad0a5a091427b826f03c10f7e44683ad8bee271a072c0110ff20d1444685f70bba0f7c2ac82f7129a139c2e188f708160eb409284db0b5e0392205c0110ff20d1444685f70bba0bdc4a684e70642040c0aa82411156197a0aac34505ee17dc45f89091519040e00887f9111a0d142fb814d0206))) (q (ReplayFast.packedGroup 6 0x1fb43e687af16c61e4c4a6850d0a5e14943ff82b30756271c3b843ab8ad2008408d85eb09a50e5618887728727271c3b54385938e1e22194c5eb150d0c0606d80610c8e0084128830106510e0e359846e865300843da89a50b861f1c4e3876d006611ba180c0db00c2191c010825106020c7c18dc9c70edd0c060a283b505aa002c06d80610c8e00841288b6301f60ccc0a282e303920c7c27e89a50b86271c28c85b50f121dac1598569019a0bc42378677083217ac1db42d580c2191c0108087063e0af615d8776842f0084422406180c221140108646803b007410b424b803a2aba007c01d001d02e600e80b8846b007424a4225803a0892115c01d0ce9016600e8058840b007431341fb803a0e4a0f4c01d0c25075600e890482b7007434f414b803a18ba07cc01d0c5902a600e862880eb007403a4061815203e40308aaa80f3290c441406181f202a45258061015208bc0a2810d00f103e60ad880080f30c2c184836701fd01860ad88010016190c0f4807303f602a406d815b12c605140e48b2b11060b8c230822b00c21ea419a848f05e219e4362831f08721e2c1cf89a903aa17542744061845e27d45b185e9040a00a407c839b00c201e207cc3ab01f202b4281407980f206ac055816701a6052a102c31f040a1e2a115c0b5018e03343c587a9073606a44fa85a6840b0e6c0d485a683f7056c4008a4b015107a6054815b1002292c06d815b12c6200459582e3028a0724195834b0f52220c06682f10cf21b141a480a9045e0ed42e985cd001607a455580cd073601e40d781fb08c2123c21c839f049613a20fdc42308e213220f4c1e9078207520f4c15b10022aac05441d5936600361b4800c81ff070411540ed88421322054c7c902b6190c07f834906960cac1f080db12c605140e4864703f607a404080a91656220c3f288010f520b8c06682f10ce219dc34281d506aa0d74076881a83ab00743b2885d064a0c8c0c5813f0286094c12b817b0cea016c1d3843e8377088c45540ff82b6002c0a2864700e61f240fd81e903ea020459587e510020b8c19980ff0a1a149c2988241113e17ac20c85691156206c1ae84c70e621cb434786c9064622c4133858a81ff056c4008087165605140fa87e506660b8c42e80db110607ec0f480810152002c03983e112c6072432384e907ee0fcc1f685dd0bd2007c44f81bb103600cc3c581d505e203fc33841d5816a033411a40ff803a0d7433e868511d60c9419187530966131c529848104ae15942cf83d9041a18fc07f830083770b54359878a80e70fbc039415b8376056c1a2814503fe07bc0fc81c90c8e2cac5c586430f921f9449083e10f16005400e87c912421e2c026846501521d9442e850d05f202d4056853b09520c241858523066e0d5403f820d113e022c159823b0cc2198c3348685115e07540c582170b4216ac241867504ae159c2a586348377036c441415b868a05140f781f90016036c274802d002624841f985dd0bd202ac1c182f9015a0c243e4878b002b0c6440d400b89aa2904323814509ce1574009800b002a036c307815b0e1606ec540894d171506ee0a2855d001600542af85c905da081446b89b6828b036c3238021072a0ecc0a2825103761574150831f138e21520ddc0db0c8e00841ca814504a206ec27785dd07e62c4a128c5f7063506ee0a283b3072a191c01080db0ba215040dd8401107506ee1ca81450ba213ac29785cd0766191c0dd87c7138e1db435980e683770e540a285d109de173459581bb138e2d441a581c5863e1daa0ddc5b5073e0cac17180cd138e170c0dd86c70cf60bc45a8831f03a62eca0ddc45f019a10e4247846e828b0ecc59583950c8e00844db88450f9213ac0a2835d10360c7c1d8878a828b190c4db84ef09d614341f9839f12ea191c010884501b6220c1d98b2b072a0b8c0a2832b066a0ccc0dd85dd0f521f9444f851707de0a14141846108320e1414b8251038a059c285813d077a0ca41e486ad0d15051632189b709de13ac28683f3073e25d41f0839505da036c4b183b30f92191c01088450eca21744418b2b080606ec2ee889f0a2e17a41f78145016a031c066878b046b26fc3d44145803a118404384050c120b8c5508439091e08d435386ab0d0a23ac384835b0522051415e423588320b8c04383d507a21cc433d8234880b1af436188eb0d5a0f52201c01d004221143b2885d05c60d2c1a487a90fca03340e982f10ce219dc3428b370646062c0a1814104ae19d402e80470c350ece1ca808705da2cac06d8647129e100c5d18883136e190c42e876512c6227c27784eb0bda0f844ba839f07da0fcc1d9850d0ad210145b185dd0f520cac1a480cd0fca105c40d835d08aa1cc42f085e70bd6129c2154455803a0b8c33d868f05e22cdc191818b03ba050c0a088ce885713140d983130f15105e44180cd065615a417689630eca217404382d50f16119435984170e5210ac2f384a7098a0df40a3442b86aa051a20bc01d05c619cc45782f10c1226ec0ee81cd0b5210b433a82570a9618c2202c3c1165617a42e683ef080a206c16a847d028e11541b484b0880b10642b482e306ba131c398872d0d1e1b242c588b1054e0a143f2833313a1100e323802108050e563238021072a0f5c5148403908a28dc29989ae87af244446b8800872b) (q (ReplayFast.packedGroup 6 0x9341248bab0b360ccc1718465061601040e4805706aa03f4178808b114619c433c868511d6191436283250646047c0b5825304ae052c3688703095a17842f3847f096e0efa05ec5b3017905c63e4800d028f042442240b382e202ca09cc021100504a60a1813f03a9049e01087aa8213008445140bd85c6096202ac6c70cf6008e595801985c6181a006c01904760f040868937004613e409c813308e600a40068146807f132c2888bcc80570fbc1c74023803208fc02a807f060900660158023017a04e400c8133016a117c01f821b041a08ec12f817d08e611c44d98ad5114609b444f8af112f608041aa8a530ad214544b187a90e521cb424788af0d76061200cc23b0032008c002803f043600ac05e813305ae093c28685310a6a02d4195826d15e22cac44a880109960e9417183b903be0d243f2400f8316003a05ec03f0046006402a8243017900ae01f821f003200aa01fc019004600140f084f306f62cc2015c1090606268c01c4023834a049a00cc0230032087c27c810d078a05f200cc019048e015401f40238252117c11d83ef136601fc1c08055048e093c10d83030b7a25ec1388ad511461ea4136848f078217a42fd889f0a5210642b48023121e1c542538bd8804700ac011872708520fc4277426d80d6220a12cc333176d08ee11189a88403227c2f588a283c3091c0938055017904662248119013e04ea0dcc47704ba234a0d2c2c509f1063e1f7800504760694279838882ff0b5c0bf85f5071105fe2fa823a825f1fa4152879481b7036c3e58009025e200a0a2c5bd0639036e4e5812f01b60d5c40189e3134d036e0978803139613541a787e701ba036c3c6412f92760c72074c60102fd03764598009828a04bc1b9819b110a002444b898101e2037420d845a8013228c097819b110a002417d8b9708d60962004c14512a61f9c004878d025e066c44280e9065603c406e845b114615ac35b88a112120d5428d82b70aa22ee44b9412f908e04bc503417d80fe281424b414580121e34220888516f604be1a280e991c224ac5cb84b90de50026503800901d22a3c0fb82e9114500260048533114500260dc81f91562063c00486f2821f0da408740a180160236441820102fa220c0f0883b068a02343df80a105ee23dc45f8029041207042e1812f0f0203d40a28319102216bc03f84510356142c14b8390828b023426d8882825f271c44140a19106078441d8345071205f4046838b01420b7c14987bf11ee170c183812f028a2042046c825110a078441d83451106220443e826d0ae2143c0be87db0aa20234153838906aa039c20c8272855315a447d8a5284e717ac58b88c0811b15c42b4817d0fb60aa43cf83370a1e15443aa884d011a162438287110e0e23ac337892d04e609e4196825704a6016c16a408d8ae2143c0be87db0aa2023437586f704c60f0c410408d8ae205f43ed82a90f3e0cdc2a88755109a1a3c337827304f2095c12983e3011a017415688eb05ab039c2f5893d15510ab62b4850f0aa21b843828b750b0e16842f5801d06aa080a136c1e110760d1442f423b80fe06d400242378d0a0072105c141028608aa101c389071606942794201826203ca0bec17d01e50786010888482fb2ae41a0817d0f7e07c40f082cb03df07b41c8417d868226ac0be878105f22ae418c881107ba24740fe871b015a0c24206807706ce025c0e141ed850a09fc04b811c80c70e241b3806300fd04760ba811c82fb0d041368aee82ef0d342834131826215ec16e4131826227dc3df4161868e141a098c781063e00f63fb8345041614d43df87f70c0205fc2bd803d07120e4416e878102fa03fe1b382f705f210d401480ff06b100f610585350f7e18042bd803d02620b2440882dd028b0c643c0413180ee06840b98781061205f208ec29b007103ce44280211075036e2f988970a5a03cc3d580db11da2212079c8a10bd204c408e888513ce1f2a06dc5f311420adc28d855114e225ca040c34312ed014e04a82468017191c0a280610042002c0fc8533063a0f5a005c0610c8e0084005814500a6080c0f781ff01b61ed415085f711ee0d1427e89a50bba0f0404040db828a014c0ff80610c8e008400581c903da036c06280d50af60d942908777009a11940798525046e13a41de839f079a1ac4334823b15b208342ba85c481e701843238021028a014c06d80d50eee0c642a4880681b7051402981ef03fe080c030800b01b6191c2fb88f7068a13f44d285c30bba0f04040801314ba1b6415980f3094a11ec07a40f38ad212740b085eb06520e2c5b8870481030d140408073015a1174258818301e605dc15641ed828a014c0f7820300c2191c010800b01b6183c41d8b810e362d8c1a2892109fa1e0419d817d86322042029c0610c8e008406d80530fee20ec0be84010a4905f606d80610c8e00844a6883a80a7191c01080530f6a0b543f640538602018400586470bee27041a488390756014c15087c709361acc4e3876c80a70c0400580611382036c0be84e907e6014a0bec3ab00c20c0400589c10bee051410081ed01b614941e0831f0762271c38b830d01ee05f41ca43b18bee126c038885482fb04445ec80b302fa12c21d5c06106020d2441c800b138217dc3238a390ffe126c4e38406860301843238021001605141da83011222) (ReplayFast.packedGroup 6 0x4440d4137866e2cdc0c5820a826b04d41ba8136828f0ae44c8402d805a052c3df8883170202843fb831f028d052e441883b170212fc0508b79028f271c3c0402d828e00b41bb814b157a053e176840a829708bc55e801f02230bb407bca7d0f1500b61a584a101ee0444016880082230d2c07b89df0eba04443b84147828e27843f6414787ce0bb40a38777108a211c01981498a5a24220a3c96908f22112088c00b01c6128419e843a81ef03dc25085f7001617744f58562813f119c3c5402d805a027a07bc4a10bf628ec07780f6821f088412340f78942002c10840b3803e206a04fc0ef089d00b607782fd05ea0204016409b85ce053a045c3ef071501be2f8838880b70604258405780ae01bc3f2809b0116002c3ef805b0f9a0d1404f879101661eb42b8825b05f203dc3ed8103868a1c9436188b510be00fa07bc8e101e21b3a059c22f013e016c3e687e50016022c08b8154813f016c3e683450fca002c3ef806f0136022c04f87ad08ce02cc05a80ef0fb60bdc0e482450fc603a401f86e90d8a273424281c68167016c47b87cc813f05341a2825b171a2b7a02dc08b00b60c7c3d6405b8fca01bc045805b0fcd026e3f2846f00ae01b43f2408b80de0c6c3f2406f862e1f9a02dc9f70b860e0c3f140578fce00843e9400f80ba016c172800e806b15bc12b86350d1e0c8a00fc7c9028e007c0bd801f05da1f2401a821f028e040c02b81710f1605f40e58927068a052c0c88241058e1c4c4418355091e022c2f4820100de13da045c78b1106118c0888ad511462434253847d08b100ae2fd8578803f1f240b880570206051c01a802b0f16007c022406f814615e200fc00b100208343b2885d112a16cc037832b003e0d2c1a487a90fca2cac06081df003219c40df80c10b66077c00c8677116a19e431086710d0a0b8c2658511046602fc10c854d07ca082c1938b3704d60d54581815680df20044418053803e0eea022c7c902e2015c0a3878b008a0d240d2818e808b227c400878b0fca06940c7834b0f522cac0608184805708a42188801043e1e2c022801f0aa603dc02987e5011601bc015408b818e007c59580530fca022c2a987a9043e01bc2bc838f014600e40b9809b112a155c27580b3157d026e24781df012b006433c86c51399022e171850d0a62225426583a5043101be00f8b2b0aa61ea419a876510ba0d5403f808b037605aa029c3491416156c143807f03da028c0a44045965620043c580c7043605aa015c3ef005608541c740358f92040c0a3817100ae043c0bf8883100201e44b1830700fe1e2c1aa8b2b03c2086c44a80530fca022c01a804480a707d40298222808b227c40082e311461d9442e833300660bc40c786710cf20d2c34287a9003a01741d380450c2900d63e480570206051c087880102fe220c0b8807912c60c1c3c581e1113e145423283551656086c44a88a30ad20b8c03f808b010e0bfc3b2885d0392091c04d8095013e088c3f281dd039a00cc0c783ef06961ea400e86890d0e1b0439485e7094e131401a84850b52076a01ac6f10cba13ec216842f0c1600d4366806f077d088e1a485448437227c4518801017a1f941a48033031d078659582e300fe078400f88950aa6132c28883a50f52086419a87e507720a1c1a4855b039207b210cc33303be0ee20dac3a5077105fe08787c9028e040c02b81710f1605fc183402b836a00aa0f0c01f03c105fe400876510ba0d5403f808b165605fc0d2801f0aa60eec3d4832b06921f940dd889503c314c42ab877f0b3106ee06082e3099616cc0ef851105e202fc11b8670834b228c019889e82ff2cac03f818f036a0fbc12e834b06921ea43f280c102fe227c0c2c0bd02d505fe21384690991043e08788ab051905ee1a2818e821f249c0a34103828e015c0b8878b0f920b5c165889f0fca043c11e8927100205ac08188a2821f1f240b8805709e60b2c3f282d7113e1e2c08788a302962004081816b801622520a5c28d124d040e1768b1b03be1bac33d817b1655015e0a387c902e20044081892700ae1f940a588950f1620040ef816b0b35040e3e4859b03921f240b8814b112a040c00880570fca1e2c0b58345058d05ae59588a300fe022c1aa88950a3615443b2885d1002021c17185b3066605ec33886770d0a05ac45a818b064a17a455182630aa60e8c1d4820b0f5105ee40083330b660b8c1788033018226640c7416b8d0a23ac191832505160d6c2f18257090205ea0a5c2230b36149c0dd807f157e2d2a081c1710f92004402b87e51656088c081880111560d141bf41098cf219dc36288b512ad040e44185b105c6077c1998079116e068a02bc1030596088c26c88ab0e2a0b340f2809504320d2414240118f92088c44f852b00220b3c2ef40118f92227c2958223002216045e582d904920a3405688f7028d00463f287c9113e14ac11181710f161d9442e8801010e052c084884505ae2cac12682491756166c171804100ae0d5404588a3066607244558011157e1c5423388950b2214fc2d98575077a15940b582f1016a2cd20b5c6710cf21a1447586af0646179c1298257127a18dc1d183ca802311a4295822305ae17d40bf88ab1756166c1be8715061605f42c8877f08a600420a5c801010e227c29582230f161d94441896300f2066c42282d71656)))) (q (q (ReplayFast.packedGroup 6 0x8520bcc89f034a01dc3d3809702f2206204bc34512ee06742df82f70b3a298403f836706d206ac1c880990b9e0c8203bc431113e06941a2810b0f8e0534247800b1126098440c82f705f2072405a8273151a0554056824106160c2403b840d053e025c24881c284e70be42e1810b024a17bc26d85ae84c3227c1c2817982160c643e3405782f2015a016c261005909c614e805682ef05dc02b426f84de015a0aac26102a90486130812084d726ac02b426584c222fa12cc2610581092625a8056848f09f402b42459416015a121c95300ad09061ee8056847f192c02b423d875e015a11dc26106c908de3fa805684671cfc02b40898112015a118c6ed00ad08b642d80568453270402b4223930e015a110c2c300ad087e130856280cb019402b421b86a6015a10cc2cb00ad08261308208842b098416f41c38386015a103c28300ad0806140805680cf019c02b41fd8ac2015a0fac261040d07c613f805683db156c02b41e583ca015a0f5c1eb00ad07860fe8056837707c402b41b5868e015a0d0c34100ad042e00b889e818320bc0ce4017834a0dcc00b81a10f11005e08581b5002e235c449401781821ffc08580170f4e06d42b8810301cd030608581bb0016224c0f080c10e49078659582ed03c2015c1a4818f16d5078608581b5018e002c2b881e1112506ee0dd87a683c3132c1d2851103b906ee17684bf16d5042e08581ba838f2e144e34017868625dc4958b8d002d06d644f819b1709068644f8b85138e227a02ac5b500aa2752060c19b1086002c449889f0862094436188b50d8e19ec2da80c1062620640d085711656006442481c903be151c02b891f0692282c0f683dc83430c7c3e3419d96c62972041c083034213d20b0c0630ee5011e57d8134807702843fb401b8f16006c3c481b50f021874005878502c2015c2a881ef0f1a17ac0f0876b00c61dcc3ba835d10aa0f8453c87330ef2071c0ce876d0a3a075c0fa8263073e27a200dc0630ee617ec00d87810c3a00ec3b8878b13ee0c443b6401b8f1607bc0f0876b091e058402b8775066e018c3b982e50f1a0d7442a83e100161e14399877913ee1db40eb8461074a08044ca84390a9a1af43638685001e04dc023801a840302d406688f70ee107860b0885506e600b40da87890bf612f20dac00b0f0a058402b80630ee61dd43c6835d03de17ac2a8878b038e06744f3876c833b17ac2b8850f08320aa20b0c8550ac205e43c481610eda0b2c0ce89c100c61db44a981110ee1067642a8561069207bc2e5830d07f6288c0e1807b01060a6c0db838c82f315841a485fb05a60a74376416190aa15840f7816108c2027c3c0861d13810586005878502c207240ec891b0ee105860b089490f150586005878d10aa15843ba806314f205844a6878a82c31e1428e81ef0bd615ec11785370a7a270423584850f020bbc1d286a90e520f52031c1ef0f1608043b681c7036a07844a480e90b2e117c3c48785033a1e342f5885502f21e044f3816100ae151c1a4806305860b4424b4179838e24220b0c1ef0832071c0bc89e70dd2015c36d8161050e1dac0c38632838f17dc0f041b584021e2c0e383d30eee25242e089a50a1a1e140ce84cb10aa1dd42ac8b630ed608543b882e3066a08643c08b4903690866484878a842b21542ac8b63068a23dc01d84430675071e0e3878b0b82080426a853684230d3c02b42018f1a1e2c2b5878903de00842f587770bee25245d185710f0a15a420c846b0f0201f42a3855100ae21541a482cb00c506760e4871f124e1dc207cc41901f224f40ea86590e9212240ce41ff80fe0e220fac33705ca1b84375868511d619bc59b835b001e050c5de82b904f107be3c5804503c30f4c3bb403b868a00ea0eec2e30431076e0ff8056839b256c02b41cb92b2015a0e3c00b0f0906fe2c682890b0906ee0988880834b228401080c4830b225c010883e8303126c321417d92de08b20bdca85163d04e606a87768237238425740b9893612744cb408b85ca0d74191406d900600843f6806d0ffe03a44018021023605f43b8806d0ffe05ec29a87af00161fec2658511100616dc04580210fda1d0448487f701721bbc09c80570302159415a84fb0fd205843c9872504621b0c45a803e827305f43b8806d0ffe05ec29a87af00161fec40180210fda075c09c418180161fec288806d0ffe022c48487f7074a05ec29a87af02fa1dc402684670e82200c01087ed01721aa41e8840f05a60afa05cc467115e24b405c8725109207240eb854700ae1c8c16981ef071105f603687ff0116271a036c17d08de01b20bfc28700ad01b640180210fda01b40bec803004205f43b88911138d05f6019880282f7200c01089110b8105ce1698056827300fc37486c50e4a1e4c1a58b548117180409c87ec80570d140d9808a801300ac3d487a306e608bc2fb825b14b215c400480a102e617743d589970ad2254c17b849b00ae07242f5855114d105ce2fb80e70a8e17dc2b8837314b21e8c3d585690bd60bdc0e48a6880571ea401587aa81470d2402b402b805601162378948805717dc4e380330ed50026470826509721bea002c22f001217ec16b800507120d9c03f80a3005614d400f400980120dcc1178a3d008905c62a6855502b505ae243843682af10dc217842d0455052e147827a8023) (q (ReplayFast.packedGroup 6 0x1c08241c588c20bba0c4c03d031105ae216816a838716ec46c41bb8b6214120dac463093106c601e8a4880a700f402941ad807a291a0d2c0130491005e01e8016820b035c082419b8eca00f43b0415d8f1600f43c4415990ba00f442c41138bd22dfc06e405d82b201740ae40f9807a2aaa02ec05d041501be0378306813b123c230831f019a0cfc15981d30b6a021c17180190ce219e433b868511d628cc36d866d0d92044c14581e9083e02742a580f8812302445ea417d80ea0754305825705d62a520b4c169001104860bc817d0bf604820c4c48f02fa00220c3c54d17b505f62fd834b13ea2922076ca25007a03b2097c0611085049e02781af0735013e027839a8213042433c86770d8a22d409784e280e7095412b822a80c3037401e82170bca00f4039850d148e018416b85990842190a030c03d00e61f2403080ed8a3e2252030c03d00c102ae1d282690aaa04dc09480cb00861852039c5e5007a291c321849b00e62d8c030823106560d140048895165605e40ef82e3015606cc076845f08ee220c0668126815701cc1a2817903de00f418f814f015629f20bdc4cd0a9a1372094c323166e094c094417980da2002047c08f040905de157823b108504d63e48131807a0202077c0ef001100c609a80dd007a020401885eb008900c62fb81790f7e05dc0bd8b070f8616c417c80b505ee07040e48b2b002604c401e80810e721edc0188949129a117c28689cf074a1b8437486e511d61abc3628709008a034421e8aa114d210642d2856d0ace14e43a982b903a905ee0bd800b002605dc104802905f105ee0bb82f682f3037401083770f6904c601e80810aa204c20bbc345026b05543da4105820a04d20b9c3510011055601080dc828b02d407089d3001104c600587c282430d140468121059104be2d484d70879049e1d285b305e20ee433c85a90d8a141207fc021038d035607f843101ba00844e382510bee0354036411f8cf6006208dc1fd0541031e2f585b10042045c08d806d002604e41a285510bee031c018411b804210c412889c6820715a403e40ff81ba008408b811501fe021c081811581ba00845c089c68217086405183908207252c15d40ff80da23e409c40fd82f62bd2071c0e30011037622288a301ba200c0a289ec81f706d4004402d86720cfc0168008815f02bc262409d8566074c04e40eb835a002206ec8a301ba07cc3c640dd81d6037442340eb87b6228a074c0ad0b01002600487a880e3028c0bf84f906ce08841c4400980e203a4004803d0b82002c29b40718f5603a427e87a301d61e7c004878f007a1e9c010879901f601b40098a1900e2055207dc0e900121e3c18f839281d703a4004878f01d623240e2806c81d71eac07488c9002613f4004802102aa1e62074c5f701d1002607480eb007a00243d340eb974603a60938798811b002c074808d033600f442280570c8503a610880db877600f62bd80db018a252401e846e818f07240ef892700d900f601e8b15018e15ac3e140c7807a2c542bd80db018a03ac3c2822f0af6180406387a301d203f2063ca4116c62ad201ec03d0af6036c0628601121204c201ec56b0af6036c062803d01fe031c036843109aa18040758861068a004c2e788f705ee0a84132802916c603d2063c57b01b6031406389f700ae0a82063c0c70b8e132c4a8850d074a077407d40ff8af6036c06280eb003500f62bd80db018a03ac01e801a81fb0c7c03640e9829a004c0758154807b119c18f80fd00da004c0eb857b01b60314074804d045e1804484803d063200fc09786eb0c4a15ec06d80c501d2180407583450592061c07f805100df01bc18440fd8af6036c062831f01d201b4009822f09aa18041a28103026223dc17b85c301e2110c187820881b700841b98b1501b503ae2f989c6818305f412640ab8ad6007a040c10b0f8d004e0ed89c70026006c075403196ea0e5c37082a711d62a0c1c4401381d6069407e811b03b602841d285c10a1a16c40e681c3016a03040e481e10376045400989cd06d61b0c36a8729116a138413185a3073213342318179165617ac4b58add0522153c01880491279004e06081170236076c07581cd034209ac05081c3090a01dc00985eb015605dc040819f06be0e74258845c822b03f408d81db014203ac06081c3016a03a401f86e90d8a273424281ca81fb046c0ed811701d6068411280fd117a03a40b9823f071203fc0c440fd9656046c0ed80a1044a03040e180eb034209ac5c9848f08c602d44498191039a17ac4ec86d5115e10e41d086df0c4a1b4c475814d10a6045c2e08a33046e142402681150632047c1de8101102a03f43508a8d0612056c5ec83550ace06c211bc53714a60d541224225847a03aa0c4c1890f8507360ed89ec81d703040e681390236076c05081c301d61e64062800b107e27b42f5832e83b717a408d80c106ae08942fb80f3018a2bdc10882f70f32076c1978184844b17dc0e68138842b03cc1b98b80839b046c1ab41c384220be20abc5b11546098c46384e10a9e0894267815682370ddc10881cd023603c40f082f4834b068417b40db93da036c0c240c18a5a039a009c1a1046e08a407a81fd0025025e1fa83f9088d01de450889f021600840d28b85068a01dc3d380c1012e05e43c481a9071606761c88a1f052a) (ReplayFast.packedGroup 6 0x25e04b805d8262037401083e7010204d416b801f0bf6073402e80f681c3090c01840df81f6086402e40d98396038417c408388da2cd459c8083027613cc08784f8806300c43e440ad83be16cc24780fd0b5a02b2065cb39166a093a048c0d5113d01ce1d2848f0996212408286e10dd61ba4372842d085e1a1433786c513a6032c02f8073064e0c8c0698151027e052c0e78275012205f202fc05f08220faa069c27702a20c9a060c985018102c606f80d30e2902be01b86a3049606fa032c0650e2902b62308362813b206c01e8818811302e40b480af02cd01a60d0819680b7004c0d2878a8073016c422401781f601a2002c185000a17dc44a40058112174405881250f0a02b444a8571002e00e404e881500660012058c1250f0a02b404480390ff60c4c40a85d1031d02b601c87fb0f86049418f8784815302e40544089811221f4484889481132ad404e80dd112a20a40748045102a1704286803d112600e40198785011201c204ec89500721fec18980d50f09022601e88930bd60dcc01c87fb10a61d6c006809d0f8500ae0d9819d005500260d481330162002201cc039112901a6120819f035602240ff4039807a224c0aa883f00260d142fb812900720a9c159838907221f0c0ba82f700d223dc056894d09622a1422e403982aa20fc1a280d904b600e447080690df203c435c403982aa20fc2fb80d90ae203543c280390252049c01e8893014203744a685690a1a134a06cc0d50072055441f83450026029c0aa8377107d00e601c81c9156900e60aa883f068a0bdc47b80d900d21f0c2fb80ef01c21e140938935033e06ac01c8319102a0d9c0374127824e04a60aa8045107d049e01e81731125049606a889480d307dc0f386f8804b08040f8802500d1042644f851b112903d6234807c81e70d74094401180220372076cb2b066605e206dc31f02b9029e17b88f704ca00a407a4097862205e202bc5fb01b5004602b801100b317ec0bc834501b500460058057007a15ec44a80590a1a03b43e48011007a163c0298b2b06ba0b5c17180a303be073419585b30eca217404380610bf606b432180f30b260f841f68565089e02d417886710cee1a14475808b166e003c0c585e704ae094c0a08143041624f40fd843e80b3015c0298b2b05c6002c01e88950146077c19585b305da10c42bd805910360044117831f03ea1e2c08482f10ce21a14053809704da089c35f8576814f00f421880a704da04942d74109807a015c005889500b2206c029857b00220c7c3c580b5012e029e2fd800b007a06b432185d30736109422782db035e16640138595014e13fc095830a812f002c0938afe808f11b40868047089901660298b2b05c6028c0ef81cd065616cc01e876510ba018417f804305e202d42c7844b0221010e1ae86710cf219dc34288b501162cdc0c5817b04a6050409f814303f6098c2aa826700b2025c021861e80f30b8416b8061007a220c23083a50bf607b407e81cd0212017403c410983da077c2a3810902430b841ef82f081fb077c06689d3067e2592062c179068a0fa202ec1a90721015e01e80570c8617ec050834505da00f40058b0d00c215ec1f08559124a03140748b2b01e604843e4881b00ba0c640ae405d807a225403088f7028a1af436386c30d0a195445a805c81e714ac4da405d816a17ec0468337007a22543b2885d068a0bb40308117034e2bc41f4881b037a03b453f82e506ba01740ca812880af05e402b803d1105015e01e800b161a225401e864300ae01842fd855901d22754363867b019a077c01140e9839a07242ee40c5890a123c054c1cd0bb9025e05481d502e21ad202dc05b01d21fb203ec09715d1016e005807d01e600f407e852d018a11ac02d85370b89031609c80fd0a5a119c0628419107e10cc2f480130aa201f4079803d08d6176c3da8177009a29441cf890313d103f603e890901e503a603e80f301aa1ddc17680c50292039e01980dc80b701f407980fd00b6139203ec07d01aa1dda03ec07d0f6a039c18f87ec80fb039c3f68087057a039c3f6800b107e10c406280dd04a215c42e18569036e11bc20c85eb00fa1cd42a381d305561772073c00b02c604e400980c5107e15440da857104b203a426f80e681d3296407441b581d2296441f81b5027103a60b181390026031417c836f05ee002c41f80e9125629840e087b517961474232804d01ca0e9437486af079a0ef4151850a81d300a410480e90e1506d62f480c5065e14b20b9c5eb01b9058e06e81630272119400980c502e606dc41f853311ae07e44c089150bd202d429684190bae2964278848f036a0e7c10741b7818a154442486e50e1222c453a4173818a15a400985c315b617a441f855100fa10642964163807a058c2e281730a6d058e3da846f06de004c01e8177018a15a428a8139143217ac2698163107d05ce3da836f002600f40bb80c50ad2145409c85c30bd214b4269816382e6152417b414d829a06da07ac14d01e901a60a680688013058c004416782ce00220b2c1650011074e10d8008833f067c004406580ca002206fc0df001106ae0d58008835306a400441cd869600220e5c3430011034e069800881b3036400440e181c20022033c06700110726251800882530cdc094400f866e003a090c03d024104162d88a72800f))) (q (q (ReplayFast.packedGroup 6 0x25840bc800500f208c42fd827101be091408581af023a009200dc46100330454441400f801e006c06e80210072176400c822f004600740bc402b81aa0c7c031401d81aa170c23a801d068a029a011c01b0032003c18f80228037006c06e800f005300841bb80388037003c00d80dd006a17ac00c800513ce01da00dc01b001e035401a80dd0066058200dc0dd0032003c010803901aa0c6400d4019801e03740108039008a03740108039001e0ddc00c800f00ee037401a85eb003200c400780210072106402c8005006a154408180dc8033006406e802100720114007402381aa07ba00ec00f01ba008401c85d9006a15ec07581cd015200a410f401982f200f406e80210072003c002803508320c54198894908e61db2007c02301ba008401c801907de0974007834501ea1772007c0dd004200e401180190056003c117876510ba001401a855102f21d740f781b308ee06e4595801d0622206c0278715044e26a200cc035001e0acc011857b021203740108039000a15442f584190b1a1c44312801902f200b440d892711ee23e407783790f16027c0e0804d03220142016c0dd004200e400c8179000a00d42bd8109001e075c2a88419056617ac2c68707125a098c1d483a30e0a23ac342876510ba291406c803b1655006600280350aa210642bd8109001e0acc06e85eb0b1a1c2411781d7004610c4016831100e6206c0a780b5008d003e01180350eca217406e8021007200142a880b3003e01840bc80190b66077c01580f704ba008401c83ef05c210c4016857b036611dc26484c31656129c00782f1016a0462007c35d0b7219c433b868511d619b400784b30bce15fc13c402b87de073407580a90c8600a6492805e8033008c2188179005a00f43c580291656001401a841901ba0c5405982e103be16cc3e480230af604243b2885d0086006405a80dd0042020c01c40298046102406e8021007207343c581a901c60cf40b44023910603740108039006a15ec0028085006e08bc50c853d07de008c0bc83450056206c17b82f900de099401480750a7e1c52015c035000a037450c822f004200e42bd82ff0055008e01a8005110600dc07286eb0cf6037450c81d7161a0c7c0f7803f019a008a01fc005006a037450c8021007206cc1f781cd0622206c1c5839100fe029404c8088806f001444183a5006a15ec084876510ba037401080390aa21f24059803707de0244176803f068a0314101846506aa264c595868905ca0cdc007832304ae025c079818d0572012420e8092812f124c20983ea812303740108039003e02cc5868883006a00140bc81df03460b8437086eb0d0a19ec07b81b3165603b41ae82f1064a02d4066813d039a02e40b24037910603740108039006a00142f5803705da00fc19780c4806f220c2308035083203742f58085000a0e94586857b021221742a8817903be068c53486e90dca15b42b386af0d8a1b6c38483c902d6051c08080370d4212ac20a815a810b001444183a5006a15ec084885d01ba008401c85510ad2132c42486e10dd21b9446286c50e1202143e888b1041a024411782b30ae6162440d8413078e2cac0c38097068a0be405a89a9037610e4053842d0469025e0028883006a154442480dd0dc223142b48573103608bc3e8820d02f226a40a7409181ba008401c8005006a154444188490dca1c2445883ef0dc223143e886e90d8a1a142658569074a2c342bd81090eca21743e480b304260244176803f068a031405f8203018611941aa81bb08722cac2d68493066e061c1058324812300d400280dd1106154442486e1118a1f44059821311d61a142db84cb0ad22c343b2885d02f20b8459580ed017a0d741e783250136033406785e7085a05bc1b6408b800a16c44b08077842a0282015c02b148901d601a857b152d00ae1f78345005501ce2d9861905e501861a2819680bf0ff404440598bee15c201fc1cb006224ac25488f6807b039c01ac03501ba00840978061008a227a01dc33705ca0d74045805f098d00d601e80dd004200d444f82ed00ee2e14484803a807b00fc06e802107ce00d4176834500b217ec039803d045e029a01ec02107ce0d142fd8073007a04d400f82d709ee0e240ba837100f60532039c1b1007a2b0a01fc09100ea00f408b819b02b2037401083e7006a0bb40028345018a17ec008805703ae069c26585b70a260624595809d066e0b941ae8461007e071437086e90dde1aa434281c300e6022c007856f015501d601a80dd004203641f3405f8a8604da02ec1a9039a17ec164403582f200d40788130806b025c0bc80dd00420f9c44f8883002200d407c831104be027200ec00503be16cc4cd801d023e1baa00ec0bb01920b8c06e833f000a077c4cd86e10dd61a140cc866f01a6182c1588253003a0d8403a4035812e2cac441801f01ee0374059835d00420f9c44f817905c6001400884cb00c2017419f81df0b66066c0ac85110086048405a80c9006a15542a681370d121b94270839f08da113201ac0dd000a132c01a80b70dc21b943428325026e054c1d1805e812f05e406e8021012e04c40e380da812f001444f806102f2017406e802107ce02b40084057913e015c441405d812e01740bc80f181b603fc06e4097812e027406e802107ce073402e822f02f2227c2fd81a7029d) (ReplayFast.packedGroup 5 0x11b40868827165d001e006846d021a001c2d787568047060c2584021903603543b94017801e0084009806d002e03340018431000200140ec8054802f003c01081550072008c2fb80168047000c2188001001e0084009806d063e008c0aa8039004217dc4e387728047003c010801300da10c40018311000100860018431000208bc06e800f0042008c2f485eb004a227a011c021000610c4000822f02aa00e40078023113e17ec012c08d0eb9008e010800300460cbc00240238042000c2188001045e003c0aa80390eba249c47b81eb09510086007805b02f200840668003091e10c40008989000a16c404a8b2a8043003c02d8179000610c40008155007200842f4801714950086218800f00b605e400180010eca21740028193000610c400080050f1603740aa8039001e016c0bc8a4b00ba227c28e8b2b010e1d9442e86a90e0e1ca43a98021090e123423083a508320f4411c804b128a0ca2010c78b001e037421881550072016c0bc80030002292c59580870e521d4c02e889f05221b5435480050a3a1d9423083a50832130404783d08007055401c804502aa00e400780030046053c01081108007055401c800f036606940bc83ef02fe000c1ff402382f2004c0d083ef030208b2010c0a3031d006e0d0801304de09ac1bc401990362ab41144011801e111c03e8027040d0026010803880070fbc0854001800203740aa8039001e001400181350f921efc3b685eb0bee0cbc08d80e90541000e0078003002605e419880030262022c00080dd02aa00e400785f7048a042c0ba80130012053403d83710066018a004c00f0bee042c12283550146001428784cb01ba17ac0098219035604745298729125a091c033803310a9000e00780010f1602cc18980e102f100060aa803900020eb43e440018032000444182150ae1000600c800f034a05e41988005074a006400d800f034a05e406e8155007221740598011010204242f584190002123c4ea86c30d821ab436486d70792107c24484c1097604040b680ae8003055401c800f0432028c0d4838706aa106406e85eb002204243b2885d000a0e940d28179010e2cac004804107a21a9c354868511d622bc4968753096600bc56482910c12000c00081d102ad000e304800f000a000c06888c703c608aa004c1a90146007405881330012041c032401d843a088a00cc019003a04c406e80c70009007600283a50a22132c0aa8039001e086400d81a512c205e4059801d010214a420c8023019a123c4ea896b0d86010445a88d08047028c00682190352037c1c380c100820f443538b2b11d6044a00ec00f02aa00e40518219034a)) (q (ReplayFast.packedGroup 3 0x1e2a00cc00d001e0374004801b02f20c7c00ac01f002300a406e400d802e000c007800d110600044088013062201b2006c00d01ba002400789ff0031003600681790022035400a831310a9005606e8009001e07f424f8228802300340bc8311002a00340bc80dd0012003c3e482190146014c00e878b0a5211b4065806b01ae07940af82990b1e004200ec00d14f9005600680dd000600540108033013900560068179062200340bc801501aa0c4c198876c802b1f2400a878b001e037400480a3000611b4041806b003a04b409182330046116200ac00d062605e2006c0dd0012003c009805b002a01a2002c0dd000a) (ReplayFast.packedGroup 2 0x5800d002e001444180dd0012003c009806d0006000410a8071063e1e02002c011000e003400a822f001e0374004801b02f2053c06e800f0012028c00b8057000617ac0024007801a005400780dd0012006c0bc802b01ba00240068019000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h60 h100 h107 h125 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4031 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,Z909,(R u37 (R u7 Z1971 7) 37),Z3308⟩,⟨⟨(R u71 Z328 71),Z4136,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1126,(R u37 Z2291 37),Z3575⟩,⟨(R Z519 u43 43),Z1367,Z2630,Z3823⟩,⟨(R u71 Z749 71),Z1641,Z2869,Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,Z950,Z2051,Z3337⟩,⟨⟨(R u71 Z368 71),(R Z4164 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),(R u126 Z2374 126),Z3644⟩,⟨Z573,(R u28 Z1411 28),(R u36 Z2666 36),Z3868⟩,⟨Z790,(R u36 Z1723 36),(R u57 Z2918 57),Z3973⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,Z1000,Z2143,Z3433⟩,⟨Z452,Z1209,Z2461,Z3710⟩,⟨Z605,Z1537,(R u37 Z2710 37),Z3903⟩,⟨(R u65 Z840 65),(R Z1814 u100 100),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨Z288,(R Z4102 u127 127),Z288,Z288⟩,Z1076,(R u36 Z2234 36),Z3508⟩,⟨Z478,(R u57 Z1239 57),Z2565,Z3775⟩,⟨Z691,Z1569,(R u126 Z2799 126),Z3931⟩,⟨Z883,Z1905,(R Z3233 u61 61),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,Z913,(R u101 (R u71 Z1997 71) 101),Z3321⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4148,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),Z2333,Z3593⟩,⟨Z525,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2645 u123 123),Z3828⟩,⟨Z761,(R Z1654 u92 92),Z2882,Z3956⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4059 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,(R Z2058 u100 100),Z3384⟩,⟨Z387,Z1184,Z2385,Z3653⟩,⟨Z579,(R Z1473 u61 61),Z2678,Z3882⟩,⟨Z796,(R u36 Z1728 36),(R u57 Z2926 57),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4083,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1018 u92 92),(R Z2165 u105 105),Z3445⟩,⟨Z457,Z1217,Z2487,Z3733⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R u126 Z1541 126),Z2754,(R Z3908 u93 93)⟩,⟨Z864,(R u36 Z1839 36),(R u126 (R u125 Z3186 125) 126),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4120,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1083,(R u107 Z2250 107),Z3515⟩,⟨Z482,(R u57 Z1253 57),(R (R Z2588 u113 113) u122 122),Z3782⟩,⟨Z704,Z1585,Z2811,(R Z3938 u127 127)⟩,⟨Z894,(R u37 Z1915 37),Z3264,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u36 Z2022 36),Z3327⟩,⟨⟨(R u7 Z340 7),Z4153,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1158 71),Z2344,Z3613⟩,⟨(R u107 Z535 107),(R u28 Z1396 28),(R u36 Z2650 36),Z3832⟩,⟨Z771,(R Z1658 u92 92),Z2906,Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4064 u93 93) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z972 28),Z2117,Z3393⟩,⟨(R u65 Z424 65),Z1194,(R (R Z2432 u109 109) u127 127),Z3660⟩,⟨Z587,Z1503,Z2686,Z3886⟩,⟨Z802,Z1755,(R u57 Z2954 57),Z3982⟩⟩,⟨⟨⟨Z179,Z4090,Z179,Z179⟩,Z1023,(R u107 Z2205 107),Z3454⟩,⟨Z461,Z1222,(R u57 Z2499 57),Z3757⟩,⟨Z657,(R u126 Z1545 126),Z2766,Z3919⟩,⟨Z873,(R u36 Z1844 36),(R u126 (R u125 Z3193 125) 126),(R Z4001 u93 93)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4125,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1095,(R u107 Z2256 107),Z3563⟩,⟨Z486,Z1313,(R Z2593 u122 122),Z3787⟩,⟨(R u71 Z733 71),(R (R Z1605 u93 93) u127 127),Z2824,Z3942⟩,⟨Z901,(R u101 Z1934 101),Z3284,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,Z944,(R u36 Z2028 36),Z3333⟩,⟨⟨(R u71 Z363 71),Z4158,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1167 71),(R u126 Z2367 126),Z3617⟩,⟨(R u28 Z558 28),(R u28 Z1402 28),(R u36 Z2657 36),Z3840⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),Z2911,Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4069,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z987 28),Z2139,Z3424⟩,⟨Z444,Z1198,Z2451,Z3670⟩,⟨(R Z597 u92 92),Z1511,(R Z2696 u100 100),Z3899⟩,⟨Z807,(R Z1760 u100 100),(R u57 Z3012 57),Z3986⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4095,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1046 u5 5),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3472⟩,⟨Z472,Z1227,Z2560,Z3761⟩,⟨Z675,Z1560,(R u126 Z2793 126),Z3926⟩,⟨Z879,(R u37 (R Z1888 u5 5) 37),(R u126 Z3200 126),Z4007⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4131 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1102,Z2265,Z3569⟩,⟨Z490,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2615,Z3801⟩,⟨(R u71 Z742 71),Z1630,(R (R Z2858 u117 117) u127 127),Z3946⟩,⟨Z905,(R u101 Z1939 101),(R u126 Z3304 126),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4033 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z910,(R u37 (R u7 Z1973 7) 37),Z3309⟩,⟨⟨(R u71 Z330 71),(R Z4137 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1127,(R Z2299 u61 61),Z3578⟩,⟨Z520,Z1384,(R (R Z2641 u113 113) u123 123),Z3825⟩,⟨(R u71 Z751 71),Z1642,Z2873,Z3953⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4055 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,Z2052,Z3338⟩,⟨⟨(R u71 Z369 71),(R (R Z4166 u60 60) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),(R u126 Z2375 126),Z3645⟩,⟨Z574,(R Z1469 u61 61),Z2674,Z3875⟩,⟨Z791,(R u36 Z1724 36),(R u57 Z2920 57),Z3974⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4075,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1002,Z2156,Z3436⟩,⟨Z453,Z1210,Z2484,Z3712⟩,⟨Z609,Z1538,(R u37 Z2716 37),Z3904⟩,⟨(R u65 Z843 65),(R u36 Z1819 36),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3993⟩⟩,⟨⟨⟨Z289,Z4114,Z289,Z289⟩,Z1077,Z2236,Z3509⟩,⟨Z479,(R u57 Z1242 57),Z2566,Z3776⟩,⟨Z699,Z1571,(R Z2802 u117 117),Z3932⟩,⟨Z884,(R u37 Z1909 37),(R Z3234 u61 61),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,Z916,(R u101 (R u71 Z1999 71) 101),Z3322⟩,⟨⟨Z334,Z4149,Z334,Z334⟩,(R u7 Z1145 7),Z2336,Z3594⟩,⟨(R u107 Z526 107),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2646 u113 113) u123 123),Z3829⟩,⟨Z768,(R Z1655 u92 92),Z2884,(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4060 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,Z966,(R Z2060 u100 100),Z3385⟩,⟨(R u1 Z398 1),Z1186,Z2392,Z3654⟩,⟨Z581,Z1500,Z2680,Z3883⟩,⟨Z798,Z1729,(R u57 Z2927 57),(R Z3979 u127 127)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4084,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1020 u92 92),(R (R Z2166 u105 105) u122 122),Z3449⟩,⟨Z458,Z1219,(R u57 Z2490 57),Z3746⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u126 Z1542 126),Z2757,Z3909⟩,⟨Z865,(R u36 Z1840 36),(R u126 (R u125 Z3187 125) 126),(R Z3998 u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4121,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1086,(R u107 Z2252 107),Z3524⟩,⟨Z483,(R u57 Z1254 57),(R (R Z2589 u113 113) u122 122),Z3783⟩,⟨(R u7 Z707 7),(R (R Z1601 u93 93) u127 127),Z2813,Z3939⟩,⟨Z895,Z1931,Z3272,(R Z4018 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,Z932,(R u36 Z2023 36),Z3328⟩,⟨⟨Z360,Z4154,Z360,Z360⟩,(R u71 Z1161 71),Z2347,Z3614⟩,⟨(R u107 Z538 107),(R u28 Z1397 28),Z2651,Z3833⟩,⟨Z772,(R u37 (R u1 Z1666 1) 37),Z2907,Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4065,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 Z981 28),Z2126,Z3394⟩,⟨(R (R Z436 u89 89) u105 105),Z1195,Z2435,Z3663⟩,⟨(R Z593 u92 92),Z1505,Z2688,Z3895⟩,⟨Z803,Z1757,(R u57 Z2955 57),(R Z3983 u93 93)⟩⟩,⟨⟨⟨Z181,Z4091,Z181,Z181⟩,Z1025,(R u107 Z2214 107),Z3456⟩,⟨Z467,Z1223,(R u57 Z2503 57),Z3758⟩,⟨Z659,(R u126 Z1546 126),Z2769,Z3920⟩,⟨Z875,(R u37 Z1873 37),(R u126 (R u125 Z3194 125) 126),Z4002⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4126 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1098,(R u107 Z2259 107),Z3564⟩,⟨Z487,Z1331,Z2594,Z3789⟩,⟨(R u71 Z736 71),Z1606,Z2829,Z3943⟩,⟨Z902,(R u101 Z1936 101),(R u126 Z3301 126),Z4023⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4047 u60 60),Z61,Z61⟩,Z945,(R u36 Z2029 36),Z3334⟩,⟨⟨(R u71 Z365 71),(R Z4159 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1169 71),(R u126 Z2369 126),Z3618⟩,⟨(R u28 Z560 28),(R u28 Z1405 28),(R u36 Z2659 36),Z3854⟩,⟨Z778,(R u101 (R u65 Z1692 65) 101),(R u57 Z2914 57),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4070,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z993,Z2140,Z3425⟩,⟨Z446,Z1200,Z2456,Z3674⟩,⟨(R Z598 u92 92),Z1512,(R Z2698 u100 100),Z3900⟩,⟨Z810,(R Z1761 u100 100),(R u57 Z3014 57),Z3988⟩⟩,⟨⟨⟨Z261,Z4096,Z261,Z261⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3477⟩,⟨Z473,Z1228,Z2562,Z3762⟩,⟨Z676,Z1562,(R u126 Z2794 126),Z3927⟩,⟨Z880,(R u101 Z1889 101),(R u126 Z3204 126),Z4008⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4133,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1115,Z2268,Z3570⟩,⟨Z492,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2616,Z3803⟩,⟨(R u71 Z745 71),Z1634,Z2859,Z3947⟩,⟨Z906,(R u101 Z1940 101),(R u126 Z3305 126),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4034 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,Z911,(R u37 (R u7 Z1974 7) 37),Z3310⟩,⟨⟨(R u71 Z331 71),(R Z4139 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1128,Z2329,Z3589⟩,⟨Z522,(R (R Z1388 u89 89) u92 92),(R (R Z2642 u113 113) u123 123),Z3826⟩,⟨Z754,Z1652,Z2880,Z3954⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4056 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,Z2053,Z3339⟩,⟨(R u71 Z370 71),Z1177,(R Z2377 u109 109),Z3651⟩,⟨Z576,(R Z1470 u61 61),Z2675,Z3880⟩,⟨Z794,(R u36 Z1726 36),(R u57 Z2921 57),Z3975⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4076 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1009,Z2158,Z3437⟩,⟨Z455,Z1213,Z2485,Z3713⟩,⟨(R Z621 u5 5),(R u126 Z1539 126),(R Z2722 u61 61),Z3905⟩,⟨(R u65 Z849 65),(R u36 Z1822 36),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3994⟩⟩,⟨⟨⟨Z290,Z4115,Z290,Z290⟩,Z1079,(R u36 Z2238 36),Z3512⟩,⟨Z480,(R u57 Z1248 57),Z2567,Z3778⟩,⟨Z701,Z1572,Z2806,(R Z3933 u60 60)⟩,⟨Z891,(R u37 Z1911 37),(R Z3235 u61 61),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u101 (R u71 Z2000 71) 101),Z3324⟩,⟨⟨(R u7 Z338 7),(R Z4150 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1146 7),Z2340,Z3595⟩,⟨(R u107 Z529 107),(R (R Z1392 u92 92) u123 123),Z2647,Z3830⟩,⟨Z769,Z1656,Z2885,(R Z3959 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4061 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u57 Z2070 57),Z3386⟩,⟨(R u65 Z415 65),Z1191,(R Z2404 u43 43),Z3656⟩,⟨Z583,Z1501,Z2682,Z3884⟩,⟨Z800,Z1730,(R u57 Z2928 57),Z3980⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4085,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1021 u92 92),(R (R Z2167 u105 105) u122 122),Z3451⟩,⟨Z459,Z1220,(R u57 Z2493 57),Z3753⟩,⟨Z652,Z1543,Z2760,Z3910⟩,⟨Z869,(R u36 Z1842 36),(R u126 (R u125 Z3188 125) 126),Z3999⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4123,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1089,(R u107 Z2253 107),Z3531⟩,⟨Z484,Z1288,(R (R Z2591 u113 113) u122 122),Z3784⟩,⟨(R u7 Z714 7),(R (R Z1602 u93 93) u127 127),Z2815,Z3940⟩,⟨Z897,(R u101 Z1932 101),Z3273,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4044,(R u65 Z33 65),(R u65 Z33 65)⟩,Z935,Z2025,Z3330⟩,⟨⟨(R u71 Z361 71),(R Z4155 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1163 71),(R Z2353 u62 62),Z3615⟩,⟨Z540,(R u28 Z1399 28),(R u36 Z2653 36),Z3835⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),Z2909,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4066,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 Z984 28),Z2135,Z3397⟩,⟨Z440,Z1196,Z2439,Z3665⟩,⟨(R Z595 u92 92),Z1506,Z2691,Z3896⟩,⟨Z804,Z1758,(R u57 Z2956 57),Z3984⟩⟩,⟨⟨⟨Z184,Z4092,Z184,Z184⟩,Z1028,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3458⟩,⟨Z469,Z1225,Z2541,Z3759⟩,⟨Z667,Z1553,Z2772,Z3921⟩,⟨Z876,(R u37 Z1879 37),(R u126 Z3198 126),Z4004⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4127 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1100,Z2261,Z3566⟩,⟨Z488,(R (R Z1335 u89 89) u92 92),Z2613,Z3791⟩,⟨(R u71 Z739 71),(R u28 Z1611 28),Z2839,(R Z3944 u93 93)⟩,⟨Z903,(R u101 Z1937 101),(R u126 Z3302 126),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4049 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,Z947,(R u36 Z2030 36),Z3335⟩,⟨⟨(R u71 Z366 71),(R Z4161 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1171 71),(R u126 Z2371 126),Z3619⟩,⟨(R u28 Z563 28),(R u28 Z1406 28),Z2660,Z3861⟩,⟨Z779,(R u101 (R u65 Z1698 65) 101),(R u57 Z2916 57),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4072,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z997,Z2141,Z3427⟩,⟨Z450,Z1201,Z2458,Z3707⟩,⟨Z599,Z1514,(R Z2699 u100 100),Z3901⟩,⟨Z811,Z1765,Z3095,Z3989⟩⟩,⟨⟨⟨Z264,(R Z4097 u60 60),Z264,Z264⟩,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3483⟩,⟨Z476,Z1229,Z2563,Z3763⟩,⟨Z678,Z1566,(R u126 Z2796 126),Z3928⟩,⟨Z881,(R u101 Z1890 101),(R u126 (R Z3210 u122 122) 126),Z4010⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4134,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1123,(R Z2275 u100 100),Z3572⟩,⟨Z493,(R (R Z1339 u89 89) u122 122),Z2619,Z3806⟩,⟨(R u71 Z746 71),Z1635,Z2862,Z3949⟩,⟨Z907,(R u101 Z1941 101),(R u126 Z3306 126),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4035,(R u65 Z21 65),(R u65 Z21 65)⟩,Z912,(R u101 (R u71 Z1988 71) 101),Z3319⟩,⟨⟨(R u71 Z332 71),Z4147,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),Z2330,Z3591⟩,⟨(R u107 Z523 107),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2644 u113 113) u123 123),Z3827⟩,⟨Z758,(R Z1653 u92 92),Z2881,Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4058 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,Z2057,Z3382⟩,⟨Z386,Z1182,Z2382,Z3652⟩,⟨Z577,(R Z1472 u61 61),Z2677,Z3881⟩,⟨Z795,(R u36 Z1727 36),(R u57 Z2922 57),Z3976⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4078 u127 127),(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1017 u92 92),(R (R Z2164 u105 105) u122 122),Z3439⟩,⟨Z456,Z1215,Z2486,Z3715⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z1540,Z2753,Z3906⟩,⟨(R (R Z859 u89 89) u113 113),(R u36 Z1823 36),(R (R Z3104 u92 92) u122 122),Z3995⟩⟩,⟨⟨⟨Z293,Z4119,Z293,Z293⟩,Z1080,(R u36 Z2241 36),Z3514⟩,⟨Z481,(R u57 Z1251 57),Z2580,Z3780⟩,⟨Z702,Z1584,Z2808,(R Z3934 u60 60)⟩,⟨Z892,(R u37 Z1912 37),(R Z3237 u61 61),(R Z4016 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,Z921,Z2011,Z3325⟩,⟨⟨(R u7 Z339 7),(R Z4152 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1149 7),Z2342,Z3596⟩,⟨Z531,(R u28 Z1395 28),Z2648,Z3831⟩,⟨Z770,(R Z1657 u92 92),Z2898,Z3960⟩⟩,⟨⟨⟨Z87,(R (R Z4062 u60 60) u93 93),Z87,Z87⟩,Z970,(R u57 Z2074 57),Z3390⟩,⟨(R u65 Z418 65),Z1193,(R u107 Z2415 107),Z3658⟩,⟨Z585,Z1502,Z2684,Z3885⟩,⟨Z801,Z1732,(R (R u57 Z2929 57) u61 61),Z3981⟩⟩,⟨⟨⟨Z178,Z4086,Z178,Z178⟩,(R Z1022 u92 92),(R (R Z2168 u105 105) u122 122),Z3452⟩,⟨Z460,Z1221,(R u57 Z2497 57),Z3756⟩,⟨Z653,(R u126 Z1544 126),Z2765,Z3914⟩,⟨Z871,(R u36 Z1843 36),(R u126 (R u125 Z3192 125) 126),Z4000⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4124,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1092,(R u107 Z2255 107),Z3534⟩,⟨Z485,(R u28 Z1302 28),(R (R Z2592 u113 113) u122 122),Z3786⟩,⟨(R u7 Z720 7),(R (R Z1603 u93 93) u127 127),Z2817,Z3941⟩,⟨Z899,(R u101 Z1933 101),Z3274,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z938,Z2026,Z3331⟩,⟨⟨(R u71 Z362 71),(R Z4157 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1165 71),Z2366,Z3616⟩,⟨Z546,(R u28 Z1400 28),Z2654,Z3837⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),Z2910,(R Z3964 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4068,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 Z985 28),Z2138,Z3417⟩,⟨Z443,Z1197,Z2445,Z3666⟩,⟨(R Z596 u92 92),Z1508,(R Z2694 u100 100),Z3898⟩,⟨Z806,(R Z1759 u100 100),(R u57 Z3010 57),Z3985⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4094,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1032,(R u107 (R Z2218 u105 105) 107),Z3469⟩,⟨Z470,Z1226,Z2544,Z3760⟩,⟨Z673,Z1557,(R u126 Z2790 126),Z3922⟩,⟨Z877,(R u37 Z1880 37),(R u126 Z3199 126),Z4006⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4130 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1101,Z2262,Z3568⟩,⟨Z489,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2614,Z3792⟩,⟨(R u71 Z740 71),(R u28 Z1623 28),(R (R Z2856 u117 117) u127 127),Z3945⟩,⟨Z904,(R u101 Z1938 101),(R u126 Z3303 126),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4050 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,Z948,Z2031,Z3336⟩,⟨⟨(R u71 Z367 71),(R Z4162 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1172 71),(R u126 Z2372 126),Z3620⟩,⟨Z568,(R u28 Z1408 28),(R u36 Z2663 36),Z3866⟩,⟨Z787,Z1712,(R u57 Z2917 57),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4073,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z999,Z2142,Z3430⟩,⟨Z451,Z1202,Z2460,Z3708⟩,⟨Z602,Z1517,(R u37 Z2703 37),Z3902⟩,⟨Z833,(R Z1791 u43 43),(R (R Z3099 u122 122) u123 123),Z3990⟩⟩,⟨⟨⟨Z267,(R Z4098 u60 60),Z267,Z267⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2223,Z3500⟩,⟨Z477,Z1231,Z2564,Z3764⟩,⟨Z690,Z1568,(R u126 Z2797 126),Z3930⟩,⟨Z882,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R Z3232 u61 61),Z4011⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4135,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1124,(R u37 Z2278 37),Z3574⟩,⟨(R Z515 u43 43),Z1341,Z2627,Z3809⟩,⟨(R u71 Z748 71),Z1636,Z2868,Z3950⟩,⟨Z908,(R u37 (R u7 Z1962 7) 37),Z3307,Z4030⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
