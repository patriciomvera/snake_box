import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2271988 : Store4 := (node (node (node (node (node (lf 155653) (lf 35738356244511) (lf 1974385) (lf 155653)) (node (lf 1270064576834289691) (lf 44535120437257) (lf 3178765) (lf 1270064576834289691)) (node (lf 1035927981531660455) (lf 14564376776) (lf 1376296) (lf 1035927981531660455)) (node (lf 35737416605713) (lf 860263) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 13423149193) (lf 106115691405487) (lf 9445818464107209818288) (lf 13423149193)) (node (lf 4228112407) (lf 15705260236) (lf 3227943) (lf 4228112407)) (node (lf 1400875) (lf 69825498701855) (lf 2080894) (lf 1400875)) (node (lf 106114751766697) (lf 7047028777) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 5435957257) (lf 9371810785588751483038) (lf 69827243663455) (lf 5435957257)) (node (lf 4362346513) (lf 62127843385361) (lf 3227975) (lf 4362346513)) (node (lf 59926672416805) (lf 53332488618016) (lf 59926672416805) (lf 59926672416805)) (node (lf 34638307680279) (lf 62129722712109) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 5838921751) (lf 140750441808032) (lf 141304358772929) (lf 5838921751)) (node (lf 2751766533) (lf 753746) (lf 3277151) (lf 2751766533)) (node (lf 4058562945784431853606) (lf 1892455) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 466985) (lf 69826572574823) (lf 466985) (lf 466985)))) (node (node (node (lf 4630585349) (lf 69823350956087) (lf 508967238281003056) (lf 4630585349)) (node (lf 119859250970779) (lf 468418346611163144) (lf 3244303) (lf 119859250970779)) (node (lf 26940786663433) (lf 6376087579) (lf 1409068) (lf 26940786663433)) (node (lf 62126769446953) (lf 62129454243881) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 112711552868493) (lf 106115691372703) (lf 1007699) (lf 112711552868493)) (node (lf 10805829787) (lf 7315529805) (lf 3309867) (lf 10805829787)) (node (lf 1342130966160048171) (lf 12913153249393756520478) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 132504104607917) (lf 132506789159081) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 11879456905) (lf 35738356260897) (lf 69827176415294) (lf 11879456905)) (node (lf 10625756967207516225552) (lf 132506252353741) (lf 3244363) (lf 10625756967207516225552)) (node (lf 3984766962290204639244) (lf 9445746397716005126304) (lf 3984766962290204639244) (lf 3984766962290204639244)) (node (lf 279253966913847318) (lf 62129722466349) (lf 279253966913847318) (lf 279253966913847318))) (node (node (lf 12215107735) (lf 4899512325) (lf 1157564758318907584) (lf 12215107735)) (node (lf 56628003282983) (lf 51682885648454) (lf 3285391) (lf 56628003282983)) (node (lf 12819226791) (lf 468430992672604198) (lf 12819226791) (lf 12819226791)) (node (lf 4501284810151336230938) (lf 61030076833839) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 2751537157) (lf 34638576148511) (lf 141303419363561) (lf 2751537157)) (node (lf 1319053) (lf 8560226109437932765320) (lf 3211543) (lf 1319053)) (node (lf 3837174991453258285064) (lf 6510321741) (lf 131954281152576) (lf 3837174991453258285064)) (node (lf 91882494582086001678942224) (lf 7584161865) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 148437157003280) (lf 105015911309487) (lf 679987) (lf 148437157003280)) (node (lf 10671579287) (lf 14832738501) (lf 3178813) (lf 10671579287)) (node (lf 12550774955) (lf 140202833862815) (lf 12550774955) (lf 12550774955)) (node (lf 132503030800529) (lf 7449960547) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 3422740499) (lf 292768064666533936) (lf 140203773386943) (lf 3422740499)) (node (lf 12953329809) (lf 132506252353681) (lf 3178833) (lf 12953329809)) (node (lf 129754184654988) (lf 7181492323) (lf 129754184654988) (lf 129754184654988)) (node (lf 104465886920854) (lf 132507057627309) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 3758358550) (lf 1630279) (lf 3219847) (lf 3758358550)) (node (lf 1324114368627277863) (lf 122610110881991) (lf 3187075) (lf 1324114368627277863)) (node (lf 35737416622125) (lf 131407143297191) (lf 35737416622125) (lf 35737416622125)) (node (lf 12752216218) (lf 13503584177088541573166) (lf 12752216218) (lf 12752216218)))) (node (node (node (lf 4899282953) (lf 69823216672815) (lf 141303419347177) (lf 4899282953)) (node (lf 4228128799) (lf 876635) (lf 3244315) (lf 4228128799)) (node (lf 127555161366694) (lf 1826911) (lf 1835104) (lf 127555161366694)) (node (lf 132503030849709) (lf 7047028777) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 1187857) (lf 140200551866527) (lf 8523833403) (lf 1187857)) (node (lf 1318945) (lf 1712209) (lf 3326269) (lf 1318945)) (node (lf 15772115115) (lf 53332690051105) (lf 15772115115) (lf 15772115115)) (node (lf 3959873587) (lf 15906726059) (lf 3959873587) (lf 3959873587))) (node (node (lf 3691175955) (lf 106115624206496) (lf 1153061708313116862) (lf 3691175955)) (node (lf 1400999) (lf 6107619411) (lf 3342673) (lf 1400999)) (node (lf 7449468971) (lf 59380608024612) (lf 7449468971) (lf 7449468971)) (node (lf 466999) (lf 1957999) (lf 466999) (lf 466999))) (node (node (lf 1269787) (lf 179227241136199) (lf 3285391) (lf 1269787)) (node (lf 15503532199) (lf 999917878962077846) (lf 102265856147496) (lf 15503532199)) (node (lf 62126769446959) (lf 127558852591782) (lf 62126769446959) (lf 62126769446959)) (node (lf 173726931304492) (lf 140203907735783) (lf 173726931304492) (lf 173726931304492))))) (node (node (node (node (lf 17314234372) (lf 69823350956091) (lf 62129856716849) (lf 17314234372)) (node (lf 12550660251) (lf 57729796874249) (lf 3195149) (lf 12550660251)) (node (lf 1384489) (lf 1794139) (lf 100067101294636) (lf 1384489)) (node (lf 62126769446957) (lf 7047274569) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 1207006482650996740) (lf 106115691405471) (lf 9445818464106941382832) (lf 1207006482650996740)) (node (lf 6375596055) (lf 1679437) (lf 3309863) (lf 6375596055)) (node (lf 32438747504683) (lf 52232909938719) (lf 32438747504683) (lf 32438747504683)) (node (lf 97318390276241) (lf 132506789404873) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 3288604689) (lf 9371810785588483047582) (lf 69826438225983) (lf 3288604689)) (node (lf 6509830161) (lf 62128917192721) (lf 3342663) (lf 6509830161)) (node (lf 59927477755949) (lf 141302345441489) (lf 59927477755949) (lf 59927477755949)) (node (lf 279253966913945638) (lf 7315742765) (lf 279253966913945638) (lf 279253966913945638))) (node (node (lf 47832446984211) (lf 1613893) (lf 141303419248833) (lf 47832446984211)) (node (lf 3020201989) (lf 671812) (lf 3318163) (lf 3020201989)) (node (lf 11879702695) (lf 61029808365607) (lf 11879702695) (lf 11879702695)) (node (lf 1531963) (lf 62129856897071) (lf 1531963) (lf 1531963)))) (node (node (node (lf 4630618117) (lf 69823350956079) (lf 508967238012370992) (lf 4630618117)) (node (lf 1319067) (lf 468418346611146760) (lf 3260687) (lf 1319067)) (node (lf 26940786647049) (lf 122060556427418) (lf 102266795671606) (lf 26940786647049)) (node (lf 62125695639569) (lf 7047274537) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 13758734477) (lf 140200686117047) (lf 1007667) (lf 13758734477)) (node (lf 10805829783) (lf 5436448781) (lf 3178801) (lf 10805829783)) (node (lf 1342130966965370923) (lf 12913288357382577635358) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 132503030833297) (lf 1925227) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 11879587985) (lf 35738356162593) (lf 69826371108926) (lf 11879587985)) (node (lf 12953329823) (lf 123709085556881) (lf 3260747) (lf 12953329823)) (node (lf 96768634470540) (lf 9445746396616225063072) (lf 96768634470540) (lf 96768634470540)) (node (lf 12752183462) (lf 7315497005) (lf 12752183462) (lf 12752183462))) (node (node (lf 14362591383) (lf 630853) (lf 141303352131776) (lf 14362591383)) (node (lf 56628540153895) (lf 51682885648406) (lf 3309935) (lf 56628540153895)) (node (lf 16040583343) (lf 495453140528185382) (lf 16040583343) (lf 16040583343)) (node (lf 4501284809600976371738) (lf 69826438324271) (lf 4501284809600976371738) (lf 4501284809600976371738)))) (node (node (node (lf 4899020805) (lf 69823216705591) (lf 141303419363537) (lf 4899020805)) (node (lf 1810573) (lf 8560262142083443769480) (lf 3227927) (lf 1810573)) (node (lf 3837174995301750325256) (lf 1567305453124927564) (lf 1572928) (lf 3837174995301750325256)) (node (lf 91882494649641645491191824) (lf 7584161833) (lf 91882494649641645491191824) (lf 91882494649641645491191824))) (node (node (lf 1302673) (lf 105015911309471) (lf 67076786634802) (lf 1302673)) (node (lf 12819095707) (lf 15906480325) (lf 3195197) (lf 12819095707)) (node (lf 15772000427) (lf 140202699612375) (lf 15772000427) (lf 15772000427)) (node (lf 132504104607889) (lf 7449960491) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 369322658980085779) (lf 292768064666533920) (lf 140754603065566) (lf 369322658980085779)) (node (lf 15100813457) (lf 712787) (lf 3211601) (lf 15100813457)) (node (lf 1433647) (lf 6644342821) (lf 1433647) (lf 1433647)) (node (lf 4362543159) (lf 131957302051020) (lf 4362543159) (lf 4362543159))) (node (node (lf 3758276616) (lf 56630687899719) (lf 3227907) (lf 3758276616)) (node (lf 1324114369164197927) (lf 122060287959238) (lf 3219847) (lf 1324114369164197927)) (node (lf 62125695688749) (lf 130857454854342) (lf 62125695688749) (lf 62125695688749)) (node (lf 104466155389082) (lf 13503584176538450182190) (lf 104466155389082) (lf 104466155389082)))) (node (node (node (lf 9740205152083120300036) (lf 69823216672799) (lf 132507057856689) (lf 9740205152083120300036)) (node (lf 6375612447) (lf 181426532859980) (lf 3277083) (lf 6375612447)) (node (lf 127554691580040) (lf 69825498701915) (lf 131956831289446) (lf 127554691580040)) (node (lf 106114751783081) (lf 7584161865) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 1140957193) (lf 140200551833775) (lf 8255266875) (lf 1140957193)) (node (lf 4362346527) (lf 62128917192781) (lf 3211583) (lf 4362346527)) (node (lf 1417261) (lf 53332555735073) (lf 1417261) (lf 1417261)) (node (lf 3691405331) (lf 16040943787) (lf 3691405331) (lf 3691405331))) (node (node (lf 5838659603) (lf 140750441922736) (lf 140203706269886) (lf 5838659603)) (node (lf 1392806) (lf 5839151123) (lf 3178845) (lf 1392806)) (node (lf 4228243495) (lf 57181181870116) (lf 4228243495) (lf 4228243495)) (node (lf 4362543145) (lf 62129856929895) (lf 4362543145) (lf 4362543145))) (node (node (lf 50031738740763) (lf 127008023060679) (lf 3326211) (lf 50031738740763)) (node (lf 100617059377319) (lf 122060220711062) (lf 105564391079976) (lf 100617059377319)) (node (lf 35737416605737) (lf 130857387475110) (lf 35737416605737) (lf 35737416605737)) (node (lf 1564735) (lf 132507192058031) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 872488965) (lf 35738356211759) (lf 62129722499121) (lf 872488965)) (node (lf 14698143899) (lf 468418346611163204) (lf 3162383) (lf 14698143899)) (node (lf 26940786663461) (lf 6376104027) (lf 105564659515436) (lf 26940786663461)) (node (lf 62125695672337) (lf 7047274537) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 11611021453) (lf 140200686117051) (lf 9445818463007429755056) (lf 11611021453)) (node (lf 6375858207) (lf 5436448837) (lf 3326247) (lf 6375858207)) (node (lf 58827026571307) (lf 69825364451359) (lf 58827026571307) (lf 58827026571307)) (node (lf 132503030833321) (lf 132506789404841) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 5436088337) (lf 1581121) (lf 69827176546398) (lf 5436088337)) (node (lf 6510092321) (lf 12396644407632368042000) (lf 3162443) (lf 6510092321)) (node (lf 2213825486369090469900) (lf 8302034753247350751392) (lf 2213825486369090469900) (lf 2213825486369090469900)) (node (lf 279253966913945622) (lf 7584194637) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 10256777044239291965458) (lf 5167980613) (lf 141304291786976) (lf 10256777044239291965458)) (node (lf 1368103) (lf 753732) (lf 3309933) (lf 1368103)) (node (lf 12819226795) (lf 495453140528414790) (lf 12819226795) (lf 12819226795)) (node (lf 34638710399027) (lf 69826572574767) (lf 34638710399027) (lf 34638710399027)))) (node (node (node (lf 4630814725) (lf 69823350956063) (lf 508966138500743216) (lf 4630814725)) (node (lf 1269901) (lf 119310502109321) (lf 3293455) (lf 1269901)) (node (lf 2066251531580122365960) (lf 1810525) (lf 1490998) (lf 2066251531580122365960)) (node (lf 62126769446929) (lf 57731273269289) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 253969) (lf 140200686117039) (lf 811091) (lf 253969)) (node (lf 12819112095) (lf 6241755205) (lf 3309873) (lf 12819112095)) (node (lf 11745468587) (lf 140202833862875) (lf 11745468587) (lf 11745468587)) (node (lf 106114751733905) (lf 7449976939) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 7674638256168252833928) (lf 35738221944865) (lf 141304358887647) (lf 7674638256168252833928)) (node (lf 15100813471) (lf 132506252353737) (lf 3293515) (lf 15100813471)) (node (lf 129754184655018) (lf 843875) (lf 129754184655018) (lf 129754184655018)) (node (lf 12752183446) (lf 13429734148749316948012) (lf 12752183446) (lf 12752183446))) (node (node (lf 2214780937) (lf 565253) (lf 3187075) (lf 2214780937)) (node (lf 56628540203047) (lf 47834259308566) (lf 3342703) (lf 56628540203047)) (node (lf 1450033) (lf 131407277777095) (lf 1450033) (lf 1450033)) (node (lf 105015911211163) (lf 69826438291503) (lf 105015911211163) (lf 105015911211163)))) (node (node (node (lf 2751602697) (lf 69823216705583) (lf 141303419363505) (lf 2751602697)) (node (lf 120957017735308) (lf 745549) (lf 3277079) (lf 120957017735308)) (node (lf 3837174995301750308872) (lf 15101305051) (lf 1638472) (lf 3837174995301750308872)) (node (lf 97318524526761) (lf 860233) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 1433745) (lf 140200551866551) (lf 8523833451) (lf 1433745)) (node (lf 12819095703) (lf 15906611405) (lf 3244349) (lf 12819095703)) (node (lf 129205167038635) (lf 140202699579551) (lf 129205167038635) (lf 129205167038635)) (node (lf 8855301943827497320616) (lf 4501501009324950700074) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 1237015) (lf 292768064398032928) (lf 140754603065534) (lf 1237015)) (node (lf 15101075617) (lf 745555) (lf 3244369) (lf 15101075617)) (node (lf 3288719399) (lf 7315431461) (lf 3288719399) (lf 3288719399)) (node (lf 3825655849) (lf 131957302050988) (lf 3825655849) (lf 3825655849))) (node (node (lf 30788473241608) (lf 179226167279687) (lf 3252619) (lf 30788473241608)) (node (lf 11745435815) (lf 122060287959190) (lf 94569274638376) (lf 11745435815)) (node (lf 35737416622121) (lf 130857454854310) (lf 35737416622121) (lf 35737416622121)) (node (lf 12550750362) (lf 132507192090855) (lf 12550750362) (lf 12550750362)))) (node (node (node (lf 110512261177481) (lf 96114251527134608856825886) (lf 132507057660081) (lf 110512261177481)) (node (lf 2080595991) (lf 1794253) (lf 3178785) (lf 2080595991)) (node (lf 1044931881915957384) (lf 69825498701911) (lf 1884262) (lf 1044931881915957384)) (node (lf 132503030849705) (lf 7584161833) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 2214731785) (lf 140200551833759) (lf 8255135803) (lf 2214731785)) (node (lf 6509830175) (lf 62128917192777) (lf 3350935) (lf 6509830175)) (node (lf 33538393350187) (lf 53332622934048) (lf 33538393350187) (lf 33538393350187)) (node (lf 3959840787) (lf 1941613) (lf 3959840787) (lf 3959840787))) (node (node (lf 3691241495) (lf 140750441922720) (lf 141304358904033) (lf 3691241495)) (node (lf 24741763391493) (lf 6241804357) (lf 3277149) (lf 24741763391493)) (node (lf 7449468967) (lf 59380205125668) (lf 7449468967) (lf 7449468967)) (node (lf 4362543145) (lf 69826572574827) (lf 4362543145) (lf 4362543145))) (node (node (lf 50031738707987) (lf 15436677319) (lf 3350935) (lf 50031738707987)) (node (lf 127005875314855) (lf 123709622509769) (lf 126455112319016) (lf 127005875314855)) (node (lf 26941055115281) (lf 1908841) (lf 26941055115281) (lf 26941055115281)) (node (lf 35738356244535) (lf 140203907735727) (lf 35738356244535) (lf 35738356244535))))) (node (node (node (node (lf 2483101701) (lf 35738356211743) (lf 508967238281003088) (lf 2483101701)) (node (lf 14698373275) (lf 468414498119122952) (lf 3211535) (lf 14698373275)) (node (lf 22542605918217) (lf 6241869851) (lf 131952938975276) (lf 22542605918217)) (node (lf 35737416572945) (lf 7584161895) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 13758505101) (lf 106115691372719) (lf 1007715) (lf 13758505101)) (node (lf 3468267126628559306774) (lf 6241787981) (lf 3195179) (lf 3468267126628559306774)) (node (lf 58827831877675) (lf 69825364418591) (lf 58827831877675) (lf 58827831877675)) (node (lf 106114751766673) (lf 128108608430249) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 5436219409) (lf 35738356260913) (lf 69827176546366) (lf 5436219409)) (node (lf 53330676293649) (lf 12396716465226405969936) (lf 3195211) (lf 53330676293649)) (node (lf 3984712917445207425036) (lf 9445746397716005191840) (lf 3984712917445207425036) (lf 3984712917445207425036)) (node (lf 252231819058266134) (lf 7584194605) (lf 252231819058266134) (lf 252231819058266134))) (node (node (lf 118209782210711) (lf 598085) (lf 141304291786944) (lf 118209782210711)) (node (lf 30239724216359) (lf 1761367) (lf 3211631) (lf 30239724216359)) (node (lf 16040452267) (lf 495453140528414758) (lf 16040452267) (lf 16040452267)) (node (lf 67624193466427) (lf 69826438324327) (lf 67624193466427) (lf 67624193466427)))) (node (node (node (lf 1122313) (lf 34638576148527) (lf 141303419363565) (lf 1122313)) (node (lf 1810587) (lf 8560262142083443769540) (lf 3326223) (lf 1810587)) (node (lf 3837174995301750325284) (lf 6510321755) (lf 1523770) (lf 3837174995301750325284)) (node (lf 91880723694654925561987088) (lf 925801) (lf 91880723694654925561987088) (lf 91880723694654925561987088))) (node (node (lf 385041) (lf 140200686117023) (lf 811059) (lf 385041)) (node (lf 14966595743) (lf 14832771277) (lf 3326257) (lf 14966595743)) (node (lf 102816082665643) (lf 140202833862871) (lf 102816082665643) (lf 102816082665643)) (node (lf 132504104607913) (lf 7315742763) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 1812127763) (lf 2398355985748246003744) (lf 141304358887615) (lf 1812127763)) (node (lf 123708011454623) (lf 132505178546321) (lf 3342667) (lf 123708011454623)) (node (lf 129753983303820) (lf 876643) (lf 129753983303820) (lf 129753983303820)) (node (lf 12282282134) (lf 132507057873069) (lf 12282282134) (lf 12282282134))) (node (node (lf 30788473241608) (lf 1671365) (lf 3195139) (lf 30788473241608)) (node (lf 1324087980348211239) (lf 51682885550102) (lf 3252619) (lf 1324087980348211239)) (node (lf 26941189365801) (lf 128108608413863) (lf 26941189365801) (lf 26941189365801)) (node (lf 12752216234) (lf 13503521126143666995246) (lf 12752216234) (lf 12752216234)))) (node (node (node (lf 4899086345) (lf 69823216705567) (lf 132507191877809) (lf 4899086345)) (node (lf 2214846487) (lf 876621) (lf 3195163) (lf 2214846487)) (node (lf 96768366002312) (lf 15101305037) (lf 1753174) (lf 96768366002312)) (node (lf 106114751783085) (lf 860201) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 11678236816) (lf 140200551866543) (lf 8523833435) (lf 11678236816)) (node (lf 14966579351) (lf 8707854109071898083468) (lf 3277117) (lf 14966579351)) (node (lf 12550791339) (lf 1843297) (lf 12550791339) (lf 12550791339)) (node (lf 8855301943827363070096) (lf 16040960235) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 2080563219) (lf 292766964886405152) (lf 140754602934462) (lf 2080563219)) (node (lf 123708011454609) (lf 679955) (lf 3293521) (lf 123708011454609)) (node (lf 7449485359) (lf 59380608024644) (lf 7449485359) (lf 7449485359)) (node (lf 3825655849) (lf 131957301805228) (lf 3825655849) (lf 3825655849))) (node (node (lf 3758358536) (lf 179227241021511) (lf 3260675) (lf 3758358536)) (node (lf 12282306727) (lf 118761685827734) (lf 100066832859176) (lf 12282306727)) (node (lf 62125695688745) (lf 1071984270166769830) (lf 62125695688745) (lf 62125695688745)) (node (lf 35738222026797) (lf 140203907735787) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 13422952585) (lf 106115691405495) (lf 9445818464107210014928) (lf 13422952585)) (node (lf 6375596059) (lf 1925325) (lf 3211559) (lf 6375596059)) (node (lf 127555161366664) (lf 53332690001951) (lf 1966192) (lf 127555161366664)) (node (lf 132504104607919) (lf 62129453998121) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 3288473609) (lf 7084410014100092207262) (lf 2089087) (lf 3288473609)) (node (lf 53330676293663) (lf 53331750363153) (lf 3211591) (lf 53330676293663)) (node (lf 33538393350181) (lf 53332622835744) (lf 33538393350181) (lf 33538393350181)) (node (lf 1499191) (lf 7584194667) (lf 1499191) (lf 1499191))) (node (node (lf 5838725143) (lf 1153027620231053472) (lf 141304358904001) (lf 5838725143)) (node (lf 3020234789) (lf 6174687300) (lf 3211615) (lf 3020234789)) (node (lf 7449600047) (lf 59380607778852) (lf 7449600047) (lf 7449600047)) (node (lf 532537) (lf 62129856929839) (lf 532537) (lf 532537))) (node (node (lf 1270064574955216914) (lf 1646665) (lf 3178761) (lf 1270064574955216914)) (node (lf 15503646887) (lf 15034163414) (lf 131952670539816) (lf 15503646887)) (node (lf 62125695672361) (lf 7584161895) (lf 62125695672361) (lf 62125695672361)) (node (lf 35738356244527) (lf 1080995317913796782) (lf 35738356244527) (lf 35738356244527))))))
set_option maxRecDepth 524288 in
private def p2271988 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10340ae8355021d18e6163847509a918de0ff825489e30314242848b08ee134427084950c6e10c416982d700ca07f427846378be60ab4163833f065618d602d84748c67057420546318022003408a462d8be6121c3168429087618be156848c8c5b121c1ce85ee855b0b8415682e28c570b4c28882e1055a18a623c84dd0625189e23484850916136c270832905a6144417082ad0625013e10186130c2a031402780770c4b0044279402f83c2005403b8045008617340178615073a044c205811507c2189421881b9037a0b8c079800d08de127a312c43906a6186e24f84df0c3603ca311c35505c5188624b807e8c3f121c16b82e3086609ac1a7848c8c3b084c2bb85bc8c3710e4109859d089211a4194461982ea07fc128461789be0ca230ac439013612740384613830e030412a46118176028c038446985aa0c14170404f8406091421c843f066e03142f1858f08d2095420081750916125403281bd05ae013c219834d0b7917be2f9860a8adf0b4c16b84738ade0192184c30908e5127621c80a30bdd026e04c809b0891032624e80c888e7013c239460f88720c842f745d7881a102415d85d68c1b10e410a83e5088d182e3058431037a0b8c136846e8c170d4c303c5f50c0e16321a9c0e108de0b5c219835305c518262fa835f0c0f09ac2464605878a1322301c229033d1806163833e8bff05b413045fd83f609622fdc4a101e517e61f0844489830b1426084a28bef0cfc201844a8beb0efc1a783588be70b5418782e08be30f741df84088bdf085c224426384c60ada2f6c10f01ca0dd22f5c31905d517a607285e780aa07422f2c20b041a11da2f1c439040606522f0c2670515177e21c81948bbb10e42ea45db80aa163a2d7c17f078e16ba2ecc30f0622133a2ebc3dd091917561f084468ba711dc25982768ba303ac1c2834d06d10e661cc82670b1904a6018848b0952126c094807f03d5173e18d83210a8d173600a85cb818601da2e4c019073e04522e3c0110221171616b805900a5170e16b82e08b230f1c2c845bd8872111c0f58159076600c427583ee8b6f0aec2a3455b873216f2044c0890129132e0bd84ca89e7084c0dc81d50ac213c60e184ef81ce168a274c17f0819138e247827889af00940a544bd846a07ba0cbc197034e12f2266c34f086512f61108037010607ca25cc4bd097112be25e84ae894b12f4252429b89c60a6a018c4e30061130627184d6800713a400144a189de1282249c4ef092512ce27784c0891b13cc2ad446f89e611ba244c4f30965120e2798482890b13c4242429b899a0a6a018c48d00611216242803088ef1224018400388ee000a238c1d708e115ee0f0857a8ae30e042b845618372158222cc55508c20cc422c85b7069117061f085648b7f0b4c03082ea8917122c018456f800615bc248454586520a6c2a284de88df11bc00145bd84ce0a1a2ddc0eb0221139e099814c882f0cc41a4841708b106660d58199006d126609881ee88e701fc00184730931131e14d83ef098e13cc27345b980ce073209ac13503dd1276018848509e212722dbc2b907b2102a17cc27b05f1122e274848a8b6b0e8c1fc84228b670fdc1e784208563155401b819704bd0abe15882af051d089e1148227006d066e0d6819a847b08ec11e80368b630b4c17645af857a10322d6c131029516ae09880da823b007408e45a980b201ca2d3c3f906e5133e267829a8b4b10a417045a380ba016429a459384ce164a2d0c2bd0515167e07b85428b3b01840e2459b834e065c01b4487890e00c22ccc34d06c9165e01884d109e212122cac0fd039511c603b8071002a11c2264c4c90535164e1a683568b23099c1c8835e8b1f0314038458d86b6162e21682e28b13099c288458784ce0b922c2c01900ed160e07b81ca8b03037408a44cb83ee094223cc29b08f2132a2bfc02b02a111c60dc805900ba000c2378471090e00c42bec0e7041e070a2bdc01900e515e621383588aef03ac0e1457581d6043a262c2bb05860a6c01184c509e212020cec19d006d15ce13d8372833f06cc0cf803688db11b4262829a8ae30d341ac456f89e611ba2b6c2c3081915ae01f803d04a915a616982ea8acf0a1c02082848acb0d341b34563885611222b0c213038915662ac8037010608cc0f84559825e15622afc3e1080d157613d82fa8ab7131c14d4559846207ba2abc1f70a1d074e0e982568aa708dc11c8036875f0cbc22b4223826207d2110c2210445065618e8448815302a40f881f5015a154a0a4c195006d05160a28149075e04aa2aac22d045e00da2a9c165006d154613d82f68a9f03dc0e7454d869a0e041ad4223844600da0cdc19b006d144616982e2892f13cc24b45078342045a282c5050342069428845058a0a06bc28344a789e6129a2a5c1af0845152610984488a8f00c414d84870a8b13cc26345438396073c05a806a8a83076c12a447f816201a200dc03100361214278847e8a7f0184038448f898611f6018847d091d14f606282528a770b441a4453980c201ca29bc0df06b114d6001803108de13cc2434475800611ce23a84728a670c34170453180060a6c23984ef099114be16982e08a5b0b440d8842288f7000c23e847a8a5700c40c8848509e212aa294c0d3019a00da293c42f0385149607683e306cd148e17584310389) (ReplayFast.packedGroup 6 0x7140aa8059090e121423e8497095611b40c9807f03d204f40f5420f841e07ec2aa859d0a760cbc28b420f84be105c0cf41598a2601f428681e10be617340dc815903ee083c23b847d08da187c23a41f7838613bc0e2402f83c2147c0fb8439005e085c24e860f0136112428c807506320c9c00c83470a2e0bf428a402f8c1a00bc24584e1090e10e428982950c5e07ec12e42958c1a00bc24384390bdd07de289852103c207dc10ac29900fa01c42868099037207120fbc1f70bfe144a0fbc51f0a4207840fb85190a3e144c19d8509042a00e40d3825f03f608ac28681b9038a070c0ac84ee842b116415841f78be61484181851280fb08ac12e405389ba01d2027c02d009e0784287865100a6184405d82150c2a01c403b816d0a42017c08581090a2e07842c2858d04d601f419f8519052a0cbc1a4407d8a2a100415c82c70b6a135428e84b3069a09d41b44053805a013c0f0850f00a610e41018449088e0c6403e817502ba0d4c089851900320d24166851480fb10e4101844908d2111c0f086510916189c24a80c50b1e178c19c80770c4a0192029c02d009e143c0f0840100a614642908651052a0d2419785170a2209b403e815303fe132c0fb8508852b0ae41668515003217820fbc331065a00dc012808880fb11f423b848708da17241cc8515059a0d2418c832f0a2e18d42b440538ca203142c7858500ee0044278817506a5013e28781e10a3e190c328805308721834101804f03ed014e287851f009e06240f0805300fa056600880e1022901f60c4864303c201f400c857b04ce044c17180e70add01f60f086510312190c03e85f509b6043a03ec18906260a5416a82e30c760d54204865f00fa044a029c04f03c21944321847d08da11c40ac82d501c2014a236c429087610f415684ce82b307843288643090e11dc02784710b92179a027c1e10ca2062432180c50ca60d4c2f9863d090e079c305402d872e143c0ac804f005a147c0f086150a42117422f85190a2602f430880570b0a01dc19e833f00220a9c31c4215840202ec12a404f842a147c027846c89bf05ec284446d83c21464231845d0a26148432881750872080c0fbc6270891013e0b6851f03c217cc2e6804f0a26117c29084390c1217f4323404f8b9a03142c78175009e16140fb807686a7031431b432981e6044a10ac51f03c2085428c846308ba144c29086510872080c224844708d2189c0ae83eb0c56043c326832908620d4c26f42158a3e07842f985cd08da144c22f85210872182410a84470bbe0f641f6815d0a2e147408980190a2a0e8c2b94609887211f423b84870c1203842e446098872163413584cf069e0d641e183ad0a12111c0d485fc8b9319841a9446d8b9a0314027858f04aa161403b81ff03ef0044278415983c2143c0ac850903ee144c23681e1067705fc1e380df08121724087811506b20d7c0ae8015084e09ac24385ef0cbd07de0f081f702fe095c06086190c86192401884eb067513762f48112867705fc1e380df081215c42fa83f282b3078428781590a2611b428984010a1e137429084650872183419b833b02da062c2fe847108d2112226ec5130a1e118428c84dd02ee062c31644dd88c2146426e850e88db11b430a852088db1184236851889bb17cc18144718c16121a236c0bd053201c2108c21103890a6602a805d0532143219dc33b05aa07843068439005e0b8c31380310cae0324136844509460d5423883e108cf03cc087433b83c217c430481e10c1a0384332802f0cad015e02b80708607078418185f5021e0454072801508da0f14246848701ce143411581ca86070384332840d05860784204840d05760f7c16b82e1067611c4038850d00aa0a6611581cc82b3143c0f08401048a11ac19b84670c860c0c0ac83ab053217d415084dd00560cc4044415988020914233843f08d60cdc2878643031207840ac85c9021e045400a84db89b6179e16a805282b3143c3218401048a11ac233843f066e038431982d50c4610f4321818903c21024206807d022603943318613018207ec0fe80750bce143203ec43d052a006400a82c509aa134423a8485037a01f40ff815903d518ce200824508d60cdc23381e109ba0cbc315851686070cdc0c48303065a18cc26ec0e109ba19961e283bf06aa133c23d82d705c513760c4840907b2116c0fd861309b9014e21e8299052a06240f085c9021e045400880150cc6102c16284d509a212140ff825508ea01b40de807d00a5198e0ae803108ee13ac1f98363086619860de84748cbf1024206815d0b2f165c16246338bea18262e4810f022a005426dc46d078a12342698487058a18ca236c4090c120574243431389ba0f141df835508da0b9426d831289bb1024206864109ba170c1ef465d82fa0452164c2c90691196e16683488cb3005408a462f8892111c234832907ba0b4c317465788fa13642068641058a03242c2465580aa0732329c1e10312031412b4651802a193e06080768baf10342eb82c3090d0ce60de82d708660b8415683b10672123412a818702ea121a326c46905c218a615686288c97043c003811287bf11bc23a848707be1322324c2030995191e0ab84468c8b0c3c19e464383c2080405d863c8c830a9c31fc2a505c9137618984dd09160f7c23c463d8312095231dc1770816)) (q (ReplayFast.packedGroup 6 0xe541ae40bf8622173c05f40c783be03141a084c7018e191412a82530ce2111c20181910b0a18fc1584671885219c41d8466780ca163a1aec35d04da006c03b46478ad601da2dec42905590f361d886470a550ec621c8435086e07e425c84ce85630b1c26984d1091a121421a82b0875b111c06283210916126c23b8493063a19142e78667076211c403f85bd03720194038417984aa06340bc430384a619142b883cd02860cfc22583ad0605056e0ad836687bb111c1ee844887bf0aec1ef467b802201da33cc2d505ae01fa339c26b05c917de18882bb068105e60bc82550ce60c842fb43dd86420f7233bc191088d19d621484350c99177e03b85df04a9194625f82768bfb05742f044c7864219420c8c2550682055c0c840bf8622112c2ec84c7017e17f2063c0c704aa011c1a0430385520c0a336c3e10cd919ce1ee85e1088d18be2258449086e0f722fec5f704a912b60758564888312ac0e14191808e00c42fe84ad03210f361a6838106361534133826b0882111c2ea866707ce0f3427ec0c70303060412a4441886a110431743cd8ae21534135830386060f3205fc0bf09f919c615282de86ef0f6407283768cdf099c2a6466d86ce109c2fc466b863207ec224466981420baa2e0c1dd0b81191618d86448ccf111c30f83e70b9d198e0f780d90395198601382a08caf07740bd82568ca70c7417444df89be1402328c0bf067913c627884c70889193e0d9842486e70ccc22d42f188a60bc41b9464b862a0a822dcc037047a16e2324c3f90c11190e22e851e8c7b03fc2a1463b8312095a2d3c3a30b4d18de11e845708aa0cd431ac3fd006d18ce05080748bff0e9c13d83788bf70c5414f45ad817201c2143c271050d0a9e19e82a7067d16ae0ec859c8a8b0624128451b8c0a071a27fc435086e0aa42a244fd818e11f226bc0eb0391065618e81950bfe0cf225ec0df0ae112d6133835e844706ec02c81c682d306e411141498032044a04bc05500e1021e043809702920f3c28f4149826205a40a74097812e04c40f78169047205240fd84bd0c660e3c28985010a1a07740c48251026204ec0f184fd01c207e425a84750376135c0e144fd821e135e07280da812f04c40b480970295065e2fd85e4812f05b40cb813102d2053c1de8521012e14040a4808303e9025e1c781dd081a10241f283e10a3a036c07280ff0226192c28680410412070c0e482550aaa025c2434197832e144a0b4c1690931090e07c85aa829316b40d1814882d304c401282210aa607d4059855902d2090a1bfc37f070a0e4c28d437f89fe0dfc27e42238426070a043c08704451016237849f01e5065e098819709ae1012319c22503dd131626281468c5f136c1b2462d825a052a315c13903e916be1ca82be89e311240af844480df030c0374495806213aa1ebc08703e10f56245849500c90f4600c8074879f0f441e782a0853f021c18541b783b213c20dac3d5053e0f5a01ac1b5006a06da083c1d5020d05660ea815883ef07540fb439f873e16ba2e2c1dd0c7915fe1e8857e8533076c14c4593837617121c1c3830b2502a601980a8805f0b5416b847b0986133c13a802e8c4b0e240c4810e880b08840f740b1880a02c22bbc26705c5136e18e831b0aed05ce1e38173081108c607d823103950dd607c8374857f099c26d4269857e0a2a132c26504d214c205ac1cf016a072a311c3150615188607d823b0395090607e83750396073c05a82408c3f082c1f6844686df0d341bf8358823f007408f40b18b6e100c1da406b816201aa08dc36f04f9012608c8049023505a60b2816901b5139e1e784e6820f041c0e3461d885e0d6230dc15702aa0d9a30cc1af023115fe0d2857e8c1700fc020840c8c130cbc22e84528c0b039c29a4107820e01ca301c43105d901be00a806e8bff07ec05c82588b83061c0638256889f02ac0e643dd87ca0f742a34241889e05ac120459986fe0f842cc42f786fe170205bc2f705e602dc03445fd880616dc21a84468903121424080228bdf0af419f45e1886a1782174c2d305d105e6105817904a9179e1df86048bc70f842ea844b086a173a2f0c4370a8d177e007816d022d172621b84448b6f0b0c2db45b5821601da2c0c3c70811150606285408afb14942d141b1897e09d20cec1b1033915de13a84b30991123e1b3836501d2123c13a44ab8856111a191c3c30955017e264832308ed016e02f805b0a6915560dd846e89e301840e444ef84121122272c31d088913761ab842d05bd136e2c58356899706e4109857689570d3c29b40a3812e028c19e4471837a116616b8432882f05740ab810e86a7025c039433b837215f2108c1b900ba084219cc3f708a50cb602e8070862709b4070858c86070a6c27242b187d6111a14cc1870182095a14ac3dd088d085600a8072841f0b54170407d805a1402027c56b0c9d00be1ed8364805b0e5c016850f009e00bc03e851303c218540f0820f03261432107c439080206e410985610aee11240e180590632039c10780150b9a01dc28c861b008601141a4846f0c620b341458514841f06e410981c301ce10e422484690ac2016430e8621090d064e130860304b901f628981e10a42085403e852082b311d409ec0110b0101f60f08513080201f428681b9041e14642f985cd02b205b412f81fb0386) (q (ReplayFast.packedGroup 6 0x13c0ef800104a602ec128804300820cdc043850902e20dba000c20903f600042c1850c80030b74042824b0182082c106820903c6013c0ef8041066e0eb42808065006213ac253848309ea189c2228001052e0ab41f782d7071604f423740018116008c0028001001601cc28883d48117037c0a24085809e195c280404f809e022c027811509260644048857f034a0914020850f040610e422484e70542021418a8079063202340a8814b024204b40f58037037200e429d850d09221064120404f83be045428782030082024402780b90a5203d42ef404f822a124c0c880910afe0694287843903be080c224844700820cdc27382a1062a02540128611019a14340b4815d009d024608a8493032201042808091062a0c5c1e782a10266024c0a7415381ea036a066c0f7022e04641d4801e812300b406680910a5206643164115810e06440ef8041066e0eb40b280830a120454280819d0116023427a81970a1a0824277861103e600dc0a98627018206020f9c469066e13d401c82d1009a189c00e82b10a2a0f2c2d7419781ee072c0f680da822b077c0208337072e05ec06f8115002a065c12a84f5017618a41ee8446832f077c0bd839701be045400a810f06260834105824908ce065a0edc2d50a8d065e2f2820903be065c23a8071069a0b5c140416583be010419b816509ea18ac0f981fb089218440ed8317012a02e4294807702a6100a0edc2a103ea0c54250416583be010419b83ad012613d40ed82a3004e07c40fd84490c2211a40fa8165006e08cc28682b1009f013c31342b1888e0fb40ae83eb0392018422041db8c56076c335830b054107ce31583d703e60a8409b8317056112860b282b08927155c284449183be010419b82030872112428e86110c3e189a233c4270bc209ac1e5835682830e0c0a0866e8883123430b84f081db070c0e280ed0b4510de0dc859c879b01841e6442b81ca0bda1e6c6030b390dde03083cd06ee07220cbc20b032d0f4625284ec85f30bf417c43cd8956167213ec2fd04f90ec62d88075003200542e943ad8802064204fc3e501ce110204ec09f013a158c0e2402f85a600ba0eec395096900ee0ee863a800b00ec0024385870a12b2155c40908160aa416241cf80ce00da0c8c51f03220ec40e782ab0a190d862aa81c48557077c1bf8041066e0aac05d832c855710ac1b041cf8322147c1d881df075a147407e81cf00aa0f3415582e70a850aae0ef825501760dfc02082ab089216f431742ab8a2e147419b85ff0a2a0e6c1558447081213fc20543cd82da045c0078072875b064428f83b100820cdc1f083ad0ba90ec60fd82030412143c28685950a3a0f841c3849902f214221bfc0c1031a095214cc4290921064602083370322140428f829906fe0f9422383ad8cea112a1bfc5010532077c0c48255018202ec020833706df189c3144361888e1124155c3e50c4d0a66104850d0532083410581df03120e740fd824900a6005424384890bca1284104820303f2037c23342998412080c287820d0416077c1ce818900820cdc14c85e50942021c28483c7081a03cc155811286bb140c043850a83230d841bf81df00820cdc280851f03120f8418982f70be2102c20480e905520d7421b84c9091a199423a806500ae06421aec2a90baa17e4106819106aa199416a830505bd019605d8064860715cc28a42dd810e1422158c52901290aae320811e83b70f5c150419187120624312811501d2047e00a80190b2d03ee1d4819d023e03ec08c411f8752067408f8036830f03dc08c4179830616020a3c38f057d043606f83c706dd0106020851880cb03042434041808204340a381df018a094c12a813f018a191412a80770ad6019418883b102f2112419083cc80cb16940324147821a01040ed80c50b6a1502086c20903f6077c08640c78caa01c2028c1fb018d01060ef804100a207ec104810d8a1a031e2ed81cc817f1424043850e80a3040c02880c504a613f412a8645030605c40a180c7060602fa063c0c50c8a131c0c8834080cb112418d85fc80a3031408180c704a60c441878667089209540bc832105620f32020c187008214040bd80c50416083410481fb0a1a0194028801500de17a408640518406143c105820d08fa01442ec8397064501460bd80c503f6170c1a0833d063a014415482ab028e04840f740658c8a0e742eb85f7022a0f0400a85468083080c020835d09f10146105820d0412179423e849309b201941e882c680830314105820d0406082428480410a1a143c188830f075a12dc2e0863b0bca151c23e849309b2156419f831d072e0d3c1ad82dd0b1e10cc02880648ab30c442c282c6896f07e425b848b007215621d6c3b10b8217820c3c1870a0205ec2a041878a0218fc29e8541030e05d433384490642122c25b80c703f20c441d64667818e0c441d8463f8a0206242a045fd898e19da215c42b085219d40e182ad0bfa112a314c44909eb10a421a8437092318a42d244818182189a201c56b0c4d0f7620b862686bb021c27a419180ee0b942d28641032100160028480856300fc03b428180a210ca020c0c5067a0c741a085c3041a080c10482810082011c03a825700ca07e424484908503031419e831d0b86083410485e50926199a0c8c28107ba0ac205fc0bf086a0d3c22483590642) (ReplayFast.packedGroup 6 0x36c0fa80e5020202340e480610a2e0bec17a82f90c92046c1b88021006a0bc41a1804c80f307b409c8095053e1982013c0650a5207bc1eb81f108ae04e4041845d054200dc01a81b5062e009c1658345009a0adc14680208093021c02482350b0501ae18c832f0b7e145a024c0510a1a0cdc0058509009208e42a98069007201ac05d824d00f2145c06382d300c2162428f82ad03920e3c1e3865e80f30cbc17a80b105fa192428a851f00eb0f1c2d7406b80a2002c12a85df027e050c07c85710a3901260f783d703e2036409c81370542020c047808d08fe00dc165804900d6145c0638511036a098a035c32f05f6116c1b680b080cf0c5c18a808f0c560a82032c23703de059c22d4051800214840ef808500a20194005851f0a8a01d2032c0670a320334032851d08ba0fe4229831905d2162413885a70a29019606683810a2209b4297830d0b12021422e82d3069a01ac11d80510016145401180390a5201e42f5845100b601fc30d8501049e01b403240cd80a2145a042c051010a145a063c5170a1a018422e85bf063214bc18685ad00f101ae22b845506320f6417585e906cd019608980e900b50146005805100ca147c2a285010c4216e4019825304a202e4062816d030614642848025029605441dc83d302620012032c0510082019c28c404188ba0cbc304802306720ff416880d30082192c1a4405180a2002c286851f00ca143c035825080a3019c28c824508ba0cbc30483af07fa014c02880410aa502ce17c8514804708f401140b185f609f417a4013802601da050c12302c1014619785fb00a21822009c017002603b2049c3150b660a82002c29d00090216042850c812310ec21e8298810b018400585690392094c128815501760304062862680ff0ea429640798cb60c041a34053875e0cbc229816b07ee08fc29480b300a6188c15040658372002c0e281c30422094c128805902aa0304032847d092e11b40f4807f0cf20c1c170406b83060b72033c00b0a79014e18b82c880a30fdc150400b8002002c290404380e217341ea400b83be002a014c32b055a1802005c0290016010c16982e70492091c0fd853f0a1a013c28781e703ca07fc219834d0a3a1654280867b072e0ec4029801500b5013e28681f100d60732014c5170016092412381fb048a00a4027805107b2019c287849303fe080403c846b081e10541fe8151004a16e203cc3370c86160c1c7850100a6102c20482a9023d019e0fd866280a3013c28b81fb08b60cbc028404f8016145c014824903f614340fe8205040e143c0f781f100f2020c23f8593009e11340b380370072121424384b103f211bc071826d00ee1534009851d0aba1452027c50d03f607c403c8593010607bc22d8319065e1464153833d061e013c09881370a1200dc01c8547090e0d3c1e1846f01c60d62027c37d07020e54181851c8053145c0058249048e07ec1d7845708aa146418c833507b200a4027851f071e0cf419f817908120c3c1df85d9097207e40ff82010b6d013e28681fb07f214741c0808501ca0242014c3d9049207ec0fe8205040e143c0f781f10242059c03c80370b260a9c19e8039061e121c2a38489069e07e41e183b5085211bc03b800905c5002e01481fb048a013c0338401008619542b4831901260cdc0054093814207ec04981ff0c4d0286060818d04ad024e331850e80eb167c280406785ce07ec28f80930142190c2b4851905fe0c64062845b0b6201d4208841307f209c400780668143115c18c85688127013c0fd8654810b0f641fc85650a39019e149851d04e61452027c50d00c2081c102804f066e15a42408070809f1434030858f0a3100ee1c980df021d00ae18b8518805300a40fe820103fe078c0fd804f018a00ec0f181ff040207f402780c50a1a145c0fd851f00ce140412b80850a02147c0fe850d0a2e07ec0b6817b0a1200ac048c09703a100ae048802b09ce0364150814d081e0dca048c0d90295021631b845708aa0ccc1fb82a1004e095c0b6817b0a120f3c0a840678a3e040c0e685950c42019c0e7851d007203ec12b8515028214aa01dc50d0076160c280404f83f6145c28c832f08b60f641d786430a1a013c05c80c10496121426885830a0201f41ce830d0b860aac1ea857a809f031c28640298a1e013c014808503f6146406281ef08020914235803b08aa14041dd81670b2a0ffa014c5170052013a045c48b09c217cc03b832b067e17bc00d800905c610a421680b08053021428c80c50a1a07ec0f784010a320914235803b08ae11540e9850106320ccc19a83bb02ce05b40c182a1006e0ffc28480290bde0cfc0a8851505720acc1d3801d04f60a42042c1fb0a2e198c0fd832f03e211fc200845b03de0eec0b383ff05f214541cd850d040e081417d827104ce0afc1e2856705c60efc0ed404f83f6013c042805180a21462042c1fb009e14340428519018a081428085c10b1e19ec2d140858206081c1028519010a02261888672810b031400081d300ee17cc01f848b090a151c29584e109a20f0c195833f058e0a0c15f404f8c860ebc28b4043814202942b440418a520c5c29d402388ba115c22a83310c69002e2358456800b0c5c01380888003013c0ef800504a602ec12880430002010419b850f0872111c0ab836e800b0004101850e8003)))) (q (q (ReplayFast.packedGroup 6 0x87c331401183c203ac1c58223070a009c0528111007e105c00885a309ae071c2aa8066814b03ac11180dd08de12fc052852703920da40308274814b03ac11180dd08de057c03381c700ba168c0be80d280cf057c25d84bf000210bc0dc836904ea16fc22180a50439009e075801900ce047c01380dd09ae05f40b78475001611da0a6c14d0a1104be09785088297052c284416387c20e120b0c435052900160bf817d0009011e1a683e10b3214940a78275008e130c25984af0bce101c20482c3031d056e0bf858082b30f1c274408f811e01b2025c04b039904962068157080d016e1f48125076900ee1c483e1057a0b0c15d814f007619b4225844501d2109c21484350bc20d94246805b036100ee1c483e1057a0b0c15d831d0642123c1a885cf09b600ea015c0fd00560a8202dc31f0cd10116022805a82ab06a428440ab80320e442ad80ab0515054e1e183cb091905260a48340829f0c6c2e44149860a0cfa0a2c30f05bd050e0af815a817b06142b6404787c209d426184b3017a157c2048047057611f410d85e2817b0f041e484db0b92132204ec0bd043602720a0c0c30c1601da099c1b70266071a09fc1d901d61744111827508de12fa04ec05d013a0c84053410183761162067c0ed04ba033c12d404b8096096a067c0cf033d021e043807f0201046e076811a827b02cc21581ca8277024403c806a820b0414204411d810e01fc0e581018452089c0cd811c811b0234080413981f2107a031c2db00c60baa09bc31d0b7d04ce21881c105d500f6038803d00e5044e1b0805908dd038607085c682170e4c0ea83130216043c11180330be6199420683df0811042e0898393021617d42f98089009a008a089c1d5072600cc189811302ee048a019c015006504b61e583c30a61048e2d18072815b089c12d4051843e014412d80ad0b35048606780d7006d047e0758067004e03740b7817d0b45046e1d4811a81ff03540c940c981f201e407d808f011a047c07f82af04dd023607680d7019e023201ec03d0191045e0eb84ca81ef097413082290b3502d60008512803b03dc2c180b5044e066c00e8116823f023c07d828e823703e4212408d806e067c046842280630754018402983aa00a2033c38d00cd00ee1c4803a815b02b42274115866e1192080c3490a3103fe1a5851881af035c28c40cf819e146207ec3150a3103ee17e851881f30b3428c40f586621462078c32f0a3103b6231851881cf118428c40d581aa1462035c08f00d5036e18981f6816f023c05b40d382b2044c00a8476810b024c042861881570b04271404b84ba058c055804b006d033609b81528153088401b80a904b1031e06f81dc818b05fc20440c186ee147205dc3750a3902ce2ca851c816318f428e40a38aba147204fc2430a3902662f6851c812f154428e409381f21472048c0ff0a39023e13d851c811b0fec28e408b87ea1472043c0fd0a3902161d2851c80ff0e9c28e407987461472036c37b0a3901ae1bc851c80d30fe428e403f821e00fc0884067803216ea032c38f081500362b8800d06ad01360ec804c80bf0f441f9405b807a0a22029c2c303161032028c26104ba069c110404f84ba09840d98220809b02f419640498432027a021c4390a910106136858c80770f8c074836a8067062c089403180c20b4c17685bf038e167407580e7014a08542e940298372084428d4027871a0522011c18b02ee151a010c2cf0845004e0bf803a801702643194005892a0fc2000c0010a42077c0024009837216aa002c009037e001428c80c500261404062800b04aa05d433d861300e2016c06280710b0a002c12a81750cf6184c2e280010042015c0518611062218e419f40218be61614021848b090a0b5c27084d10051004e04b854e800b00842878051001206fc249800b0026140400285c5017200b41868317062a0a841d5852f073a002c2e280c10176062409d8517065e170c17082e50b4a10c421682d50c6215bc2bd851505fa0bcc138827b0a3a0da40748128800b147c32180230066034c0d582d1005a0014049401380a2008400484930c4214a407b859f01b602d42dc80410266001401281a307a60542004c0510042124c00580010a1e14340dc80130a32031412a80490012140433d80268013143c0dc81c302aa084428c813b020614ac2fb81b9038605541088031094611dc2d585f30116151c1d9800880930314005864680270084028824500261404287850d0372002c013801100ee16ac05c824d0a2e00b4029830d073a18c4172401380420914287850d0372002c2d581c50a2e0154197804d00da014c009804f065e012428a40538a3e190c029404f85f6099c143404d80420144249800b0a1a143c0dc85ab0a2e0cbc0e280550386040c19b813b04aa055405886490a3e0dfc1088031094611dc0dc81c500b2070c078800901220f6c1b1843305aa04a2009c387073602cc28e40098966071402c81c30b5611d4078807700260e1c00482750b160d92024c2fd05e9009e005861303ed0086043802100161464062825509be00840288519018a002c12a8509027e050c0c1857103ba147c28e8515074e0fe41ba4021810e01241228021037e08d4013832f009d0086024850d00d6008201ac05f0b7d008612280270aa608e403285290a1a002c034806700f2) (ReplayFast.packedGroup 6 0x10433785150042143400e80270a02143c0f08067007d0086002801703b20274010403f8872183c01f84710a69010e02180a30ac100de23c8531093600c60408592805f10e40dc821308e21584093805680430014079804108f214c424d8593020210e4040401786220f2c07a4005800a02d406d8017004214340b581cb0096073402a81570a3e07841cb80e501c2040c044857b00e20b74048802f017214cc03e4021837e00840ab851f006202fa010c50d006e143c010851f00630784108833b03720e5c18985cd011217cc2a385a300c9008601b850f0a1a06e40f083970052145401880d7004100a6189833b04ce00642d482690b4600a200bc501000a02d406d80cb02ae147c0738017000f14340ec8006802f05ac2c140078a02029402680070126037408c800f00fe14e40908514800f01342f98089069a149400b805f001a01041df80070b96151a02fc05f018601ca02fc07100b2168c23a8141058605242f3402180d20554010400581b602640598005073e1452002c09901660e4c002808f03c206fc02f408f84fe05fc1c983c701be14340f0861d021e00c407280f1011e145a04cc51f0166001405a80df01320ef405d83990a29026605a8157013203fa05dc15700f2053c08340998166075c0028069016a0e5c06f8103018e01e404c80208167140405a80050166036c06581570a3e039c28680af878e02bc0a38514816705ac05940af80fe09fc1e381d9015e02f40718073017605ca057c3c7017a07741ac804100e605cc0ae815f0a4d001605a80d1000a043428f400582ae012c28680eb070a075c06f8381097a043c1e1816d000a02bc108850e81a3036c05a80d10a3e03de1e38381069a14042b880e3017a051c28a801d0a1a076409240d182ae1404065c0d1035a066c0b880cb04b9034612d826101a205c2057c15702de03dc12f817d015e04c2039c5a300e5006e00d8122824b14942be8073809a01ca00bc267070605140b283bf078a005c2a34121871e099c15e814502ca0a1400b827909c612cc2f3812481eb09ac26e40f187b201a40ad851e81cf0e3c28f40db81b602d4073812e81b7036c05a80e702ea066c0c640db816a039c078812d0a02039c06d850c81e303d428080b5063203c428b80630a1a05ac0e680550ad1018e1cb81e10646037c030806302660bbc17580eb085a0b6429b835b02a6099432840f5816a039c0258501016a039c28680f501b7036c0be40ab8a2e03ec055851481b70e5c0fd816f02e2143c01c81b901b503d6286850103c2039c18c80f501e2047c28b80610a4607ec08dc0d504bd00de0b78036813305b404c40f782f2059a010c1570042041a074c21f027e08c4090408783f61774043403781d2046c08f803701a2097a01ec03d013601c2056c0f70196034408f80ac8263034401b412f81aa097208dc177023503a60bc80e88237020c0f8410782e2041a037c3a102a1000e245806f00b2000a02fc05f02b5041e034815702f503fe286804b82d6012a074c12f03dd022e01282210261013e074804f0116140408385148023004407ec0ff0a19013e07c808b009e02d408d80ed0a02037c1c080fd01fe1084286816d0ae903f61ec819d000203fc289408b81fa022c01540fd809e0c34000851301da04e42c38514809f02d407e8135056a0a841db818f032e14041de84bd009d063e1de830d0a2a0e5413384dc822f143408b850e809f03b4027819f08360632027c0ed032203e403c84230192013c0c7419f833203b40c883bd033e108c0aa80c78a02031c28a419f81da10740c64191876e0ad40c8419d8a020e14286419981da06bc0c6417182ea05c401b4197875203e4076854a832303f4150412d82d605f2074c1e101d207640f080ff09ed013e07f804f0a1a143c0968516831f01a40ab819f02ea05ea0c6c0d504c1054613380df0b19008603c802080af10e40f583090891004e06f839703c2019c18983c70b2205fc00981590af20544162865f09aa026c02b84748313183c1cb83c702fe18342f985d681470c6402a80a2827301e409c418380320d4c2c2418181ca088a0b3c16702f5045621f811482fb115c290417b88aa148207ac0f50a41039e073852082f308dc2904177847214820bac22f0a4105c6116852082df0894290416b845614820b3c3fd0a4101a6034852082af117c290402f885a00ba006c34d00190236076808c800b055c00240c5873a03120b2c39b0b41016e1a8805a82b30e4c0ac415b8726056a0a2c2d50289046e0d7811a82670184099404b8096072a0a8c2a505520d7a078c0f10a4103060ec80c0819303b406440ff81da03fa0a7c2cf0c9d04fe0528258825b084c0044127824e14c2084c0e30259041e06f866e81e70d3c1e1835881d3000427d40bb87b202ea039c01b00e5017e06f8013082e0c8c02f80f2819f145c21b850e80cb041c2fa404f81da013c067403b88761332005c1e107020f8417b803b029e03a4032855f031604241df83c50bc6002c2a340d7872e078409f80eb01c1013e11080d7009d050e1de80a08157099c055405180a2142207bc0f70a11027e04f8508826b0f3c28441318932142208fc59b0a11044609a850881bb141c2844025804a1422069c1310a1102960d08508814305442844067802a197201fc41702de03a40a180a0804f)) (q (ReplayFast.packedGroup 5 0x341ae8009071e00142f9831303c2027402480030216126c018801b8012181423a85e700a500661f3848e8023002400281150159003e09d80b0801302d400781e10022003428f8009002f055404580d3029500260078397000a0c4c00880d5001a143c28f815501da046c0c981fb0a1a045c067811309e6002406484bf002a09e42ad851480230034008801701aa087c088802b04b2022c08f80830129005e00881bf000a003c1cb831301aa00b4186802b0b86143c1d584390c1a006400b84dd080a11bc23d826b0066133c243821701360c9424e807b014d00661e280050c1a0e5c30a82e5041e151c01183550cb100462868011003216bc28a4011800a003c0248163072e0c4c008851500330014007804902c6000400c84f50079006602a805d00c202ac04b851680230efc1e282670032156c2d4828b0582007423a8034801f02d400680d50a0202940cc82590a3e003c0ec850d0036089c28a8025028616ba007c005071e03540068501014a09640fd84f50baa05842238449013e024c00883d907ca11a4326850f023201b4007843105ae185403f827100ee04a402285148037003400285010a1a03a428780870279005e1cb800507c215c408282f680270004280800d0a0a004c13f85130b5e0ef4050814d01b2009400f80dc80270034282851f0a2614541d4861901ca004c0c3850c8027003400281d902d202fa008c09301b9003600d8011000a005c0098501001a02d400b85150a1a04741a6800500220f8420080e7078e0bdc1ab8409080e05cc077826b030a1302006c5150a02005c00280110802039c1e381d9001a01fc01b851700c216fc010802e806f06fc07d80b6805f07641e682710181008619384430b62086420481850ba5005e00b80010022008428985010a2a143407b811c8043001400080110802039c09b8501008e02ba00dc0750021003600880050802039c1e383e1069a00342928409080e0d5c0c282a5058a15f400d84d304360d8200bc01102fe037c002840101ce0f1c2f9801703120c8c1af829b018a056413684a907ca04ac262401d8306138a008c51f00421404008806f0a290046008801d004214040008513009e03e40648079011a145c18c806301f9004600e80210a02000400885128043007400081990a25007628f8005016a0074042850101be0e5c0f0806f0b1a1454136826b00f217cc191848d0a6212fc13b86530a2e04ec03581810a19007605a85f30042037c0718501035e00bc286801d0a2a0e0c2bb82d7021100be2808381000a0d3400b81d9013a00bc2878037019a0f0c21a805b01520e0c01c8072804300141c085f3069a) (q (ReplayFast.packedGroup 3 0x183c003834d08e211ec0058473011217cc2e6857b0032133a005c005001213940ca83e70bb1001e00280090002004c00180270a1e183c1cb83130a3e06fc00785150af615bc2bb40038012000400980050a1a075c09b83970a2e000c28781170052010c28a40038002003400b851e80030004289800d0006100400840038002144c004838f0006003400340038002144c0018401001600240068005022a014428740038006002e0028009071e002c2f9831303c21834307801b002a181c237866505ae06f4029803b0112151a00ac49f090e00540c5832880370014004838f0c1e17cc18981e102d2158402c801a8007) (ReplayFast.packedGroup 0 0x2d40068003037e0014004800100260e5c28f815503c20c4c013850f0872)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2271988 : (runProg 5 (evenMask 217) (s2271988,get4 s2271988 0) p2271988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h44 h50 h58 h59 h62 h64 h74 h90 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u122 (R u90 (R u74 Z1330 74) 90) 122)
  have u94 := (R u122 (R u90 (R u74 Z1333 74) 90) 122)
  have u82 := (R u122 (R u90 (R u74 Z1334 74) 90) 122)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u78 := (R (R (R Z3978 u14 14) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u42 := (R (R (R Z4138 u62 62) u106 106) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have u73 := (R u90 (R u78 (R u74 Z472 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z478 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z483 74) 78) 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u12 := (R (R (R Z3958 u62 62) u76 76) u126 126)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have good : Claims4 f s2271988 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1556,Z2859,(R u1 Z5 1)⟩,⟨(R (R Z623 u5 5) u14 14),Z1831,Z3372,(R (R Z623 u5 5) u14 14)⟩,⟨(R Z968 u67 67),(R (R (R Z2273 u76 76) u106 106) u124 124),(R (R Z3997 u62 62) u126 126),(R Z968 u67 67)⟩,⟨Z1196,(R u60 (R u50 Z2649 50) 60),Z1196,Z1196⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z1581,Z2909,(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨(R u7 Z722 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3501,(R u7 Z722 7)⟩,⟨Z1023,Z2392,(R (R Z4167 u62 62) u126 126),Z1023⟩,⟨Z1219,(R u60 Z2667 60),Z1219,Z1219⟩⟩,⟨⟨(R u7 Z341 7),Z1603,Z3225,(R u7 Z341 7)⟩,⟨(R u12 Z775 12),Z2030,Z3645,(R u12 Z775 12)⟩,⟨Z1089,(R (R (R Z2461 u44 44) u64 64) u176 176),Z1089,Z1089⟩,⟨Z1353,Z2757,Z1353,Z1353⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z1658 u92 92) u94 94),Z3300,(R u12 Z503 12)⟩,⟨(R u50 Z880 50),(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),Z3754,(R u50 Z880 50)⟩,⟨(R Z1151 u151 151),Z2594,(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R u60 (R u12 Z1414 12) 60),Z2811,(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1560,(R (R Z2881 u64 64) u184 184),(R u1 Z39 1)⟩,⟨(R (R Z651 u69 69) u73 73),(R (R Z1843 u44 44) u164 164),Z3385,(R (R Z651 u69 69) u73 73)⟩,⟨Z976,(R u37 Z2291 37),(R (R Z4015 u62 62) u126 126),Z976⟩,⟨Z1200,Z2654,Z1200,Z1200⟩⟩,⟨⟨Z289,Z1585,(R u57 Z2924 57),Z289⟩,⟨(R u71 Z733 71),(R u37 Z1908 37),Z3524,(R u71 Z733 71)⟩,⟨(R (R Z1046 u5 5) u17 17),(R Z2404 u39 39),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨Z1223,Z2692,Z1223,Z1223⟩⟩,⟨⟨(R u71 Z366 71),Z1609,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z366 71)⟩,⟨(R Z782 u14 14),Z2051,Z3665,(R Z782 u14 14)⟩,⟨(R Z1102 u150 150),Z2485,(R Z1102 u150 150),(R Z1102 u150 150)⟩,⟨(R (R Z1366 u59 59) u155 155),Z2769,(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u76 76),(R u50 Z1728 50),(R Z3315 u124 124),(R (R (R Z540 u67 67) u73 73) u76 76)⟩,⟨Z924,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3823,Z924⟩,⟨(R u71 Z1172 71),(R (R Z2618 u59 59) u179 179),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1470 u157 157),Z2819,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z1565,Z2890,(R u12 Z155 12)⟩,⟨(R u78 (R u74 Z689 74) 78),Z1867,Z3424,(R u78 (R u74 Z689 74) 78)⟩,⟨(R Z994 u148 148),(R u42 Z2340 42),Z4075,(R Z994 u148 148)⟩,⟨Z1205,(R u50 Z2659 50),Z1205,Z1205⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1590,(R u57 Z2928 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z742 71),(R u101 Z1936 101),Z3598,(R u71 Z742 71)⟩,⟨(R u81 Z1054 81),Z2418,(R u81 Z1054 81),(R u81 Z1054 81)⟩,⟨Z1227,(R u37 Z2712 37),Z1227,Z1227⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z1628 u64 64) u160 160),Z3257,(R u1 Z401 1)⟩,⟨(R u78 Z798 78),Z2057,Z3689,(R u78 Z798 78)⟩,⟨(R (R Z1128 u82 82) u94 94),(R u57 Z2499 57),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2795,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R (R (R u12 (R Z569 u10 10) 12) u44 44) u140 140),Z1765,Z3320,(R (R (R u12 (R Z569 u10 10) 12) u44 44) u140 140)⟩,⟨(R (R Z940 u3 3) u17 17),Z2201,Z3866,(R (R Z940 u3 3) u17 17)⟩,⟨Z1184,Z2639,Z1184,Z1184⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2830 u39 39),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z1571,Z2896,(R u12 Z161 12)⟩,⟨(R u7 Z713 7),(R u37 Z1885 37),Z3445,(R u7 Z713 7)⟩,⟨(R (R Z1018 u82 82) u92 92),Z2382,(R (R Z4151 u62 62) u126 126),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1212,(R u50 Z2663 50),Z1212,Z1212⟩⟩,⟨⟨Z334,Z1595,(R u57 Z3118 57),Z334⟩,⟨Z758,Z2011,Z3604,Z758⟩,⟨(R u81 Z1067 81),Z2439,(R u81 Z1067 81),(R u81 Z1067 81)⟩,⟨(R u57 Z1248 57),(R u101 Z2736 101),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z1653 u92 92) u94 94),(R Z3262 u123 123),(R u12 Z496 12)⟩,⟨(R u81 (R u65 Z849 65) 81),(R u57 Z2076 57),Z3696,(R u81 (R u65 Z849 65) 81)⟩,⟨(R u7 Z1145 7),(R (R (R u50 Z2563 50) u58 58) u178 178),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u60 (R u12 Z1404 12) 60),Z2806,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩⟩,⟨⟨Z599,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3324,Z599⟩,⟨(R u81 Z947 81),(R Z2221 u123 123),Z3983,(R u81 Z947 81)⟩,⟨Z1191,(R (R Z2644 u113 113) u123 123),Z1191,Z1191⟩,⟨(R (R (R Z1525 u14 14) u26 26) u62 62),Z2837,(R (R (R Z1525 u14 14) u26 26) u62 62),(R (R (R Z1525 u14 14) u26 26) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1557,Z2869,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u78 Z628 78),Z1837,Z3373,(R u78 Z628 78)⟩,⟨Z970,Z2276,Z4000,Z970⟩,⟨Z1197,(R u50 Z2650 50),Z1197,Z1197⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1582,Z2910,(R (R Z269 u5 5) u14 14)⟩,⟨(R u7 Z723 7),Z1905,Z3505,(R u7 Z723 7)⟩,⟨Z1025,Z2395,Z1025,Z1025⟩,⟨Z1220,Z2679,Z1220,Z1220⟩⟩,⟨⟨(R u7 Z342 7),Z1604,Z3231,(R u7 Z342 7)⟩,⟨(R u12 Z776 12),Z2031,Z3651,(R u12 Z776 12)⟩,⟨Z1091,Z2478,Z1091,Z1091⟩,⟨(R (R Z1363 u59 59) u155 155),(R u50 Z2760 50),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨Z509,Z1712,Z3310,Z509⟩,⟨(R u50 Z883 50),(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),Z3756,(R u50 Z883 50)⟩,⟨(R u71 Z1161 71),Z2607,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1447,Z2813,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1562,(R (R Z2884 u64 64) u184 184),(R u1 Z42 1)⟩,⟨(R u78 (R u74 Z679 74) 78),(R (R Z1844 u44 44) u164 164),Z3386,(R u78 (R u74 Z679 74) 78)⟩,⟨Z982,(R (R Z2325 u105 105) u125 125),Z4034,Z982⟩,⟨Z1201,(R u60 Z2656 60),Z1201,Z1201⟩⟩,⟨⟨(R u78 Z293 78),Z1586,(R u57 Z2925 57),(R u78 Z293 78)⟩,⟨(R u71 Z736 71),(R u37 Z1909 37),Z3545,(R u71 Z736 71)⟩,⟨(R (R Z1049 u5 5) u17 17),(R Z2408 u39 39),(R (R Z1049 u5 5) u17 17),(R (R Z1049 u5 5) u17 17)⟩,⟨Z1224,Z2700,Z1224,Z1224⟩⟩,⟨⟨(R u71 Z368 71),Z1614,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z368 71)⟩,⟨(R u78 Z787 78),Z2052,Z3666,(R u78 Z787 78)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2487,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u50 Z2772 50),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R u50 (R u42 Z1729 42) 50),(R (R Z3316 u124 124) u126 126),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨Z926,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3824,Z926⟩,⟨(R u71 Z1175 71),(R (R Z2619 u59 59) u179 179),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1473 u157 157),Z2821,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z1566,Z2893,(R u12 Z156 12)⟩,⟨(R u78 (R u74 Z696 74) 78),Z1869,Z3425,(R u78 (R u74 Z696 74) 78)⟩,⟨(R Z995 u148 148),(R (R Z2353 u14 14) u62 62),(R (R Z4077 u62 62) u126 126),(R Z995 u148 148)⟩,⟨Z1206,(R u50 Z2660 50),Z1206,Z1206⟩⟩,⟨⟨(R u71 Z320 71),Z1591,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u71 Z320 71)⟩,⟨(R u71 Z745 71),(R u101 Z1937 101),Z3599,(R u71 Z745 71)⟩,⟨(R u81 Z1056 81),Z2420,(R u81 Z1056 81),(R u81 Z1056 81)⟩,⟨Z1228,(R u37 Z2716 37),Z1228,Z1228⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R (R Z1629 u64 64) u160 160),(R (R Z3258 u123 123) u125 125),(R (R Z410 u10 10) u137 137)⟩,⟨(R u78 Z799 78),(R u57 (R u42 Z2067 42) 57),Z3690,(R u78 Z799 78)⟩,⟨Z1129,(R u50 Z2551 50),Z1129,Z1129⟩,⟨(R u60 Z1401 60),(R (R Z2800 u114 114) u126 126),(R u60 Z1401 60),(R u60 Z1401 60)⟩⟩,⟨⟨(R (R (R u12 (R Z570 u10 10) 12) u44 44) u140 140),Z1773,Z3321,(R (R (R u12 (R Z570 u10 10) 12) u44 44) u140 140)⟩,⟨(R (R Z943 u3 3) u17 17),(R (R Z2217 u105 105) u123 123),Z3868,(R (R Z943 u3 3) u17 17)⟩,⟨Z1186,(R (R Z2641 u113 113) u123 123),Z1186,Z1186⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z2832 u39 39),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z1572,Z2898,(R Z164 u3 3)⟩,⟨(R u7 Z714 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3446,(R u7 Z714 7)⟩,⟨(R (R Z1020 u82 82) u92 92),Z2385,Z4158,(R (R Z1020 u82 82) u92 92)⟩,⟨Z1213,(R u60 Z2664 60),Z1213,Z1213⟩⟩,⟨⟨(R u7 Z335 7),Z1597,(R u57 Z3123 57),(R u7 Z335 7)⟩,⟨(R u12 Z764 12),Z2025,Z3608,(R u12 Z764 12)⟩,⟨Z1076,Z2450,Z1076,Z1076⟩,⟨(R u57 Z1251 57),(R u101 Z2742 101),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z1654 u92 92) u94 94),(R (R Z3263 u123 123) u125 125),(R u12 Z497 12)⟩,⟨(R (R (R (R u81 Z859 81) u82 82) u89 89) u113 113),(R u57 Z2080 57),Z3742,(R (R (R (R u81 Z859 81) u82 82) u89 89) u113 113)⟩,⟨(R u7 Z1146 7),(R (R (R u50 Z2565 50) u58 58) u178 178),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z1411 12),Z2807,(R u12 Z1411 12),(R u12 Z1411 12)⟩⟩,⟨⟨Z615,Z1799,Z3327,Z615⟩,⟨Z948,(R (R Z2222 u105 105) u123 123),Z3984,Z948⟩,⟨Z1193,(R (R Z2646 u113 113) u123 123),Z1193,Z1193⟩,⟨Z1553,Z2839,Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1558,Z2875,(R u1 Z36 1)⟩,⟨(R u78 Z629 78),(R (R Z1839 u44 44) u164 164),Z3382,(R u78 Z629 78)⟩,⟨Z971,(R u37 Z2278 37),Z4002,Z971⟩,⟨Z1198,(R u50 Z2651 50),Z1198,Z1198⟩⟩,⟨⟨(R u78 Z287 78),Z1583,Z2911,(R u78 Z287 78)⟩,⟨(R u7 Z725 7),(R u37 Z1906 37),Z3506,(R u7 Z725 7)⟩,⟨Z1027,Z2398,Z1027,Z1027⟩,⟨Z1221,Z2680,Z1221,Z1221⟩⟩,⟨⟨(R u7 Z343 7),Z1606,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 Z343 7)⟩,⟨(R u12 Z777 12),(R Z2033 u39 39),Z3661,(R u12 Z777 12)⟩,⟨(R Z1097 u150 150),Z2483,(R Z1097 u150 150),(R Z1097 u150 150)⟩,⟨(R (R Z1364 u59 59) u155 155),(R u50 Z2765 50),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R Z519 u3 3),(R u50 Z1724 50),(R (R Z3311 u124 124) u126 126),(R Z519 u3 3)⟩,⟨Z917,(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),Z3816,Z917⟩,⟨(R u71 Z1169 71),(R (R Z2615 u59 59) u179 179),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1448,Z2815,Z1448,Z1448⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1563,(R (R Z2885 u64 64) u184 184),(R u1 Z45 1)⟩,⟨(R u78 (R u74 Z683 74) 78),Z1859,Z3388,(R u78 (R u74 Z683 74) 78)⟩,⟨(R Z991 u148 148),Z2329,(R (R Z4048 u62 62) u126 126),(R Z991 u148 148)⟩,⟨Z1202,Z2657,Z1202,Z1202⟩⟩,⟨⟨(R u7 Z304 7),Z1588,(R u57 Z2926 57),(R u7 Z304 7)⟩,⟨(R u71 Z739 71),(R u37 Z1910 37),Z3550,(R u71 Z739 71)⟩,⟨(R u81 Z1050 81),Z2411,(R u81 Z1050 81),(R u81 Z1050 81)⟩,⟨Z1225,(R u37 Z2703 37),Z1225,Z1225⟩⟩,⟨⟨Z386,Z1620,Z3245,Z386⟩,⟨(R u78 Z788 78),Z2054,Z3668,(R u78 Z788 78)⟩,⟨(R (R Z1124 u82 82) u94 94),(R u57 (R u50 Z2490 50) 57),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2777 u62 62),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u12 Z551 12),(R u50 (R u42 Z1732 42) 50),Z3318,(R u12 Z551 12)⟩,⟨Z935,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3825,Z935⟩,⟨Z1182,Z2626,Z1182,Z1182⟩,⟨Z1487,Z2824,Z1487,Z1487⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z1568,Z2894,(R u12 Z158 12)⟩,⟨(R (R u78 Z702 78) u94 94),(R u37 Z1875 37),Z3427,(R (R u78 Z702 78) u94 94)⟩,⟨(R Z996 u148 148),(R u78 Z2359 78),(R (R Z4112 u62 62) u126 126),(R Z996 u148 148)⟩,⟨Z1209,(R u60 (R u50 Z2661 50) 60),Z1209,Z1209⟩⟩,⟨⟨(R u71 Z321 71),Z1592,(R u57 Z3116 57),(R u71 Z321 71)⟩,⟨(R u71 Z748 71),(R u101 Z1939 101),Z3601,(R u71 Z748 71)⟩,⟨Z1058,Z2427,Z1058,Z1058⟩,⟨Z1230,(R Z2722 u181 181),Z1230,Z1230⟩⟩,⟨⟨Z493,(R (R Z1631 u64 64) u160 160),(R (R Z3259 u123 123) u125 125),Z493⟩,⟨(R u78 Z800 78),(R u57 (R u42 Z2070 42) 57),Z3691,(R u78 Z800 78)⟩,⟨(R u7 Z1135 7),(R u50 Z2560 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z1402 12),(R (R Z2801 u114 114) u126 126),(R u12 Z1402 12),(R u12 Z1402 12)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u44 44) u140 140),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3322,(R (R (R u12 Z571 12) u44 44) u140 140)⟩,⟨(R u81 Z944 81),(R (R Z2219 u105 105) u123 123),Z3980,(R u81 Z944 81)⟩,⟨Z1187,(R (R Z2642 u113 113) u123 123),Z1187,Z1187⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z2833,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨Z186,Z1577,Z2901,Z186⟩,⟨(R u7 Z716 7),(R u101 Z1891 101),Z3469,(R u7 Z716 7)⟩,⟨(R Z1021 u92 92),Z2388,(R (R Z4160 u62 62) u126 126),(R Z1021 u92 92)⟩,⟨Z1215,(R u60 Z2665 60),Z1215,Z1215⟩⟩,⟨⟨(R u7 Z339 7),Z1598,(R u57 Z3124 57),(R u7 Z339 7)⟩,⟨(R u12 Z765 12),Z2028,Z3613,(R u12 Z765 12)⟩,⟨Z1078,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1078,Z1078⟩,⟨(R u57 Z1254 57),Z2753,(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z1655 u92 92) u94 94),Z3298,(R u12 Z499 12)⟩,⟨Z876,(R u42 Z2122 42),Z3746,Z876⟩,⟨(R u7 Z1148 7),(R (R (R u50 Z2566 50) u58 58) u178 178),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u60 Z1412 60),Z2808,(R u60 Z1412 60),(R u60 Z1412 60)⟩⟩,⟨⟨Z618,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3328,Z618⟩,⟨Z952,Z2254,Z3994,Z952⟩,⟨Z1194,Z2647,Z1194,Z1194⟩,⟨Z1554,Z2841,Z1554,Z1554⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1559,(R (R Z2880 u64 64) u184 184),(R u1 Z38 1)⟩,⟨(R u78 Z635 78),(R (R Z1842 u44 44) u164 164),Z3384,(R u78 Z635 78)⟩,⟨Z973,(R u37 Z2285 37),Z4013,Z973⟩,⟨Z1199,(R u60 Z2652 60),Z1199,Z1199⟩⟩,⟨⟨(R u78 Z288 78),Z1584,(R u57 Z2923 57),(R u78 Z288 78)⟩,⟨(R Z728 u143 143),(R u37 Z1907 37),Z3519,(R Z728 u143 143)⟩,⟨Z1032,Z2401,Z1032,Z1032⟩,⟨Z1222,Z2683,Z1222,Z1222⟩⟩,⟨⟨(R u7 Z344 7),Z1608,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 Z344 7)⟩,⟨Z778,(R Z2034 u39 39),Z3663,Z778⟩,⟨(R Z1099 u150 150),Z2484,(R Z1099 u150 150),(R Z1099 u150 150)⟩,⟨(R (R Z1365 u59 59) u155 155),(R u50 Z2766 50),(R (R Z1365 u59 59) u155 155),(R (R Z1365 u59 59) u155 155)⟩⟩,⟨⟨Z538,(R u50 (R u42 Z1726 42) 50),(R (R Z3312 u124 124) u126 126),Z538⟩,⟨Z922,Z2170,Z3820,Z922⟩,⟨(R u71 Z1171 71),(R (R Z2616 u59 59) u179 179),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1451,Z2817,Z1451,Z1451⟩⟩⟩,⟨⟨⟨Z141,Z1564,Z2887,Z141⟩,⟨(R u78 (R u74 Z685 74) 78),Z1865,Z3390,(R u78 (R u74 Z685 74) 78)⟩,⟨(R Z992 u148 148),(R u42 Z2330 42),(R (R Z4063 u62 62) u126 126),(R Z992 u148 148)⟩,⟨Z1203,(R u60 (R u50 Z2658 50) 60),Z1203,Z1203⟩⟩,⟨⟨(R u7 Z305 7),Z1589,(R u57 Z2927 57),(R u7 Z305 7)⟩,⟨(R u71 Z740 71),(R u101 Z1933 101),Z3551,(R u71 Z740 71)⟩,⟨Z1051,Z2414,Z1051,Z1051⟩,⟨Z1226,(R u37 Z2710 37),Z1226,Z1226⟩⟩,⟨⟨(R u1 Z398 1),(R Z1627 u160 160),Z3246,(R u1 Z398 1)⟩,⟨Z794,Z2056,Z3670,Z794⟩,⟨(R (R Z1127 u82 82) u94 94),(R u57 (R u50 Z2493 50) 57),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2783,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R (R u12 (R Z567 u10 10) 12) u140 140),(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),Z3319,(R (R u12 (R Z567 u10 10) 12) u140 140)⟩,⟨(R (R Z938 u3 3) u17 17),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3854,(R (R Z938 u3 3) u17 17)⟩,⟨Z1183,Z2630,Z1183,Z1183⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2829 u39 39),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z1569,Z2895,(R u12 Z159 12)⟩,⟨(R u7 Z710 7),(R u37 Z1876 37),Z3443,(R u7 Z710 7)⟩,⟨(R (R Z1017 u82 82) u92 92),(R u78 Z2370 78),(R (R Z4145 u62 62) u126 126),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1210,(R u60 (R u50 Z2662 50) 60),Z1210,Z1210⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1594,(R u57 Z3117 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z749 71),Z1957,Z3602,(R u71 Z749 71)⟩,⟨(R u81 Z1060 81),Z2435,(R u81 Z1060 81),(R u81 Z1060 81)⟩,⟨Z1234,(R u101 Z2729 101),Z1234,Z1234⟩⟩,⟨⟨(R u12 Z494 12),(R (R Z1632 u64 64) u160 160),(R (R Z3260 u123 123) u125 125),(R u12 Z494 12)⟩,⟨Z804,(R u57 (R u42 Z2074 42) 57),Z3694,Z804⟩,⟨(R u7 Z1139 7),(R (R (R u50 Z2562 50) u58 58) u178 178),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u60 Z1403 60),(R (R Z2805 u114 114) u126 126),(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨(R (R (R u12 (R Z572 u10 10) 12) u44 44) u140 140),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3323,(R (R (R u12 (R Z572 u10 10) 12) u44 44) u140 140)⟩,⟨(R u81 Z945 81),(R (R Z2220 u105 105) u123 123),Z3982,(R u81 Z945 81)⟩,⟨Z1189,(R Z2643 u113 113),Z1189,Z1189⟩,⟨Z1502,Z2834,Z1502,Z1502⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z1580,Z2906,(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨(R u7 Z720 7),(R u101 Z1892 101),Z3500,(R u7 Z720 7)⟩,⟨(R (R Z1022 u82 82) u92 92),Z2389,(R (R Z4163 u62 62) u126 126),(R (R Z1022 u82 82) u92 92)⟩,⟨Z1217,Z2666,Z1217,Z1217⟩⟩,⟨⟨(R u7 Z340 7),Z1600,Z3211,(R u7 Z340 7)⟩,⟨Z768,Z2029,Z3644,Z768⟩,⟨Z1087,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1087,Z1087⟩,⟨Z1341,(R u50 Z2754 50),Z1341,Z1341⟩⟩,⟨⟨(R u12 Z500 12),(R Z1656 u94 94),Z3299,(R u12 Z500 12)⟩,⟨(R u50 Z877 50),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3752,(R u50 Z877 50)⟩,⟨(R u7 Z1149 7),(R (R (R u50 Z2567 50) u58 58) u178 178),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u60 (R u12 Z1413 12) 60),Z2810,(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z1818,Z3351,(R (R Z621 u5 5) u14 14)⟩,⟨(R u81 Z958 81),(R (R (R Z2272 u76 76) u106 106) u124 124),Z3995,(R u81 Z958 81)⟩,⟨Z1195,(R u50 Z2648 50),Z1195,Z1195⟩,⟨Z1555,(R Z2855 u103 103),Z1555,Z1555⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2271988 ok2271988)
