import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2373421 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1032271) (lf 57349) (lf 57349)) (lf 53328528744465) (lf 745539) (lf 3227927)) (node (lf 385041) (lf 216195324652584968) (lf 120960776315076) (lf 3178861)) (node (lf 117110136283283) (lf 97318457409680) (lf 69825498701915) (lf 10201579544)) (node (lf 87421711769747) (lf 69823350956087) (lf 16040706222) (lf 12214362166))) (node (node (node (lf 1089541) (lf 15033417824) (lf 1089541) (lf 1089541)) (lf 123705863938193) (lf 14027432077) (lf 3309863)) (node (lf 3288473609) (lf 59927477723173) (lf 119311441649815) (lf 11543085063)) (node (lf 47830433718291) (lf 101716973625493) (lf 53332689952801) (lf 10469998620)) (node (lf 3394345040695296950284) (lf 1581121) (lf 64877763379250) (lf 13893107776))) (node (node (lf 73735) (lf 24741763391523) (lf 1958095) (lf 3195205)) (node (lf 5570207763) (lf 4228259887) (lf 6107586587) (lf 1695879)) (node (lf 118209782210711) (lf 104465954168998) (lf 7181459491) (lf 1015848)) (node (lf 2214846487) (lf 1153027619828400288) (lf 69826908110910) (lf 14362894422))) (node (node (lf 40134926082057) (lf 810742502000967812) (lf 6107603027) (lf 3244369)) (node (lf 46731190542357) (lf 62125695688745) (lf 51132995575837) (lf 10200875032)) (node (lf 119307817394327) (lf 35738221977645) (lf 68726792478765) (lf 11543756844)) (node (lf 14966579351) (lf 954875284410613892) (lf 3178761) (lf 917576)))) (node (node (node (node (lf 548883) (lf 14227996756) (lf 548883) (lf 548883)) (lf 87046200935750735069642768) (lf 1679555) (lf 3326235)) (node (lf 1302673) (lf 26391030824968) (lf 990910679573102740) (lf 3285391)) (node (lf 99516071190661) (lf 3557187603) (lf 69825364451415) (lf 100066027552796)) (node (lf 86871888846994) (lf 69823216672799) (lf 62129722499121) (lf 13893025846))) (node (node (node (lf 2483200005) (lf 1015928) (lf 2483200005) (lf 2483200005)) (lf 123708011454609) (lf 15906611405) (lf 3326251)) (node (lf 5436219409) (lf 97318390292645) (lf 118761685827734) (lf 12214255623)) (node (lf 30238650327059) (lf 12148048020) (lf 53332622835744) (lf 12214255656)) (node (lf 86322065875085) (lf 35738289143856) (lf 8523800663) (lf 12885819456))) (node (node (lf 1122439) (lf 24741763391493) (lf 62128917192781) (lf 3227975)) (node (lf 10403094675) (lf 7449468967) (lf 68725987057755) (lf 14362402902)) (node (lf 7896026205551422750854) (lf 106115288719541) (lf 15906414757) (lf 105564659515436)) (node (lf 6375596059) (lf 680003) (lf 2105536) (lf 1597552))) (node (node (lf 79174032212100) (lf 30239724199971) (lf 6107586579) (lf 3277149)) (node (lf 29139004465157) (lf 62125695672361) (lf 105181121531399715726917660) (lf 105563317338136)) (node (lf 119309428007061) (lf 68723839311917) (lf 68726792233005) (lf 13087703092)) (node (lf 35736342749213) (lf 963883583311200390) (lf 3162383) (lf 14227767375)))) (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 106113677910173) (lf 6241787981) (lf 3277089)) (node (lf 1695903) (lf 11745468587) (lf 47834326425623) (lf 3187075)) (node (lf 117108525670533) (lf 33538661834789) (lf 105785658228184424664121374) (lf 10469572636)) (node (lf 51131384569883) (lf 12953575607) (lf 62129789599792) (lf 12214730806))) (node (node (lf 9463472261) (lf 6644080675) (lf 1695823) (lf 3195197)) (node (lf 14026940557) (lf 130303739076749) (lf 123709622509721) (lf 548871)) (node (lf 84023517438318590189256710) (lf 30239992635415) (lf 141302345474265) (lf 589864)) (node (lf 121506840682637) (lf 106115691389089) (lf 8389492828) (lf 589891))) (node (node (lf 1122313) (lf 10773132750418740527108) (lf 62127843385361) (lf 3162443)) (node (lf 15944596496403) (lf 12819243183) (lf 68725718605853) (lf 1106032)) (node (lf 18143619751945) (lf 105565532897460) (lf 7449976939) (lf 11543371820)) (node (lf 3468267126628559306774) (lf 1613893) (lf 3219847) (lf 1597564))) (node (node (lf 86321394720901) (lf 11745419427) (lf 46734814781461) (lf 3244383)) (node (lf 83417800140907063963435012) (lf 35737416572945) (lf 123709890863261) (lf 10201194520)) (node (lf 7969714099905612644488) (lf 68723570810909) (lf 15906472108) (lf 116560312827956)) (node (lf 53330676293663) (lf 44535120437257) (lf 3293455) (lf 15033172047)))) (node (node (node (node (lf 1335443) (lf 14362329174) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 7315628109) (lf 3195173)) (node (lf 1140957193) (lf 1417261) (lf 531472590289027094) (lf 10469212167)) (node (lf 7822230218758660702340) (lf 32988906012708) (lf 122609909481630) (lf 117658213859356)) (node (lf 51129505521677) (lf 106115691372703) (lf 974899) (lf 12885450816))) (node (node (lf 11074183301) (lf 3615787041520735256611) (lf 909391) (lf 3326269)) (node (lf 14027202705) (lf 1062944631225090188) (lf 123159866671256) (lf 589831)) (node (lf 100615985504407) (lf 531458844581576726) (lf 9445746397716005191840) (lf 14362001448)) (node (lf 990879889489084556) (lf 869299194036617376) (lf 68726725247036) (lf 1695939))) (node (node (lf 40134925950981) (lf 99517413499013) (lf 101553901350691461298487312) (lf 3293515)) (node (lf 46731190509587) (lf 1450033) (lf 68725987057741) (lf 1106044)) (node (lf 17593863929864) (lf 12819194011) (lf 7449960491) (lf 123156845821996)) (node (lf 10671579287) (lf 11953868503918561476612) (lf 3285391) (lf 1695816))) (node (node (lf 112711552966797) (lf 26940786663461) (lf 46734747664404) (lf 3195235)) (node (lf 99516071190675) (lf 91882494582086001678942224) (lf 123160135041180) (lf 123155503644696)) (node (lf 7969822190145161560200) (lf 11658900734476825231388) (lf 69826572574767) (lf 12080578612)) (node (lf 35736342732817) (lf 43985364631560) (lf 3227925) (lf 983119))))) (node (node (node (node (node (lf 286725) (lf 1695870) (lf 286725) (lf 286725)) (lf 53330676293657) (lf 876635) (lf 3277079)) (node (lf 253959) (lf 26391030841380) (lf 120960776315028) (lf 3244397)) (node (lf 86321931657349) (lf 105564995960976) (lf 69825498701911) (lf 10469310492)) (node (lf 10671595675) (lf 69823350956079) (lf 62129856946257) (lf 13087719478))) (node (node (node (lf 1409359877) (lf 983152) (lf 1409359877) (lf 1409359877)) (lf 123708011454621) (lf 14832738501) (lf 3326247)) (node (lf 5435957257) (lf 2213825486369090469900) (lf 122060287959238) (lf 11543830572)) (node (lf 30238650343447) (lf 12349513892) (lf 53332555735073) (lf 10470015004)) (node (lf 88521223397525) (lf 35738356260913) (lf 8523817079) (lf 116561118134336))) (node (node (lf 188423) (lf 29139809902627) (lf 1712209) (lf 3227973)) (node (lf 3422740499) (lf 7449485359) (lf 423388948615282714) (lf 14227767303)) (node (lf 6715326495144419672198) (lf 104465954168982) (lf 1594332548849745954) (lf 1032232)) (node (lf 4228128799) (lf 1597507) (lf 69826907979838) (lf 15033172035))) (node (node (lf 79791760533807327459983364) (lf 1368103) (lf 5704933395) (lf 3342673)) (node (lf 29138736029701) (lf 62126769446959) (lf 68725718556701) (lf 94568200896536)) (node (lf 101715094462601) (lf 35738221977629) (lf 68727060930637) (lf 100067638165556)) (node (lf 8191210140627843104918) (lf 1630279) (lf 3211529) (lf 983112)))) (node (node (node (node (lf 548899) (lf 14228062292) (lf 548899) (lf 548899)) (lf 87046201075363972919820312) (lf 13826097346) (lf 3178785)) (node (lf 1695889) (lf 1342130966160048171) (lf 1761367) (lf 3309935)) (node (lf 117108257235077) (lf 3691405347) (lf 69825364451359) (lf 105563585773596)) (node (lf 1286173) (lf 11732417495893667069982) (lf 62129789829200) (lf 116560447045686))) (node (node (node (lf 4630683653) (lf 1032312) (lf 4630683653) (lf 4630683653)) (lf 8265006124671624741008) (lf 14832738445) (lf 3178801)) (node (lf 2951695242168969035784) (lf 97318390292621) (lf 122060220711062) (lf 12214919222)) (node (lf 47832446984211) (lf 101167217803412) (lf 53332488618016) (lf 12885426216)) (node (lf 121506572230805) (lf 35738289143840) (lf 8523800631) (lf 12885884992))) (node (node (lf 1237127) (lf 29139809902597) (lf 53331750395921) (lf 3260743)) (node (lf 10403111059) (lf 7449600047) (lf 53332555816989) (lf 15033171975)) (node (lf 1253401) (lf 101717107974297) (lf 15839297700) (lf 11543273516)) (node (lf 4228112407) (lf 811075) (lf 3162371) (lf 983107))) (node (node (lf 83572078723204) (lf 10846892702916925472774) (lf 1744981) (lf 3342685)) (node (lf 46731190509573) (lf 35737416605713) (lf 105181121517887267174711324) (lf 10201096216)) (node (lf 119309428072601) (lf 68723839311901) (lf 13429734148749316948012) (lf 12080185396)) (node (lf 53328528793629) (lf 44535120453701) (lf 3211535) (lf 14228774996)))) (node (node (node (node (lf 1335429) (lf 14362214486) (lf 1335429) (lf 1335429)) (lf 123705863954589) (lf 7315529805) (lf 3293473)) (node (lf 1695919) (lf 11611234467) (lf 52232641372183) (lf 3219847)) (node (lf 117110136348821) (lf 33538661834773) (lf 105785658223678075989245982) (lf 10469629980)) (node (lf 18143888187405) (lf 12953575599) (lf 62129655382064) (lf 12214796342))) (node (node (lf 10000343173) (lf 3422871587) (lf 663631) (lf 3244349)) (node (lf 10805715081) (lf 792728653582860428) (lf 123709622493337) (lf 1597447)) (node (lf 84023517546408279781031942) (lf 34638307581975) (lf 141302345474257) (lf 647208)) (node (lf 121506572181645) (lf 141300197744825) (lf 8389492796) (lf 1597512))) (node (node (lf 22541129293829) (lf 99517413499043) (lf 62128917192721) (lf 3195211)) (node (lf 29138736029715) (lf 11745452199) (lf 53332555767885) (lf 983047)) (node (lf 17593863946260) (lf 101717040857240) (lf 7315742819) (lf 13892943916)) (node (lf 10805829787) (lf 46734412161093) (lf 3227907) (lf 1032259))) (node (node (lf 95118293082253) (lf 12282290339) (lf 51132995510293) (lf 3277151)) (node (lf 83418980732527781374738436) (lf 62126769446953) (lf 121510330736797) (lf 13892780056)) (node (lf 7969822190145161576596) (lf 68723570745373) (lf 1957999) (lf 117659824472116)) (node (lf 18143888220177) (lf 43985364631620) (lf 3326223) (lf 15034081376)))) (node (node (node (node (lf 1597587) (lf 15033303136) (lf 1597587) (lf 1597587)) (lf 106113677893785) (lf 14027432133) (lf 3162407)) (node (lf 2214731789) (lf 33538393350181) (lf 531476438915268630) (lf 10470088732)) (node (lf 7822230220957683957892) (lf 32988906012692) (lf 1843297) (lf 123155772080156)) (node (lf 51131384602653) (lf 12819292335) (lf 811091) (lf 13087801408))) (node (node (lf 13221666949) (lf 11476983971) (lf 1712335) (lf 3277119)) (node (lf 7674638256168252833928) (lf 1062946280693858444) (lf 6376104027) (lf 1105992)) (node (lf 118208171548823) (lf 531454995955236886) (lf 9445746397716005126304) (lf 15033172008)) (node (lf 990878240020267148) (lf 1153027620231119024) (lf 69826975096895) (lf 14227767363))) (node (node (lf 22541666230281) (lf 12148121765) (lf 123709085556881) (lf 3342667)) (node (lf 46732801122323) (lf 26941189365801) (lf 53332555702301) (lf 1032199)) (node (lf 101715094462613) (lf 1564827) (lf 1941613) (lf 11543642156)) (node (lf 12819095707) (lf 14295867589) (lf 3293443) (lf 14227767368))) (node (node (lf 918820095555379332) (lf 22542605918217) (lf 414377900465750036) (lf 3228003)) (node (lf 117108257235091) (lf 91882494649641645491191824) (lf 121510263619740) (lf 10201464856)) (node (lf 1269787) (lf 1564735) (lf 69826438324271) (lf 12080611380)) (node (lf 53328528777233) (lf 43985364615176) (lf 3277077) (lf 1695864))))) (node (node (node (node (node (lf 548869) (lf 117661971955796) (lf 548869) (lf 548869)) (lf 53330676293649) (lf 12175328519692063703106) (lf 3244315)) (node (lf 385055) (lf 22542538801160) (lf 118761551593620) (lf 3309933)) (node (lf 99516339658901) (lf 3691421747) (lf 53332690001951) (lf 94568469331996)) (node (lf 10537361555) (lf 69823350956063) (lf 62129856946225) (lf 12214403126))) (node (node (node (lf 2483101701) (lf 1015920) (lf 2483101701) (lf 2483101701)) (lf 106113677861009) (lf 15906480325) (lf 3244331)) (node (lf 3288604689) (lf 3984712917445207425036) (lf 999917878962077846) (lf 12080021511)) (node (lf 47830836387863) (lf 12349513876) (lf 53332622934096) (lf 11543085096)) (node (lf 88521223397517) (lf 35738356260897) (lf 8121147479) (lf 117660629778496))) (node (node (lf 319495) (lf 29140078338083) (lf 53331750395977) (lf 3342661)) (node (lf 3025491222364862709779) (lf 4228243499) (lf 1810525) (lf 14228185172)) (node (lf 7895918115861830975622) (lf 101167352037526) (lf 1941701) (lf 98967589650476)) (node (lf 6375612447) (lf 565315) (lf 69826371108926) (lf 15033983072))) (node (node (lf 79791760605864921497911300) (lf 30239321546787) (lf 6107619411) (lf 3178845)) (node (lf 46730922074117) (lf 35737416605737) (lf 68725718491165) (lf 98966247473176)) (node (lf 119309428007063) (lf 68723839311925) (lf 68727060930605) (lf 105565196386356)) (node (lf 1318945) (lf 12027628456416746422278) (lf 3227913) (lf 1015880)))) (node (node (node (node (lf 9518817198302440767492) (lf 14228095060) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 87046201075363972919820304) (lf 1679437) (lf 3211553)) (node (lf 1302663) (lf 1342130966160039970) (lf 52232641470535) (lf 3342703)) (node (lf 117110136316053) (lf 3691405331) (lf 69825364418591) (lf 10469531676)) (node (lf 33537319477275) (lf 11732696719620923834398) (lf 62129789829168) (lf 117659958689846))) (node (node (node (lf 4630814725) (lf 1032316) (lf 4630814725) (lf 4630814725)) (lf 1335331) (lf 15906480269) (lf 3309873)) (node (lf 10805715085) (lf 95119232770189) (lf 123709622509781) (lf 12885426183)) (node (lf 47832447049751) (lf 1499191) (lf 141302345490653) (lf 548904)) (node (lf 121506572230797) (lf 35738289045536) (lf 7986667575) (lf 12885917760))) (node (node (lf 1368199) (lf 29140078338053) (lf 62128917192777) (lf 3293511)) (node (lf 84672462880915) (lf 11879702699) (lf 68725718605909) (lf 15033491552)) (node (lf 18143619768341) (lf 106115288719513) (lf 1630375) (lf 13087637548)) (node (lf 6375596055) (lf 1614019) (lf 3187075) (lf 1597560))) (node (node (lf 1155085) (lf 10846928735012479320070) (lf 51132995625029) (lf 3162463)) (node (lf 46732801187861) (lf 62126769446957) (lf 123709890928845) (lf 13087473688)) (node (lf 119309428007049) (lf 33538661785629) (lf 13429788191944845393964) (lf 12080242740)) (node (lf 35736342749209) (lf 40136939708425) (lf 3244303) (lf 14362001487)))) (node (node (node (node (lf 1597573) (lf 14362280022) (lf 1597573) (lf 1597573)) (lf 106113677910169) (lf 6241755205) (lf 3326241)) (node (lf 927837191354318982) (lf 11745452195) (lf 531476438915366982) (lf 10200743943)) (node (lf 117110136283269) (lf 29140480991253) (lf 123710025162911) (lf 13892812828)) (node (lf 33537319477269) (lf 12953575583) (lf 974947) (lf 12214829110))) (node (node (lf 13221568645) (lf 6644097059) (lf 647239) (lf 3277117)) (node (lf 14026940553) (lf 1062946280693907620) (lf 123159866687700) (lf 1105987)) (node (lf 100615582834835) (lf 279253416822489110) (lf 123709622460577) (lf 1695784)) (node (lf 720662262378037388) (lf 141300197744817) (lf 8389361724) (lf 1695811))) (node (node (lf 22541666164741) (lf 11611185315) (lf 101553310987325458780586000) (lf 3244363)) (node (lf 46730922074131) (lf 12819226791) (lf 68725987057749) (lf 1106040)) (node (lf 13745371906056) (lf 105565532897432) (lf 7315742763) (lf 116559775957036)) (node (lf 10805829783) (lf 46734143692805) (lf 3252619) (lf 1597566))) (node (node (lf 95118293049477) (lf 12282355879) (lf 50583239802948) (lf 3318163)) (node (lf 83418980840616371454885892) (lf 62125695639569) (lf 123160135106764) (lf 116558433779736)) (node (lf 7969822186296669536392) (lf 11658630518499183001628) (lf 69826572574827) (lf 123157382692916)) (node (lf 35736342732825) (lf 360328107062231048) (lf 3178773) (lf 917583)))) (node (node (node (node (lf 1597603) (lf 15033368672) (lf 1597603) (lf 1597603)) (lf 123705863938201) (lf 14832771277) (lf 3211559)) (node (lf 5435957261) (lf 59926672416805) (lf 122610110881991) (lf 327687)) (node (lf 1237015) (lf 29140413874196) (lf 53332690051153) (lf 10469900316)) (node (lf 33537050976269) (lf 12819292319) (lf 811059) (lf 12885491776))) (node (node (lf 7231862348606289805445) (lf 93469629776035) (lf 1695943) (lf 3350935)) (node (lf 1204243) (lf 1433647) (lf 6241869907) (lf 1695751)) (node (lf 118209782161559) (lf 531458844581478422) (lf 9445746397715736690848) (lf 917544)) (node (lf 990879889489035404) (lf 1153027620231119008) (lf 69826438225983) (lf 14228676692))) (node (node (lf 40133852274697) (lf 11611185285) (lf 114912791199888) (lf 3178833)) (node (lf 15944596496389) (lf 35737416622125) (lf 68725987057693) (lf 1106046)) (node (lf 119307280507029) (lf 1400987) (lf 68727060930667) (lf 11543707692)) (node (lf 14966579355) (lf 117111747289221) (lf 3326211) (lf 14362001480))) (node (node (lf 918828891648401540) (lf 26940786663433) (lf 50583239688212) (lf 3309923)) (node (lf 99516339626131) (lf 106114751783085) (lf 1826911) (lf 10201530392)) (node (lf 1270064574955225115) (lf 35738356211759) (lf 13503521126143666798638) (lf 12080627764)) (node (lf 53330676293661) (lf 745549) (lf 3326229) (lf 1015887))))) (node (node (node (node (node (lf 286739) (lf 123159530176596) (lf 286739) (lf 286739)) (lf 87045020344130017658339344) (lf 1695949) (lf 3277083)) (node (lf 9961593105864873607174) (lf 26391030841352) (lf 120960574849172) (lf 3211631)) (node (lf 117108525703317) (lf 3557187619) (lf 69825498701855) (lf 98966515908636)) (node (lf 10671579283) (lf 69823216672815) (lf 62129856716849) (lf 12214460470))) (node (node (node (lf 4630585349) (lf 1032304) (lf 4630585349) (lf 4630585349)) (lf 123708011454617) (lf 13758931085) (lf 3309867)) (node (lf 5436088337) (lf 3984766962290204639244) (lf 122060287959190) (lf 12080701492)) (node (lf 47832447000599) (lf 101167217803412) (lf 53332622934048) (lf 12080021544)) (node (lf 121506840682651) (lf 35738356162593) (lf 8121147447) (lf 123158187999296))) (node (node (lf 581639) (lf 29140078370853) (lf 62127843418185) (lf 3211591)) (node (lf 10134659219) (lf 4228243495) (lf 53332555817045) (lf 14362001415)) (node (lf 7896026205551489900678) (lf 104465886920854) (lf 1613989) (lf 100067101294636)) (node (lf 2080595991) (lf 581699) (lf 2105568) (lf 917571))) (node (node (lf 84122371432581) (lf 30239724216359) (lf 5839151123) (lf 3195229)) (node (lf 46732801155093) (lf 26941055115281) (lf 105180088500219139439820828) (lf 100065759117336)) (node (lf 101715094446217) (lf 35738221912093) (lf 62129722466349) (lf 12080144436)) (node (lf 18144022470681) (lf 12027664488512300269574) (lf 3244301) (lf 1032264)))) (node (node (node (node (lf 1106053) (lf 14228111444) (lf 1106053) (lf 1106053)) (lf 88521357631641) (lf 5436448837) (lf 3244321)) (node (lf 1433735) (lf 96218878664867) (lf 52232641470487) (lf 3252619)) (node (lf 99516339626117) (lf 1482805) (lf 105784551419033653416149022) (lf 13087506460)) (node (lf 33537051025429) (lf 11732696719070564040734) (lf 508967238280806448) (lf 123157516910646))) (node (node (lf 2508919334607006007301) (lf 2617548835) (lf 8707854109071898083468) (lf 3178813)) (node (lf 11879456909) (lf 130303739125901) (lf 119311441764505) (lf 12886007872)) (node (lf 84022336846697872777953286) (lf 34638307680279) (lf 141302345490641) (lf 1597480)) (node (lf 121506840682645) (lf 35738154827808) (lf 68726792364093) (lf 12885934144))) (node (node (lf 1630343) (lf 10773096719422698307588) (lf 53331750363153) (lf 3342663)) (node (lf 1220629) (lf 11879702695) (lf 51133398294557) (lf 917511)) (node (lf 13745439023113) (lf 106115288703129) (lf 15973531814) (lf 11543314476)) (node (lf 6375858207) (lf 1630403) (lf 3195139) (lf 1015875))) (node (node (lf 9887797121271134789636) (lf 100617059360931) (lf 51132995624981) (lf 3211615)) (node (lf 46732801122309) (lf 62125695672337) (lf 123709890928797) (lf 10201137176)) (node (lf 6789122479188201341064) (lf 68723570810925) (lf 15906480301) (lf 13893009460)) (node (lf 53328528793625) (lf 44535120453641) (lf 3260687) (lf 14362992726)))) (node (node (node (node (lf 1204359) (lf 14362312790) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 7315497029) (lf 3178789)) (node (lf 1187857) (lf 95669055742114) (lf 531476438915366934) (lf 10201653272)) (node (lf 6641530511650192507012) (lf 33538661720085) (lf 123160269275294) (lf 116558702215196)) (node (lf 51129505521685) (lf 106115691372719) (lf 974931) (lf 12214845494))) (node (node (lf 13221601413) (lf 6644129827) (lf 778319) (lf 3309885)) (node (lf 11879587985) (lf 1062946280693907596) (lf 123159866687640) (lf 1597575)) (node (lf 118207768879251) (lf 531458844581576742) (lf 8302034753247350751392) (lf 14227767336)) (node (lf 990879889489084564) (lf 141300197695665) (lf 68726725247036) (lf 1597519))) (node (node (lf 40133852209157) (lf 12148056227) (lf 101553901283135817486237712) (lf 3260747)) (node (lf 29139004465171) (lf 8781505959783715651750) (lf 53332555767837) (lf 1015815)) (node (lf 17593863946248) (lf 105565532881048) (lf 7449960547) (lf 117659287601196)) (node (lf 12819112095) (lf 11953832472922519257092) (lf 3260675) (lf 647240))) (node (node (lf 112710479093893) (lf 819750800901554310) (lf 50583239802900) (lf 3342687)) (node (lf 86321931657363) (lf 62126769446929) (lf 123160135106716) (lf 117657945423896)) (node (lf 7969822190145161576584) (lf 11658900736126696652828) (lf 62129856929839) (lf 12080513076)) (node (lf 53328528777241) (lf 40136872591368) (lf 3195157) (lf 1695856)))) (node (node (node (node (lf 873787397950718084) (lf 15033401440) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893777) (lf 15906513101) (lf 3227943)) (node (lf 2214731785) (lf 59927477755949) (lf 122610110881943) (lf 1105960)) (node (lf 30238247673875) (lf 32988905898004) (lf 53332690051105) (lf 10469965852)) (node (lf 51131384569877) (lf 864796144030826654) (lf 679987) (lf 12885549120))) (node (node (lf 1105927) (lf 1351717) (lf 1827023) (lf 3178821)) (node (lf 1543675923) (lf 3288719399) (lf 6376087635) (lf 1105999)) (node (lf 118209782145171) (lf 855785096552431766) (lf 9445746396616225063072) (lf 983080)) (node (lf 1302559) (lf 1153027620231053472) (lf 69826908110942) (lf 14362001475))) (node (node (lf 40134926016521) (lf 12148056197) (lf 5839167571) (lf 3211601)) (node (lf 29139004497941) (lf 35737416622121) (lf 68725718556749) (lf 85772107743256)) (node (lf 101715631349911) (lf 12752076954) (lf 62129722712109) (lf 11543740460)) (node (lf 12819095703) (lf 14295801989) (lf 3350935) (lf 15033172040))) (node (node (lf 253969) (lf 26940786647049) (lf 121510330671253) (lf 3342691)) (node (lf 117108525670547) (lf 106114751766673) (lf 53332690034775) (lf 10201563160)) (node (lf 1270064574955216914) (lf 35738356211743) (lf 13503584176538449985582) (lf 105565330604086)) (node (lf 35736342700049) (lf 876621) (lf 3211543) (lf 1695868))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20be24b859f0671 0x20c62d681270931 0x18040068265025d 0x17b42e885d50b9e) (w 0x88c1df45d18bd6 0x88410980949067 0x20de1ac82b6906b 0x20e62f486910c55)) (q (w 0x174c41dc68f0ca9 0x3441fc405107b 0x210e06783289083 0x174a422c3050635) (w 0x17aa2eac00d0baa 0x3404385cf0d26 0x212610183aa908f 0x149a425c2470631))) (q (q (w 0x177c2f9484d89ba 0x2146327884f810e 0xca2429c0730575 0x1a442f048558226) (w 0x178604380650bd2 0x120a42bc4e30b69 0x156c2d9485981f6 0x2176278840a90b7)) (q (w 0x149a42fc1f5075d 0xf7c2a548618a06 0x135c0fe852690c7 0x219e080832490cb) (w 0x512434c4ef0905 0x77e1a0834503be 0x10142f586930ca5 0xd3c395486b810e)))) (q (q (q (w 0x1b143f5809490db 0x1ef63de801e90df 0x11f2438c0f90649 0x117c23c487389ae) (w 0x21de0eb809490eb 0xe5404a487985a2 0x21f6182831c90f7 0x192e30186890c95)) (q (w 0xca243fc2530645 0xd943af488184a6 0xa4c15a488386c2 0x221e1b286fe910b) (w 0x14aa444c3910685 0x1554146488b89aa 0x170a146c2a3054e 0xe4c43d45558a06))) (q (q (w 0x177e2ef865a90f7 0x252446c3811059 0xda43ac488f8306 0x194c2024891903e) (w 0x2256149835e9127 0x25244bc1850199 0xa4444748998522 0x86c10e87a6911f)) (q (w 0x22762cc85c29137 0x227e18d859f08f1 0x22861fb80a307e5 0x145a451c45f092d) (w 0x27c1d641dd83ba 0xf342a548a58142 0x22a634985ce914f 0x17362e686510809))))) (q (q (q (q (w 0xea2328c10b0909 0x4e404a48ab8702 0x22be1ed8480915b 0x22c612e8255003d) (w 0x3cc2e586910be9 0x2dc04a45f5801a 0x17bc344863a9167 0x22de043838f116b)) (q (w 0x102a45cc34f0645 0xdbc18c48bb8852 0x22fe073831e917b 0x23061af81d90311) (w 0x230e02180450675 0x153a462c44d07f1 0xfcc2b988c787c6 0x1840aa48c98b22))) (q (q (w 0x233603c82ba9197 0x176620285d90cad 0x92414446578cd2 0x233e1ed854a8cd3) (w 0xc72468c4270a95 0xf442a548d381ce 0xc6a46bc23f11ab 0x39c23c48d981da)) (q (w 0x237603c81bc91b7 0x11f246fc06102b1 0x7dc46f48e187a2 0x2396101815291c7) (w 0xeaa473c0510511 0x195420248e983ea 0x23b62d3879691d7 0x238a477c44d0a55)))) (q (q (q (w 0xb941d748f181c2 0x23d612d832891e7 0x117c23b48f7820a 0x23ee0fe83ae91f3) (w 0x17a247ec1370199 0x23fe043865d0d22 0xc92480c0790571 0x43419249038226)) (q (w 0x241e2f58086920b 0x14aa484c2ed075d 0x20e4043490b83ee 0x243624983f89073) (w 0x243e17f82fd0129 0xe54488c18306bd 0x49c2d683389227 0x245e1318286922b))) (q (q (w 0x11da48cc4fd0955 0x247618e891b8b3e 0xf4448fc55b0a95 0xfea490c47d0b62) (w 0x24960308923889a 0x249e091811f108d 0x11da494c3051179 0x3dc00f492b89aa)) (q (w 0x39c0ac492d8206 0xd0c16a8876925f 0x113c1fc42d5868a 0x24c6182833a90ef) (w 0x1012499c263068d 0xd943d749358cb6 0x24e626e85b4926f 0x3b448dc91b0635)))))) (q (q (q (q (q (w 0x1ee215807a9277 0x5522f2c68f0bc9 0x49c0aa493d823e 0x39c0768206927f) (w 0x250e15f858c9283 0x324a2c68f0c85 0x6f24a3c6910b96 0x12524a4c0730432)) (q (w 0x6da4a5c46509fe 0xa4c159494d830a 0x254627e84a6929f 0x166418d4953823a) (w 0x255e028828092ab 0x164a4acc36f0b69 0x102427a495b889a 0x257e22f849892bb))) (q (q (w 0x25624b0c5650e79 0x15942dc4959898a 0x1cbc42e870292c7 0x259e182884a92cb) (w 0xe5e1cc83970129 0x25a610d822709ed 0x129a4b5c11d1145 0xbd4031496d826e)) (q (w 0x15ac1328283050a 0x178c2e58683001a 0x190c34986910d1e 0xf5c2a986410c7e) (w 0x178e23884170b42 0x24ea321c45f08e9 0x1cc27d468386e2 0x1e324b7c0bb0856)))) (q (q (q (w 0x13d24b8c5a50b4e 0x223c15b4973880e 0x13d421581b512eb 0x13d24bbc97309ee) (w 0x7a4bbc9770852 0x3dc0d58103112a 0x22564ae84f712ee 0x16c2476c5a311d9)) (q (w 0x25ee15d89798ab6 0x6cc48e897d847e 0xd7a0d9c4c5019e 0x69c10880950522) (w 0x25de27b897312ee 0x21a4bfc6890bdd 0xbd41c688b5916a 0x24b40da438d85c2))) (q (q (w 0x60c1af82930556 0x5c24c0c095125b 0x10a441b498380a2 0x1cc0d981b509ea) (w 0x11ac27b821f05fe 0x222c1008926930b 0x8bc2d885830af2 0x247423e85c1005a)) (q (w 0xc1419b833901ce 0x1b4435586970dba 0xfc35f86b50d9a 0x13141bd898510f6) (w 0x5ca4c3c46b12e6 0xc1419c83b3023a 0x10fc21d87890a7a 0x101c27d498986f6))))) (q (q (q (q (w 0x186634986189317 0x23624c6c7c910b9 0x25e415b48d986e2 0x6c00a8118931f) (w 0xd7c155885d036a 0x88c04a887b0306 0x6d24c8c2ff05fa 0xada41bc073106e)) (q (w 0x6c410c820f1132 0x22660c288b08363 0x13d24c9c1b50576 0x25e24cac4f7119a) (w 0x10ac27a4997898a 0x26544588185036a 0x1abc4ae81b3132e 0x182a4cac46b09ee))) (q (q (w 0x81c4ccc5e90d22 0x118c2d0499b810e 0x267e0068543133b 0x23242e9867b07aa) (w 0x195413182650d1e 0x14042de8405066e 0x15742b1872b0f5e 0x265416c85930b22)) (q (w 0x1134477852503ca 0x1e7c3cc86ad0f52 0x1e9c26285a7060a 0x265613389269193) (w 0x23263bf88c90f39 0x11ac4b9898510f5 0x7c14982b6930b 0x6144b780670852)))) (q (q (q (w 0x1cc27a81b5083a 0x25a44ae8985112a 0x225623584f70366 0x17044d0c5730a9d) (w 0x13c026837b0dba 0x26962e383be9347 0x225423589691346 0x268e1328238912b)) (q (w 0xee244ac8951191 0x25dc10f89a786a6 0x13dc0d9830f130a 0x12a436449a988d6) (w 0x1a5c073892b08be 0x26a4025804f0d9a 0x232423588950972 0x25744c28980912b))) (q (q (w 0xbfc17e84f712e6 0x16424c0c46b12d2 0x1aec368844d1342 0x2604026804f0d9a) (w 0x171c1de498185b2 0xbfc17e80950422 0x1b2427e84a4930b 0x39c22688f90a4a)) (q (w 0x1b3435d86970da2 0xd4c4c2804b009e 0x22544c084b9130e 0x25cc27b84c5061e) (w 0x125244ac8c908d6 0xa12464c52507d6 0x344a0826500be 0x1a3c34985d30c1a))))))) (q (q (q (q (q (q (w 0xc5c20286550ca6 0x36c2d885b50aba 0x25064cc80868c1b 0x22524c0c4230a95) (w 0x6bc4bb489591da 0x177c30a41af843e 0x25c2808207080a 0x157443d8525038a)) (q (w 0xefc22688ef0ac6 0x62c4b985c70eb6 0x1d3c35187510e96 0x1d244b4814b09ee) (w 0x13143b085b108d6 0x1c922efc9590eb2 0xf8c04383f900be 0x98c349854f0bd6))) (q (q (w 0x15e420283370ca6 0x71428085730b7a 0x158c2ae85250b22 0xb643ad844d11de) (w 0x1a843b085b10bbe 0xc142d387510e96 0x25643ac84c50e9e 0x23141f184a88bbf)) (q (w 0x184465811d0eb6 0x1d5c23584b90e4a 0x39c3a7892b08be 0x1d1c2ef87590dc6) (w 0x6d225cc959112a 0x8fc48e80cf1132 0x1c2a2efc6af0f36 0x1e6c3d0868310ba)))) (q (q (q (w 0x21ea44ac4b9098a 0x142441f4837906e 0x16143e0800d0b7e 0xa1414484a504ca) (w 0x3bc06d805102c6 0x8fc04a891d12de 0xadc15d81830522 0xf0c262846b036a)) (q (w 0x158c2ae87b7079e 0xd7c15688a6907f 0x1f542d8883f035a 0x14c4296885d0e5e) (w 0x20cc1dc898d0a66 0x25a42628997106e 0x6cc18288c308d6 0x17c04348338b4e))) (q (q (w 0x124c1ea83f90ba2 0x7343f786430256 0x170c25882670b06 0x262419c83370b82) (w 0xc14461814b06f6 0x169c2d887b50862 0x20fe13b854e906f 0x264c0d6835f0526)) (q (w 0x16c42ad8735106e 0x24c21e87f71006 0x131441984410f72 0x20ce0d9846b12d2) (w 0x741e78581107d 0x25a404a887b125a 0x20de17f82fd08d6 0x126409685d1010d))))) (q (q (q (q (w 0xa0c02f83ed04ce 0xf5406d83170512 0x230c22f864311f2 0x153a2e8c5a7060a) (w 0x47419d883f84c6 0x17443f784b1094a 0x10f43da87350b6a 0x20dc220843f0862)) (q (w 0x169c182814b098a 0x4c2419c83305b2 0x1184284847701b6 0x1a3c32d8601080a) (w 0x21c2f985ed0c7a 0x170c04b8579039a 0xdec43d83390b82 0x21aa41bc3051186))) (q (q (w 0x16fc4b7c50d0a12 0x174417082f50b0a 0x25de2d383051186 0x90c23184611081) (w 0x261648e84770496 0x58e05d8163094d 0x58e0b1842b09f5 0x2540c3813703c5)) (q (w 0xadc15d82911162 0x97401b854a830f 0x1c640b1818700f6 0x14c4296870312ee) (w 0x25a41df83b90a66 0x20dc2ad85b50e1e 0x1c4c2d8855d0ac6 0x11ac4c586830e1a)))) (q (q (q (w 0x1ee262814b0b4e 0x12c409d89830511 0x261438c80cf062e 0xbfc381809512ee) (w 0x158c03d82d905fa 0x52c2da85b10aba 0x262c18288c312d2 0x1a0c389870d08d6)) (q (w 0x1c7439184c50b4e 0x1ee26286831066 0x1adc360885d0d35 0x12e4262868300f6) (w 0x2174388407b912a 0x1a0c03d87d90f66 0x217203dc4b9098a 0x1c220b1c7890f06))) (q (q (w 0x1ec26281630d06 0x156c453407b8972 0x39c43e823f0b62 0x61e262885d0dda) (w 0x2482299c6b710b9 0x1bcc073891d047e 0x61e26281871067 0x262c2ae898512c9)) (q (w 0x1c4c386869908d6 0x1314073847d07a6 0x1b7c38885b10e3a 0x1ec25c81870d06) (w 0x58c384407b898a 0x131403d85b506e2 0x11842d0407b8972 0x196c33f84050a86)))))) (q (q (q (q (q (w 0x99400685dd0c7a 0x1d3442e84b882c7 0x61e4ac807b0ea6 0x12e61b880ed1089) (w 0x1ec3a381870e0a 0x39c374407b92b2 0x264c11f891d0362 0x6cc27a842b119a)) (q (w 0x16c42ad897312ba 0x61e262846b0d5e 0x14042bc809710d5 0x170c2e080950a0e) (w 0x6c61bd839b073a 0xc0c2f58097010d 0xa4420286530d26 0xae428385010af2))) (q (q (w 0x11342ef85250b22 0xb643cf87990d5a 0x177e149801e8367 0x158c2ad81b30f39) (w 0x152a0d9c5b10aba 0x6cc0d3835f0552 0x6c427a84230856 0x156c2b1855d030e)) (q (w 0x1ab44b984c50b62 0x1ea43d3879f0f32 0x1ec35787af0b46 0x25744c9418788d6) (w 0x6bc27a842b0852 0x6bc067891c835f 0x10a426288cd047e 0x6be235839109ea)))) (q (q (q (w 0x26120d8c0e71239 0x16c42b188378aba 0x261e073831a912b 0x6be0c381af00f5) (w 0x1340258391068d 0x61c03d81af1313 0xaa44c084f4835f 0x2544ae89131176)) (q (w 0xbf417f846b12e6 0x1ec0c381af1312 0x156c45882b8830f 0x1e843cd885c835f) (w 0x1bb442e48bb830e 0x2576262897a9227 0xd7c42e82af114d 0x26120d6c1ad047e))) (q (q (w 0x6b44ae497b8ac6 0x244c073891d047e 0xee41a68833098a 0x6b611184c50722) (w 0x4e40f181ab02e5 0x12c026833e8357 0x6ac4c841e3812a 0x14c429681e3011a)) (q (w 0xe44235830f077a 0x88c0d682fd05fe 0x11ac1878990811b 0x14cc0d6808d069a) (w 0xc5c4738178811b 0x15742da8985019e 0xef429885b10ac6 0x1af421884c5069a))))) (q (q (q (q (w 0x1fdc39a88330f6a 0x6b41c882d9011a 0x61c45d84c50446 0x1a0c385408d80f6) (w 0x5ba0c3c4c5011a 0x12c00780490236 0xe441dc411b802e 0x11ac4b481ab869a)) (q (w 0x78e1b885b4835b 0xaec11f81b10dbe 0x131427d84290856 0xada0d6c1ad08d6) (w 0xd0a19fc4290856 0xe4404a8139069a 0xc3c4b4834d0236 0xbfc17e846b1316))) (q (q (w 0x20dc2d8411b835a 0x1c744b286df01ce 0x131434c870d0e26 0x1a0c235898b09ee) (w 0x46c27d840d098a 0x5041a1411b88d6 0x23408d81868283 0xd341de408d80f6)) (q (w 0x46e1c8846b12d2 0x16c40c3c55d0eb5 0x11ac27a840d130a 0x39c3a8874b0d42) (w 0x1d3442e84c50dc6 0x171c392811b0ea6 0x46e3a9874d10ba 0xdc40d6c4c50b69)))) (q (q (q (w 0x2343a4811b0e0a 0x1e9203dc95900f6 0x14ec2588443121a 0xaca046c4fd0a72) (w 0x21f208dc1b906b2 0x46c215c0cf047e 0x21f227bc0731292 0x2341f9827b08e6)) (q (w 0x110c3ce87a50926 0x13f429c853b0962 0xcdc19c87af0b86 0xdec18285a700f6) (w 0x135444d87a70e56 0x3bc306879c8a5b 0x158c2c189850a56 0x141c2d885510f52))) (q (q (w 0x1ebc2e185c10a02 0x1e7c3cc86ad0f4e 0x14b4395837b0b4e 0x23413e85d08a67) (w 0x14e4258879d0f4a 0x1ebc2da85c309fa 0x1ec29983370672 0xc142d3879f0f32)) (q (w 0x14b4395837b0296 0x14ac2c187a8811b 0x226c3d785b10b82 0xdec2d3808d03ca) (w 0x1a4c343408d8a5a 0x14b6202857d0ca6 0x32046c5c90119 0x14ce47c812b01de)))))))) (q (q (q (q (q (q (q (w 0x102a046c08d0efd 0x15bc20545d180f2 0x194e466840a8c1b 0x253a41bc899036d) (w 0x40c43e801f047e 0x1cc4a480cf01ee 0x6e444782b290bb 0x20da44cc5d1111f)) (q (w 0x226411f831d019e 0x1e843cd807b10ba 0x177a41bc3050d5e 0x252415b80f70206) (w 0x25d40dc45df80e6 0xaca2efc5df0ba2 0xd7c0d281851162 0x83c04a88bb8522))) (q (q (w 0x1e843cd88370432 0x18f433f48378d5e 0x243600685430bba 0x14fc29d84b10a31) (w 0x8fc15c841f1227 0x6ca4a7c7a110fa 0x253c3d381b389aa 0xd743d785c90816)) (q (w 0x1ec0de81b9019e 0x20dc3cd892d0f52 0x16c2496c7a10d5e 0xb341af8185035e) (w 0x2dc10784d5012a 0x20dc2e8892d1136 0x2343cd87a10d5e 0x92c135408d8efe)))) (q (q (q (w 0x1a3c2e9861f001a 0x8bc266850f0ce2 0x107c05d41af8592 0x61408c840b0066) (w 0xb3644781bd0372 0x1e9c41bc4d50b61 0xacc1668291106a 0x8fc329855b0ba2)) (q (w 0x1ec235830f10fa 0x39c35787a10f36 0x2614395492d8dd2 0x13542d8855d0ac6) (w 0x1ea43cf87990d5a 0x1e843cd860c929f 0x102c05c842e92b3 0x256415c8291012a))) (q (q (w 0x61408c80390076 0xc3c0de81b90306 0x257635787a10f36 0xae44b2c2910605) (w 0x39c43e823f12b2 0x2dc3cd87a10ba2 0x11ac49685d112ba 0x1ba43d0879b00f6)) (q (w 0xc6a046c77f011a 0x2576182892d86e2 0x1dfc04684b90e15 0x1ec30685de811b) (w 0x25a635787a10f36 0x1c2c341c4e30d05 0x263a4b4c96912eb 0x254148840b00f2))))) (q (q (q (q (w 0x226c10c820f09aa 0x25d435787a10f36 0x1a4430b496992d2 0x172e006824f0b96) (w 0x6e401c81850231 0x1cc08d8981837a 0x194c2e882cc9313 0xb342e88980859b)) (q (w 0xc3c341870b059b 0x1e843cd807b08d6 0x6c24c0c9690d5e 0x2b43d384d512fa) (w 0x1e841cd8095106a 0x1a0c385808d0d5e 0x26040eb89690dd2 0x8fc4bc865292fb))) (q (q (w 0x1c2c3d0879b0362 0x194e4b486e90d06 0x13543d388bb1069 0x1abc3d0879b0ca6) (w 0x25f4341870b1302 0x14ec4a787a68ca7 0x6f406785c309fa 0x168c2e480af0172)) (q (w 0x1ec1ce87af012a 0xdec04686af0f42 0xb464ba865305a2 0x194c2e881b30f51) (w 0x6ce3d7879b0f42 0x244c20f88b11201 0xd742e481b30f4e 0x6e40c1840b030a)))) (q (q (q (w 0x1abc03d879b0ba2 0x127c1a148358f42 0xd5c29d853f0a32 0xd5c1a040b98172) (w 0x2e224fc095059e 0x6cc3d3849f0b92 0x6e40c1830f106a 0x1ec35786530ba2)) (q (w 0x1e6c04682d10f42 0x57c1a340b992ea 0xe6c0afc2cf0682 0x1abc3d0820f012a) (w 0x194c05c80b7011a 0xb4605b88788367 0x127c0ea835705a9 0xc3c0d982d1016e))) (q (q (w 0x194c04686af0f42 0x2472046c9750172 0x1e0c45840b789aa 0x3dc039811b09ee) (w 0xcda05cc87b1292 0x2e4046411b860a 0x8fc45340b980f6 0x98c2b982d68367)) (q (w 0x127e19b85c105a3 0x13de04680b91349 0x1cc4a481670175 0x1954347867a82cf) (w 0x15d42d084050a86 0x12943e0858b08be 0x1f243ea872f0486 0x21f41e183cf0f6e)))))) (q (q (q (q (q (w 0x137c266830510ba 0x14bc20587830b62 0x5a40ad8443083e 0x23b44a48167019e) (w 0x10ac0de41678ab6 0x1752252c5d11132 0x21c24c85ed0256 0x21aa297c45107d6)) (q (w 0x162c2c9857505ea 0x117c29788748ba3 0xf0c25887b30f82 0x474254452f8f6e) (w 0x15cc16b82630676 0x14dc27e85190b7e 0xe242e884430a5e 0x60c04a82bd093e))) (q (q (w 0x90c44782af06be 0x156c43e823f0496 0xf3c1e183051186 0x14be25287d50f6e) (w 0x174c20285410019 0x17b431e868f0cb6 0x28c14445f38be6 0x194e2f9808705ea)) (q (w 0xaf424f83890ba2 0x16841578183012a 0xc5c23781bd036e 0x14bc06780ef01b6) (w 0x1f243ea872f0b66 0x230c25283c30f6e 0x137c266855b060a 0x12963c1860c855f)))) (q (q (q (w 0x59c25282af0b61 0xaea0b3c55b11da 0xabe03989490856 0x11bc2e886530b41) (w 0x10ae26684df0b5e 0x4742df82d10675 0x12c429b817109fa 0x25dc22e80690f82)) (q (w 0xf0c00a84090296 0xc1439787c90f6e 0x3414589a285a3 0x1a3c31e85d30c52) (w 0x118420286550cb6 0xb442f184750b36 0x10ac2d885630aba 0x1acc1e1814b0632))) (q (q (w 0x36c07780cf0f6e 0x127c1c482bd10fa 0xa4418287c90e5e 0x33c0db8183012a) (w 0x1f5415781b310fa 0xa640b385df0f06 0x7342e1416791da 0x16820d9c3890672)) (q (w 0x59c27b42af8796 0x1ec05c83bf0772 0x2e604681ab011a 0x11041bd883f066d) (w 0xc142d389a5087a 0xb4626f840482cf 0x1a3c2ee86550a66 0x150c33f867b0c7a))))) (q (q (q (q (w 0x170413285090aea 0x10c419b83390b86 0x16843fb87b50d7a 0x1cd422f83050b4e) (w 0x1641ea802e893f 0x21a017c0ef0496 0xcec228812b0be6 0x133426f82630ba2)) (q (w 0x156c15885b1047a 0x22c415a42b18b4e 0x7c149802f0562 0x6dc0368075030a) (w 0xe1c1dc8169037a 0x168439a849f06f6 0x1f643f7845f0366 0x14dc25888030fee))) (q (q (w 0x1ee421d843f02ce 0x169c3da86bd0862 0x6ac3c4402f860a 0x23403d80b9005e) (w 0x269c4c4887a805f 0x23403d846b061e 0x173c00640b9805e 0xf4448f883682cf)) (q (w 0x127e26a82b188fa 0x47c0d744a5847e 0xcdc19c85c30b82 0x20cc1dc837b122a) (w 0x129440181b306a6 0x169c18280e710fa 0x1af43da87890de6 0x23418780b90862)))) (q (q (q (w 0x9d416b40b9805e 0x29c2c841af8ae6 0x21c02d82f5125e 0xe2c31d86890bde) (w 0x6bc2e085bf039e 0xaf43ea85a30f92 0x1cc0c1809506ba 0x46439781bd036e)) (q (w 0x5435987b70dda 0xc3c1c882cd0036 0xbc046807b08d6 0xe2a0d7c0b9065a) (w 0x73c17a82bd916a 0x267a166c5bf0b1a 0x174c18e824b0486 0xb414242d78cf6))) (q (q (w 0x236c006826d00aa 0xb5c2cf8309060e 0xe2e07385d30c3e 0x2612168c4cd05a1) (w 0xb4423e85b1082e 0x15e41c5868f0caa 0xb321c5c0e70aea 0xb362e0858d05c2)) (q (w 0xc24183824b0ba9 0xc6c18f8655094b 0x25ec27bc5af05a2 0x14be1c582cd0aba) (w 0xe2c166855d09ed 0x200c2d187f71066 0x10c405c832d0e6a 0x1bcc07387b50d7a))))))) (q (q (q (q (q (q (w 0x2252017c02f035e 0x58c19b40b989aa 0x8e4162828a82c7 0x174c314800d04ca) (w 0x195432d868f0c7a 0x6be2cd8461080a 0xe2e01786830e45 0x16642d388d90e11)) (q (w 0x3445485fe89ef 0x174e4bf80868a67 0xa1409880a10c06 0xb422efc33b0506) (w 0xb5e2ba82d71076 0x16322f7c3050b82 0xb44043857505ea 0x18f4349865b0bd6))) (q (q (w 0x1c622e7c5dd0b9e 0x14dc19d84b10256 0x16fc2c684fd04f2 0x110c2e7800d05ae) (w 0x16bc2f783870ba2 0x1c3434c84cd09be 0x90c12583050e26 0xc6c43e871b112a)) (q (w 0x1c4c38686990172 0xb5e18281b30d06 0x10ac17082670505 0x36c0778305062e) (w 0x3441e82d08857 0xc642d982430aba 0x1c4c38686990856 0xb4606d80ef060a)))) (q (q (q (w 0x25dc2ef82651219 0xe1c2d084750bc6 0x158c2ae8163035e 0xb442da85b1062e) (w 0x1c0c16b80ef01b6 0x1c4c18281b30e3a 0x1a0c38486990e1a 0xe2c27b814b0532)) (q (w 0x2340d5802f00f6 0x117c093849682c7 0xce404b89948357 0x90c1bd887b066e) (w 0xd4c38183b90496 0x1b7c18280e710fa 0x1c2434c870d0e26 0x58c046830f0d06))) (q (q (w 0x1c72046c02f09ee 0x1c3434c832d0a5e 0x168c36f80e70e26 0x58c01787030e46) (w 0x1c52046c683011a 0xbe017808d0d06 0x1aa046c43f03b9 0xf3c1f4406b8092)) (q (w 0x6be21f851882c7 0x145a0d9c4410b01 0x13413b41dd887e 0x51e025814684ef) (w 0x5220a1c04b0285 0x12c0a241498096 0xb4621d845c828b 0xf82024c04900d1))))) (q (q (q (q (w 0x10c0984069879a 0x4ce02181328263 0x115216bc43308b1 0x11c1f2438b8866) (w 0xf9602383e687c3 0x192031c04100c5 0xf141ec40658082 0xf9e21b851087b3)) (q (w 0x144a1f4c4370a1d 0x10e42bf442b886e 0x116621c857c88ab 0x115a1ebc3c507ad) (w 0xf2c2a144578866 0x9ae022826a8797 0x9b2097c043025d 0x1042f0426d808a))) (q (q (w 0x13de21c852c88bb 0xe32287c043124d 0x1774006438d85e6 0x144e2eb800c8a23) (w 0x21a006c5db0019 0x17a404345178bda 0x21e2f880868a33 0xf2a202c6590809)) (q (w 0x19ec1e5452d8cf2 0xf2e33e83ca8a5f 0x186a2a1c6910cd9 0x1a4428c457d8d22) (w 0x15fe34985f68a33 0x19022c0c6930c61 0x1a4c33345cf8d26 0x59e34981668baf)))) (q (q (q (w 0x14b22edc6931125 0x1a3c324452d8d26 0x177e34785f88bbb 0x187a2f0c68f0c01) (w 0x1a3c29745e38d1e 0x144e34485128a5f 0x184a2f4c6750c99 0x19d400645eb8cea)) (q (w 0x21e33a8086801b 0x17f2202c6750809 0x18f430445ed8c7a 0x17c631e86148bdf) (w 0x18e22f9c63d0c45 0x18f428845f78c7a 0xf361e6801e8a23 0x7a204c409003d))) (q (q (w 0xf3c00f43c38786 0x17e6359801e879f 0x7a2fec7b7003d 0x1ecc00f46018f72) (w 0x18363a6801e8c13 0x7a309c72f003d 0x1c3c00f46158faa 0x187e3e0801e8c37)) (q (w 0x7a311c769003d 0x1e0c00f46298f36 0x18e63e6801e8c63 0x7a31ec6ed003d) (w 0x1f1400f46418fa2 0x7e3e4801e8c93 0x102a00dc01b0815 0x742054015802a)))))) (q (q (q (q (q (w 0x102e35b840a803b 0xf921f0c3c707c1 0x10d41f043e5878e 0xf9621a83e487c3) (w 0x58a300c6c10c01 0x1ad41e14163887a 0xf3e02783ce8787 0x17f201fc03f0bf1)) (q (w 0x1b0420545f98d7e 0x17f635d86088817 0x184a304c6a30c19 0x1b7430a460d8d3e) (w 0x185634d861a8c27 0x1ef230dc6c90c3d 0x1a9c311461f8d8a 0x18a635786288c47))) (q (q (w 0x18e2318c6ab0c61 0x1a5c31e46398daa 0x190636c86408c7b 0x7a324c6cd0c91) (w 0x16b40d5401f8da2 0xa4c00d86288357 0x19363d080150f42 0xa4414986010129)) (q (w 0x19561e684868ca7 0x5432cc01b0c3d 0xce232dc7eb0526 0x244404a4667860a) (w 0x19b617e82ff10f6 0x19d62d182730c25 0x10962148425090d 0x175233cc427090d)))) (q (q (q (w 0xada33dc3070612 0xd0a33ec359076a 0xd341dc890f0272 0x157443541398722) (w 0x32c0a4467f85c6 0x16ac19b414983b2 0x10d442883e48d13 0x99412082848d1f)) (q (w 0x99c16d82868d23 0xba42c946938a1e 0x1a6e1ea847c8d2f 0x18e234fc2650a1d) (w 0xfa2351c01d0036 0x99c34f46a78ce6 0x196600e86588d3f 0x1852355c0611189))) (q (q (w 0x210a359c01d0036 0x182235ac155047e 0x21aa35bc01b003a 0x3f419246bb8892) (w 0x43c07e86388d7f 0x1b2617988228d8b 0x7400d80150c51 0x6c00a86228da3)) (q (w 0x118c23b46d5803a 0x1ade00a86b68ddb 0x1c3e231811f0189 0x5640a9805b0a1d) (w 0x1d3603082888e5f 0x1da602d820102b1 0x1e0e280850710d5 0xf82351c0150d45))))) (q (q (q (q (w 0x15523cdc5170bba 0xf8c1f945558b52 0x15d42ed47b387a2 0x113c22287828f6f) (w 0x1ef6221853a8f73 0x11da3e0c0ef1081 0xeb23e2c0e109ae 0x1f3617987c98406)) (q (w 0x7400a801b0c61 0x4740aa47d18f12 0x98c1938345019e 0x1f561448287047e) (w 0x197236ac76f0da9 0xe1428b48338b9a 0x141c09948358706 0x10c02081549077))) (q (q (w 0x1ace00a86b2907b 0xd1a368c7a10da1 0x21761318851823a 0xf041de8399121d) (w 0x21e612388be8733 0x205232cc0150cb1 0x96c191488f8b52 0x225617983ae9127)) (q (w 0xece1a283b3068d 0x226623084c708ed 0x229e29485870b89 0xbcc454c203075d) (w 0x7400d860c9163 0x96419548b5802a 0x22d639a88b49177 0x1eda462c5790b81)))) (q (q (q (w 0x1ede2c9858d0892 0x16fa157c3c9055d 0xa1a486c439086e 0x2504106491184da) (w 0x70c0e285c29227 0x11e420a83d6923f 0x18fc0b3846308ee 0x4ca493c519120e)) (q (w 0x117c23185338a66 0x25a62818132929f 0x25d623084bb08ed 0x25de17881ff0759) (w 0xa0a4bdc66f07d1 0xf1423c497d85b2 0x9b4142497f8792 0x25d41f4498180aa))) (q (q (w 0x1d624c4c5c3130b 0x66c23b498b84b6 0x11dc20a84e8931b 0x19cc1f4845f10ea) (w 0x25d428c85d30cca 0x11dc20a847889d3 0x164422683d68ccb 0x1540168288931f)) (q (w 0xa1c16485909323 0x264e1708061089a 0x14a24cac41708f9 0x18da4cbc433086e) (w 0xbcc1d64999801a 0x268e02a8158933f 0x11f24d2c64507ad 0x16424d3c411081e))))))))) (q (q (q (q (q (q (q (q (w 0x5624d4c4330872 0xd2419249ab83fe 0x10c0208156935b 0x26c62638526935f) (w 0x17024d9c0610509 0x15dc47549b58586 0x26de0b385d5120e 0x26e607e810f0c79)) (q (w 0x26ee1418025050d 0x164c3db8453120d 0x98c11f82828f6f 0x26fe0fd852a937b) (w 0x20d24d5c05b1355 0xdec49949c18baa 0xc2412589c09387 0x72c0a949c1860e))) (q (q (w 0x271e1a48322938b 0x241a4e4c67b11d5 0x1d224e5c389070e 0x1d8a4e6c2e905e6) (w 0xb641df49cf8b4e 0x274e02d828893a3 0x7a4eac5a51145 0x1fdc00e80150036)) (q (w 0x16c0f9815893af 0x19663f5865893b3 0x19024edc0df0635 0x1ffc00e80150036) (w 0x23fe47f838a93bb 0xa224efc85d050d 0x15dc2c649e1847e 0x278e172875e8aef)))) (q (q (q (w 0x2796144822f050d 0x145a4efc9df02ad 0x185c12849e783fe 0x27ae03087e493d3) (w 0x27b619b869f0671 0x27be12082650505 0x1754334c0550cd1 0x95c30649f193de)) (q (w 0x1a843a5886a93e7 0x25fc43549f58ea2 0x118c06249f7907a 0x16bc470854a93f3) (w 0x10e42c548e18ab6 0x230c35449fb8866 0x27f64c883d69187 0x27fe1e483c508e9))) (q (q (w 0x1492500c14f0509 0x1c12501c433086e 0x96c12b860901fa 0xd244d6832304be) (w 0x281e0538592940b 0x1841c54a0985ea 0x28362b185b09417 0x43c3244a0f89be)) (q (w 0x139a508c71b01fa 0x50448746578cae 0x15d42e041418772 0x285611885a09427) (w 0x285e1708267050d 0xf4450cc06107ed 0x55a50dc54b0fb6 0xeba50ec1ef0246))))) (q (q (q (q (w 0x28861788a1f83fe 0x288e36587c310d5 0x289636d87d310d5 0x2382513c57b0b81) (w 0x118423a4a29819e 0x1014342856a9457 0x1a1631682fa8ad7 0xcaa516c2730681)) (q (w 0xb2c4354a2f84be 0xb7c1c183a89463 0x118c18685a09467 0x272c462886a946b) (w 0xccc1434a378bb6 0x28ee26a85b49473 0x28f634c870d10d5 0x114043862104d9))) (q (q (w 0xa0c1318340947f 0x15de17085769483 0xa244f4c94713d1 0x232c0e088de9487) (w 0x185c2be826c948b 0xb0c27b457d84a2 0x292601b8068948f 0x292e16482c30505)) (q (w 0x293608780fd0c3d 0x149a527c4dd0e2d 0x214a528c1c1039a 0x1fc4511485385fe) (w 0x19ec41a83a89447 0x125c0a6852694a7 0x117c2d485031256 0x155c2d04a5589aa)))) (q (q (q (w 0x114c100888a94af 0x296e179885e94b3 0x18c252ec0fd0651 0x182252fc709021e) (w 0x15942d94a6184be 0x299626685b494c7 0x11f444c83d310d5 0x16a428185be94cf)) (q (w 0x29ae086832894d3 0x29b6185830d02cd 0x4860928121108d 0x29be23284671081) (w 0x22b2538c34b0689 0xe5c1a0834304ea 0x3740ac48ad869a 0x108c2414a7380aa))) (q (q (w 0xfbc2c84a75890a 0xc141c0833894ef 0x29ee11d829694f3 0x29ea53ec02d11b5) (w 0x7c41d542d385a6 0x120a53fc37f14f7 0x1841fd4a818966 0x2a16179874c9507)) (q (w 0x1d32543c1f702a5 0x26641bb4a8985d2 0x2666226859086ef 0x27b2545c5110c89) (w 0x238a546c59f0b2e 0x167c24b4a8f81be 0x1aee22986ba9523 0x42c242803502e9)))))) (q (q (q (q (q (w 0xe0c17183ac806b 0x2a5622f84949527 0x170254bc2470511 0x11342944a998b0e) (w 0x2a7613983469537 0x4ba54fc3690751 0x39c4aa4aa1817e 0x2a8e0fb884c92ab)) (q (w 0x2a9618f84a50635 0x2a9e2bc857510d5 0x16ca554c67f0b65 0xe144354aab8aba) (w 0x34c18d4aad8706 0x241c28b81670cf6 0xc64071867a955f 0x13142414ab1863e))) (q (q (w 0x21aa55ac0cf1567 0xeba27fc50509fe 0x21aa282c2f1040a 0x29fc1be8ab7840a) (w 0xc6255cc3a9075e 0x23aa55dc33704f2 0x16d42d984190992 0x2afe26485b4957b)) (q (w 0x2aee1828abb0751 0x55a560ca6d0675 0x3940b34a399472 0x2b160aa8ac381aa) (w 0x149a563ca6d120d 0x2ad42da4ac989aa 0x7840a14ab58636 0x2b2e13d81548287)))) (q (q (q (w 0x2b361338265108d 0x19fa1f3c66f07cd 0x245233fc2f70ac6 0x15842d94acf860a) (w 0x28c04f852895a3 0x284051859295a7 0x87c108809495ab 0x44c277848695af)) (q (w 0x2b6e06b831a95b3 0xd8c49dc4d71275 0x132c280852495bb 0x6540cf852a8997) (w 0x2b8626885b495bf 0x12a20f1c4dd03c5 0x1492571c13d095e 0x2b2c19d4ae5889a))) (q (q (w 0x2b9e18283189597 0xc8a574c34f10e1 0x10b44684aeb84ae 0x74e0e988b2885b) (w 0x168c459c3810b85 0x2bb617983a891a3 0x1c543594aef86ca 0xdc41b187ac8d67)) (q (w 0x3b406f86f48e2b 0x2bce27188f895e3 0x2bd60b9803302ed 0xd120bbc04902ed) (w 0x15c0ac4af784e6 0x7640a24af981c6 0x2bee10188de828b 0x11ee1e483c508f5))))) (q (q (q (q (w 0x241c57ec5070b85 0xf3257fc5ab1396 0x2c0624184810202 0x16c4292858314d1) (w 0x512581c4d50a06 0x31c24341458196 0x7dc26e852a960b 0x12c0268344960f)) (q (w 0x2c2e2268b069613 0x1bfc37283650dd1 0x2c3e01d8068961b 0x6ea588c44f07f5) (w 0x113c2944b13830a 0x113c102852a962b 0x2c6609f84aa962f 0x58a58dc39b0681))) (q (q (w 0x2c240ef4163809e 0x44407f862283bf 0x2c7e1c88340963b 0x163a590c1110c71) (w 0xb422c7c0a7014a 0xd942da4b238836 0x6c3094b2589aa 0x122593c803003a)) (q (w 0x2ca60b981750166 0x2b1a595c127150d 0x2c9a563c05b00aa 0x184a593c803002a) (w 0x6f40db8075030a 0x1a8e3fd86a2965b 0x26e235bc7530d6d 0x44c52649b9820a)))) (q (q (q (w 0x19d633a88ec949b 0x1c3a347c0470d1d 0x2c2416a470f861a 0x28f63898a3c85ab) (w 0x253a512c8011449 0xf24537494f8086 0x1e0e21b878294df 0x4824b7c43712dd)) (q (w 0xf2454641218086 0x2b360228acc951b 0x13fa417c5ad105d 0x10cc35d44ff886e) (w 0x2a9e21c8aa68d77 0x2b1a3dcc4370f71 0xd8c47d4ac78082 0x26de21c89b6965f))) (q (q (w 0x299a274c43709d1 0x27ec2e8447b88f6 0x27ee4868a368ba3 0x2aa2493c97f124d) (w 0x24341664a3785ee 0x1c3e06a870e859b 0x27ea4a7c3c9129d 0xd3c19249fb8b56)) (q (w 0x29e62d58a7894cf 0x822554ca7513b9 0x90c2ea49419282 0x4141924b318496) (w 0x2cd603081569667 0x2ac259bc4d90b71 0x180c0994b3986ca 0x12cc5804b3b8ba6))))))) (q (q (q (q (q (q (w 0xa441594017802e 0x1f4627987d0967b 0x55a59fc0610f09 0x2d0e1008b4180b6) (w 0x2d162e182cb0b7d 0x21525a3c2570651 0xe4c1af4b4984b6 0xc945758a5e9697)) (q (w 0x14425a6c18b0d7e 0x18741364b4f817a 0x160c2924b5182ce 0x1e0a5a9c5010b7e) (w 0x15e429585250402 0xb843c14b558b06 0x3543764b5785ea 0x2d6e074867a96b3))) (q (q (w 0x6dc0dd80ad00f9 0x21de02f887696bb 0x725afc56f0039 0x221c3724b6180f2) (w 0x2d8e1d682030752 0x2d9639d82f31035 0x233e12a856f119d 0x2d9e3bb82f30e4d)) (q (w 0xae25b4c2f31049 0x14da5b5c25516be 0x13cc2174b6d89de 0x2dc61b285b296df) (w 0x2daa5b9c3650efd 0x1bf25b0c29316c2 0x36c0b34b7581ce 0x254c2e14b7793fe)))) (q (q (q (w 0x2a740ad834092a7 0x1ec3d1415b84e6 0x26de26689b696f3 0xcd619e85990669) (w 0x206a19ec1e50759 0x2dee4048777164a 0x1aca0afc15f03a5 0x89c10d87f309ba)) (q (w 0x47c19d4b7d880e 0x138c3594b7f861a 0x1acc111853a9703 0xb7417589069707) (w 0xdec2aa4b858bb6 0xc141c08688970f 0x2e2608683268d13 0xcea5c5c2eb10d5))) (q (q (w 0x6143004b8d817e 0x138c5c187f2971f 0x10ec21f8407106e 0x9643004b83898a) (w 0x44c4d64b9184a6 0x2e5603087d89727 0x2e5e21e84410a9d 0x2e6621e8441107d)) (q (w 0x94c12c8b8f06bd 0x151c2434b8f8552 0x2e76102884e9737 0x2cca5cfc2e51151) (w 0x2c643f74ba18696 0x2e9602c82889747 0x7f43798ba10d65 0x194a5d3c4070406))))) (q (q (q (q (w 0x2ea615a82bb00ea 0x2eae12e82550c01 0xc7a5d6c0e711c9 0xd2c1924baf81be) (w 0x2ece123831e9763 0x22fa5dac34b064d 0xdcc2da44a5894a 0x9da5dcc4dd176f)) (q (w 0x414195423b8476 0x2eee281886484ef 0x6f25dec2031535 0x2efe30080750206) (w 0xc6a5e0c1690645 0x6544c64bc381b6 0x2d6e5ad831e931b 0x228a5e2c10d1761))) (q (q (w 0x86c1dc48a38a06 0x2f2612b8600978f 0xc60da80310091 0x23d2024c34f1209) (w 0x22c3298bcb821e 0x296a5e6c6c10122 0x138c2d84bcf86d6 0x2b1a5e9c7ff17a3)) (q (w 0xcd41428389070e 0x1e240938b990676 0xca44d687ef047e 0x32c06487a10956) (w 0x10fc3598189179e 0x1ed421e84310122 0x1fdc20388030b46 0xa0a5eac7fb0ffe)))) (q (q (q (w 0x1d4c1748bd79732 0x2e463fb823f1722 0xb6417482b30ea5 0x15d44194bd98fee) (w 0x16342c984cd0716 0x1ed421885b1106e 0x20ce3ff87f7141e 0x156c2b282b90ea5)) (q (w 0xa1c030805b1066 0x180411e826317b2 0xca43f5810f0352 0x2f540c28b9110aa) (w 0x1ffc3fb835d1006 0x2e5414341a98de6 0xd4a419cb9704c6 0x18041dc823d04e6))) (q (q (w 0x1acc0c281a500ea 0x1e842ad85b306e2 0xb641798bd9056a 0xd6c0d4876f1066) (w 0x1bcc3fb840706ba 0xdbc5314bd58ffe 0x1ffc5ea875317b3 0x2f560d4876f0fee)) (q (w 0x1ffc5edc36f0b65 0x1acc1b88bae97bb 0x101c11f8bab030a 0x2f543fb85650ea6) (w 0x6a43b787ff0de6 0x1acc0c28baa975f 0x2f543a985b306e2 0x6a43b78baf17ba)))))) (q (q (q (q (q (w 0x2f5a0d4c7ff080e 0x6a40828329047e 0x2ebe3fb87a105e6 0xee41958b8f0601) (w 0xd6c5d7821b069e 0x6a408280930116 0x2ebe2d18802971f 0x40c0bc85310379)) (q (w 0xa1c300805100ea 0xc041a0826304e6 0xef41dc85c705b2 0x24c045821b069a) (w 0x2ea2180c1850352 0x156c2b287531756 0x22c3d0830316e2 0x1fdc36080930122))) (q (q (w 0xe4418045318ffe 0x2e3c3b781850a62 0x1ec43187ea8603 0x1fec03a8103037a) (w 0x2ea610d83a10ffe 0x1fbc4e5812b02cd 0x1f64255805f17ab 0x26ec1438337023a)) (q (w 0x18041168b990676 0x10fc2ad8bab1752 0x1ed435e843d0862 0x1fec5d781850352) (w 0x1dbc1808789060a 0x12ac5ea4601971e 0xa1c19b811d0146 0x8b45cc833b1376)))) (q (q (q (w 0x1af421e8431087e 0x2efc3fd8baf0f6a 0x18042d88593098a 0x1e2418287f7030a) (w 0x86c5c7876f0602 0x2db2300c7ff0352 0xbc2e387eb0966 0x10fc30082d9077e)) (q (w 0x1fec3ff86c10876 0x86c1d08b8f0ede 0x2f72300c8030352 0x2db63ff87f70aca) (w 0x1dbc5b686010ea5 0x1dbc0c28531171e 0x20fc08d4531971e 0xc043c4853106f6))) (q (q (w 0x10f42208b8f0ede 0x1faa180c7fb175e 0x137427187f31502 0xdc43ff85b5098a) (w 0x101c35981a90ffe 0x14c604881890192 0xa9c1d781990b71 0x8fc3d0856506e6)) (q (w 0xca45748753139a 0x324298876f11ea 0x24418086b30312 0x101c0d487f70ffe) (w 0x1e242d28ba28313 0x66621e843f0b4e 0x21ac59882c70505 0x1ed435e843111d6))))) (q (q (q (q (w 0x158c27285b88353 0xc062d987fe854f 0x81426481a90edd 0x14ec3c487f3174e) (w 0x200c2e484c51156 0x2f421d843f0b6a 0xe8418085631556 0xea41d781c303ca)) (q (w 0x14c63ff87f705e6 0x125c33d84bb11d5 0x4d43f786f301c6 0x1e240668b19023a) (w 0xc7c2cf8305019e 0x10f4218843f0632 0x158c55587b50d7a 0x1fdc0cc85b50602))) (q (q (w 0x18060c487fb0ffe 0x1fac11180ff036d 0x2b8426687f30d66 0x10c420388eb157a) (w 0x1ffc55581890f6a 0x1802540c4c50fee 0x2f43da86bd1662 0x14c43d085b51502)) (q (w 0x1ffc3fb83010ac6 0x3f45c087ea8a63 0x14c43b788f50202 0xc042b287530b6a) (w 0xc063ff87f7080e 0x3f43f58bd30d65 0x51a298c4070202 0x5c06689ad095a)))) (q (q (q (w 0x1fcc3f587a11602 0x24426e84e306d6 0x6400881890d82 0x1ffc2d78531098a) (w 0x1acc47a8b5c802f 0x13142d78531002e 0x1ffc0088189080e 0x1e8200bc76f0602)) (q (w 0xda41af81b50762 0xc943a9829700fa 0x24c045840711ea 0x6400881890ffe) (w 0x1d4a03ec76f0602 0x1f4359837311ea 0x1dbc18087ff080e 0x11f412d88d480fb))) (q (q (w 0x1fac2ad85650ea6 0x1f406781010a62 0x1ffc3fb876f002e 0x2cc423088ea802f) (w 0x16c40d884770aba 0x1ffc3da86bd0862 0xaac1af407d8fee 0x88c01781b9076a)) (q (w 0x16bc26a8b830fe6 0x1fac03d8a0f00fa 0x33c07b80ff0de6 0x1fec3fb80bd0d82) (w 0xdbc3a983710d66 0x5c0c483650f42 0x51e3ff84070602 0x33408e8b9502ad)))))))) (q (q (q (q (q (q (q (w 0x6dc0f28b7d0de6 0xdc43598189098a 0xc0400b83650f42 0xa5e0a384070ffe) (w 0x88c3f988ef0fb1 0x6a21d8c7f703ca 0x17042df81cf16ae 0x1fcc5a18b5316aa)) (q (w 0x1bcc1d881b709de 0x66405e87b50d7a 0x15742b183710d66 0x1e8440182970b62) (w 0x4743fb87fb06ca 0xc0400b8189019a 0x6a60a384070ffe 0x1e241828b990675))) (q (q (w 0x33408e81a9026a 0x5c3fd81990312 0x39c03e4199828e 0x6dc10d86f300fb) (w 0x158c0cc87eb00f6 0x1fdc05e82970b62 0x1e841b886b30ff6 0xc0400b818906ca)) (q (w 0x5e0a384070ffe 0x5c4e3825f1791 0x2e8441986f2828f 0xdac1b286b30ede) (w 0x1fdc17987ff080e 0x1fcc2648ab68333 0xe140f284c50a76 0xea41d78a330b6a)))) (q (q (q (w 0x17242d985630aba 0x10c421d843f1006 0xe843ff87b50d7a 0x6643fb81a985e6) (w 0x6640a387a08333 0x283c5ac807c828f 0x44437987eb09aa 0x194c3ff87f70206)) (q (w 0x51c3b78b6d0ea6 0x1e841c8818906be 0x22c04880170332 0x218a03ec7f30d82) (w 0x13144b985b10ab6 0x1d43ff807d0376 0xe440c4835f0ca6 0x1b040458091002e))) (q (q (w 0x51c3b78b6d0ea6 0x1faa03ec1990f42 0x6d40dc811100f6 0xa5e0c487ff0ff6) (w 0xa5c1118bab00f9 0x2db43a9865300ea 0x22c1af81470ede 0x5c0c486c10122)) (q (w 0x1f60cc87a10722 0x2eac2a583df0ca5 0x156c27187eb06be 0x2db42d985b50ea6) (w 0x1acc0a3876f06e2 0x6643d0839100fa 0x1b04048808b080e 0x1f600b81890ffe))))) (q (q (q (q (w 0xdec1af823b0a9d 0x24c2208b990236 0x1fec2d38189087a 0x1682045c07d0f12) (w 0x49c3f741478796 0xd3c08e86f30956 0xdec5cc8323066a 0x62421e843f06be)) (q (w 0x22c3b7807d0f12 0x66411d8b968333 0x1dbc5c8807d0126 0x16ca045c0170116) (w 0x8ee2b2819986d2 0x1fdc04587a10ffe 0xc064558802852f 0x1fdc04581a90f41))) (q (q (w 0x2f341cf835e8353 0x101c0d4836b0d66 0x5c0c487ff0122 0x24c04587a100fa) (w 0xc0200bc2970ea6 0xbcc00b876f06ca 0x1f43c4808b0f42 0x16e200bc7f70ffe)) (q (w 0x158c59b407d8ac6 0x24611788468117 0x144200bc0170e69 0x193a049c0d301c6) (w 0xdb442241898a22 0xa5e22989be8353 0x814180c2f7075d 0x1c8427989dc873f)))) (q (q (q (w 0x208a1dac80d0763 0x14a2203c2f30b46 0xeb2218c5270822 0x208c3f18bbd0b76) (w 0x101e20382030b46 0x255221dc5a31051 0x120a21ec43b06ca 0xd942cc831b019e)) (q (w 0x101c40e84ad0876 0x6b42d485a3102a 0x202a203c43b06ca 0x101e2d18407087a) (w 0x18e401c835d0565 0x13c40de81b90192 0x1a8c03c8b610446 0x24ac40e443b802e))) (q (q (w 0x168c07385970876 0x39c2cb892a8877 0x18e4007890e887b 0x6f40dc80c90306) (w 0x1e45b0822309e2 0x10f440e443f802e 0x1d74351843b087e 0x25541b8836f0e3e)) (q (w 0x20a42d184070f56 0x1a2203c5a31016 0xaec01bc037085a 0x7dc0ac443b8a96) (w 0x10fe12388bc887b 0x3fc31c88cf0eba 0x18421e871f0222 0x12b43f180cf103a)))))) (q (q (q (q (q (w 0xf6c2cc8481090e 0x11061b889da887b 0x1a8c21e84f30e3e 0x101c40a85991052) (w 0x120a203c5a30b52 0x1cfa21ec4810076 0x20b2203c5a3080e 0xd943854531926e)) (q (w 0x12222ddc7150e42 0x1d22300c11107ba 0x194e44187ad06de 0xacc19f80390379) (w 0x23425342b380f2 0x1d841b7882c811b 0x1af65b98794867f 0x2520c4c18907c9))) (q (q (w 0x5c43d4095802e 0xb5600b82d48d83 0x4e21cbc017072d 0x5c00e4139802e) (w 0x19b600b866c803b 0x6a379c017121d 0x5c00a401b802e 0xe6600b8398802b)) (q (w 0x22b20a0c0170281 0x5c56b4735802e 0x74e00b81d28ea7 0x2daa3b7c01716c1) (w 0x5c5af4789802e 0x5e00b815e8f43 0x57e29584bb0855 0x2ad20a1c1430945)))) (q (q (q (w 0xb0455747b58b32 0x1fae0e581568fb3 0xb7c12181cb155d 0xebc18c8a210756) (w 0x1840ab8af90a62 0x166441082030fce 0x1ebc40087d30db6 0x14c43da47ef880e)) (q (w 0x169440c84ad105a 0x1fbe20387ef1056 0x203c07385310635 0x101c2cc87430fde) (w 0x1fce11f854a8fdf 0x77a3fbc3650635 0x13cc30041df84e6 0x1fee203882a8c03))) (q (q (w 0x1da446f81ef0d1d 0x131420b85b08fff 0x33c071848707b2 0xf4432385cf0ffe) (w 0x264c35583fb07ca 0x209c03085a5089a 0x101c416880f0fce 0x1fee3fd84071042)) (q (w 0x102c00d801d0799 0x14921edc3df07b6 0x54130440b88ae 0x1ffe203882c84c3) (w 0x2082401c2471511 0x39c20385971256 0x19222cbc7fb0ffe 0x1fee00d8015003a))))) (q (q (q (q (w 0x5400d801d0c35 0x211e2cc892c9067 0x3fc465867510a1 0x21a43f3843d019e) (w 0x206425688ed09de 0x166422046758b4a 0x1c8c1c886748883 0x101c41588ed0882)) (q (w 0xe441db81408883 0x1c8c19f8223005e 0x203c07388d90636 0x1b741d085990882) (w 0x20ac2d2881911da 0xb6448b4141880e 0x232c08e83bf068e 0x88c1c887e700c2))) (q (q (w 0x203c07388470e46 0x20ac47681410882 0x1ffc2cb87ef080e 0x8aa0a0c4070e86) (w 0x6dc0dd81d5015a 0x1e8c1b2880c815b 0x101e07f8b208457 0x18a2220c8870dd1)) (q (w 0x1ed4405459781ee 0x20741b285b509aa 0x12bc51d880a8ceb 0x20540a086fd0cea) (w 0xd94415881d0b52 0xc6233ac7ab1052 0x1ed23f7c3650b32 0x106c2a547b586ca)))) (q (q (q (w 0x2d42d982d10ab6 0x14fc27886a28fff 0xc6c06781710ffe 0x202c46c871f043a) (w 0x12c409e85990f6a 0x50437e85a9102a 0x17243f7823f06ca 0x1eac33a88291056)) (q (w 0x1ed62a88a468ceb 0x1ffe1d489c30501 0x19d441585ab0f25 0x211e17989988ceb) (w 0x23aa428c06702f1 0x1a2a431caab141e 0xb8c1d4487b801a 0x6c31e488786fa))) (q (q (w 0x23562b786a2915b 0x218e2da84cd10c5 0x252487c13d1111 0x243a496c225042a) (w 0x1e4c40a890f869a 0x19d441585ab0b52 0x152a33ac1410dfa 0x18e249bc3df04ba)) (q (w 0xf6c2424955945a 0x19461ef865092e7 0x4f4571854d068d 0x218e59888629327) (w 0x264c407831b01b6 0x1664298882d0fde 0x1ebc40087d30db6 0x50438085a51032))))))) (q (q (q (q (q (q (w 0x166633a88ed0b46 0x1fbe2988a3b1059 0x19d42d185990e85 0x1ebc2988aec8b33) (w 0x168c3a186750b46 0x209c2cc837b0cea 0x22222ccc6750b46 0x23b409e8599069a)) (q (w 0x50438085a51032 0x5c20a0c6750b46 0x166608180670432 0x21aa33ac4c50a4d) (w 0x7c451848ed873e 0x2bb41cf88471556 0x744564993912a 0xd41e748ad802a))) (q (q (w 0xd609e84af15c6 0x12841fc805102dd 0x223c41544a187c6 0x77e00c81de911f) (w 0x3324dfc4f30da9 0xea2046c13f011a 0xb524e1c36105ca 0x86416a49db82d6)) (q (w 0xd1a516c16b0433 0xc62518c2750736 0x2c944144a81847e 0x2b8e09a889695af) (w 0xd8c0fe86c9075d 0x3dc081861e8d93 0x3dc08186409633 0x8660b082189643)))) (q (q (q (w 0x2541ad82750681 0x16fa59bc1831612 0x1c0a5abcb4509ee 0x2d7e39c87371776) (w 0x574324827314e1 0x18e25b0c0f90212 0xc945b5c0f90212 0x2240ed803096db)) (q (w 0x19c51d86408063 0x76e1ce8ae3012a 0x19c31183650c81 0xc404a8ae303b6) (w 0xd0c0b7827504e6 0x4f45848219068a 0x149a018c46b096a 0xd943a0406783e2))) (q (q (w 0x26f41a341db8e4e 0x6d4211835b007a 0x27745b48075037a 0x4f432983650c82) (w 0x76c2358ae3096a 0x8fc131897c8433 0xd7401e83470566 0x6f40da842306b6)) (q (w 0x1b541b480770e8a 0x76c10c86230ef6 0x11ac57184b5027a 0xb6452983188433) (w 0x107401e80bb047e 0x1c40de84f50846 0x6d2010c021012e 0x2540c189dd00ee))))) (q (q (q (q (w 0x1ff436c86410042 0x28ec3bd87cf0dae 0x12d409e8a310432 0x1d12010c46b15c6) (w 0x1c6441877b06d2 0x28ec1d489e30e81 0x1dbc54e837b00e2 0x11ac25a813d0042)) (q (w 0x86018816b02da 0x2bdc3118b251641 0x840b480f70206 0x8623584b5027a) (w 0x1df2018c1dd0955 0x2c62010c0210fde 0x2b94412416d820e 0x5844ed4219898a))) (q (q (w 0x1d410c8949037a 0x1f9440b86410a06 0x12bc0838ae30ede 0x586115807106ca) (w 0x6f410cc0750c3d 0x220e3b78b1915c6 0x2b44479851f16ad 0x13644c988830eaa)) (q (w 0x16d451684c50992 0x1b0c3ed880d027a 0x220e25a87e90f76 0x13642a8899316ad) (w 0x140c534897d8992 0x1d443ab85b516e2 0x1d7c3a786a10e96 0x13cc2da89dc937b)))) (q (q (q (w 0x2e1c1a349db898a 0x12c007804d0c36 0xf341ee80148097 0x2b8c3b7804b090e) (w 0x4079404b820e 0x189431385df010e 0x24340de806d051a 0xc240f281f1040a)) (q (w 0x212c1d7831f060e 0x12c4de82e5048e 0x220c257810713b6 0x62c0a581611466) (w 0x6ec0b58b3682c3 0x184c03a8949165a 0x5ae0838ae30ede 0x7c410282c7116d))) (q (q (w 0x91c47983a90506 0x6b40b5876105ca 0x2004407882d0a62 0x58619681610db6) (w 0x15440b5c56516ad 0x132426c85030e4a 0x2dc439c804b14d2 0x76c25789db0b6a)) (q (w 0x1d0c39687370e82 0x12a0b0c02102c2 0xa3603883a50cea 0x1544435839f16ad) (w 0x16d42d984c909b2 0x29a45a28385051a 0x12bc3b985030aaa 0x1db43be877b0ee2)))))) (q (q (q (w 0x840b086a50ece 0x7f444a88268043 0xb7c1d6416186c6 0xc62312c517106a) (w 0x28ec390467596b6 0x13da4decadd1107 0x132426c85511326 0x16d45b8871914d2)) (q (w 0x1a643898721095e 0x264e38b87110e1a 0x78c0fe88951049 0x264e519899313b7) (w 0x1d044f1c9390e05 0x22da4c9c9bd1326 0xeac0e78b1705be 0x7f442684dd11f6))) (w 0x1d0c3f38723105a 0x16ec4c986db1002 0x11f7 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14942159955973048942596),(10,1671301),(11,57430728737251518628176006),(13,1671315),(14,1671331),(15,89070240825456),(16,37222785640285926937157004884880138305),(23,3570132465858263811203232050970677),(24,1008924527319826582),(26,64987621946024666032447634),(27,116561454334093),(31,89070240825351),(36,117110941851801),(37,4462660015522233818045090823659617),(49,9740205143287027277828),(50,9740205152083120300036),(51,436900847075991583),(52,116561924366468),(53,10201669764),(56,98967589756989),(61,8154023897059201384501),(62,563012082002927676),(67,14942214005766452543494),(69,563012082338471996),(70,8265114240751173271699),(72,12961311711839042777250506621497425924),(73,123615100264523036400721926),(74,95668115996806),(86,554663635604186041877978603668),(91,4612122914324044087316),(92,20771479586610583325899817770574577670),(141,531458844581601318),(144,1764762774112797123438590556241924),(151,10256632915856673923090),(152,10256777031044749778962),(153,10256777044239291965458),(156,7121267466302190198918),(160,974901),(161,65289927250954462520598674),(162,117658147291287),(163,14905500694592967032866),(164,117659959255191),(173,855784545454334101),(175,866596112242180292797012377630),(176,4649016391476346953757),(177,1753287),(179,14499438098204019703812),(181,21104030026472792352218305484087115821),(182,729669461565677652),(187,65288783381669163635441796),(195,774687862700204076),(196,25994524856629262324645892),(204,68726725025837),(212,247727119583649812),(213,423386199433338905),(214,14832083004),(215,14967029918),(216,414377898519330841),(217,1958062),(233,797232802361991302),(237,98960409075752),(238,15034212510),(239,963871487609299096),(241,68725986730013),(268,64079451742694310860136532),(277,954868679756455989),(285,68727060570157),(304,918833291574157474),(309,1324083581899038754),(310,1324087980348203042),(315,828761848245624985),(326,2386469687229134941783218977809365008548094013),(331,508960090381066257),(339,563012080996155421),(343,7919394866),(344,6051095059462642901012),(345,61963942288379895728021637),(350,193137991266166129909121024006),(358,2576158207669246667819615145762822),(360,14027423888),(361,11544125607),(362,828762947555868816),(363,12396716473473078755344),(384,508942496047562769),(410,34088551759894),(414,88515048620080),(415,94566456205365),(443,20604372732174799811001404503074324484),(453,12396644407632368042000),(454,311995044932295771764765736966),(459,869299743725060230),(460,77378373727311667429376134),(463,508960088569380881),(472,121510330073116),(473,1157531219388579990),(474,121504357056540),(481,89070240825411),(485,222108463161378),(486,887298196832829572),(487,109412279795844),(491,1459208065542299652),(492,1459212463857246212),(493,1745093),(496,21878079559),(498,21878194247),(499,14462814860124271362078),(500,12913153249393756520478),(514,14942340130748496445506),(515,959355791609077880),(516,923326993851793540),(517,831929559901816493596364832784),(530,130306423758996),(533,12913288357382577635358),(534,13758660749),(536,53332622811168),(541,1062966072104558756),(542,120960776315013),(543,562979093835259945),(544,864774695432921112),(554,1648386740300103726),(555,12396716465226405969936),(556,1648379043718709294),(558,193140408490553001469529890820),(573,144295842330118957532808900163662967341062),(591,738659064875753492),(592,4401815258360153843821749660680265),(594,8052327082405881544602838689325062),(604,562996686356914205),(613,572010485097562141),(628,20604981281222445425494349635869868038),(635,33854018603825024037568558),(639,2150175607069896720337866078683142),(642,436884902009708561),(647,1582191373794443236556237485244420),(648,15089733908562725355524),(649,14794586003383372529668),(651,14610172612439680614406),(652,14351918195407746891782),(662,216061149208610),(663,218260172464162),(664,105561572483125),(665,1744450650320982405170890815881220),(673,3187039),(682,69825498636350),(693,277331515939624790701357154348),(699,508966138701799465),(702,133713241975774694476219695108),(703,3219733),(704,3219773),(711,508967238280421393),(715,58034416793731346417614912),(716,7969700589106730508421),(733,105563585749045),(741,163421384845592134983488684036),(742,14352044320389790793794),(743,3219781),(744,172882219932000291958871435740503964106758),(745,14794640053176776130566),(746,14647012050793696116740),(747,3219805),(748,14794766178158820032578),(749,14499618272979467206722),(750,3252551),(751,3252501),(752,3252503),(753,3252519),(754,3252489),(756,3318087),(757,3318049),(758,3350805),(759,3350811),(760,3350817),(761,3350823),(762,1703885825068828578298268649308164),(763,3350845),(764,89070240825423),(766,89070240825416),(768,972894631258988677),(772,774708206148550700),(774,89070240825384),(777,89070240825470),(778,729668911339962396),(780,3219749),(781,963859390498111574),(783,954852191243370580),(785,810737003167514676),(786,8032148663392491718352965956927494),(788,864780198695960640),(792,819744202422255670),(796,89070240825464),(798,729666712316706840),(800,89070240825468),(801,50583374045252),(804,1008895386771816544),(805,2679063),(806,918839888711082048),(808,118761551241349),(809,105564659490869),(810,66498779121444518171295876),(811,2150173130585465956269840052797468),(812,14228750420),(813,954875282799812692),(818,46734747738132),(819,531458844581601302),(820,216197523877076997),(822,7121240444705097097350),(826,119988322837214792366923782),(828,990909029768396941),(829,14647012061241271173124),(830,77682191642742458437296268),(831,20771479616322655426023469252228661254),(833,68725181423645),(834,122105640140007374858846224),(836,571992890495377446),(839,387348603703902224),(840,247722721268752392),(841,106179065725941981353646033718396168765444),(843,508966136889843753),(845,414377899861377029),(847,1582191373794258791633498526580740),(849,1671288),(851,14757827656764711682078),(853,4169401049959085973529),(857,13691486236),(858,815171875197075464),(859,13691617324),(861,2292174757820739162940200003551238),(862,864791188107345973),(863,101167217746067),(864,106115691053190),(866,815240603533222008),(868,4427655462591832334365),(872,13691781184),(874,13691682868),(886,50583239294995),(889,869292046472691846),(903,382836206641291283),(906,105557210341405),(919,12961311734124079252163651856108781572),(922,869295343665283206),(934,328789163828871193),(937,869290396399935622),(948,436871705521192977),(951,11611168925),(961,2576128492272046993798200480104454),(964,95119165644940),(973,23576710133412747406344198),(976,15906218147),(985,109414628065353),(986,33854018617335822919680049),(987,172882219932017626141809767078320173989894),(988,2576128492272047016320048250077190),(990,9445746397716004733009),(992,144294679113628446740587288344055836196870),(994,436895898602283033),(996,436884902143983641),(998,4169401045560502591513),(1000,995412627852337206),(1002,55617340025781843317170184),(1004,869818907756448972893133702926872613063016452),(1013,283744370790965256),(1015,864760404197941301),(1017,15839297573),(1019,562985691106394132),(1021,15034056800),(1023,453131391495031701158045712392),(1025,4169292952571235082265),(1047,423386197889835030),(1048,391858252256043033),(1049,14362968150),(1050,119688341966159519812812806),(1051,68726725288021),(1052,11252865191024542220294),(1053,688333048816540436867087261714),(1054,1677885447),(1055,15973531687),(1056,2150158270771006118228631549427716),(1057,12148047893),(1058,32989040254996),(1059,4169459609948582846505),(1060,436884902144081945),(1061,270245118056177705),(1062,563003286043754525),(1063,15089787958356128956422),(1064,65288783381669163501232261),(1065,8707732492637753811089),(1066,117110136406173),(1067,68725181480989),(1068,990910679572750483),(1069,15905824828),(1070,104465885880343),(1071,292766964349378585),(1072,572010485164728352),(1073,170159960530107648574402446992560439312390),(1074,436900846606229533),(1075,117110337872019),(1076,1013428677709635732),(1077,2150158270771006118235229424582662),(1078,833265447134036008),(1079,954858789118541908),(1080,101167217713299),(1081,436895897662758932),(1082,47834460618772),(1083,436889300727308305),(1084,3136216737648344375321),(1085,13540207406371123019780),(1086,30240126828564),(1087,101167217877155),(1088,99517413482644),(1089,702614873888489500),(1090,1062946280693858467),(1091,508942496047751215),(1092,106115221610646),(1093,563003285440167968),(1094,68174083514423),(1095,14362280055),(1096,1008900880973963325),(1097,12349513901),(1098,508942496047636512),(1099,86321730322579),(1100,53332421550100),(1101,725165861937872960),(1102,69825297104947),(1103,382843355748802580),(1104,40136872591377),(1105,4686004472810408943638),(1106,35738288791561),(1107,38387564173825979718180896),(1108,436884902009765913),(1109,571992890830938160),(1110,13691453464),(1111,120960776315085),(1112,4169401045560368373785),(1113,572022030170857527),(1114,1671208),(1115,311984466277931287501548421126),(1116,106115020128409),(1117,828761848849531013),(1118,562979093835259940),(1119,382838957232390169),(1120,855777398158975122),(1121,100063477383175),(1122,572022031445901359),(1123,15973269575),(1124,292183169190877664491053064261),(1125,328785314464317460),(1126,8707786537483153735837),(1127,117111747092643),(1128,572023679438299191),(1129,382835108740366361),(1130,15906218104),(1131,15838257189),(1132,562996686222671901),(1133,382851052867067929),(1134,8117490725474308169876),(1135,328785314934104084),(1136,6051095066059242709012),(1137,3578997135614385790996),(1138,436884899660742676),(1139,75319768064036),(1140,292768064666312729),(1141,14610298737421724516418),(1142,1260136399559269744303328316889984885783248902),(1143,508960090381426720),(1144,3579051196402905620505),(1145,292766964148150304),(1146,12148121748),(1147,99517413433497),(1148,50583374045204),(1149,537324011245269796577650065461),(1150,968358592548864147),(1151,1947311891813782304172406491709446),(1152,8707786535833684967581),(1153,117110337872029),(1154,117110337872025),(1155,14462598659850004201478),(1156,508942496047669280),(1157,436899746758762521),(1158,8523792463),(1159,118210453495961),(1160,88858040206233278605443080),(1161,1947304459941199242945950717706246),(1162,391847256133091353),(1163,91812442480648),(1164,118210788769887),(1165,414377898989232148),(1166,414377898519330836),(1167,69826907480095),(1168,738659064540209172),(1169,508960089106317320),(1170,4169401049958951755801),(1171,14124629661441085538430061719322673156),(1172,562980193548214308),(1173,563003285440184340),(1174,869290396399902854),(1175,382835107532316680),(1176,531454996156563478),(1177,104465886789671),(1178,15053020595190753755202),(1179,129756667682949),(1180,68725986787357),(1181,436895897126084637),(1182,247711724743057416),(1183,391843405828882440),(1184,1947304454500553425822304321011718),(1185,508967238280536103),(1186,3252549),(1187,14351864145614343290884),(1188,8117346601489669456017),(1189,531478088451285062),(1190,990879889489035411),(1191,25692736069540179337207812),(1192,118761685434463),(1193,7969961783589318672407),(1194,7010591510956178702456),(1195,617019539980599332),(1196,130305014210624),(1197,508966138030923824),(1198,562980193548083220),(1199,531472590490353686),(1200,68726791970856),(1201,563012082002788397),(1202,864788446845427856),(1203,270246217769132073),(1204,688333048816540419273290604562),(1205,680108421227929685),(1206,999917878961709203),(1207,2576128491667288936085706539925510),(1208,117659958976631),(1209,14497259668),(1210,52232909922324),(1211,292768063391211537),(1212,15905824860),(1213,14462679751585358856222),(1214,778601281644473132885963570713027123339689184151864680454),(1215,5704802324),(1216,727925065295653521294035722245),(1217,7969714099905612644361),(1218,105784551419031454325391380),(1219,382838957232504857),(1220,7099157833714916975821376574439444),(1221,1008905833407053868),(1222,382851052397142045),(1223,802219301670051118574847000580),(1224,310774765319299077),(1226,490942942623146004),(1227,6510207008),(1228,508967237542551600),(1229,1582186419313723367543556622385158),(1230,531478637804142611),(1231,508942496181854240),(1232,13288915055),(1233,184665178586120197),(1234,1837510434241421316),(1235,46734680629268),(1236,7583948848),(1237,292756517445337105),(1238,106115154485396),(1239,2147688455),(1240,436900847009046560),(1241,328785315336847385),(1242,572022028023242799),(1243,11419241684852220941214465093333099373848063688708),(1244,815240603533221912),(1245,26391030841349),(1247,995412627718119476),(1248,172876403707595627457809703618777637322758),(1249,292768064196681769),(1250,283744370790965268),(1251,106115154485412),(1252,2150158270771006118239079124484100),(1253,118479416146543790589607942),(1254,864785694038827049),(1255,819754096349077556),(1256,1153027620230922289),(1257,216195324518277137),(1258,544987237797502998),(1259,1671280),(1260,184663529318678545),(1261,3578961117264338034717),(1262,1671292),(1263,57430728156221187744276488),(1264,90712930852872),(1265,702630267856584744),(1266,26391030816776),(1267,980472087565787576298069237766),(1268,163423802844805316831514509316),(1269,68172472590345),(1270,19607695129203419520865495694713159684),(1271,247724370804678691),(1272,8052280037359399938320097612021766),(1273,815242252062326824),(1274,425883413369146834369548369936),(1275,17614096571487847502423012084151386128),(1276,3136171686807120019475),(1277,21103786607841244084750157574232473606),(1278,97925795618181276546441241),(1279,6174711875),(1280,1512804170622910521365),(1281,6510313551),(1282,869295345543512092),(1283,508966134742261777),(1284,508966134272499729),(1285,831924723608161131886698168329),(1286,68727060791373),(1287,68727060734029),(1288,8264956585624875040796),(1289,572022031446270014),(1290,531469839362203683),(1291,508936997617082376),(1292,328801260268757017),(1293,71334445515386897232633881),(1294,436879402505281544),(1295,292766964349345809),(1296,292766963879583761),(1297,554629177676250378731163729936),(1298,38085074432970196420640784),(1299,572022031043248175),(1300,6051203161248003432509),(1301,50583642480708),(1303,101167217672325),(1304,12282355862),(1305,571992890830872617),(1306,531478637804183571),(1307,170159960631519699615196763131395841441798),(1308,19042611016973841802141704),(1309,68725986992188),(1310,386269332112014665571836854288),(1311,23576045938032255156076560),(1312,7010591510949601288228),(1313,10967185769380489306516867143272808452),(1314,328785314866995220),(1315,33854018603825024037568561),(1316,116561924366477),(1317,61026049794084),(1318,815240603533221972),(1319,7822122117520706740308),(1320,53332488216599),(1322,4686035998007800537113),(1323,531485786106380338),(1324,4612194978517299175441),(1325,4169256927622238281753),(1326,99516809453715),(1327,55012803243485373355442204),(1328,6678496064539347533868),(1329,68727060529197),(1330,68725584339004),(1331,106115020038292),(1332,69826371133527),(1333,117110136406169),(1334,14499438109751106387972),(1335,262469585527588075253608267780),(1336,824258248752439446),(1337,184665178854596613),(1338,118761551667348),(1339,4169459596754308956169),(1340,571992890495377430),(1341,436884902144081951),(1342,3136315816839609524229),(1343,436884902009823263),(1344,90713736257586),(1345,360328106927792153),(1346,4169292959168036372505),(1347,436865108451442708),(1348,4169292948172920094745),(1349,11990680904179520684036),(1350,205521622862499596563317391364),(1351,3578997142212260896793),(1352,531476438915112982),(1353,572019279445483552),(1354,531476438915391558),(1355,238717171549937672),(1356,4686004481606099124273),(1357,508960090515644448),(1358,104465886896278),(1359,562985691710357549),(1360,10256632915856673923093),(1361,563003286043729945),(1362,119988322837214792702394374),(1363,2576145827663652890332513010057222),(1364,118761551200380),(1365,68727060914236),(1366,21103644591356310488466182758950109190),(1367,106179065827373837923690248959914928029700),(1368,119988322837214792366891014),(1369,118761551200349),(1370,7969952775286659915826),(1371,144295842289536806560234485344763241545734),(1372,144295842289536806560234485352461299482630),(1373,35665710034617308832768041),(1374,119688268305301607734067260),(1375,68725987041340),(1376,973056536625205464232729034756),(1377,118780098020886115820675078),(1378,973046562987099060803037364230),(1379,1582191373794627758048966672064521),(1380,563003286044188704),(1381,292170473846228521325665894420),(1382,1582191373794258791636246970105860),(1383,391847256133115929),(1384,68726657876013),(1385,53332622319625),(1386,62129654865929),(1387,540485287303192629),(1388,1013427027301539997),(1389,270245118056046611),(1390,436895897461628957),(1391,436893148413927445),(1392,68725584134173),(1393,824245053740449939),(1394,508960090515800137),(1395,32989040255012),(1396,106115020038291),(1397,12349513891),(1398,508942496182009897),(1399,4612194960923569856553),(1400,954846687443263509),(1401,562997787881611284),(1402,7969822190145161576581),(1403,101167352012950),(1404,328791912003870725),(1405,3578997148809330630676),(1406,572022030372159519),(1407,970583377773530561307455127558),(1408,66498890031610684440100996),(1409,4686036006804564664405),(1410,990909029164441747),(1411,563003285104205849),(1413,4612194978516493901849),(1414,864790094702682136),(1415,116561924366485),(1416,436889300592893960),(1417,990878239617605772),(1418,436900845800652817),(1419,436899746289295377),(1420,7822149156714415562836),(1421,101167352111270),(1422,7859123712404174839860),(1423,106115221610662),(1424,729669461565677692),(1425,14027366544),(1426,563003285440045109),(1427,1671294),(1428,7969822186296669536388),(1429,3579060193705750372372),(1430,66497303381925219215245438),(1431,436884901540003869),(1432,119988322805682997972582406),(1433,101167217746073),(1434,328785314934104086),(1436,982962172559717876276528357382),(1437,1744480360882367976155257424183302),(1438,792729753295814796),(1439,819684821747048457),(1440,184665178586136593),(1441,436871705521209361),(1442,69826907979823),(1443,12148039828),(1444,117110136479901),(1445,106114617524378),(1446,828762399142289462),(1447,15090098717725802151940),(1448,163424407381511107640194809860),(1449,38387748713332559537995867),(1450,172882219992894570350111999319061985173510),(1451,314472437422713327139559145538),(1452,50583239335955),(1454,66498447125092136012382340),(1455,64685353471501281064919080),(1456,67707852609605471608938592),(1457,6641512467009475428400),(1458,123151745294385),(1459,98960409002033),(1461,815240603264786552),(1462,828761848111374456),(1463,71334482607099957166186636),(1464,68726725025845),(1466,684613119762669589),(1467,973048679308345234545711300612),(1468,66800973817955370804969525),(1469,8265096207107317694529),(1471,531454995149824019),(1474,17614096554156082120668578286408024070),(1476,959367887847719065),(1477,144294678971646624732516993322805295824902),(1478,4353679326865300561939),(1481,959372835784401053),(1485,120960574595220),(1486,1012664271464551554390421651462),(1487,3578961117263801163801),(1488,100617461932185),(1490,328789163828871173),(1494,3579051192005664382998),(1496,100617461899412),(1497,270245117720600596),(1498,824258248618221716),(1499,68725651120157),(1500,68725986664477),(1504,977380635948818581),(1505,382838957232504851),(1506,117110270763161),(1507,7121298997547969519769),(1509,99517413433477),(1511,4612194960922160373785),(1512,68726725189661),(1516,68727060471853),(1517,68726724927533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373421,get4 s2373421 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373421 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13744c9c36b0b69 0x23ec3bd8707137b 0x1b1a010c32d0042 0x23ee021804712be) (w 0x2a523cdc4350f35 0x30c18d4a2d8a06 0x29ea061caa1025e 0x192c0614a53870a)) (q (w 0x140c51689d507c2 0x13da325ca3b102e 0x132426c855111da 0x28cc2da8b710b7e) (w 0x1b0c39b880d0a06 0x192c40287e90f76 0xd9440f464b94a6 0xf942f4862091db))) (q (q (w 0xc243e045e984da 0x212c568831f060e 0x235c1fd47c1848e 0xbc402f80a70512) (w 0x2dc448f855b1282 0x1f7c36587f1103e 0x235e0c588211466 0x52c46b8b65075d)) (q (w 0xc2456d48d78e76 0x19d6598867494f7 0x2a860f481f90a2d 0xebc1d582f11069) (w 0x29ec33a8adb9542 0x23b451988d70e36 0x1fc43e186cb0e76 0x8601087751042)))) (q (q (q (w 0xb1c2318b310505 0x154c2e085a10582 0xf4c33d89350af6 0x14841fc83f300b2) (w 0x1eb441b8b450a02 0x17c42ee85d307ca 0x122c103860f0c22 0x247c3cc86ad0f3e)) (q (w 0x1e743d7846b096a 0x17a414342078f4e 0x29402f887713ca 0x1e7424582070102) (w 0x11ac3d3832d096a 0x23bc3d442078296 0x62c10387ad09aa 0x1cac3b287a70f3a))) (q (q (w 0x13543d642078042 0x131457287a88af7 0x1e9428186530096 0xa1a2f4c7a70f5e) (w 0x29402f85f1907e 0x1e7425785e8907f 0x13ac20184588bd3 0x1e8a335c66b0d1a)) (q (w 0x843b282070bd2 0x81e01087650b76 0x1e9c1038a3b0f59 0x15cc2df45e98042) (w 0x2d144cd483f907e 0x1ab43cf883f123e 0x90c2fa483f8a06 0x119c18d83190496))))) (q (q (q (q (w 0x2d142e948d78b3e 0x1552476c0c30c06 0x235c24b88ed0396 0x140c41f8529089e) (w 0x12bc0b187a50f3a 0x52c0c585e90f46 0x1ab43cc879f065a 0x1e9c3d7872b0eca)) (q (w 0x2c52103c2070042 0x78c3d645e983f6 0x81c476c70b107f 0x8601087650f4e) (w 0x82103c1030c45 0x97c3144b099742 0x4241e78030962b 0xd0c1ce8bb101f2))) (q (q (w 0x1c5a018c34b027a 0xe761d581fd1106 0xc2441c36b10ad 0xc609e834b15ee) (w 0xe720aec15d1761 0x18543208b3786d6 0x2d6e07c8109021a 0xd0c1bd8af71762)) (q (w 0x2da658480210696 0x228e40b88a31019 0x228c2da8a3b149d 0x2dce28189d4949f) (w 0x293c1b587170e32 0x5745b448a39146 0x2d845d8415d8042 0x18a20aec15d0042)))) (q (q (q (w 0xaf2527c0f90212 0x21345a281eb03f6 0xc43d285030aaa 0x1e7c010832d0f5a) (w 0x1ebc584870b0d5a 0x2c52010c15d0f4e 0x178441a403184ae 0x10c023849a82bb)) (q (w 0x2c5604f89409613 0x23cc51983850512 0xd8417289c3048e 0x2da65b9875696c3) (w 0x23ca5b9c20f0369 0x125255bcad1156e 0xf1c1e487bf0a06 0x2e06569828896fb))) (q (q (w 0x30e55e85e10185 0x2e0e2e183a50a4d 0x2e1e38b81e31019 0xea41d582f11281) (w 0x2e46053899a971f 0x2d142938525123e 0x28ec26a8b82972b 0x147e28f83aa972f)) (q (w 0x2e6612f82570c91 0x2e8e293898d1729 0x135c23b80cf0649 0x2e9e1a58ba10e46) (w 0x2c840818b250c45 0x1c1c59287209753 0x1dcc59288169757 0x40c07b8648975f)))))) (q (q (q (q (q (w 0x2e5e2818b969777 0xeaa5dec36111e5 0x14044d84bbf86c6 0x2f2617885169363) (w 0x2f363af80711765 0x2f4e3bd80711475 0x2ef43ff81e51305 0x1d5a3ffc2e5048e)) (q (w 0x2a429449838096 0x2f5e1b388f297ab 0xb525eec503092d 0x5d4059c1730166) (w 0xd845d942d5827a 0x205c49c871897bf 0x2f8e53a86a297c3 0x19d256dca3315b5))) (q (q (w 0xd8c56d867594f6 0xd6c00b82b694f7 0x1e40dd81bd06ba 0x16d42ad84c50ff6) (w 0x5e366836516e2 0xd6e2648419156d 0x166404a818316e5 0x2b6e32086cd80ea)) (q (w 0x1c41b2876f0db2 0x1dbc56d4b739462 0x1b6651886d90ebe 0x21bc03a820f0379) (w 0x1d543b789490c3e 0x2c942da84c50906 0x28c45b987ff0db2 0x83e010813d011a)))) (q (q (q (w 0x132420c8ab71305 0x16d45298a33098a 0x205c402836516e2 0x1fb436387bf175e) (w 0x3c366420f841e 0x28c4038876f0c46 0x16d45598770801f 0x2343bd800f1476)) (q (w 0x841078773027a 0x2361b087fe801f 0x1c5c107cab30b69 0x1c1c5d585bb0e42) (w 0x125a007c021001e 0x30e46b85510186 0x1b365b885bf14a6 0x2c945b880c30b7d))) (q (q (w 0x140c584875f0ea2 0x2a42061c48b16fa 0x30c046884b023a 0xcb40a5807114a6) (w 0x225c5b9408d8a06 0x2c9444b86d88187 0x25f42da47bf8532 0x1fa44068b710b7e)) (q (w 0x52c061864b0f7e 0x2df42818b09065a 0x6b436c40c38916 0x30c571804b16e6) (w 0x8aa061c2990916 0x125c46b8555051a 0x234061811d13aa 0x122c5be85031612))))) (q (q (q (q (w 0xd6c2da408d8296 0x1db403887450b66 0x26fc02540c38ef6 0x2d143b883850186) (w 0x2343bd8b970aaa 0x2df42818b090042 0x1c82046c00f0916 0x1c4c5d585bb0d9a)) (q (w 0x2c245be808d0e0e 0x52c007848b0a06 0xd8c4ed400f865a 0x2344de877a811b) (w 0x1d52007c00f011b 0xdac5f040c3956e 0x3a0d6c18b102e 0x2acc39b400f9762))) (q (q (w 0x1d040ed8b250b6a 0x2ec400787270042 0x2ea43b78bcc801f 0xa3607b80cf164a) (w 0x294c20c84c90185 0x16cc2da876f1466 0x1fa44068b190456 0x30e14686c30f76)) (q (w 0x1dc4311876f17a5 0x30e08180f70186 0x2340618bab0e2d 0xdec28f85c28187) (w 0x18541b285b502b6 0x42c07d87210e0e 0x3c04680c3020e 0x12a457b83ce811b)))) (q (q (q (w 0xdec5ad415b827a 0x228c08e834315ee 0x414084810d02b6 0x84046834b01f2) (w 0x41c4f1408d801e 0x1d040ed8b250e6e 0xa36046800f0e4e 0x424086815b16bd)) (q (w 0xa341a580f9020a 0x3e010800f011a 0x3c3bc8ad71015 0x840838be2811b) (w 0xa36364877882b7 0x1c7a1adc3631271 0x1cfc046815b051a 0x2bdc5b5408d801e))) (q (q (w 0x56e1a5813d05aa 0x202c5d088650e3d 0x2f140ad88150a06 0x3e010800f011a) (w 0x140c3d2813d094d 0x78c26a8b9509fa 0x1e7c010814b0f5a 0x23600787650d5a)) (q (w 0x1e8a0adcad3050d 0x252046c00f011a 0x2a740df83cf0b32 0x2d1443b837b057a) (w 0x129c3ce84fd0b86 0x4f42548a3107c6 0x1abc356879f065a 0x16ca146c10715c6))))))) (q (q (q (q (q (q (w 0x1d243298ad102d6 0x136402587ad0f32 0x140c5ca84c50992 0x62c3d6828d0f4a) (w 0x1ab43cf80210296 0x1cac3b2808d11da 0x4241e7404b801e 0xb542548af701f2)) (q (w 0x28ea046c34b027a 0x117c3d684d51746 0x140c356879f0296 0x5ac48287a282d7) (w 0x12c1a5808d0f4a 0x1d62007c021001e 0x2eec00b404b96c2 0x1c6c3e087590ede))) (q (q (w 0x16d442b84cd09be 0xd9436587c30fe2 0x41c00b804a82d7 0x1fc40a58a7b0e36) (w 0x201c39d86cb0f86 0x1cec3ba881f02d6 0x1c6a00bc00f0f4e 0x201c40f8ba11106)) (q (w 0x1e9c00b834b120a 0x40c314400f801e 0x1f9459287da802f 0x3e409a81748097) (w 0x3c3f7882082d7 0x206422f8ba682eb 0x840ba877d011a 0x1d820bac00f1042)))) (q (q (q (w 0x203a146c76f17be 0x20b20bac00f02ea 0x5d40838531041e 0x2082010c021001e) (w 0x84391416182c2 0x3c3a187af02c2 0x5d45e2800f0efa 0x1d1c1b48794801f)) (q (w 0x18c2010c38111ea 0xc41944161912e 0x5d612f86308063 0x1e5216ac25f13e5) (w 0x20a22ccc78b1476 0x582325c75d06d2 0xca40b0c25f04ae 0xf3a364c16502d2))) (q (q (w 0x234427e84ab112e 0x205a255c16502d2 0x95c255875706d2 0x5a447a832904be) (w 0x1d5451d875e8957 0x5a447a83a905ca 0xd4400786c90956 0x192c1d446c9801e)) (q (w 0x1b2447a875d05ca 0x192e007835102d2 0x192c1c080210b31 0x192e007835102d2) (w 0x192c364c48b0969 0x12ac51d87408c97 0x1cdc007872906a2 0x12ae364864b0e7e))))) (q (q (q (q (w 0x5a4325c8970061 0x2945ea46c982ca 0xd4425586c88db3 0x23d444844ab801e) (w 0x1e9c1c08b650752 0x1c4e05389408d93 0x19223dfc2e5153d 0x1b241a847c1912e)) (q (w 0x12ac007878f02d2 0x1b2659287948957 0x17ec07847ed8ec6 0x12844d047ff8a26) (w 0x267c226884703ca 0x46c13180c3104a 0x2a9a025cb250096 0x141c3bb84a1941e))) (q (q (w 0x170c2e08b170a02 0x1d9c3b5877b09aa 0x12ac025886f8d4a 0x12e00787ed096a) (w 0x9f41d685210b85 0x294434783f707e6 0xd9455d4521962e 0x1dc41158aba9147)) (q (w 0x12e007804b0f16 0x14ac1f188771335 0x15442b987b90a9e 0x20dc2e185c114a2) (w 0x62c3ce87ad09aa 0x1e8c35687990f3e 0x46c13382630cce 0x52c025877f0eca)))) (q (q (q (w 0x4dc44b404b801e 0x12ac599804a826f 0xe04364878a8097 0x2ccc3b146c9801e) (w 0x3c02583810d92 0xa440e9404b8956 0xae415d81bd0376 0x4dc314825d00ea)) (q (w 0x165a0e9c76f0d5e 0x1dbc0e985978206 0x28ec41b86530ab6 0x1e8c25a87ad00f6) (w 0x2e4429246af8f56 0x2ccc3b246c98a4e 0x12e255804b0d5e 0x1abe08180f70c19))) (q (q (w 0x4dc3b782590c19 0xda408287250656 0x1d045928a3b0e4e 0x12c3958737096a) (w 0x2ccc3ba404b8956 0xe04255881f1146 0x1e9c007878f0e76 0xf6c243404b8096)) (q (w 0x140c35e86cc8957 0x1e1c3c687630f2a 0x12d60a586a90f02 0x12bc40b88a30ee5) (w 0x140c46846cd8702 0x1ee61c085548f0f 0x12bc23584b50d9a 0x5d612b8174896b)))))) (q (q (q (q (q (w 0x240c42a816502c1 0x23d43ab4161820e 0x41c25788170f7e 0x5841c085550702) (w 0x1ce20b0c18b096a 0x12d6394873f0f0e 0x12c257800f02c2 0x1b3622685d082c3)) (q (w 0x18fc18d802b07b1 0x17c2e685af07f6 0x113455385750d9a 0x1e643cf846b0f52) (w 0x132426c879d0d5a 0xe245a285bf060a 0x140c0c586ad172a 0x1eb42aa814b0f3e))) (q (q (w 0x240c0b2864a8d9b 0x1cac3d286cd0eca 0x12bc00781610efe 0x1f020b0c04b020e) (w 0x41c535876f04b2 0x1d643ba832502ca 0xe0440f87bf1146 0x5843c7873b0f4e)) (q (w 0x12e007804b020e 0x58647a825b1781 0x1c4458b84a10e39 0x170c2e085010a0e) (w 0x1c841c0864b89aa 0x1c2434c870d0e2e 0x267c1b588248d9b 0x16621cec1fd073a)))) (q (q (q (w 0xe741c0879506d6 0xe76025800f0d9a 0x1c922ccc1f11739 0x1c9c1d5836702c2) (w 0x1cdc394838115ba 0x3c1ce870303fa 0x118c598439d8096 0x1b36076891d08ee)) (q (w 0x78c3a481610ec9 0xe7438587ad1772 0xd9c1d441618096 0x220c40f439d85ca) (w 0x12c38d88070f83 0x1c620b0c1610f4e 0x1e5246bc7090f72 0x7f43c68503109a))) (q (q (w 0xe042aa81ac91db 0x58425788d711da 0x1d220d6c00f0096 0x1eb45dc88d791ea) (w 0x1c2c41f8765021a 0x6b60b0804b035a 0x291a41fc8b30f1d 0xea420c855105e6)) (q (w 0xdac2d985c10b6a 0xe0441f8509103e 0x1cec3d3871b1022 0x12bc0d687c30f1e) (w 0x12e007804b02c2 0x4da0b0c7ed0f15 0x3c0b0413781ee 0x4dc0ba832882c3))))) (q (q (q (q (w 0x584007878d020a 0x1e520b0c00f0e12 0x3c3c58161172e 0x5d64cf882482c3) (w 0x474061817303ca 0x21bc1c08b2514f2 0x228c40640c38702 0xd441c080c30ee2)) (q (w 0x30e0b0800f0096 0x1cdc3938b250e81 0x96419440c38186 0x19043df8608835b) (w 0x23d4194825704be 0xd461c08105026e 0x18e23f6c0c302c2 0xca4408c25704be))) (q (q (w 0x21be0828137107f 0xda4476c8f50e49 0x1cdc3a08a3b1293 0x1fb606181050fda) (w 0x140c40b87bf0ead 0x5841c088f51166 0x12d43f680c3020a 0x1c82061c00f0fda)) (q (w 0x1a6438687170c96 0x30e0b083810186 0x3c3c588830f29 0x135c4c9817482c3) (w 0x20320bac38103fa 0xe040c58175166e 0x22120b0c0c302c2 0x18b417c417584a6)))) (q (q (q (w 0x18b605480871532 0x14ac1b38507136a 0x135c1d683ab10ca 0x1a7439487370702) (w 0x30c0fe81610e66 0x41401840c3801e 0x1dbc00b41618eca 0x28ec03d865303a6)) (q (w 0x5843d688370ab6 0x13f428187a512da 0x1eac3d185c3002f 0x5c36441618e16) (w 0x1ab43cf814b0af6 0xe2438587ab0f46 0x1dfc0258161070e 0x127a00bc0c3001e))) (q (q (w 0x1d24018825b019e 0x78c5dc87650063 0x140c3d2896d0f5a 0x5863d185c309fa) (w 0x104c2a884610ad5 0x2ee42df8ba30b06 0x14943d68a3b106e 0x1ab43cc84d70f3e)) (q (w 0x6820e9c14b0f46 0x7ec0bf852b013a 0x11dc302851708c6 0x7ee26b80ed0d9a) (w 0x25b43d68bb90061 0x140c3d281fb0eca 0xe1c0e984fd0a02 0x1e8c00b81610712)))))))) (q (q (q (q (q (q (q (w 0x1e64356877f0e56 0x12c00780c30f3e 0xc61c088a2802f 0x1852061c0710b69) (w 0x42445d416184a6 0x15ee06d86ec83a7 0x83a302caa70b81 0x1e541ad8709020e)) (q (w 0x99c290435b8d7a 0xe043f28a790d12 0x121426283d11146 0x2aea290c3810906) (w 0xe0429081070b76 0x2112290c48b06b6 0x147c468464b819e 0x83a28fc3810b6a))) (q (q (w 0x1ca40ed87410c96 0xc3c00b804b0a42 0xd9428f4521801e 0x192c3c388168c97) (w 0x192c01888288c97 0x3c29084b506b6 0x1c221adc0170096 0x120c107836b0fa2)) (q (w 0x12d63ca8763021a 0x30c09b876f0c45 0x41c3288483098a 0x1c12061c7070ef6) (w 0x147c1b4852191ea 0x30c08683510e42 0x1f9447788248187 0x1dec0868483098a)))) (q (q (q (w 0x12d406181fd137a 0x26f4437871e8187 0x3c06188290ef2 0x30e00b835b0096) (w 0x1c9c0868949041d 0x5c02580c30e82 0x112c42740c386b6 0x1aec22c84f70d1a)) (q (w 0x1554010820e86a3 0x1e543c68763021a 0x83e3c387728043 0x23d43ab83690a3d) (w 0x83c3dc810d102e 0xdac1d540218042 0x1e4c3dc8814841f 0x3c1ad80c30042))) (q (q (w 0x1b42010c0170096 0x41c061c48309e6 0xd6e01080170096 0x13e2225c5470909) (w 0x43424184850846 0x1c2c3d681e30eca 0x13e623284c2896b 0x5c025835b0969)) (q (w 0x254c33340178042 0x12e2818ae48043 0x4143df88f50eb1 0x1dd41c088830e36) (w 0x1cec403881f0062 0x5c3d3800f0f1e 0x12d61b0884a86b7 0x3c3c78031103d))))) (q (q (q (q (w 0xc600b87a70e76 0x250445289e114d5 0xeb40e2857906d6 0xbcc2e185c11156) (w 0xe0436587f10296 0x206a28fc73b1036 0x147c40f464b8aca 0x1e9c1ad80310eea)) (q (w 0x5e00780170f1e 0xc621c84370b89 0x8141d680a90a55 0x14ac161862c86b7) (w 0x141c033451f875a 0x1716117826a80cf 0x2f22316c3691475 0x242328c3af0cea))) (q (q (w 0xeac08d80a5057e 0x17c56640918752 0x1a360848a2e8d13 0x1c8a364caeb0c26) (w 0x28ec3be836b11ee 0x203c3f7862d0ec2 0x5c3d78821105a 0x16842a985b28ddb)) (q (w 0x92c51285f50182 0x29fc573837d0486 0x1b6c18d85051146 0x136426e83050fa6) (w 0x11ac410814b0992 0x2fc04847878b6a 0x1d0a048c0290cce 0x1e5c41685310f0e)))) (q (q (q (w 0x1bb400b87af001e 0x12142118b268f0f 0x61406681651602 0x29ac3b782590c26) (w 0xda419287230ec2 0x59608686dd06d6 0x1bb43c3877d0b6a 0x1b7600b87af105a)) (q (w 0x1ee656882e51571 0x1d0c3dc88f50ec1 0x43440087d30db6 0x1b7426c84c902ca) (w 0x1e5c37687870efa 0x20843d7882d001e 0x2e1455c400f802e 0x90c4a7416594fe))) (q (q (w 0xdec1d18a408dbb 0x1e1e2808b828ddb 0xf143dd88db0dd5 0x14042e143c98792) (w 0x2d6459881b08f73 0x14a4516883a8fa3 0x18fc1eb83f107da 0x9c0b389470bfe)) (q (w 0x167c183830911b6 0x1fbe33d83188fdb 0x261c5d683810fd9 0x20ee101892f1092) (w 0x1b642ff896902ad 0x38c41a81670142 0xc7c55883070612 0x21961c082030632)))))) (q (q (q (q (q (w 0x21be0508025155d 0x1702442c4bb0b85 0xc245e1451f8a3e 0xc7426987ec9167) (w 0x564472887d0362 0x76a3f6c0e70406 0x5641878b6304fe 0x249a45dc0e70406)) (q (w 0x39c02d80610486 0xe0c0ed88d1804a 0x1fb418788bb070a 0xd943e786d70ffa) (w 0x207c10180e702b2 0x1fb6007844106ca 0x246a45dcb250dfd 0x1f3c36b883b09a6))) (q (q (w 0x20ee45d8b2501ce 0x93c2e08a211069 0x23ac30b8ad10aa2 0x2dc4016867b128e) (w 0x133426f831f11b6 0x16d42cf83070612 0x1b2c40f80e70636 0x20ec37c87f10f86)) (q (w 0x196a30bc00f0fda 0x8fc3aa82b5119a 0x2dc4432855b053a 0x2e1c16c8a531092) (w 0x8ac4068203075e 0x201c36187bb0fd2 0x8ae00786170dea 0xeb43028507114d)))) (q (q (q (w 0x134c224852a8c2f 0xbe641c82f88fd3 0xf1c0048a2d0265 0xc6c26689c88013) (w 0x10c41eb47ed8b6a 0x1c099850310ea 0x13345114839924e 0x219656981569077)) (q (w 0x1e72453cad11715 0xd44295820108f6 0x170428385790aea 0x1ab43cc879f0b86) (w 0x2b2223dc0e71132 0x102a45dc5070386 0x102e42787830cc6 0x1ba43d680e7016d))) (q (q (w 0x11ea05bc00f0f4e 0x11ee3d687a909aa 0x21ac4a282c1131d 0x296445d88eb005a) (w 0x158c5aa8b5308fa 0x1e643cf88370aba 0x1eb407384d50d5a 0x1e9c3d180b708f6)) (q (w 0x1ea4115800f0dd2 0x154427b40b78456 0xeb417b86168457 0x54c011845c85ef) (w 0x20d42f0813302ae 0x2d64477850308a6 0x80c54985270a56 0xfea23dc3850702))))) (q (q (q (q (w 0x13de0308afb08e6 0x19742ed8a270a31 0xbe230bc4570cbe 0x16041bc465f936a) (w 0xeac2e082c3120e 0x19c1ad83ad0062 0xfc430b48bb8406 0x38443989a702b2)) (q (w 0x22ec033852b06b6 0x80c4d8803113fe 0x185c22482f68c2f 0x80c4d889ff0a56) (w 0xbe403084568c2f 0x11ea45dc84f0cc6 0x8e223dc203112a 0xa2c23a859f0b36))) (q (q (w 0x22ec13e83ff081e 0xebc561847b05f2 0x4cc1bc88e502ae 0x241c2f086350c4e) (w 0xe0441a85d3010e 0x2d644ff8383070a 0x149c281852b132e 0x16042ff427d8406)) (q (w 0x55c1d7813306f2 0xe0413e80a30152 0x140c2958b59070a 0x57213ec2030a4e) (w 0x54c0ac81330146 0x14ac281827d01c2 0x80c5ac89970a4e 0x16820aec3850702)))) (q (q (q (w 0x21ac56185570466 0x16fc0ab82850012 0x131c269851d1176 0x262378997120e) (w 0x27b2119c0551071 0x43c306427d94da 0x1c0c392876f01fa 0x11ee087801e8517)) (q (w 0x11ea28ec0310cbd 0x97c194447b81fa 0x17043da8b628c4f 0x197e2958413133e) (w 0x197c1c086ed0ec5 0x1e1c3b3872706ae 0x147a32fc6e50406 0x197c41b451f80ce))) (q (q (w 0x197e3bd84d51476 0x1b8c3b789b911e9 0x28ec36f83691177 0x250637f891b937a) (w 0x170c2b1850105ed 0x1f343a0872d106e 0x14aa3e6c203135e 0x20dc2a887830826)) (q (w 0xb7c1788203135e 0x13542e185c10f92 0x174c31a83790f8e 0x26bc01885c30a0e) (w 0xb7c17888490406 0x147a018c7cd0f92 0x1f363a0873309aa 0xc426b89930c2d))))))) (q (q (q (q (q (q (w 0xc610189af0f9a 0x1f2230bc3691091 0xc430b874105ca 0x3c05b865f1282) (w 0x22ee45d86de8063 0x16c5a1885d0501 0xe8c1bc86350ba6 0x237c22b485d86f6)) (q (w 0x1f92004c4d30012 0x1784331800909ee 0xebc44a8835109e 0x5743ca885d0a0a) (w 0xe0c1c283810ffa 0x1aea004c203135e 0x2cd422b44f78aba 0x213c2f086630266))) (q (q (w 0xe0c1c28381106a 0x104c27b89d310bb 0x2d644ff89b10a56 0x20dc1d1890d14aa) (w 0x80c1c183851476 0x80c4d7800909aa 0x80c4d7815c8013 0x25142f0883882bb)) (q (w 0x135c4de815c8747 0xa2c47a40098012 0x1d04392888302bb 0x16c43540098012) (w 0x1edc3f482890abe 0x10344ee47e99362 0x14ac293850310ba 0x225a41cc20316b2)))) (q (q (q (w 0x97c12b8641027e 0x8cc0ac485d8652 0x80c42e80cf11ca 0x140c40b87950ffa) (w 0x20e426984570a52 0x213c4a285e10cc6 0x80c1c18385106a 0x1d344e983810ffa)) (q (w 0xebc1b387210fd2 0xe0c1c287cf0ffa 0x18b41728203135e 0x8cc31687408467) (w 0x197c01889410012 0x147a004c00f016e 0x26e2018c5c3086e 0x1dbc36242338ede))) (q (q (w 0x8ce11986e2886f 0xdac36f8369064a 0x18b607289a28a3f 0x2232fc0431675) (w 0x1f22004c3a108d6 0x10dc38f466384fe 0x3c48d44378eba 0x243432f47e98742)) (q (w 0x2e5c3b488e516b2 0xe141c1838109aa 0xca241cc329019e 0xdac41c885d8516) (w 0x2411f8a3b06d2 0x1b1438f48398fd2 0x33c33181588d8b 0x198e101823f0652))))) (q (q (q (q (w 0x154416f84130f05 0x1f241ad89ff0a56 0x80c2e185b10b82 0x198c3e6435b89aa) (w 0x80c4d788390c2e 0x2dea30bc0090fd2 0x1d9c352838309ee 0x13dc1ad803089ef)) (q (w 0xda403387870a56 0x1a9426a85b50b62 0x2dc30b86e50406 0x19e1d0800f08d6) (w 0xd6e1d0800f0dfd 0x23943b483a31069 0xe141c1838111be 0x80c4cb82030c5a))) (q (q (w 0x26bc11f8329019e 0x24033835b0406 0x11f21adc0670e82 0x19c37f43a3805a) (w 0x198c27bc3a1001e 0x147230bc00906b6 0x134c17b85c30a0e 0xeb40ac88a50062)) (q (w 0xeb2018c2031362 0xbde10188490536 0x33c17b897f0061 0x13dc30b8203135e) (w 0x8fc194800906b6 0x2dc033877b0012 0x20ea004c3a108d6 0x16d45108ad109be)))) (q (q (q (w 0xe141c188910eb2 0x284447a4031903e 0x1c6c01880678ede 0x1be405b87751106) (w 0xe84235881f001e 0x19c38d40318012 0x33217bc7c100cf 0x1d62056c185015a)) (q (w 0x11ac05b877505ee 0x207a17bc3a10012 0xc400482f70f7e 0xbde0ff89068063) (w 0x2600480310e75 0x1c9412c82530c19 0x1304231817e8063 0xd6e2b2871c82ff))) (q (q (w 0x130612b825f003d 0x13de12c82530c71 0x1fb2103c0f7040d 0x7145c7451d9556) (w 0xca230bca330756 0x198e3848a5d14be 0x6a3c3c4f10035 0x1f2658987c180f2)) (q (w 0x18447f47cd8f0e 0x1f3400f47e980b6 0x1fb623d832904b2 0x28844c389c1117d) (w 0x129625289869073 0xa1a41dc061050d 0x6da448c041008a 0x188a3c3c1850f0e)))))) (q (q (q (q (q (w 0x6f40db8075030a 0x49c3ab48a58ede 0x61403a801e91cb 0x1fb247fc1b7037a) (w 0x279448847ed8ede 0x246e0f689e69223 0x96419087cd0c61 0x1c243a3876f0cc6)) (q (w 0x92412085d49283 0xa2c3e680309293 0xc6381872510ba 0x246a145c1850371) (w 0x12961d58a33094a 0xbda3e6c305130d 0x15bc36a42f783da 0x254e441871c90bb))) (q (q (w 0xc8c08481610e09 0x147c5d88ba110e2 0x22ea0b0c36b06d2 0x1b5228fc1610696) (w 0x250444948bb89e2 0x1d7421b88f49283 0x1d6a4b6c77912d3 0x25f61b487ed8fda)) (q (w 0x1bb24c1c0750c71 0x1bb61a58323047e 0x16c42c984c50f79 0x263e1b5896c8f7b) (w 0x9424d0c0411629 0x187430c85db000a 0xa1c14489e504da 0x16d455584cd1342)))) (q (q (q (w 0x8ec44182f3075e 0xe141c18381141e 0x147c4a0874684a3 0x81c45d88a484db) (w 0x1c1c3b7821d040f 0x94413686e50e8a 0x8ec441851b0702 0x9b6514832884a3)) (q (w 0x1d14383876f040d 0xa2411f826d0dca 0x79448f89a10f7a 0xea41d6857909fa) (w 0x8ec12885c10b86 0x146c179890d1106 0x81e1d085c90012 0x1c9c441823b0061))) (q (q (w 0x25b2018c009040e 0x1efc4b642078476 0x33c47a88a484a3 0x13344fb8a3d13ea) (w 0x2aac51081e5098a 0x8ec5e788950b6a 0x147e1c28383141e 0x27fc23a84610941)) (q (w 0x16444a285af13fa 0x1843f486250b26 0x189650782f300b6 0xa1c14489e50af9) (w 0xe944d7862d0c4a 0xe041c183850a3e 0x2b0a28fc23b05e6 0x12844ba815113ca))))) (q (q (q (q (w 0x7fc0f682f305ee 0x16bc4ff88910af2 0xea40f284fd0f7a 0x147c4cf85c10b86) (w 0x2428d82f3121a 0xc601883a10b92 0x8ec0aec15d0e49 0xc601887271106)) (q (w 0x1e441a58b3312a5 0x185c2e1451f8702 0x1b3c004851b1106 0x1bec39e851f0fea) (w 0xdac4be871c8a3f 0x23fa28fc0090a3e 0x15843f6457d8ede 0x1f1c3fa86cf155a))) (q (q (w 0x185c11585c08c2f 0x28cc2d984df099a 0x1c744be8a210b6a 0x1f1c3bb851f1106) (w 0xc600480310e7a 0x27c2de8a770f35 0x205c14389d512be 0xebc08e813d04c6)) (q (w 0xd2c37683430682 0xe041c183850f2a 0x20a417986d706f6 0x14f420e84fa8457) (w 0x23e440b84b10a72 0x11ac0c581950336 0x1f9220ec4fd03ca 0x8fc2a583d107f6)))) (q (q (q (w 0x26842c982890ab6 0x247c2bc841d0e26 0x2428d85c10b86 0xea437f87fd0dae) (w 0x8ac20ec2f3075a 0x1dec1d085c90dfe 0x8ae0188741104a 0x13ee4ee84f111b9)) (q (w 0x20d42f189eb1221 0xbcc3fe86d71442 0x277a28fc3810706 0x1e5428f83a513d6) (w 0x147e179837b0702 0x24440a884e90b85 0x178c1bc866904fa 0x146c17b891b0b02))) (q (q (w 0x7b40fa83a90012 0x147c17983ad03fe 0x1d0436b87cf0ffa 0x2094115851f118a) (w 0x1ec2018c0310e82 0x18742ed83c507f6 0xa1c02287131222 0x220c2da89a1099a)) (q (w 0x24342ae8563075e 0xd94004851b0b66 0xbcc1c283830702 0x288426689f68457) (w 0x24342ae85630b6a 0xd9411580e70b66 0x6f2115c3850706 0x1dbc45a80790d5e))))))))) (q (q (q (q (q (q (q (q (w 0x16d40f28703098a 0x159439283af1106 0x8ac37083650b66 0x16cc532867e84fb) (w 0x1a741c2836504fa 0x9f611587330e5a 0x137c28e8a7d117d 0x39c18d85b50b3e)) (q (w 0x1a74396873304fa 0x28da115c3650456 0x13341d483ab123e 0x1ccc1b285b5141e) (w 0x8ac577869d0e5a 0x40c07b801e8457 0x1d6c262876f0afa 0x1b3c1b28b610b6a))) (q (q (w 0x87437d871d0fea 0x1c74004851b0df6 0x1f1c39e86cf14f6 0x9f6018822b0fea) (w 0x1b3c39e83651072 0xc411587c70fea 0xbdc252827c85ef 0x1cf436787f50f8e)) (q (w 0x8ae01883650456 0x1d7c3b78b2109f5 0x146c37f8b61043a 0x9f639087fd0dae) (w 0x24bc33d88d10639 0x26ac1d288350c5a 0xe1413e80e71072 0x1ff43e78a7b0706)))) (q (q (q (w 0x2420e827d8dae 0x15e427442f78e82 0x7b40ff85c10b86 0x9f41d682f701ce) (w 0x1ff441282f314f6 0x8ac3a086d70f9e 0x1724004851b0062 0x257c1f440098742)) (q (w 0x42407c86408063 0x8ae0fa8bbe81f3 0x23d20fcc1f9075d 0x104c1c5427d819e) (w 0xa1a17bc58d0b22 0x104022869d05e6 0xe96184831a86f3 0x21c40848aeb0c29))) (q (q (w 0x2e841a58bb1075b 0x9de1a78276883b 0x199a08dc1410235 0xd2c0b544a58282) (w 0x13a607f8ae282d7 0x21c227dc0470f35 0xd2c191451f8696 0x185e3b78b2c8a7b)) (q (w 0x1fa2312c4330e25 0x10e41a840418082 0x10e64ff86cc86a3 0x1942010c1410041) (w 0xda4453462d86c6 0x102e501840a8ca3 0x2dda020c4330081 0xb74328466781de))))) (q (q (q (q (w 0x24618b80908ca3 0x7240e3889d0671 0x3b41b18844838f 0x19fe31285928393) (w 0x23d40b08a630eb9 0x223c09e8af716d6 0x168c37e41619052 0xd2c0b046af8012)) (q (w 0x16ac0a087790f26 0x58635780090b46 0x20a45e78141040d 0x1cfc00485a302c2) (w 0x153a0b0c0090b46 0x17042b9820782c6 0x1bb60b088228d9b 0x204409a80b302d5))) (q (q (w 0x202c08684b3064e 0x232059c6fd0dda 0x5c405888f095e 0x1bf437683a10166) (w 0x454080863c811b 0x12cc22583268167 0x2343c985ab001e 0x1bb4405810d0742)) (q (w 0x23d4371408d8dfa 0x6a389c36902d7 0x2b6056879b89e6 0x944179836b1155) (w 0x1e4c4148381061e 0x1bf41a5873f1046 0x44431e408d811a 0x42c428425181fe)))) (q (q (q (w 0x1a2602c86888f7b 0x202a3f4c3db0901 0x41c43446ed8dda 0x1f2c39f8a7b0e3e) (w 0x1bb425987f90da6 0x1bf40a083a1001e 0x125a046c08d0ef2 0x40400f47ed88ca)) (q (w 0x3fc1e647fd822a 0x185241cc481087a 0x10f45804851822a 0x3fc0888648887b) (w 0x223e1b2884890d3 0x120a448c1110379 0x293447a48399072 0x34c552489d8ede))) (q (q (w 0x20d4452cb391662 0x2da453c3651442 0xd9445240b78282 0x4540808648914b) (w 0x1e458984f69157 0x13de351832909e2 0xb5e28c865d05ad 0x1d7438f843709ed)) (q (w 0x23221bc36906d6 0x2c1227bc2e510be 0x2154408889707b6 0x7245ac4ef0226) (w 0x4540808639119e 0x13dc38f48bb91ea 0x1d744148437116a 0x22a440e44379176)))))) (q (q (q (q (q (w 0x1d74172843706d2 0x10de04688291176 0x1bb421b88a70ef1 0x20a43fc86d30f96) (w 0x24d221bc08d0e7e 0x20a227bc5690ac2 0x23a44b648a78f7e 0x229e046830f114e)) (q (w 0x229c45ac369131d 0x260a453c829061e 0x1e1e3b781bd0f0e 0x101c3c381e50755) (w 0x13bc3df875d0ede 0xd94046888f103a 0x229c3bc8a7b0e3e 0x1b4c3e584370dda))) (q (q (w 0x23639f88290ff2 0x13da203c3651169 0x40431c44378992 0x12ec3da44f7822a) (w 0x1bb62d985b50832 0x2d5a3c3c1f5041d 0x1ed648685db12f6 0x22f23fcc4cd1455)) (q (w 0x223e2ea867b048a 0x3bc453c24d063d 0x8cc36f48b5911e 0x2c34389836b06d2) (w 0xca2119c3a10dfe 0x168c004471385aa 0x109c5244009811a 0x225e07e88969177)))) (q (q (q (w 0x1f245ec0750571 0x23d43ad407d89be 0x234417988ec91a3 0x28da468c3af019e) (w 0x299405082f900fa 0xebc4d7815912fe 0x224c3ad48dd91a2 0xe840a5832d06aa)) (q (w 0x1b3c45b88dd112a 0x2446e88951356 0x234646889c511a2 0x198e331876f0e11) (w 0x234646882c1075d 0x237617682e50e79 0xcea468c3af11a2 0x16e211ac595046a))) (q (q (w 0x43c30945958ad2 0x1e430b81b90192 0x1c8c593876f09e2 0x1652064c8210ec2) (w 0xf44541459589be 0x23b6087862691d3 0x242d98565104d 0x7940fa82030192)) (q (w 0x23d2064c00911a2 0x1dbc5e5861301fa 0xda43b0872311a3 0x32600480c906d6) (w 0x2a5247fc3550649 0x2440049418b4a 0x298c41140c98192 0x194450f886a92db))))) (q (q (q (q (w 0x23543ae497595a2 0x25ee532884091ab 0xd0a4bec1c31389 0x1474413498386ae) (w 0x137c45f889f005a 0x1f4c40086db0b6a 0x2407383a10a62 0x32600480c90efa)) (q (w 0x207a28ec25d0c25 0x11da44fc72109e2 0x7fc180498f88c2 0xc0609389d483ff) (w 0x32600480c91059 0x209a4d1c0e115e5 0x243a180c915da 0x26e61f6895e934f))) (q (q (w 0x26fe30483690c81 0x1c1a4e0c7a10a95 0x184a4e2c36706c2 0x1d824e4c10f01fa) (w 0x244d3836911a2 0x1d0a468c009105a 0x7d40648827133e 0x32600488d10e46)) (q (w 0x324468c5310ef9 0x32600489a70742 0x19ec18d80d3111d 0x274e27987fa934f) (w 0x2a6a4edc4290ae1 0xf6c2a549199232 0x278606f884493bf 0x278e1be82dd153d)))) (q (q (q (w 0x1faa4f3c0c10b41 0xd241a047eb8386 0x27ce0e684a493d7 0x119c41883ef07c1) (w 0x54c0ab802301ea 0x16d41b2838f024e 0x14ac4de80c90856 0x19cc28b85df0bba)) (q (w 0x265c4d785d30c76 0x3d61018527039e 0x2b21c7c1010651 0x2b4455e463b81fe) (w 0x44407f86289063 0x125409684fa93eb 0x12b424049f7892e 0x280e2b7801a93fb))) (q (q (w 0x287e3a982911695 0xea41d581e9146d 0x215436f4a2595c2 0x1d400d86549453) (w 0x1bd2515c76f00f2 0x140c24d46af8d5e 0x16cc2c286ec945b 0x168c2e185c10752)) (q (w 0x1dbc3714a3d811a 0x15941b985b8948f 0xbd4170886a9493 0x297e2c0837494b3) (w 0x29de35f8aeb0c51 0x1a6a05bc0b70f5d 0x2b14323469b81ca 0x73c27d83e100b6))))))) (q (q (q (q (q (q (w 0xcec48a826504ce 0x49c22f84990356 0x127624e816294fb 0x29da541c0df1655) (w 0xa0a53bc325021e 0xbd41434a91848e 0x171254ac05f1527 0x16943b945c584f6)) (q (w 0x28dc0fc4a998282 0x2aac57082a710d6 0x7e41bf8a2483f3 0x4c2443c887054e) (w 0x4c619d83370396 0x1b020bbcaf502ed 0x28961e083bb044a 0x2ac61ef825f0a95))) (q (q (w 0x174a55bc4dd1491 0x210255cc2e105ea 0x24ba55dc2410492 0x2994475492f80c2) (w 0x18a2562cad10b2a 0x1dbc00d864d117a 0x1ec27787a28c9b 0x1d40c28628917b)) (q (w 0x2b263b781bd036e 0x194c2cbc76f0b2e 0x1d243298a6295af 0x1eb445e87a90b2e) (w 0x25ea2cbc51b1136 0x165c374489b9166 0xe9606983a48b2f 0x1e8c3b789f50955)))) (q (q (q (w 0x1eb445e8bd90e92 0x109c145497b8f52 0x1dbc01d80690c52 0x1f040dc403b9592) (w 0x116c1814069830a 0xae415d842f0522 0x1d412e89590c9a 0x1dbc01d80690c52)) (q (w 0x1d2432988788077 0x1e7446f81e50076 0x165c4bd846b01ce 0x1ea201dc7ad117a) (w 0x1a63d6874917b2 0x1932145c5530b41 0x27d425584f312b2 0x3c05643038ede))) (q (q (w 0xc0c4fa825d0c52 0xec05b81410ede 0x12bc061403b80d2 0x1a601d87650226) (w 0x1a43d285a5001d 0x170c3d740698a36 0x168c3d740ad8fd6 0x131425540ad815a)) (q (w 0x44c3d685b1016f 0x1324056886a8187 0xb6c3d785b50f06 0x8fc3a6829f05ce) (w 0x1ab43cf87990652 0x30c2b4856100c2 0x1d9403486e90226 0x235c3ce87ad0076))))) (q (q (q (q (w 0x1a601d87650226 0x18a4528822d129d 0x43c19681551256 0xd54030869b019e) (w 0x23dc26a86e90652 0x1eb453b825b14ba 0xec3b280690f46 0xa843a6403b8f3a)) (q (w 0xac1eb40ad853e 0x1d242b287a88187 0x1e8a01dc7ad0076 0xec3d68069106e) (w 0xc7c43781588077 0xebc1c28383060e 0x7d406f822b0636 0x70c16389a080d3))) (q (q (w 0xa861d482830512 0xc0e2da84370b65 0x126a213c44f0a49 0x1a44349442f89f6) (w 0x116e50f81b8886f 0x17022cbc0751121 0x242a326c5c30dda 0x7ac293469389ae)) (q (w 0x1f0608a832a8ddb 0x17342158387144d 0xf5c31f85430a32 0x28c0918027081e) (w 0x2264293869307e2 0x3840ac815310e6 0x54a051c4d70b4e 0x2d020f3c12303ce)))) (q (q (q (w 0x71441743d783e6 0x716091815312fa 0x149c29484c906a1 0x23121f8c5bd0aea) (w 0xba4334442b870e 0x18fe2b286968b7b 0x221a349c4c90b61 0x943ec469786d6)) (q (w 0xeac1d781cb0142 0xc7c101815302b2 0x229a3ecc31b060e 0x20be41889a701c6) (w 0xada418c4af0905 0x1d4c50f8291034a 0x21ce3cd81b690df 0xf041de82ff0d81))) (q (q (w 0x68e0d18a1e8783 0x1bb243ccaa70b7d 0x223c56246ed89ae 0x223e1798b2e910f) (w 0x2a6c26481cf10d5 0xe9e17183a711de 0x14a42f481eb10f1 0x132c025850309b6)) (q (w 0xbd42c941eb889a 0x27c1fc44cb88a6 0xa9c33a88ea9123 0x1892453cae11556) (w 0x16342c981c30596 0x3bc06d88868c4b 0xdbc41748878636 0x1a61b18068905f)))))) (q (q (q (q (q (w 0xdd205fc0bf092d 0x80443248bd8c66 0xcec16384fa90cb 0x231609385a7122a) (w 0xb4245ec5d51179 0x11442c542d18842 0x65e0cb81568843 0x164246bc1c10755)) (q (w 0x13344c748f788a2 0x25660d9854e9217 0x136047804f009a 0x1902027c5a30119) (w 0x10f430a84c51326 0x13425683cd15b2 0x50e0a184a8811f 0xc7a21ec0df12b9))) (q (q (w 0x131432a80cf0fe6 0x2dc41b2855b0b6a 0x134064861f079a 0x17f403082f88fe7) (w 0x494050897503f2 0x54c0ac83ab0582 0x18540fa885f15c2 0x106432a80cf149a)) (q (w 0xf0c2da85b3098a 0x32430f85f9007e 0x28602687f30c46 0x13bc324820310c1) (w 0x18540898655098a 0x1fcc31180a106d6 0x28602680c90c3e 0x13142da88f5137d)))) (q (q (q (w 0x26f430a81130caa 0x32430f808f0c92 0x13432080a10c36 0x192406787d8811f) (w 0x16d426289fd0caa 0x186c047862306ca 0xfc1e183cd0142 0x1904064861f0bf2)) (q (w 0x2a1a047c613009a 0x247c29340a181be 0x10c29947f38a0e 0x21861ee8b6e8a67) (w 0x69c379835d0565 0x5520d3c04d0306 0x10de4ec8061086e 0x16e24bac36d1765))) (q (q (w 0x10944eb45b989aa 0x256026809492f7 0xe5a360c04d0d81 0x1340174397809a) (w 0x4e60268138805f 0x19b2204c04d0811 0x1341e6466d809a 0x1bce02686f2879b)) (q (w 0x1cd21ccc04d0731 0x1343a94735809a 0x24b6026892c8ea7 0x20e232ac04d0ca9) (w 0x1345124839809a 0x26860268a2a9327 0x116a4d3c04d143d 0x134437445b809a))))) (q (q (q (q (w 0xf0602683c090df 0x16ca026c04d0345 0x26fe2ad81a386e2 0x1ff44fac4c10651) (w 0x1c72009c0130022 0x20944bd8111137e 0x16ca009c0130eee 0x156c3ad897b86e6)) (q (w 0x1dbc3ad49bf904a 0x216c1b8836f0e3a 0x1c740d1877690b7 0x156c21280ff0202) (w 0x1096412801f13ae 0x27d242dc82510b6 0x1e844df40198032 0x1ddc00c81130e3a))) (q (q (w 0x4e009842510b6 0x66142829b050d 0xa6e0848ae9003d 0xf044c982150de5) (w 0x10960868830842b 0x2a42048c8d70121 0xb14151485b85d2 0x5540f9850e8547)) (q (w 0x250c08d42c582b2 0x2c7a46bc3870af2 0x1d343ef494384c6 0x26fe1b389089327) (w 0x189a346c34b0d19 0x43447a41098212 0xaac0c1845a8c4f 0x206a4fec66d0de6)))) (q (q (q (w 0x287e40f875917b2 0xa02443c36f110d 0xd2c4444281858e 0x1dd2512ca1f0eea) (w 0x16da515ca1f1742 0x43440384e30c96 0x1c6c1b98a1f0eea 0x28ae3ac881f1456)) (q (w 0xc9a528c2250e69 0x4d41a58a2b1732 0x289650f8775144a 0x1e9c40f81990eb1) (w 0x1d6440f864b144a 0x169c024800e8c97 0x1dd440e864b0f1e 0x2ccc38d4a25943e))) (q (q (w 0xd3c2da84e31457 0x192c3c785a7001e 0x207c50f8775103a 0x29741b98a2a94bb) (w 0x207c3ac8a25100e 0x1e3c2d3800f069e 0x287c3ba881d0c96 0x192e08e8896801f)) (q (w 0x232a512c2730479 0xca43c780cf0a1e 0x201c06487a7138e 0x8fc3f887c310aa) (w 0xa1c164874d0492 0xba42b2858d00c2 0x3c37c863f08a2 0x207c3ac8a1f0eea)))))))) (q (q (q (q (q (q (q (w 0x28ac4bd871a9457 0x8b440f87590aca 0x1f7e40d87df0e76 0x284450f83290ee9) (w 0x28463ef8a1f0eea 0x138c40388ab0651 0x1f7c50f87751492 0x206c3ac881f1422)) (q (w 0x1f7c11f89928fbf 0x1be43ac881b05d2 0xc9a007c73b001e 0x138c2db47598692) (w 0x18ec32445b786e6 0xce231dc00f0ede 0x504573831b0122 0x6144394091860a))) (q (q (w 0x7560ea83428fbf 0x1d4c37983930775 0x1dd2439c3c10422 0x21cc38d86831126) (w 0x171c00781610f4e 0x22ae40f88071036 0x10ac0f3898f1445 0x1be43c780cf13b2)) (q (w 0x1dd41a7834911ea 0x16d42d883710aba 0x5843d3800f09c6 0x201c39d8a0f0b46) (w 0x1e3e455881f1036 0x1fea033c00f00ce 0xe441df886f0ade 0xba3fdc00f06a6)))) (q (q (q (w 0x1ec4fe87fb0436 0x1e3c38d80670eea 0x207c00785c71156 0x201c40d81610f4e) (w 0xaa43364067903a 0x1d4c3798b3c8553 0xd3c0e9466d8422 0x19e03388208f1f)) (q (w 0x2a9459880ef0fdd 0x22cc4318ae68fdf 0x13142cb47fb86ca 0x201e1d785b503ca) (w 0xd943ba825910a9 0x2f3c38d863b100e 0x208402780170df2 0xe84033873b001e))) (q (q (w 0x23da00bc81f16ca 0x21bc0de404f85ea 0x16d426289fd1342 0x12aa31dc5b30ab6) (w 0x19c007876f10d2 0x1dbc434863a8df3 0x5c3d3800f103e 0x229c38d401780ce)) (q (w 0x1fc43e186cb002e 0x1be200bc81f0e76 0xdc438d806713a6 0xe3a00bc81f002e) (w 0x19c00782991316 0x19a31dc0170eea 0x94c4e046cb87b6 0x1b2c00b8775001e))))) (q (q (q (q (w 0x6b2129c63b0c92 0x3c12981ad822a 0x3e00b877500ce 0x17042df838712dd) (w 0x3e007881a802f 0x132426c8a530ca1 0xf7424340678b6a 0x94e08889dd09e6)) (q (w 0x14aa1eec97d15f9 0x20e2295c44509b2 0x1943f5463b8ede 0xe9c51b80e30bca) (w 0xebc42487d9157a 0x13641018997135e 0x1961b2839f0992 0xfe21d3ca8b07b1))) (q (q (w 0x504486464980c2 0x88c00746519002 0x12ce259800e8447 0x3a110c221001d) (w 0x13bc007421d843a 0x13c6278800e89df 0x3a276c4ed001d 0x14d400745158a2a)) (q (w 0x12c6258800e8a6b 0x3a256c4ad001d 0x85c0074227844e 0x84e109800e842f) (w 0x3a114c229001d 0x14e4007453f8a7e 0x14ee29d800e8a73 0x772007c537001d)))) (q (q (q (w 0x146c25b41dd8a36 0x13d628d84f4896f 0x75228dc51b0b8d 0xda45cf41d583ae) (w 0x14de2d48a2c83af 0x10aa0e3c5ab038d 0x16b44fb442b8b56 0x28e0fb80a28b53)) (q (w 0x1cca00bc5ab002d 0x171e3fa89a905e6 0x17e4574874d0de1 0x1d4411f825f05d2) (w 0x1fd457588930646 0x1f5c328876d0e66 0xd3c32486f08bf3 0x1ccc21a84330bf2))) (q (q (w 0x1e7c3eb86510eda 0x89c0b944338b8e 0x1b8c0648748886b 0x17e648b83448b8f) (w 0x5540ac811d014a 0x74130465180b6 0x1b2e04687aa84c3 0x1172378cb751015)) (q (w 0x10cc45b445d8866 0x143e219850e8df3 0x1cba1c6c4330719 0x10cc28b471b8866) (w 0x1cbe21988ea8a2f 0x146234fc4330d3d 0x10cc04345198866 0x1cce2198906810f)))))) (q (q (q (q (q (w 0x213a2e9c4330ba5 0x10cc49a473b8866 0x176e21985da8ea3 0x17322ecc4330bb1) (w 0x10cc20245cd8866 0x195e2198656880b 0x21aa2b5c4330ad5 0x10cc4e5476d8866)) (q (w 0x1e7e21988348eeb 0x27b23d3c433124d 0x10cc48947c38866 0x1ede21987b68faf) (w 0x29ba090c4330241 0x10cc55747eb8866 0x1fd62198a8c8fe3 0x2af2400c4331599))) (q (q (w 0x10cc57f48078866 0x20762198ac69037 0x7ea40fc4331541 0x10cc4cd41fb8866) (w 0xaf621982bc9043 0x29ea2ccc4330b31 0x10cc31648358866 0x197e219865e8c5b)) (q (w 0xbe20b2c43302c9 0x10cc48d42f98866 0x1a2621986889073 0xb5a427c4331559) (w 0x10cc42042d78866 0x218e2198aba9083 0x29620fcc43303f1 0x10cc56248698866)))) (q (q (q (w 0x229e2198ab890d7 0x28fa44dc4331135 0x10cc3ec48ab8866 0x20be219882e8fb3) (w 0x2e2051c4330145 0x10cc21b40b98866 0xa8621982a0886f 0x1a234bc4330d2d)) (q (w 0x10cc18140698866 0xb1621982c48607 0x242443c433110d 0x10cc3fd40918866) (w 0x19e21980668ff7 0x1f5a219c13514e1 0x15942d848b7813e 0x2206086888091d7))) (q (q (w 0x6ea47bc9450e5d 0x1d820ddcb5d0cf2 0x9d44f546799126 0x24362b385da920f) (w 0x1f6a1b3c36715d9 0x244e17a859308a2 0x22e42ea8a730de9 0x1d54185830d04b6)) (q (w 0xdcc19c87a30ee2 0x247c0e6836b06e2 0x1cbc3c1876d0cae 0x170c25d86c30f76) (w 0x15442b547838b56 0x61410c456b8832 0x8663b781b7037a 0x101442083cb13cd))))) (q (q (q (q (w 0x1cbc552867b122f 0x5b410c491b8282 0x424575861e82db 0x8661a7810990e2) (w 0x252211c42309e9 0x7e210bc2170452 0xdac51e8383070a 0x1eec44e87171012)) (q (w 0x8a6406880f0d86 0xf041dd81d50de5 0x1040ac41d58692 0xe440ea461f8ba2) (w 0x249e1a7821483ab 0x17042ba89130f05 0x1e0e2d885ab0b66 0x66c3c183890c3d))) (q (q (w 0x16c427284dd09a2 0x187e36187bb0b66 0x160c2a588e90fb5 0x23a62ad85c10f07) (w 0x286a3c1c55b0f05 0x27643c180170d1e 0x1cdc40486c30f76 0x158c47483890ab6)) (q (w 0x23d4067861f0aba 0x202421585ab04b6 0x1cdc0ea878b101e 0x8a43d189270dea) (w 0x227438b41d5901a 0xbcc39b41d583aa 0xde01b854a8453 0x231a30fc7eb092d)))) (q (q (q (w 0x2bac526478384c6 0xba44ad47eb935a 0xd243f548c78aca 0x23a62b2897a8fd7) (w 0x1c5c0ea8755101a 0x88404a49139012 0x24d62b2858c924f 0x1d5440482e9101a)) (q (w 0x143c35a494583aa 0x1144544866900c2 0x8644f785930dea 0x15943dd87eb0f16) (w 0x6643d146b585d2 0x15944a285790d6a 0x244c40688090eaa 0x1cdc40787db03aa))) (q (q (w 0xbd402982888333 0x756264876c80a7 0xda438b889d0ea9 0xdf41d446b586d6) (w 0x29fc282851705be 0x22d645988b4913b 0x13cc416807b101d 0x116c4e4877d164e)) (q (w 0x116e3b787af036a 0x61430982b3164d 0xe54379845b06b2 0x1b0403983930ea6) (w 0x2a4a1acc76f0f5e 0x504498439380b6 0x244e1b78a3a872b 0x20aa498c8cd164d))))))) (q (q (q (q (w 0x25161d0845b88b6 0x1dbc0c281a70c25 0xaa44378944834f 0x69e0d38b268553) (w 0x69c1af82ad0551 0xaa41ac882a8553 0xaac22d42a98742 0x214c360893106be)) (q (w 0x69c4d383a10552 0x69c2148b26834f 0x61428e866c834f 0x1dbc30b89a7034a) (w 0x2ec04a42a9834e 0xcc15d8291083e 0x60c30980390566 0x1dbc03c81b9030a))) (q (q (w 0x27f4154804d164e 0x28bc3094033834e 0x13657586bf1392 0x69e12580e310f9) (w 0xdc419f80330e45 0x1d8c5a687088553 0x185412c87c0855b 0x176435342b390ce)) (q (w 0x170419c8575039a 0xe1c2e0433f8b86 0x27c3eb8aa706b3 0x49c0e2815302aa) (w 0x552214c6990e1a 0xaca22dc153116e 0xe0451e42b390fe 0x19b628186d88a3b)))) (q (q (q (w 0xbea0adc50302b6 0xfbc14382851292 0x146428b85290c56 0xccc381815b1042) (w 0xe8424a84970256 0x2d1434c870d0296 0x15541c485a30a06 0xa1c00c82fa87df)) (q (w 0x90459883748d4f 0x1a9c02c85d50472 0x15442ac866b0b66 0xfbc22c859b08be) (w 0x18d4315868b14d2 0x145c54d85270862 0x174c28c80870e76 0xccc36f815b1042))) (q (w 0x140c093812b065e 0xe1c1c486990e1a 0xfea0adc3810e16 0x11345728aa7082a) (w 0x1c3434486990e3a 0x473 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,8523522113),(6,14942159955973048942596),(7,8191345279406278180960),(9,15906545776),(10,1671301),(11,2576138398512149223068136567341062),(12,274744319032999944),(13,1671315),(14,1671331),(15,89070240825456),(16,7969961783585560518709),(23,435807185773673309542933856309),(24,7099135544145080955622219556569110),(25,106114483200126),(26,64987621946024666032447634),(27,129756600500365),(29,7084256855972928553001),(31,89070240825351),(32,237708971094752496350132379657),(36,117110941851801),(37,4685981954812607651913),(38,101167217746046),(39,508967235931676689),(41,508929300297293829),(49,9740205143287027277828),(50,20771479608897131363897835415444717593),(51,2576175533992469877549477258436614),(52,38385830035745320741314566),(53,10201669764),(56,98967589756989),(61,8154023897059201384501),(62,563012081533165628),(67,1823983139865886726),(69,563012082338471996),(70,8523808833),(71,729663412841750553),(72,19949674379627129561587718),(73,123615100264523036400721926),(74,11678236816),(80,436878302859436054),(81,2454411748404514850545819638243334),(86,4021719004379605180441),(89,7859128216003466666008),(91,14295400541),(92,2535581004224924668349536939442182),(95,4353854987594685915155),(97,1459208065542299669),(100,5704785945),(122,20937876475001057692959566288476381200),(124,815240603264786556),(132,954864288220258388),(141,34088551882790),(144,215421515808933400127878594564),(151,10256632915856673923090),(152,688330328327437770552456183826),(153,10256777044239291965458),(155,118208037331091),(156,869295345007591577),(160,974901),(161,7969961822626277163154),(162,117658147291287),(163,14905500694592967032866),(164,117659959255191),(173,212357300907510435446931673055415140319255),(174,99508755431452),(175,866596112242180292797012377630),(176,69826572361793),(177,1753287),(178,17614238560733868625210678562731171846),(179,14499438098204019703812),(181,815235105370243096),(182,544757696737310016916480532564),(186,1062949029674328227),(187,7969822190145161576592),(191,1270061829732941851),(195,774687862700204076),(196,25994524856629262324645892),(203,3431225015844542259208),(204,140751716917332),(209,68726724927517),(211,247727119315181573),(212,247727119583649812),(213,423386199433338905),(214,117110136479877),(215,14967029918),(216,414377898519330841),(217,1958062),(221,66498779166485462784311428),(226,391843406231576596),(227,571991241227755547),(228,382841706145816605),(233,828761848849571973),(234,20771337609745775542059099254297853958),(235,4612122903328390979609),(237,98960409075752),(238,14966571105),(239,963871487609299096),(241,68725986730013),(243,247715023881969684),(245,2576158207668766957903055130173446),(252,2535580994855011669547765660360710),(253,16118715076226189519397163910822076422),(255,508942496047505425),(259,15973662886),(263,562985691710226461),(265,88521357631584),(266,1153027619828375705),(267,106114550341728),(268,954869236022583380),(270,88521223381088),(272,88521223315552),(273,106113677893728),(275,106113677860960),(276,954825249047191601),(277,292768064196550681),(281,83567246286872),(282,445886603035172886),(284,116744660683963595621747413279090931773875174223527952),(285,68727060570157),(296,7859042644861767557144),(297,117108525539452),(304,112162267037861),(309,1324083581899038754),(310,6678460013748538744893),(315,869294244891959449),(318,12148121621),(320,2324505951910792298504),(325,531484686594752562),(326,49269519994424574402174996),(331,508960090381066257),(333,7121258453055151710320),(336,1947272272291325826452564893466648),(337,19042795484417878305046540),(339,563012080996155421),(340,869264005704163381),(342,828762390618603548),(343,7919394866),(344,6051095059462642901012),(345,7859141737249118584860),(350,19345137646807024857645062),(354,1338775221149233074594139678507012),(358,2576158207669246667819615145762822),(360,14026932365),(361,11544125607),(362,99516876472360),(363,277327586008310771481005129734),(379,101553938307238249435103248),(380,277313379838514095941922979846),(384,4464535452037144829977),(385,15053106167431159054381),(410,34088551759894),(414,88515048620080),(415,172883050800924563852705306267991612514354),(424,2251609938613435822092305500979206),(428,572022031244517423),(429,702630268661768220),(435,4169256928722018443293),(443,20604372732174799811001404503074324484),(444,7583834119),(453,12396644407632368042000),(454,38085332565775194672840710),(455,117110136406163),(457,508929300431577105),(458,30240126844950),(459,106115691372688),(460,9445602261634725028000),(462,292768063659778077),(463,508960088569380881),(465,414377897445457925),(466,32988905807891),(467,207996898736464502577602543620),(470,6789217056429844897820),(472,121510330073116),(473,1157531219388579990),(474,121504357056540),(480,1153027619828375712),(481,89070240825411),(484,116558433640501),(485,222108463161378),(486,108312768168068),(487,109412279795844),(491,184663529318694929),(492,1459212463857246212),(493,1745093),(494,4686004472806650355732),(496,21878079559),(498,21878194247),(499,14462814860124271362078),(500,12913153249393756520478),(504,172884213875458015970154914512276719648774),(514,1824016129241743426),(515,68727530332221),(516,112710814679172),(517,1416249784221313715604778705854924835998793734),(526,100617461899292),(528,508967238280749073),(529,121510263562337),(530,990910129817165977),(531,436900847076057105),(532,14251057221928464626513008783084152721542995976212),(533,69826572116015),(534,13758660749),(535,292182262238168441951212453904),(536,53332622811168),(537,824258248752439443),(538,65289115531148881464295520),(539,1480779325776148022475750358810628),(540,119989282180496616283414534),(541,1062966072104558756),(542,562980193548083225),(543,562979093835259945),(544,864774695432921112),(549,118761551339668),(554,1648386740300103726),(555,12396716465226405969936),(556,1648379043718709294),(557,1947269792179342745701316231856134),(558,21762362033678585266511876),(573,815240603533222000),(590,14967054535),(591,738659064875753492),(592,21104030014093995831937954097104289798),(594,34088551882774),(597,14765695124),(598,119311441764448),(600,119311441272928),(601,119311307055200),(602,292763116193030185),(603,119311374155873),(604,562996686356914205),(608,99516876472432),(613,508966138030661649),(628,959367336481202323),(630,121510330736736),(631,121510330343520),(632,121509793472608),(634,121510263619681),(635,959366237305086072),(636,423388948615323674),(637,324298208920715280),(639,2150175607069896720337866078683142),(642,436884902009708561),(647,163424709612943488351884935172),(648,15089733908562725355524),(649,14794586003383372529668),(650,122609976205408),(651,1783450743219552262),(652,1751925545827958790),(653,2105441),(654,4686035980963893706807),(655,100617461899411),(656,815237304393498652),(661,563003284903239712),(662,216061149208610),(663,218260172464162),(664,105561572483125),(665,212945636025510547506212257796),(666,119311038685280),(667,572010484829044758),(668,9445732885817342558304),(669,9445732885816805687392),(670,100617461989529),(671,9445723876418527690848),(673,3187039),(682,69825498636350),(693,33854018617337473126645804),(699,508966138701799465),(701,50583239565331),(702,8117346603139205333104),(703,3219733),(704,3219773),(711,508967238280421393),(714,562996687833366573),(715,8117526754271327133829),(716,15089873537195483340806),(724,28412966863747366621921296),(731,563009332753834013),(732,563009333559468092),(733,105563585749045),(734,508931499656159237),(738,1324083581831913481),(739,864785696656367660),(741,163421384845592134983488684036),(742,1751958535203815490),(743,3219781),(744,172882219932000291958871435740503964106758),(745,1805968741356404742),(746,14647012050793696116740),(747,3219805),(748,1806001730732261442),(749,1769972933713297474),(750,3252551),(751,3252501),(752,3252503),(753,3252519),(754,3252489),(756,436900845800628241),(757,3318049),(758,3350805),(759,3350811),(760,1071965566186889224),(761,3350823),(762,1703885825068828578298268649308164),(763,3350845),(764,6789226060323517440008),(766,89070240825416),(768,972894631258988677),(770,21103888037220422893097605007367340038),(772,774708206148550700),(774,89070240825384),(777,89070240825470),(778,729668911339962396),(779,8117346603139205333118),(780,3219749),(781,963859390498111574),(783,2393586804932192447348930187935748),(785,810737003167514676),(786,2292179709277668576740731137490950),(787,117110136479897),(788,864780198695960640),(790,1338799982066081742430052236369926),(792,819744202422255670),(796,89070240825464),(797,990910679572914333),(798,729666712316706840),(799,563012081197359145),(800,89070240825468),(801,50583374045252),(804,360328107062009881),(805,99516339609623),(806,314474553264285587827851755569),(808,6789226000398590050321),(809,105564659490869),(810,8117526748223207784580),(811,262472305979671137239836409884),(812,14228750420),(813,954875282799812692),(815,25993897577256564964868112),(817,6715430089481592946716),(818,46734747738132),(819,118780356360881986638880774),(820,216197523877076997),(822,572010484828872721),(826,119988322837214792702468102),(828,101167217492012),(829,14647012061241271173124),(830,77682191642742458437296268),(831,18777536178398127435049539423862718470),(833,68725181423645),(834,122105640140007374858846224),(836,180759195041015678651917811721),(838,100617461899397),(839,387348603703902224),(840,247722721268752392),(841,68726725288027),(843,37783101124391133293813766),(845,414377899861417989),(847,163424709428498565612926271492),(849,1671288),(853,4169401049959085973529),(855,954846692409614360),(857,13691486236),(858,7822234707510518358077),(859,13691617324),(861,2292174757820739162940200003551238),(862,864791188107345973),(864,12953575568),(866,815240602996113436),(868,828761847507337342),(869,12885942392),(870,963861588246183998),(872,13691781184),(874,13691682868),(878,1724210330679367463498384385695748),(886,436900846605951005),(888,954846691939754005),(889,106114751766686),(892,38083487850833777065590790),(903,382836206641291283),(905,99515735621672),(906,105557210341405),(909,1338775221149491351533018375421956),(919,1783483732595408962),(921,1765436344710070278),(922,106115154256016),(925,1841997538375368710),(934,328789163828871193),(936,1837526928123854914),(937,106114550341789),(940,869295345544495252),(948,436871705521192977),(950,262470491963644309505084358662),(951,11611168925),(954,14462819345579271913478),(961,15972491303),(963,562985691710201881),(964,95119165644940),(967,869294245495906437),(973,121510330343571),(975,14610393299268996825094),(976,15906218147),(979,1724183093579950520079334603014148),(985,109414628065353),(986,21103888034749379255783165510933823518),(987,21103786612795120378584834491535310854),(988,572022030372397118),(990,65289853400915678338359429),(991,562985691710332969),(993,2393487760056462351299445629517828),(994,436895898602283033),(996,990887036314615955),(998,382838957366747161),(1000,982952199622686833986762907654),(1002,55617340025781843317170184),(1003,237703832053155936910962720774),(1004,240180317295734389410432712710),(1007,959354692097441939),(1012,14765719765),(1013,869295345544437844),(1014,531476439183843350),(1015,982950083301499211986979930118),(1016,10967348041037323117371441203246055428),(1017,572022030372405279),(1018,25087498400989216531152900),(1019,562985691106394132),(1020,68725584339012),(1021,2535581000597446228728349142097926),(1022,959366237305086064),(1023,1338767789881998520019520950681604),(1024,163424709428498568361369796612),(1025,4169292952571235082265),(1027,14610384314612012564540),(1032,99516876472440),(1037,118479416232107784859156486),(1038,163424709797464981081071755273),(1039,14610114065644726231046),(1040,158470228893074475671022075910),(1047,37782510828574176847273990),(1048,990910129816936596),(1049,14362968150),(1050,38385830035745321546653702),(1051,68726725288021),(1052,14610114065644726198278),(1053,328789163828887577),(1054,1677885447),(1055,99515735621752),(1056,262470491963644302907209203716),(1057,12148047893),(1058,32989040254996),(1059,4169459609948582846505),(1060,436884902144081945),(1061,270245118056177705),(1062,563003286043754525),(1063,2576128490155725788161253572739078),(1064,64381978345502597952192540),(1066,117110136406173),(1067,68725181480989),(1068,990910679572750483),(1069,508935897971236902),(1070,130304208904244),(1071,292766964349378585),(1072,71334482607099954548801669),(1073,2150158270166174178968100162125830),(1074,436900842579345425),(1075,117110337872019),(1076,2292174755704602402217194485432326),(1077,14610384303065060048941),(1078,833265447134036008),(1079,8707732494287625265309),(1080,101167217713299),(1081,1153027619828375709),(1082,47834460618772),(1083,436889300727308305),(1084,21103888037221632335471091895706451974),(1085,13540207406371123019780),(1086,30240126828564),(1087,101167217877155),(1088,959366238043398297),(1089,68725181521949),(1090,572022030103961662),(1091,37782068106716408153743366),(1092,106115221610646),(1093,563003285440167968),(1094,68174083514423),(1095,4169401045559898611741),(1096,360328107061944337),(1097,12349513901),(1098,508942496047636512),(1099,99516339634323),(1100,53332421550100),(1101,20771337580030076295514711259330166788),(1102,119687235102965552768163846),(1103,995408225913012252),(1104,40136872591377),(1105,37783285587326621494714409),(1106,982962172559717876276863901702),(1107,14794797680813739851782),(1108,436884902009765913),(1109,1992455546986249306128),(1110,13691453464),(1111,120960776315085),(1112,4169401045560368373785),(1113,46733271146515),(1114,982962173260698658526550401030),(1116,106115020128409),(1117,14228693133),(1118,10967429190484592110301540856501420036),(1119,382838957232390169),(1120,855777398158975122),(1121,100063477383175),(1122,2454386985371972215912711063805968),(1123,4612194978516494032937),(1124,292183169190877664491053064261),(1125,328785314464317460),(1126,8707786537483153735837),(1127,117111747092643),(1128,105565196894269),(1129,382835108740366361),(1130,15905783852),(1131,4685981960857438298159),(1132,562996686222671901),(1133,382851052867067929),(1134,4362477613),(1135,328785314934104084),(1136,6051095066059242709012),(1137,3578997135614385790996),(1138,7895981112923118575639),(1139,75319768064036),(1140,68727060406301),(1141,68727060791341),(1142,12147990661),(1143,508960090381426720),(1144,3579051196402905620505),(1145,292766964148150304),(1146,12148121748),(1147,1463728159052103746),(1148,50583374045204),(1149,117655663714311),(1150,968358592548864147),(1151,864791196161212564),(1152,8707786535833684967581),(1153,117110337872029),(1154,117110337872025),(1155,869299193969549487),(1156,508942496047669280),(1157,68725584338964),(1158,118781131232248614313541677),(1159,118210453495961),(1160,10846928736112460767240),(1161,563003285439946797),(1162,391847256133091353),(1163,19608263096097675299532636388069523460),(1164,64987068390541580145598496),(1165,17614096549201299427563044135046791172),(1166,414377898519330836),(1167,69826907480095),(1168,738659064540209172),(1169,508960089106317320),(1170,4169401049958951755801),(1171,783714856452989024),(1172,562980193548214308),(1173,563003285440184340),(1174,106114550341785),(1175,3136275284443231682585),(1177,104465886789671),(1178,563012083210649645),(1179,129756667682949),(1180,68725986787357),(1181,436895897126084637),(1182,247711724743057416),(1183,391843405828882440),(1184,544987237797503046),(1185,106115221610535),(1187,14351864145614343290884),(1189,531478088451285062),(1190,990879889489035411),(1191,25692736069540179337207812),(1192,118761685434463),(1193,702630268863422529),(1194,7010591510956178702456),(1195,617019539980599332),(1196,13288980646),(1197,508966138030923824),(1198,562980193548083220),(1199,531472590490353686),(1200,68726791970856),(1201,563012082002788397),(1202,864788446845427856),(1203,270246217769132073),(1204,99513855737884),(1205,680108421227929685),(1206,68727530291245),(1207,2576128491667288936085706539925510),(1208,117659958976631),(1209,14497259668),(1210,238715522013962260),(1211,292768063391211537),(1212,15905824860),(1214,34636696854548),(1215,5704802324),(1216,727925065295653521294035722245),(1217,7084405508851062997142),(1218,105784551419031454325391380),(1219,382838957232504857),(1220,7099157833714916975821376574439444),(1222,382851052397142045),(1223,50583642480660),(1224,310774765319299077),(1226,490942942623146004),(1228,508967237542551600),(1230,531478637804142611),(1231,508942496181854240),(1233,562997787881611289),(1234,1837510434241421316),(1237,292756517445337105),(1238,106115154485396),(1239,2147688455),(1240,572010485097603104),(1241,328785315336847385),(1242,572022028023242799),(1243,11419241684852220941214465093333099373848063688708),(1244,35666521794946491247411209),(1245,26391030841349),(1246,68725986828317),(1247,508942495040929821),(1248,107763750699171),(1249,292768064196681769),(1250,810733699196231725),(1251,106115154485412),(1252,815240603533222014),(1254,864785694038827049),(1255,819754096349077556),(1256,1153027620230922289),(1258,544987237797502998),(1259,1671280),(1260,184663529318678545),(1261,15906611372),(1262,1671292),(1263,15839436964),(1264,270246217769000985),(1265,562985691240587309),(1266,26391030816776),(1268,163423802844805316831514509316),(1269,869299193969549478),(1271,247724370804678691),(1272,8052280037359399938320097612021766),(1273,427876053152079903),(1274,99515735621744),(1276,3136171686807120019475),(1277,21103786607841244084750157574232473606),(1278,990898032773275805),(1279,6174711875),(1280,1512804170622910521365),(1281,15906218131),(1282,869295345543512092),(1283,508966134742261777),(1284,508966134272499729),(1285,831924723608161131886698168329),(1286,68727060791373),(1287,68727060734029),(1289,572022031446270014),(1290,531469839362203683),(1291,508936997617082376),(1292,328801260268757017),(1294,436879402505281544),(1296,292766963879583761),(1298,100616723792035),(1299,572022031043248175),(1300,7859128217102977302552),(1304,12282355862),(1305,571992890830872617),(1306,531478637804183571),(1308,19042611016973841802141704),(1309,68725986992188),(1310,4686035980963893723196),(1312,7010591510949601288228),(1313,10967185769380489306516867143272808452),(1314,328785314866995220),(1315,734173061125079064),(1316,563012082002665501),(1317,61026049794084),(1319,7084364964907732607040),(1320,106115154321561),(1322,4686035998007800537113),(1323,531485786106380338),(1325,4169256927622238281753),(1327,14499429105850453950492),(1328,6678496064539347533868),(1329,68727060529197),(1330,68725584339004),(1331,106115020038292),(1332,69826371133527),(1333,117110136406169),(1334,14499438109751106387972),(1338,118761551667348),(1340,571992890495377430),(1342,19607877717934596599143690807701348358),(1344,90713736257586),(1345,3579060193707361017881),(1346,4169292959168036372505),(1348,4169292948172920094745),(1351,3578997142212260896793),(1354,508946892819054609),(1355,238717171549937672),(1356,117659824758903),(1357,508960090515644448),(1358,104465886896278),(1359,562985691710357549),(1361,563003286043729945),(1362,119988322837214792702394374),(1363,2576145827663652890332513010057222),(1364,118761551200380),(1365,68727060914236),(1368,129756667748485),(1369,118761551200349),(1370,7969952775286659915826),(1371,563012082338209821),(1375,68725987041340),(1376,973056536625205464232729034756),(1377,118780098020886115820675078),(1381,292170473846228521325665894420),(1383,391847256133115929),(1384,68726657876013),(1385,53332622319625),(1386,62129654865929),(1387,544751651628574076001489231925),(1391,436893148413927445),(1392,68725584134173),(1393,824245053740449939),(1394,508960090515800137),(1396,106115020038291),(1397,12349513891),(1398,508942496182009897),(1400,954846687443263509),(1402,7969822190145161576581),(1403,101167352012950),(1404,328791912003870725),(1409,4686036006804564664405),(1411,563003285104205849),(1412,64877494984711),(1413,4612194978516493901849),(1415,116561924366485),(1416,436889300592893960),(1421,101167352111270),(1422,7859123712404174839860),(1423,106115221610662),(1424,729669461565677692),(1425,14027366544),(1428,7969822186296669536388),(1429,3579060193705750372372),(1432,119988322805682997972582406),(1434,328785314934104086),(1436,982962172559717876276528357382),(1439,819684821747048457),(1441,436871705521209361),(1442,69826907979823),(1443,12148039828),(1444,117110136479901),(1447,15090098717725802151940),(1448,163424407381511107640194809860),(1449,38387748713332559537995867),(1451,314472437422713327139559145538),(1452,50583239335955),(1457,6641512467009475428400),(1459,98960409002033),(1460,529890325310404170320494034966),(1462,828761848111374456),(1464,68726725025845),(1468,66800973817955370804969525),(1470,963840147165290563),(1471,531454995149824019),(1472,3579091715055656665105),(1476,959367887847719065),(1478,4353679326865300561939),(1481,959372835784401053),(1485,120960574595220),(1490,328789163828871173),(1496,100617461899412),(1498,824258248618221716),(1499,68725651120157),(1500,68725986664477),(1502,292763115857453088),(1506,117110270763161),(1507,7121298997547969519769),(1511,4612194960922160373785),(1512,68726725189661),(1515,292758717542432797),(1516,68727060471853),(1517,68726724927533),(1518,4686004472810408919062),(1519,292763115857453076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373421 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2420a802d074d 0x113c336842707f6 0x29a413286890472 0x167c23384650676) (w 0xe240ad849713aa 0x1a6438685030b4e 0x29c292415b8aaa 0x26c04e85288473)) (q (w 0x167c19784968137 0x140c3368b80813b 0x92434881668483 0x208213fc27f05f6) (w 0x1aec218852509b6 0x149a17dc575154e 0x21b437042398472 0x11d446485a8865f))) (q (q (w 0x13ea1d3c23908be 0x140c26a89410472 0xfbe2aa83870712 0x14a429b81271041) (w 0x1974327845707c2 0x140c28c873b154e 0x111427c876c884f 0x16c4292818d0aa2)) (q (w 0x137442689390bd2 0x1fb43b6418d8a06 0x15444108445024e 0x16c429382390a4a) (w 0xe241c085030b4e 0x1d12222c555070e 0xefc3db89fd0aca 0xfc455381e50cda)))) (q (q (q (w 0x132426c870714d2 0x1ddc02584c509ba 0x1dec3b2876b0a36 0xe041bd87670d4a) (w 0xfc62aa83870712 0x8fc4a6824105a9 0x6644fd88550226 0xe2426a84c909b2)) (q (w 0x9060f284c50aaa 0x49c20c86690c3d 0x164c3af806113ca 0xb644fe87410dfe) (w 0x1eb41df83bd069e 0x15541c0837b0482 0x122c5be84c5089a 0x2a6c0f285a71612))) (q (q (w 0x56c38142418a06 0x56e02585750482 0x44c1a784b70905 0x131426a81991206) (w 0xe043d4848b088a 0x1f1c36788250aaa 0x56e28d815b0e3a 0x140c0ad85a70b7d)) (q (w 0x9061a78bc682b7 0xef638189030e6d 0x122c5be8ab30889 0x136e2d385031612) (w 0x119c1fd802b1001 0x219424b833b0a46 0x184093815502ae 0x203439b86f5088a))))) (q (q (q (q (w 0x2c242458b7d0712 0x169c2818555013a 0x6ac26a86fe89f3 0x6360c685be8b37) (w 0x122c2d38b7d1612 0x15541c383890a06 0x238c37f45e982b6 0x1d0419280cf021a)) (q (w 0x6622f4c15b0bd2 0x17a62f4861f8a36 0x2c242458b7d0319 0x7dc59a418d8a06) (w 0xd3c37f8741024e 0xe042d3818d0f5a 0x56c2aa83870712 0x190c1f585248cd7))) (q (q (w 0x12c41243eb9282 0x19ac0ad85e909ae 0xe242d3815b031a 0xe9a0adc555070e) (w 0x140c2aa838709ae 0xe2427d418d8b4e 0xffc1a845e9870e 0x17a44a582fb08ae)) (q (w 0x122c5be815b0702 0x197429381f70a4a 0x2c241c382390a32 0xe2428185a707e2) (w 0x169c28185bf0aaa 0x43459586fe86a3 0x21942174457819e 0xc941a786ff024e)))) (q (q (q (w 0x13743d6880d08ae 0x140c2d3818d06a2 0x15541c383890702 0x23120c6c3f102b6) (w 0x49c432849b013a 0x2034481834f0dfe 0xd462d387ad0e42 0x49c43285e90935)) (q (w 0x9240b3442f8a06 0xdd4152822f04d6 0x17cc2ac85510b66 0x191c32785810bb6) (w 0x125c19d846707c2 0x1774397426b9612 0x16842ab83e108af 0x132413584910937))) (q (q (w 0x8e404d866d09b2 0x56c1c383810bd2 0x122c5be818d07e2 0x140c2df8555013a) (w 0x28a437a409b8b4e 0xee01d870a813b 0x225c47682570c79 0xec1a786df013a)) (q (w 0x26c29b811d065e 0x6341a885a7085e 0xe041c483f102b6 0x1b7a135c5030aaa) (w 0x187a197c6f51206 0x241438b44919206 0x26c29b44918922 0x9ac248832f024e)))))) (q (q (q (q (q (w 0xe241c0850306a2 0x6341f8815b0aaa 0xb644ab874082b7 0x4141a7823f02de) (w 0x1bfc13b821b0482 0x47419987ad0e42 0xdec4a089d50136 0x15541f88381031a)) (q (w 0x26e281815b0602 0x33c43e85c502a9 0x188425b83b50906 0x21941ca880d010e) (w 0x1bfc09381ab1506 0xe1c1c485030916 0xc142d388c30aaa 0x59a0adc09b065a))) (q (q (w 0x10bc0aa877500ae 0x140c24b846710ca 0x1b7c523825080af 0x15c117839482df) (w 0x21141b7816f024e 0xabc2aa80cf10fa 0x169c19683051186 0x15e04d815b03c6)) (q (w 0x10bc22284b71565 0x230c15785550916 0x16fc0f1832d060a 0x169c04d850302b6) (w 0x10c4213418d80ae 0x140c2f488211296 0x6ae1c383890702 0x136a0c6c18d0ddd)))) (q (q (q (w 0x122c02b818d096e 0x78c2d385030b7e 0xfba02bc09b02b6 0x56c281859b07d6) (w 0x1bd427c842e831b 0x16fc0f18057031a 0x169c2aa850302b6 0x1dbc0b640578136)) (q (w 0xc6c568891682b7 0x24a41b7824d048a 0x1c5c10d815b0eaa 0x136426484d50f46) (w 0x15541c08445098a 0xcb418288c3055e 0x169c28185bf00ae 0x1cda0b6c09b03c6))) (q (q (w 0x1d540c6c929048e 0x8e410d84c502b6 0xfbc0d587a30e2e 0x140c2df81e302da) (w 0x230c15785550702 0x26c19683050b4e 0x29a20b6c0570296 0x295c53441ab8936)) (q (w 0x209454a87408483 0x134c26381ab0eda 0x9042818941055e 0x275419983a708be) (w 0xe24281816d101a 0x169c4618555070e 0x5b604d832d060a 0x6ae11c88210a4d))))) (q (q (q (q (w 0x29a42d48a9b08b1 0x10c4275840308ca 0x21c41085d70d16 0xe241c381ab0eea) (w 0x121a120c5030702 0x1f9422783fb07a2 0x1314235824115a6 0x230c0a5818b0356)) (q (w 0x169c04d832d060a 0x15541c08389070e 0x5b402b81070a06 0x20940f587e48317) (w 0x230c157818b0e42 0x26c19683050b4e 0x114c17d8a688317 0x30405f41eb8a06))) (q (q (w 0x15443a885ed01e6 0xc6418d85b30052 0x119c0958496817f 0x1c744fe875a8483) (w 0x146c1df82d90f6e 0x9360118288848b 0xdbc262837b0489 0x136426480bf0b5e)) (q (w 0xabc0b6846b0b7e 0x52c0c581e30356 0xcb418288c300ae 0xe241c385a70136) (w 0x91628185550702 0x13141228ad70e15 0x6ac26c84c9017e 0xe241c3832d1186)))) (q (q (q (w 0x16fc0f185550702 0x52c0b6846b0316 0x26c18282af00ae 0x1ea205fc5a70a06) (w 0x2fc0f2852903d6 0x140c0f181ab0992 0x230c02b814b0316 0x26c18282af065a)) (q (w 0xe041c483870b4e 0x86c38e42458aaa 0x79429481eb048a 0x78c0d584c9017e) (w 0x230c02b814b0316 0xe1c04d8305055e 0x140c2aa83810712 0x1aca05fc5a7065a))) (q (q (w 0x12cc3f4818b89da 0x2cc428b41ab817e 0xe5454a82830256 0x58c388854f04c6) (w 0x10ac34c870d0916 0xbc16c86f3037e 0x1c74004870b044e 0x1c3418288870e0a)) (q (w 0x2fc39087170d32 0x3ca0d5c1ab0ae6 0x2cc443e828500b2 0x2a543ba85170afe) (w 0xe241c3812b0e3a 0x1c342d38337072a 0x1c44182814b0d32 0x157427385b083d7))))))) (q (q (q (q (q (q (w 0x9162eb852d07fe 0x1c74122804f0ee9 0x169c2e085bf0a12 0x2fc0d587110d32) (w 0x3a027c1eb04ca 0x1a241fc84430316 0x12342478227072a 0x168427e870b08ce)) (q (w 0x13c2df83810712 0x12cc38887210b82 0x1c3405f85a70e2e 0x1c42027c1ab060a) (w 0x16342a9801708a2 0x1c7416c8a0f0b22 0x1c143858227005e 0x170444385a10702))) (q (q (w 0x1a6438680bf0b4e 0x13c22f81ab060a 0x147200bc7030e42 0xeb4192404f8e1a) (w 0x6ae383818b869e 0x13e00b804f0e16 0x6aa0f5c3ad14cd 0x2438b41ab802e)) (q (w 0x1c2c1b487050c4e 0x5c383804f0356 0x159429040178e42 0x142421585a8809f) (w 0x1c0c02d806108ca 0x13c06781550852 0x13e38e81270ac6 0x54c0e2805b0419)))) (q (q (q (w 0x23d4067870302aa 0xdd431b85eb024e 0x169c14c804f0b66 0x1b7c390830f017e) (w 0x1f5c0ab404f802e 0x1d3403082db05ce 0x9ec1c383348357 0x33c0aa8acb103a)) (q (w 0x6ae0d5823f0652 0x1c440308157123e 0x169c02787050e06 0x49c34c870d017e) (w 0xaca027c0170dbe 0x28f41b4870506aa 0xe841c080c90e2e 0x1b7c386832d009e))) (q (q (w 0x1172027c721002e 0xb456583ed013e 0x257c43e815502a6 0x169c22f88db01ce) (w 0xf62122c305024e 0x1c841fd85b3082e 0x16c0ab80a70e22 0xc5c32287f10e06)) (q (w 0xe54386822f0126 0xe1c22d80e3048a 0x49c53c84a50712 0x5c36f80bf0d32) (w 0xa22122c04f0e0e 0x200402d8157014a 0x1c1c36f83950e1a 0x34c07182450e06))))) (q (q (q (q (w 0x12941c4838708b6 0x49c027870714f2 0x2fc34c80170dbe 0x13e1b189e0802f) (w 0x91600f879b0f91 0xdf41bf881f0c59 0x1c7439e86750122 0x94618b87c70d9e)) (q (w 0x240446680b512c9 0xf400a856f10c2 0x91401ec3df00ea 0x1d6c1d082510ede) (w 0x209205ac23f019e 0xc1418c824586ca 0x2d4122831a84a3 0x15f205ac30504a2))) (q (q (w 0x16d426284d5043a 0x20941b28845019e 0x1c7406486fb0eb6 0x2d605a88090392) (w 0x72617582dd0a2d 0x21aa122c009104d 0xa8c40f4251916a 0x91c5ef86750326)) (q (w 0x1cf446e839d177a 0x2d20c9c7c70d9e 0xf6c244426b92ce 0x9de25984ef020e) (w 0xa8e20b841307e5 0x9dc38e8835104d 0x20243e386cf0e7a 0xb7c37c4277848a)))) (q (q (q (w 0x83c0e5806905e2 0x1b3c3f088cb075e 0x2ef405a83650f8e 0x9dc37d80df03ea) (w 0x2f7c3ad420f8e7a 0x44407f801f0ede 0x1c741228809019e 0x20e2159c73d041e)) (q (w 0x2f7c45281510502 0x91c1b283af1386 0x1bec3e386cf11ba 0x2c6a140c73d04ee) (w 0x84c110809504ea 0x1d6c05a857d0f22 0x1c7427782b30502 0xd5c1228809041e))) (q (q (w 0x2d61d08277061e 0x64c0eb824d0be9 0x2d412287c70d9e 0xc24183831f11ba) (w 0x64e12383650632 0x83e2da80cf016d 0x9144048221863e 0xf400f424d86ca)) (q (w 0x1bec3b7810709d2 0xc5449c87d90e3a 0x20241d087c70d9e 0xd941358791048a) (w 0x8fc05a81930eb6 0x2dc2da40b5849a 0xc6c06782451012 0x209439e8365016a)))))) (q (q (q (q (q (w 0x2de4be86f8816b 0x1902048c3810121 0x5e20c9c80d0216 0xf9a0bcc2270966) (w 0x98c21942458bb6 0x184c172824d8506 0x8fc12d82570ec2 0x9ae3a1853d0d1a)) (q (w 0x1a3412d82570c11 0xa06259843484ef 0x1ada159c3930fad 0x6140dd82dd89e6) (w 0x44c12b825f0c12 0x1d7403d875e85bf 0x1fcc41042eb8742 0x14044d88b450472))) (q (q (w 0x1d54175874485e3 0xc8c438827685d7 0x1d142e382778696 0xc5612b8a6085f7) (w 0x1d1417d8bc50ea9 0xb7e16f8854865f 0xdf63c383518e0a 0x16fc32f84930c91)) (q (w 0x13942b580d105ae 0x16cc51088df02ae 0x26f45708bcf0b6a 0x1d2c350836b03ea) (w 0xd44030875d0b46 0x1d141be8383070a 0x1d8417d8755065a 0xcbc371875f0e92)))) (q (q (q (w 0xea216bc7250e9e 0x120217dc2cb0586 0x15440a3432f895a 0x1c060884712b6) (w 0x82433d80f300c6 0x2a94305802302a2 0x146404385e50bbe 0x20d40b08a330f3e)) (q (w 0x1d2c350809f0ec2 0x2bb444a81c3139a 0x1d2416b81410e4a 0x13bc259848280c7) (w 0x1c1445582050183 0xc6c3aa80cf01ae 0x70c19683091166 0xa1c16389e5112a))) (q (q (w 0x1c9457689cd00c6 0x2d44371874905ae 0x2794196874b0d42 0x92c5768287058e) (w 0x1d244e680630512 0x1fc21bec2d70e4a 0xb1c125837d1442 0x18c143828913ca)) (q (w 0x1a8444a8aed0386 0x1d2439289cd0e96 0x1d6c16b865305ae 0x19d4555872e80c7) (w 0xa9c16bc37115c2 0x1d3a1bec371054f 0x182454e811d1196 0x13cc25580ff0222))))) (q (q (q (q (w 0x103416b87050d6e 0x1d2c392875f0d6e 0x33c08386e30d42 0xb5c38284f30956) (w 0x1d2c35086b7081a 0xb321bfc7250ebe 0xdfc3aa439d8282 0xe44031437f8eb6)) (q (w 0x219c18a437f86fe 0x18c3aa8349138e 0x18a1bfc37f0e8a 0x4f45b443a7938e) (w 0xeb61bf875d023a 0x85c37180a10e09 0x47413a892d0ea6 0x238444d421780c6))) (q (q (w 0x27e442043bf8aba 0x16cc16683110aea 0x1d840bd8a0f077e 0x1d7c485835f0eb6) (w 0x1a844dd82830486 0x5041d0832d0e96 0x5ee16c837f00c6 0x6dc05781d90129)) (q (w 0x1c940bd80cf037a 0x11ac175811d04c6 0x85c1dc82cf06fe 0xb4c03187450686) (w 0xb4c46083a70682 0xd7a057c3410686 0xd041a182d30196 0x2be0318391015e)))) (q (q (q (w 0x1c92065c88900c5 0x2bc3a7823f1366 0x5ee0318b1f04c6 0x32c0bd83ad0dc5) (w 0x1d3439240cb8ec2 0x237c392417b85b2 0x794111870501c2 0xdfc3a780cb00c6)) (q (w 0x7640bd83b883b3 0x1d3c057823f00c6 0xee416c8a4082f7 0x89c057823f03b3) (w 0x5ec37187250196 0x2be031839100c6 0x2382065c1870e5d 0x14bc4ce417b847e))) (q (q (w 0x50418e82431662 0xc444c0867a842f 0x178c10b82cf860e 0x16cc2ba85790e5e) (w 0x137c3ad8761073a 0xcb43a586a10b62 0x1d7c48587250742 0x1d141a686e301ce)) (q (w 0xdfc03180af0692 0x2a942d787d085a7 0x137c4ca42eb81ce 0x242c16982eb0196) (w 0x1d1437180e70ebe 0x2bc1a4834d0e4a 0x1d2c350806306fe 0x17041c483e880c7)))))))) (q (q (q (q (q (q (q (w 0x158c3ad40af8b7e 0xb4e3ba87c28197 0x71422d43118616 0x52c02b89a3024e) (w 0x19243a7437f8192 0x1dd21d3c58307ca 0xe9c2e080af0ed2 0x1a843ad842b06fe)) (q (w 0x1cbc2ee85db0b4e 0x1d2c06585d90ce6 0x1d7403187470ec2 0x32e0c3890b0e4a) (w 0x21f42d7857b1661 0xf544204187908a 0x118c09882650e9e 0x23e423b847d0b3e))) (q (q (w 0x18c3a385a70d42 0x1d2c39785e10eba 0xe9e082894c86ff 0xe9c1d6c3150651) (w 0x1c14082821d074f 0xdfc26284d509c6 0x242c39781870e8a 0x1d6c2ae85630e4a)) (q (w 0x1d2c35080cb0dc6 0xe9a065c0630e8e 0x1cba0c3c705020a 0xdfe1828217842e) (w 0xe9e0de842d0d6d 0x3a1dfc5750ec1 0xee42df816909fa 0xcec1bd81cb071a)))) (q (q (q (w 0xb6413c8443066e 0xe9c1df858d0b16 0x169c3a586a106fe 0x21f411f8305043a) (w 0x1c943ae80630e8e 0x1d2c35082168397 0xdfe0318747060a 0x1d1442281cb0ca5)) (q (w 0x137c262890b030e 0x13542718705043a 0x32c03187470b62 0x3241ba85b2830f) (w 0x1d2c202863706fe 0x16c427184df1216 0x29450341cb8196 0x90c565871b0a1e))) (q (q (w 0x169c18281a711a6 0x2b540538158814b 0xdfe45385d30b26 0x154185830d128d) (w 0x48c4be81550672 0xdd431a862f06fe 0x72c5558577014a 0x138c0c386e30192)) (q (w 0x169c3a586a10b62 0x18c3a387250196 0x8fc4d940a58eba 0x1c144a683ac8197) (w 0x2943ad41878e8a 0x169c567833e814b 0xc2c45e41cb860a 0x18c3a3874b0d42))))) (q (q (q (q (w 0x994325833a867f 0x3c42fd85130616 0x4dc3ab86430056 0x1a841948315017a) (w 0xc3c06785a70e96 0x1c143ae80630e8e 0x1c9444180c90b8e 0x61a078c0a50e92)) (q (w 0x3c426284d5043a 0x1d242e388830e0a 0x3c618780a5019e 0xa1209bc30d1719) (w 0x152a142c0230052 0x384371437f92f2 0xf2c2d08ae9067e 0x16c43ad855d0b6a))) (q (q (w 0x1a84006837f062a 0x1d1c18785a70e96 0x3c41d0875d00c6 0x11c4015847307a2) (w 0x2ba4371433f814a 0xc5411f874f1366 0x1d1c392826501e2 0x11cc1bf833f00c6)) (q (w 0xc5405e83d1014a 0x29423983d106fe 0x13541118186867f 0xfda0c3c705098a) (w 0x26cc03082650312 0x3840c386430e9e 0x2f457486e301ca 0x1d2c350823f062a)))) (q (q (q (w 0x18c3a38725061e 0x29406780f1067e 0x3c442180a481e3 0x21042378a1481e3) (w 0xc5c5328aab0b6a 0x61e50780db01de 0x8b430480770d6d 0x1ec0db81bd030a)) (q (w 0x1b8c0b087490436 0x3b438280cf01ce 0x3c43a2875d014a 0x11840a340778ec2) (w 0xc142d8855d1082 0x18c3a385a7141e 0x1d2c03b800d0eba 0x1d1406d86a101de))) (q (q (w 0x1d3a006c0a501e2 0x155c2e087750842 0x13342d785a10e5e 0x17540b3800d08de) (w 0x283c0c3831900ee 0xc143a586a10ec2 0x169c05280db01de 0x18c3a380f10e8a)) (q (w 0x1ada006c75b0eba 0x2574382407789da 0x33c08681070e8a 0x1d7a052c0630e8e) (w 0x18c3a3884506e2 0x43408387450e0a 0x120a078c831019e 0x1d82052c75f014a)))))) (q (q (q (q (q (w 0x1d5c05284b3017e 0x1d74031874701e2 0xc5443e8744814b 0x3c60318747047e) (w 0x23920a3c5710a95 0x1c9447188cb065e 0x18c3a380a50dc6 0x61c0678486830f)) (q (w 0x235c2e88724830f 0x1a4c26c875b089a 0x3c42a5855b0b62 0x44c07f83dd0e8a) (w 0x1d2c3508487019e 0x1d7c0c387050b4e 0x1d7405286e307b6 0x1f5a078c0630e8e))) (q (q (w 0xc6c1b28acf070e 0x5543a2805d060a 0x33c08981c502a6 0x1d1c09387050d42) (w 0xcbc3ab84ab00c6 0x1b8c0c3875f01e2 0x2963b083db014a 0x3c60cf819b02a5)) (q (w 0x7420c3c2df0e89 0x62609181c70a0e 0x59c33383a310f9 0xd44038419f8af6) (w 0x13142da875f06d6 0x2943af800d0eaa 0x1d7c00687550e9e 0x716256848280e3)))) (q (q (q (w 0x2112169c16705a5 0x1d7c0318747041e 0x1d3c03b80a4841f 0x1c4024874880ef) (w 0x2c1c0c3870485bf 0x83c3a282df0dc6 0x1d6c3a78077089a 0x61e0fb88ee80ef)) (q (w 0x62203bc0770ebd 0x1d7a0c4c1ef0712 0x1dc0f7c755001a 0x7de400833a80ef) (w 0x113c19488010195 0x2c1c06780d101ba 0x34603088e3143a 0x55c11f869f1365))) (q (q (w 0x33c06e81950652 0x161413f40dd80c2 0x14644d982870c56 0x2d142df83330eea) (w 0x13f43b085b10b86 0x47c3ab84ad094e 0x5540cd811d024e 0x1a8406e88df03ce)) (q (w 0x1b8c06885a700c2 0x1d1403887490092 0x1d1c03b874f06e2 0x3763a5875d00c6) (w 0x49c3ab84ad12e5 0x3744ec83d7019e 0x18c3a3874b01a2 0x1d1402486e30e9e))))) (q (q (q (q (w 0x1c43a4807706e2 0x7bc382875f0e4a 0x34052875480c7 0x18a038c75f0e9e) (w 0x343aa807105ba 0x11442c9400d8ebe 0x1c611f8a8880c7 0x1de3b1809b0ee5)) (q (w 0x26e402816d0f15 0x249a02bc0570ded 0x131c23a40a58426 0x7c4102873281a3) (w 0x1754096851681bb 0xf1447b83d882db 0x83e4be82bc83df 0x84e11c8b450815))) (q (q (w 0x1db213fcb1d0e0d 0x200456042dd8ac6 0xb7e2d583890eea 0x1cca18ac3990019) (w 0x170a19dcb450472 0x7ba19fc5a30a1a 0xfe4013809f1116 0x1db432383e51142)) (q (w 0x2832013c44d0bb6 0x2d4c349435189b2 0x2afc0b2437f8992 0xda42dc85690ac2) (w 0xe364ad867e82cb 0xe663b2823b0eed 0x27721d1c0a71121 0x2cfc39443a7913e)))) (q (q (q (w 0x9d613a8094875b 0xc0a1dfc20311dd 0x204419543d786d2 0xfae5758b6c87cf) (w 0x6c1e743ed869e 0x321f7c01d002a 0xa6c195425584aa 0xd3c5748aeb0982)) (q (w 0x116429686868537 0xcc42e085a114ae 0x1cea198c5a70666 0x14721f8c50710ee) (w 0x21bc017440b86ca 0x1ec41b89fd0ab6 0x164c161858a8827 0x28cc0ea85b48587))) (q (q (w 0x158c2ae820503e2 0x1bfc11985b3075e 0x1b8417986950dd6 0x21fc00641d58df6) (w 0x105e11d86fa8467 0x7e437d44218dfe 0x1bfc34a86eb03d2 0x23d40ba80b283d3)) (q (w 0x1a5437588350dca 0x156c210800d0d5e 0x7a41d782d90dc2 0x28f20bac6ff0b66) (w 0x14d443041e98706 0x1e431e81bd0c02 0x5bc456876f0f92 0x156c0f481750dbe))))))) (q (q (q (q (q (q (w 0x1bac2da85b3098a 0x1bfc210800d0d5e 0x6b43e4865482eb 0x1b7c372876f09de) (w 0xe841b5844102de 0x108400686ff0d5e 0x16641d7417582ea 0x19e0f480670606)) (q (w 0x320bac1d502e9 0x96c00641d591ea 0x15941c1c54b0607 0xbbc03144218ab6) (w 0xeee1cb83ba85df 0x1ba2213c2c70df1 0x97c31e442982ea 0xa1409b85f4885f))) (q (q (w 0x21e0438684826f 0x14a2142c3cd0a95 0x434242415f82be 0x10ce4e0800c8863) (w 0x18ea0ccc1990ee1 0x49c38c443589de 0x2ba432044418dbe 0xd3c0e98881088b)) (q (w 0x10c41ef83cc83a7 0xd3c0848ae915d6 0x10c621a800c8213 0x15b2154c2a90a61) (w 0x30a21ac5cd0d02 0x22640688ae50b9e 0xff42d187f30676 0x27ca061c4610a02)))) (q (q (q (w 0xb2c08d40d1839e 0xa4400641cf8592 0x1ddc05a87a88523 0x9461b782508593) (w 0x28a165c76f08f5 0xf441c1433b817e 0x16c423e83730ab6 0x202427180e110ae)) (q (w 0xff606a893c8707 0xdc06784230379 0x3412d89210a96 0x202451d84d5015a) (w 0xcd2211c55b0e7a 0xbf421d444f85be 0x108c006875304b6 0x20dc2ad87e1015a))) (q (q (w 0x1ea41c1871d1476 0xbf639e88090192 0x3412d827d1241 0x20242d885b5015a) (w 0x15f212dc7e10e7a 0xccc0d5427d8596 0x232a0d5c5a70712 0xfdc23684730662)) (q (w 0x17042b9854f07c6 0x32413182670356 0xb2e03086910b4e 0xa1c00c829d0b65) (w 0xb2c00cc0611366 0x131413e800d0fc2 0x209c17e822304b6 0x1f1c36783830e3a))))) (q (q (q (q (w 0x202406487a90e7a 0x9f61b9885684b7 0x2bac192847b0e3a 0xa7606487a90692) (w 0xa74165c8930019 0x1ea412d87910692 0xe8a12dc8090192 0x24fc46f829d87ca)) (q (w 0x96c41242fd80c2 0xcc614d87a884b7 0x1e421c1c10512a5 0x1b3c0ea81651762) (w 0x209437d83830f8e 0x1bea0b2c6fb0662 0xe0c47a429b8536 0xe0e1b488568663))) (q (q (w 0x9041f283f90fc1 0x218c5da87910b4e 0x27c0538289047e 0xe0c38e8209020a) (w 0x70c2e682450c16 0x23cc5688a650bba 0x23743df886b0b2a 0x24198800d06d2)) (q (w 0x1f1c367829b0f52 0x59441286fb0e7a 0x208c04fc80904b6 0x90617f800c82cb) (w 0x32122c25d0019 0xaec006425984b2 0x97615a800c84b7 0x3214dc56f0019)))) (q (q (q (w 0xadc006407980f2 0xade15c800c856b 0x32149c2930019 0xaac006407580ea) (w 0xa3e147800c8557 0x32039c0730019 0x4e4006402f805e 0xae633e800c8273)) (q (w 0x3215dc6f30019 0xa644e642ff8cb6 0xe0e3c4800c8663 0x32211c8cf0019) (w 0x1e84006443b8c2e 0x11663b7800c88a7 0x3222ec2990ca5 0x2d2400644658cc6))) (q (q (w 0x11c6501800c88db 0x3223ac29913b5 0x165c00643c18782 0x98614c826088f7) (w 0x320d6c1ad0019 0x85400644818f1e 0x1236439800c842b 0x3201ec03d0019)) (q (w 0x1f24006448f8c76 0x124e49b800c8923 0x6ea0adc15b0019 0xcc00641bb8532) (w 0x51e14c81468067 0x3214cc85d0019 0x74c00644138826 0x74e2358164801b)))))) (q (q (q (q (q (w 0x18f224dc10d0165 0x6c00a84a7811e 0x118c06c8476802b 0x5600e801481b3) (w 0x130637780c90fb5 0x134e37f80c91019 0x1e421ebc59907ad 0x17417c44db860a)) (q (w 0xb0446f815912fa 0xbe61b488f280bb 0xa7e55f829f0d25 0x203c26281130955) (w 0x13a62b088370b62 0x184a275c10103a9 0x44c07f877d051a 0x10ca146c0cf0222))) (q (q (w 0x1234388443384aa 0x13e652f8774891b 0x211228cca510271 0xc1c18c4521826e) (w 0x1aac41045278486 0x81445545298d1e 0x89c09c420583e2 0x2aac3f7872e8273)) (q (w 0x14c64598a6500fa 0xa0c48782650e11 0x3bc18989170dbe 0x2e443482eb1662) (w 0x157438c872f0e06 0x20dc581857b0fe6 0x1a6426a837f1476 0x1c2c50781410e1a)))) (q (q (q (w 0x1c8438e87230012 0x14e41db81768173 0x1c6428a813b0962 0xbc00b82bb0482) (w 0x1c2c09c82270e12 0x2e4391800900f6 0x1c8438f871d17b2 0x143c199839281df)) (q (w 0x69c43e82431596 0x504182842b0396 0x15742ba839c8273 0x85c2bc82ce8277) (w 0x1cbc2f182eb073a 0x39c48581390276 0x1c0c29880ef0dbe 0x24507870d0d32))) (q (q (w 0x1c8438f871d0e46 0x62c38540b98172 0x3be05c87070012 0x4e605c81eb0e0d) (w 0x82404084550b1d 0x10140e186110d16 0x2a7c1d785b90bb2 0xbb4532807d1556)) (q (w 0x4e203ec56506d2 0x3bc03e870b069e 0x1c74390870d0dbe 0x20da03ec0b90e0e) (w 0x3be390871d0aca 0x1cbc09cc52f1469 0x15d450784cd1082 0x24d433487230b62))))) (q (q (q (q (w 0x1c2417485a713de 0x1c3434c83490e06 0x1f4064870b0aca 0x1c7c38e80b90e0e) (w 0x4e44f8413b8e42 0x1334507872f13de 0x1a6449a85750e06 0x15942d885a30e1a)) (q (w 0x1c7c390807d0e3a 0x4e417487028273 0x173432e41398e3a 0xe4c00c838b0aea) (w 0x1c0c131863f059a 0x133409c8709163e 0x1a642d185b1141e 0x4ec07785650e1a))) (q (q (w 0x1c7403e80c90e16 0x1f639187210e3e 0x1f405c81d50e0d 0x33c19082b081df) (w 0x135405c870701de 0x11441fd40ef8e42 0xfec01689e88273 0xbd4053874d13ca)) (q (w 0x237c1fe891f0fae 0x1b7c215871100c2 0x22e40778703019e 0xc0c16581d50e12) (w 0x1c1c3868699140a 0x24385871f0b46 0x1f405c871d0e46 0x454575808e80fb)))) (q (q (q (w 0x241443383250dbe 0x2ca053c07d0e2e 0x4340808115011e 0x29e053870a811f) (w 0xd54059c2931449 0x754190810d011e 0x1c2c053807d0e2e 0x29c11d8720814f)) (q (w 0x1c62053c70b0e3a 0x1acc00b8a75095e 0x1f438b871f0e46 0xc240a885f48173) (w 0x12d45de80ef8046 0x8fc144825517be 0x1c1c03e870d0d32 0x1c74179822d014e))) (q (q (w 0xa2209dc70b0e06 0x2f7c25a8bbd01de 0x18429040ef848e 0xa1c38487110b76) (w 0xa4c11e826304e6 0x1c74179813b01de 0x1c3434c822d0e06 0x29c383814100fa)) (q (w 0x256c312413b8e16 0x1c741798aed112a 0x2f430a84930ab6 0x1c3434c83170bea) (w 0x92c121807d0e2e 0x20402f891082a3 0x70c0b382090c3a 0xebc184860f100e))))))))) (q (q (q (q (q (q (q (q (w 0x2aac422831b154a 0x1a6439085bb15da 0x1c2c05387070e1a 0x92c121813b02a2) (w 0x1c1c38e82f30e22 0x1c2209dc70b014e 0x26ac08e869f068a 0x546131870d1196)) (q (w 0x225459882c71071 0x54418b80d315da 0x52c0308357050e 0x92c38686990276) (w 0x1c1c38e82f30e22 0x4ee381870b014e 0x1c5c39085bb0441 0x29c383813b00fa))) (q (q (w 0x1c841ad85b28277 0x1c2c053813b138a 0xb9429380ee814f 0x1cec33b40ef86c2) (w 0x1c7c2d185c28277 0x1c5c080885082a3 0x256c388417780fa 0x1c0c38e856505d2)) (q (w 0x26cc1c889328317 0x31c43e86df0e12 0x1f438b80cf01f6 0x155439141cb814e) (w 0x1da410781c10cbe 0x1a6443e88cb11be 0x1d3415f80a70742 0x12dc4b941c19366)))) (q (q (q (w 0xf620f5c347027e 0x7943228b110a56 0x28741dc80931002 0x7ac384835304ca) (w 0xb6413181c101c6 0x1b7c3a689b300c2 0x1f438b870d0d32 0x1c1c05381cb017a)) (q (w 0x95412286150606 0x1c4411f818b0e06 0xd3409a83428127 0x72c04980b90e12) (w 0x18541818707014e 0x62c3818255048a 0x2002049c711047e 0x46c28386df034e))) (q (q (w 0x1c2404b85c30172 0xdec1c886c10e46 0x1c1c05e81cb0126 0xc0c12a87030c2a) (w 0x29c386823f048a 0x8f2049c7110316 0x277c38b40b98526 0x1aca049c09300fa)) (q (w 0x24e049818b0536 0x62e38f85a30e45 0x1f5c25483e30745 0x1c6448f811d095a) (w 0x5c21581591196 0x75438e8709019e 0x1c8c1d08699140a 0x29c02486df00c2))))) (q (q (q (q (w 0x1f438b87110e3e 0x254200bc18b0126 0x6ac2208151095a 0x95c08e89c70e12) (w 0x1a6406781771196 0x1b7c38183a10e1a 0x29c03e87170092 0x1c720a8c7110e3e)) (q (w 0x544194823f1512 0x1c0c36f80170032 0x1c5c05380490e22 0x1c8c0c5809300fa) (w 0x45c11f81ca802f 0x2f6414d84930a96 0x1fa438884b30e06 0x1acc38e84ed0956))) (q (q (w 0x1c5c00b870707b6 0x1c840c5809300fa 0xafc160811a802f 0x5da03ec1cf0b1a) (w 0x2bac4d6804d0b6e 0xd2416588270aca 0x88c00b4093905a 0x237c0cd8016814f)) (q (w 0x23a08bc0cf0226 0x54647f83550466 0x1b220bbc1f5137d 0xf5a0c5c34f15d2) (w 0x203a0cdc2f913c6 0x29ac06781ab893e 0x1e5c0cd830303aa 0x20b43e986db04d6)))) (q (q (q (w 0xa34194419b8e86 0x75c00b880f0606 0x66c38089bd0192 0x2d3a0cdc743105a) (w 0x1e5c3a8861313de 0x26b4274825704be 0x1a4c00b84490652 0x2adc174863f0cd2)) (q (w 0x1f4c36d88270aca 0x66c3d7882d0e86 0x62c3d741c183aa 0x2adc33c419b8336) (w 0x209c416804d002e 0x33c47187e68397 0x66c38087430382 0x5c08981aa83d7))) (q (q (w 0x33c0e5832103d6 0x20b40cd87010382 0x184417e820c8337 0x6ae28885130c9e) (w 0x48c0d585bd0065 0x18446588df07fa 0x2724407822d0fce 0x66c3e986db0226)) (q (w 0x1d0c3808827002e 0xc0a0d5c3a10f2e 0x1f9c194823f1512 0x6ac38088270e86) (w 0xd5411d86788357 0x70641688270f5e 0xca411f874d0fcd 0x6ac067803305d2)))))) (q (q (q (q (q (w 0x1c0441380170382 0x24c3f541ab8e86 0x203c11d846c8127 0x6ac04987af0192) (w 0x5c4168701104e 0xb9411f82a08127 0x75419482f906d2 0x4140a5819b105a)) (q (w 0x66e3a180170126 0x66c3d7834f0099 0xc0a026c0170126 0x209c416804d11d2) (w 0x184c22989de8127 0x24c1c788e9035a 0x66e416804d104e 0x203c27180e11241))) (q (q (w 0x62c38080930336 0x209a049c04d105a 0x1ebc3e986db0d2e 0x62e026882d0126) (w 0x9ac3808bcf104d 0x24c3d7818b0f2e 0x1363a1882d009a 0x1b6c1b882a7104d)) (q (w 0x24e026877d0fa6 0x20b20c5c0ed1131 0x2f6401940938126 0x5c026877d104e) (w 0x66e29888268067 0x6ae3d780331059 0x7c421341c18126 0xa8457685050506)))) (q (q (q (w 0x91c0a586db075e 0xb94026877d06c2 0x72e04988270382 0x7ae137828f0479) (w 0x5c22c8ae30c25 0xe8402688d08413 0x20b4298880e841f 0x1df43e986db007a)) (q (w 0x41c1048245009a 0x1b6c4168531101e 0x1343be83a10fa6 0x72c00b820f104e) (w 0x72e0e080930f2e 0x131427783bf0fcd 0x826064880f104e 0xbcc1d781e50875))) (q (q (w 0xa34104820f104e 0x5c104c0c9101e 0xd84531882c841f 0x72c3808827041e) (w 0x1343be80930382 0x70627780168127 0x7ba049c0930e85 0x2afc4ad89230ac6)) (q (w 0x4dc13c827b0182 0x1b6c1be8aab002e 0x92c0a581410fa6 0x33c18283190486) (w 0x1df404982a9108a 0x209c3a1846b009a 0x66c40740c18fce 0xaa43e986db0182))))) (q (q (q (q (w 0x20b4026877d0e86 0x4de154882c8183 0x28041ca419b8632 0x72e121826510fa) (w 0x34c08f8acb0639 0xc6a107c3050282 0x1df41828137826e 0x6aa10bc093009a)) (q (w 0x24c36d8317113a 0x1df4060870101be 0x175410b819b009a 0x1b6c0d381cb041e) (w 0x1343be83050fa6 0x1d0c06087010126 0x80456a81588337 0x1df45ec882c8357))) (q (q (w 0x1eba107c827009a 0x8bc2e582090066 0x71440c8127072a 0x33c06f801709de) (w 0xc6442283a50052 0x24c18287d30db6 0x203c0cd80c10e02 0x1343be82a9041e)) (q (w 0x39c09b4033905a 0x1343be83050066 0xce06087010126 0x16ea026c107002d) (w 0x87400b40938862 0x34448f8a9a8183 0x2fc39c41078282 0x66e09a8b28826f)))) (q (q (q (w 0x44c190849f0e6d 0x277c39b4209819e 0x16c4394855b0146 0x13743958503138e) (w 0x1a7439689bd1546 0x824194420f8e7e 0x826370820f002e 0x6ea033c36900cd)) (q (w 0x258441b41bb89e6 0x61400d81bb0e6e 0xb5412f8bb9002e 0x6ee10483210606) (w 0xca104c79b0921 0x5a0ddc7410376 0x3fc3ef41138226 0x1e2c0b08790841f))) (q (q (w 0xec39542178efe 0x8860a089ce843b 0x1dea117c21d0f55 0xcc43d4426b8732) (w 0x231c3bb426f85ca 0x11343f242798ed6 0x1dec54b874084f7 0x209403d8808851b)) (q (w 0x10fc39f428f8eee 0x1cb434e8886854f 0xac62b287768553 0x1eb215fcbd91011) (w 0x9ea167c76516f2 0xa3a13dc591126a 0xa3e04f8777016a 0x1cda175c4c10f39))))))) (q (q (q (q (q (q (w 0x130a176c72b0192 0x37c3b842fd8a12 0x134c3d6431381c2 0x37c0e081c4862f) (w 0x13b44574321819e 0x11ec00d85fc8663 0xdbc00b822308b2 0x1ef439a422386e2)) (q (w 0xdac00b4343869a 0xd1626284ef0b6a 0x2dc21adc09f0591 0x2fc3ca438b8ad6) (w 0xd3c193438f902e 0x2e4c00b4399821a 0x204411e8638873b 0xefe1818bb48747))) (q (q (w 0x2db21ebc1bd002d 0x1b2c01943d98466 0xf661ec834f084f 0x24d2209c413002d) (w 0x15a42d844318aea 0x131c061443b89be 0xe840f184128187 0x11061b28ae08827)) (q (w 0xbec163883b05ed 0xde445286611072 0x7fc1798aed112a 0x12b424742c786ca) (w 0x260a176c3a105da 0x1ca408e814b061e 0x12ec25e8497024e 0xdec1d082ed0e72)))) (q (q (q (w 0x16d426285b30aca 0x5041638441002e 0xbb62008365157e 0x1b0c58483210d8d) (w 0x13ec24a42f78282 0xb8c2c4865f07f6 0x5540f682ed0752 0x172c012802d02b2)) (q (w 0xc7c422883d060e 0x12ec25e81ff0636 0x16cc2b283a50b6a 0xd9455f8141058e) (w 0x19ec50a40258802 0x7b441c87f11672 0x10041d483ab05c6 0xbdc07184bd03fe))) (q (q (w 0x5042da84bb004a 0xbb40648365157e 0x2d444a872c804b 0xf0a0f6c3650406) (w 0x83e107845908f6 0xfcc1d785890b65 0xd9410787b103ca 0x7b427783c5078e)) (q (w 0x7b65ec80c90f76 0xb0412786190e65 0xebc484831f12fa 0x7d406f8bcf0456) (w 0xd940ff81ed002e 0x1f1c00580050d62 0x7e40ad8016800b 0xea41d7838503ca))))) (q (q (q (q (w 0x15942da84c50452 0x6641b285b303d2 0x1eec36183a10b92 0x2340ba835b101a) (w 0x1ad43b8400b8742 0x17240cc408d86ca 0x1e7c1d5415b8742 0x7a451088a51072)) (q (w 0x234005815b0e6e 0xcc36187bb101a 0x2360f187708017 0xca0f4c2d904b5) (w 0x2c1d0835b02c2 0x1141ca86a882c3 0x35c42041ed8086 0x3fc32040d781d2))) (q (q (w 0x91401e40e98222 0x3a410486410742 0xd841b2845909a6 0x203201ec363002e) (w 0x2b8c320800904a6 0xcc00b84591642 0xec40b0882883f3 0x6f2107c36506c6)) (q (w 0x83c4ee8079067a 0xf41b084591642 0x20941798363002e 0x223418781db06ca) (w 0xd8401e81f90f2a 0x5201ec36306ca 0xb8c05b41bd8536 0xebc0ff80690456)))) (q (q (q (w 0xf402781f501be 0x2d41638730809f 0x17540e44069800a 0x25f4027830700ba) (w 0x20f43fb83af15f2 0x1406f81f50456 0x195a027c03d074a 0x2aac2da85b30ac6)) (q (w 0x14034804f004a 0x9605a803d0192 0x22c427806501e9 0x2d40ff8aab1162) (w 0x2afc45489af0582 0x1401282031092 0x963a08005807a 0x1952027c03d1162))) (q (q (w 0x1164074847b0412 0xde400287cf01de 0x5c277889503ca 0x2c01e802514b6) (w 0x1605a804f0192 0x66a012c0a5002d 0x2c3d1404f81f6 0x196004800a80bb)) (q (w 0x8d2034c0b105a1 0x86402e408b8b3a 0x2c612a81ea814b 0x2f7205ac389038d) (w 0x9544ef40b78b4a 0x3be2d5891e81d3 0x24a07acad70b75 0x44027409388ba)))))) (q (q (q (q (q (w 0x13e1c389b48023 0x29f2057c5ab015d 0x20f422d419b8b5a 0x72629487d6838f) (w 0x5a0c2c185002d 0x60400b41a5834a 0x60e0c180168303 0x5a0edc4f3002d)) (q (w 0x41400b407980f2 0x3f607e8016820b 0x5a07fc0ff002d 0x86c00b40f781ee) (w 0x7fe10f801683d7 0x5a087c10f002d 0x40c00b41118222 0x1d603a80168207))) (q (q (w 0x5a039c073002d 0x13c400b42038422 0x6de0db80168413 0x5a0dcc1b9002d) (w 0x3f43144017836a 0x5ec48e41b5821e 0x614314417b8b62 0x12a40f081dc841f)) (q (w 0x1340e0848883bb 0x3fc088862883c3 0x2aac2b1891a8423 0x1ab425d87ad0b66) (w 0x16d43d642198f32 0x1341eb42198432 0x30403984c500ba 0xdf440385b50a62)))) (q (q (q (w 0x1eb43cc86ad1556 0x4bc51881bf012a 0x17fc10c8497023a 0xc6c2cf830902ce) (w 0x91c1258243154a 0x5043cc86ad063e 0x20c2097c32d0296 0x1742628167809a)) (q (w 0x1eb41be85310b6a 0x4bc3d287990d5a 0x4bc422877e825f 0x6fe0e08482825f) (w 0x1ab425987ad06fa 0x4be09780cf0f32 0x1ab43d6837d0075 0x248a10cc7ab0f32))) (q (q (w 0x4ba011c02b0046 0x14c43d6412f8432 0x1e64356812f00ba 0x6fe02681be825f) (w 0xaac1af421b8966 0x4bc3d4421f8372 0x1e74547803a825f 0x8a609786e90f56)) (q (w 0x144423c86651349 0x22fc4c3824b0b3e 0x1eb2115c3a501ce 0x1eb211ac55b0b66) (w 0x2914328820d0d06 0x8ac3bf860f11be 0x39c29387cd154a 0x1ba43cc86ad00ba))))) (q (q (q (q (w 0x4bc114830f06ae 0x8ae11f89de841b 0x704255424f863e 0x93c06780df04a7) (w 0x8a409786e9041a 0x1cc0dc412f846a 0x8a600a86d0841b 0x10a406485b10f59)) (q (w 0x50e2568142846b 0x2a155c3ef0a9d 0x1caa005c1750192 0x11fc587412f825e) (w 0xb060c281b682eb 0x7d40bb8bd70e79 0xa8641a82a0858f 0xd343468aeb0889))) (q (q (w 0x91c4a1828285a3 0xd3417482d10ef6 0x40c1eb42e38e82 0x143b942ed80ea) (w 0x41419542f78f4a 0xc6e258881685f7 0x14941f2850108ad 0x1fcc10943218c92)) (q (w 0x7fc15d83ba8427 0x68218ac3150406 0x17bc0ac817f0132 0x11dc4fd875103e6) (w 0x15742b181e71216 0x26627180e10b62 0xe4c17a82651485 0x128433b80ae82b3)))) (q (q (q (w 0x247c0a9417f8e76 0x9944204153838e 0x74419a8a130a16 0x6861c4891f016a) (w 0x71e02d881d03ed 0x7ce0ed807907ad 0x7de173829f0ed9 0x1db4420811f1685)) (q (w 0x13242808212823f 0x19a44f7811e8427 0x2dfc4f8411f83ee 0x1cbc08f82db04ce) (w 0x13c043411f8b4e 0x24ac27c87f4809f 0x13c14340878ed2 0x53c227404f9002))) (q (q (w 0x13e043804f1002 0x149410084ff0391 0x249422688ef07a6 0x1e9c28788ca810f) (w 0xa7e030893e83ef 0x66e07383050336 0x7ee0fd80d10dd9 0x232c46f81210391)) (q (w 0x1fcc36e41c98ed2 0xcec26b87c5123a 0x28605080df0282 0xe2a10fc183043d) (w 0xf453485b5157e 0xcee08784a685cf 0x141648a850ed5 0x414436832a867b)))))))) (q (q (q (q (q (q (w 0xd861ec86fc86b7 0x24fa18ac34d0629 0x1caa0cbc127032e 0xdc449d42198432) (w 0xd8e3b2822f0f5a 0xd9607684d71239 0x18e219dc0fd0675 0x121a081c10301ee)) (q (w 0x53448c438783b6 0x8cc222414d823a 0x188a1c5c481069e 0x18e2085c0fb0216) (w 0x6941af43958222 0xea60ed89d6834b 0xc140e581a705a5 0x5f438742d38b46))) (q (q (w 0x5f62ec88410c0e 0x1ca21d5c1bb0779 0xec639b86e1178a 0xeee2d587750b85) (w 0x18a20eec1dd0945 0x444318408f811e 0x5141af43bd81fe 0xe6e1488a310736)) (q (w 0xf5c0db8075041d 0xe5607f8394841f 0xf6607f81110c81 0xa0607d81350501) (w 0x1e54030842b0589 0x5b21f9c7cf0fca 0x98c159416d8256 0xe4416683470af2)))) (q (q (q (w 0x18a159c32d0742 0x60413a406385ea 0xaec1dc4181868e 0x1cc0c183530d82) (w 0x29c0e083d7036e 0x1e6455382cc84eb 0x79c3b644018d5a 0x11064ec883d0856)) (q (w 0x2772222c5a302a5 0x27c3bb444980f2 0x9640878328889f 0xf5c03c86a284b3) (w 0x5f405a870e88af 0x87c15d44599082 0x1dd4133811a843f 0x11b604b860488b7))) (q (q (w 0x36e18480db0639 0xc263b1834f0559 0x4c6132830b0261 0xc263bf83090dcd) (w 0x1ccc02d82f51221 0x4c42ea405b8c3a 0x7cc45641318bc2 0xa440d282b488ef)) (q (w 0x7fc15d86c1012a 0x7cc35141a58406 0xe5c48380948523 0x1c9a0ffc20303fe) (w 0xfda0a8c72b02a2 0x99c19a420380b2 0x36006877a84cf 0x4f40088af70069))))) (q (q (q (q (w 0xf0a008c34d095e 0x26b443381150466 0xeac39340358692 0x1fa2119c14b08d6) (w 0x61438942b5895a 0x29c3938113036e 0xb2a119c2330382 0x52c39381bb1772)) (q (w 0x6b400e860c8757 0x16ca00ec4ad0662 0x3a42ad85b101e2 0x1ce409381ad0c1a) (w 0x23a439484eb003a 0x1cf411983ab0e4e 0x1a3c2ae8062803b 0xd443b586ab004e))) (q (q (w 0xdfc21580bf0312 0x19c40af40f18d4a 0xf9434785dd0402 0x12dc067848482bf) (w 0x285c0af848b127e 0x1aac2268a1d07a2 0x3c43b58061124a 0x3c611087630296)) (q (w 0x9d43eb85651411 0x24fc0ab80cf123e 0x18415a8773024e 0x52c1d0842b0ed6) (w 0x70411087630d4a 0x3c63bb80f10066 0x57e26e81870ed5 0x61e25683310da9)))) (q (q (q (w 0x24fc0ab81950b69 0x1dca0cbc127032e 0x1dac0308197030e 0x1d8c078877702be) (w 0x44c1d484aa81e3 0x1edc29189ae82bf 0x1594174863f11d6 0xdfc215818903aa)) (q (w 0x231c3c242018b46 0x752100c20103aa 0x80401942338226 0x27d20afc11302be) (w 0x44c05381b7030a 0x28243eb42018382 0x1041438a39008a 0x48424b40418712))) (q (q (w 0xeb43c6806313ca 0x12f42e180410f0a 0x15e420886570976 0x16f42b288eb0862) (w 0x25c417489350c7e 0x71410082330066 0x11ac089815f0382 0x3a41e640458742)) (q (w 0x13ac2ad854b0926 0x13745dc85b10606 0x1ff400980e88243 0x1840cb415f83aa) (w 0x7143f088130403 0x57c1b985b5098a 0x1db409382668753 0x27640f387750f6a)))))) (q (q (q (q (w 0x176c1d480cf107a 0x16d45688ae109ca 0x4842d1815f06e6 0x10ca0afc0330f22) (w 0xcc41e782b502ea 0x5d60a584ad0286 0xfdc131802d1365 0x184116823d058a)) (q (w 0x1f7430d868f0526 0x1262016c1e713b2 0xf8402a81c708ce 0x15609388cb02aa) (w 0xc0c08a81750059 0x145c2ee8055019e 0x33c41e89d903ce 0x13ac2d1842b03aa))) (q (q (w 0x45c2d9402d91d2 0x156c07441178b62 0x1e1408a8631022e 0x23a4275802d03aa) (w 0x114019812102be 0x1f8a016c01d01e2 0x208c2b282e912b6 0x20fa078c233008b)) (q (w 0x70405381b7030a 0x208a078c11301e2 0xca208bc7e31616 0x208c174874d047e) (w 0x3a2090c7e303aa 0x5d627b815f88a6 0x12b40a1833107dd 0xa7c40a81010296)))) (q (q (w 0x45c3f18121019e 0xb43bc879301e2 0x2d9c5b1401d803a 0xa4400402d8702) (w 0xcfc19a830d067a 0x1840938915127e 0x70415a876b05ee 0xe041b58977005a)) (w 0x1d8c13581510a3a 0xb6019814b0eca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,4362510361),(4,8523522113),(5,116558434132033),(6,7859182254249312944172),(7,8191345279406278180960),(8,968391030826524825),(9,15906545776),(10,13691453505),(11,720660612707876892),(12,4612014805941949349913),(13,1671315),(14,64382421157415311527804953),(15,89070240825456),(16,7969961783585560518709),(17,508960089105932293),(18,95668316930076),(19,1393950400152250771268359146093710458164068358),(22,4320628669565657569674966979739673),(23,435803255473469442647319289900),(24,7099135544145080955622219556569110),(25,126),(26,7859182270745812688940),(27,129756600500365),(29,7084094713189988900892),(30,4362575925),(31,89070240825351),(32,95043005525489203464662585027091748040117252723539993),(34,563015930628907049),(36,117110941851801),(37,4685981954812607651913),(38,117108257234972),(39,28725317155916103283228776827395524007877732823608817776968005870167621943300),(41,508929300297293829),(42,54168434367990068858969008928817618964),(43,64683139731604748190015512),(45,970579144946597796880591298566),(46,14228652116),(49,508966136420048913),(50,14228119617),(51,38388006895668355785924614),(52,1712269),(53,10201669764),(56,6087934491217239547929),(57,79724055724060),(58,77524495597596),(59,64684246774943251159588916),(60,112709404557340),(61,8154023897059201384501),(62,508966135212187695),(67,84566322259475416631715851355914291452246656358227974),(69,54429516849174),(70,7822230203911763558429),(71,64382384259443911017250948),(72,38385830035749170777071622),(73,7969952812122715430965),(74,11678236816),(76,2576175538828874136783644426182662),(77,64685353588594872987426900),(78,6678460028590267531288),(79,116560380239984),(80,172883548936877187602094079603465131180036),(81,2454411748404514850545819638243334),(82,116560380502100),(83,106113677393948),(86,4021719004379605180441),(87,105785695184723516622290999),(88,100617059328044),(89,100616321130540),(90,69822679605275),(91,4686017983609291030550),(92,91270472294444),(95,572023679639806007),(96,88520954478620),(97,38387859393790404322828294),(100,5704785945),(101,743134073442320409),(104,52230493741087),(107,2150158270166174214993048353546246),(108,50583239368723),(109,46732801245203),(110,14462684238689358585862),(116,129756667600940),(119,69822679621663),(122,66498004349188966390931509),(123,84122639949852),(124,815240603264786556),(126,99515802738716),(127,117107988783132),(129,729667262273749020),(130,99516071190556),(131,38387564173814434376359967),(132,972883634532065364),(133,7859123712403906404404),(135,99515802624028),(136,117107988668444),(137,117110136283164),(141,34088551882790),(143,11419330881028032440698202443908332659660655108102),(151,105557411725365),(152,65965332828105317152397008694216278020),(153,10256777044239291965458),(155,7895778487227327635496),(156,508946894630821896),(157,1580788759987879942),(160,974901),(162,117658147291287),(163,112163340714029),(164,117659959255191),(166,532374062890185492306837299221),(169,2576158202529614554759689821929492),(172,1260081947401344600522924795559505173709635588),(173,116553870221364),(174,99508755431452),(175,14295523372),(176,14228070465),(177,1753287),(178,14228562032),(179,990910129816936476),(181,815235105370243096),(182,1764733060227308270370662765346820),(183,7858997604460198592536),(186,959366236432433196),(187,508942495040905241),(188,64382421166437909448949856),(189,4612100396326444245012),(190,1182062011298803646117557730067826436697276420),(191,11602063196712532487031514525514013549400858689542),(192,57430728638166278975127580),(193,10671579164),(194,10403078172),(195,968391029953396788),(196,572010482681241625),(197,436899197338689565),(198,7821982483389450985517),(201,5977434212548297588820),(203,4612077861833485262856),(204,140751716122676),(205,215427258944540923551386116102),(207,973048679308403792887886921734),(208,1416257952160768319458796483308908634087407620),(209,68726724927517),(210,1062955625736405020),(211,247727119315181573),(212,247727119583649812),(213,4169450602746106511377),(214,117110136152108),(215,14967029918),(216,414377898519330841),(217,1958062),(218,7084364964907463475228),(219,990879889287708700),(220,990879889287643164),(221,833265447067197480),(222,130302328971308),(223,972894627768827932),(224,121510329843740),(226,990910129816895584),(228,84565499897160082760525930583794818567671381965717508),(229,247727119315263513),(231,61026586763311),(233,12147621973),(234,12147916844),(235,4612122903328390979609),(236,58337681387916814797053988),(237,121510330736668),(238,118761685827681),(239,963871487609299096),(240,7969952814325564178460),(241,68725986730013),(243,247715023881969684),(244,1062939681408557100),(245,106113677860892),(246,12214247431),(247,3911115113777477492740),(249,7859236301294742634524),(251,947871514621794174654047158322244762959134724),(252,6752197449894766936092),(253,16118715076226189593215668152569143302),(255,869295345544470556),(256,37782141925218999291060249),(257,328801260268756997),(258,29318849445604010991304737),(259,15973662886),(260,121509792972828),(262,8117288053044708474908),(263,544751651702374560346430341148),(264,7859177755599165718556),(265,172884213976872542589718755775333335056390),(266,1153027619828211756),(267,954868686333665334),(268,864753257372188725),(269,117108256800796),(270,864757655418699804),(271,66498041377798303212994588),(272,100067638714487),(273,4462657536922440871826776918564917),(275,106113677860960),(276,13691781272),(277,15839436837),(279,105559626350620),(281,117110135423004),(282,7084234341274065010773),(284,53332622934033),(285,68727060570157),(288,106114751537196),(290,11074052140),(294,55315034657855527914381348),(295,1062966614074761236),(296,4612068860683155251206),(297,117107921256476),(298,11074297900),(300,99514728153116),(301,1062946280089681964),(302,1062946280492531756),(304,112162266980397),(310,6678460013748538744893),(311,105556404969513),(314,4320631145445736262047552137166876),(315,100617461899308),(316,6641390869818663870505),(317,508967237542346797),(318,68725181358109),(319,7859123712403637174300),(320,64382421166454402459000928),(322,1062939682885746820),(325,531484686594752562),(326,810716105869205512),(327,121510262939760),(328,7859033632712562147356),(329,11476951084),(331,508960090381066257),(332,130304207913004),(333,15906480172),(334,1468220762421993489),(336,1416227999503041680276106108624014851992387590),(337,59928551694406),(339,563015927676157997),(340,4612068853536128344104),(341,15973580966),(342,828762390618603548),(343,7919394866),(344,810716659718717485),(345,144436463392196247907939964966370662290160379469438982),(346,120960709206112),(347,1062942981554798636),(348,77682191642742457229213740),(349,106114751643692),(350,19345137646807024857645062),(351,954831846116859949),(352,990879888885047324),(353,62129655382063),(355,35737148039193),(356,12886376560),(357,12349513772),(358,2576158207669246667819615145762822),(359,8154415749265821212736),(360,869295345544405116),(361,21103948768072291205698665280230785030),(362,99516876472360),(363,309519164779951547918034640902),(366,20771479616327491572023775091321077766),(367,21102833228116449685305636521641033732),(369,7121267455304657674285),(371,2576175538527085498319398066626604),(373,116561118691400),(374,8117288052494147354652),(375,508966136420081681),(376,21103887997606946652363135228766781446),(380,562985690569449504),(381,828761848245592092),(382,4685887375921562402842),(383,954875282664882220),(384,4464535452037144829977),(385,12148056108),(388,6714903102896732340248),(392,533583855219952354190379322967084104728580),(393,954862078995406869),(394,9445602261082954891292),(395,116561118691452),(397,977365240101208150),(400,172881056634402428091007760192380848119833),(407,990910129817288800),(408,118761551667296),(413,6678451021395375169564),(414,7084360407974274170905),(417,65289853441460719838240901),(418,995412624026632257),(424,68727060832333),(428,572022031244517423),(429,6678460029138681266204),(432,99513855737880),(433,864790091011891264),(434,436895896656183325),(435,4169256928722018443293),(443,20604372732174799811001404503074324484),(444,7583834119),(446,37783101124384535284523014),(447,4686036009554417557595),(449,93469428252716),(451,959379433726312476),(453,869294244153491500),(454,18777536121452885627922046778503004166),(455,7896026188507180376161),(457,508929300431577105),(458,959355791071969308),(459,106115691372688),(460,959372835650044057),(461,963870937316524076),(462,959372835784400924),(463,508960088569380881),(465,6678487057888774750328),(466,32988905807891),(467,121504357154844),(472,815197715666632728),(473,1157531219388579990),(474,121504357056540),(477,14462819362621702144006),(478,7859132719602891931676),(479,824258247879983148),(480,1153027619828269100),(481,89070240825411),(484,116558433640501),(485,222108463161378),(486,108312768168068),(487,109412279795844),(491,990879888884989980),(492,959355791072002076),(493,1745093),(494,4686004472806650355732),(498,21878194247),(499,828761847171793016),(500,12913153249393756520478),(501,101167217713272),(502,106115020038264),(503,1671367),(504,8295819993983468025814271247327238),(505,30242513077169783280670025747569737732),(510,382836206574133256),(512,2141044422109740775861842233340706025566879760),(514,1824016129241743426),(515,68727530332221),(516,112710814679172),(517,4686035980963893665845),(521,58335283027413171997941804),(523,684615867199496216),(526,100617461899292),(528,882805041156464749),(529,117111747010604),(530,990910129817165977),(531,1572984),(532,105563317854232),(533,69826572116015),(534,13758660749),(535,6678464537692017410072),(536,4686036006805235433517),(537,13154672684),(538,37480722275692616723480620),(539,1480779325776148022475750358810628),(540,119989282180496616283414534),(541,68725181620269),(542,562980193548083225),(543,562979093835259945),(544,172882219891435471542273290854160610304020),(546,2576165630169850267041339216674836),(548,77523891617820),(549,118761551339668),(551,116556353634356),(553,15906136108),(554,1648386740300103726),(555,8117288049744495869980),(556,1416241614785808192979475819997016026135969796),(557,970583376223891464726786473990),(558,105557210341421),(562,6715430084526408564764),(566,24094833581809268705035445546317496326),(568,15906005036),(570,15906611245),(571,64381203537211100783411224),(576,869294244153565228),(582,9445602261627274887196),(585,129756667355180),(589,959366237305085976),(590,14967054535),(591,738659064875753492),(594,34088551882774),(598,119311441764448),(600,119311441272928),(601,119311307055200),(603,119311374155873),(604,562996686356914205),(613,508966138030661649),(621,100063074754611),(629,117110136266796),(634,121510263619681),(635,959366237305086072),(647,163424709612943488351884935172),(648,15089733908562725355524),(649,14794586003383372529668),(651,1783450743219552262),(652,106115154255916),(653,2105441),(654,4686035980963893706807),(655,100617461899411),(659,32988905938979),(662,216061149208610),(663,218260172464162),(664,309519165111992945093902671878),(665,212945636025510547506212257796),(668,9445732885817342558304),(669,9445732885816805687392),(671,9445723876418527690848),(673,3187039),(682,69825498636350),(704,3219773),(734,508931499656159237),(742,1751958535203815490),(746,14647012050793696116740),(747,3219805),(748,1806001730732261442),(749,1769972933713297474),(750,3252551),(751,3252501),(760,1071965566186889224),(763,3350845),(764,6789226060323517440008),(766,89070240825416),(774,89070240825384),(781,963859390498111574),(783,116560380043348),(785,810737003167514676),(788,864780198695960640),(796,89070240825464),(799,563012081197359145),(800,89070240825468),(801,50583374045252),(804,360328107062009881),(806,314474553264285587827851755569),(810,8117526748223207784580),(811,262472305979671137239836409884),(812,14228750420),(818,46734747738132),(833,68725181423645),(836,180759195041015678651917811721),(838,100617461899397),(839,387348603703902224),(840,247722721268752392),(841,68726725288027),(845,414377899861417989),(849,1671288),(853,4169401049959085973529),(862,864791188107345973),(864,12953575568),(866,815240602996113436),(869,12885942392),(870,963861588246183998),(872,13691781184),(874,13691682868),(888,954846691939754005),(906,105557210341405),(919,1783483732595408962),(921,1765436344710070278),(922,106115154256016),(925,1841997538375368710),(934,328789163828871193),(936,1837526928123854914),(940,869295345544495252),(948,436871705521192977),(950,262470491963644309505084358662),(954,14462819345579271913478),(961,15972491303),(985,109414628065353),(987,21103786612795120378584834491535310854),(988,572022030372397118),(990,65289853400915678338359429),(991,562985691710332969),(1002,55617340025781843317170184),(1003,237703832053155936910962720774),(1012,14765719765),(1016,10967348041037323117371441203246055428),(1017,572022030372405279),(1020,68725584339012),(1021,2535581000597446228728349142097926),(1023,1338767789881998520019520950681604),(1025,4169292952571235082265),(1027,14610384314612012564540),(1037,118479416232107784859156486),(1047,37782510828574176847273990),(1048,990910129816936596),(1049,14362968150),(1050,38385830035745321546653702),(1051,68726725288021),(1054,1677885447),(1056,262470491963644302907209203716),(1057,12148047893),(1058,32989040254996),(1059,4169459609948582846505),(1061,270245118056177705),(1063,2576128490155725788161253572739078),(1068,990910679572750483),(1069,508935897971236902),(1071,292766964349378585),(1073,2150158270166174178968100162125830),(1075,117110337872019),(1076,2292174755704602402217194485432326),(1080,101167217713299),(1082,47834460618772),(1083,436889300727308305),(1084,21103888037221632335471091895706451974),(1085,13540207406371123019780),(1086,30240126828564),(1090,572022030103961662),(1092,106115221610646),(1095,4169401045559898611741),(1098,508942496047636512),(1105,37783285587326621494714409),(1107,14794797680813739851782),(1110,13691453464),(1116,106115020128409),(1117,14228693133),(1123,4612194978516494032937),(1125,328785314464317460),(1129,382835108740366361),(1130,15905783852),(1132,562996686222671901),(1135,328785314934104084),(1136,6051095066059242709012),(1139,75319768064036),(1140,68727060406301),(1141,68727060791341),(1143,508960090381426720),(1144,3579051196402905620505),(1148,50583374045204),(1149,117655663714311),(1150,968358592548864147),(1157,68725584338964),(1158,118781131232248614313541677),(1160,10846928736112460767240),(1161,563003285439946797),(1165,17614096549201299427563044135046791172),(1167,69826907480095),(1170,4169401049958951755801),(1175,3136275284443231682585),(1178,563012083210649645),(1180,68725986787357),(1183,391843405828882440),(1191,25692736069540179337207812),(1194,7010591510956178702456),(1196,13288980646),(1197,508966138030923824),(1201,563012082002788397),(1203,270246217769132073),(1204,99513855737884),(1205,680108421227929685),(1206,68727530291245),(1207,2576128491667288936085706539925510),(1209,14497259668),(1210,238715522013962260),(1215,5704802324),(1218,105784551419031454325391380),(1219,382838957232504857),(1220,7099157833714916975821376574439444),(1222,382851052397142045),(1223,50583642480660),(1224,310774765319299077),(1228,508967237542551600),(1231,508942496181854240),(1233,562997787881611289),(1238,106115154485396),(1241,328785315336847385),(1243,11419241684852220941214465093333099373848063688708),(1244,35666521794946491247411209),(1251,106115154485412),(1256,1153027620230922289),(1260,184663529318678545),(1262,1671292),(1263,15839436964),(1266,26391030816776),(1269,869299193969549478),(1271,247724370804678691),(1277,21103786607841244084750157574232473606),(1279,6174711875),(1285,831924723608161131886698168329),(1287,68727060734029),(1289,572022031446270014),(1292,328801260268757017),(1299,572022031043248175),(1305,571992890830872617),(1306,531478637804183571),(1309,68725986992188),(1310,4686035980963893723196),(1314,328785314866995220),(1316,563012082002665501),(1317,61026049794084),(1319,7084364964907732607040),(1322,4686035998007800537113),(1329,68727060529197),(1330,68725584339004),(1332,69826371133527),(1334,14499438109751106387972),(1344,90713736257586),(1348,4169292948172920094745),(1351,3578997142212260896793),(1354,508946892819054609),(1356,117659824758903),(1357,508960090515644448),(1358,104465886896278),(1362,119988322837214792702394374),(1363,2576145827663652890332513010057222),(1364,118761551200380),(1365,68727060914236),(1368,129756667748485),(1370,7969952775286659915826),(1375,68725987041340),(1377,118780098020886115820675078),(1381,292170473846228521325665894420),(1391,436893148413927445),(1392,68725584134173),(1396,106115020038291),(1397,12349513891),(1400,954846687443263509),(1402,7969822190145161576581),(1403,101167352012950),(1409,4686036006804564664405),(1411,563003285104205849),(1415,116561924366485),(1423,106115221610662),(1425,14027366544),(1432,119988322805682997972582406),(1441,436871705521209361),(1443,12148039828),(1448,163424407381511107640194809860),(1451,314472437422713327139559145538),(1452,50583239335955),(1459,98960409002033),(1464,68726725025845),(1470,963840147165290563),(1476,959367887847719065),(1485,120960574595220),(1490,328789163828871173),(1498,824258248618221716),(1499,68725651120157),(1500,68725986664477),(1506,117110270763161),(1512,68726725189661),(1516,68727060471853),(1517,68726724927533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373421 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2a078c1130651 0x147208bc14b06aa 0x1cac394812186d2 0xee0eb803a8287) (w 0x1e920a8c1130649 0x71e28e879d0402 0x71c3bf81f505f1 0x2ee42da84c5056a)) (q (w 0x50c1aa815106e6 0x74016814b022e 0x5d4194402d8066 0xf6c1c341178606) (w 0xb9442f8113002a 0x1eac20381170e7e 0x52c00e802d0ef2 0x7621189dc802b))) (q (q (w 0x13ac0ea81150c82 0x2a24412402d8ef6 0x1f941948115847e 0xa1a08bc7410226) (w 0x18435585730f06 0x50e17487e504f6 0x20945448249086d 0x45c3ca8329019e)) (q (w 0x1f9408a87e50e82 0x543bd802d0e82 0x10cc0858484802b 0x2fc3b984af07b6) (w 0xa644ef402d8ef2 0x188c198801a8217 0x42c2598255048a 0x6e0198763005a)))) (q (q (q (w 0x59c016c1db0da9 0x2ee43bc80bf0ee6 0xdcc15885b2822b 0x6c3b181150436) (w 0x45613c87268037 0x1fa200dc01b0065 0x6c3724117868a 0x57c24d401b802a)) (q (w 0x231c37d415183aa 0x10ba0bac6e10dde 0x2d1c0db809d030a 0x11ac08981c1014e) (w 0x71e47486fa813b 0x186a04ec175013a 0x2d1c19584af04be 0x43423588710212))) (q (q (w 0xab20bac0bf069e 0x5d61a781751772 0x4340ba887107cd 0x540a8809d069e) (w 0x12cc22541758036 0x4341a781751712 0x6c00a8151013a 0x4262598108813b)) (q (w 0x54204ec09d0065 0x7520a8c6e9082e 0x6c00a8151021a 0x23a410e4175813a) (w 0x48636581210f52 0x4843bf86a900cd 0x2c8c04481ae8243 0x784212853f0a72))))) (q (q (q (q (w 0x22625981c10182 0xdcc474851d0f51 0x1e4411d877e835f 0x4842e48089035e) (w 0x5404e815102ea 0x2e2200dc0330036 0x2fc40b84af0896 0x8fc473409d821a)) (q (w 0x43404e839902f2 0x21ea04ec34f0e82 0x190402c8455017a 0x8fc12b82891496) (w 0x156c2af8ab1064e 0x11344f789990b26 0x27408482e90dae 0x341a7882505d2))) (q (q (w 0x1d04086879508d6 0x8ca006c77b0fca 0xe3406e87b9121a 0x15e42ba81fd03e2) (w 0xbcc36b8847133e 0x2241b381d4813b 0x169c2e48381013a 0x1bfc3a087e5021a)) (q (w 0xcc41487ad104a 0x1dec41486ff001a 0x3600a801b0f2a 0x2ca00ac02d090d) (w 0xf4400a827f04aa 0x1b94393876b124a 0x15d42ae858a802b 0x113458380148037)))) (q (q (q (w 0x5637287770ed6 0x98c4d9823f0215 0x58c1cd81b30a9e 0x1dac3728727030e) (w 0x2a740c08654805b 0x51403a8073072e 0x71405381b707ae 0x5600a802c8113)) (q (w 0x231c13182b5040d 0x13142b9876b0032 0x5417488eb126a 0x5637287770e4e) (w 0xb613980b112b1 0x9cc1a0837b0d99 0x89c14083430c46 0x2a641a681150966))) (q (q (w 0x146401987790022 0x563bd800d002a 0x1c9c0de822b0679 0xb2204ec7650dca) (w 0x1d9404e80b18476 0x23bc2d78894813b 0xdfc2bc85db01ba 0xd444ad88470aba)) (q (w 0x57c31140bd8b46 0x2f4259834510b2 0x2d9c14c84930ed6 0x1c9c3bc86a50592) (w 0x1dec0198765013a 0x543b280b1002a 0x219c16a40158ef6 0x2f61a489c7013b)))))) (q (q (q (q (q (w 0x193206ec4f71359 0x98c3ea89eb06f6 0x15943f0801900c2 0xb2c1ce83730b66) (w 0x71c05e85a30692 0x4261a482cb073a 0x4241a48aeb01b9 0xcc00680150092)) (q (w 0x42603087d481bb 0x1f9408480490dfd 0xd24165882505d2 0x3400a80dd017a) (w 0x6ec04e8322817b 0x2745dc803a813b 0x23a01dc6cb0852 0x23e0d681d50202))) (q (q (w 0x1ea204ec11304a5 0xec04e82c711d2 0x81a047c429011e 0x131414a82b50366) (w 0xec04e83730b6a 0x95c139823d02be 0x152a01dcbc5011e 0xf6c114808f8536)) (q (w 0xec019409d8606 0x3760868bb48077 0x1d340bb823f01e1 0x272078c2f30fca) (w 0x1bfa04ec30301ba 0x274412874101e2 0x2f401d8bc50f5a 0x1922006c00d002a)))) (q (q (q (w 0x2fc03e860d0d1e 0x44422681070356 0x1234067816f077a 0xc3c1a9851b090e) (w 0x195403a83d6802b 0x186c0938aca8077 0x444182887d0c1a 0xec067816f077a)) (q (w 0x50400a80a7065e 0x5407f8486802b 0x562d88013098a 0xf0201dc54b0ab6) (w 0x1f628d8075834a 0xee00683db0075 0x2763c8843d0df5 0xb5c370843d0e51))) (q (q (w 0x7b42da84e5013a 0x57c01d40bd86e2 0x5201dc00d017a 0x5612a855b0a92) (w 0x121c067887d0779 0x151c03a851b0382 0xc3c1a9823f002a 0x5601d8255001a)) (q (w 0xc7c570830701ad 0x158c2ae81ed0632 0x541b881a3013a 0x56006803b047e) (w 0x5401dc8d513bd 0x1f40e08b9a80eb 0x10f446a8255072a 0x1e4c37e807506a6))))) (q (q (q (q (w 0x56006830f002a 0xf8c347814d1685 0x62435581c9102e 0x72c0d38275017e) (w 0xc3c1ec87410856 0x3436b87950742 0x232a03ac6ff0fca 0x18c169850f01a6)) (q (w 0x10ac0d380e90ab6 0x1bfc36b822d0e82 0x2763f28825001a 0x1d040e581a707e5) (w 0x209404e807501be 0x20a43ca800d0dfe 0x136c4254015802a 0xdbc5ed85650e7a))) (q (q (w 0x1d0203ac00d002a 0x200c3a0409d8286 0x1d441286ff0fca 0x77200ac00d002a) (w 0x20cc03ac4af07de 0x7ac02680bf03e6 0x204a05ec00d03c6 0x16d42b284c51062)) (q (w 0x13405e836f17b6 0x5405f800d03c6 0x86c1b88ab4817b 0x3405e84b3060a) (w 0x8c55240bd802a 0x2aac29388071236 0x132c15e402386a2 0x16bc2bc8a9b0386)))) (q (q (q (w 0x12c53485030aaa 0x1ca401180750f1a 0xdfc35483a103e6 0x78c0f5804d0282) (w 0x345ec87910f0a 0x8e05e8791002a 0x1aa410d837d0e51 0x3405e80230f22)) (q (w 0x7ac1484023802a 0xc1415381e3009a 0x8c3c98015001a 0xdc4540803a8097) (w 0xc1415383050436 0x8c3c9804b001a 0x1ecc0ee4023802a 0x64a01dc4af090a))) (q (q (w 0x113401d80fb003a 0x205c23587e5104a 0x6a4026401d817e 0x113401d804b819e) (w 0x205c00e87e5104a 0x23a00ec00d017e 0x2aa201dc9dd07b6 0xec11f887d019e)) (q (w 0x1e54006801d0966 0x5c40a481b68077 0xdb402881c102ce 0x1d041748967051a) (w 0xc3c11384b30f2a 0xec3ca804b104a 0x8c3ca8829003a 0x8ba00ac00d002a))))))) (q (q (q (q (q (q (w 0x1400ec7ad03c6 0x108c3684023801a 0x1dfc21e82530422 0x10a400287ad000a) (w 0xec22e812e8077 0x5421480050046 0x102c1174023801a 0x5400681e3001a)) (q (w 0x29a41cf8aa68077 0xe140b3878d05ce 0x2afc51e84c509b2 0x1dfc03381e30b6a) (w 0x3401d86a90d7a 0x4ba01dc0150046 0x20d4394404b8a3a 0x12c3bf86a90436))) (q (q (w 0x13618780b08097 0xec25980930095 0x8e011800d002a 0x1b5c3d6803d0121) (w 0x3400a80230f2a 0x1b2a011c033002b 0x184396403b8b46 0xf141e387b107ee)) (q (w 0x8e011804b8dd6 0x4ba02bc0570dcd 0x98c1d940678e2a 0x6944e840759366) (w 0x18342fe874d0722 0xc82047c255047e 0x11342d885630aba 0x4fc0c280cc8123)))) (q (q (q (w 0x146c4ef808f01fe 0x8c006849303c6 0x152c01683cc8163 0x3fc4b9402d811e) (w 0x12dc0b1851b005a 0x78c01184930162 0xf74553408f801a 0x195416684cb019e)) (q (w 0x121a01fc03f0c1a 0xfa058c3df0222 0x8c196845308e2 0x156c34980050282) (w 0x136400980b1001a 0x23c2ad85b1098a 0x121a01fc00d03c6 0x152c12a83d9076a))) (q (q (w 0x11ac412892507a2 0x2772047c7e50e82 0x2a3c04780b18536 0x3401f87410fca) (w 0x2afc0f78a18807f 0x1a7435c85610ad2 0x2f6c1b780470002 0x200c4124001905e)) (q (w 0x4047c7410fca 0x74006846b007e 0x11da000c00d000a 0x78c214816f034a) (w 0x7414d88ac803b 0xfe5ec86fa803b 0x3400086ff003a 0x8fc08e80748003))))) (q (q (q (q (w 0xf3c2a588cb005a 0x3a41e6860d0bfa 0x70404480cf01fe 0x37c127401d8926) (w 0xaca00ec01d06e2 0x237c419811d024a 0xf34306832f1196 0x44407f883d08a6)) (q (w 0x88c0098089019e 0x16c42d984c506e2 0x50400e855b0536 0x94108820e8027) (w 0x704256839b03be 0x4bc1ab83710126 0x8c009830f0046 0x4e00680050002))) (q (q (w 0x70404480e907b1 0x98c065854a803b 0x4741c8834707b6 0x1f9400e80df1196) (w 0x2c400287ad0e82 0x3400080230026 0xb6c0718b50800b 0x91c293874d063e)) (q (w 0x1f8439e86cf0032 0xdbc1968bd9074a 0x340118005011e 0x7040b78088800b) (w 0x1b8434a86fb06fa 0x1437f803f0852 0x12c00680230002 0x9840a340018066)))) (q (q (q (w 0xc140248766800b 0x168c0008781055e 0x4343df81d48027 0x763c083810002) (w 0x1cb400e88a30ecd 0x168c00987990702 0x543e587810f9e 0x24e414083c28027)) (q (w 0x1a343ac837304ae 0x1f3c086839d006a 0x41a6800d0ece 0x4c28c8000802b) (w 0x15a455f8b56803b 0x204c2d985030ac2 0x40088bd90f8e 0x2c7a011c36f0b46))) (q (q (w 0x159400f802584e6 0xd34140836f0b66 0x425982270686 0x4c00a801d0046) (w 0x141b681da803f 0x167c1ef884b090e 0x4d40c980b70c82 0x2c7c4448273023a)) (q (w 0x205c187834d08d6 0x5400087410022 0x1ef40128640800b 0x7400284b30502) (w 0xd3400f8735044a 0x25b2002c0010026 0x20a4006801d06de 0xefa002c0050f96)))))) (q (q (q (q (q (w 0x1d9c0064011821a 0x2df44278a3c802b 0x2afc0f184c502ce 0x15741cf83790b6a) (w 0x8645b8803d0ac6 0x4400a803b0592 0x7600280010026 0x12cc0498117025d)) (q (w 0x4400a8005003a 0x7e200ec0010026 0x541648741111e 0x4c008801d0f5a) (w 0x6fa00fc0050002 0x7c2598741106a 0x7436b87cf0f5a 0x4c0008011002a))) (q (q (w 0x9341e14011800a 0xb945da823f04ae 0x1e6408683b10d1a 0x52c235800d002a) (w 0x4ba006c32d0002 0x56006845d009a 0x28cc14182050541 0xb9442583af060e)) (q (w 0x1d0436b87cf048e 0x3422e812f002a 0x4c19680050022 0x601980010296) (w 0x1c9a002c1370e51 0x1dc4372876b11e2 0x94441786f4801b 0x1dc441b877a8023)))) (q (q (q (w 0x562b2844e8027 0x1dd440d8a270ea1 0x17741f288770546 0xdd431985810bee) (w 0x1dac3938a3b0026 0x1dec3b187670d4a 0x4e2d180010ee2 0x1dc04d8413071d)) (q (w 0x7e344828c803b 0x4c02785010471 0x2d6434d81890122 0x1c9c00684d51476) (w 0x1d8c3b386a50ed6 0x168c00087710dca 0x8c0f1807c8047 0xb4a011c3530742))) (q (q (w 0x39c030876907fa 0x1e543bd87e50e82 0x203436b86ff0f9e 0x8e000848b0046) (w 0x2c42d884d50cb1 0x4011855b0536 0x168c17880128047 0x4e00087710d4a)) (q (w 0x1574215829705b9 0x1fcc00987770186 0x1d9c35284d5106e 0x168c00087710ec6) (w 0x6c01340138742 0xd44083844d0856 0x1e2c3ed880906fe 0x4c20987bb0d86))))) (q (q (q (q (w 0x4e0a585a30002 0x6e1bd846d0d81 0x26643db85510869 0x2774206801b13a2) (w 0x209406181070856 0x1b5c2d181eb0a36 0x1f94000880d0f9e 0x67c040845a8037)) (q (w 0x135c0c5824303f6 0x1dec3a0801b06ca 0x203436b87cf0f2a 0x8c24580010026) (w 0xcda009c001003a 0x5f43ba830b04d2 0x20da00dc5db0eda 0x560008771002a))) (q (q (w 0x541b78a3b057d 0x41c00f40158002 0x1dec3e782e910b6 0x36c3f288250e82) (w 0x1e543bd8741048e 0x4c0008015101a 0x5628d81988027 0x76000861f0025)) (q (w 0xc0c24f80cf03a9 0x7c2b28164803f 0x4c000801d106e 0xc0c2408284803b) (w 0x1d041e889248047 0xc0c3f281d30a96 0x74a012c001101a 0x44068025013a)))) (q (q (q (w 0x1ccc0778a9a804b 0x17741f2887707e2 0x159c39787510bb6 0x30c2c885930aea) (w 0x74c22682e90856 0x1bfc1c587e50e82 0x1b5c3e78795004a 0x4c000801d101a)) (q (w 0x20dc00a401d8916 0x156c009830f0002 0x10540434015803a 0x15d43a0892510d2) (w 0x1134161858b0b26 0x6240e980c30fca 0x156c24583a10146 0x440687cf0dae))) (q (q (w 0x164c1748740804b 0xe2c0e987e5089a 0x20343ca80250dfe 0x400e855b002a) (w 0x84c08f40158026 0x15842b280ad0f1a 0x15c00f8a550876 0x1fcc47d8b7d1476)) (q (w 0x13542d880050b46 0x16000809b071e 0x8c5dc81050649 0x141a78ae915d6) (w 0xe3c26a85b10ab6 0x4c00080150136 0x1740b08362800b 0x113456f40138002)))))))) (q (q (q (q (q (q (q (w 0x59424f822f0f3a 0x17451d83030012 0x8ba00ac0130002 0x28ec00a8bb906d2) (w 0x1eb200ac00100ba 0x17400a801d8012 0x160198001000a 0x284a00ac10503a9)) (q (w 0x7941e0401f8eea 0x1f8c411851b11de 0x202c26a83531226 0x143bc88290002) (w 0xadc1ae80168047 0x115c46a84f500f2 0x8f42a681dc802f 0x5c08181690526))) (q (q (w 0x23f200bc1eb0002 0x9140818639030a 0x85440a801704aa 0x12e4411851b1606) (w 0x1e4c41480011016 0x20a4011843f000a 0x1cfc3c98779060a 0x25a200bc033000a)) (q (w 0x202c1b087e311e2 0x114002873f0002 0x14414873f002e 0x1cfc3fd8822802f) (w 0x1eac3c987cb0da6 0x202c3bc8829002e 0x208a011c001000a 0x440584d512c6)))) (q (q (q (w 0x324203802306c2 0x202c41480170f56 0x2ba002c0050002 0x8e33780178aea) (w 0x960728ac308b2 0xf5422c8a6d0045 0x167c185802508f2 0x6c05483fa8047)) (q (w 0x8c4091814f054a 0x8dc2a0808b00da 0x11bc01283d70b42 0x131406780e508e6) (w 0x2a9c1ac817e8037 0x2140918152804b 0xe84011801b004a 0x16c4266843b014e))) (q (q (w 0x143a00dc56505de 0x12942e08097039e 0xd7a011c37b0d82 0x87c0c1820905fe) (w 0x1962012c3b90576 0x1b0410f40278536 0x1ec017802d8482 0x19041498382806b)) (q (w 0x112417683d701ee 0x2bc2c186488077 0x17642ee867307ca 0x16cc5558a650e5e) (w 0xc442ea403d941e 0x286432483d508a2 0x18cc2c085dd07ca 0x1841fe803d06ea))))) (q (q (q (q (w 0x3940ac87d6807b 0xc0449f81570a1a 0x1ddc215803d024e 0x1a943b383a10442) (w 0x43b8806107fa 0xfe3b187270dca 0x16f421884cd08b1 0x1a443bb82e911d6)) (q (w 0x1b94030803f0876 0x1a943b38763000a 0x1c9c3b580010ee2 0xf54101403f8ef6) (w 0xc2c1868512808b 0xce418681a08093 0x1dd41dd873b039a 0x1142c183f900be))) (q (q (w 0x177433783e5015e 0x299439785db0ea2 0x283c21585b31556 0x14bc20180168097) (w 0x1140988007146a 0x18bc2ee854307ca 0x12e02583750c66 0xfec01485890511)) (q (w 0xa61ea805910ea 0x99454a8775066d 0xf2c51a404d8616 0x1d44014804d0a22) (w 0x2aac53285db080a 0x1762027ca0f0b66 0xa43fc8063003e 0x1dd200fca0f07aa)))) (q (q (q (w 0x14bc19c855d00c6 0x12428985a10256 0x18d42c0804d003e 0x117c02783750c66) (w 0xe843bb801f8096 0x43b886a50ece 0x21043ff890a8053 0x4c41f280448093)) (q (w 0x17741dd8a350a1a 0x101439785db0796 0x10c44f784cd13f6 0x159417488eb00c6) (w 0x52c014843b0eee 0x1dec3b58727007e 0x1dc43b187670d4a 0xa60008221000a))) (q (q (w 0x69c0e580230049 0x29c11083530dea 0x8e39b878b0f76 0x4ea012c40d0cb1) (w 0x284c03180af0712 0xfe201855d0aea 0x161c2df84bf07d1 0x14b41fa86770b42)) (q (w 0xe243ba868f0e76 0x21f4029802b0042 0xc02c824b0512 0x1ba001c42b060a) (w 0xbd403180ab0ac6 0x145c105805f08a2 0x4e2025c5e70c1e 0x940f7876d00be)))))) (q (q (q (q (q (w 0x14bc2ea85a108d2 0x9600086c30f76 0x12c01280070261 0xfc00180210712) (w 0x1b0c3dd88050962 0x52c21583050002 0x14242eb84e68007 0x17042df85b10eea)) (q (w 0xfec22385870b12 0xa2443e80530056 0x12a010c0590496 0x1294132812d004a) (w 0x52c21583050236 0xae00086c30042 0x1c12180f310f9 0xe2402585df004a))) (q (q (w 0x52c21583050056 0x1e00086c30042 0x18c27385d70ee9 0xffc2ae8a130b62) (w 0x8c00180070806 0x203439b87db1012 0x411086c30f16 0xe01480050742)) (q (w 0x1e05383a10069 0x69c0e583fd06ed 0x861828061130e 0x8437f83a70075) (w 0x1f3c36b80a70742 0xc00387410fca 0x1e52003c0050052 0xe840018007006a)))) (q (q (q (w 0xe0148005014e 0x1e3c5818d1019 0xdbc182884b0551 0x1aa43c082508043) (w 0xc6c0b840218042 0x2d40e8811d025a 0x144068838901de 0xba442d828d0d12)) (q (w 0x1f943e780a7104a 0x1d0412380db0dfe 0x91c469887d019e 0x843ca8741060a) (w 0x140148003000e 0x243b240038002 0x86000800780ba 0x794060892f0851))) (q (q (w 0xccc33889888047 0x232c52283fd1662 0x1840cd88d3050e 0xbc21482d901ce) (w 0xc141b7802301ea 0x4bc167879d0e56 0x1dfc3cc86ad0f5a 0xc02e802100ca)) (q (w 0xe0008221000a 0xca012c0f70c45 0x1ec32c40038006 0x4ba014c209074e) (w 0xf54098402b81ea 0xee485847d0e5e 0x17c17a84510155 0x1184261850b0a2e))))) (q (q (q (q (w 0x6740c781310e5e 0x138c01d80eb032a 0x176c02688408077 0xf540c782fd0097) (w 0xec22f864311f2 0x10ac2ae85630132 0x16d42d880d90eee 0x1d8c11087270ed6)) (q (w 0x1dec27186a50ece 0xcc00180010ee2 0x1cdc1be88088077 0x1a0c026c7bb0d86) (w 0x644062404f8002 0x1dd416f819f08c6 0x14618280ed094a 0x14e07689750161))) (q (q (w 0x2bc51a8b310ce1 0x15e21a85510aa6 0x110c03481e90b25 0x4a4509804a80b3) (w 0x3c27e88790712 0x15c031805100b2 0x25d426284cf09c2 0x90c125823f108a)) (q (w 0x3e18280ed063a 0x19c41e980170095 0x263c21c847d01b2 0x92c24584b1001e) (w 0x3e18280ed063a 0x14200bc28b0869 0x133c00b806302da 0x205c22f88f90cca)))) (q (q (q (w 0x1bfc1138053001e 0x90c412842b07e6 0x25d4422831d0496 0x1d0407683050fca) (w 0x1b5c3e787950f5a 0x14032804f101a 0xec00180010442 0x9c2a540038066)) (q (w 0xc8a007c3030002 0x151445d825b076e 0xc3c0cc8303001e 0x2212007c00100ba) (w 0x10c420886570082 0xba42b288eb0c7e 0x27c37a842b001e 0x1eec0ad8737014a))) (q (q (w 0x3e2d1830f0002 0x5e181834f05f5 0x21d409389b9127d 0xca437080cf0036) (w 0x1cb41d085a306b6 0x3f4160401b8d3a 0x131400d82d50077 0x29c398815d11d6)) (q (w 0xe4c13180b88037 0x49c01e817f0bfa 0x168c41e84450246 0xf64bf890b0856) (w 0xf434a801f0ddd 0x96406780fd12fe 0xe842d1830f0652 0x116200bc0170606))))))) (q (q (q (q (q (q (w 0xba44f785bd107a 0x1244318ba4803f 0x28d400f86950dde 0x33c4bf84050796) (w 0x168c18788b90652 0x27bc47584cd141e 0xaaa00fc2e90862 0xa0c131803b0812)) (q (w 0x7c11f825704be 0xba4262858d0ae6 0x6c00b88eb0aca 0x29c0078001013e) (w 0x6e032872a802f 0xd541948aeb0369 0xc0c0048015003f 0xc0028017001e))) (q (q (w 0x3e005801e8013 0x400781050651 0x3e0028003002e 0x2c1aa81b50649) (w 0x1314475828e802b 0x403286290076 0x95c12f80150182 0x400b8009001e)) (q (w 0x1192004c003000a 0x1fc505400f8606 0x1974310805b1222 0x15e42e684050bb6) (w 0x18fc2188935099a 0x283c00782e911d6 0xc3c1d083090f22 0x1e0435480010f16)))) (q (q (q (w 0x400482170e52 0x16c2004c003000a 0xf44220842109a2 0xfc32483f7081e) (w 0x27640f381970d1e 0xca406787db00c2 0x1bd436187bb0606 0x404f842b014a)) (q (w 0x3e00087370b46 0x238406780e102d5 0x138c18185b10b6a 0x5418188b8802b) (w 0x298c04f400f801e 0x24007801786e6 0x3e00080050006 0x138c2d8826d0b69))) (q (q (w 0x2edc00083030f16 0x4007878b09c6 0x52007c0090006 0x402e84e3176e) (w 0xadc1498a4e802b 0x16c42ad8329006e 0x17427180650606 0x138c00a8bb70002)) (q (w 0x4004800f00ba 0x2c412d40098006 0xc0c1d38449005a 0xa740fb400f814e) (w 0x193c46f8a45127e 0x210c03083fd0a22 0x10ac3e786d70fca 0xba440689ef0b7a))))) (q (q (q (q (w 0x1f9200ac001013e 0xba400a823f0e9a 0x1e543a0800f013e 0x16fa007c0010dfe) (w 0x11428789e50b0e 0x1f9403088cb0c92 0x19dc02a83e5130a 0x27640f3873b0c9e)) (q (w 0x3c070809f0856 0x1f3c36b85a30dfe 0x1e543a08001101a 0xc9457580f8801f) (w 0x203400e800f069e 0xc00280010012 0x2619d81b48007 0x208c001c0030065))) (q (q (w 0x1cc15c820c801f 0xf0401683b90d82 0x13140bd8844802b 0x23541a986f1002a) (w 0xc1446c80a7087e 0x1e4c39f80011016 0x1400186cb0ef2 0xa4c12a825c802b)) (q (w 0x7622b802d0206 0x5400e82090d45 0x10fc46c88d5014e 0x1b2c000880b000a) (w 0x1de43c9873f060a 0x5600188290006 0x41948b0f0a95 0x7e0388968803b)))) (q (q (q (w 0xee14a82710745 0x14ec29f849d0be1 0xf604a80bb076e 0x8240dc81830366) (w 0xdc2a5801d0836 0xc8c05380610002 0x6e40c1803c803b 0x6cc23a841f085a)) (q (w 0x1ac01d801d0d46 0xca407e86c5021e 0x208c174801f0646 0x5400280a712d2) (w 0x1bf43f180610d96 0x11f2002c0030e7e 0x10845e8401d81c2 0x138c007801d07a2))) (q (q (w 0x20a4000880b000a 0xfb400186fd002a 0xcc00186cb002a 0x16046880c8007) (w 0x1d040d8824b0141 0x135c36b877b0dfe 0x561b78412801f 0x1dac52a8091089d)) (q (w 0x13544ff86e50e4e 0x15740f7401d8002 0xdfc492895b1322 0x69428d880913a2) (w 0x4432c840d0536 0x1dc43ed86f50e6e 0x43dd86c3101a 0x4c00183910b46)))))) (q (q (q (q (q (w 0x28ec00a801c8023 0x2c4224825a802b 0xa1c11f824705b2 0x4741a382631366) (w 0x1d0407380611196 0x1dec00ec6ff0fca 0xc1c88011002a 0x78c00740118026)) (q (w 0x1426b89ff001a 0xc2002c0010022 0x10c02380830cde 0xf2412885db16ae) (w 0x16d420c8561099a 0xdbc2d1800117b6 0xe40c28118801b 0xf5c0dc800f84b6))) (q (q (w 0xa4008c079005a 0x1dc405380270cb2 0x2c4068771057e 0x1b5410480108027) (w 0x26da008c0a70532 0x23ac16682ef13ca 0x247c3bb856505d2 0x232c0ab80d501ca)) (q (w 0x10ec1318347023a 0x1dac03080110032 0x1a943bd86e50e4e 0x2c2d1832d0ece) (w 0x4600080130722 0x2c01a8bd90019 0x4400e80a70002 0xc00083910026)))) (q (q (q (w 0xb642fc400d800a 0x8c465802f023a 0x1e74395835700c2 0x1e6435680e704a2) (w 0x1743d687650852 0x40058003001a 0x1343b84005800a 0x229c3bb400d8002)) (q (w 0x14cc09989e50c06 0x232c52289a301b2 0x1c9c189869b00c2 0x1d9c35286e50ed6) (w 0x3400084e30d06 0x26343f8400d865a 0x92c12182e1129e 0x98c41289b3050e))) (q (q (w 0x29140aa811d068e 0x1841c889d911be 0x1bfc3f2874115e2 0x203436b87cf0ef6) (w 0x4001832d001a 0x1a0c3b2400d800a 0x14006805d0f5a 0x1601980010016)) (q (w 0x1ddc28d88c70629 0x1dec00280030e4e 0x940b9400d8ed6 0x4f42588af715ea) (w 0x25bc4b588888023 0x159417784310af2 0x1dcc28c82e9126a 0x343bb8a0f0022))))) (q (q (q (q (w 0x1a943bd87270ed6 0xd3400087710ece 0x168c00281eb0006 0x1b3c3e38250801b) (w 0x428c82bf17b2 0x209417185188023 0x14001800d0022 0xdcc28c400d8066)) (q (w 0x1dc43bd84e30b6a 0x4e02780118002 0x1d0407689750a31 0x40088013101a) (w 0x3600680050006 0xb3c015822f0181 0x34000802100ca 0x1940334005800a))) (q (q (w 0x340008005000e 0xe440ec40058066 0xc8c07e823f05aa 0x1e1a481ff064a) (w 0xc0c19480b30011 0x35452240098006 0x279426688410802 0x15942de82ef0862)) (q (w 0x283c004826f11d6 0x6c175806102ca 0xc5c21487990d5a 0x4005800700ba) (w 0x168c0028003065a 0xcc0018005083a 0xb2c0008016800f 0xba40b240098692)))) (q (q (q (w 0x1d043f280610faa 0xd2416580090dfe 0xc0c47040098002 0x38411a85b506e6) (w 0x17418b842909c6 0x26b2004c0010012 0x24019400b818e 0x260018005000e)) (q (w 0xb42006c0010149 0xd2c165800d04fa 0x9dc524809e801b 0x4006805d09c6) (w 0x147c5758640801b 0x24006868d0696 0x160018005000e 0x202c26a817b1475))) (q (q (w 0x1de441480010de2 0x14640014007800a 0x1e0028427000e 0x6e410f800f08ad) (w 0x2354351820900f2 0x140008007014e 0x202c3bc88290d06 0xc1c880050002)) (q (w 0x208a003c0030a32 0x1c3d584070a62 0x440587cb0da6 0x1441487790e7e) (w 0x1f2c369882904a2 0x143bc80011016 0x22240058954800f 0xc1a480050722))))))))) (q (w 0xd24191825f000e 0xfaa004c0070006 0x1eac06486fd0696 0x4002880b0012) (w 0x3000e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h64 h84 h93 h94 h100 h116 h120 h122 h124 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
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
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373421 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4130 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,Z776,(R u37 Z1882 37),Z3425⟩,⟨(R u7 Z305 7),(R (R Z991 u28 28) u148 148),(R (R Z2164 u105 105) u122 122),Z3810⟩,⟨Z476,(R (R Z1231 u84 84) u120 120),Z2385,(R Z3959 u127 127)⟩,⟨Z626,Z1560,(R (R (R Z2856 u117 117) u120 120) u127 127),Z4036⟩⟩,⟨⟨⟨Z35,(R Z4152 u127 127),Z35,Z35⟩,Z799,(R u101 Z1935 101),Z3505⟩,⟨(R u7 Z340 7),Z1094,Z2205,Z3901⟩,⟨Z497,Z1328,Z2444,(R Z3978 u126 126)⟩,⟨(R Z674 u142 142),Z1606,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),Z4069⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z865,(R u101 (R u71 Z2000 71) 101),Z3633⟩,⟨(R u1 Z396 1),(R u7 Z1137 7),(R u37 Z2294 37),Z3920⟩,⟨Z538,(R (R Z1389 u89 89) u123 123),(R u57 Z2506 57),(R (R Z3997 u84 84) u126 126)⟩,⟨(R u7 Z710 7),(R Z1658 u94 94),(R (R (R Z3233 u61 61) u64 64) u191 191),Z4088⟩⟩,⟨⟨Z161,(R Z911 u84 84),(R u57 Z2070 57),Z3691⟩,⟨Z453,Z1189,Z2347,(R Z3940 u84 84)⟩,⟨Z579,Z1511,Z2762,(R Z4016 u127 127)⟩,⟨(R u71 Z749 71),(R Z1760 u100 100),Z3351,(R (R Z4110 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4136 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,Z780,(R u101 Z1890 101),Z3449⟩,⟨(R u71 Z320 71),(R (R (R Z996 u28 28) u52 52) u148 148),(R Z2169 u122 122),Z3823⟩,⟨Z480,(R u57 Z1245 57),Z2394,Z3963⟩,⟨(R (R Z647 u69 69) u109 109),Z1572,Z2875,Z4040⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4165 u124 124) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z804,(R u101 Z1939 101),Z3525⟩,⟨(R u7 Z344 7),Z1103,(R (R Z2220 u105 105) u123 123),Z3905⟩,⟨Z505,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3982 u84 84)⟩,⟨Z683,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z3011 57),(R Z4075 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z876,Z2025,Z3645⟩,⟨(R u65 Z418 65),(R u7 Z1148 7),Z2332,Z3924⟩,⟨Z545,Z1421,(R u114 Z2586 114),Z4002⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R Z4096 u120 120)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z928,(R u57 Z2083 57),Z3746⟩,⟨Z457,Z1195,Z2353,Z3945⟩,⟨Z588,Z1515,Z2773,Z4021⟩,⟨Z761,(R Z1813 u100 100),Z3382,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,Z787,(R u37 Z1907 37),Z3472⟩,⟨(R u71 Z331 71),(R u93 Z1051 93),Z2185,Z3866⟩,⟨Z484,Z1293,Z2406,(R Z3968 u100 100)⟩,⟨Z662,(R u93 Z1580 93),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4046 u120 120)⟩⟩,⟨⟨(R u65 Z62 65),(R u1 Z821 1),Z1958,Z3599⟩,⟨(R u71 Z364 71),Z1121,Z2256,Z3911⟩,⟨Z515,Z1355,Z2473,(R (R Z3987 u84 84) u100 100)⟩,⟨Z693,Z1638,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z4079 u100 100)⟩⟩,⟨⟨Z141,(R Z889 u50 50),Z2030,Z3661⟩,⟨Z441,(R u71 Z1163 71),Z2339,(R Z3932 u120 120)⟩,⟨Z557,(R (R Z1442 u84 84) u124 124),(R u37 Z2703 37),Z4006⟩,⟨(R Z728 u143 143),Z1712,Z3320,(R Z4100 u126 126)⟩⟩,⟨⟨Z284,(R u115 Z956 115),Z2126,Z3753⟩,⟨Z461,Z1199,Z2370,Z3949⟩,⟨Z594,Z1519,(R (R (R Z2803 u117 117) u120 120) u126 126),Z4025⟩,⟨Z768,Z1831,Z3388,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4146 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,(R u37 Z1913 37),Z3489⟩,⟨(R u7 Z335 7),Z1076,(R (R Z2194 u44 44) u171 171),Z3897⟩,⟨Z490,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2434 u109 109) u127 127),Z3972⟩,⟨Z667,Z1585,(R u57 Z2922 57),Z4065⟩⟩,⟨⟨(R u65 Z69 65),(R Z833 u145 145),(R u37 (R u7 Z1974 7) 37),Z3604⟩,⟨(R u71 Z370 71),(R Z1127 u94 94),(R (R Z2275 u100 100) u124 124),(R Z3915 u100 100)⟩,⟨Z525,(R (R Z1364 u28 28) u155 155),Z2484,(R Z3991 u84 84)⟩,⟨(R Z702 u94 94),(R Z1653 u94 94),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4084⟩⟩,⟨⟨Z157,Z907,Z2035,Z3668⟩,⟨Z447,Z1182,Z2343,(R Z3936 u126 126)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u93 Z1487 93),(R u37 Z2716 37),Z4010⟩,⟨(R u71 Z742 71),(R Z1737 u50 50),Z3324,(R Z4104 u100 100)⟩⟩,⟨⟨Z293,Z971,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3767⟩,⟨Z469,Z1205,(R (R Z2379 u109 109) u126 126),Z3953⟩,⟨Z598,(R Z1525 u29 29),Z2815,(R Z4031 u124 124)⟩,⟨Z772,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3415,(R Z4126 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4131 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,Z777,(R u37 Z1885 37),Z3427⟩,⟨(R u7 Z311 7),(R (R (R Z992 u28 28) u52 52) u148 148),(R (R Z2166 u105 105) u122 122),Z3813⟩,⟨Z477,(R (R Z1233 u84 84) u120 120),Z2388,(R Z3960 u84 84)⟩,⟨(R u93 Z628 93),Z1562,Z2862,Z4037⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4162 u120 120) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z800,(R u101 Z1936 101),Z3506⟩,⟨(R u7 Z341 7),(R Z1097 u150 150),(R (R Z2217 u105 105) u123 123),Z3902⟩,⟨Z499,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2450,(R Z3979 u127 127)⟩,⟨Z679,Z1608,(R u57 Z3000 57),Z4070⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z866,Z2011,Z3635⟩,⟨(R u1 Z401 1),(R u7 Z1139 7),(R (R Z2299 u61 61) u173 173),Z3921⟩,⟨Z540,(R (R Z1390 u89 89) u123 123),(R (R Z2511 u50 50) u51 51),(R (R Z3998 u84 84) u127 127)⟩,⟨(R u7 Z713 7),Z1659,(R (R (R Z3234 u61 61) u64 64) u191 191),Z4089⟩⟩,⟨⟨Z163,Z917,(R u57 Z2074 57),Z3696⟩,⟨Z454,Z1191,Z2348,Z3941⟩,⟨Z580,Z1512,Z2767,Z4017⟩,⟨Z754,Z1765,Z3352,(R (R Z4111 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4137 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,Z781,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3469⟩,⟨(R u71 Z322 71),(R (R Z1047 u5 5) u29 29),Z2170,Z3824⟩,⟨Z481,(R u57 Z1250 57),Z2398,Z3965⟩,⟨Z652,(R Z1574 u29 29),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4041⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4166 u124 124) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,Z809,(R u101 Z1940 101),Z3545⟩,⟨(R Z360 u136 136),Z1105,(R (R Z2222 u105 105) u123 123),Z3906⟩,⟨Z509,(R (R Z1340 u94 94) u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3984 u84 84)⟩,⟨Z685,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z3012 57),(R Z4076 u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z878,Z2026,Z3647⟩,⟨(R u65 Z424 65),(R u7 Z1149 7),Z2333,Z3925⟩,⟨Z546,Z1423,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4003⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),Z3317,(R Z4097 u124 124)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z940 u51 51),Z2117,Z3749⟩,⟨Z458,Z1196,Z2354,Z3946⟩,⟨Z591,Z1516,(R Z2776 u50 50),(R Z4022 u100 100)⟩,⟨Z762,Z1819,Z3384,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4143 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z788,(R u37 Z1908 37),Z3473⟩,⟨(R u71 Z332 71),(R u93 Z1054 93),Z2188,Z3868⟩,⟨Z485,Z1294,Z2408,Z3969⟩,⟨Z663,(R u93 Z1581 93),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4047 u124 124)⟩⟩,⟨⟨(R u65 Z63 65),(R u1 Z825 1),(R u37 (R u7 Z1962 7) 37),Z3601⟩,⟨(R u71 Z365 71),(R Z1123 u94 94),Z2262,Z3912⟩,⟨Z519,Z1358,Z2475,(R Z3988 u84 84)⟩,⟨Z696,Z1639,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z4080 u100 100)⟩⟩,⟨⟨Z153,Z895,Z2031,Z3663⟩,⟨Z443,(R u71 Z1167 71),Z2340,(R Z3933 u124 124)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1444 u84 84) u124 124),(R u37 Z2706 37),Z4007⟩,⟨(R u71 Z733 71),Z1723,Z3321,(R Z4101 u127 127)⟩⟩,⟨⟨Z287,(R u115 Z958 115),Z2135,Z3754⟩,⟨Z462,Z1200,Z2373,Z3950⟩,⟨Z595,Z1520,Z2806,Z4026⟩,⟨Z769,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3390,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4149 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,(R u101 Z1932 101),Z3498⟩,⟨(R u7 Z336 7),Z1087,(R (R Z2195 u44 44) u171 171),Z3898⟩,⟨Z491,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2435,Z3973⟩,⟨Z668,(R u93 Z1590 93),(R u57 Z2926 57),Z4066⟩⟩,⟨⟨(R u65 Z70 65),(R u65 Z849 65),(R u101 (R u71 Z1988 71) 101),Z3610⟩,⟨Z386,(R Z1128 u94 94),(R u37 Z2278 37),(R Z3916 u100 100)⟩,⟨Z526,(R (R Z1365 u28 28) u155 155),Z2485,(R Z3992 u84 84)⟩,⟨(R Z703 u94 94),(R Z1654 u94 94),Z3230,Z4085⟩⟩,⟨⟨Z158,(R u114 Z908 114),Z2052,Z3670⟩,⟨Z450,Z1183,Z2344,(R Z3937 u127 127)⟩,⟨Z575,(R u125 (R u93 Z1489 93) 125),Z2753,(R Z4013 u120 120)⟩,⟨(R u71 Z745 71),(R u114 Z1755 114),Z3325,(R Z4105 u100 100)⟩⟩,⟨⟨(R Z295 u69 69),Z973,(R (R Z2142 u58 58) u170 170),Z3769⟩,⟨Z470,Z1206,(R (R Z2380 u109 109) u126 126),(R Z3956 u120 120)⟩,⟨Z599,Z1553,Z2821,(R Z4032 u126 126)⟩,⟨Z773,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3417,(R Z4127 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4132,(R u1 Z7 1),(R u1 Z7 1)⟩,Z778,(R u37 (R Z1888 u5 5) 37),Z3445⟩,⟨(R u7 Z314 7),(R (R (R Z994 u28 28) u52 52) u148 148),(R (R Z2167 u105 105) u122 122),Z3816⟩,⟨Z478,(R u57 Z1239 57),Z2389,Z3961⟩,⟨(R u93 Z631 93),Z1563,Z2863,(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4163 u120 120) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,Z801,(R u101 Z1937 101),Z3521⟩,⟨(R u7 Z342 7),(R Z1099 u150 150),(R Z2218 u105 105),Z3903⟩,⟨Z500,(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3980 u84 84)⟩,⟨Z680,Z1609,(R u57 Z3002 57),Z4071⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z869,Z2022,Z3641⟩,⟨(R Z410 u137 137),(R u7 Z1143 7),Z2329,Z3922⟩,⟨Z541,(R (R Z1391 u89 89) u123 123),(R u116 (R u114 Z2579 114) 116),Z3999⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1666 1) 37),(R (R (R Z3235 u61 61) u64 64) u191 191),Z4090⟩⟩,⟨⟨Z164,Z919,(R u57 Z2076 57),Z3742⟩,⟨Z455,Z1193,Z2349,Z3942⟩,⟨Z582,Z1513,Z2768,Z4019⟩,⟨Z758,(R Z1788 u51 51),Z3353,(R (R Z4112 u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4138 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z782,Z1905,Z3470⟩,⟨(R u71 Z327 71),(R (R Z1049 u5 5) u29 29),Z2181,Z3825⟩,⟨Z482,(R u57 Z1251 57),Z2401,Z3966⟩,⟨Z655,(R Z1577 u29 29),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4042⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4167 u126 126) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,Z811,(R u101 Z1941 101),Z3550⟩,⟨(R u71 Z362 71),Z1108,Z2250,Z3909⟩,⟨Z512,Z1341,Z2464,(R Z3985 u84 84)⟩,⟨Z687,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3015 57),(R Z4077 u126 126)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z881,Z2028,Z3649⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1158 71),Z2335,Z3926⟩,⟨Z547,Z1426,(R u116 (R u115 Z2630 115) 116),Z4004⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),Z3318,(R Z4098 u124 124)⟩⟩,⟨⟨Z247,(R Z943 u51 51),Z2122,Z3750⟩,⟨Z459,Z1197,Z2366,Z3947⟩,⟨Z592,Z1517,(R Z2778 u50 50),Z4023⟩,⟨Z764,Z1822,Z3385,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4144 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z790,(R u37 Z1910 37),Z3475⟩,⟨(R u71 (R Z333 u69 69) 71),(R u93 Z1060 93),(R (R Z2191 u44 44) u171 171),Z3895⟩,⟨Z486,Z1296,Z2415,Z3970⟩,⟨Z664,(R u93 Z1582 93),(R u57 Z2920 57),(R Z4048 u126 126)⟩⟩,⟨⟨(R u65 Z65 65),(R u1 Z827 1),(R u37 (R u7 Z1971 7) 37),Z3602⟩,⟨(R u71 Z367 71),(R Z1124 u94 94),(R (R Z2270 u100 100) u124 124),Z3913⟩,⟨Z522,(R (R Z1362 u28 28) u155 155),Z2479,(R Z3989 u84 84)⟩,⟨(R Z699 u94 94),Z1641,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4082⟩⟩,⟨⟨Z155,(R u114 Z897 114),Z2033,Z3665⟩,⟨Z444,(R u71 Z1172 71),Z2341,(R Z3934 u124 124)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1445 u84 84) u124 124),(R u37 Z2710 37),Z4008⟩,⟨(R u71 Z736 71),Z1727,Z3322,(R Z4102 u127 127)⟩⟩,⟨⟨Z290,(R u115 Z961 115),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3756⟩,⟨Z465,Z1201,(R (R Z2376 u109 109) u126 126),Z3951⟩,⟨Z596,(R Z1521 u29 29),Z2808,Z4027⟩,⟨Z770,(R (R Z1841 u52 52) u164 164),Z3412,(R Z4124 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4150 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,Z797,(R u101 Z1933 101),Z3500⟩,⟨(R u7 Z338 7),Z1089,Z2201,(R Z3899 u84 84)⟩,⟨Z493,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2437,(R Z3976 u120 120)⟩,⟨Z669,(R u93 Z1591 93),(R u57 Z2927 57),(R Z4067 u100 100)⟩⟩,⟨⟨Z87,(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z1997 71) 101),Z3613⟩,⟨Z387,Z1129,(R u37 Z2281 37),Z3918⟩,⟨Z529,(R (R Z1366 u28 28) u155 155),Z2486,(R (R Z3995 u84 84) u120 120)⟩,⟨(R Z704 u94 94),(R Z1655 u94 94),Z3231,Z4086⟩⟩,⟨⟨Z159,(R u114 Z909 114),(R (R Z2060 u100 100) u120 120),Z3689⟩,⟨Z451,Z1184,Z2345,(R Z3938 u127 127)⟩,⟨Z576,(R u125 (R u93 Z1493 93) 125),Z2755,(R Z4014 u124 124)⟩,⟨(R u71 Z746 71),Z1756,Z3327,(R Z4106 u100 100)⟩⟩,⟨⟨(R Z296 u69 69),Z976,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3773⟩,⟨Z472,Z1210,Z2382,(R Z3957 u124 124)⟩,⟨(R (R Z623 u5 5) u29 29),Z1558,(R Z2829 u51 51),(R Z4033 u127 127)⟩,⟨Z774,(R u37 Z1875 37),Z3420,(R Z4128 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4133,(R u1 Z15 1),(R u1 Z15 1)⟩,Z779,(R u101 Z1889 101),Z3446⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z995 u28 28) u52 52) u148 148),(R (R Z2168 u105 105) u122 122),Z3820⟩,⟨Z479,(R u57 Z1244 57),Z2392,Z3962⟩,⟨(R u93 Z637 93),Z1571,Z2869,Z4039⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4164 u120 120) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,Z803,(R u101 Z1938 101),Z3524⟩,⟨(R u7 Z343 7),(R Z1102 u150 150),(R (R Z2219 u105 105) u123 123),Z3904⟩,⟨Z503,(R (R Z1338 u89 89) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3981 u84 84)⟩,⟨Z682,Z1614,(R u57 Z3003 57),Z4072⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z875,Z2023,Z3644⟩,⟨(R u65 Z415 65),(R u7 Z1146 7),Z2330,Z3923⟩,⟨Z544,(R (R Z1393 u89 89) u123 123),(R u116 (R u114 Z2583 114) 116),Z4000⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R Z4095 u120 120)⟩⟩,⟨⟨Z178,Z922,(R u57 Z2080 57),Z3743⟩,⟨Z456,Z1194,Z2351,Z3943⟩,⟨Z586,Z1514,Z2769,Z4020⟩,⟨Z759,(R Z1791 u51 51),Z3375,(R (R Z4113 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4139 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,Z785,(R u37 Z1906 37),Z3471⟩,⟨(R u71 Z328 71),Z1050,Z2183,Z3854⟩,⟨Z483,Z1288,Z2404,Z3967⟩,⟨Z658,(R Z1579 u29 29),(R (R Z2883 u64 64) u184 184),Z4043⟩⟩,⟨⟨(R Z61 u130 130),(R u1 Z814 1),Z1957,Z3598⟩,⟨(R u71 Z363 71),Z1112,Z2253,Z3910⟩,⟨Z514,Z1353,Z2469,(R Z3986 u84 84)⟩,⟨Z691,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3178,(R Z4078 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z887 u50 50),Z2029,Z3651⟩,⟨Z440,(R u71 Z1161 71),Z2336,(R Z3931 u120 120)⟩,⟨Z548,Z1432,(R (R u115 (R Z2646 u113 113) 115) u123 123),(R Z4005 u100 100)⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),Z3319,(R Z4099 u126 126)⟩⟩,⟨⟨(R Z272 u5 5),Z954,Z2124,Z3752⟩,⟨Z460,Z1198,Z2368,(R Z3948 u100 100)⟩,⟨Z593,Z1518,(R u114 Z2798 114),Z4024⟩,⟨Z765,Z1825,Z3386,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4145 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z794,(R u37 Z1911 37),Z3488⟩,⟨Z334,(R (R Z1072 u69 69) u117 117),(R (R Z2193 u44 44) u171 171),Z3896⟩,⟨Z487,Z1305,(R (R Z2432 u109 109) u127 127),Z3971⟩,⟨Z665,Z1584,(R u57 Z2921 57),(R Z4049 u127 127)⟩⟩,⟨⟨(R u65 Z68 65),(R u1 Z830 1),(R u37 (R u7 Z1973 7) 37),Z3603⟩,⟨(R u71 Z368 71),(R Z1126 u94 94),(R (R Z2274 u100 100) u124 124),Z3914⟩,⟨Z523,(R (R Z1363 u28 28) u155 155),Z2483,(R Z3990 u84 84)⟩,⟨(R Z701 u94 94),Z1650,(R (R (R Z3183 u58 58) u61 61) u190 190),Z4083⟩⟩,⟨⟨Z156,(R u114 Z899 114),Z2034,Z3666⟩,⟨Z446,Z1177,Z2342,(R Z3935 u126 126)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1446 u84 84) u124 124),(R u37 Z2712 37),Z4009⟩,⟨(R u71 Z739 71),(R Z1735 u50 50),Z3323,(R Z4103 u100 100)⟩⟩,⟨⟨Z291,(R Z964 u84 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3757⟩,⟨Z467,Z1202,(R (R Z2378 u109 109) u126 126),Z3952⟩,⟨Z597,(R Z1524 u29 29),Z2810,(R Z4030 u120 120)⟩,⟨Z771,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3413,(R Z4125 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4151 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z798,(R u101 Z1934 101),Z3501⟩,⟨(R u7 Z339 7),Z1091,Z2203,(R Z3900 u84 84)⟩,⟨Z496,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2439,(R Z3977 u124 124)⟩,⟨Z671,(R Z1604 u127 127),(R u57 Z2928 57),Z4068⟩⟩,⟨⟨Z88,Z864,(R u101 (R u71 Z1999 71) 101),Z3632⟩,⟨(R u1 Z389 1),(R u7 Z1135 7),(R u37 Z2287 37),Z3919⟩,⟨Z535,(R Z1388 u89 89),Z2487,(R (R Z3996 u84 84) u124 124)⟩,⟨Z705,(R Z1656 u94 94),(R (R (R Z3232 u61 61) u64 64) u191 191),Z4087⟩⟩,⟨⟨Z160,(R u114 Z910 114),(R u57 Z2067 57),Z3690⟩,⟨Z452,Z1187,Z2346,Z3939⟩,⟨Z578,(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2757,(R Z4015 u126 126)⟩,⟨(R u71 Z748 71),(R u114 Z1758 114),Z3328,(R Z4107 u100 100)⟩⟩,⟨⟨(R u7 Z304 7),Z982,Z2161,Z3774⟩,⟨Z473,Z1222,Z2383,(R Z3958 u126 126)⟩,⟨(R (R Z625 u5 5) u29 29),Z1559,(R Z2832 u51 51),Z4035⟩,⟨Z775,(R u37 Z1876 37),Z3424,(R Z4129 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
