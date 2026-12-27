import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912539772) (lf 155653) (lf 155653)) (lf 8486285992611741450374) (lf 1712209) (lf 1153054011731607728)) (node (node (lf 3288473609) (lf 13087637548) (lf 3288473609) (lf 3288473609)) (lf 35737416622125) (lf 1558297154291458074) (lf 3227907)) (node (node (lf 1261025489527685140) (lf 14362894422) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 172627285327898) (lf 1585320401457250336) (lf 3359031)) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (lf 55530505183301) (lf 68727060930667) (lf 3506539))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 14430150867) (lf 25233924200)) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 68725718605853) (lf 3178765)) (node (node (lf 50031738707987) (lf 14227767368) (lf 50031738707987) (lf 50031738707987)) (lf 2072733) (lf 1603340847951945764) (lf 3195205)) (node (lf 123708011454623) (lf 57729796874309) (lf 110016824868412175078228012) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 13892812828) (lf 40134926082057) (lf 40134926082057)) (lf 59926672416811) (lf 121510599237829) (lf 208915598770268)) (node (node (lf 10537312403) (lf 12482838586) (lf 10537312403) (lf 10537312403)) (lf 1532083) (lf 139103053766869) (lf 3375385)) (node (node (lf 18143888187405) (lf 16107044943) (lf 18143888187405) (lf 18143888187405)) (lf 106115691372719) (lf 130857387475110) (lf 3490125)) (node (lf 11476983971) (lf 1794253) (lf 8855504637150434525356) (lf 10201653272))) (node (node (node (lf 253969) (lf 11274879016) (lf 253969) (lf 253969)) (lf 7449468971) (lf 999917878962176198) (lf 1153061708313116862)) (node (node (lf 118207768879251) (lf 13893107776) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552431766) (lf 53332690034719) (lf 3227941)) (node (node (lf 6375858207) (lf 123159664394326) (lf 6375858207) (lf 6375858207)) (lf 175926223028272) (lf 66528037642313) (lf 3162463)) (node (lf 30239724216359) (lf 14832771277) (lf 1974385) (lf 1695879)))) (node (node (node (node (lf 1204359) (lf 92369177608216) (lf 1204359) (lf 1204359)) (lf 57727649128457) (lf 53331750363153) (lf 1728691)) (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (lf 35737416605737) (lf 14967070931) (lf 3326211)) (node (node (lf 88520954929301) (lf 15302418532) (lf 88520954929301) (lf 88520954929301)) (lf 16845889723) (lf 123710025179345) (lf 3440955)) (node (node (lf 35736342732817) (lf 138553901154406) (lf 35736342732817) (lf 35736342732817)) (lf 55531042086981) (lf 68726792478765) (lf 3309935))) (node (node (node (lf 319495) (lf 10201530392) (lf 319495) (lf 319495)) (lf 58827026554915) (lf 14430134419) (lf 16980598971)) (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 68725987057741) (lf 3211535)) (node (node (lf 120407060603027) (lf 15435874376) (lf 120407060603027) (lf 120407060603027)) (lf 35738356244527) (lf 1933541) (lf 3342663)) (node (lf 106113677861009) (lf 12101532530700077023300) (lf 139104127639781) (lf 3187075))) (node (node (node (lf 83572548509830) (lf 125354795368476) (lf 83572548509830) (lf 83572548509830)) (lf 59926403915789) (lf 990910679573217428) (lf 16980484317)) (node (node (lf 117108525703317) (lf 117660227125306) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 123709890928797) (lf 3490073)) (node (node (lf 10478164982626875818004) (lf 16912449615) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 140200686117023) (lf 66528037642343) (lf 3342673)) (node (lf 24741763391523) (lf 1925339) (lf 62129856929895) (lf 11275395112))) (node (node (node (lf 647215) (lf 117659019165736) (lf 647215) (lf 647215)) (lf 11879702695) (lf 999917328870719638) (lf 141304359002305)) (node (node (lf 100615985488019) (lf 125357211287616) (lf 100615985488019) (lf 100615985488019)) (lf 12416639129) (lf 140202833862871) (lf 3408169)) (node (node (lf 10671579287) (lf 14362280022) (lf 10671579287) (lf 10671579287)) (lf 175926222913568) (lf 1925227) (lf 3318163)) (node (lf 88859811084653856798556166) (lf 13758931085) (lf 13577312605488510992464) (lf 14362402902)))) (node (node (node (node (lf 1597603) (lf 105563317338136) (lf 1597603) (lf 1597603)) (lf 10920940888539839889416) (lf 101553901283135817486237712) (lf 991319)) (node (node (lf 14026940553) (lf 126455380754476) (lf 14026940553) (lf 14026940553)) (lf 62126769446957) (lf 16846119067) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 16107724912) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1532061) (lf 141302345441441) (lf 3375425)) (node (node (lf 53328528744465) (lf 139654083887216) (lf 53328528744465) (lf 53328528744465)) (lf 125908377247941) (lf 68727060930637) (lf 3457393))) (node (node (node (lf 1368199) (lf 94568469331996) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 51132995510293) (lf 16846250171)) (node (node (lf 15944596496389) (lf 126456051843126) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833297) (lf 51132995575837) (lf 3326223)) (node (node (lf 981871590655615122) (lf 17046683720) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356211743) (lf 1892455) (lf 3490121)) (node (lf 7084274890716363292816) (lf 647245) (lf 132507057823917) (lf 3416479))) (node (node (node (lf 24740957888517) (lf 138548935098396) (lf 24740957888517) (lf 24740957888517)) (lf 11068532859376786243596) (lf 1761367) (lf 141304358985967)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 12349489300) (lf 121510330736797) (lf 3326235)) (node (node (lf 8117288054694580748428) (lf 117661971955796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551866527) (lf 66527500754985) (lf 3473749)) (node (lf 55528357437477) (lf 6241787981) (lf 140203907735787) (lf 12214919222))) (node (node (node (lf 1433745) (lf 131952670539816) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 123709622493337) (lf 141304224686305)) (node (node (lf 7895918115861830975622) (lf 138551351017536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953526441) (lf 8265145767599913156766) (lf 3522857)) (node (node (lf 14966579351) (lf 126458870415456) (lf 14966579351) (lf 14966579351)) (lf 17248559289) (lf 16040960235) (lf 3514795)) (node (lf 100617059377319) (lf 663631) (lf 13577312605488242360368) (lf 15301927012)))) (node (node (node (node (lf 2483134469) (lf 10201194520) (lf 2483134469) (lf 2483134469)) (lf 101166882300070) (lf 132505178579089) (lf 1040439)) (node (node (lf 7674638256168252833928) (lf 139649520484396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 68725987057755) (lf 3178761)) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (lf 1581213) (lf 9445746397715736690848) (lf 3506497)) (node (lf 87046201075363972919820304) (lf 56630687899719) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 10469531676) (lf 40133852209157) (lf 40133852209157)) (lf 1053944578930204834) (lf 1531274456545656852) (lf 208915598770268)) (node (node (lf 10182981046450943836164) (lf 139650191573046) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 132504104607889) (lf 105181121531399715726917660) (lf 3162391)) (node (node (lf 18143888236565) (lf 15033172047) (lf 18143888236565) (lf 18143888236565)) (lf 96114251527134608588390430) (lf 15973802150) (lf 3260747)) (node (lf 1335331) (lf 876623) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 95118293082253) (lf 102265856147496) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 122609976631495) (lf 140203773386943)) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (lf 105015642841239) (lf 9298154428528259072156) (lf 3178785)) (node (node (lf 2080595991) (lf 131955623329876) (lf 2080595991) (lf 2080595991)) (lf 9371810785588751483038) (lf 62129454227497) (lf 3539287)) (node (lf 1368103) (lf 7315628109) (lf 140203773485287) (lf 12886007872))) (node (node (node (lf 927837191354318982) (lf 100067101294636) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 1794139) (lf 1157563658807279808)) (node (node (lf 18143619768329) (lf 1597519) (lf 18143619768329) (lf 18143619768329)) (lf 1531963) (lf 53332555735073) (lf 3391789)) (node (node (lf 35736342749213) (lf 139653010145376) (lf 35736342749213) (lf 35736342749213)) (lf 1614019) (lf 16846250155) (lf 3424613)) (node (lf 127005338427555) (lf 1712335) (lf 1153054011731837136) (lf 16107233392))))) (node (node (node (node (node (lf 548869) (lf 17046683655) (lf 548869) (lf 548869)) (lf 1384489) (lf 53331750395977) (lf 1153054011597390000)) (node (node (lf 5435957257) (lf 11543314476) (lf 5435957257) (lf 5435957257)) (lf 35737416622121) (lf 14967087323) (lf 3252619)) (node (node (lf 1261021641035644936) (lf 15033172035) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1414164371814563866) (lf 1585320401323032608) (lf 3408183)) (node (node (lf 18143888220177) (lf 139653278580836) (lf 18143888220177) (lf 18143888220177)) (lf 55531042054213) (lf 62129722712109) (lf 3178861))) (node (node (node (lf 78582687194285503361908741) (lf 125354526933016) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 32438747504683) (lf 14698586323) (lf 17114833147)) (node (node (lf 10403111059) (lf 12214403126) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 53332555767885) (lf 3195149)) (node (node (lf 10404368998033204142098) (lf 14362001480) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1135012671697289372) (lf 1603338648727093284) (lf 3227973)) (node (lf 88521223381137) (lf 44535120437257) (lf 132507057873125) (lf 3473785))) (node (node (node (lf 79791760533807327459983364) (lf 116558702215196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 24741897609229) (lf 119311307415701) (lf 17249050875)) (node (node (lf 117108525670547) (lf 12482895930) (lf 117108525670547) (lf 117108525670547)) (lf 1466531) (lf 121510733455517) (lf 3408153)) (node (node (lf 51129505521685) (lf 16107823216) (lf 51129505521685) (lf 51129505521685)) (lf 106115691372703) (lf 66527500755045) (lf 3178833)) (node (lf 12013854883) (lf 1925325) (lf 9298240007368015970476) (lf 10469212167))) (node (node (node (lf 647185) (lf 11274936360) (lf 647185) (lf 647185)) (lf 4228243495) (lf 999917878962176150) (lf 1148555359906676926)) (node (node (lf 100615985504407) (lf 116561118134336) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 53332690001951) (lf 3227943)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 175926223028256) (lf 66528037642281) (lf 3211615)) (node (lf 56628003282983) (lf 15906513101) (lf 62129722695729) (lf 14227767303)))) (node (node (node (node (lf 1335431) (lf 94568200896536) (lf 1335431) (lf 1335431)) (lf 10920688686960707141640) (lf 62127843385361) (lf 16778936498)) (node (node (lf 82209907429036952849055752) (lf 117659287601196) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26941055115281) (lf 16846151899) (lf 3350935)) (node (node (lf 101715094462613) (lf 15435874371) (lf 101715094462613) (lf 101715094462613)) (lf 9224227823600260169882) (lf 123710025113761) (lf 3277119)) (node (node (lf 53328528777233) (lf 139653412798566) (lf 53328528777233) (lf 53328528777233)) (lf 55531042021381) (lf 68727060930661) (lf 3342703))) (node (node (node (lf 581639) (lf 138548666662936) (lf 581639) (lf 581639)) (lf 58827831894059) (lf 14698569875) (lf 17114816747)) (node (node (lf 15944596496403) (lf 117659958689846) (lf 15944596496403) (lf 15944596496403)) (lf 97318390276241) (lf 53332555702301) (lf 3244303)) (node (node (lf 120407194820755) (lf 16107044936) (lf 120407194820755) (lf 120407194820755)) (lf 35738356244511) (lf 15839568068) (lf 3408201)) (node (lf 123705863905425) (lf 12101532526851584983048) (lf 130307900350637) (lf 3219847))) (node (node (node (lf 92369178402950) (lf 126454307012636) (lf 92369178402950) (lf 92369178402950)) (lf 11068262641749675245580) (lf 972894631594852500) (lf 1153060609606910172)) (node (node (lf 14295441557) (lf 123157785346106) (lf 14295441557) (lf 14295441557)) (lf 12282388627) (lf 139103322218701) (lf 3522841)) (node (node (lf 10478164982626875817996) (lf 16913129596) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 105015911309487) (lf 62129454243913) (lf 3375445)) (node (lf 55528088969251) (lf 1053962173398220994) (lf 62129856929839) (lf 11543085063))) (node (node (node (lf 9961593105864873607174) (lf 123156577386536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 123709622509781) (lf 141304358904033)) (node (node (lf 118209782145171) (lf 126456722931776) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719529) (lf 140202833862815) (lf 3424553)) (node (node (lf 12819095707) (lf 138552827412566) (lf 12819095707) (lf 12819095707)) (lf 12953575585) (lf 7315742763) (lf 3408225)) (node (lf 88859811120685952352403462) (lf 15906611405) (lf 13577312605488510992432) (lf 15033171975)))) (node (node (node (node (lf 106663500726406) (lf 10201096216) (lf 106663500726406) (lf 106663500726406)) (lf 10920940892388331929608) (lf 101553901350691461298487312) (lf 991287)) (node (node (lf 11879587985) (lf 131952938975276) (lf 11879587985) (lf 11879587985)) (lf 62125695672337) (lf 9224371956933029675162) (lf 3514795)) (node (node (lf 7969822190145161576596) (lf 983107) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 2072763) (lf 9445746397716005191888) (lf 3408193)) (node (node (lf 53330676293657) (lf 16912449656) (lf 53330676293657) (lf 53330676293657)) (lf 116561924366530) (lf 68727060930605) (lf 3482023))) (node (node (node (lf 1630343) (lf 100066027552796) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 186923151433796) (lf 16846119099)) (node (node (lf 46731190542357) (lf 131953610063926) (lf 46731190542357) (lf 46731190542357)) (lf 106114751733905) (lf 68725718556701) (lf 3490065)) (node (node (lf 981886983952629915) (lf 14227767375) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823350956087) (lf 61029808136231) (lf 3162443)) (node (lf 8264866511433774596240) (lf 745549) (lf 139104396091597) (lf 3441021))) (node (node (node (lf 42334217805837) (lf 139648446742556) (lf 42334217805837) (lf 42334217805837)) (lf 11879686315) (lf 1540282755446259734) (lf 140204578824415)) (node (node (lf 30238247673875) (lf 12483231802) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 139103053717661) (lf 3391773)) (node (node (lf 2214846491) (lf 123159530176596) (lf 2214846491) (lf 2214846491)) (lf 140200551833775) (lf 57731273269289) (lf 3490133)) (node (lf 55528088969221) (lf 7315529805) (lf 140203907735783) (lf 12482723847))) (node (node (node (lf 1302663) (lf 11275272232) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 119311374647448) (lf 141304224686273)) (node (node (lf 7896026205551489900678) (lf 139650862661696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12953526425) (lf 9371954918371161129118) (lf 3162411)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (lf 9445602264933327044768) (lf 16846266603) (lf 3539297)) (node (lf 127005338443943) (lf 647239) (lf 13577312604388730732592) (lf 15435874311)))) (node (node (node (node (lf 4630618117) (lf 13892780056) (lf 4630618117) (lf 4630618117)) (lf 101166412513416) (lf 132506252353681) (lf 843863)) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 53332555816989) (lf 3211529)) (node (node (lf 32437673631771) (lf 17046683715) (lf 32437673631771) (lf 32437673631771)) (lf 2072769) (lf 9445746396616225063072) (lf 3522881)) (node (lf 123705863954589) (lf 98531217821735768159698950) (lf 59930162339885) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 121510330785989) (lf 25502392428)) (node (node (lf 86321931657363) (lf 105565599039546) (lf 86321931657363) (lf 86321931657363)) (lf 8855234388183685070992) (lf 123709890978005) (lf 3211543)) (node (node (lf 51129505521691) (lf 15301640271) (lf 51129505521691) (lf 51129505521691)) (lf 96114251522628260181950494) (lf 130857387475110) (lf 3293515)) (node (lf 2617548835) (lf 876635) (lf 139104127590573) (lf 3359103))) (node (node (node (lf 112710479126669) (lf 105564391079976) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 122609976631447) (lf 1153061709118554334)) (node (node (lf 47832447000599) (lf 13087801408) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552530086) (lf 9298167940976408625308) (lf 3211553)) (node (node (lf 4228112411) (lf 14228062292) (lf 4228112411) (lf 4228112411)) (lf 1581121) (lf 66527500738633) (lf 3359067)) (node (lf 25841275035683) (lf 7315496973) (lf 140203773452463) (lf 1597575))) (node (node (node (lf 1187857) (lf 102266124582956) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 6376104027) (lf 3162371)) (node (node (lf 18143619751945) (lf 14227767363) (lf 18143619751945) (lf 18143619751945)) (lf 1414164371814563866) (lf 1585320401457348688) (lf 3522861)) (node (node (lf 53328528793629) (lf 126459138850916) (lf 53328528793629) (lf 53328528793629)) (lf 1630403) (lf 1126030764565946538) (lf 3457381)) (node (lf 127005875298467) (lf 1695943) (lf 1153054011731837104) (lf 983047))))) (node (node (node (node (node (lf 548883) (lf 17046757502) (lf 548883) (lf 548883)) (lf 26940786647049) (lf 62128917192781) (lf 2056403)) (node (node (lf 3288604689) (lf 11543371820) (lf 3288604689) (lf 3288604689)) (lf 62125695688745) (lf 14832853203) (lf 3285391)) (node (node (lf 1261025489527685128) (lf 15033983072) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12819325099) (lf 123710025212121) (lf 3359035)) (node (node (lf 35736342732825) (lf 131956831289446) (lf 35736342732825) (lf 35736342732825)) (lf 46734143692805) (lf 68726792478821) (lf 3309933))) (node (node (node (lf 73735) (lf 126454038577176) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 14295916691) (lf 16980599019)) (node (node (lf 14161207443) (lf 12214460470) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 68725987057749) (lf 3326221)) (node (node (lf 10404369013426501148690) (lf 15033172040) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1564735) (lf 13134568226422339960868) (lf 3342661)) (node (lf 123705863938201) (lf 57729259970569) (lf 139104396091627) (lf 3506553))) (node (node (node (lf 79791760605864921497911300) (lf 117658213859356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 59926403964965) (lf 121510330671253) (lf 141304224653533)) (node (node (lf 14295408787) (lf 13893058618) (lf 14295408787) (lf 14295408787)) (lf 1466515) (lf 123709890928845) (lf 3424537)) (node (node (lf 51129237020685) (lf 983119) (lf 51129237020685) (lf 51129237020685)) (lf 140200686117047) (lf 57731273498697) (lf 3211601)) (node (lf 12013887651) (lf 1794243) (lf 9298226494919463764140) (lf 10470088732))) (node (node (node (lf 253959) (lf 13892911144) (lf 253959) (lf 253959)) (lf 7449468967) (lf 972895731106496662) (lf 141304359002353)) (node (node (lf 118208171548823) (lf 117660629778496) (lf 118208171548823) (lf 118208171548823)) (lf 12953526455) (lf 105785658223678075989245982) (lf 3309863)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 1441187619047604256) (lf 62129453998121) (lf 3244383)) (node (lf 56628540153895) (lf 14832738501) (lf 62129722499121) (lf 14228185172)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 10920940892388331929636) (lf 62128917192721) (lf 1040505)) (node (node (lf 10805715081) (lf 123156845821996) (lf 10805715081) (lf 10805715081)) (lf 62125695672361) (lf 14967070875) (lf 3416479)) (node (node (lf 119307280507017) (lf 15436636262) (lf 119307280507017) (lf 119307280507017)) (lf 1581243) (lf 123709890961617) (lf 3309887)) (node (node (lf 53330676293661) (lf 16107110512) (lf 53330676293661) (lf 53330676293661)) (lf 97926090784102505085681668) (lf 62129722662989) (lf 3408241))) (node (node (node (lf 1122439) (lf 139648178307096) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 8043744303020015894674) (lf 17114816731)) (node (node (lf 46730922074131) (lf 123157516910646) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 68725987057693) (lf 3260687)) (node (node (lf 120409073868947) (lf 983112) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956091) (lf 1876164) (lf 3424585)) (node (lf 123708011454617) (lf 12101532530700077023240) (lf 139104396091621) (lf 3375485))) (node (node (node (lf 1155085) (lf 131951865233436) (lf 1155085) (lf 1155085)) (lf 11068532859376786292772) (lf 990909030104334484) (lf 2089087)) (node (node (lf 14295474325) (lf 125356808634426) (lf 14295474325) (lf 14295474325)) (lf 1466517) (lf 123709890863261) (lf 3195163)) (node (node (lf 10478164980977407000588) (lf 17046683727) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 140200551866551) (lf 62129454243881) (lf 3391829)) (node (lf 55528357404707) (lf 1679437) (lf 110621361574202983892762670) (lf 11543830572))) (node (node (node (lf 1187975) (lf 125355600674856) (lf 1187975) (lf 1187975)) (lf 16040468655) (lf 119311441764505) (lf 141304358904001)) (node (node (lf 118209782210711) (lf 131954281152576) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719513) (lf 140202699612375) (lf 3457321)) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (lf 17248559295) (lf 7449960491) (lf 3440993)) (node (lf 100616656707747) (lf 14832738445) (lf 111225344864161882050265136) (lf 15033491552)))) (node (node (node (node (lf 872488965) (lf 13087473688) (lf 872488965) (lf 872488965)) (lf 10920940892388331913224) (lf 132506252353741) (lf 1040487)) (node (node (lf 14027071633) (lf 11543707692) (lf 14027071633) (lf 14027071633)) (lf 35737416572945) (lf 1810525) (lf 3522821)) (node (node (lf 7969822186296669536392) (lf 1597560) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550774941) (lf 9445746397716005191840) (lf 3440961)) (node (node (lf 53330676293649) (lf 17046683768) (lf 53330676293649) (lf 53330676293649)) (lf 125358017388738) (lf 62129722466349) (lf 3506545))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 186923151433748) (lf 9372081034554964132026)) (node (node (lf 46730922074117) (lf 12214796342) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607913) (lf 68725718491165) (lf 3391763)) (node (node (lf 981886983952621714) (lf 14228774996) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956079) (lf 131407143297191) (lf 3195211)) (node (lf 8265006124671624773784) (lf 876621) (lf 139104396091565) (lf 3473789))) (node (node (node (lf 9887797112474236461060) (lf 94569274638376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15906250925) (lf 122610110881991) (lf 140204578824383)) (node (node (lf 47830433718291) (lf 138550948364346) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 8265136760400524181660) (lf 3440925)) (node (node (lf 2214846487) (lf 125358553464916) (lf 2214846487) (lf 2214846487)) (lf 140200551833759) (lf 66528037642341) (lf 3539285)) (node (lf 55528357404677) (lf 6241755205) (lf 132507192058031) (lf 12483354682))) (node (node (node (lf 1433735) (lf 138549740404776) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 123159866687640) (lf 141304224555201)) (node (node (lf 7896026205551422750854) (lf 589891) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416524441) (lf 9371950412022486253726) (lf 3195179)) (node (node (lf 1318945) (lf 15033368672) (lf 1318945) (lf 1318945)) (lf 565315) (lf 16846282987) (lf 3375461)) (node (lf 127005875314855) (lf 778319) (lf 141303419363565) (lf 15436144742)))) (node (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 828759099802173576) (lf 1008921229322190992) (lf 843831)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (lf 91882494649641645491191824) (lf 68725718605909) (lf 3227913)) (node (node (lf 32437539397651) (lf 17047249022) (lf 32437539397651) (lf 32437539397651)) (lf 1417373) (lf 59930162274341) (lf 3547567)) (node (lf 106113677910169) (lf 963883583311200390) (lf 68726792233005) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 10469572636) (lf 40133852274697) (lf 40133852274697)) (lf 26941055131685) (lf 121510330785941) (lf 25502392412)) (node (node (lf 10268876947) (lf 12482797626) (lf 10268876947) (lf 10268876947)) (lf 8855301943827497320592) (lf 139103322218715) (lf 3227927)) (node (node (lf 51129237069845) (lf 15435874383) (lf 51129237069845) (lf 51129237069845)) (lf 106115691405495) (lf 15503769766) (lf 3342667)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 130307497500845) (lf 3383707))) (node (node (node (lf 112161730035853) (lf 11274838056) (lf 112161730035853) (lf 112161730035853)) (lf 3154468903) (lf 118211661586583) (lf 1153061709118554302)) (node (node (lf 84023517546408279781031942) (lf 12885491776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 855785096552530070) (lf 1826911) (lf 3326241)) (node (node (lf 4228112407) (lf 138552693194836) (lf 4228112407) (lf 4228112407)) (lf 35738356162593) (lf 66527500738601) (lf 3178845)) (node (lf 30239321546787) (lf 100344827939109294114897932) (lf 8855513644349823500462) (lf 1105992))) (node (node (node (lf 1140957193) (lf 105564659515436) (lf 1140957193) (lf 1140957193)) (lf 1450033) (lf 6241869851) (lf 3187075)) (node (node (lf 10330320810210796666888) (lf 14228676692) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 172627486793770) (lf 12986944728738600452128) (lf 3178801)) (node (node (lf 35736342749209) (lf 131956697071716) (lf 35736342749209) (lf 35736342749209)) (lf 1728707) (lf 1941613) (lf 3506533)) (node (lf 127005875364007) (lf 1827023) (lf 1085498367919390896) (lf 1106040))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 85772107743256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727112224777) (lf 62128917192777) (lf 2056371)) (node (node (lf 5436088337) (lf 13892943916) (lf 5436088337) (lf 5436088337)) (lf 62126769446959) (lf 16846135515) (lf 3293443)) (node (node (lf 1261025489527668744) (lf 15301640259) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12819325083) (lf 123710025212113) (lf 3391803)) (node (node (lf 53328528777241) (lf 15436021862) (lf 53328528777241) (lf 53328528777241)) (lf 55530236715013) (lf 59930565189677) (lf 3285391))) (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 14698602707) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 13893025846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607919) (lf 53332555767837) (lf 3162383)) (node (node (lf 87421711769747) (lf 15301640264) (lf 87421711769747) (lf 87421711769747)) (lf 35738356244535) (lf 15839568068) (lf 3227975)) (node (lf 123705863938193) (lf 57729796874249) (lf 132507057873069) (lf 3539321))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 59926672416781) (lf 990910679573217476) (lf 17249050845)) (node (node (lf 10537345173) (lf 116560715481146) (lf 10537345173) (lf 10537345173)) (lf 12550856883) (lf 139103322218709) (lf 3473689)) (node (node (lf 10477894764999764770828) (lf 1695864) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 140200686117039) (lf 57731273498665) (lf 3244369)) (node (lf 97867944738979) (lf 1925315) (lf 1957999) (lf 11274616839))) (node (node (node (lf 647199) (lf 116559507521576) (lf 647199) (lf 647199)) (lf 7449600047) (lf 999917878962077846) (lf 141304359002337)) (node (node (lf 118209782161559) (lf 123158187999296) (lf 118209782161559) (lf 118209782161559)) (lf 12416639145) (lf 140202833862875) (lf 3326247)) (node (node (lf 14966595743) (lf 131955757547606) (lf 14966595743) (lf 14966595743)) (lf 1441187619047604256) (lf 66527500509225) (lf 3277151)) (node (lf 30239724199971) (lf 15906480325) (lf 62129454063665) (lf 14362001415)))) (node (node (node (node (lf 1597587) (lf 102264782405656) (lf 1597587) (lf 1597587)) (lf 89464347790445215167578120) (lf 101553310987325458780586000) (lf 991335)) (node (node (lf 11879456905) (lf 125355869110316) (lf 11879456905) (lf 11879456905)) (lf 35737416605713) (lf 14698569883) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 16107044931) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1532077) (lf 123709622460577) (lf 3350935)) (node (node (lf 35736342700049) (lf 138554572243056) (lf 35736342700049) (lf 35736342700049)) (lf 97926681079912863791333380) (lf 62129722662957) (lf 3441009))) (node (node (node (lf 1237127) (lf 92369446043676) (lf 1237127) (lf 1237127)) (lf 10994736881380318601250) (lf 1744981) (lf 17114816699)) (node (node (lf 46731190509587) (lf 125356540198966) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607917) (lf 68725718556749) (lf 3293455)) (node (node (lf 837756402579759250) (lf 16912449608) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356211759) (lf 15839568068) (lf 3457353)) (node (lf 123708011454609) (lf 12101532530700077006856) (lf 132507057823949) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 10469965852) (lf 24740957921293) (lf 24740957921293)) (lf 11068532859376786292748) (lf 990910679573102740) (lf 1720444884026638398)) (node (node (lf 954848893111279762) (lf 126456320278586) (lf 954848893111279762) (lf 954848893111279762)) (lf 1515669) (lf 139103053717709) (lf 3277083)) (node (node (lf 10478164982626875768844) (lf 17047347326) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 140200551866543) (lf 66527500755017) (lf 3424597)) (node (lf 24741763391493) (lf 5436448837) (lf 132507192090855) (lf 12214255623))) (node (node (node (lf 1302673) (lf 126455112319016) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 123709622509721) (lf 141304358772929)) (node (node (lf 6715326495144419672198) (lf 12885884992) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107875993) (lf 140202699579551) (lf 3506473)) (node (node (lf 12819095703) (lf 125359358771296) (lf 12819095703) (lf 12819095703)) (lf 141300197744817) (lf 1630363545496281130) (lf 3490145)) (node (lf 127004935774371) (lf 15906480269) (lf 13577312605488510795824) (lf 15301640199)))) (node (node (node (node (lf 4630585349) (lf 10201137176) (lf 4630585349) (lf 4630585349)) (lf 828759099802173576) (lf 123709085556881) (lf 1040471)) (node (node (lf 14027202705) (lf 138550008840236) (lf 14027202705) (lf 14027202705)) (lf 62126769446953) (lf 53332555817045) (lf 3547567)) (node (node (lf 7969822190145161560200) (lf 16912449603) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1581229) (lf 9445746397716005126304) (lf 3473729)) (node (node (lf 87046200935750735069642768) (lf 139654889193596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1630279) (lf 68726792429645) (lf 3539313))) (node (node (node (lf 22541666164741) (lf 105563585773596) (lf 22541666164741) (lf 22541666164741)) (lf 1053944579064430763) (lf 186922681532436) (lf 2072701)) (node (node (lf 46731190509573) (lf 138550679928886) (lf 46731190509573) (lf 46731190509573)) (lf 132503030800529) (lf 105180088500219139439820828) (lf 3227925)) (node (node (lf 1286173) (lf 14362001487) (lf 1286173) (lf 1286173)) (lf 69823350956063) (lf 15973802182) (lf 3244363)) (node (lf 8265006124671490523280) (lf 745551) (lf 132507057627309) (lf 3506557))) (node (node (node (lf 9887797121270329483268) (lf 100066832859176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719403) (lf 119311441649815) (lf 140204578693311)) (node (node (lf 30238650343447) (lf 139650460008506) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091735) (lf 9298167940976811344028) (lf 3522845)) (node (node (lf 4228128799) (lf 126458065109076) (lf 4228128799) (lf 4228128799)) (lf 7084410014100092207262) (lf 62129454227529) (lf 3408215)) (node (lf 10773348923200854310916) (lf 5167947789) (lf 140203907735727) (lf 12885426183))) (node (node (node (lf 1433759) (lf 139649252048936) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 123159866671256) (lf 141303419248833)) (node (node (lf 1253401) (lf 1597512) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 1843297) (lf 3309867)) (node (node (lf 18144022470681) (lf 138553498501216) (lf 18144022470681) (lf 18144022470681)) (lf 581699) (lf 16040943787) (lf 3391845)) (node (lf 100617059360931) (lf 909391) (lf 132507192107217) (lf 16107044871)))) (node (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (lf 101166882300040) (lf 1080978823360118928) (lf 712759)) (node (node (lf 1234000593027235859) (lf 12214362166) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 97318524526761) (lf 51133398294557) (lf 3326217)) (node (node (lf 50031738724379) (lf 647240) (lf 50031738724379) (lf 50031738724379)) (lf 2072749) (lf 1603340847951945796) (lf 3178821)) (node (lf 123705863954585) (lf 1035941177349128326) (lf 110016382146554406048989228) (lf 3424633))) (node (node (node (lf 40134926016521) (lf 10469629980) (lf 40134926016521) (lf 40134926016521)) (lf 26941055131661) (lf 117112149942421) (lf 208915598770268)) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (lf 1499315) (lf 123709890977949) (lf 3277079)) (node (node (lf 51129237069837) (lf 15436734566) (lf 51129237069837) (lf 51129237069837)) (lf 140200686117051) (lf 130857387475110) (lf 3457357)) (node (lf 1306066984232058915) (lf 1679555) (lf 139104127393965) (lf 10200743943))) (node (node (node (lf 139271) (lf 13087604776) (lf 139271) (lf 139271)) (lf 4228243499) (lf 122609976533143) (lf 1153061709118423230)) (node (node (lf 100615582834835) (lf 12885549120) (lf 100615582834835) (lf 100615582834835)) (lf 828762948696850582) (lf 53332690034775) (lf 3359011)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (lf 1441187619047604256) (lf 57731139051561) (lf 3277149)) (node (lf 56627600613411) (lf 14027432133) (lf 9372022478413690945710) (lf 1105999))) (node (node (node (lf 2214731785) (lf 11543273516) (lf 2214731785) (lf 2214731785)) (lf 26941189365801) (lf 6376087579) (lf 3195139)) (node (node (lf 10330320810210796666888) (lf 14362001475) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 172627486793754) (lf 1585320401457348640) (lf 3309873)) (node (node (lf 53328528793625) (lf 15301804132) (lf 53328528793625) (lf 53328528793625)) (lf 1613893) (lf 62129722712165) (lf 3539301)) (node (lf 6715398561535624495238) (lf 1958095) (lf 9445818464107209818288) (lf 16912449543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc9c4ccc29106c1 0x22bc2aa88b29337 0x15542a18984933b 0x25ec2a4897c933f) (w 0x12ac281499f933e 0xe0c2194405880a 0x268e0fa821c9343 0x26960d3819b00f1)) (q (w 0xa6c35387a90df9 0x1ec43ce429b80d6 0x1a2c34446fd8f5e 0xadc3004689800e) (w 0x15f429449a78836 0x1a043cc87369353 0xd5a4d5c007077a 0x14a24d6c06f00e2))) (q (q (w 0x1ec43a649af8b5a 0xf2a4d9c7131363 0x1c6a4dac4c1099e 0x109c234471b8d2e) (w 0x26e63c9877a936f 0x1a0600386830d01 0x1ac33f87ab0d51 0x47408d8683800e)) (q (w 0x26ee0a7814900a2 0x1e7c4dec7a10e29 0xb424e0c363137f 0x24430149c385d2) (w 0x1c024e2c2b7043e 0xafc30547018f7a 0x2726023821e938f 0xba44e5c0cb05a1)))) (q (q (q (w 0x106c28b49cd857e 0x274606382d0939f 0x1c4c4e9c7b10f5d 0xd8c4ebc63d13ab) (w 0x276e3d8871293b3 0x27624eec9d506c5 0x9f430149df8326 0x1a4e349875293c3)) (q (w 0x8723a9c19306c5 0x279615b89e3808e 0x10d24f3c5b10a51 0x9041b049b39366) (w 0x13fa120c2fd0c76 0x1a2c35849e9895a 0x1ac6394868b80d6 0x1a62394c4950c81))) (q (q (w 0x1ac02286a70f52 0x27b601a810493d7 0x18f24f7c4b30869 0x109422449f18966) (w 0x1ef43d640bf817e 0x27d63d886c293e7 0xf2a4fbc42108c1 0x182a4fcc4cd097e)) (q (w 0xe4429349fb8846 0x27fe0fa853c93fb 0xa24500c18506d1 0x5a405180ee9407) (w 0x281e3d0879e940b 0x13fa3ddc7bd0f75 0xb42504c4a7031a 0x274c3c64a0b8c12))))) (q (q (q (q (w 0x283e3d8876a941b 0x284627f87af8f5e 0x1c643b7c7710edd 0xda250ac4ff1427) (w 0x131c2244a1793aa 0x286e26484489433 0x3c250ec5ab0a51 0x287e16d82df02de)) (q (w 0xef435487ab0e69 0x1ea435c4a2180d6 0x288e17a88728d73 0x289617982f510b5) (w 0x4a513c66711cd 0x1de245fc8bf0faa 0x109405347798f42 0x1f9449a80789453))) (q (q (w 0x23f647e80129457 0x1bd24edc9db0da5 0x283c3a646f58f56 0x1be2516c503141f) (w 0x1eac36646f98f62 0x10e2517c6bb0d9b 0x26fc1b34a31894e 0x28d627484629467)) (q (w 0x28de281868f0ed9 0x1dda51cc4230891 0x28f63c68a3b8f62 0x1b5a51fc2a300f1) (w 0x7c410e46d78d2e 0x59403c4a418546 0x1eda522c26b1487 0xd041704a478ee2)))) (q (q (q (w 0x1e4c3a84a4983e2 0xd1432e4a4b8ef6 0x293e2a18522949b 0x29460f682c905bd) (w 0x18ea529c7930f69 0x26fc1b44a558b32 0x2966317830a94af 0x1e8a4e5c2f51395)) (q (w 0x174c32e4a5b8d22 0x297e311864a94bb 0x86a530c5d700f1 0xf943254a6383ea) (w 0xd5416e4a6587ce 0x146c0b381b094cf 0x1ec43694a698a26 0x29ae2dd85288da7))) (q (q (w 0x1e2536c1f100f1 0xf2a537c3470692 0xb72538c6250c4e 0x13a432f4a73869a) (w 0x23b253bc66714eb 0x1e253cc8e90b5a 0x10da53dc34f06a2 0x1c4c346c68d0e9a)) (q (w 0xc9c17f4a7d86d2 0x1cd639a83bc94ff 0x1ecc3a7c7a10e9d 0x18f44ea83649503) (w 0x159c3104a83864e 0x6d403781b6950b 0x6de0b5812e836b 0x17ca543c7a10f65)))))) (q (q (q (q (q (w 0x1eac33f4a89881a 0x19f439983bc9517 0x24c13680788e67 0xae41538078951b) (w 0x29763118a5c951f 0x174c548c1f50a71 0x184c42988331527 0x153c417884b0c1a)) (q (w 0x2a56310883d0ace 0x2a5e31085611079 0x2a5654b8a951099 0x1e254bc5a30a4d) (w 0x27cc3824a99854a 0x2a6e0ba836293e7 0x14da54ec0e300f1 0x16942fc4a9f8b9e))) (q (q (w 0x24c03c4aa18ba2 0x1bf431d416782ce 0x1ab43c3870a9547 0x103a552c06b0676) (w 0x1b643a181970082 0x98c03586a70cfa 0x19f6043820d042a 0x6a415982f706e5)) (q (w 0x2aa650b863a954f 0x7941064aab8326 0x1ddc2904aad8a8e 0x2abe4ea83608eef) (w 0x2ace1938ab18c76 0xb7a55ac2910b26 0x101c1d64ab781ce 0xb7a55dc5651573)))) (q (q (q (w 0x26f43624abd857e 0x2b06080835f157f 0xb7c16d80d1064a 0x2b1602089309587) (w 0x1e94563c7710d91 0x2b2e31081011593 0x1043108ac90205 0x2b3e0b48134959b)) (q (w 0x41a568c5291305 0x1a1439c4ac5958a 0xe0c4984685877a 0x2b4e0e782148e73) (w 0x14a256ac1ed05b5 0xad43014ad78b72 0x2b6e307898a95b3 0x61c56ec041020d))) (q (q (w 0x2b8607382dc95bf 0x10da571c3830871 0x163c2904ae58706 0x2ba62538ae295cf) (w 0x402567c0a3159d 0x155c2924aeb8326 0x1d4421b4aed8706 0x1ba2577c77b0d22)) (q (w 0x2bce2928af19476 0x1b1a3a6c9f50e99 0x41c363c6ed0f26 0x27d614b8041042a) (w 0xef257ac18506c5 0x184c45c47378e6e 0x2be6346879c95ef 0x214a57dc0eb05bd))))) (q (q (q (q (w 0xba4190882d0166 0x188c30380a905a2 0x2bf457c862095fb 0x188c30988b90706) (w 0x2bbe577852295f3 0x265257ec4070a05 0x1baa57cc62315f2 0x2bfe1b389bd937a)) (q (w 0x2652580c32110a5 0x2be63118af90ab6 0x29c2581ca130a05 0x2c1648e894f15ae) (w 0x2be63118af91306 0x2a12583c0b315bd 0xfa42974b0994ae 0x1bae3d086ea9617))) (q (q (w 0x24c24dec9bd0429 0x188257cc62315f2 0x2c360c68a5794ae 0x2b0a587c1f505b5) (w 0x187445c4b1183ea 0x2c4e0f781ed1316 0x1ac3a187a90d4d 0x22e258bc411162b)) (q (w 0x1a443764b1985b6 0xc941938b188d23 0x296c3764b198c0e 0x4d60b681348ddb) (w 0x5b628d83df088d 0x61452dc31b11e5 0x188c58dc32110a6 0x1814238816c963b)))) (q (q (q (w 0x214c0c68a5a963f 0x20b458f89790642 0x257c4da8a71163a 0x253c312891d15f2) (w 0x5b258ec1750c46 0x18444b6416d8c0a 0x2c22590c46b163f 0x181c1684b238512)) (q (w 0x2be44af80cb164b 0x2c8c43b82f50c46 0xc6c18f88f31132 0x188c4988b1d132a) (w 0x27f62dc89fc964f 0x2642582c6231609 0x2c3413e82910c06 0xc7c47988531132))) (q (q (w 0xf9c1ef831b0642 0x188c48e894f14e2 0x1c5458c83629653 0x1e7c43b868f1626) (w 0x226458686210512 0xc6c18f82cf11e6 0x214c58e862911ae 0x11340628013019a)) (q (w 0x253c31289b51652 0x247457c895f0c0a 0x24c2314c623100a 0x2c144c186290ab6) (w 0x18a631189950c46 0x1aa347c9fd1305 0x155452b46a98d52 0x23cc44c8291132a))))))) (q (q (q (q (q (q (w 0x188c58e831b063e 0x2c161488a5693fb 0x41c34bc6970d95 0x2c844ca46cb8f4e) (w 0x2be44af862912f2 0x24c3014b138c46 0xc84589816d14d2 0x26442d984150636)) (q (w 0x257c4da8a7113fa 0x253c312891d15f2 0x188c3148979164e 0x2be44af8a710d1e) (w 0x5b6311894f123a 0x5b2314c7a10d89 0x162c31d46438c86 0x1b1652386c88d1f))) (q (q (w 0x14b2364ca530ef5 0x1b2428f44438886 0x26d60f68a1e8ef7 0x18ec4feca0d0be5) (w 0x294e5408434948f 0x15f42974a718c7e 0x147a58cc37f1627 0x34c3414b1d8706)) (q (w 0x129421a4b2181ae 0x188451b879e964f 0x18242254a37880e 0xa2452b4b2985a2) (w 0x2c9c540863c9657 0x2cbe5518620965b 0x290a598c5550b16 0x290e16f82dd04ea)))) (q (q (q (w 0x1dda599c4c10925 0x2bc429047778f62 0xda2556c547155a 0xef259ac105157e) (w 0x12b431e473d8e7a 0x113c2108474966f 0x1c6c1b14b39889a 0x25b430f88b89677)) (q (w 0x29261758a48967b 0x1a7259fc5d30a6d 0x1e843c7469d8f32 0x36c0814b418f3e) (w 0x1c8e3cc87229687 0x19ee3d4867b000d 0x18f25a2c5770469 0x1f5403c4a87950e))) (q (q (w 0x136c1e084d68fab 0x136e2e9853889af 0x2d1e0f985db0a71 0x25f25a4c4070be5) (w 0x1e7a5a5c5990b26 0xd5403c479f950e 0x7d42ee4a8786a6 0xffc303857505b6)) (q (w 0x28fa2bac6610cbe 0x15444944a3f8566 0x153c4374b4d90c2 0x20ba5a6cb4d0ace) (w 0x14fa4fcc85f13f2 0x1e229fc0310066 0x2b6a1a0c3430682 0x38c5364adb8c1a))))) (q (q (q (q (w 0x118a536c2dd05b6 0xdfc29540e181c2 0x136609b84d8969f 0x22aa5a8c5b70bfd) (w 0x2d563088b538c26 0x1ab25abc60d15ed 0x158c43446ad8f0e 0x10042e385f08f0f)) (q (w 0x2d6e2ec865c96b3 0x1b6635387a90db1 0x1aa5aec55b10c1 0x174c2fd46d98db2) (w 0x70c3054b5f8cda 0xf841f585fe8387 0x1bf637e863896c3 0x1f525b1c5d10cb9))) (q (q (w 0x39c23347d5918a 0x2d9e529863c96cb 0xb6a5b4c4e90cc5 0xc41714b6b8c0e) (w 0x3b416e4b6d805e 0x8c611881c696df 0x2dc615882a100f1 0x29125b9c0eb05b9)) (q (w 0x1ef43824a458126 0x15742b1897c8e0b 0x2dde0f2821096eb 0x1a5bcc3830755) (w 0x7cc13d467f8cfe 0x2dee317866284f7 0x2a2e0038a8b0d75 0x1452356c6ad00d5)))) (q (q (q (w 0x15844594b7d89d2 0x2d6428b4b7f9146 0xbc5024b598cc2 0x2d161398b44940b) (w 0xe7a025c02d0095 0xffc2ef439f86f6 0xe761bd839c8bbf 0x13d2278c3fd09e1)) (q (w 0xde41ca44f587fa 0x10b61be842c872b 0x7fa279c3fd09e5 0xffc2ee41ff8062) (w 0x80601882008bbb 0x3ba079c02f01e5 0xbc07a40ef805e 0x3c601780f081eb))) (q (q (w 0x107a20ec3f90839 0xb402443f987f2 0x1261bc8392805b 0x2a320b3c3fd02cd) (w 0xd345bd439387fe 0x37601380dc87fb 0x103a209c3f10825 0xac1cd440f87e2)) (q (w 0x10e01280428057 0xe32022c0250089 0xfd4272438d86ea 0x107e1fb85cc8737) (w 0x10421c7c375071d 0xa40f4441187e2 0x7ae01481ea83d3 0x1482272c2eb1481)))))) (q (q (q (q (q (w 0x199455045cd8a86 0x2a362118b329483 0x27aa4fcc86513f1 0x158451b49eb804a) (w 0x27d62b289f4946f 0x29b2550c0271641 0xfc433e4a6d85de 0x1e34380068cfb)) (q (w 0x1aa011c6950045 0x1a9c03546878d56 0x1ae357806a8d2b 0x27a045c6b30115) (w 0x1b7c0df409f8d6a 0xef639d83bc837f 0xf72353c74107b9 0x1d6c24043dd8e7e))) (q (q (w 0x15be3c0856e8903 0x12020dfc7bd037d 0x1e4c39744818f7a 0x1abe3c987908d57) (w 0x1cc21eec79307b9 0x1dc404546b38ee2 0x1a9e3b886a68117 0x27a35ac7b10e0d)) (q (w 0x1e84396409f8f62 0x1bee38e86fa8dbf 0x8a378c71d0de1 0x1ea43b040238e3a) (w 0x1bce3d486f28e0f 0x1a8a34ac7a90d29 0x1eac39046a38f56 0x19fe3d5867e8e3b)))) (q (q (q (w 0x1c9a390c7ab0e69 0x1e6435b47278f32 0x1af63cc86bc8d6f 0x1b8a370c7990dc1) (w 0x1da400346e38f32 0x1ae3b4806a800f 0x1a7a1dec7690779 0x1c3c352469f8e1e)) (q (w 0x1b4638786d08d4b 0x1b9a36ec70f0db9 0xde400946e78e1e 0xefe1df801286f3) (w 0x4a1bec37d0025 0xdec00943c7878e 0xf161e2801286f7 0x4a387c8f90025))) (q (q (w 0x2204009472d91ee 0x1cc642f80128e5f 0x4a39ac91d0025 0x20ec009473b9212) (w 0x1d0648680128e7f 0x4a3adc9010025 0x2284009476191b6 0x1dc648a80128ed3)) (q (w 0x4a3c0c8150025 0x241400947919232 0x4e48880128f27 0xf2a007c00f0795) (w 0x1f6c1e540118022 0xfcc1bb802a8797 0xe7e1fd839e8057 0xdea1cec3fb0739))))) (q (q (q (q (w 0x1f7c387437b8066 0xf2e3f083ca8e1f 0x1cb23ccc6271519 0x1f34397472d8fba) (w 0x1cc63e487308e5f 0x1cea39ac8050e69 0x1f1439f473b8fe2 0x1d063fa87408e7f)) (q (w 0x23f23adc7e90eb5 0x1f643b047a18fca 0x1da63e887688ec3 0x1e023b8c7fd0ee1) (w 0x20043c847818f82 0x1e4e3f687928f23 0x2b32009c7f90025 0x55c33e47a98ace))) (q (q (w 0x1eae00787608cfb 0x1e823d8c3790899 0x4b41e247bd801e 0x1f16302844a825b) (w 0x1f36436858b10e1 0x183456d81fb0e69 0xfac1f3844c8fb7 0xb1c1a68a588fbf)) (q (w 0x1fb62ec857a8fc3 0xa1e14385811441 0x1fc620d866b0a35 0xbf240ac6050891) (w 0x74410a483b8446 0x13c204808a90bf 0x14a41f380488117 0xa442f948818a5a)))) (q (q (q (w 0x236e0e88ae69143 0x1ac61f986b10055 0x23de0ee81c90421 0x264a47cc28d0be5) (w 0x74429048fd8636 0x4400787709203 0x242630f881e920b 0x2aea3dec0110f79)) (q (w 0xc7c4ae490d8082 0x245625384349223 0x2466008800f0e7d 0x2476008800f117d) (w 0x1c543148add1259 0x2cc0c28af514b3 0x2aee1448360951b 0x140a566c2c30c15))) (q (q (w 0x101c56e83af0862 0x1fd2218c0410aca 0xc4019861d0a7a 0x3c008872e95cf) (w 0x10c60c984309643 0x8b600386f70459 0x1e42599c55f16f1 0x163c5764b798586)) (q (w 0x2e06060877096f7 0x1eae47080110f55 0x221c44985b31641 0xa2c027825091c3) (w 0x2e1611281be9707 0x24b25c3c4270c15 0x159410a4b898aca 0x6440834b8b8082)))))))) (q (q (q (q (q (q (q (w 0xc6c4774b8d8076 0x2e460598850971f 0x2e4e2af83830a45 0x17725cac321019d) (w 0x18a42184b9784da 0x1c643b787150dbe 0x296052860a8863 0x1e5248ac0b31229)) (q (w 0x10c41b447958ede 0x1c4c4d889148863 0x4400787689733 0x61442348a7914e) (w 0x2840784b9b8326 0xb6c16f816f173b 0x2e862b885dc973f 0xb7c05480d10205))) (q (q (w 0xafc10981d905a2 0x20c448088489747 0x1bc434b8ba2974b 0x1b0c4d88ae29747) (w 0x2ea63bf8522974f 0x148c5d5ca3b0e55 0x2e9c5834bad8756 0x1d0a583c0b3094e)) (q (w 0x1a1a5d3c4110e66 0x40a5d7c335066e 0x2c825d8c027004a 0x1894313852707be) (w 0x221c2d686030c96 0x4400948879126 0x3441714b21801e 0xcb457a4bb383b2)))) (q (q (q (w 0x185e30b8968976b 0x6140598a5906d1 0x2ede190884e94b3 0x2a36427832d1519) (w 0x2254427828914b1 0xc6c18f832111de 0x10d252cc82912b6 0x3440804497892e)) (q (w 0x2eee2bf85209773 0x2d225dec4010a01 0x64c2184bbf8aca 0x29644c94431852e) (w 0x44007873094b3 0x2f0e190882e9783 0x21ca432c8651781 0x2a2c06e4a5994b2))) (q (q (w 0x2f0623d84349517 0x2f1633486731321 0x2f14479866511d9 0xa0c1948360978b) (w 0xdc06e8102978f 0x1c7c35f838f0002 0x65d886950d5a 0x2f260be832b06c5)) (q (w 0x23725e5c375086d 0x2f042404bcd8f52 0x140a240c11f093e 0x48c2518a31079e) (w 0x37435d86cd0e42 0x128e24b8bcb013a 0xf5621a83d5086d 0x28c64a6866911bd))))) (q (q (q (q (w 0x8601b80210429 0x160c18d831f10f9 0x17c22e5c5cb0bd6 0x104203821304ca) (w 0x1e8c35787a70de2 0xfd42804bc1850a 0xca41b34bcf87e2 0x14741064bd18506)) (q (w 0xa142f885f304ca 0x83428e85ea97a7 0xbfc142826304ce 0x2f4c27c81010946) (w 0x1aa438f8bc1071e 0x125c5e587210e66 0x1dbc378879b0e0a 0x2ec43d186af0f4a))) (q (q (w 0x158c31087a70d2e 0x17ac10281028947 0xbf417f856d013a 0x2eec2bf81cb0cfe) (w 0x10455c44f99762 0x1c3419c84f9071e 0x1ac35486b10e3e 0x172a27ccbb10d2a)) (q (w 0x2f2c25184f9050a 0x1e9c34b879b0e0a 0x1e94359879d1476 0x158c31087a30d5e) (w 0xe1414280008947 0x1a5c25180210716 0x158c31087a70de2 0x183c3098611178a)))) (q (q (q (w 0x128e1ea8437086a 0x295a27cc37d0c15 0x14022e5c563052e 0x1d0c3b384110736) (w 0x2ae65e886950d5a 0x1e9c3d2871b0ede 0x10443b7850097a3 0x1c1c3a287190736)) (q (w 0xca438f871d06ce 0x15741048001071e 0x2b740838bd10c42 0x2a1455c47078326) (w 0x18a438c87a50eda 0x1c1e0c98707158e 0x1c7640186650fed 0x18a438c876d1571))) (q (q (w 0xdc1c28107158e 0x64c2e5871d0e0e 0x184c30884970946 0x18821c2c3d5086e) (w 0x158c3b684a3940e 0x19940c98941179e 0x188238ec94d1462 0x1d162b182971466)) (q (w 0x2a52518c17f1381 0xcac5188a338642 0x2b1c38c83629463 0x56438282fe9573) (w 0x1884565879b02ba 0x5fc5188bc50ac6 0x5fe38e8915070a 0x64c083820906d1)))))) (q (q (q (q (q (w 0x1e943108563178a 0x1d54349871b0d2e 0x9142d0417f82fe 0x17ac2f8867d0a3a) (w 0xeec23e841f0602 0x1d743c187890972 0xa5c194869500d6 0xf542e5818506c2)) (q (w 0xa5c3078435086e 0x1bc438d879b0e0a 0x1a5c5d887a30d5e 0xe162b186210f4e) (w 0x12e618f83211061 0xf461e883cf0871 0x5f43a2451d8be6 0xfdc2f845a18656))) (q (q (w 0x16841c2871d87e2 0xa5c31087a30d5e 0x19944b943858ac6 0x19c44bc47458cce) (w 0x23ca3aec7451322 0x19d44bc4783944e 0xe143c146758cd2 0x18843ce86751362)) (q (w 0x5fe0bf875d0ac6 0x158c5e2829506d1 0x2b1c38c87a50c42 0x1b2a513c191171a) (w 0x158c3c18621031e 0xec513875d0cea 0x5fe52c860d02fe 0x28ca33ac2890971)))) (q (q (q (w 0x19d41b48715140e 0x20da33ac0b30326 0x19d4365c31b0642 0x9408246758166) (w 0x1041084783804e 0x211c3338852944f 0xcb455d4a318642 0x85407d83669467)) (q (w 0x19d43068a3097a3 0x5fe52c817f0166 0x129c33ac321100d 0x158c58686749463) (w 0x20844138811052e 0x20b433486670cca 0x2f4e0c683628ceb 0x140a33ac60d0ce9))) (q (q (w 0x5fc33a4bd58316 0x64c52b417f94b2 0x2f5e2b182970ceb 0x199446588d1101e) (w 0x7aa5ecc8d70cce 0x63c0834bdb8376 0x18345ec4bdd8076 0x2f7e0c28aca97b3)) (q (w 0x235a5f0c1cb0a41 0x22ec3348be38c1a 0x5fe52c817f17b2 0x21f2334cb9b14ad) (w 0x196a5ecc28d052e 0x61c25384ff09ba 0x13dc33488f30d96 0x2be431087a50ede))))) (q (q (q (q (w 0xe125f2c3210636 0x26c43d3869717ba 0xe162b186210f3a 0x13a45f3c61111c9) (w 0xe1447988e70a2e 0x17ac20085c717ca 0xc7c2be8bd90be6 0x1e8c357864b0636)) (q (w 0xe162b1862115f2 0x19fa5f2c3250cb9 0x3ec35482150392 0x16845e38a57031e) (w 0x2f643e18839107e 0xc7c19086cb0972 0x1e9c378871b0636 0x2b405a85630c42))) (q (q (w 0xe1630683850166 0x19a414489150971 0x18843ce89b10642 0x2454365466989ee) (w 0x18843ce89b10cd2 0x21342d68ba48cd3 0x2e962be8321063e 0x169432f84e711c1)) (q (w 0xa2444c8893111a 0x61457a8369064a 0x238618f8af9174a 0x23a40e88b9311b9) (w 0x2384476887d0b5a 0x1e7438d8a3b0cd2 0xc7c18d86210f4e 0x2122334caf90c96)))) (q (q (q (w 0xda2470c84d0b5a 0x223a5f4c1851732 0x221e13e8289110e 0x2fae44985ad111d) (w 0x24e44a68a75126d 0x89c17f8733064a 0x1c7c128824d027e 0x41c01b8207071e)) (q (w 0x18a424083d5086a 0xdd438286f91362 0x1c4438987150c22 0x221c1b48a7d17d2) (w 0x2fac2b3857d030a 0x29e457c864b0aba 0xc84334855d11c2 0x2be4325831b063e))) (q (q (w 0x2e94325413f870a 0x18843ce8a3b15f2 0xc8447042078166 0x2cc103855d0c96) (w 0x4fe1c28af9027e 0x145a103c9431641 0x16cc4764385882a 0xa2c10a46698f56)) (q (w 0x4fe306813e910f 0x20d44a1c18514ad 0xc7c19088bb17b2 0x250a53cc5630636) (w 0x22ec43d88350512 0x2c8618d831f0642 0x2c825d2c5ad0c95 0x23445d288cd0aba))))))) (q (q (q (q (q (q (w 0x18340b64a7994f2 0x5fc52c813f14f2 0x29d4308881e827f 0x208438d8abb064a) (w 0x148253cc289161a 0x15f40e88a790efe 0x192c408880b100e 0x29e618d831f0642)) (q (w 0xc6c4088be51575 0x202c14685eb0b8e 0x192c413857d0b76 0x1abc53c8823174a) (w 0x18843d387a30e36 0x208c5d288268b77 0x2be42dd855d0ac6 0x5fc09f860d105a))) (q (q (w 0x24d43de413f94b2 0x16ee251871482ff 0x24823dec60d12bd 0x280c4214a798ace) (w 0xc7c19088e31112 0x18843d3871b0636 0x296409f8a79103a 0x440078790827f)) (q (w 0x2c542074a039296 0x17ac2f9826514f3 0x1e24307841e9643 0x27a5f2c26500d6) (w 0x2f4434080f90242 0x1a5419481db06ce 0x17c420787470e86 0x85401b803b17ca)))) (q (q (q (w 0xecc14b8b8b041a 0xd1416e41db8776 0xafc5f2c2e517a3 0xb941a282da97d7) (w 0x184c45b4bed857e 0x2fc6306899697df 0x40c5f9c09d0601 0x2fac45b4bf5815a)) (q (w 0x243206bc0d101ae 0xf5421b80010d62 0x26c430886130c1e 0x2e343d286b30f3a) (w 0x24ba5f5c7a70d2e 0x2de25e0cbeb1782 0x2eec20f4b79858a 0x163c0e885eb0b9a))) (q (q (w 0x73c02a45cd851a 0x160c113824d049e 0x14721dac28d076a 0x2ecc109451d8b2a) (w 0xe3c02087a90b2b 0x1cf40ed8437039e 0x2f5c4d886f10a3a 0x1c7c3458abb064a)) (q (w 0x28cc03587890b9a 0x1e7451d87a30d5e 0x168434a86a1076a 0x295c0c7871b178e) (w 0x1e9c37d828d1286 0x2f044bb41db8c42 0x28ec46d88f10cde 0x18843ce87ff1292))))) (q (q (q (q (w 0x19b447843b597e2 0x10dc4cb838b0e0e 0x1834308861307aa 0x125c4c789490ffe) (w 0x14760f58212892f 0x17364bb866b17e1 0x23c44f38289112d 0x260430689970cda)) (q (w 0x23c43368bf08e0f 0x8540dd82128f13 0x3ec5e0c68111b7 0xafc0ed80ad016a) (w 0xc7434388b7112e 0xd84428818f064e 0xa5c5e3894314ae 0x252448b87ff03b7))) (q (q (w 0x18843d386f10e36 0x225c05983b497af 0x23c418c831710a2 0x19ac4cb43b597ae) (w 0xd840c9832d12ee 0x18843d3871b14ae 0x173424b870697af 0x26c43d3869717ba)) (q (w 0xc745c8898f0f3a 0x18845eb8289112e 0x263c3c483b5131e 0x35c4cb43b5876a) (w 0x2cc0bb860d1596 0x23c206bc31910a2 0x1c6c1da80d71792 0x257446a86210f4e)))) (q (q (q (w 0x35e52c813f1056 0x35c1dac567125d 0x85206bca59027e 0x76a24bc03703a6) (w 0x245c3ff898f0b42 0x2354378871b1292 0x76e41586210f4e 0x13a44e78a870cc1)) (q (w 0x2b740c989770b9b 0x22dc4c485d3125e 0x184c307899712d6 0x20044a5860d0c22) (w 0x152383c7a70d2e 0x894126824b07b6 0x1c1c31047898392 0x257406b81db1056))) (q (q (w 0x225a0edca59027e 0x412383c289063a 0x63c3434b918b2a 0x1a045e3836917af) (w 0x10410a82130376 0x252448b87ff125e 0x1c1c41580b5015a 0x18843d386f10e36)) (q (w 0x2f2441580b310a2 0x1e9c38d88d503b6 0x4fc415895d0c42 0xc6442841db94b2) (w 0x18843ce89b1122a 0x25dc2748b588e0f 0x18843d186af0e0e 0x22dc1a2861112d6)))))) (q (q (q (q (q (w 0xb941b947078c26 0x2d6413e870696b3 0x265c30988b7068a 0x263c478882b12ba) (w 0x2dbc54747078c1a 0xd1417282bf16b2 0x1844309896b116e 0x24ba4a5c8011296)) (q (w 0xdc5694b598f52 0x23c44a5899695a7 0x4fc0ed87070c1a 0x4fc1da80d714b2) (w 0x24545e140d794b2 0x21ac310879d1362 0x21d430688770cce 0x183443b413f9012))) (q (q (w 0x4fc43341db8cca 0xed60c28b04827f 0xc7c1908855105e 0x252e18d885a8e0f) (w 0x1c1e40488750e0e 0xc9443584e70cbd 0x20bc4328af5122a 0x192c19085b30b4a)) (q (w 0x2f0a5f5c87715f2 0x21c44a58beb176a 0x1e7438d89b10e0e 0x202443a86210f4e) (w 0x2fa209fc13f10ce 0xc8442a882f0522 0x21dc333886b063e 0x1c1e43a88710c1a)))) (q (q (q (w 0x1c1a4a5c29110a9 0x21820edc87503b6 0x19cc43887078ac2 0x76e43a81db10b6) (w 0xd8a5e1c9bf06c1 0xc944358be99732 0x174c32d865d09ce 0x20bc432886f030a)) (q (w 0xc842d985a50a86 0x2be45d2864b10da 0x183418d885b10ee 0x21d40ed870710e2) (w 0x216409f88671012 0x288206bca5901ae 0x4fe49d89070fde 0x22143e5887f1441))) (q (q (w 0x2ec45e58a2083b7 0x1a1c37081d68fdf 0x84c10a80290376 0x1c743f780b501f6) (w 0x164c2c88581093a 0x1abc5e3863b0c7a 0x1bc434b89b113a6 0x1e743d1818f0e36)) (q (w 0x2cc42d08a570f4e 0x22220ddc2970c42 0x274c31d8593063a 0x18844a1879d1086) (w 0x22ba0ebc1bb052e 0x841c745a18c26 0x1c7c1c784368043 0x5740ac83028dc3))))) (q (q (q (q (w 0x1b8639986e08fdf 0x13ea43fc6131145 0x20da483c3f107ea 0x2fae43e8a59863a) (w 0x1b825f8c15905fd 0x20c2370c0371796 0x2fac5fbc319062e 0x18ec31e85930966)) (q (w 0x2fe6310879d13a6 0x22225fdc6131151 0x274c31d8593062e 0x238c5fec6210f3a) (w 0x2fe606b81d717f2 0x25f44b7866b1305 0x10420983ac97ff 0x1a5400086b10e86))) (q (q (w 0x183c17e84370656 0x2f745d886110c26 0x1ac62948bfe8003 0x3006423831d1119) (w 0x300e426831d1125 0x15f42c2860d0d61 0x1834335894c8d63 0xda2602c9391282)) (q (w 0x302614a8c07831e 0x302e3f589031441 0x30363fb890f1441 0x303e401891b1441) (w 0x302c606866b0c1a 0x1ac45e48c051812 0x18f425283d9093a 0x1e9c38d8bc70c76)))) (q (q (q (w 0x23ca358c79d13a6 0x1294473866b0c1a 0x30361c188dc980b 0x301431e4c118866) (w 0x1e744e986b111da 0x18344bc46b18c42 0x304e4b9866d180b 0x19dc337860d1321)) (q (w 0x4a609c4a51826 0xb0c39a4c158586 0x306630988b2982f 0xef62cf83bd0f09) (w 0x18f214ec6ff0539 0x1e744e986b11826 0xc7442146b18c42 0x257c3358953095a))) (q (q (w 0x18f42c488890c1a 0x18843ce89d30c76 0x254c33587bc8dff 0xf6437f873d0932) (w 0x302431d863d0d16 0x1f8c4718bc71792 0x1e9c38d893311f6 0x1bfe310879d13a6)) (q (w 0x304e08380411241 0x256437f866d0f79 0x1ac606b8bf90d62 0x1bfe2c9831d1015) (w 0x18f425988070c76 0x20b25fcc79d13a6 0x2fe4413866b0c1a 0x274c31e84a51042))))))))) (q (q (q (q (q (q (q (q (w 0x148a5fcc6210f3a 0x20720e9c38b03a6 0x1ac606b86b117f2 0x18ea5fcc1fb0a71) (w 0x2cbc06b4c1b93a6 0xa0c19a8360983b 0x5f419b8362983f 0x19ac46b8c1f1442)) (q (w 0x1f4c252849d1196 0x307e60488c3117a 0xda2610c58910f5 0x30961448c238326) (w 0x21ec0c2831d1069 0x309e14b859306d2 0x20d460f831d1841 0x309c46884b307b2))) (q (q (w 0x35c45d8c1d0c7a 0x1e744e987a70e36 0x1ac440788c70c42 0x232c3378be2983f) (w 0x1e744e98639094a 0x19b45f14c218c42 0x164c18b887a97c7 0x2f8c4684c219842)) (q (w 0x231c06b8c1f1842 0x12cc52c46b18d62 0x18f40dd859310fa 0x6ee310879d13a6) (w 0x247a000c7050001 0x174c2e64a598706 0x1f0c41c8a2097c7 0x2b40918300983f)))) (q (q (q (w 0x15ac2c286cf0002 0x1f2c0ed80018d5a 0x12942598705110a 0x307a367c4af093a) (w 0xc7441f87c30002 0x30245e38bc90d9e 0x1a5c38d879b0e0a 0x1acc3ce89b10f4e)) (q (w 0x12cc0dd86210f4a 0x2fac257849d094a 0x606b84b3183a 0x214a0ddc60d1299) (w 0x14a409f46cf8c1a 0x1c6c6048bc71792 0x1b825f5c6210f4e 0x1a02370c10715ba))) (q (q (w 0x1b8405680b50f12 0x1cdc345819904fe 0x1b7639e86dd0d4a 0x55c0a9c15305fd) (w 0x56c17e4c218dc2 0x2d434082250602 0x308639b8c21015a 0x9140e78bf50d11)) (q (w 0xec14588db042a 0x1f5c39e8c210dba 0x16245f588df11b2 0x127425780010b32) (w 0x1e6c38284b3094a 0x1e9c34b86f10df6 0x15f4310879d1362 0x196a000c0d7183a))))) (q (q (q (q (w 0x18f25f5c5d10c56 0x1e744e980d70002 0x184c44f40018c42 0x307618c883897eb) (w 0xe3c3d4815515b9 0x1b8436d871f0332 0x309e5e587210e66 0xdc0cc81550205)) (q (w 0x1c8436d86e1184e 0x24ea613c4371796 0x16645fb4c298a52 0x6643c14c2b965e) (w 0x96c106406580ca 0x27c4615419984ca 0x96e310879d13a6 0x9140e78bf30d01))) (q (q (w 0xec46d82150206 0x1cdc3708c27010a 0x2ec4378879b0e0a 0x26c45e587a70d2e) (w 0x162461486210f3a 0x129424e84af17ee 0x27c4597857d06b6 0x96c310879d13a6)) (q (w 0x18843ce89b1086a 0x19461086dc810b 0x2f02032c7210db6 0x19402f803b0516) (w 0x162460e8c290e6e 0x129424e84af17ee 0x1bc437d879b0e0a 0xd6c4d887a70d2e)))) (q (q (q (w 0x1e744e989f10afa 0x18f405a80ad0c42 0x4597825b010a 0x35c310879d13a6) (w 0x22a45f189568003 0x184c307895f12a2 0x1f9449a860d0c22 0x288424c805f92a6)) (q (w 0x24cc1ec88fb0b0a 0x64c60940658fc6 0x12dc0c28c12810b 0x1ab43af8697010a) (w 0x1c6c6048bc9178e 0x1f8c49986210f4e 0x210c09e8300810b 0xeec2b58085063a))) (q (q (w 0x1e6c38288890b3e 0x2f1c035878507b2 0x2f243f189331812 0x238c31087a70e36) (w 0x96e06087a0810b 0x3e4122c2450429 0x19fa04fc09f0602 0x3ec12240f98f12)) (q (w 0x2b4c07c809f0602 0x28841b4894308fa 0x19404285890512 0x1bec3cd870511f6) (w 0x18f41ec86a90de2 0x1a843ce89d30c76 0x24cc6048bc70d2a 0x1e9c38d8bc90fc6)))))) (q (q (q (q (q (w 0x75c47189590c42 0x435880d711c6 0x18f4256884280cb 0x18843ce89d30632) (w 0x1945fe895900be 0x635880d70002 0x208a02fc6ff100d 0x1962be85850a52)) (q (w 0x216195815306c5 0x207c2e680ed14c1 0x1f0415f82e30c22 0xc9c406409f9036) (w 0x84c41681d9013e 0xd8403f8325065a 0x288403d829506d2 0x204c4108bc70f7e))) (q (q (w 0x209c03280851032 0x1c6c3cd870500be 0x27c431d87a70de2 0x18f4257849d094a) (w 0x2044310879d13a6 0x57c27f405f903a 0x184c406406582aa 0x27e25187b2810b)) (q (w 0x274c4f88319100d 0x17c40e86210f3a 0x606b86b10002 0x10da02fc6131135) (w 0x84c02080fb0042 0x5f438f8a2104c6 0x166452b83610e66 0xc7443d82890b12)))) (q (q (q (w 0x12cc24e84af106a 0x1f4c06b863d0c76 0x26c437888c3117a 0x22ec604879d13a6) (w 0x231c31087a70e36 0x20d2010c001101e 0x35c010831913e2 0x231c310879d13a6)) (q (w 0xdfc29640018002 0x10cc1e784108043 0x3e60c984a50a06 0x54e42580c10e81) (w 0x2aaa0aac66b1249 0x1e0c58a41d78512 0x30245e4819301f2 0x5560aa892a81f3))) (q (q (w 0x2262122c9391815 0xc9433043bb8c1a 0x12de4d4863a88fb 0x12da2cfc60d1261) (w 0x2f1c07c46b193a6 0x1d3c3dc86970e36 0x1edc3b789070f66 0xc6446e84a50c7a)) (q (w 0x1d3c5038915152a 0x3e6252863d0f66 0x1b6e3d9874f0871 0x1b762ae8567124d) (w 0x14fc1fd85cd1245 0x24945a685d3167e 0x159c0aa861110fe 0x3e4495859f0ac6))))) (q (q (q (q (w 0x35c00085670ac6 0x12cc52989f081f3 0x205a29fc0b302ab 0x2484000856701f2) (w 0x18f207cc0010ace 0xb1430545cd93a6 0x3e4460442b8856 0x277a000c0010ace)) (q (w 0x5dc0a440f9894a 0xb0c3b846e18236 0xa5c50046ff858a 0x1d7e35587508e67) (w 0x291a3c2c2bf05a1 0x2b723c4c593051a 0x1cf23dfc0b3030a 0xbfc2b581230da2))) (q (q (w 0x15ae17f809d05fa 0x1b461c1855f0a3d 0x240222ac4550cc1 0x1b6c4f847c18b32) (w 0x26823f1c0b30966 0x129431e87b30e9e 0x18ec50685e88fcb 0x26e43da863a901f)) (q (w 0x17aa40dc7c10b32 0x1902463c63b141a 0xd345b148fb942e 0x27da49ac6310cd6) (w 0x10645a849df89d2 0x3543414a018562 0xb2c1bc4a6181b2 0x8943f74b158592)))) (q (q (q (w 0xafc17482de8fdf 0x2ec62c3890096a3 0xb6c16e81fd1539 0x41a54ec2ed0682) (w 0x20525e0c0370162 0x146a3e2c7c507ca 0x111a5e5c4c5082a 0x58c0774be3872a)) (q (w 0x15c35186a897e7 0x56e0a4814f02b6 0x8d254cc2b71531 0x149211ac26f0382) (w 0xe0c2af8ae31496 0x9d413b865c97fb 0x304e4ea863a9817 0xd8a60ec6af0e2d))) (q (q (w 0x309e1988c218302 0x2e92614c5611181 0x18242244c2b82da 0x26f64de8368985b) (w 0x2ca416282c306f1 0xf941ca4b2985a2 0xa5c5c54c2f8892 0x140c3ca85f29863)) (q (w 0x1b1e36381048f2b 0x30ce2af8041042a 0x30d616182e71369 0x1e5261bc4210c15) (w 0x1e562538407031a 0x61421a874d0201 0x1dfc3788b8a8e9b 0x147c52584329873))))))) (q (q (q (q (q (q (w 0x30f613c85dc9877 0x21ea61fc42f1101 0x163c2f54c41863e 0x101c2b285f09887) (w 0x311650983668acb 0x147a623cc0b06ad 0x10842234a3d947a 0x312e14b83689893)) (q (w 0x152507ca0f0865 0x2af2626c6950d42 0x16e40244abd83ea 0x1502627c52d0a52) (w 0x7ec1714c518ba6 0x1ebc27d4c538592 0x1ebc3204c558c72 0x1d7e3af83ae98af))) (q (q (w 0x27a262cc31d10f5 0x2afc0824c5b830e 0x284431e4c5d86c6 0x2cb62528b2c9423) (w 0x18ea143c2870c75 0x125421a4c5f8b02 0x12b44fe864098c3 0x138c26f8a2093fb)) (q (w 0xa540ca836889bf 0xcbc0ca8a2098c7 0x31961b08369184e 0x18f2633c9b10865) (w 0x2eac1d44c698932 0x274c3744bab8a3e 0x2b405a867e98d7 0x147a637c10318db)))) (q (q (q (w 0x33450d4c719476 0x31ce13a81fe9437 0x1a0a63ac4a509fd 0x1c820eec1e103ba) (w 0xb20f0c4990952 0x26c4593468380e2 0x31de252863c964f 0x64c1b4871313a6)) (q (w 0x31ee2c4863a98f3 0x180263ec2ad0bf5 0x175c2fd4c7f8802 0x196c0b9865c9903) (w 0x19ac32d4c838ba6 0x30a44694c8589d2 0x321e2e785389853 0x322615a82f10431))) (q (q (w 0x118252ec66514b9 0x1b8c3434c8b89d2 0x323e31088d2991b 0xe32531c2ef14c5) (w 0x18f233dc67b0e3e 0x38c17044a18942 0xa8c1a080791923 0x18ea151c2f70566)) (q (w 0xbc4db4c938b0a 0x26de1e2875b06f6 0x2e1a1f7c3ef1615 0x9d40e34b0b8c5a) (w 0x16944824b8784e2 0x2f8a64ac9470b66 0x2f8e210846b098e 0x2462507ca0f09f5))))) (q (q (q (q (w 0xd3419148419082 0x2bee1658afa9233 0x86a64bc4ad1421 0xdea64cc219011e) (w 0x7ec16f4c9b8592 0x18b432f4c9d8592 0x11ac50c4c9f89ce 0x1cdc11586869433)) (q (w 0x32860b480f08457 0x23ba651c19315b9 0xc4c18d88d3065a 0x329e07482dc994b) (w 0x1e2362c6c501fd 0x329e1658341194e 0xde2654c9d313e1 0x32ae2248447018a))) (q (q (w 0x32b647582911121 0x32be47182911111 0x29c2658c2c30ed1 0x18e2659c0b30966) (w 0x28c6504a0d941a 0x32862c9863a8147 0x2b5265ac1f505bd 0xb244da4ad58592)) (q (w 0x7c41a982da936b 0x86464c82bc996f 0x315e62b8502857b 0xb4265cc187095a) (w 0x32c265dc2c50182 0xc9456a4cb1858a 0xbc01882de997b 0x30be617844a997f)))) (q (q (q (w 0x147c364c6c90c81 0x112c224837f092a 0x12b40c68c569983 0x330e3648b1c98af) (w 0x32e2662c4bf0925 0x10b43054cc7880e 0x332e048821e9993 0xb6a666c2770431)) (q (w 0x86a667c2df02de 0x654281421b805a 0x3ac23444098812 0x326410d4cd18852) (w 0x1d04669c1ed0437 0x335e1ca844c99ab 0x26d266cc9d30c81 0x61c64b49b5801a))) (q (q (w 0x33760598ae899b7 0x28b60c384a7145a 0xb6a3afc75f0865 0xd2e16381f10696) (w 0x337e1a08b6f00f1 0xb6038802d09c9 0x287a1cec0330739 0xb2c3b844e5997e)) (q (w 0x33862a28520943f 0x338e4ad842112d1 0x1cd2672c3df07f1 0x253e4a78011001e) (w 0x339e25d84c50021 0x14a2674c593198d 0x33b64a78ceb8b46 0x1d32677c0bd0e69)))))) (q (q (q (q (q (w 0x894181474d8966 0xe7e019839e8607 0x2472482c9471209 0x18ac3f648c5918a) (w 0x96e066825a8fdb 0x2d5a48ec5ad0a4d 0x151458e47db8fb6 0x26d600589b499e3)) (q (w 0x2e22521ccbf1485 0x62c0454cf38ac6 0x62e41f8c1e8117 0x30d2607c94d181d) (w 0xdd433d4c1f801a 0x30d60048ca68cf7 0x772530c02714c1 0xfd426f41dd8052))) (q (q (w 0x2c8638e8b2089bf 0x2312143c299050d 0x2316317862b0c5a 0x307a50cc4211431) (w 0x2cc3a64c1f8016 0x2c860148b208e9b 0x43a653c2bf1961 0x192a658c2f7008e)) (q (w 0x280a67ac16d0982 0x217a67bc5b70b4e 0x18bc469485f8abe 0x33e619283270cbe) (w 0xb720cbc6d9032d 0xf1431a42ed85da 0xd6236cc4f9078e 0x333c16d81c704e2)))) (q (q (q (w 0x165c24c8a2099f7 0x33f6649863b0c7a 0x37267fc5471035 0x37235fc6ad0d7e) (w 0x10a40704d018136 0x340e2be8a7081c3 0x330a5b1c62b16c5 0xe7c2344cc38b32)) (q (w 0x183445a4d058c0a 0x18041f185fa9a0f 0x2e2a685c8a71a13 0x2e2e2b186210dda) (w 0x10d237ec6fd0c41 0x319c3744d0d815a 0x2632687c38310be 0x34464ca89750cd6))) (q (q (w 0x344e4be855f1255 0x34562d585bd0021 0x25fc4c6858b1325 0x25542ae895a9a2f) (w 0x42c16d4d1990ce 0x2632085c1fb18a6 0x2b6c4c34c538c1a 0x347656d89949a37)) (q (w 0x347e30786151329 0x2952689cd1310e1 0x23ea690c36113aa 0xd2c03c4d23894a) (w 0x12b447d4d25999e 0xa3c3544d27831a 0x2882694c7210502 0xd143304d2b851e))))) (q (q (q (q (w 0x183c29b893e9a5b 0x34b21fdc3fb07fe 0x12943cf43ff8cda 0x34b61938bd2927f) (w 0x27624e1c2bf1385 0x7fa697c4ad031a 0x2a0431c41ff8382 0xe0c2c58a818866)) (q (w 0x34ce2c988c69a63 0xd82646cc8d03d5 0xa5c2b18d358b76 0x164425a86409a6f) (w 0x34ee14b83609a73 0x190269ecca90f39 0x10345ea45918b22 0x65414c836897ab))) (q (q (w 0x350619383609a7f 0x21021fdc3fb128d 0x251e26984c1099e 0x214426884c31405) (w 0x28bc06e4d4392ba 0x2402091c09d0246 0x182a517c58f0ab2 0x162c407448b8916)) (q (w 0x130426789049a8b 0x18c431989049a8f 0x34c26a4c3910c16 0xfec4d24d31894a) (w 0x1e61fd8078934b 0x290a547c3fb151d 0xfec5b84a4387f6 0x29b61fd8a6c96e3)))) (q (q (q (w 0x29ea537c3fb14dd 0xfec5434a7b87f6 0x29161fd8a44950f 0x421a0c3fb0681) (w 0xfec007401187f6 0x2a661fd8a98801f 0x337a54ec3fb1539 0xfec61a4cdf87f6)) (q (w 0xa8e1fd82a2986b 0x3452673c3fb19cd 0xfec51f4d1587f6 0xfee1fd8d24947f) (w 0xe6a2bcc579038d 0x14ba692c50308f6 0x186c4254d4b8876 0x353e26787aa9a9b))) (q (q (w 0x3a6a8c62b1405 0x308a6a9c60b0c56 0x5740824d558522 0x35662eb80789aaf) (w 0x2a1c32f865d09de 0xbc01984649ab7 0x3576211890488cb 0x24aa6afc6651749)) (q (w 0x19a26b0c5670ac6 0x287a334c8ed0b4a 0xb1c3054a1f8592 0x3596008872c9ac7) (w 0x13926b1c62f1ac5 0x10041d644e583f6 0x174c59f85f9072e 0x199c335898e9acf)))))))) (q (q (q (q (q (q (q (w 0x29ce1638a729ad3 0x24126b5c5d31909 0x16f42954d6d8ba2 0x17645264d6f8722) (w 0x35c62dc8a5e949b 0x35ce00780110e81 0xf2c007801106f1 0x443ad4d758722)) (q (w 0x132c6b84d77801e 0x35e600780129ae3 0x27da526c62b1499 0x11ac673800f06f6) (w 0xf7c2ff4ce7898a 0x326e1658c9a9af7 0x14b26bec4290c15 0x36063168d7f9aea))) (q (q (w 0x251e21789471a85 0x326e0fa8c9b0a79 0x350e2b08555124d 0x360e1a682c705c5) (w 0x350c4be855b1255 0x361664d860a9a87 0x35d46c3c62b0c15 0x25a430d89869b13)) (q (w 0x183c30889649b17 0x5640914d8b9b16 0x36360b08aa48247 0x29d26c7cb571329) (w 0x17642a04d91869a 0x339e25d8ce69b27 0x365631186670cb5 0x86a6cbcc9f1209)))) (q (q (q (w 0x2dcc3b84d9983ea 0x13b432f4a1f943e 0x36766ba85269b37 0xda22b2c2970ac9) (w 0x2a1c5364d9f9426 0x2a1c5b74a6d997e 0x7ec29e4da180f2 0x36963168d749b47)) (q (w 0x24126d3c39d167d 0x25c2fd4da9898a 0x119a6d6c5f91b57 0x39c23784e9073e) (w 0x36c654c89a29b5f 0x47c08d86810455 0x8ae17f82fd023a 0x1cea578caf11725))) (q (q (w 0x20325c9c00f0022 0x11c03c49099212 0x36ce089811701ca 0x24126dac00f0f01) (w 0xd8a6dbc5bd0b56 0x25c20e4db9864a 0x24742fc85fb14ca 0x18b4276865a812f)) (q (w 0x16bc2d189049b77 0x16dc2d389049b7b 0x10041d74dbf912a 0x6a40ce80789b83) (w 0x18b42768662833b 0x2d6e3158b5a9b87 0xa8a6cdc62d1b35 0x38c53342a383ea))))) (q (q (q (q (w 0x2a3c277866094cf 0xbbc55e4dc586e6 0x25e2d68096957b 0x198a646c0291919) (w 0x426e3c5db06a6 0xeaa6e4c62b0c5a 0x446da4dcb8056 0x37363cf86209b6b)) (q (w 0x13e26e7c6171329 0x342724dd1818a 0x7d415f8cfa89cb 0x2fc42b54cfb85ce) (w 0x2fc60c68c968ad7 0xb4464bc0bd0ee1 0x3756024891c9ba7 0x11a2633c38318cd))) (q (q (w 0xfa41ca4dd786f6 0xf961f28dd487d3 0x1a1c5d7828306cd 0x376e54287309bb3) (w 0x24c26eec28906d1 0x37863108ddf8ace 0x378e31085671249 0x2c326f2c0bd0ec1)) (q (w 0x1fc0cb4de78512 0x65e627896e80ff 0x68e02381a3021d 0x1e23d8c37d0f61) (w 0x313e10b829f0556 0x290a6f4c4010a05 0x45608a8113011a 0x1c6c6ee4a4381ce)))) (q (q (q (w 0x37b62a387c09bd7 0x225a6f7c0cb0f09 0x171c3274df1861e 0x353e2608d4e8c9f) (w 0x1e8a6f9ca990439 0x37d61d586ab8d56 0x31ec31e81e10d51 0x37de1c18a4e83c3)) (q (w 0x2d344c385531259 0x37ee55d84b89bf3 0x140a6fec9e71129 0x1f9449640838106) (w 0x38064ea8b369bff 0x119a701c5a502fd 0x13046ba446781ca 0xb14161873a9c0b))) (q (q (w 0x382616082d09c0f 0x2bf2705c0cb1415 0x1bfc1684c45988a 0x383e04485029c1b) (w 0x155c2c784071141 0x38461d088a29143 0x2a52709c3951891 0x2f41684e159382)) (q (w 0x38663c98e17858a 0x25ba70dc2c30f25 0x281c6f04e1d8a52 0xa0c6074e1f8e2a) (w 0x31966948c649c43 0x3192694c2951c41 0x7d415e4c27984e 0x38861c4843898cb)))))) (q (q (q (q (q (w 0xf965d283e51239 0x2762711c037020d 0x31ec69549d98966 0x1b3636686a89a57) (w 0x24b2712c28910bd 0x276c0a44e278082 0x5462649db86d2 0x10345818366989b)) (q (w 0x20c08343678532 0x1c5438c86290ede 0x10362038a2c8107 0x20f2516cccf1be5) (w 0x37a42ff4b038082 0x37ce1e985029bd3 0x852714c3831501 0x234a715c0410ace))) (q (q (w 0x38be44a8e2d861e 0x1e42060c0c10f21 0xb74718cad501d6 0x287e56a8a1e9c67) (w 0x38d621480eb08c5 0x1afa711c0b51c45 0x2e0442746bf804e 0x38e618888509c6f)) (q (w 0x38ee45b82e710e9 0x64c05984a713b5 0x38f63df892493b7 0x1aa271fc2c50f25) (w 0xc4c6f84e41831e 0x37c462088d49be3 0x2ec45f0822e9883 0x39162af892c9c87)))) (q (q (q (w 0x18f22a3c5471201 0x154c4394e47893a 0x150c4934e498a9e 0x26be4d7898c9c97) (w 0x12c625883890865 0x45a726c2911885 0x1de46784e4f808e 0x394652a85990f66)) (q (w 0x10ca152c2a50431 0x132c3254e53828a 0x395e64a89051cab 0x29a72cc1ed0431) (w 0x10e2074c0e9024e 0x12cc3d9874f0042 0x7b45c0884f13e2 0xb4405480f70436))) (q (q (w 0x2845ca4127857e 0x2ea25c0c2bf05be 0x1440ea80390046 0x2e564ea89f08047) (w 0xc444184ba98e66 0x27546504e5b861e 0xc744254e5d9576 0xec0208a789cbf)) (q (w 0x3986020821294f3 0x29e2731c0a91485 0xf4601280fb07a2 0x17ca53cc3750a3d) (w 0x1d3c357821307a2 0x1ee43d987b50de2 0x7a60de81e89ccb 0x1472060c0c110a1))))) (q (q (q (q (w 0x5f45eb451d91b6 0x1aa45308c6e97af 0x1a5c3788c0911b6 0x12f44204c6f8e36) (w 0x1efc55f8bb49ccf 0x35960078d649cd3 0x17e2720c17d1c81 0x27c44264e6b8afa)) (q (w 0x12bc2cb86389cdb 0x1fe012807e9cdf 0x39941e888db03d5 0x1ee437885930f12) (w 0x1b8c67987b30e9e 0x1c6c6048369175e 0xcdc7178ca10f72 0xa5c1968333066a))) (q (q (w 0x4123c4c9450ff6 0x1140824baf9766 0x39c62b088169767 0x2abe1488aaf1941) (w 0x402739c29f00f1 0xda273ac1850166 0x39e614c8e778312 0x3b601780ed00f1)) (q (w 0x17ac2f883d3081d 0x1c1e2b187069cf7 0x1f1c14b85630425 0x2252014c0250052) (w 0x2e244394e7d863e 0x7fe13781fe9cff 0x35c2137c5b519ed 0x80c6fc4cf78cce)))) (q (q (q (w 0x32c60d48cb09ae3 0x3a2085c2c90215 0xb2427240e98596 0x29b61778a6c89cb) (w 0x2627c00b189d 0x32fc1fd40018406 0x313603e8c4c87f7 0x20a6e2c66d1b89)) (q (w 0x32fc51640838322 0x8e1c38022945b 0x31321fdc2c707f5 0x6541b34c4d804a) (w 0x8e058802286cf 0x374a695c2811a55 0x373c4c380e7193a 0x6346224dd3857e))) (q (q (w 0x18344144c45894e 0x22d41748dd29bf3 0x186430a864d1ba7 0x2aaa6fccdf90c1a) (w 0x38bc3c48e818b26 0x18344c982970c2a 0xc5444a47899bf2 0x213c17c8789155e)) (q (w 0x18346fc89931752 0x1e2618e8894862b 0xc54469832d155e 0x264c6fc8ba9109e) (w 0x32641fd43158c1a 0x1dc21fdc2e703ea 0xb9c57d83fb19f6 0x261c18a887303ea))))))) (q (q (q (q (q (q (w 0x1854326835b1b9e 0x183430c88b50c1a 0xfee00884f8862b 0xe0c3df868d0d85) (w 0x1b8c5eb468d8166 0x373e1698b910a3a 0x373a3dfc7bf1259 0x2a344694dcf8082)) (q (w 0x18346fc83150626 0x22d2546c3150642 0x2c444c34e838c32 0xafc0c280b30c2a) (w 0xc7c44a829105ce 0x37e418a8a8d10e6 0x2c465c08784951b 0xc541908a8d109d))) (q (q (w 0xc3c44a43159d06 0x2e0617382dc951b 0x2c3a65ac2e71969 0x266425c4df985ce) (w 0xc5630683149333 0x614399894b06d1 0x56404e86be9297 0x1b9e373878a9d0b)) (q (w 0x20a23c5c3831259 0x193430a86191ba6 0x153e2a78e4a9ba7 0x392e15f89d11095) (w 0x1e02743c0cd0f09 0x18246174e89818a 0x3482746c2d11d17 0x32c7464d218512)))) (q (q (q (w 0x8541d185f29d1b 0x28ec37586af0a4a 0x74438987150e2e 0x3a2c4e54e8f8b1e) (w 0x3a466758d749d17 0x18cc749cd75088d 0x39da74ac6050c62 0x19c45d24e97852a)) (q (w 0x36a625d8da89d33 0x75a609cc130e65 0x162c60941d78b32 0x3a7606280129d37) (w 0x26f274fc0c50e81 0x16dc3014ea18512 0x3a962128c2e9d47 0x35d2753c4a51421))) (q (q (w 0x18cc3054ea98c66 0x3aae06287928c67 0xb42293c5af0a4d 0x3a5461b44438886) (w 0x3ab618e884e9d2b 0x3ac644a8eaf830a 0x3ac452a8c6b10bd 0x31ae6e9804106ba)) (q (w 0x2a34750c1d11d41 0x25fc2af899318d6 0x24b46e988730082 0x31ac6908a8c98d7) (w 0x31ae439897f1326 0x32d40fa8c9901d9 0x39445464eb185ce 0xd2c1638eb1130e))))) (q (q (q (q (w 0x334c3b8434b85ce 0x256c546c2d1018a 0x3dc17386170696 0xb1c4c9892d1ba6) (w 0x3a0c1a5cc6b12fe 0x24b47348eac98d7 0x264c6e98d21112a 0x31ac469832d12fe)) (q (w 0xf0c31a860a9ca3 0x11ac62483950782 0x18f424a86170842 0x3abc1b1871313a6) (w 0x193415f8e5112b6 0x264c6e98d21112a 0x31ac469832d12fe 0x3ac231ac8731d06))) (q (q (w 0x18544c381f5054a 0x263417382bf0c2e 0x313a152ce83062a 0x7b466783590d06) (w 0x3141918a1f0ee2 0x108423587851436 0xd6c30b82e7057e 0xa944ad80f70c9a)) (q (w 0x3a0c6e98c6b0c6a 0x328c6808104854b 0x33f435e87b90d2e 0x1040c98c631bb2) (w 0x2e4231ac335066e 0x18a43758cfd052a 0x18d4389871513a6 0xb4c020855f0326)))) (q (q (q (w 0x244c19a8337064a 0x374c43989450ff6 0x1e2231ac451058e 0x374c697884f03ae) (w 0x21cc49686170c6a 0x264c4bf82a512ea 0x165c24c856a8c6b 0x1c144e9863b0c7a)) (q (w 0x1d4c62e87110e26 0x18d4469832d1a5e 0x264c4bf89451226 0x10415289750326) (w 0x3a0c4968dd310e6 0x1af61738a1e8c6b 0x3a1a50fc0f91ba5 0x34bc4278b9185ce))) (q (q (w 0x234c1968a1f12b6 0xa944ba89930696 0x2204152ce830c6a 0x18d624e8b668697) (w 0x1a5c37885950205 0x82c0de824a8b2b 0x51439e86890392 0x18f463d84a10b3a)) (q (w 0x41c5e0824b8c76 0x1be44e986290dd6 0xda406a87130e2a 0x1fec4898185166a) (w 0x25a40208993128a 0x287e144892d1ba6 0x182a635c46b1d29 0x31ac6d48cfd8c62)))))) (q (q (q (q (q (w 0xc444278a1f0842 0xa941878895058e 0x12546a48b38943f 0x114421086bf0812) (w 0x328c054809b0c2e 0x1c5438c86290ede 0x25d40c98c23166a 0xc3c44a8289143e)) (q (w 0x104169894501ee 0xcdc163892d1ba6 0x21cc1a582a5066a 0x2aec3588712866b) (w 0xa9443982f91c5e 0x1cf219ac993066a 0x92a19bc59d0b12 0x2f0462e81070136))) (q (q (w 0x1044a287fb1226 0x274c37c8289125a 0x1c5437586290e26 0x374c0c289931576) (w 0x388c05686888497 0x48c181434b95ba 0xc0e0208c5d0696 0x1c84181883b1c81)) (q (w 0x31ec1ec849d0e7a 0x274c314863b0c7a 0x1c4438987150e0a 0x37f41968e691466) (w 0xc544c6861708a2 0x25143fd891312b6 0x21cc16982a5125a 0x264c19a88d31ba6)))) (q (q (q (w 0x21cc196824a8697 0x3172125c33511a6 0x25d40c984990ad6 0xf6424a844908d6) (w 0x104489863b0c7a 0x1c443828421065a 0x213c066871313a6 0x92c6e989451466)) (q (w 0xcd4469892d10e6 0x92e1a586171326 0x274c15284b71325 0xcb46e98af50e26) (w 0x234c12588951d5a 0xb9c093424b866a 0x2e02093cdd31326 0xafc546433581a2))) (q (q (w 0x256c6e980f705ce 0x49e152824b024e 0x286a125c0c50ee1 0x281424942a588d6) (w 0x49c741434b88d2 0xa2457f885e824f 0x18943138e92893b 0x2e7c16844b78c0a)) (q (w 0xe0c05984368ad7 0x26c44bf892d12b6 0x16266e98af50e26 0x149420581d50455) (w 0x155c2c782910be6 0x24b44a287fb1226 0x1c44382831f112a 0x1c5c35787131476))))) (q (q (q (q (w 0x234c6528dd315ea 0x49c190884f0626 0x193c2ff422b8372 0x29a4289809309ba) (w 0x8ac4c686711796 0xf341ef837f07ce 0x11ac5f18cab088e 0x1eec2c484c70842)) (q (w 0xd6c4bf8af50e22 0x185c3fe8dd301ee 0x49c190884f194a 0x49c18a89ae8127) (w 0xb34305422b8126 0x131c2358a19096e 0x24c115895b19c6 0x24e093861708a2))) (q (q (w 0x2c42115c0410939 0x261c45a81f505ce 0x294218ac6150c32 0x314080877101a2) (w 0x3a0c17387850152 0xc54734887287bf 0x24b46e980f712b6 0xc84427831311a6)) (q (w 0x20ec35f4315824e 0x127608d82fe8817 0x2cd405586190815 0x1041448add0116) (w 0x1c5431487190326 0x2f4c3888705093a 0x12dc1ef8872896f 0xc545e987150c52)))) (q (q (q (w 0xc844698895109e 0x25141898ca5063e 0x64c093861708a2 0x374c496809312ea) (w 0x20bc18e88548127 0x9162cb8244824f 0x288218ac29110e1 0x61459d43df9812)) (q (w 0x16261488e7c896f 0x2b822cbc28910e5 0x211230bc2bf05d2 0x24a327c8c90622) (w 0x37e442c46898c1a 0x37e44ab46b1919e 0x20ee00487808f77 0x3a624d7c0df0f21))) (q (q (w 0x2242502c627097a 0xe0c41e4a1993ce 0x212c6b58844943f 0x28ce4298847109a) (w 0x29a643c8df91121 0x29d22c8c4af0b21 0x2afc6044a8d8cd6 0xecc2084abf97ba)) (q (w 0xf5451043b38736 0x39bc51044118c6a 0x1ab257fce471926 0x1b0c3c181070102) (w 0x2cc19d870b0b9a 0x2e541b4433b8966 0x541eb815a8e17 0x41c0a784390102)))))))))) (q (q (q (q (q (w 0x1ecc34b86d70e9e 0x12cc05989f10f72 0x56e385874d004e 0x9641b44b119cb6) (w 0x396c65487131622 0x213454688469623 0xbe4188864f10a6 0x2ce61888852951b)) (q (w 0x2ce259dc4a51519 0x184459d4b398c5e 0x2cee31e8b39064a 0x2e5650383111529) (w 0x1a241488b3b0f66 0x2e5438a4b3b9622 0x34aa59dcb3b06d2 0x213a5cac9130ff6))) (q (q (w 0x16743204b9f8622 0x2e567238b951797 0x1dbc3c18d8d18e9 0x31dc3dc87b70d2e) (w 0x2cee59d8b9e97bb 0x2f8e6888a7512d1 0x2da64ba8b6912d1 0x1b5c0a782471965)) (q (w 0x317625980b30f72 0x31745ca815d0e99 0x2c465888b3b0966 0x184c3a6815d0675) (w 0xbe434482591622 0xcee59d870b1676 0x2e7a11ac5770469 0x152385c33b030a)))) (q (q (q (w 0x66127824d0032 0x15625783d70865 0x2882588c4af1795 0x1c2a3f3c8ff0fce) (w 0x378c43548ff8c26 0x183c4b88df91677 0x1cf43528018972b 0x167e542859e8d4b)) (q (w 0x2b6c6fc8b9f90ee 0x31ec58886a49797 0x97c37d89d31c8e 0x164c55287a70f3a) (w 0x2a3441c87c3152a 0xc9434488ff0622 0x63c0be818505f2 0x1c2c19d835d0326))) (q (q (w 0x1a2459c870b0c22 0x61472d833b030a 0x306c3c6433b8676 0x17be14885930bde) (w 0xcec188853f107d 0x89463684108677 0x15400c4411844e 0x39043518411049e)) (q (w 0x1d3c3dc86fb031e 0x24b202ac63b0f66 0xafc6fc89870a96 0x1ed435785eb1cfe) (w 0x171c2c982910c76 0x13dc2288b6917c6 0x11cc28d46a5912a 0x241420a84cd0e17))))) (q (q (q (w 0x327c2eb85d1134a 0x1ff4688898d0cba 0x15450b48ff89ee 0x23fc2c982910c76) (w 0x10bc07b88950d4a 0x25143fd89130d12 0x18d451046a5826e 0x2d46374635957e)) (q (w 0x1d3c52383d10b2a 0x1ee438d83690f66 0x1a9205ac2970c76 0xf4645a88d3063a) (w 0x1e222cac6bd1b15 0x174c2ca8873184a 0x197c331871b0cf2 0x284431e84dd0f72))) (q (q (w 0xf444ba8193094a 0xf4645a863706b6 0xf461e8853f109d 0xf422cac0b31659) (w 0xc9c1958329064a 0x5421e8c33b11a6 0x213c4d284cd00b6 0x3440518b9d0e9a)) (q (w 0x16e3fe807901ee 0xf44352c6891329 0x23fe19d805e87a3 0x1c6c1b4818500a9) (w 0xa442c9863b0f72 0x28841438c0680ab 0x274c7238c5f0b22 0x285e3d3879d0e36))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336049359281397801),(3,14942159955973048942596),(7,128657491853459),(8,128657491853475),(9,131952268165232),(12,6085386449600359341903236829511696),(16,1876037),(17,31435797881070761627820037),(20,10921229162901490114567),(21,179227241136199),(22,869295345141883032),(33,9740205143287027277828),(34,9740205152083120300036),(36,14228750533),(37,11275534473),(42,1393950396662641857123016224421024686818926598),(45,306289691236056683257042427276347807637529),(47,102266796187706),(50,1585320401322631191),(53,14942214005766452543494),(60,95668115996806),(63,237708063293524588113074257929),(65,11843246595064599838737),(66,100065759666200),(69,1062181872851422762905601449992),(73,8523808833),(75,77380587633869978181869792),(79,25569468520),(81,117658147291287),(82,137450900086931),(90,640374024117684343827341575526297579304737671270458819567013601681414),(95,990910679572750483),(96,1134996176539451420),(107,66498742336053757865033852),(110,10256777044239291965458),(112,999917878961709203),(116,7748456757111532191891),(118,968374536876777616),(119,819742003801809042),(120,963857191877664914),(121,963870386419859607),(122,963870386419851410),(124,4612122914324849606681),(133,8523251546599267180693),(138,65288783485265699161686164),(145,3320801272524366372887),(147,92361929850908),(150,986391133604241542),(154,1004422576154566802),(159,564532698138107373520033136656),(169,1035916984737120284),(170,68725181227028),(173,20770911632093914403693024503258128409),(179,1004400035360940166),(182,140754468954238),(191,1053962173800874068),(197,386269332112014665571836854288),(203,1139533865254944864),(204,10920972448372451778596),(206,869290396399902854),(209,55616823408919120069165201),(218,1008911880453062808),(219,860289793879400594),(221,17046642767),(223,1860009738398629923),(225,137453047701667),(233,13134550210373489074181),(235,37782658542144952042070041),(237,425883413369146834369548369936),(238,1582191373794258791636246970105860),(240,63140865341167904531757495422608867334),(244,10847144907794861588519),(245,10847144912193109418018),(255,100067035119783),(256,1035923583082487970),(259,1080992568060772464),(269,101166412513432),(277,250085953230210760012963512345),(278,2150098839976533167854894152990724),(280,1058443780578132131),(282,131403183644839),(288,940931155507576443238619766829),(290,37220919453081069725216976630066692112),(293,117108861214840),(301,89070979162196),(311,1085497816955330684),(317,71939609518613187676946601),(323,517249969199395741771411336494911381028870),(333,2271823009066154195719340926566406),(334,122105640140007374858846224),(337,69822587350213336656715910),(338,1013428127954256029),(350,72542633555360055442088102),(374,7121298996998347890838),(385,1378456459527085824198142078855569491686888328103110509877082955390982),(394,8855193795855399624744),(410,855784546461098007),(411,123315045777652445849600045),(413,6899645280254400389145),(416,869299743725060230),(421,5071152112789361035927139319726232),(435,4169401060404111065105),(444,108312768168070),(445,13355991186),(446,116009349562502),(450,77380144799411771899748512),(454,11953868503918762827780),(455,11953940561512800755716),(457,1076457628526428294),(458,15302492357),(461,12913288357382577635358),(462,1753287),(463,1884359),(473,58160540017211639728937772162989932560),(474,36574175475913289288097817),(477,139649520443436),(478,2271899778577775274351287710793772),(479,112710814679174),(482,120407396073606),(483,129203489095814),(485,128657491853447),(488,75562475952411439698272281),(490,186922681606164),(494,128452353245149422426816524),(495,3568263526443871349270447440603547097584836614),(498,9445872513900143747284),(500,15302434957),(503,15369609357),(508,131955422757008),(509,75566497784037700388667526),(510,1148548761762881719),(511,9408924975958851068087),(514,12987016787980898795549),(516,12986944727637813633041),(517,427408943635834869438982193436390387236880),(518,34155881083312061513179161),(519,12396644407632368042000),(520,294108571760880527150513285053694478565483148562530310),(521,12396716473473078755344),(526,123159329734800),(527,13503584176538450182190),(533,16779010195),(534,981902380739747986),(536,34155733455309678701781017),(545,1031443625975152818),(554,77380661366789881808347326),(562,118761685926023),(563,8191327264457341788313),(574,1153061708313116735),(576,124834135071054884078067732),(581,122610245058738),(587,89464348029139843910148101),(590,1414164371814473757),(592,208915598630941),(593,28253823080),(600,1531279404348055581),(603,1950094376940314649),(604,16978903068),(619,1135030266232471708),(620,9298154428528259072029),(621,140203907670182),(623,2150175607069896720337866078683142),(626,8523359633541422145688),(632,1008928926708973726),(633,1144037465621479582),(634,1144036915530088606),(636,1125997774250328198),(654,6004321182859828938082193601011720),(659,132506520756420),(671,68725181227033),(675,13134568225872583958569),(679,125352446599271),(690,111225344864155832655814697),(693,7896035226496384942232),(695,1927601120902733866),(698,5192928280498603559502268958359721),(700,1130532711032996003),(708,1139476684006236209),(712,1711436585461522509),(714,563003285439750169),(715,756670712458387501),(719,206725232664617),(720,125356540371044),(733,21542936680),(741,544997681681211424),(742,27985420380),(750,1080995317913796782),(751,1144045712696983726),(759,4612194985663789539373),(779,118210252169369),(788,3449113),(793,120410617634994),(794,11419163596852167439197327265427066372722939559942),(801,16980598910),(807,117653516009500),(820,9335119974268373172288),(826,4464580493529634439193),(829,207996898847158477818741964804),(830,3300651862799550348130901652447504217611141126),(831,14499438098204019703812),(832,14647012050793696116740),(833,11745296521),(834,14794766178158820032578),(835,14610172612439680614406),(836,1040449),(837,15089787958356128956422),(838,30528513220560426962755609),(839,208915598811237),(840,3481897),(841,3514709),(842,14351918195407746891782),(843,3547417),(846,3252489),(847,3350793),(849,3219725),(850,17046634561),(851,129661279064764051601522700),(852,14462598659850004201478),(853,3088713),(854,14794640053176776130566),(855,3481969),(856,57430839444746900940996648),(857,3514697),(858,3416379),(859,3252501),(860,3186967),(862,968378385771602040),(863,212949262803023434589264822288),(866,14056563113100126093320),(867,1337586683192983560),(868,196271215050844),(869,16979066908),(870,10441208451781321949190),(871,139648446701596),(872,13134568224771998818345),(873,3416349),(875,3547421),(876,76776087542309500306473094),(877,1715922041267847188),(878,125352446599209),(879,3449161),(880,85837127659277656353087508),(881,3252519),(883,3006759),(885,3449129),(886,3088681),(888,3547433),(889,3186987),(890,3219755),(892,3416365),(893,3547437),(894,563016481123401820),(895,1466488),(896,3383607),(898,3383611),(899,92367097831529),(901,633893310308999302954081321112),(903,10872832079),(909,3547457),(910,1657386792259280944),(912,14499618272979467206722),(913,3252549),(915,3252551),(916,208922041360492),(918,10872832072),(919,94568872820780),(920,92369849565224),(921,11806425149668885504025),(922,139648849559678),(923,14610298737421724516418),(924,1143983581363347525),(925,125355198398564),(926,15053020595190753755202),(927,89070912028700),(928,126454710026342),(930,1157565308946219104),(934,4612068860131788660758),(935,3449173),(937,1441205211435089945),(941,117658617004118),(942,1157564200911765600),(943,31435465893739874790965256),(944,105563989098560),(948,100066430959670),(951,3514721),(952,10872832120),(955,1878060425221546020),(956,3449189),(957,1715930838636208196),(960,89070643593240),(961,153933775577095),(962,12349530260),(963,7895963134813123977302),(964,10537074732),(965,65977476358213),(968,138549337931900),(969,123156175143008),(970,2292179711696774761222180664901661),(972,1139532766214004890),(975,25301065820),(976,116559105376340),(980,4464440851152175808532),(981,1053962173263904832),(983,3121505),(984,8117526748223207784582),(989,64080079026579955574947924),(990,139652204798036),(991,84629234974443437727916057),(992,13134644787616005070889),(994,1130522268021661844),(998,8855464068462991482920),(1002,837765198806908986),(1005,139649185103993),(1007,1067470223769706644),(1008,1148520721598988442),(1009,562996687229132825),(1010,563005485268770889),(1011,4340698125673790103975380327317520),(1014,1148547663124029610),(1015,11584821015408973963287),(1016,77077913344507014825640081),(1031,4612194985665668907088),(1034,1130524467246309524),(1037,563007134804320297),(1053,89070643503128),(1056,1053962173263609884),(1071,89464237222574612355031048),(1074,1053962173263708200),(1087,12214804552),(1088,1876180),(1091,89464347776934416151093256),(1104,111225344823623436009480237),(1107,1053962173263822902),(1119,102265454215226),(1122,140204578537530),(1123,4612194985665668907056),(1133,10920940892388331905032),(1136,9335119940178143903772),(1147,89464347821972611783745544),(1148,111225344855152482161369129),(1149,4612172457769041264672),(1150,12953026680),(1151,450647957696236284769385005081),(1152,13134568226422339772457),(1154,128657491853432),(1155,193520556802127),(1156,117659959230488),(1158,99136086609449551411879961),(1160,116559843393620),(1162,1531277205324406809),(1164,77078319024241903599452316),(1166,139104396026052),(1178,9408924974309784903863),(1183,207266331238485),(1185,4464580475936307388441),(1187,1053963823134769180),(1189,96720412005798554229776409),(1191,1144042962843959422),(1228,11807055680006607323164),(1229,11806425149670093676589),(1230,8855464076159304409142),(1231,1080990369707925609),(1232,1531279404817883209),(1233,8523224525002375504008),(1234,1013405584475791494),(1235,9445818464106471301265),(1236,1876077),(1237,2150158270771006118228631549427716),(1238,864796144299327633),(1239,9297983260952133558396),(1240,3416405),(1241,176477790969876),(1242,7896035226495780937880),(1243,999919524672323670),(1244,3481957),(1245,25942680003081725013854013281011702741382419578886),(1246,31434469602905265302405128),(1247,3088705),(1248,207262304419872),(1249,12282175636),(1250,9445818463004208210065),(1251,16778936503),(1252,828759099802067089),(1253,117109935120537),(1254,14295687321),(1255,77380144799411771899379857),(1256,101167016419481),(1257,3416445),(1258,3121473),(1259,21542969436),(1260,4612068860134003310621),(1261,29319587364907654114918425),(1262,209461327675424),(1263,9408852906269715636422),(1264,1153054011597389873),(1265,6789194545579406074001),(1266,8892159398779313922193),(1267,16175112365),(1268,12987070831177568092189),(1269,193140408490553001469529890820),(1270,1261083214357930006),(1271,1531292598487195668),(1272,208915598581789),(1273,3121467),(1274,279796514172965306069961351188),(1275,999917878962200774),(1276,8634089657919538003996),(1277,137453652058290),(1278,309519165960714329613159235613),(1279,127006882062505),(1280,9445818464105129156753),(1281,1135035763589218428),(1282,1139543212245655771),(1283,3449209),(1284,12986944728738130567197),(1285,14161477780),(1286,202868284817500),(1287,3579091739247865626692),(1288,563003286044246048),(1289,2892097),(1290,1445708813008863264),(1291,513166580796332100809089048007460717273094),(1292,1085493969402249260),(1293,1013428677710069917),(1294,15772459181),(1295,702617072911818780),(1296,2150158270771006118235229424582662),(1297,101715094208552),(1298,101715093749800),(1299,89464347903035205851840537),(1300,7859114700806403817619),(1301,954858789118541908),(1302,72844569857857132577472648),(1303,1603343596529229865),(1304,9334737101772949200920),(1305,619017172398739073801984327708),(1306,9408852906269715611798),(1307,4464621025928092917792),(1308,990912329042010260),(1309,3416421),(1310,1661887643107762244),(1311,869292046204256390),(1312,1148557009375551696),(1313,65289927187904619238072468),(1314,105015240040582),(1315,4612194984565888647216),(1316,869295345141883030),(1317,2924885),(1318,9445881512852389896375),(1319,13134626772667739963428),(1320,828762948092846230),(1321,209463139803156),(1322,208915598712877),(1323,544992733878943776),(1324,55531042103365),(1325,139654956302400),(1326,1148557009375518910),(1327,1153061709319864540),(1328,1764762774112797123438590556241924),(1329,1040432130579177608),(1330,1153060609606656197),(1331,9408668240540568117401),(1332,57430544247297177884737580),(1333,16980418733),(1334,9408663734191557648528),(1335,1148524020670529670),(1336,563009333223923732),(1337,1148520721666203798),(1338,9445881521098324631742),(1339,9408979025751650787518),(1340,1603340847951945795),(1341,1148522920890466438),(1342,3136252773042634358804),(1343,1414166021082112026),(1344,563009333223923780),(1345,37782326356633139330547744),(1346,206716306792489),(1347,1148522920622030982),(1348,111225344855152483302244369),(1349,1744450650320982405170890815881220),(1351,1085473624947933318),(1352,130857387352233),(1353,1148550411634270377),(1354,206718655995932),(1355,132506923606212),(1356,1085464828318040198),(1357,175932665503806),(1358,69822587350213885338714246),(1359,132506923622598),(1360,1582191373794443236556237485244420),(1361,25301065836),(1362,2555776747748960717202868393869318),(1363,9445602264932320223377),(1364,563009331411681312),(1365,4612172460517820334105),(1366,32644797613767974040444964),(1367,563012080190865453),(1368,563009331411796016),(1369,4612172442925231693872),(1370,4612194960923368546349),(1371,7932928714643804045465),(1372,154485746286624),(1373,1441187619047579689),(1374,1040432130579177622),(1375,292756517445337105),(1376,19647332181193240051105812),(1377,3732416506929609391830743367491604),(1378,84634178886489581866393620),(1379,3514649),(1380,3088665),(1381,4464580457792821968916),(1382,16778936483),(1383,119859250946199),(1384,139653815451748),(1385,89464347790447414392070149),(1386,855785096552456355),(1387,16980418765),(1388,9445818463005819019433),(1389,17047535737),(1390,10330505466592283009044),(1391,84628386370159656615223316),(1392,7932955736791659724953),(1393,12544240884268099248148),(1394,1531279404348022804),(1395,1105975),(1396,102762421346442267177754644),(1397,10330613566177009647636),(1398,107598567396306945705582628),(1399,3837377677627759034388),(1400,10957820890079981543460),(1401,10957852425724612870180),(1402,1441187619047448601),(1403,139650191573113),(1404,139105066270805),(1405,968375087236694163),(1406,12987016787981905764384),(1407,63140865351073540909036793534190059526),(1408,139654956302364),(1409,702584083737419785),(1410,4464621029774571446304),(1411,30528955996465789566951449),(1412,4464440864347859001376),(1413,140202431144114),(1414,4464580493529634439197),(1415,8523251547150365376681),(1416,1711436583582408749),(1417,15369535597),(1418,108314177724550),(1419,2271830445472209030955562512285702),(1420,15368822853),(1421,1144053402029006873),(1422,13134568226422340100169),(1423,139652339056761),(1424,500914421643819637894367853433639535886352),(1425,4464440864347657674784),(1426,16845832340),(1427,1878069770600488980),(1428,972894629849628806),(1429,4464580475936106160160),(1431,68727597793384),(1432,68727597834341),(1433,99135643833548586854195208),(1434,2398292919958219440136),(1435,208915598680093),(1437,1693476616468897888),(1438,139652339515518),(1439,140203907670214),(1440,3088753),(1441,10330568524683177787400),(1442,131403183644834),(1443,140203236122793),(1444,111225344855152483302449200),(1445,1080989263283986477),(1446,126455112474729),(1447,15839567941),(1448,100616455266454),(1449,117659958976598),(1450,14362787961),(1451,17047142521),(1452,76166901973210014553391124),(1453,1153061708111863998),(1454,756671264898981928),(1455,9408924974859943420080),(1456,9445818464106203160752),(1457,1153061708514549950),(1458,8191327264457341984921),(1459,68725651447828),(1461,1130507972424163494),(1462,104465887019143),(1463,7932955736791659724959),(1464,1085464828586475654),(1465,7932955736791659724947),(1466,1080989263015518249),(1467,89464348038150891455676424),(1468,16912900220),(1469,107598567364772951415431204),(1470,77380661308244735987212448),(1471,1080963974248079414),(1472,855784546461098134),(1473,90673421170501635002310673),(1474,15237276342003666550819),(1475,105015307264163),(1476,65978281828393),(1477,36574175336292354722398233),(1478,10330613552982870097937),(1479,16979525696),(1480,117110270664861),(1481,1053967671761666148),(1482,113647292040904710762209376),(1483,1080995317913796785),(1484,1445708812404367385),(1485,1008892082800304153),(1486,963857191877664917),(1487,1693493109143355513),(1488,1080995318115123374),(1489,1072111691360818322734651219976),(1490,9445872513900143747292),(1491,2271892346101135253292025345753104),(1492,37783101209959525274329113),(1493,32644834507269867032854596),(1494,31435797881084508140503048),(1495,693303852728554641983300378632),(1496,13134563722822712401961),(1497,5679728343125351036208532454244356),(1498,11806488200064876650521),(1499,16979525660),(1500,1261090910939324436),(1501,13134590746069945851940),(1502,1585381974309847072),(1503,111225344855148633400934441),(1504,10330361346456203501573),(1505,207262304419888),(1506,1157564200911765568),(1507,1441187618846269481),(1508,1441187618846138393),(1509,113648398845549133335347321),(1510,58032903741820955915370516),(1511,193520556695584),(1512,9408708773487305965718),(1513,1441205211435089949),(1514,12987016787981905403921),(1515,119686534126683053747281926),(1516,864785694038827049),(1517,10847144912193109418021),(1518,1405117104809503373994586139669044296107106320),(1519,36573843258859784497184788),(1520,13134568226422339739683),(1522,1148524020133937302),(1523,117660630065216),(1524,29319587364915350897664025),(1525,1153061708514549982),(1526,140200686051494),(1527,138550679928953),(1528,563003286044024861),(1529,819743653069250706),(1530,12214804547),(1531,12952371228),(1532,130857387352227),(1533,116560447348820),(1534,267425577257171164430682325012),(1535,9482653343878499565664),(1536,123151745122332),(1537,131948911886364),(1538,139653010104416),(1539,1441187618107891729),(1540,1441187617638129681),(1541,1153061709118038183),(1542,864746659497156672),(1543,628911625031406149845175746576),(1544,12544650716782462148672),(1545,37783101313542316703850521),(1546,131953409015920),(1547,139649990410366),(1548,131953610137712),(1549,27985420396),(1550,3023169),(1551,963870936913961112),(1552,1441205211435089951),(1553,1441205211434975257),(1554,11806353092075116109849),(1555,435579043897361967706576557386363226660870),(1556,102262165545018),(1557,9445872508951536042110),(1558,990910679572963476),(1559,1026939476592181396),(1560,89464679944441726964629529),(1561,250085952602926880966257614870),(1562,7121271975400315183248),(1563,137453383622834),(1564,107900798693555476030062617),(1565,3984965149814021595204),(1566,1080995317913796799),(1567,1876053),(1568,8321974316),(1569,111225344864159682825420845),(1570,279803768465896887926399565853),(1571,5192928283519811308399118393860254),(1572,990910679707459780),(1573,1441214007527940128),(1574,23576857594766550171230217),(1575,55616971036922052972101768),(1576,1148550411634393254),(1577,16107167856),(1578,4612172460519766851664),(1579,4612172460518827106333),(1580,102265117949996),(1581,12987070831177568067609),(1583,208915598811243),(1584,186931808477204),(1585,1441205211434917905),(1586,594281041407443764039315194025),(1587,1878056576125411401),(1588,208915598680155),(1590,118780098020886115820675078),(1592,1878060425221546052),(1593,860287595661549730),(1595,208915598680149),(1596,4612122914324849491993),(1597,208915598762029),(1598,9445818464107209531561),(1599,1153054011731345489),(1600,9445881516151260184751),(1601,9445881521099398504607),(1602,9408965510005838848215),(1603,132506923622566),(1604,132504104542374),(1605,9408852906269715611846),(1606,252563344060155608334577418256),(1607,206720669122618),(1608,7010591510957521100953),(1609,208915598762085),(1610,1139543212782469240),(1611,89070710726776),(1612,101166412513425),(1613,127005875396777),(1614,1040432681274597526),(1615,1153061707440677054),(1616,208915598811181),(1619,1466422),(1620,229256563695645),(1621,8117540287063797284998),(1622,8486367059600433004593),(1623,7822284272946888998961),(1624,7121204404911619604625),(1625,563009332753702937),(1626,1040432131183288470),(1627,9408668240540568248489),(1628,4612172460518826811417),(1629,12349317267),(1630,828762948092846143),(1631,101167352135815),(1632,534854480019477870189562626149),(1633,37782769240638638900453421),(1634,75566165760667020611002522),(1635,37783101313559911037378585),(1636,9224353939235515285650),(1637,941353489002733713),(1638,1076461477823897769),(1639,828762948696850591),(1640,999917328065290387),(1641,828762948092846232),(1642,69520023853911953403691110),(1643,8412706206641659936916),(1644,229256563884124),(1645,563003286043729945),(1646,102762421346442267177754649),(1647,532372554352735999789439778950),(1648,13134568225872584187940),(1649,116006530498644),(1650,131955422699664),(1651,8634089658472852021461),(1652,37783101264007119117721625),(1653,16175161573),(1654,9372031482863361294462),(1655,1144003376062832766),(1656,13134568225872584286281),(1657,7584161833),(1658,9445872506202085826686),(1659,1148557008570163405),(1660,77380661294678951389028407),(1661,76775312806084401725513891),(1662,129206710657202),(1663,563006585048506409),(1665,1067421837338255380),(1666,1130529965207117974),(1667,12214853686),(1668,1153054011731583152),(1669,633898146676450623413661597750),(1670,1531274456545304595),(1671,250091696365773233695362457608),(1672,1157494381520748640),(1673,1080989266169692265),(1674,1067479020399337635),(1675,1135039062794502253),(1676,1026937274548166740),(1677,17047535718),(1678,17047535742),(1679,2080871),(1681,37782916796572980434305056),(1682,7140274776597630169522229465055262),(1683,4612172460517820334109),(1684,5152044032257279179542126351687710),(1685,517249968732870609721648218416342255255558),(1686,11806353092076055748637),(1687,563003284097843229),(1688,4612194980717128228937),(1689,4612194985665400012845),(1690,544992733879058480),(1691,544997681681383465),(1692,1711436585461456925),(1693,1441214007528112169),(1694,207266331140125),(1695,1441214009675620369),(1696,1441187618846335024),(1697,131956697145449),(1698,4612194985665400447056),(1699,1139539363417989240),(1701,1062975420973621459),(1702,126454306889756),(1703,9335106465120168443968),(1704,9408974522701309378684),(1705,9408821377773050675347),(1706,11806425167262682292249),(1707,10330460425648139870216),(1708,9408924976504311513222),(1709,633902378359572655932993306758),(1710,1053959424954695800),(1711,9408979025752724644060),(1712,131949516365865),(1713,140201826934967),(1714,128657491853384),(1715,6653264252375775407808097297178632),(1716,1157565307067269232),(1717,9408965510005369086167),(1718,9408924976508338536568),(1719,125908377247917),(1720,15435898921),(1721,1053968771273293926),(1722,1053968221517553861),(1723,1053962173935091798),(1724,8855491117553848434800),(1725,77380144857966262630260912),(1726,137453383336083),(1727,128658230165717),(1728,1148555909394112725),(1729,1148520721598955670),(1730,1126026914529992873),(1731,140203504844978),(1732,77077470591120199711760562),(1733,1884374),(1735,17047142526),(1736,77380661420837475383206071),(1737,1148547113099509926),(1738,1148557009174143198),(1739,77380661348779880607105144),(1740,1040432681274646680),(1741,1153061707037991102),(1742,1062978170289602773),(1743,194068164771872),(1744,631414406587574302241830600838),(1745,127006882062499),(1746,9408970009756571443397),(1747,140203907670230),(1749,9445818464107209826449),(1750,1153054011731837073),(1751,9408875429215654568089),(1752,596756921190862108112477814918),(1753,4381532844222661455497714086346886),(1754,1053962173263577112),(1755,1067479020399337592),(1756,175934678769696),(1757,1153061708313092311),(1758,1085497817693896824),(1759,1085497816954896428),(1760,12102005421855090442248),(1761,1148548761561784510),(1762,5172611207969130747720375494508678),(1763,9408965504507206623407),(1764,140204578537635),(1765,812187197062890234389042069512),(1766,68727597760604),(1767,1814684258617312870327101546742102362629966621991560749062),(1768,9224331401442813452422),(1770,1139543212245549260),(1771,8191322758106519355538),(1773,13872708237237221793865),(1774,1441187617906696224),(1775,1143983582705688617),(1776,1693493106324742185),(1777,1693476613314576425),(1778,864780199165861952),(1779,36573843402994765124673565),(1780,7140042078632064448836949919891488),(1781,1950094375799562272),(1782,13134644787066249257001),(1783,117110337888409),(1784,12550373420),(1785,12986998773583396315168),(1786,13909313446075121041416),(1787,107598862521694126921556004),(1788,1040435979809603753),(1789,11807055653618126757916),(1791,563015930897768533),(1792,176480005660701),(1793,76473450488741795987030100),(1794,9335106469518751998149),(1795,15302287460),(1796,12550865044),(1797,117112149835929),(1798,12349243512),(1799,12986944727636202749969),(1800,819712861978271798),(1801,8412706208291262996684),(1802,5755929122290580848668),(1803,12349284499),(1804,1008907482473635936),(1805,123157315993696),(1806,129757405282400),(1807,1445795126819364905),(1808,12544240884268099280916),(1809,10330559509787811454981),(1810,89464237222583958203867144),(1811,65973449334793),(1812,4612172462718655832137),(1813,89464975092337560468619289),(1814,11610816570),(1815,8053538860),(1816,623986766573227455825021427836),(1817,623986766573227455825625555068),(1818,999917878961954963),(1819,89070442053660),(1820,138551015473180),(1821,1135008819244875816),(1822,693314125387869077034733117465),(1823,123157316124768),(1824,118477608307068424572575750),(1825,59156690237917128825461407159616364585),(1826,65977744924713),(1827,208915598630997),(1828,92366024007753),(1829,8486331036853412347932),(1830,111225344864159682825560109),(1831,65288783422205408773832849),(1833,12544168813476163264525),(1834,9445872513899808170189),(1835,633901773896662859066585596024),(1836,828762948562657443),(1837,12549718044),(1838,4612194960923569791017),(1839,126455447863324),(1840,89464347903039054343880729),(1841,65289927187904619238072341),(1842,285108370457109357699441928623947172990393462965911577),(1843,76473192180283217255039004),(1845,1153054011731607661),(1846,14020606445700124639317),(1848,684613671397957656),(1849,6530926617748053295238),(1850,10330559522981749661718),(1851,1441187618107924497),(1852,1441214007527841809),(1853,7464758664006427647793953608433680),(1854,16979525676),(1856,37783101264002721272668185),(1857,12214853752),(1858,25994783057009696403808272),(1859,117110337888413),(1860,959355791273533464),(1861,8412688192240398573716),(1862,1026939476591968409),(1863,794791661212995920788770365481),(1864,1085493418909147333),(1867,1441187617638162449),(1869,37783101282017119312257049),(1870,1080981019430133872),(1871,1035945023156428902),(1872,31435797845041965414219784),(1873,9445818447612454764717),(1874,1026939476591673491),(1875,563003286044188704),(1876,9261319493223376789691),(1877,1008923425392205920),(1878,11610816540),(1879,779188710595108889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22cc50b8b7f0c41 0xc9c452889f0f9e 0x19ac47f83290656 0x2a361e8832514ea) (w 0x31ec6958c071441 0xf445468b54965b 0x2ce647f83d0951b 0x197c33185d30cf1)) (q (w 0x183c50888b109ba 0xc9c4568193094a 0xc941ad8a8d1672 0x3562546c3d10c6e) (w 0x19ac32f865d09d6 0x172c30786b09673 0x18444644b69857e 0x2ce45b488d097c7))) (q (q (w 0xf44552807b031e 0xc943448b6d05a6 0x230c3e98a8d057e 0x3ac45f4b698676) (w 0x21641738ad51702 0x19ac46882bf0b96 0x55c30888c914ea 0x2a341e8833b064a)) (q (w 0x19ac53a8be2917f 0x31762c98c58980f 0x61435788350bd6 0x30a46478a570f46) (w 0x99c12c8c0711a2 0xf4419d88bf16d2 0x383c61148bf864a 0x2a942e687130ed6)))) (q (q (q (w 0x2da625281930d12 0x9645b4806117b9 0x2da60c9868918f2 0x232a467c60f119d) (w 0x230c45f8b6996d2 0x2a34169833b0fa6 0x1fc623987f0917f 0x29d432e85d31b15)) (q (w 0x35844384bdd8cd6 0xafc4c28df9180f 0x37e472f8a6898d7 0x2184534c2bf05a6) (w 0x31ac2e585610522 0x31ae310860f0a7e 0x31be4878d2b1805 0xea45d94c759c8e))) (q (q (w 0x141ba86990d7e 0x179434a83770006 0xa6450b85cb0bc6 0x1a5c22882d318ea) (w 0x1acc3ce89d30f4e 0xc740ed40038f4a 0x250441f85ef000b 0xc1f880630772)) (q (w 0x18f431d84af0f06 0x1a5c4e989f11c8e 0x171c63587a70f3a 0xe5ee84e90cc6) (w 0x259c6fc85cb10d1 0x178e15f86111b16 0x1796723894118dd 0xe5ee80030bc5))))) (q (q (q (q (w 0x371c43889a50001 0x17be15f89851bf2 0x164c53485290f99 0x12542be85ef0b96) (w 0x13a431e863b152a 0x178c4e98a070a7e 0xda438987150c1e 0x2db421780f70006)) (q (w 0x81a001cbdd057e 0x17bc2ec84bf099a 0x21343078663130a 0x1fcc02a45ef885e) (w 0x37e4534890b127a 0x21843e6c60f057e 0x1fce31085630ac2 0x16442c980050315))) (q (q (w 0x274c723863b18be 0x17bc3f980058f3a 0xafc5b680f709d2 0xc0c7818517ba) (w 0x29a630889668bdf 0x18843e686110f0d 0x63c2f78a69000a 0xe5ee8003030a)) (q (w 0xf3c1d08089162d 0xfd43c184330a06 0x284434b874f0ede 0x31e43dc87b30f6e) (w 0x2e5463b8193094a 0x3002002c2bf0c42 0x24e448187eb165a 0x391c31e84a5095e)))) (q (q (q (w 0x1e7438d89d313e2 0xe862f080050f4e 0x3a9a2f7c61112c1 0x285c5ca47878326) (w 0x24e448187eb12e6 0x19e432f84dd0f0e 0xca419580030742 0xd6c54682bf117e)) (q (w 0xf4419d8637064a 0x27c418e88528007 0x18f42578b2d1132 0x1e7438d89d31c8e) (w 0x246c4a688030f4e 0xafc3c3cbcb0d12 0xca419583271172 0x1a241e8800311ae))) (q (q (w 0x19f2001c33b064a 0x291c73285c917b6 0x1ee43788581118e 0x234c19388b487a3) (w 0x38dc16845818676 0x2b54173853f0b93 0x1604001860705ce 0x13a4682467d864a)) (q (w 0x269426689ce917f 0x291c3a6884e948f 0x175c45f80d101da 0x263468886610ba6) (w 0x2db4315862d120a 0x13a427b86070d12 0x391c62f83de951b 0x1ba437589d30e2a)))))) (q (q (q (q (q (w 0x213c2c9878887bf 0x31b431a4b179752 0x153473283d103be 0x39045d483270656) (w 0x1c6c1b48bd70dc6 0xca414b863b0f72 0x33cc6e7892c87a3 0xa5c4a287fb0c0e)) (q (w 0x18ec3dc869707a2 0xf341ef84f7162e 0x2a34316862b120a 0x251433e8873064a) (w 0xc2c089130ff6 0xcec46983290656 0xf7e144878887a3 0x1e419b807b0d15))) (q (q (w 0x17fc5b88269112a 0x1fec48984eb0ca6 0x18ac4828415128a 0x26922a6c57d0c5a) (w 0x18d633085170bae 0xda4385c1750e15 0x10bc07b87b90e36 0x14fc42784cd082a)) (q (w 0x1e26316862b120a 0x1e24723854d0c75 0xf7e29f884f07be 0xa242ff85b71129) (w 0xe5c628454d84fa 0x542229c4531b16 0x2bfc0ba897f07de 0x1c6c4e98c0906d2)))) (q (q (q (w 0x153422987590eae 0xb8c0688acf173a 0x1374275865307be 0x14fc42784cd0c6a) (w 0x21cc4c68d11082a 0x1fec4a2890512d2 0x18ac31680f71226 0x13dc303868916da)) (q (w 0xfbe6db889487bf 0x21cc58b8b890169 0x244c3fd894512d2 0xf441ef84f70c0e) (w 0xca419585810cfa 0xc9419d800311a6 0x22540ad8eac816b 0x18f43dc871b184a))) (q (q (w 0x25d44398193094a 0xcec4698329128a 0x342205ac0b50cfa 0x11cc28d89a504d2) (w 0x3dc0adc4cd082a 0x9a64c687fd085e 0x1d6434b8e270209 0x9a417180d108a6)) (q (w 0x133431a84dd0ca6 0x241420a87fd0c0e 0x21cc4c6862d0c56 0x133431a426992d2) (w 0xbc45f43d1882a 0x13a433083d10ba6 0x34445f43df8cd6 0x15362e984538e9a))))) (q (q (q (q (w 0x13a41ef86611066 0x18ac31688a70cd6 0x18d65b885fe8b03 0x17c193858116a9) (w 0x2d4001833b064a 0x234419388b28cfb 0x20d233ec33b0cfa 0x13a41ef86610a9a)) (q (w 0x2f8c2a6c8c50cd6 0x1d6630787408eaf 0x22fc07582e715aa 0x19ac27486610ba6) (w 0xf7c307884a8f13 0x174c45f80d10e9a 0x2a3633584e90cc2 0x3ac5468dc90eb1))) (q (q (w 0x13a433085d3117e 0x11cc28947598cd6 0x181c6fc8d8a917f 0x2bfe3088868951b) (w 0xda408282090c41 0x1ecc38d8697140e 0x39ac31d4b178f72 0x21a40008175162e)) (q (w 0x56c17180d10c22 0x3dc26683d10ca6 0x19ac3038b6d085e 0x2a520adc415151a) (w 0x194c31a4b9d8a7e 0x20c445f866b09d6 0x20fc59684950afa 0x18f431d88390f86)))) (q (q (q (w 0x1c6c4e989f11c8e 0x56c5ce87a70f3a 0x10bc07b83cd082a 0x1d64335860716da) (w 0x56c3088d7682b7 0x1d5c194832b0eb2 0x2d4315862d0676 0xefa0adc003064a)) (q (w 0xb9c56a8b8101d6 0x183c4c2463596da 0x295a3abc5db0ca7 0x34458b85e51ac2) (w 0x1d5c330851108c6 0x13340008175134a 0x2db421780f7026e 0x14461e684e90fee))) (q (q (w 0x17964268d3d1739 0x179431a851110e1 0x18b46e48d788a23 0x5d400045e58c56) (w 0x17942888a688c6b 0x19f40ad88d10656 0x1814303833b064a 0x140a0adc0b50006)) (q (w 0x1d3c3b784331c22 0x31dc31087b30f6e 0x22b40c984a5127e 0x2d419d805f064e) (w 0x1f4c4618b6880bf 0x56c02f82d30676 0xca419583a08a23 0x2d4192805f0a22))))))) (q (q (q (q (q (q (w 0x14459405f82b6 0xca41958327127e 0x56c02f88d112e6 0x1605a833b064a) (w 0x14a202fc8ff0169 0x22bc02a88790b7a 0x229c452889f0f9e 0xca419583271662)) (q (w 0xc315862d00be 0x20d202ac005016a 0x55c4f88b0518b2 0x323c3ce8a1713a6) (w 0x230c3e98005016a 0x1ac202fc33b117a 0x231a0adc5490ac6 0x17c133825918ba))) (q (q (w 0x1e744e989f1106a 0x181c002815b191e 0xcec05a8003064a 0x1d343e6405f80aa) (w 0x56e17382dd01a2 0xa4431885d142d 0x172a014c7a70de2 0xa4000826782ea)) (q (w 0x1e744e9863d092a 0x1fca014c42f01ee 0x56c0148b9d026e 0x15402f83290656) (w 0xc303833b064a 0x2652002c005016a 0xcac19388b90f0e 0x181c00288d70652)))) (q (q (q (w 0xc94344833b0006 0x1649b87e68007 0x25a442783df1209 0xa6315862d131a) (w 0x3a8a02ac01513d5 0x235202fc4190562 0x232205ac6230c5e 0x29d40adc96b0626)) (q (w 0x25da158c0b51ad2 0xc4c4c9433b8626 0x264a1d0c0030c26 0xc4c45b45118c26) (w 0x234a1d0c0030742 0xe861d0889b0c26 0x22cc33ec6131319 0x263c18988d08d63))) (q (q (w 0x5760ae8b588eaf 0x9643c3cb09125d 0x64c55f815d154a 0x38ca0aec9490ffe) (w 0x5743e6c8751c76 0xb1c16980031326 0xcec18983250d12 0xc4c71c415d8006)) (q (w 0x576001815d0166 0x23544698a5d119d 0xc192815b02ba 0x576253814882b7) (w 0xac41d0815b0ead 0x22da0adc3250006 0x29d433382b18a22 0xcee1928003016a))))) (q (q (q (q (w 0x26221d0c31312d5 0x172c43a860f1bf2 0x264c1888851030a 0xe8453a833b0cce) (w 0xb0400180b5064a 0x11fc36681248677 0x2bac04184ff013a 0x129c4ed86290ede)) (q (w 0x214438a87190166 0x37c41888d550522 0x25dc19783310326 0xc3ff8949116e) (w 0x184c45640838676 0x1b543a78914824b 0x1b3630989748743 0x20e0ad83130105))) (q (q (w 0x15dc1398df90bb9 0x19e42e5865d10ea 0x1f842f0835b1326 0xa4442889db0232) (w 0x25dc0c98df10622 0x15de1608003064a 0x1b564ba85cb10d5 0x10c643984311259)) (q (w 0xc05a83130aed 0x20e0ad80830676 0x30a418f8b0510f5 0x234c53b88cb0326) (w 0xc9404188d51192 0x20e0ad8003016a 0x38c205ac0031325 0x56e15f8b8105ce)))) (q (q (q (w 0x22dc15f85cb0f99 0x15de06082d08677 0x1d5e15f82e715aa 0x39ec33f804111b5) (w 0x26c43578ad31a1a 0x1e9c3ce87a30de2 0x35c2b184950c42 0x1d0c44b875710ea)) (q (w 0x39044288695063a 0x5d40c2818f06ba 0x35a433185c70676 0x3dc4bb8a7509d2) (w 0x25243ff8325085e 0xc4b588b7122e 0x6d426b80d68677 0xa2444b835d863a))) (q (q (w 0x3dc0ad88750f0e 0x25ac192842f06b6 0x64c27b8003116e 0xca419583270676) (w 0xcee04180b505f2 0x280c20a8d690c05 0xd744c7862d0c56 0x9f4144889704de)) (q (w 0x10bc1ad80f70f0e 0x21d44c789930c5a 0x13344bb435d8006 0x6140c980d710a2) (w 0x56c1ae84d782ea 0x280c192842f01ee 0xc9c45b862d0c56 0x3020adc00305f2)))))) (q (q (q (q (q (w 0x152416880a917be 0xb9c56a80d11312 0x30615f8b811bf2 0x30443a84d70b95) (w 0x18ac501899302b6 0x25ac45b833b0c5a 0xc192842f01ee 0x306041832705f2)) (q (w 0x8040dc83a11375 0x244c4a282bf05c6 0x56e05984950ff6 0x26ec0e481df1709) (w 0x39d436086c30da6 0x1af4439815b01a2 0x125442788950166 0x325452f8321063e))) (q (q (w 0x261c03d807109da 0x199452e8d5b0cbe 0x244c3fd898d0326 0xafc5b68975128a) (w 0x1a2457c8a77116a 0xc8473a884e82b7 0xafc5c080d103bf 0x13745048bb68677)) (q (w 0x744106435d8cbe 0xcec21843a18ab2 0x162461187150c52 0x1a2457c8a7712ea) (w 0x22c20adc15b116a 0xcee4598a5d0c1e 0x135e15f89151729 0xb9c56a80eb09f1)))) (q (q (q (w 0x1a245b68af91702 0x3c1fd4549857e 0x22346f587a687f7 0x2a523abc2bf172a) (w 0x1db44d88a0709ae 0x1d5c43544d78ed6 0x197c26e84d709fe 0x35c24a831f0c8e)) (q (w 0xd6c07b8321036a 0x29dc17c8003085e 0xcec2a4868915f2 0xc94194832702b6) (w 0x1d5e1908b9a8677 0x1a2457c8a770676 0x844ce433b864a 0x17841488b0514fa))) (q (q (w 0x3a1436b815c8043 0x188456582990f4e 0xa660598193161a 0x21e414c8a6b1339) (w 0xc8441980b30042 0x29dc45688a50326 0x862f0868915f2 0x21b43228b4f14f9)) (q (w 0x140c2aa865f0bce 0x2cc253829909ba 0x135c41780d71412 0x218c36a8321036a) (w 0xd6c07b85cb0a92 0x2be453b8003085e 0x1d5c19280210d12 0xca417c815b0676))))) (q (q (q (q (w 0x1a2457c8a77064e 0x860608083064a 0x35dc2d984cb14bd 0x28220adc665193e) (w 0x21140ad896109ae 0x13742e889690642 0x2be4332865f0cba 0x6142f1415b8d12)) (q (w 0x56c4b48321108a 0xc9406080211156 0x3322010c083064e 0x1fc2041c201001a) (w 0x307c2bb40c1899a 0x8430880b482b7 0x182c244842c816b 0xa666058201001a))) (q (q (w 0xb9c3328a5d0cbe 0xafc16e82e3131a 0x114452e8d8a8677 0x234a26bc325131a) (w 0x22d419385498626 0xfee1e583fa8aef 0x1bac207878f0bd9 0x15f41d085590d1a)) (q (w 0x132c67b864b12fe 0x13dc3448af9079a 0x24145ad80828bc7 0x1d2418f88950bc6) (w 0x13ac03c807b0d16 0x1fec4a2842f193e 0xc8442785c70cbe 0x2be460581d90cba)))) (q (q (q (w 0xd72041c8730d12 0x1a2457c8c231426 0xb8c173808286bb 0x162415f8b6d05ba) (w 0x20c05280f08107 0xcac1ae897509d6 0x197c18988d30652 0x1a2457c8589057e)) (q (w 0x15dc07b832508a2 0xb9c218408389ae 0x25d415f80d105ba 0x135c2bb80830cce) (w 0x1c5431481df064a 0x20c33389751846 0x22fa041c4d70b12 0x184404140a58bee))) (q (q (w 0x197c14c82e28107 0x8404180b483bf 0x20e19388b68043 0x24ba05ac60f1311) (w 0x1e3c7264299950a 0x232c19388ac86bb 0x132c2df8a5e8863 0xc189899689af)) (q (w 0x8445c832711ae 0x1f474245778d12 0x1b5c73a8149029e 0x16fe05981850d2e) (w 0x1204029804f181d 0x1b0c36989b1029e 0x1d5421a404f8d82 0x15a402781070b7e)))))))) (q (q (q (q (q (q (q (w 0x132c25e8899129e 0x2534325831f092a 0xcac194857705a6 0x2be418988d7030a) (w 0x265c19088530166 0x13e01086890006 0x15740e8873915dd 0x172c4c885ad1306)) (q (w 0x226456d8df910ee 0x15dc15f804f063e 0x214c0598325030a 0x1a2400189970642) (w 0x8434489950042 0x1a5c2df8106809f 0x1d5448a44818166 0xc8424a88530902))) (q (q (w 0x15dc169894d0c96 0x235c19489790326 0x265c57c804f0626 0x16fe34480210006) (w 0x260c44c855d1655 0x172c4c885ad0b6a 0x19166fc8ada8bc7 0xafc2df85e310ee)) (q (w 0xc4cb81930aee 0x840278979064a 0x1a2401089950d12 0x39d419a8876809f) (w 0x1c6c34b8b010e66 0xc943ae8bcb0f4e 0x1a244ca8003132e 0x13c2bb82bf0042)))) (q (q (q (w 0xc1908996866b 0x35a2dfc0210d12 0xc9421783130c8a 0xafc4ca8003132e) (w 0x13dc07b81b50aee 0x1a242df835b066a 0xc4cb86470042 0xe02780210d12)) (q (w 0x2652027c0d11ce9 0x8434480d78c22 0x18a473a40038006 0x2c9c4ba402181a2) (w 0x391c69543359326 0x391c14345779622 0x184c42745918b22 0xe1626683848b7f))) (q (q (w 0x178e32d85d107f6 0x145a322c00301f1 0x158448f468d87d6 0x29d45aa89688d83) (w 0x1d2630e89868e73 0x24143abc4271989 0xd5c4d2816b070a 0x1e1e64285d104f2)) (q (w 0x183c4588d6b16fd 0x29142ff47cd8c42 0x35423e9c385082a 0xf7e53a8c9f07be) (w 0x1f8648285d90e91 0x178a3f3c4730a29 0x12fc48287f18c56 0x1ff44d289cf148e))))) (q (q (q (q (w 0x10bc228870a8fe7 0x1c2e20a84cd01ee 0x2414385845104d1 0x269c4fc42698c56) (w 0x12fc2f1862b0caa 0xd4c54389a5139e 0x32fc17387c88e17 0x1c2e15f870b0f93)) (q (w 0x1ecc3968a071509 0x18ac6e4863d001e 0x273c24a84bf0bc6 0xd4c54389a5148e) (w 0x2a140ba89c0917b 0x11a430287dd0bc6 0xbc0058033136e 0x1f2245ec8bd0012))) (q (q (w 0x1fc450147c9857e 0x26940008a47097e 0xf7c1a9834d150e 0x200469b898f1ad2) (w 0x281c14c43df89d2 0x25dc0c983630e2a 0xc21780f707be 0x178c25f89ce8533)) (q (w 0x178e308896a87bf 0xa439c42998532 0x3e44ba86891a22 0x1ff43c347398006) (w 0x136c3a4478789d2 0x24141c289a504ea 0x1ce43c3862d0c56 0x1ff41ad896909d2)))) (q (q (q (w 0x2ad4688898d109e 0x3e44ba8689116a 0x225430f800311a6 0x213c45a8311063a) (w 0x29d4309858084eb 0xe143ab88a68b03 0x1f441ab89a502d6 0x321430985d10bae)) (q (w 0x1ce62c084e906b6 0x5d43a4c9dd0c75 0x229c3e983850afa 0x18ac32a86130fa2) (w 0xc2c087390c5a 0x2abc468458189d2 0x2abc459465590f6 0x1ce6001861310f2))) (q (q (w 0x4922c0c66b0b01 0x16045a947578c8a 0xc443ab831d0e72 0x184c41945818c22) (w 0xac413a85810e73 0x160633587f284eb 0x36842c08aaf1319 0x213c3fe896909d2)) (q (w 0x114460f85c88eaf 0x21cc1738cb70eae 0xc7444a82bf01ee 0xc42780f912ea) (w 0x356c54380288b93 0x24b41818175139e 0x164c24a898d1a22 0x2c4431d863d0e7a)))))) (q (q (q (q (q (w 0x274c3148e4718f6 0x1c4438987150e0a 0x1a244b484e91576 0x244c4a287fd05a6) (w 0xc07c89750ff6 0x1c41348b388053 0x327c2f082030ffa 0xc07c89750cd6)) (q (w 0x77c02d890484d3 0x10bc32e85d30ba2 0x241202dc66b193e 0x1e402d862b0182) (w 0x3dc2758269134a 0x114410187fd085e 0xc7444a85c90052 0x25d43358c9f057e))) (q (q (w 0x213c18888d301f2 0xf446b6405b8006 0x1ff464f805b0cc2 0x213c07c89750cd6) (w 0x3dc060405b8006 0x25d4228884f085e 0x8ca060c00301f2 0x182c2bd842d001a)) (q (w 0x125468741df8b46 0x11cc496851b0082 0x77c4bf842f01ee 0x195c32c80c107f6) (w 0x26942c0841b09ce 0x19ac02d8353150e 0x3e44ba87fd085e 0xa422882890006)))) (q (q (q (w 0x234c18e88950b92 0xa615f884f0622 0x17240148e5d1319 0xc427831d112a) (w 0x1c2c2a6865e8053 0x232c327866b09d2 0x219202dc3110c8a 0x29d41e8862b0f12)) (q (w 0x19ac64f87c909d2 0x13ac65d80f08183 0x2a34173865f05ba 0xafc07b80c110d2) (w 0x269c43440c18cd6 0x1c2c54384e90cb2 0x3063e4866b0182 0xa04720841105f9))) (q (q (w 0x1d3c1b183611792 0x1ee43d987050e36 0x387207cc0030f5a 0x18ec0efc57d0b32) (w 0x1fac49c890301f2 0x368403d8c010c8a 0x258443582e7196e 0x191415f805b0182)) (q (w 0x2d2a02dc7c90052 0x3e431d857d0a52 0xb9c65b8da100f6 0x1fdc4388941121e) (w 0x19543e482bf155e 0x319444840c18006 0x49c173860f196e 0x259a07cc2bf06b6))))) (q (q (q (q (w 0x16c07c8aaf0182 0xc7418880290006 0x24a202dc0290c22 0x13a445e86610ba6) (w 0x2a143078de30cd6 0x26aa060c715140e 0x2b40608941121e 0xbfc11281231582)) (q (w 0x1e0c71188c105fa 0x18f424a800102ea 0x391c63d8b11150a 0x1c144e98629140e) (w 0x2aec38887130e2a 0xb4c21780f70512 0x2b60018d370c8a 0x13a445e87590cbd))) (q (q (w 0x2b46008c030cd6 0x34dc1888645057e 0x2a1449140ad8006 0x222c55d8715140e) (w 0x1844001831d015a 0xbf202dc02900b6 0x414d80ad84ae 0x396c41a863d092a)) (q (w 0x5f40c785910aee 0x274c1b1836102ea 0x1e9c3ce87050e36 0x1f0c41f8a950f36) (w 0x3dc014805b1072 0x3542000c003085e 0x273c1c283df097e 0x20044d284e90cd6)))) (q (q (q (w 0x3a144f689a28053 0xbf417f89890446 0x1c5438286290c1e 0x252416983630e22) (w 0x2a6401489770326 0x25ac6d0806f00f6 0x24ba014c801196e 0x281c310805b8ac2)) (q (w 0x263c14883610e2a 0x11440ad40298052 0x235418e88970052 0xc42889930622) (w 0xafc1698e3b01ee 0xa6413a800110ea 0xafc00088511326 0x18ac59c400184ea))) (q (q (w 0xa63fe8905150e 0x2102060cae51079 0x1ce207cccf7140a 0x192a091c0010642) (w 0x399a093c8e118c2 0x304093415b8996 0x1a24333832115f2 0x192a060c5e11362)) (q (w 0x2124678857d02b6 0x28cc2748beb01f2 0x199c27b8af9108a 0xb9c16840f98bc2) (w 0x359c6a64127857e 0x56e2f0866711c2 0x1040ad8e250971 0x3e4093882f0ace))))))) (q (q (q (q (q (q (w 0x1e7451d87a70de2 0xc8454a87a50d66 0x304054883d0d12 0x41908a950f3a) (w 0x3044cc884c8183 0x2a543d3871b0246 0x213c00083210006 0x2cfa060c0010642)) (q (w 0xd5a07cc74106f6 0x301c310412382ca 0x6190800082b7 0x45cd8e15109d) (w 0xfe2000c0030182 0x13b41a540c187c6 0x17dc0604269884e 0x13a44d68d950a2e))) (q (q (w 0x9e41ab40c194ee 0x13a406081651b2a 0xd5427840c194ee 0x17e4522868c84eb) (w 0x10542e98d090cc2 0xc0e30f89688533 0xd2e30989d9116d 0x297a1c2c5b31ca9)) (q (w 0x27644c940c18182 0xd2c1e8c1850006 0x1f821a5c1850006 0xc4c06084cb097a) (w 0x13a46ca835b116a 0x1a24000834b15f2 0x184c50387cc8183 0xc06083630e2a)))) (q (q (q (w 0x41a58af9030a 0xc0c45a40c18d12 0x3060608b550697 0xf7e25980b31365) (w 0x124c1cf8cd1025d 0x10462138d6b09d2 0x1ee438280ad0901 0x27842be863f0f5a)) (q (w 0x61400183df06be 0x1144259894505a6 0xd34000899311a6 0x3046ad841b14ea) (w 0x114c4c940ad8ffa 0x24143fe82990002 0x2b42748beb0c5a 0x24d41a68d96815b))) (q (q (w 0x26340568d8a87bf 0x106c68185fe88a7 0x114c2e9865d150e 0xd7c13e87fd0182) (w 0x263421a87550e36 0x6144c984b30166 0x1a52229c0030002 0x15c35082fd04ae)) (q (w 0x29c4469824707b6 0x20400a84530c5e 0x1b5c1af8107029e 0x364382871b0d2e) (w 0x10d43a6874b0eaa 0x264c25980ad12d2 0x405981850006 0x2064c689450ff6))))) (q (q (q (q (w 0x395c056c4bd0821 0x13a453b8beb06aa 0x196a12bc38507be 0x12f42738a5f014a) (w 0x29612b842f01ee 0x9f412bc9b306bd 0x106c24a85ff07b7 0x395c014864b0ba2)) (q (w 0x2cc0c28003192a 0x3043448af9070a 0x20457c80a50002 0x409b8689131a) (w 0xc4ec40298182 0x29605a8081830a 0x40408d6b0169 0xf7e5438b38816b))) (q (q (w 0x2044c780b50bc5 0x29205ac0010052 0x280c40084e90532 0x178c040862d0c56) (w 0xa4040898f016a 0xd5405640a58002 0x375a056ca77069a 0x3c008860905b2)) (q (w 0x29dc5f580ad07f6 0x192a056c38509d2 0xf2c2d28a410a0e 0xf2a05ac38509ce) (w 0x2d45f587e7097a 0xd6c1ef80730362 0xfea05ac0ad070a 0x139c45f43df857e)))) (q (q (q (w 0x106c52083df097a 0xe1421780f7016a 0x2943448af9015a 0x2b600081370182) (w 0x21c40fa82e7042d 0x2914046892b0456 0x105c4be85171126 0xc67b84cb09ae)) (q (w 0x29dc3fc8a8709d2 0x2c2a05ac68915f2 0x124c09783df8596 0x2d410384bd084e) (w 0xd541a686530bb2 0x4dc2748a770cb6 0x1a2457c8001030a 0x104615f8cb4816b))) (q (q (w 0x236522808d0439 0x29405680b514d1 0x32d2014c0c10052 0xafc3148989009e) (w 0xd8c43a87150c1e 0xc1e88d370102 0xa4412b404f830a 0x192c24a831f112a)) (q (w 0x196c1a985dd0ae2 0x61400184e914ee 0x13c57c85e10166 0x1a2400080c10052) (w 0x1efc43940a59b16 0x18a473a80d10822 0x2942c4835f0e2a 0x6140608029009e)))))) (q (q (q (q (q (w 0x51a027c0030002 0x18403e80dd013a 0x1c9435c869f008a 0x15842aa838f0e3e) (w 0x39d40838621002e 0x18a4503843707aa 0x1c5430886d31362 0x13c69b83630e26)) (q (w 0xc06082d30052 0xa600080b3030a 0xc19a871317a5 0xd5a027c9750166) (w 0x197c18381b70256 0x109c27685d70926 0x18652f8c951b76 0x1f60c2800306c5))) (q (q (w 0x261c052c61d1169 0x24b45838872815b 0x25fc26a8b611532 0x174c64180971b76) (w 0x10bc1ad8061015a 0x2be44ba87fd026e 0xa4027834b0d12 0x72c0df40618002)) (q (w 0xe3c022822903ce 0x1a7434087210d5a 0x1d943b187670e46 0x54069847f0736) (w 0x2bf427f8065080a 0x53c21c8e75020e 0x26c4314876f02ba 0x1c4c38a87190da6)))) (q (q (q (w 0x26341b383630e22 0x22d41a5845100c2 0x2cc0c280030d12 0x129c48989450ff6) (w 0x56000802912ea 0x197c18383df036d 0x325421384ed0926 0x165c44a404594be)) (q (w 0x2d8432c831f0d7a 0x4dc21784ed09aa 0xa4027898d002a 0x2882030c27d0002) (w 0xa04123823f0ade 0x1b8408f831f112a 0x2b1c369815d029e 0x26401a81070d86))) (q (q (w 0x6141e683e107da 0x244c4a287fb0166 0x2b613e807b094e 0x2c2a05ac47708c5) (w 0x241421380b505b2 0x3dc0da842f015a 0x1ff46ad897506b6 0x171c5f58137008a)) (q (w 0x197c1a688d30cb6 0x4014804f15f2 0x11403080150d12 0x13c57c8015131a) (w 0x1a2400081370052 0x15c2058548808b 0x6c06e86bb0d46 0x39d40ac809d07ae))))) (q (q (q (q (w 0x18a40ae814f0872 0x1c5438286d31362 0x1141af87110e26 0xc2288d5b00f6) (w 0x25143fe80b3030a 0x13c57c8975094e 0xb4c34480010052 0x15200dc98d002a)) (q (w 0x41c0a78cf101b2 0x1a5c36b89b91cea 0xa0414787550ea2 0x25fc44a84350512) (w 0x297c615857d0b6a 0x251405981850d12 0xa40278975094e 0x5c419d40458002))) (q (q (w 0x10bc24184f106aa 0xafc242860a80ab 0x171c46980ad120a 0x197c32d834d150e) (w 0x3dc0da805517d6 0x25d43fe835b026e 0x4014804f15f2 0x25a402280150d12)) (q (w 0x95c4c689870036 0x129c05981850006 0x56000802912ea 0x1d3c3b68c7f09f9) (w 0x24b41f2897f19ba 0xf6c2e984a7085e 0x542e9865b09ba 0x2cc0c28003131a)))) (q (q (q (w 0x13c57c8975094e 0x5634480010052 0x1dbc00dcafd1259 0x129c00a83630e32) (w 0xa40c2800312ea 0x2fa44bb40158002 0x11604081850006 0x25c2027c07d0001)) (q (w 0x40278b990c1e 0x545cc812480ab 0x15e0148001009e 0xafc65a8e3d10d5) (w 0x39d4068805700aa 0x13c38a8b990c52 0x560008029002a 0xcd2014ccb70579))) (q (q (w 0x264a027c6650cd6 0xd8c38986671952 0x6a02ac003030a 0x263402a8975094e) (w 0x1c4c38c804f0ede 0x2cc0c2800306c6 0x22b200dc0150002 0x24ba027c8b70cce)) (q (w 0x32d436a40558cce 0x1144b88745057e 0x3441d2804f00aa 0x10dc73a81070c42) (w 0x2e644d88629140e 0x183c30987130e2a 0x5400d808106c6 0x405981850006))))))))) (q (q (q (q (q (q (q (q (w 0x26c405989ee8003 0x6e50a8362802b 0x1902022c58b11f5 0x78c530404f93aa) (w 0x265202ac8db0426 0x2bdc02bc6890002 0x1b62030c0010d12 0x25b467d8cb501d6)) (q (w 0xafc188861115b6 0x18dc402835b00c2 0x1a2402b808110a6 0xc7444c407d8002) (w 0x2a143d3871b1576 0x21dc04088531262 0x1a24001805700fa 0x2b94498407d8002))) (q (q (w 0x2cc1b187131362 0xc1908853030a 0x1a24000807d132e 0x1c540108cb48103) (w 0x214c0c2836315b6 0xc03082bf0642 0x403e899700ae 0x37544c140218d12)) (q (w 0x10bc33883850102 0x21dc69b899115f2 0x1f44cb80030042 0x186000868900ae) (w 0x25e40c98e1f06c5 0x21dc02b800300c2 0x634480010042 0x1afa001cd150a5d)))) (q (q (q (w 0x184c43c402180ca 0x1863098ca680af 0x25a4671846b1469 0x1f64ad80d101b6) (w 0x25a4671846b0891 0x25d426480cd0c3e 0x206000895b116a 0x18b429487df1209)) (q (w 0x11ac4ef409d8c0a 0x274c3888240815b 0x2d638187010d6a 0x18740ec84db130d) (w 0x2ad44c680b505aa 0x234c193800100fa 0x25d44c988950622 0x1bfc30540b5916a))) (q (q (w 0x334675809d0183 0x274650898c813b 0x338c38989d312b6 0x64c1b1861f0002) (w 0x29544bf409d864e 0xd8c38989d3013a 0x64c18888d3064e 0x2d444a88b51326)) (q (w 0x2d63118d5e813b 0x256a04ec3210139 0x21cc04e80011722 0x25742cc8954813b) (w 0x16bc6ae860a81a7 0xc0a06cc2c30a52 0x256c298839f015a 0xe7206ec001116a))))) (q (q (q (q (w 0x261a095cb3f1ad6 0x36044ba812b01ba 0x44ad898d19d6 0x14ac0968d7481bb) (w 0x198c5a285f50616 0x33ac6c087fd01b2 0x13fc26e8cf90582 0x2f4c192832711a6)) (q (w 0x1ee43db871b0ede 0x263406e84ad0c82 0x61445a800112b6 0x3761488aa881b3) (w 0x26a444a818501b2 0x36604e884f1326 0x25a4671846b1915 0xa64482412b92b6))) (q (q (w 0x1ff42748dbb17d6 0x261c6d381478ba6 0x19344ba8d110c3a 0x4120acc98d116a) (w 0x147c0e683a31542 0x1514670802318ae 0x61447d8281051e 0x1ecc3bc87b90d2e)) (q (w 0x24b42cc84ad0c82 0x56442789451226 0x22544c980d912fe 0x316a0aec8b5013a) (w 0x261c2e9866309ba 0xc9c469862f02ba 0x1c6c3b78bd3064a 0x12b432087b90f6e)))) (q (q (q (w 0x213c45a898d02b2 0x25fc44a8599013a 0x3720acc99301b2 0x25fc0ac8599030a) (w 0x2254427899301b2 0xb0430540d9813a 0x35520acc62f01bb 0x302027c593009e)) (q (w 0x188c000895b0842 0x30606c88b50606 0x3662108d630645 0x11440958147073d) (w 0x256c1ad80d88257 0x2540d840d98002 0x57621089c6828f 0x44ad80d90c46))) (q (q (w 0x149a06cc09d0182 0x282c6b141b59aea 0x307c191862f1ba2 0x3dc3fe82bf05ce) (w 0x256c43980c106b6 0x27606c809d0002 0xb9c60f8dd105a1 0x188c3fe80f7057e)) (q (w 0x36404e800112b6 0x34ba04ec0c110e6 0x56446940c1864e 0x4ac4ba8ead0182) (w 0x3664ad8421116a 0x13a467c89a90e91 0x6de1938e2c8257 0x2bf43b9871b17a6)))))) (q (q (q (q (q (w 0x25d449684ad030a 0x4ae75681850256 0x6fe2748cf90e91 0x6fc4ba80c11c59) (w 0x4ac68b8ead030a 0x22d400080d9131a 0x36dc6ce40d99326 0x862095c62d0c56)) (q (w 0x2720dfcc991ce6 0x213a06cc34b01b2 0xc7c06c40818102 0x2ae407e40d9813a) (w 0x3441928c4f006a 0x7b45288ad5199e 0x2a406281850ee2 0xb9c18e82d1109e))) (q (q (w 0x78e000895b057e 0x2720f3c46b16f9 0x36606c887303c6 0x6de45a81b70139) (w 0x317c49680390459 0xbf408e81bd04ba 0xb5448987fb05fe 0x3f409e863c8073)) (q (w 0x374469803905fe 0xc0c45a823b0842 0x13dc03e8d110102 0x1c1438088b50c9a) (w 0x18a438989d30e22 0x44ad83630e2a 0xc7459b884e8073 0x1c4c4e9803912ea)))) (q (q (q (w 0x2740db899306c6 0x304688403981b2 0x4ac427897f0d1e 0xd8c389831d13a6) (w 0xe431788d3064e 0x27432688b51d5e 0x264c06c800112b6 0xc7c439809d03c6)) (q (w 0x162c4aa4039813a 0x2061658b7280fb 0x2fea04ec4bf02fd 0x364206cc0390002) (w 0x2744e740dd8c5e 0x37419181a7148e 0x32dc2748da117d6 0x254204ec2bf05ce))) (q (q (w 0x27400080dd8c22 0x271204ec00106b6 0x183c3dd412b8afa 0x1c6c3a9813d864a) (w 0x6de15f80010f72 0x32bc2c983251561 0x13a404e89590aea 0xafc65b888906b6)) (q (w 0x276000895d05ce 0x18ec2c9812b12b1 0x368404e8953036e 0xafc17387c9196e) (w 0xe4000895d1112 0x2f240f0409d81b2 0x404e80dc81b3 0x184c01c409d8072))))) (q (q (q (q (w 0x1c6c09e836081bb 0x32bc31d82bf0f72 0x22244ac859306b6 0x22a433580010072) (w 0x34a095c00101ba 0x6dc31d857d0a52 0x254c01c800112ba 0x27406e88a90256)) (q (w 0x276000888912ba 0x79c2898163028d 0x11ac274842108c6 0x5bc13c807881a7) (w 0x18ac53a865b135a 0x286c0ac80d319ce 0x13a4210846308ca 0x4ae1ad80f708d6))) (q (q (w 0x4f6197828106c1 0x2d520a3c3111065 0x4ae01c809d0256 0x2a940b089e9028d) (w 0x22943e7864d05f2 0x51c06c889a828f 0x1e743d289d30ede 0x64c45287cf113e)) (q (w 0x3666118281051e 0x174c5ad8dbb1a15 0x308c13e860f1162 0x11542244147864a) (w 0x12542e98b3f019a 0x2cdc31e88b11066 0x51c38989d30c1e 0x3a020a3c3250842)))) (q (q (q (w 0x36ec74841598522 0x174c45780cd089a 0x22c42cc8833092a 0x183c31d8b370c7a) (w 0x51c3a9871313a6 0x51e0ac88b30842 0x1e9c38d80d90ea5 0x22b40a38b5481b3)) (q (w 0x4ac04e80dd10f2 0x4ae01c8bef0072 0x33ac6c08ca70c15 0x364310855b115e) (w 0x3661ad8679115a 0x20cc14885611285 0x19ac2358a1b1166 0x2d5421088a301b2))) (q (q (w 0x27401c80dd10f2 0x194430540d98256 0x4ae21082a481bb 0x355a0a3c39f0159) (w 0xb9416d41b782ae 0xba423a41e1857e 0x124a0f1c2bf05a2 0xafc6a941e78c5a)) (q (w 0x1cc0748378843b 0x8b64e086208453 0x872120cc251055 0x251a10ec4d10986) (w 0x125409b8d871b9a 0x2cfc2f24299857e 0x445c9837b0aaa 0xa966c3800f07f6))))))) (q (q (q (q (q (q (w 0x37245c985430e81 0x874152860b0c56 0xafc26184d10532 0x361c6c083fa843b) (w 0x134426182bf043a 0xafc6c38904843b 0x87626884c3043a 0x75c4c68a9712fd)) (q (w 0xba44398829009e 0x22544c982d105ce 0x130c1fd88ef12ea 0x874302843b057e) (w 0x134c26484d1063a 0xa660668319092a 0x25dc44b824110e9 0x1e7438d89d30c7a))) (q (q (w 0x157443442418f4e 0x904310861112c6 0x9d432d42a597ce 0x168c2b886790cba) (w 0xb9c17482a50a5e 0x10ec1fd82991d0e 0xc7410e86050842 0x134c26484c309a2)) (q (w 0x87618c82bf092a 0x222c43481d7103d 0x18444b0896312d6 0x12645e381da84eb) (w 0x21ec5e48c090952 0x76e405888d112e 0xa664118c2512dd 0xa966498c7b111d)))) (q (q (q (w 0xc6418e827517cd 0x223213ac2e905ce 0xa6216cc80b1846 0x1bc410682d903a2) (w 0x1b7431087a70e36 0x21ac2cc8aaa8533 0x21b442a880910ea 0x1bb471542998532)) (q (w 0x23740e8855d0c42 0x21f4474885b1022 0xa2418a42998532 0x64c2ae822c85b3) (w 0x202c446888f10aa 0x64c2ad822c862b 0x21b4404886110d6 0x1b741448d34845b))) (q (q (w 0x206a116c315045a 0x23a442d83158aba 0x2cba19ac8f110fa 0x218419dc5990ab6) (w 0x76a1b3c86d10ea 0x90438d89d3054a 0x157431087a70f3a 0x76e44b888f10aa)) (q (w 0x5d41718acf02a1 0xa2414c8a5703b2 0x76c11683250dba 0xcd40ed8367066a) (w 0xc4418e83950782 0x9d4210844d07d2 0x87418c82bf019a 0x258a0edc2e905ce))))) (q (q (q (q (w 0x18ec2cc822d8c22 0x1b74310879d13a6 0x178c09582e715fe 0x222a120c1db0256) (w 0x76c09582410c22 0x109427c41db863a 0x78a120c2bf0c0a 0x28a40f380eb09ce)) (q (w 0x361c1bc8d750252 0x334120844d0892 0x4a075c21d057e 0x183c2c98741167e) (w 0x2aec38989d30c76 0x2db43ec872f064a 0x2401988010f92 0x76c18e82bf01d6))) (q (q (w 0x369430541e38632 0x8da0f3c44d1b0e 0x71c6c9854104e6 0x10846c581fb073a) (w 0xc440f181e783ce 0xafc06681db063a 0x306c37441db843a 0x1664496804110be)) (q (w 0x25fc18e88950512 0x264c41482e710e6 0xc6419081db11de 0x79c07541e385d2) (w 0x3340f1831d0622 0x76c3fe821d057e 0x33415f82d10642 0x21f40e8885a81d7)))) (q (q (q (w 0x166429041db91d2 0x23c452a887c83c7 0x2ac08341e791d2 0x82458b8021043b) (w 0x37e428188550112 0x1edc15f86970ede 0x2cdc44888790f72 0x1884308860f0c26)) (q (w 0x380461184ad0326 0x12b4192879f110a 0x867008c2304b2 0x11fc180823f0295) (w 0x1ab455287670736 0x1c1434b86d70f06 0x1eb43dc83f502c2 0x18443098b3717e2))) (q (q (w 0x18340c98021051e 0x38046118259095a 0x1d9c3a183b28043 0xa6c3568695150a) (w 0x1e0c28180890bce 0xfd40b086970ede 0x2cdc5f887b90f6e 0x18340c986210c22)) (q (w 0x38046118259095a 0x12b43cf80210476 0x8260f68c4e8043 0x2b9211fc28d0741) (w 0xf242e242419496 0x1de451742738782 0xc14138823284eb 0xa962738d948533)))))) (q (q (q (q (q (w 0x38a2180c18d06d1 0x30f464f43058b32 0x39c441342a5854a 0x182c1618caa866b) (w 0x1c8c3a343678842 0xe3e2c98640870b 0x3aa21d0c4211981 0x1f9446e43a58c62)) (q (w 0xf3658388dc8767 0x39821e8c61d1139 0x19ac5f543d58aa6 0xe44ca43db89d2) (w 0x9441eb85248073 0xdf422343d78b36 0xf2c008800f06f2 0x4240508bf28797))) (q (q (w 0x28841438e768143 0x42662f84a11a72 0x1b22143c43d1415 0x206c4ae43df8b32) (w 0xf7c6f643ed8636 0x1016256838e87bf 0x4d2205c3450c2d 0x73c4d54135891a)) (q (w 0x156c47744118392 0x23cc075889c884f 0x85221bc60d0c26 0x64401d85030112) (w 0x10ee2528dcc8323 0x159c478843711c6 0x36bc458443791ba 0x18343098d1d1b16)))) (q (q (q (w 0x212c0958d8a887b 0x10f433580d28257 0x4dc3068d1d1b16 0x34e1ad89850256) (w 0x37743898a3b03c5 0x339a095c55d03a2 0x34746c584e907b6 0x34e4c280d30c1a)) (q (w 0x1a3c0698b3712e1 0x27c44ab40d392f6 0x157404f40d381a6 0x1f0204fc0d312f6) (w 0xc1be40d39476 0x27cc31d41e3884a 0x441243db85fe 0x10f606680c712ae))) (q (q (w 0xb240f689e314d9 0xa5c586445385de 0x19e4190884b0ac6 0x21bc4758985130e) (w 0x377450c445592e2 0x212c389818d013e 0x1294168843d0b9a 0x21bc22a86651312)) (q (w 0xba44c384f7057e 0x10f64758001104a 0x19e415b82e9043d 0x29b402384f70c6e) (w 0x23ac0008825057e 0x311449442b7887a 0x1d0456a832508ab 0x212c4c28cad1c2e))))) (q (q (q (q (w 0x262418f83210cca 0x2094174843d056e 0x2b0a15bc8eb0002 0x32c6e8882503da) (w 0xb9c15f87f50152 0x261465682d1087b 0xafc18f86650c46 0x255c075884b031a)) (q (w 0x119617388eb056e 0x2094010c0211a5d 0x11944c482d10196 0x23ac4c382bf05ce) (w 0xadc4ab80eb1096 0x1994010898888cb 0x11de41285cb130a 0x63415f82d10196))) (q (q (w 0x11fe4c380eb1096 0x63423f82e908ed 0x21bc4c380eb1096 0x23ac15b895708ca) (w 0x32c5b38956856f 0xba415f82d10152 0x82448c4465895a 0xba470b874115aa)) (q (w 0xafc536804700de 0x392c23289888413 0x3ac425446585d2 0x209400089570042) (w 0x23ac4c3898908ca 0xa245a68b0c88cb 0x261c437831f1122 0x44ab80eb1096)))) (q (q (q (w 0xa1c6c38d7288ef 0x262c3258cf5099e 0x27ec6b9428782da 0xafc14385b30b4a) (w 0x11dc000895705ce 0xa1e4c5816d104a 0x2614148843d024d 0x11dc18f8891050e)) (q (w 0x2094000819312ae 0x24a2143c16d1316 0x21bc18f88911646 0x11544c2443d930e) (w 0x114c1928a2d04fa 0xba43a08ad503da 0x29b402383211096 0x255c21e8e17057e))) (q (q (w 0xc84425818d139a 0xadc232828705d2 0x261c30688eb1316 0x108c21f81e2850f) (w 0xade1738cd283c7 0x35d221ec0bd1385 0x1156224844b0976 0x1152232ca851251)) (q (w 0x119443744559b0e 0x327c6b94465930e 0x19ac6b781e31b0e 0xd8c4c28891064a) (w 0x20940c287331bba 0x25c415f87f50196 0x346c075884b050e 0x1e9c38d88eb10de)))))))) (q (q (q (q (q (w 0x2d8422641e388ca 0x35d46b9820104ee 0x298464f82e30372 0xa0c192866b01a2) (w 0xd8c4c2810504fa 0x1ccc5e0804114ae 0x24a45a68965030a 0x1154238846b104a)) (q (w 0x3a5c49e890b1b0e 0x17446ba445590de 0x19ac2d8865d0a5e 0xd8c4c28891064a) (w 0x20940c287331bba 0x181421182d105d2 0x1c6c34b81e308aa 0xafc43784650f4e))) (q (q (w 0x212c4c3828712e2 0x78e4758d1b01d6 0x51c10489b51d3d 0x25c40f182e7024e) (w 0x51e68d80eb050e 0x192c2d482a51ae5 0x199c3118cf7016a 0xa1c4b88147098e)) (q (w 0x188c4fd41479a36 0x32c238844e83c7 0x16cc4c283b5104a 0x35ca104c4c707ce) (w 0xba470541e383c6 0x261430583b5104a 0x224410481e30b4a 0x192c494831f0ab6)))) (q (q (q (w 0xafc26386670c46 0x212c143897111d6 0x51c4bd8d1b01d6 0x31466a41e3930e) (w 0x21bc17382d10196 0x51c0f18989013e 0x261c15f80eb1096 0x362a04fcd1b11d6)) (q (w 0x346c14389711b5e 0x27c4ab8001104a 0xc6c4c4409f91d6 0x27c2058ada828f) (w 0xb943c241e3930e 0x2b466d89708413 0x27dc26e860d1316 0x212c0f18825073e))) (q (q (w 0x27c18d89890632 0x2a40934287930e 0x261c5a683a701fe 0x140c06886211252) (w 0x1a5c503876f08d2 0x1ee43d987b709ba 0xe7c2108b371422 0x261c0f18825030e)) (q (w 0x27c18c884b095a 0x51c143846b12e2 0xc6406740ff813e 0x78c07f809f001a) (w 0x78c29f8824828f 0xc6c4c480ff12ae 0xb4404f814702a6 0x362c04f82e5057e))))) (w 0x13f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,1031444174590025891),(2,529870376669163829950157144080),(3,14942159955973048942596),(7,128657491853459),(8,128657491853475),(9,131952268165232),(10,1878069769794723865),(12,6085386449600359341903236829511696),(13,3579091739246523301920),(16,4612231007312975994905),(17,31435797881070761627820037),(20,5172608718185261508216426046234790),(21,179227241136199),(22,869295345141883032),(28,567519528108752921),(33,9740205143287027277828),(34,37783101282031964330000416),(36,14228750533),(37,11275534473),(39,37783101264017565820493849),(42,27038940069582819687243708848268124998504821096452),(43,100067101843500),(45,1134975283939385449),(47,1153054009516728465),(48,1466489),(50,1585320401322631191),(53,14942214005766452543494),(60,95668115996806),(62,8412670129459619012692),(63,237708063293524588113074257929),(64,968378385838825619),(65,9297978736455878959163),(66,100065759666200),(69,1062181872851422762905601449992),(70,57732997049617275503648902),(73,8523808833),(75,77380587633869978181869792),(78,631425590184373861138412404761),(79,15436537958),(80,100066363891861),(81,117658147291287),(82,12214796391),(86,1148541614467752134),(90,1148557009375502556),(95,990910679572750483),(96,4612122903329330618397),(105,15385147564608570368041),(107,17046683735),(108,5172638425723447023369142636183577),(110,1157565308007497906),(112,999917878961709203),(116,7748456757111532191891),(117,140202028228765),(118,968374536876777616),(119,819742003801809042),(120,963857191877664914),(121,963870386419859607),(122,963870386419851410),(124,1148550407003455590),(132,517282369375238859581071599976497635631110),(133,8523251546599267180693),(138,65288783485265699161686164),(145,7084410014100092207265),(146,123157517115488),(147,12282306708),(149,37783396429922298933616672),(150,986391133604241542),(154,122608030015634),(158,1441187618577834029),(159,564532698138107373520033136656),(170,68725181227028),(172,4612194978515957162009),(173,1693485412561920112),(174,137453383622839),(179,1004400035360940166),(182,140754468954238),(191,1053962173800874068),(197,386269332112014665571836854288),(200,7140141072424295327036539052171281),(203,1139533865254944864),(204,10920972448372451778596),(206,869290396399902854),(209,55616823408919120069165201),(218,8892384611749521432781),(219,1261042532360593416),(221,17046642767),(223,6789181034780524003462),(225,137453047701667),(233,13134550210373489074181),(235,37782658542144952042070041),(237,8412580083309285474341),(238,1582191373794258791636246970105860),(239,1008875043323379757),(240,106115624263846),(243,14020660528482568470592),(244,10847144907794861588519),(245,10847144912193109418018),(255,100067035119783),(256,1035923583082487970),(259,1080992568060772464),(260,12953510036),(269,101166412513432),(270,10330320812410021240840),(276,63475874371180876157657236),(277,250085953230210760012963512345),(278,125358687854692),(280,1058443780578132131),(282,131403183644839),(287,10920981453922304860198),(288,1607840598013321236),(290,37220919453081069725216976630066692112),(293,117108861214840),(299,27808430090397065503047700),(301,89070979162196),(307,725146068043964457),(308,631424986016823653483358371992),(311,1085497816955330684),(313,1135037413527871660),(314,1896077572308312105),(317,71939609518613187676946601),(332,105014904578210),(333,2271823009066154195719340926566406),(334,122105640140007374858846224),(337,69822587350213336656715910),(344,16912924796),(347,100616656674968),(350,72542633555360055442088102),(364,1080956273908129837),(374,7121298996998347890838),(384,1441205211434975261),(385,14362279991),(386,4612140932572992053293),(394,563016480653156393),(410,1080947481573662744),(411,123315045777652445849600045),(413,563016480653385773),(416,869299743725060230),(421,14362787960),(430,126941380519149862096740397),(435,9224362947534483267718),(444,108312768168070),(445,13355991186),(446,116009349562502),(450,2761029),(454,11953868503918762827780),(455,1711436585461579821),(457,1076457628526428294),(458,15302492357),(461,12913288357382577635358),(462,1753287),(463,1884359),(464,534855084593068141946407288933),(466,1130529414847176891),(473,7084112729789736591424),(474,36574175475913289288097817),(477,139649520443436),(478,2271899778577775274351287710793772),(479,112710814679174),(482,120407396073606),(483,129203489095814),(485,8634067138275356352716),(486,475399504041582486403028328473),(488,105565330923584),(490,89464311009550906924777497),(491,881503981245039526144649830436),(493,563009331210444826),(494,128452353245149422426816524),(495,4612149944720518651945),(498,9445872513900143747284),(500,15302434957),(502,64080189351217690367598633),(503,1067479020398903340),(508,131955422757008),(509,1126028564334477490),(510,1148548761762881719),(511,9408924975958851068087),(514,14020088508101597437981),(516,12986944727637813633041),(517,1148536115432972441),(518,34155881083312061513179161),(519,12396644407632368042000),(520,17614096554156082120578501895277133830),(521,12396716473473078755344),(526,123159329734800),(527,13503584176538450182190),(531,864748859594186816),(533,16779010195),(534,981902380739747986),(536,8264979114614571147327),(539,76169410892577610935042089),(541,563016480854909013),(542,12282175635),(545,1031443625975152818),(553,9408663733092046102681),(563,8191327264457341788313),(574,1153061708313116735),(581,122610245058738),(587,89464348029139843910148101),(590,1414164371814473757),(592,208915598630941),(593,28253823080),(600,1531279404348055581),(603,1950094376940314649),(604,16978903068),(620,9298154428528259072029),(621,140203907670182),(623,2150175607069896720337866078683142),(626,8523359633541422145688),(632,1008928926708973726),(633,1144037465621479582),(634,1144036915530088606),(636,1125997774250328198),(648,16912449591),(654,6004321182859828938082193601011720),(671,68725181227033),(675,13134568225872583958569),(679,125352446599271),(690,111225344864155832655814697),(693,7896035226496384942232),(700,1130532711032996003),(714,563003285439750169),(719,206725232664617),(720,125356540371044),(733,21542936680),(735,10469433372),(741,544997681681211424),(750,1080995317913796782),(751,1144045712696983726),(753,138552827412601),(759,123159664599136),(779,118210252169369),(788,3449113),(793,120410617634994),(794,66498742336044959153856545),(801,16980598910),(820,9335119974268373172288),(826,4464580493529634439193),(829,207996898847158477818741964804),(830,16107044919),(831,14499438098204019703812),(832,14647012050793696116740),(833,11745296521),(834,14794766178158820032578),(835,14610172612439680614406),(836,1040449),(837,15089787958356128956422),(839,208915598811237),(840,3481897),(841,3514709),(842,14351918195407746891782),(843,3547417),(849,3219725),(850,17046634561),(851,129661279064764051601522700),(852,14462598659850004201478),(853,3088713),(855,3481969),(856,16107618416),(857,3514697),(859,3252501),(863,212949262803023434589264822288),(864,66528037642319),(866,14056563113100126093320),(867,1337586683192983560),(869,16979066908),(870,15033172023),(871,139648446701596),(872,13134568224771998818345),(873,3416349),(874,8264898011888127320096),(875,3547421),(876,76776087542309500306473094),(877,1715922041267847188),(878,125352446599209),(879,3449161),(880,85837127659277656353087508),(881,3252519),(883,3006759),(885,3449129),(888,3547433),(889,3186987),(890,3219755),(892,3416365),(893,3547437),(894,563016481123401820),(895,1466488),(896,3383607),(898,3383611),(899,92367097831529),(903,10872832079),(909,3547457),(910,1657386792259280944),(912,14499618272979467206722),(913,3252549),(915,3252551),(916,208922041360492),(918,10872832072),(919,94568872820780),(920,92369849565224),(921,11806425149668885504025),(922,139648849559678),(923,14610298737421724516418),(924,100066028101660),(925,125355198398564),(927,89070912028700),(932,563009331411796000),(935,3449173),(941,117658617004118),(942,1157564200911765600),(943,31435465893739874790965256),(944,105563989098560),(948,100066430959670),(951,3514721),(952,10872832120),(955,1878060425221546020),(956,3449189),(957,1715930838636208196),(960,89070643593240),(965,65977476358213),(968,138549337931900),(969,123156175143008),(970,2292179711696774761222180664901661),(972,1139532766214004890),(976,116559105376340),(980,4464440851152175808532),(981,1053962173263904832),(983,3121505),(984,8117526748223207784582),(990,139652204798036),(994,1130522268021661844),(996,12282028072),(1002,837765198806908986),(1005,139649185103993),(1007,1067470223769706644),(1009,562996687229132825),(1014,1148547663124029610),(1015,11584821015408973963287),(1031,4612194985665668907088),(1034,1130524467246309524),(1037,563007134804320297),(1053,89070643503128),(1056,1053962173263609884),(1071,89464237222574612355031048),(1074,1053962173263708200),(1087,12214804552),(1088,1876180),(1091,89464347776934416151093256),(1104,111225344823623436009480237),(1107,1053962173263822902),(1122,140204578537530),(1123,4612194985665668907056),(1147,89464347821972611783745544),(1148,111225344855152482161369129),(1150,12953026680),(1152,13134568226422339772457),(1154,128657491853432),(1155,193520556802127),(1156,117659959230488),(1158,99136086609449551411879961),(1160,116559843393620),(1166,139104396026052),(1183,207266331238485),(1189,96720412005798554229776409),(1191,1144042962843959422),(1229,11806425149670093676589),(1231,1080990369707925609),(1232,1531279404817883209),(1236,1876077),(1237,2150158270771006118228631549427716),(1238,864796144299327633),(1239,9297983260952133558396),(1240,3416405),(1242,7896035226495780937880),(1244,3481957),(1245,25942680003081725013854013281011702741382419578886),(1246,31434469602905265302405128),(1247,3088705),(1249,12282175636),(1251,16778936503),(1252,828759099802067089),(1253,117109935120537),(1254,14295687321),(1256,101167016419481),(1257,3416445),(1259,21542969436),(1266,8892159398779313922193),(1267,16175112365),(1268,12987070831177568092189),(1272,208915598581789),(1274,279796514172965306069961351188),(1275,999917878962200774),(1277,137453652058290),(1278,309519165960714329613159235613),(1279,127006882062505),(1280,9445818464105129156753),(1281,1135035763589218428),(1283,3449209),(1285,14161477780),(1286,202868284817500),(1287,3579091739247865626692),(1288,563003286044246048),(1294,15772459181),(1295,702617072911818780),(1296,2150158270771006118235229424582662),(1297,101715094208552),(1298,101715093749800),(1299,89464347903035205851840537),(1301,954858789118541908),(1304,9334737101772949200920),(1307,4464621025928092917792),(1308,990912329042010260),(1309,3416421),(1310,1661887643107762244),(1311,869292046204256390),(1313,65289927187904619238072468),(1316,869295345141883030),(1318,9445881512852389896375),(1319,13134626772667739963428),(1320,828762948092846230),(1321,209463139803156),(1322,208915598712877),(1323,544992733878943776),(1324,55531042103365),(1325,139654956302400),(1326,1148557009375518910),(1327,1153061709319864540),(1328,1764762774112797123438590556241924),(1329,1040432130579177608),(1330,1153060609606656197),(1331,9408668240540568117401),(1332,131955757621360),(1334,9408663734191557648528),(1335,1148524020670529670),(1337,1148520721666203798),(1340,1603340847951945795),(1341,1148522920890466438),(1343,1414166021082112026),(1344,563009333223923780),(1345,37782326356633139330547744),(1346,206716306792489),(1347,1148522920622030982),(1348,111225344855152483302244369),(1349,1744450650320982405170890815881220),(1351,1085473624947933318),(1352,130857387352233),(1353,1148550411634270377),(1354,206718655995932),(1356,1085464828318040198),(1357,175932665503806),(1358,69822587350213885338714246),(1359,132506923622598),(1360,1582191373794443236556237485244420),(1361,25301065836),(1362,2555776747748960717202868393869318),(1363,9445602264932320223377),(1366,32644797613767974040444964),(1369,4612172442925231693872),(1371,7932928714643804045465),(1373,1441187619047579689),(1374,1040432130579177622),(1378,84634178886489581866393620),(1379,3514649),(1380,3088665),(1381,4464580457792821968916),(1382,16778936483),(1383,119859250946199),(1384,139653815451748),(1385,89464347790447414392070149),(1386,855785096552456355),(1387,16980418765),(1388,9445818463005819019433),(1390,10330505466592283009044),(1391,84628386370159656615223316),(1392,7932955736791659724953),(1393,12544240884268099248148),(1395,1105975),(1396,102762421346442267177754644),(1398,107598567396306945705582628),(1400,10957820890079981543460),(1401,10957852425724612870180),(1402,1441187619047448601),(1403,139650191573113),(1404,139105066270805),(1405,968375087236694163),(1406,12987016787981905764384),(1407,117659019452456),(1409,702584083737419785),(1410,4464621029774571446304),(1412,4464440864347859001376),(1413,140202431144114),(1414,4464580493529634439197),(1415,8523251547150365376681),(1417,15369535597),(1418,108314177724550),(1420,15368822853),(1421,1144053402029006873),(1422,13134568226422340100169),(1423,139652339056761),(1424,500914421643819637894367853433639535886352),(1426,16845832340),(1428,972894629849628806),(1429,4464580475936106160160),(1431,68727597793384),(1432,68727597834341),(1433,99135643833548586854195208),(1434,2398292919958219440136),(1435,208915598680093),(1437,1693476616468897888),(1438,139652339515518),(1439,140203907670214),(1440,3088753),(1441,10330568524683177787400),(1442,131403183644834),(1443,140203236122793),(1444,111225344855152483302449200),(1445,1080989263283986477),(1446,126455112474729),(1447,15839567941),(1448,100616455266454),(1449,117659958976598),(1450,14362787961),(1451,17047142521),(1453,1153061708111863998),(1454,756671264898981928),(1455,9408924974859943420080),(1456,9445818464106203160752),(1457,1153061708514549950),(1458,8191327264457341984921),(1459,68725651447828),(1461,1130507972424163494),(1463,7932955736791659724959),(1464,1085464828586475654),(1466,1080989263015518249),(1467,89464348038150891455676424),(1468,16912900220),(1469,107598567364772951415431204),(1473,90673421170501635002310673),(1475,105015307264163),(1476,65978281828393),(1477,36574175336292354722398233),(1478,10330613552982870097937),(1479,16979525696),(1481,1053967671761666148),(1483,1080995317913796785),(1485,1008892082800304153),(1487,1693493109143355513),(1488,1080995318115123374),(1489,1072111691360818322734651219976),(1490,9445872513900143747292),(1491,2271892346101135253292025345753104),(1493,32644834507269867032854596),(1494,31435797881084508140503048),(1495,693303852728554641983300378632),(1496,13134563722822712401961),(1498,11806488200064876650521),(1500,1261090910939324436),(1501,13134590746069945851940),(1502,1585381974309847072),(1503,111225344855148633400934441),(1504,10330361346456203501573),(1505,207262304419888),(1506,1157564200911765568),(1507,1441187618846269481),(1508,1441187618846138393),(1510,58032903741820955915370516),(1511,193520556695584),(1512,9408708773487305965718),(1513,1441205211435089949),(1514,12987016787981905403921),(1515,119686534126683053747281926),(1516,864785694038827049),(1520,13134568226422339739683),(1522,1148524020133937302),(1523,117660630065216),(1525,1153061708514549982),(1526,140200686051494),(1527,138550679928953),(1528,563003286044024861),(1530,12214804547),(1531,12952371228),(1532,130857387352227),(1533,116560447348820),(1534,267425577257171164430682325012),(1535,9482653343878499565664),(1536,123151745122332),(1538,139653010104416),(1539,1080956277666742377),(1540,1441187617638129681),(1542,864746659497156672),(1543,628911625031406149845175746576),(1544,12544650716782462148672),(1545,37783101313542316703850521),(1546,131953409015920),(1547,139649990410366),(1548,131953610137712),(1550,3023169),(1551,963870936913961112),(1552,1441205211435089951),(1553,1441205211434975257),(1554,11806353092075116109849),(1555,435579043897361967706576557386363226660870),(1558,990910679572963476),(1559,1026939476592181396),(1560,89464679944441726964629529),(1561,250085952602926880966257614870),(1562,7121271975400315183248),(1563,137453383622834),(1564,107900798693555476030062617),(1565,3984965149814021595204),(1567,1876053),(1568,8321974316),(1569,111225344864159682825420845),(1571,5192928283519811308399118393860254),(1572,990910679707459780),(1573,1441214007527940128),(1574,23576857594766550171230217),(1577,16107167856),(1578,4612172460519766851664),(1579,4612172460518827106333),(1581,12987070831177568067609),(1585,1441205211434917905),(1587,1878056576125411401),(1588,208915598680155),(1592,1878060425221546052),(1593,860287595661549730),(1595,208915598680149),(1598,9445818464107209531561),(1600,9445881516151260184751),(1601,9445881521099398504607),(1603,132506923622566),(1604,132504104542374),(1606,252563344060155608334577418256),(1608,7010591510957521100953),(1609,208915598762085),(1610,1139543212782469240),(1611,89070710726776),(1612,101166412513425),(1613,127005875396777),(1614,1040432681274597526),(1616,208915598811181),(1619,1466422),(1621,8117540287063797284998),(1624,7121204404911619604625),(1625,563009332753702937),(1626,1040432131183288470),(1628,4612172460518826811417),(1630,828762948092846143),(1631,101167352135815),(1633,37782769240638638900453421),(1635,37783101313559911037378585),(1637,941353489002733713),(1638,1076461477823897769),(1639,828762948696850591),(1640,999917328065290387),(1641,828762948092846232),(1643,8412706206641659936916),(1644,229256563884124),(1647,532372554352735999789439778950),(1648,13134568225872584187940),(1649,116006530498644),(1650,131955422699664),(1652,37783101264007119117721625),(1653,16175161573),(1654,9372031482863361294462),(1655,1144003376062832766),(1656,13134568225872584286281),(1658,9445872506202085826686),(1661,76775312806084401725513891),(1662,129206710657202),(1663,563006585048506409),(1667,12214853686),(1668,1153054011731583152),(1670,1531274456545304595),(1672,1157494381520748640),(1673,1080989266169692265),(1675,1135039062794502253),(1676,1026937274548166740),(1679,2080871),(1681,37782916796572980434305056),(1682,7140274776597630169522229465055262),(1683,4612172460517820334109),(1684,5152044032257279179542126351687710),(1686,11806353092076055748637),(1687,563003284097843229),(1688,4612194980717128228937),(1689,4612194985665400012845),(1691,544997681681383465),(1693,1441214007528112169),(1695,1441214009675620369),(1696,1441187618846335024),(1697,131956697145449),(1698,4612194985665400447056),(1699,1139539363417989240),(1701,1062975420973621459),(1703,9335106465120168443968),(1706,11806425167262682292249),(1712,131949516365865),(1714,128657491853384),(1719,125908377247917),(1720,15435898921),(1722,1053968221517553861),(1723,1053962173935091798),(1725,77380144857966262630260912),(1726,137453383336083),(1727,128658230165717),(1729,1148520721598955670),(1730,1126026914529992873),(1731,140203504844978),(1732,77077470591120199711760562),(1733,1884374),(1735,17047142526),(1737,1148547113099509926),(1740,1040432681274646680),(1741,1153061707037991102),(1743,194068164771872),(1745,127006882062499),(1747,140203907670230),(1749,9445818464107209826449),(1750,1153054011731837073),(1752,596756921190862108112477814918),(1753,4381532844222661455497714086346886),(1754,1053962173263577112),(1756,175934678769696),(1757,1153061708313092311),(1758,1085497817693896824),(1759,1085497816954896428),(1760,12102005421855090442248),(1761,1148548761561784510),(1762,5172611207969130747720375494508678),(1764,140204578537635),(1765,812187197062890234389042069512),(1766,68727597760604),(1768,9224331401442813452422),(1773,13872708237237221793865),(1774,1441187617906696224),(1775,1143983582705688617),(1776,1693493106324742185),(1777,1693476613314576425),(1778,864780199165861952),(1779,36573843402994765124673565),(1780,7140042078632064448836949919891488),(1782,13134644787066249257001),(1783,117110337888409),(1785,12986998773583396315168),(1786,13909313446075121041416),(1787,107598862521694126921556004),(1788,1040435979809603753),(1789,11807055653618126757916),(1791,563015930897768533),(1792,176480005660701),(1793,76473450488741795987030100),(1794,9335106469518751998149),(1795,15302287460),(1796,12550865044),(1798,12349243512),(1801,8412706208291262996684),(1803,12349284499),(1804,1008907482473635936),(1805,123157315993696),(1808,12544240884268099280916),(1809,10330559509787811454981),(1810,89464237222583958203867144),(1813,89464975092337560468619289),(1815,8053538860),(1818,999917878961954963),(1819,89070442053660),(1821,1135008819244875816),(1823,123157316124768),(1825,59156690237917128825461407159616364585),(1826,65977744924713),(1828,92366024007753),(1831,65288783422205408773832849),(1833,12544168813476163264525),(1836,828762948562657443),(1837,12549718044),(1841,65289927187904619238072341),(1845,1153054011731607661),(1846,14020606445700124639317),(1852,1441214007527841809),(1854,16979525676),(1857,12214853752),(1860,959355791273533464),(1861,8412688192240398573716),(1862,1026939476591968409),(1863,794791661212995920788770365481),(1867,1441187617638162449),(1869,37783101282017119312257049),(1870,1080981019430133872),(1872,31435797845041965414219784),(1874,1026939476591673491),(1875,563003286044188704),(1877,1008923425392205920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dea07fc17b09fd 0x184c4c341478482 0x5ee2c988f882a7 0x2f4a0f1c66514bd) (w 0x54c4584241864a 0x11b4224409f813e 0x129c07f41538842 0xa1e6cf8afc81ff)) (q (w 0x177a047c08f021d 0xa84640410f84f2 0xa96373841e8543 0xb8c19e86890ec1) (w 0x1f541638d83100a 0xc4005802f0012 0x1f4403a807300da 0x1e4c697873e867b))) (q (q (w 0x451580ad01d6 0xc94172876106b2 0x2d441718cbf1076 0x2c0178009194e) (w 0x1cc03680330062 0xcf417c87d100ea 0x18443fe40339002 0x32fa019c0330fd2)) (q (w 0x1b63e88ca705ca 0x1dc2039cc1d1845 0x1f4203ac00b0012 0xc9457a40ad8f92) (w 0x329c19082e30e7e 0x1f44018802f1076 0x159c31087a70e36 0xcc3ee8761015a)))) (q (q (q (w 0x2d4403a800b0012 0x1b43e88031005e 0x2e2aa85f08013 0x412017c04116ed) (w 0x168c2fc40318286 0x2657380088067 0xe7a036c0cb089d 0x174c04f40758a62)) (q (w 0xcf6298899e815b 0x27a1cfc537013d 0x14e404f43a78a7a 0x115629d809e883f) (w 0x802232c5310bb9 0x7d404f42018a62 0x11de2e7809e83eb 0x27a23fc5d9013d))) (q (q (w 0x175404f44818bb6 0x7ee0fd809e890b 0x27a0f7c1ef013d 0x7cc04f44d38a6a) (w 0x7f60fe809e83e7 0x27a0fcc1f9013d 0x2d1c04f44d7967e 0x149e2988b4c89fb)) (q (w 0x27a13dc27b013d 0x2fe404f45358fda 0x14e65af809e8a6f 0x27a29dca9d013d) (w 0x298c04f453d9906 0x152652e809e8a83 0x27a2a6cc87013d 0x2af404f410b8216))))) (q (q (q (q (w 0x15d66d1809e8adf 0x27a2bbcda7013d 0x364c04f45819b0a 0x1646526809e8b13) (w 0x27a2cbcb5b013d 0x326c04f45b59b62 0x17366cc809e8b93 0x27a2e7c5311b15)) (q (w 0xa8c04f44e589ca 0x174e67d809e8547 0x35c22eacc9d013d 0x27fc04f45d98a62) (w 0x1776587809e8bb7 0x27a2efcdf9013d 0x2a4404f45e5996a 0x182654f809e8bcf))) (q (q (w 0x27a318c5311741 0x2a4c04f44db89b6 0x19162988b96813f 0x3742087c531021d) (w 0xb3439a83bf118a 0x243c080010f42 0x188c03084f88a63 0x13e639a80618012)) (q (w 0x1e843d884950c79 0xb72327c0090002 0x14c41938769059e 0x40419280d1059a) (w 0x96c39f818506c6 0x1a5c4e9864f0152 0x3dc3d3879d0e36 0x376a12dc60d0002)))) (q (q (q (w 0x183c39687690bb6 0x1dc41bd825b0c26 0x241430684f884b7 0xf141e3825b0f22) (w 0x2a2a12dc009077e 0x1f44ac4027804e 0x1e6004807880fb 0x2a3a0b3c00902cd)) (q (w 0x241c942cd8012 0x13e60048b708727 0x29ea298c00914dd 0x24543464f8012) (w 0xd0600483408ca3 0xdf21dfc009077d 0x241e3437d8012 0xf1600483c4878f))) (q (q (w 0x4b21bcc00906f1 0x24594412d8012 0x19560048a988ca7 0x2c5229dc0090a75) (w 0x2466f468d8012 0x1a7e0048caa8d3b 0x28fa350c0090db1 0x246e846ad8012)) (q (w 0x1ae60048dc48d6b 0x36ca2dac0090b69 0x240ce46bb8012 0xa8e00482a2833b) (w 0x2320dfc009037d 0x241b3408d8012 0x54e06581528013 0x1e206ac0d50205)))))) (q (q (q (q (q (w 0xbbc2ee436781c6 0xdbc64886ac8d7b 0x2b404b46c985ee 0x9ac3288356812f) (w 0x17ec6d681730c9e 0x2b4135c65d0cb6 0xcac0bc83628db3 0x1bb61ce83a68dcf)) (q (w 0x862381c2c90c15 0x11dc2bd470b83ea 0xc6c4bb47258c4a 0x3aac71f82d08e5b) (w 0x239c410800112a6 0xb0c61b473d8e5a 0x4923a0c9770c46 0x44a98741183e))) (q (q (w 0x1cf439688e71042 0x7b45dc82de8e83 0x2ed438a8629024a 0x2e6c054874112f2) (w 0xc8416888cb108e 0x25dc39e82c30626 0x1cf639688e71042 0x1cf639e82e70249)) (q (w 0x386a3a0cb9b1609 0x1d0e39e82f51c2e 0x7b43a2cc9914d9 0x1a244bc81250e97) (w 0x239c70b87430f26 0x1cb639e82f50e5a 0x377239ec0ad0cb5 0xc844bb47439736)))) (q (q (q (w 0x184461b89608e9b 0x30144bb8623057e 0x44a98613115a 0x1d5e2368a428ea7) (w 0x22b43a989cd1041 0x2bc410647598c26 0x39c16f81d9124a 0x74414485ef0aba)) (q (w 0xba415f872d10d6 0x184c45687531042 0x25a3a9c75912a6 0x65a04bc6230cca) (w 0x182a0cbc9770ea6 0x34da3acc2c5084a 0xb4417487638862 0x1d96065872d10d6))) (q (q (w 0x21ac3b282bf0ec5 0x25dc04b89730e5a 0x1d4c4b781970c1e 0x25c69b89728ec7) (w 0x21ac4bb84310c1e 0x10c63a9896f0e5a 0x25c4b985630e81 0x1d4c4b7872d10d6)) (q (w 0x1d343b1882112ee 0x2d46a5860a812f 0x25dc31189730b5a 0x25c2a88741057e) (w 0x1d8c41084310e9a 0x1d4c4b7872d10d6 0x25e4bb8313032e 0x1d0c38a8a071bc5))))) (q (q (q (q (w 0x25e04b8c04832f 0x1152218c31f12ed 0x10c4446472d872e 0xc6c4734097812e) (w 0x2bb204bc977012e 0x7445bd44319872 0x25e04b89748e83 0x1ba23a1cb0b1b11)) (q (w 0x12cc661474d81a6 0x1d8e19286168ea7 0x254a3b2c0ad0cb9 0x1da605480cb02aa) (w 0x211a3c1c60d12e9 0xb4404b83190ed2 0x2aea3b4c2bf05d2 0x184438d89610ec6))) (q (q (w 0x25c446863b0f72 0x77c3b488e712ea 0x77e435888d012e 0x77c0f682e91c31) (w 0xb7c07385ee83bf 0x25d415f82e903be 0xb7e16089ca83bf 0x77e4ba81df0249)) (q (w 0x71a0d4c1a91c9d 0x1ecc31d45ef83f6 0x25a3b4c59304ea 0x1e163ce89d30c76) (w 0x1e1e2c98aa31509 0x18823c4c593165d 0x164c49285610f0a 0x25c4ba8973111a)))) (q (q (q (w 0x177c64c83408f0b 0xe14207479383ea 0x19821c2c3cf071a 0xb945e8834508be) (w 0x22b433680ad057e 0x184c4bc84d712c2 0x25d4306860f0c22 0xbc4168440f8f0a)) (q (w 0x7ec5f6445f8586 0x1e7e0f78c888f0b 0xb423d8c20105b5 0x12cc31f47bb85ca) (w 0x7d409247bf93a6 0x2e6c07588ac8f83 0x25e44928b090c26 0x25d444682890f06))) (q (q (w 0x103c473800112a6 0x21aa3e4c1df1042 0x183c4ba87c90f82 0x1e0c4bc47c192ea) (w 0xd3417382da8f9b 0x80c3c1897901b2 0xb043e080970c6e 0x77c410840f11ce)) (q (w 0x1e0c0cb886a8f07 0x77c410888d0622 0x65e4ba840f11ce 0x1e0e31b80eb01b1) (w 0x1f2443587cd0646 0x239c0008953032e 0x18dc0ef8821081e 0x333c0df4197812e))))))) (q (q (q (q (q (q (w 0x65c15f82e703ea 0x25d43078975024a 0x6fe18b8196824b 0xaac4e441df91ce) (w 0x1e2207c2bf14da 0x373214fc2ab053e 0x49443589250ace 0x25c2598975012e)) (q (w 0x183c3b242ab92a6 0x8ec60047c18cda 0x65a155c2ab032e 0x273445647c9863a) (w 0x1b52155c2ab0d9a 0x49415588211736 0x65a0efc1df0f92 0x77e0ef897313ce))) (q (q (w 0x18ea155c4010c05 0x232c5e386e7048a 0x65c2508e97061e 0x1e9c38d812510d6) (w 0x25bc3ce89d31926 0x8ec600809703be 0x49459d4097832e 0x6fc473809712ea)) (q (w 0x100c2548502812f 0x13fc04484de824b 0x129448340898a06 0x6fe35583a8832f) (w 0x77e008800f0e1d 0x25a005c2970015 0x199c04b42458cde 0x128633880968753)))) (q (q (q (w 0x25a263c4c7012d 0x19dc04b447188e2 0x1416282809689bf 0x25a0d3c1a7012d) (w 0x132404b41a5834a 0x199e33580968993 0x25a265c4cb012d 0x131404b44cd899a)) (q (w 0x105620a8096898b 0x25a274c4e9012d 0x13ac04b44e789ce 0x141e283809689d7) (w 0x25a285c50b012d 0x105c04b441b8836 0x143e2878096882f 0x25a286c50d012d))) (q (q (w 0x11bc04b45098a12 0x11ae235809688df 0x25a0d6c1ad012d 0x12f404b44bb8976) (w 0x12fe25f8096897b 0x25a0d0c1a1012d 0x66c04b419f833e 0x6be0d780968337)) (q (w 0x25a0d5c1ab012d 0x144c04b451b8a36 0x145628a80968a27 0x25a28bc517012d) (w 0x13dc27840978a32 0x13ce27b84f289e3 0x19e220ec4f70839 0x13dc23a451989ee))))) (q (q (q (q (w 0x135627b84d488eb 0x6a20d9c4f70365 0xf040da41a985ee 0xbe2a9802e836b) (w 0x36227bc5571d1d 0x80c3c140d98406 0xb3424286008cd7 0x13a45b2466f80f2)) (q (w 0x19de30689448ce3 0x1e3a33cc2971715 0xa442b0871d0946 0x237c18f8885128a) (w 0x2502251c91f0636 0x19dc4a684a30aee 0x1dcc38d8bd28aef 0x15dc274818d179e))) (q (q (w 0xc840c5831b11be 0x1a403383b1076e 0x2b432d83b900c6 0x152419286650c46) (w 0x19dc4a684a31282 0x15de27480048947 0x128e251860f1289 0xfcc1f881bf0c41)) (q (w 0x145404a8512837f 0x77c1618d868d57 0x31426284bb0e1e 0x6fa366c44b088e) (w 0x18344a686cd06fe 0x1b042358421123e 0x24da0dfc941128a 0x25140df86d58c22)))) (q (q (q (w 0x1b5636a8944837f 0x106c298471d88d6 0x105426285128a63 0x2b46dd81de8ee7) (w 0x18444a6800517d6 0x19c03189450c1a 0xee41db83b100d2 0x183c0df871d0ee6)) (q (w 0x2fac0ef41bf928a 0x18442bb894c83bf 0x1a403380630c1a 0x15de1dc83b70762) (w 0x17a20dfc945037e 0xfdc1f8858b0aaa 0x25123c1c4a31292 0x10843a146c18d82))) (q (q (w 0x1d0c6a2893a8e87 0x229421082bf0d9a 0x1b043088613000a 0x253433389410e3a) (w 0x18c1fb83f10cee 0xedc1d8806900ce 0x25240df89450772 0x28f43c141bf8946)) (q (w 0xfde25189490b16 0x281c2ef8a8510c5 0x241c46f876d068a 0x12b415f83f517e2) (w 0x62c48f84a31292 0x184c4a688a501d6 0x19c031860d0c1e 0xee41db83b100d2)))))) (q (q (q (q (q (w 0x4fa0dfc945037e 0x268462a8a0f1632 0x19c03183f507e2 0xee41db83b100d2) (w 0x65c3b589b1094a 0x6fc49984a31292 0x3842ea870e827f 0x206423782e901ce)) (q (w 0x229412288df0002 0x184c2bb894d000a 0x4fc306860f0c22 0xec4034806700c6) (w 0x6fc49983b9076e 0x1e4a002c91f128a 0x6fc4404063857e 0xfc42528a0e80cf))) (q (q (w 0x25240df893307ea 0x39ac5d540698946 0x247c056855b0706 0xfcc1f8860d129a) (w 0x144a281bf1266 0x77a09fc0671276 0x2b400284e91b76 0x1b5409f8069082a)) (q (w 0x247c0df89330706 0x25140dd80671276 0x155452c83f6800b 0x19c49d80051282) (w 0x183c4a281bf1266 0xc644264005928a 0x443e40678166 0x184c44e40699016)))) (q (q (q (w 0x123c248860a827f 0x6ee244848a832f 0x440dfc3790a59 0x2b5c3138625001e) (w 0xec65d187a683bf 0x26ea1dbc4150a35 0x1455243b9800a 0xfce0028aa087e3)) (q (w 0x1cda1fac0050d0d 0x1434a43f7800a 0x1ae002806a8913 0x1a2a245c0050d51) (w 0x14390448f800a 0x128e00286848923 0x28821dec0050779 0x145304577800a))) (q (q (w 0x77600281dc8cef 0x1afa342c0051899 0x146134687800a 0xa6e002829a8d17) (w 0x2f5a03fc00500fd 0x144d54695800a 0xcde00283368d53 0x104202ac00500a9)) (q (w 0x140844411800a 0x1afe0028ba68213 0xe7a002c0051919 0x2fec4ad46c18b8e) (w 0x131425d88a68d9b 0x1c3e2c98aa28dab 0x1c76274866717d5 0x11f2390cb5716aa))))) (q (q (q (q (w 0x9f427c836109d6 0x1c8c1fb447d8cce 0x11dc0194737871a 0x1dae0008a5a8067) (w 0x1db626284bb129d 0x12ec3c1cceb1afd 0x6bc0d0866e8f27 0x1234279466f89be)) (q (w 0x32c179811289e7 0x1f3619088428f93 0x197a3e7c6550c01 0x18b40bf47d189d2) (w 0x194432d8beb1402 0x169c0bf47d38cc2 0x183c39e47d58b6e 0x9fc14583f28fb3))) (q (q (w 0xbc1ea88f7039e 0x25a017c1e50082 0x183c4ad47dd8836 0x1f9615f8bfa8fc3) (w 0x2e923f3c5b31c05 0x156c49047e983be 0x1fb6306895a8fd7 0x1fc60d081af00f1)) (q (w 0x25423f9c4f90bfd 0x2b43fac6111b76 0x1f54306895f0c1e 0x2cc44ac47d592b6) (w 0x22043ea895512b6 0x18dc48847d59222 0x1fac29489548fef 0xc7c597895c8fd7)))) (q (q (q (w 0x180a3eac7d50fd6 0x1f544ad47eb8836 0x1fe627484608fab 0x30823fec52900f9) (w 0xab410c48018656 0xd62156c2e703ea 0x165a402c485015a 0x106c20a817f0ca2)) (q (w 0x2fc427384eb0fe6 0x1ef405687d309ba 0x1b344ad87d50afa 0x99c28b46cd8fc2) (w 0x15f436687fc84cf 0xe7a366c8430faa 0xc7436647d3873a 0x1b36488831711c6))) (q (q (w 0x177a3eac5550769 0x47c35447fd8c1e 0xd145fd4819823a 0x272410c60d12be) (w 0x1b3444487d50f9a 0x2adc4a847cd90ce 0x184415f87d583ea 0xbd430988a90c1e)) (q (w 0x257c3e68825903a 0x255441088e30d12 0x1ff23e6c86712b2 0x184c45487fd857e) (w 0xfb23e6c8670f9a 0x5b432e43ed8aaa 0x17ac192895d0b8e 0x1ecc3c78abb1942)))))))) (q (q (q (q (q (q (q (w 0x1a2413a895f0e2a 0x1f3414683ed11c6 0x155436688890b1e 0xd921f6c95912aa) (w 0x256a3e6c8a1183a 0x76439643ed87da 0x14541f080968e5b 0x20ee15f8a669043)) (q (w 0x5fe25e84cb02fd 0x1f9a41fc31b12b9 0x5b405686d90fea 0x20fc471868912be) (w 0x25743f0895b07da 0x184c2c888a88fcf 0x18dc29c8d090b8a 0xc544334539815a))) (q (q (w 0x222429c82b50b23 0x256c1f689550d9a 0x256c3de87e70fc2 0x18443ea88a887db) (w 0x272403c45398c26 0xbd429c47bd8caa 0x1b34444831510ce 0x25544ad87e70fca)) (q (w 0x80c04e45398fc2 0x14e440e8591013b 0xfb447187ed12be 0x25544ad87e70c6e) (w 0xfb644086cd1112 0xf9229cc2e50d39 0x139c39e43e583be 0x69e0d380788b23)))) (q (q (q (w 0x26e429283850be5 0x131c32543858d5e 0x1b3617a8e168be7 0x2ec0d180e900f1) (w 0x305c16840bb81be 0x68e2388c2e81d3 0xb42074ce1701d1 0x31c43ce47d58586)) (q (w 0x25b415f8ab68fc3 0x183c3088b5703ea 0x2c723f2c99505ea 0x333c2da47e78ab6) (w 0x26523f6c2bf03ea 0x11ac00447f58c26 0x211e2cc8640907f 0x363c173860f00c5))) (q (q (w 0x96a425c8f3132a 0x257c09380c5056e 0x212c3f2882d0002 0x31466b42b79b1e) (w 0x195414f82bc8fcb 0x1c2c2e48ccf04da 0x842136c1f50bce 0x2c407d817703ba)) (q (w 0x35f207dc14d0296 0xc6441942bd858a 0x214c1a285de8e17 0x212e15f860d0c1e) (w 0x2122431ca071529 0x3141df486b8a52 0x21be190898e877f 0x21e6189831b1175))))) (q (q (q (q (w 0x2fa21bc437106d 0x145a05fc471098e 0x11cc28a466f8cde 0xa3c14083f488e7) (w 0x132c25e820690f7 0x193c13c8122840f 0x196c32f864f8ca2 0x1aac3278514910b)) (q (w 0x193e23787d10cb6 0xdf2446c68915f1 0x67c03c488f884a 0x10843fc48918356) (w 0x9e407647f988d6 0x17242ee839d008e 0x176c2a085e70ade 0x11c15f853a8a83))) (q (q (w 0xbbc0fa82a3042e 0xa8e24184f0842f 0xb72278c4ad0c81 0x87a29dc2bf05de) (w 0x14ec071810d0d5a 0xdbc4e4410d85de 0x436177810d0682 0xdbe17786c90431)) (q (w 0xbbc0d483670225 0x5543d04113833a 0xc6406587910e7e 0x2a40f6843d0636) (w 0xdbc0f8810d0226 0x29b41a28aa6821b 0x43615b810d057e 0x4360868615042d)))) (q (q (q (w 0x1e2089c46f0ce1 0x1a244724155808e 0x1d6a0d4c96d021a 0xb243a542178d9a) (w 0x6a60d482ef042e 0x4ca04cc41b0131 0x5ac24684f314e6 0x10a405d80a719a2)) (q (w 0xbbc521846f01ce 0x2ee30b81a8814f 0x1792099c07516c9 0x6a407382bf0c1e) (w 0xdbe15f85e4842f 0xbbc52882170ee1 0x29a10bc1a901ce 0xb2c57d81f1017a))) (q (q (w 0x6a405d82ef042e 0x29c03a856e814f 0x15da053c1a901ce 0xee205dc11f0236) (w 0x1d1205bc681016e 0xd9a0d4c2ef0592 0xbbc32882e109fa 0x33bc168421783ea)) (q (w 0x38c15f860f0baa 0x1a9434482e91076 0x452071c2e91076 0x2ada08ac2e9057e) (w 0x2c7c17482bf0fb6 0xb864ca82e91c2e 0xba415f846f1485 0xee61ce845486cf)))))) (q (q (q (q (q (w 0x301a214c4b910a1 0x171c463443d8e0e 0x13ce70b8770891b 0x7b40d444fd85de) (w 0x23bc04989950353 0x13f643984fd021a 0x124a29dcafb0dd9 0xbac2e64197832e)) (q (w 0x9b22b7c87309fa 0x21cc2b785c985ce 0xb9c2f080288adf 0x24c4ca82bf10e6) (w 0xafc667829f11de 0x49a014c87305ce 0x1a960f686718496 0x333c01486551319))) (q (q (w 0x256c15f82e70d4a 0x20a443988ef0002 0xafc667402989fa 0x38da364c87305d6) (w 0x264c2c982091966 0x7b4352831b12b6 0x225427e88290d92 0xad44c686ad0552)) (q (w 0x124a014c8730052 0x92c168416982d2 0xafc000895b03da 0x13f441488ef05ce) (w 0x21cc173821910e6 0x15e430546a58052 0xbac01482188af3 0x32ca364c6a510e6)))) (q (q (q (w 0x15c408746ed8b32 0x137c20d86010c06 0x1c1e3f88372821f 0x914383474589be) (w 0x256c2ca884e8e0f 0x13f441486710632 0x1b240f8870703da 0xc6c4c9802905d6)) (q (w 0xa63528873068a 0xa60148d1f0add 0x116415184c70859 0x3430581c10b12) (w 0x196c0b98299038a 0xf242cb847f0a6a 0x22520e0c6490c4a 0x183c2ea41c58c22))) (q (q (w 0x1cbc0e2888b01ce 0x225403482e91c2e 0x716333876480d3 0x2254308815d1115) (w 0x32c4da86b48533 0x108415f82e705a2 0x1a414c88888793 0xa6431183ba8533)) (q (w 0x27344444299912a 0x6dc1f8442d80d2 0xfc612c8041052a 0xb9c0938ad50d69) (w 0xfc425b4459857e 0x18843d386971612 0x18bc22c88550ace 0x61419182f9069a))))) (q (q (q (q (w 0x1f2c44c80eb1062 0xa64034888905a6 0x2254216880b10fa 0x1a644a860d1106) (w 0x159214cc46b1891 0x1fc428b43f18a66 0x1a41a283ba885b 0xb43a243bb912a)) (q (w 0x183c0fd402d85ca 0x222410480c50e5e 0xeec0f08069112a 0x5c433043bb80d2) (w 0x82222cc0ad059a 0xeec5b384b78152 0x12cc034831b112e 0xc6c44b83bb17ee))) (q (q (w 0x159c513406980d2 0x225403480568777 0x1a60688cb080af 0x272a27ec6e307e9) (w 0x14ce0658471185a 0xe3400f8017020d 0x10842358448802f 0x32c2388652803f)) (q (w 0x11d229ac2f3020f 0xa445a456f8842 0x11342b7844e8b13 0xa4e1498a888adf) (w 0x10722cac1fb0771 0x66c0d346259b56 0x92440c814c834f 0x33c40ea81cd0b36)))) (q (q (q (w 0x1d4436b89b91bee 0x5361c184390eaa 0x17ea24fc49f0865 0x14f405686d90d5a) (w 0x17ec166826a8ca7 0x122a135c53d015a 0x14022fdc181032a 0x124223dc50308f6)) (q (w 0x68a338c5870b36 0x207a0d1c4210196 0x27da352c81d08d6 0x21c08246b588d6) (w 0x1e9c34b803d075a 0x1ce201ec7a50d66 0x1afa043c84f1096 0x129418241918322))) (q (q (w 0xeb62528cd8860b 0x197a02fc05f00ad 0xabc02b46c98ca2 0x157c1c1875e855f) (w 0x125400f46d98082 0x1d2e2c985ea8e5f 0xa1e0c98297050d 0x5ee2c98a0d02f5)) (q (w 0x1d7e40f800112a1 0x208a3e5c9e700ad 0x2e244c647db8002 0x44007837a9017) (w 0x20ee722897e9063 0x24743f48e0507c9 0x215626781e29097 0x15a327c4e90c9d))))))) (q (q (q (q (q (q (w 0xc7c02b45b18b62 0x12543238de890fb 0x176c210839c8c8f 0xc3c02b45818b02) (w 0x159c2f388088bb7 0x20b430780ad102e 0x20aa19ac3350c1a 0x9d41ae48838c46)) (q (w 0x222631182bc86bb 0x17941928d371011 0x204415f860f05c6 0x222e306882d17da) (w 0x201c449c31d00ad 0x274c35789f10e96 0x188414b879d0f46 0xea4122882b1022))) (q (q (w 0x225e24a8dcc912b 0x9f4699426784ce 0xb9418b870700ae 0x3b420b82671022) (w 0x18b4234882b1b6a 0x225432f86050c46 0x207c19a87f9103a 0xafc2ef88090c22)) (q (w 0x183c23f84810b8e 0x1aaa133c60d105a 0x37432f8883112e 0xb8c22e80ed08ae) (w 0x207c19a826709a6 0x183c24082bf0c22 0x159206ec60d105a 0x1e02076ca851682)))) (q (q (q (w 0x183c306882d0f0a 0x184440f82e50102 0x171c06e80ed1022 0x183c2ef8809102e) (w 0x2043c040dd857e 0x20b428c82e50f0a 0x1784308881f0c1a 0x125431a42678c1e)) (q (w 0xb8e2178dcd0b96 0x1a9426285370d3d 0x91440882e3103a 0x18ac6da882b04ce) (w 0x19846e186050c46 0x202406e83fd0cc6 0x20b419a860f0bbe 0xafc308881f0c1a))) (q (q (w 0xb9c0fa8c9881bb 0xc943078d371012 0x20b41a288110ca2 0x173206ec0dd0c1a) (w 0x7ec3c0426785ce 0x22244e3845b1116 0x207c06e860f0c46 0xb8e306882d0c22)) (q (w 0x283c62a8b191045 0xff620384a51a62 0x12b427d87af166d 0xff440e80eb100e) (w 0x13a420382e31056 0x20b440b80dd09ba 0x376308881f0c1a 0x284417281750d71))))) (q (q (q (q (w 0x195c5f884ad1022 0x184440f84dd09d2 0x20b406e8827015a 0x3732171c60f0c1a) (w 0x1a943b943fd895a 0xcd417183fd0cce 0x30dc06e8827085e 0xafc6c38b0b1b6a)) (q (w 0x201c308881f0842 0xb8e306882d01d6 0x105e33384e90e79 0x116e33384e90cc1) (w 0x2aec22eca0100ad 0x36ec19286511b6a 0x31dc38e866708b6 0x1e9c3ce871b13a6))) (q (q (w 0x27c40483350c42 0x209c306882d015a 0x183c308881f01ba 0x3a9a04fc2e3103a) (w 0x1ae422d84dd02ea 0x20441a282e507fe 0x207c171881d013e 0x37441380ad0c22)) (q (w 0x27e307860d105a 0x2a142be86531011 0x26c44dc879d0a3e 0x208c1c189a10ea2) (w 0x105c518842f07ca 0x19943078611103e 0xb8e306882d0c46 0x361c6da85b310a9)))) (q (q (q (w 0x205c171881d0842 0x27c41586651b76 0xafc06e8827015a 0x184419a882d103e) (w 0x191a04fc60d0c1e 0x1c6c3b7836904fa 0x203206ec7a70f4a 0x20a430982e3813e)) (q (w 0xf963448810866b 0x310a20bc3c90c15 0x27c41444fb851a 0x964035829c8acb) (w 0xa76692850084b3 0x15a001c00300ad 0xc3446b4317862e 0x191e1d483ec8c6b))) (q (q (w 0x194e44e80a710b5 0xb4232bc3790895 0xbd406386cd182a 0x1ae634489908d4b) (w 0x2564437831d0cd6 0x23b435288270002 0x183c2e9431d8632 0x263432681271d3a)) (q (w 0x49c3818e9c8ba7 0x188c20b466b8792 0xc8c2e982bf1322 0x11ac23145d3863a) (w 0x174e2e986b08d4b 0x7b40e382530431 0x22cc15f81271d3a 0x174e4c685d30c26)))))) (q (q (q (q (q (w 0xc8c309840f1165 0x4413898d063a 0xfe404b440f91da 0x26b426588850e07) (w 0x11bc27487d10c9e 0x1d743088967014e 0x1a244c8840f111a 0x25644768001104e)) (q (w 0x3062207c98d0ba6 0x103e4c6840f05ce 0x263a2e9cc531321 0x19ac41386230042) (w 0xc7442681270196 0x103c2e986b1131a 0x6a4009440f91da 0x209c36686131166))) (q (q (w 0x1a244c8898d0002 0x4e476840f12b2 0x14fc4c741a98636 0x213408688270352) (w 0x25644598013063a 0x1b6c31f41a98cfa 0x6a46698e9c863b 0x19f4459810d05d6)) (q (w 0x19f445981270026 0x6a617b821e8027 0x362207c60f1319 0x172445940d9861e) (w 0xc3e207835b0cfa 0x4c187830d11d9 0x418c88ec8027 0x15f45a78b4a861f)))) (q (q (q (w 0x213425987bf0872 0x1e74187c9b1061e 0x40c020892a881f 0x2f44068830f0d86) (w 0x4c438840f0b3e 0xafc00088ed05ca 0xc5c00088ed00ce 0x447686131166)) (q (w 0xc6c476406792b2 0xec443430f8002 0x263c1878958881f 0x193c534406780ce) (w 0x19241d488ed111a 0x704103430f8636 0xea418f830f14be 0x256418d88ed0d72))) (q (q (w 0x7063078067104e 0x4c4388d611619 0x2134476805705b2 0x704437831b063e) (w 0x301a103c0130c6e 0x31c736430f8026 0x263c187843a863f 0x56e009815a861f)) (q (w 0x274c18f836714d1 0x209c0ad879d1832 0x19c103830f131e 0x56e4c6806792b2) (w 0x15a103c5b700ad 0x8ec191430f8b4e 0x8e611d8238863f 0x8da191c5bd00ad))))) (q (q (q (q (w 0x8ec11942378476 0xaee11d82ba8467 0x1702154c2a900ad 0x8ec2e244398476) (w 0x169e2d580568a7f 0x170a12ac25500ad 0x8ec02e45ab8476 0x94e129805680bb)) (q (w 0x15a02cc05900ad 0x8ec5a244f989f2 0x16f611d8bd88b6f 0x15a2e0cd6f00ad) (w 0x8ec4a5426f84de 0x8d611d82348b87 0x76a2e2ca1d00ad 0x8ec0f341db8476))) (q (q (w 0x8c6118805683cf 0x15a139c23b04e5 0xa8402b45c998fa 0xa7e14f80568543) (w 0x15a04ec23b0139 0xab402b423b88fa 0x11f63f98056855b 0x56a02bc7f700ad)) (q (w 0xfac22345d3885e 0x1f6c474444787ce 0x193e12d87808c93 0x38ba022c2970089) (w 0x3c327466b8182 0x192632489548cfb 0x227445480011019 0x2be05784348d73)))) (q (q (q (w 0x150c2aa82ad00cd 0x19f6008867c8db7 0x1ec23aec01310e1 0x2482006c00d0596) (w 0x25723c0c8170002 0x19f23c2c82b0002 0x19363268cf510aa 0xc7a3d7c0a71155)) (q (w 0x5423d8c2d1018e 0x123c19b41298252 0xb615a802c8f7f 0x1e9c34b80b31589) (w 0xadc43b89950b3e 0x1f6e18c88528fa3 0x257c00088f30fa2 0x23cc6ee88928fa3))) (q (q (w 0x167c3d3871b0632 0x1fce4ca82b710ee 0x4140db80ab0d0d 0x35c498804115ba) (w 0xa0c6048af50d2e 0x1c6c3f9885306d2 0x21dc4ca859f0f4e 0x26544798613056e)) (q (w 0x21f44cb40d7862e 0x14c1138490836f 0x93419583290916 0x1bec1af8b8304a2) (w 0x20fc59e42838e36 0x16944a78423138e 0x5b426385f30b66 0x22e20b6c7d10942))))))))) (q (q (q (q (q (q (q (q (w 0x7c4b680db0412 0x1fbc13f8c0e8923 0x1044354840f1c56 0x10462b3891b1006) (w 0x52c12382491c55 0x15a42ce8411023e 0x124424a876d0c7e 0x2f0408280a90156)) (q (w 0x1f44498804115ba 0x1e6c38287f310a6 0x274c37886d70d2e 0x1c6c6ee88f30f3a) (w 0x21dc06b859f0f4e 0x5b44cb8995056e 0x1c6c6ee88f30c6a 0x21dc2cf87a701ae))) (q (q (w 0x1e7206bc995056e 0x26542ae859f01a6 0x296a0a5c2b710ee 0xadc43b80411c4a) (w 0x91e378893102db 0x21dc4ca855d1201 0x91c3bf4249856e 0x52e0a589970492)) (q (w 0xadc43b855d0c41 0x24c40b686910f46 0x52c2cc8997132a 0xa246ef8b0c8297) (w 0x21dc1908a5b10a6 0x5b64ca80d7056e 0x19042be814b15a1 0x167c3ce84ad13a6)))) (q (q (q (w 0x5b44cb82b710ee 0x23cc3ed80d7132a 0x167c3d3871b1bba 0x52e4ca82b710ee) (w 0x52c43e416d8f96 0x1e744e98c68848f 0x21dc12389970b3e 0x91e4ca80d7056e)) (q (w 0x6da124c2b7173d 0x57c28041b78296 0x2b7408086bf053a 0xa762518767171a) (w 0x372a0afc15f0735 0x2e400e8387149e 0x41404d815f13d2 0x28ec14e89310082))) (q (q (w 0x1e943b786b30f3a 0x1d9c1fb86b70e4e 0x1e9c34b82470946 0x246c2f080d70492) (w 0xadc43b855d036e 0x224c429401d932a 0x34a461140b993d2 0x23ca0afc2b710ee)) (q (w 0x2e4271815f062e 0x91c0db871b003a 0x9243d387a50ede 0x764ca80d70296) (w 0x7600e816d1305 0x157463381cb0321 0xef431c40b9894a 0x140c68686a90172))))) (q (q (q (q (w 0x1dac7118997094a 0x246c4018247003a 0x1bc434b82b710ee 0x1e744e989b10f4e) (w 0x52c12487a50ede 0x762f0899501ae 0x274c0b68c931305 0x265c4ca82490f3a)) (q (w 0x147a05cc14b10fa 0xf3c0b689830aba 0x21dc254850307a6 0x1dbc3ce8a3b056e) (w 0x265406b82490f4a 0x24c20a5c0b9003a 0x214c25585030806 0x740a589970642))) (q (q (w 0x9243d2876f0172 0x2c6c00ec99501ae 0x35e675876c8173 0x77445c82e51745) (w 0x1bc415b88770426 0x12fc676414b9236 0x1e720afc853099a 0x2e44cb859f002a)) (q (w 0x57c4ca82b710ee 0x4a200ac0d712be 0xdfc6e040c38186 0x35e23582990a36) (w 0x30c109828900b1 0x8a46ba81d900f2 0xe9c2428735111e 0xe641cf85750c12)))) (q (q (q (w 0x24c42b3801f12da 0xeac0668397132a 0x2654498856706fe 0x98c30d800480b3) (w 0xc1448abb0426 0x1cd42b380410372 0x3342268423084a 0x1acc02c829912da)) (q (w 0x1e9c3d2871b0de2 0xadc43b859f0082 0x63c0be818510a6 0x24c400a801d02ea) (w 0x22e44ca8c3f12be 0xc6447940038fea 0x303a02cc003000b 0x4ec25a82fb044e))) (q (q (w 0x13d423c83370c7e 0xd0c1a0841b0a2e 0xb94186837311ae 0x1ac247870d0672) (w 0x246c401827d04fe 0x23cc26f88b902ea 0x35605580d48187 0xc5c0618ad30295)) (q (w 0x1bc43cd87050fea 0x60c0bb879d13a6 0x25b402c885301aa 0x159c3d286b301ae) (w 0x5400188f309be 0x1e9c34b801d02ea 0x10405c89970b3e 0x265461f895f1262)))))) (q (q (q (q (q (w 0xd0408785cc802b 0x21dc15a82eb005a 0x22e400188f3002a 0x224a001c0f70fea) (w 0x260c0c28853062a 0xadc43b8005002b 0x7405c89970006 0x319c4984005932a)) (q (w 0x167c3ce89830966 0x265c00182b710ee 0xb52016c9950172 0x7740a581d104b2) (w 0x50409c80b101f6 0x246c40180db0206 0x5dc47986f10dae 0x16634b80d50306))) (q (q (w 0x23cc18b80c310bd 0x1640a181028187 0x35c4b680c301b6 0xb44af89310082) (w 0x1442981770306 0x260c2ae81750bc2 0x1a5c3cd87050e02 0x1e744e987a70de2)) (q (w 0x137c2cf87a50d66 0xadc43b801511e6 0x7405c89970006 0x166466c4005932a) (w 0x1e744c18317005b 0x21dc00a88f30b3e 0x2e44cb8003056e 0x1424a8995003a)))) (q (q (q (w 0x23cc0c387da8007 0xe00e80030326 0x129c3098b67116d 0x5606088b4800b) (w 0x16002801d9326 0x212202cc2791121 0x183c42740b99352 0x18e17580628187)) (q (w 0x1cfc08583251bf5 0x1c6c36589c31c2e 0xba44278a950f4e 0x1b2c00088070186) (w 0x35e30880a681ab 0x440380d5105e 0x213c39c884f0d96 0xe7430b873881ab))) (q (q (w 0x1a24192885309ae 0x1c6c06187cb1576 0x201c4278a950f4e 0x2a6c28a40fb8002) (w 0x116c23784e9064a 0x105423e410b8cce 0x21042758207021f 0x1d942cb86610c5a)) (q (w 0x2102094c667015a 0x36ec38e810b16c2 0x199c11d8611108a 0x201c3d3871b127e) (w 0x1a2442980ad0002 0x21242ae80d30186 0x2a543ce884d01f6 0x20dc06a8851109e))))) (q (q (q (q (w 0x1294633879c81f7 0x2a5441e80d510a2 0x287c28f410b909e 0x4a429885fe8273) (w 0x1b3c15784df015a 0x34c51d81390afa 0x214454a879d0aba 0x213407d810b01aa)) (q (w 0x210207dc84f0186 0x42e3b285970c5a 0x3ee07d8c3f1091 0x213a09cc5671079) (w 0xd1439c413b8c1a 0x19b4684810b0283 0xad409d8853015a 0x213407d882f109e))) (q (q (w 0x279410b410b8186 0x1a24429873903ea 0x3ec417884f05ea 0x440380c3109a) (w 0x2a5207dc10b106e 0x1a3c05c410b8e1e 0x35442880fb0c76 0x213c54a879d13a6)) (q (w 0x1774184858081ab 0x10fc67e40fb8582 0xc7c2d582c11c12 0x14b429483e70bc2) (w 0x20ca0a1c0d51086 0x8640a5c61303ea 0x213c31b814304aa 0x26fc54a41438a52)))) (q (q (q (w 0x20d413688331a82 0x214421483130522 0x50e41b884f0286 0x188c1ac82790bcd) (w 0x5bc06a88430b02 0xafc2ee82bf0bca 0x214418986131066 0x218c3d9415f909e)) (q (w 0x21240af858b0c76 0x107a0a1c84f0286 0x7d42f2816f100a 0x16fc41982bf0bba) (w 0x3ec0a1c143109a 0x201a07dc0d51086 0x1a2442980d905be 0x50c189885101f6))) (q (q (w 0x36606a8843106e 0x111421f81bb032d 0x14b43c182d1074a 0x35442180d31092) (w 0xb044278a950f3a 0x2144387884d0272 0x3ee4278a950626 0x32c062825b1d11)) (q (w 0x210c0fd82d10273 0x50e15f883701aa 0xa244278bc31529 0xafc0a182da82bf) (w 0x57c19283271066 0x20bc41b80fb106a 0x318c2bb40fb81b2 0xc94195812918d2))))))) (q (q (q (q (q (q (w 0x1e9c38d8bc70f86 0x274c31e863b07b2 0x2a5434488530f3a 0x62a0a1c839109e) (w 0x1e9c38d880118d2 0x274c31e863b07b2 0x5b64278a950f3a 0xd54328841b08f9)) (q (w 0xa540b681290cce 0x2124649814306c2 0x1c6c5e387cb015a 0x274c31d857d0f4e) (w 0x214c30988330f3a 0x4a64278a950d12 0x4a4426868f10d5 0x176c41a863b0afa))) (q (q (w 0x1e744e980fb0852 0x213c06c882f152a 0x2c0c28e40d9906e 0xba440386950dc6) (w 0x312c6a08bc71066 0x1e9c378871b0f86 0xa5c4278563152a 0x20dc06c883501f7)) (q (w 0x1ce20a1c84d0bb6 0x50c0b6c82f05ce 0x20ba0a1c84f01b2 0x266c07d883305ce) (w 0x213c54a87a70e36 0x42e085884e81f7 0x20d4085831310a1 0x20dc426814301f6)))) (q (q (q (w 0x16fc41940fb81b2 0x295405c410b85ce 0x1e744e988510c76 0x214a05cc84f152a) (w 0xc4c2a48835065a 0x20dc0af83250172 0x364085882f01f6 0x176c09488348173)) (q (w 0x214405c80fb106e 0x36606c884f02da 0x2e606c80b90971 0x2e206cc3a90be5) (w 0x2c4a05cc84f0c1e 0x18b4315863b1aea 0x82207dc0d51086 0x3ec4e3410b8196))) (q (q (w 0x214c42288330842 0x274c30686110c26 0x210c4278a950f3a 0x11ac71a40fb81aa) (w 0x3ec36588508253 0x210207dc0b906b6 0x2e415a8d090a9a 0x213c0568dbb0296)) (q (w 0x30e06180b90cda 0x81c02f82a10a71 0x28ec3098ded1066 0x3ec4248a950f3a) (w 0x366c42080c3105e 0x181c05c866d16c6 0x17e427862310a2 0x2a422687df1af5))))) (q (q (q (q (w 0x2d840a988070f52 0x198441e84ef059a 0x1084427805f015a 0x30c41780d51086) (w 0x19b45b18d9b1082 0x1f0405c405f8172 0x2f9439c40c3909e 0x30c303805f01a2)) (q (w 0x213c0a0884f0172 0x1844427405f8172 0x213c367805f108a 0x76411f8bf680bf) (w 0x1e9c37880b917da 0x3ec424884f152a 0x4ec429805f109a 0x21c05c405f8e72))) (q (q (w 0x21c02f882e810f 0xa940f5405f909e 0x8fc0cc8bb117c2 0x1e9c3ce86f11476) (w 0x1884043c58f03a2 0x30e18c805e8173 0x2ac24d86e1045d 0x19ec39b86f30912)) (q (w 0x9940de856d0e3e 0x13ec1268b83071a 0x125c1eb8525047e 0x7442ac858f1142) (w 0x28ec37c86d30002 0x1abc38a86eb0e26 0x35614683010e2e 0x264207dcc1d1691)))) (q (q (q (w 0x274c4c180030d1e 0xadc43b8de10f3a 0x2d5a09dc995132e 0x4ec416814185c2) (w 0x5044ca413b932a 0x19e40e8887c8287 0x50c41680031322 0x265415b88771306)) (q (w 0x4ec52d813b1262 0xc841da805e8277 0x158c43e831b11e6 0x21dc41680031322) (w 0x26540a08995056e 0x264438788928283 0x265c6f0882d0006 0x265415b88770282))) (q (q (w 0x265457b82e100be 0x15f4294813a8287 0x274c4af84b30c7e 0xadc43b8de10f3a) (w 0x5044cb89950286 0x3a617980e88277 0x3a607480cb0275 0x1e744e98ca1062d)) (q (w 0xadc43b8de10277 0x3a441680031322 0x3a64ca8141132e 0x20b400187331321) (w 0x23cc3fa88b905c2 0x1e9c38d814301d2 0xadc43b89951bc2 0x3a6203817a8007)))))) (q (q (q (q (q (w 0x5061468593177d 0x15020a1c4c900bd 0x32402f414b85de 0x57e0d2805e8193) (w 0x1d720b6c5910005 0x2184293856109ae 0x2234332873c82ef 0x380426e88750c1e)) (q (w 0x28dc1b1801b0eba 0x6342538861064a 0x1844434846f15c2 0xc6f78867057e) (w 0x6c4e8805e8037 0x17a00dc689057e 0x5f605480c715d2 0x102c0c1c61310ad))) (q (q (w 0x1efa0c5c61110d2 0x18fc111811f0236 0x1c243d982fd05fe 0x62e0c58872823f) (w 0x62c0c7c60d0005 0x62e404885b10e6 0x21b20bbc39d02ed 0xdfc43083830a5a)) (q (w 0x158446341918fc6 0x9f415c875d0b26 0x9dc2e3869d0e0e 0xafc1a28bed0cc2) (w 0x666274824505ca 0x21d402f81910315 0x62e42d831b0632 0x398a0c8c61110e5)))) (q (q (q (w 0x10d415f82e90036 0x4404861310ae 0x1ecc4f841a58e9e 0x21cc43a84b3034a) (w 0x6960c888690316 0x1cc408980750ba9 0x290c19280bd17a6 0xba400d861701ce)) (q (w 0x1c6c0c18869057e 0x2f403041138f4e 0x6c55b8a4303f6 0x183c42b82bf05d2) (w 0x202434480030c26 0x21cc0d288690002 0x290a030c18b0322 0x215c15f82e90036))) (q (q (w 0x18402f80c70c26 0x4404819110d2 0x60a00dc8730316 0x6c433805f01d6) (w 0x2f6344800280c3 0x17c18c885b00c2 0x190c004886880c3 0x1932004c60d0c22)) (q (w 0x2d42d680dd0ba2 0x188416c81130cca 0x63400d8867161a 0x21f4306800300c2) (w 0x19942d6826a81d7 0x3ac2b085270eba 0x1834001862310c2 0x3742e8886481d7))))) (q (q (q (q (w 0x2d42d688550982 0x634586862105b2 0x219c075845102ee 0x183400180610036) (w 0x1c6c12040b590fa 0x188416c87a70a92 0x2184307855b161a 0x18443e80b510da)) (q (w 0x21a205ac60d0006 0x2f4c40488570ec6 0x380401080c10c22 0x2d603080b510ea) (w 0x156c14d803d0c41 0x111c432403d9662 0x21b43a18b0b0a5e 0x1f1c6c38861007a))) (q (q (w 0x6141b483970842 0x13a4352880901a2 0x108430b846b0ff2 0xc7c05a801b10ce) (w 0xbe41ad8061026e 0xca4195832510ea 0x215c15f832d0006 0x2ee201ecaff064e)) (q (w 0x202423180a9030a 0x185c23584e9003e 0x125430888690842 0x1c544e986290c7a) (w 0xc42b803d0e26 0x219c192832d064e 0x21d405a80610036 0x11ac2f7869e807b)))) (q (q (q (w 0xbf443482210842 0xafc24a860f0c22 0x1c144e988570c7a 0x219c38887130c26) (w 0xf443a80b50036 0x32c4e1818281bb 0xf406e8af51012 0xf6030801b10ce)) (q (w 0x219c06ec46b15fd 0x131c00480b50036 0x6c43380b5007a 0x18bc61b8afe8013) (w 0x6c4338859031e 0x2600488590582 0x112c01ecacd06f1 0x3ae2368afe816b))) (q (q (w 0x183400180ad07fd 0x218457e875d0c1e 0x13743b7861310ae 0x61c31e8a110f6e) (w 0x21d40758809095a 0x184004885b0636 0x219c06e801b10ce 0x135c00140dd8036)) (q (w 0xe746dd878281d7 0x19b400d886709ae 0x44e056800910b6 0x116426e8c5b0e0d) (w 0x2fb45e881fd07fe 0x1dbc17282bf068a 0x18ec30987b710ae 0x2b4089886d0b32)))))))) (q (q (q (q (q (q (q (w 0x21d418b80610c1e 0x2442d866d0636 0x18441d0886882ef 0x44c43685990ab6) (w 0x37418d8875062e 0x32c004886110b6 0x6c43381771012 0x202200dc18f0c1e)) (q (w 0x164c0cc840b198e 0x184400188690306 0x6c3ae88610c1a 0x216c18d831710ea) (w 0x2643980610012 0x23ba00dc0cd00bd 0x10dc42d40618126 0x16f447640dd91de))) (q (q (w 0x132c6bb41138512 0x141c2fc4177897a 0x16940f185a50942 0x21e40a688e88317) (w 0x53647788d90fae 0x196a0c5c5d10315 0x188c250818b0ba2 0x12f426587aa8317)) (q (w 0x64444285168323 0x66631184a10316 0xcd40d2c46f0b9d 0x128439e81990002) (w 0xc840d841998c46 0x131c238851702ca 0x596250819907da 0xfb40ccc423138d)))) (q (q (q (w 0x1e620dbc623135a 0x19f40db83ed060e 0x594250818b0b66 0x6dc32683ec836f) (w 0x145a0dbc18b0942 0x6dc23881ab02fe 0x5fe0b2818b0942 0x145c0bbc61b02ed)) (q (w 0x419a846f0356 0x128439e818b02fe 0x1f620b2c1650c46 0x59447786230942) (w 0xc4c3f2812e82cb 0x12840b2865e825f 0xc8409741658c46 0x108c2fb866102d6))) (q (q (w 0x143c23980d90f32 0x1284311850d174a 0x59420a818b0cfa 0x10540c5867d04d2) (w 0x1cf40b280750a1a 0x1cf41e886230942 0x241206cc4a10c46 0x69406c412f8c1e)) (q (w 0x1cf40b2841b0d92 0x78a06cc6230942 0x135a0b2c0d90a0a 0x44007837b025e) (w 0x36427381650b66 0x3c07c40d98316 0x128439e84e70022 0x3e62d9818b0c46))))) (q (q (q (q (w 0x12f428a86ab1109 0x188c2508c9509ce 0x3e607c860f01b2 0x4be07c84bd03c5) (w 0x5da0b2c0f903c5 0xdec1be80d908c2 0x62c0978011001e 0x59431184a10e7a)) (q (w 0x13a430d8d7681b3 0x9ac0c5812f01b2 0x36631180f90942 0x3e406c84cb03c5) (w 0x11c41e540d98636 0x88c05d40f9898e 0x148205dc2fd05fe 0x1544436412f8b0e))) (q (q (w 0x15745ae41658a86 0x5de34488e882d7 0x5fe448846f0d75 0xc0c5c60d00c1) (w 0x3ca06cc31b01b2 0x2860b180a1003e 0x2372079c1ef038d 0x18b42c84163884e)) (q (w 0x137c0308d10834b 0x1e1447841b78bc2 0x85e261805e83c7 0x271a10cc2c70c65) (w 0xca114c4230c4e 0x212c1c884770c4a 0x19cc06c891d0b5a 0x2f447785d91326)))) (q (q (q (w 0x63c4054033831e 0x1eea019c0330477 0x8642ba86a1018a 0x18dc2968e830d1a) (w 0x8666de84230006 0x1fc2120c18f0dfd 0x1a7c28a841f03f2 0x7e6337846b0bee)) (q (w 0x12b40c386c50c81 0x2a406680d100be 0x3a0a066c44908c6 0x7e4066844305ca) (w 0x121c0a988290082 0xe74120860b0376 0x23bc00180330432 0x15f42ec892d017a))) (q (q (w 0x63c41d8dbd0846 0x8661b8844283f3 0x54c41480410199 0x24b461b81bb090e) (w 0x90410c87d30846 0x36f40fc81b70bea 0x2f447780330afa 0xce0c7883b0bb2)) (q (w 0x14a205ec1ff0af5 0x8ec0c7883b0066 0x3361798e168067 0x63c41d80331101) (w 0x5600a88d28067 0x32c4ad80a914a5 0x32c4ad84b313e2 0x264c4e180c700be)))))) (q (q (q (q (q (w 0x311c26d418f9cfa 0xd6c0ddc1c50a7a 0x7160498003036e 0x234a0fcc89300bd) (w 0x176c43e805f003a 0x1f54279401d9126 0x25c23783028433 0x105423e84eb033e)) (q (w 0x6946e48dbf033f 0x6dc30e80ad0376 0xc45a88d3000a 0x63c2ed835b0126) (w 0x864065895b0152 0x13cc449805f10fa 0x6ee1938e2e800b 0x16002831711dd))) (q (q (w 0x3ca10cc1bb1a75 0x86417e88730442 0x1eb43dc87050e36 0x23bc4ad81bb13e2) (w 0x234c16883170196 0x264c449805f0bb6 0x63c45a82c310fa 0x162798005131a)) (q (w 0x16002818f0149 0x34ea079c0cb1c19 0x17c4c984b313ae 0xc9c4c6889310fa) (w 0x288c0c788ef116a 0x234c00282f30f96 0x345c55941bb8bb6 0x12cc72d42199326)))) (q (q (q (w 0x263468887ea8477 0x178414b82188483 0x18ac0cf89048433 0x26340d280ad038a) (w 0x234c10c8d110c3a 0x22d42ed887d003a 0xc4778a23031e 0x6ec00282f300c2)) (q (w 0x18b46ff81c4833f 0x86430e898d1b7e 0x288c0c788b505f2 0xbcc030800311de) (w 0x67c0dd897f000a 0x1b4449642479326 0x19043d987790493 0x288c4c9823b0afa))) (q (q (w 0x234c0cf81bb12fe 0x36fa0cfc005048e 0xc4c68d11034a 0x6ee698892c834b) (w 0x11220cfc87d033d 0x8ee21184710976 0xbcc477818f0039 0x256c065823b000a)) (q (w 0xfbc2944247833e 0x18740e24255848e 0x96645a862b038b 0x96448287c50389) (w 0x742388219131a 0x176c43e88d304aa 0x67c4ad80cb048e 0xbcc03088ef0006))))) (q (q (q (q (w 0x63c45a80051446 0xa2427b8300800b 0x63e31285f8803b 0xa24069871306c1) (w 0x1043a68e24833f 0x2acc45a41c591de 0x20ec661421991de 0x102c4574247925a)) (q (w 0x1844309800312c6 0x13a400142558c1a 0x96e333800284b3 0x2b74082809b0d0d) (w 0x840fc42698082 0x1a24001866704d7 0x2cc4033426d87da 0x2572136c95504da))) (q (q (w 0x19941f6427f90fa 0x256c136827e852b 0x114c667829e84db 0x1e8417782c903da) (w 0x1a2400186131152 0x9b440e895b0d9a 0x199c1fe895c84ff 0x224c02f83ed0cca)) (q (w 0x9fc68c86890006 0x1d8c69d429b92b6 0x1ee4308871b12a2 0x1f430988a90c76) (w 0x219c136881d12ba 0x256c14d806704fe 0x183c05c405780ae 0x1554344861306ba)))) (q (q (q (w 0x22a203ec05712aa 0x9fe03e886701ae 0x9fc40e86750c8d 0x155434480030c26) (w 0x9fe02b829112aa 0x209214dc32100bd 0x9fc3448003013a 0x1f602b807d10ce)) (q (w 0x29c40e82950139 0x15c34480030c22 0xa04ec07d00ce 0x2fea13fc689052a) (w 0xc544ae409d813a 0x19c04e886704fe 0x256c02b895500fa 0x1a8c113801880af))) (q (q (w 0x318c5e385fb0aee 0x15a00cc3690302 0x52c13340579102 0x276188805e80fb) (w 0x20042bb85830031 0xd8419483011a7e 0xf0c0da40198522 0x2b344e38c72836b)) (q (w 0x10843c1862d1b86 0x136c05684d7073a 0xcc101880b0bb2 0xe0c579820c8067) (w 0x99e4bf892d1076 0x5240a780511031 0x53e61b839c8293 0x19f213fc3a90005))))))) (q (q (q (q (w 0xa14ac3230b4e 0xcac24e429d89ce 0x69e0d3805e853f 0x17ac2038593125d) (w 0x3640e042a18be2 0x1b6238806c8383 0x21ca152c3bf0fbd 0x181461742b78c26)) (q (w 0xb2602b88e2858f 0x344a16cc6dd1075 0xafc2ef42e18026 0x7a612e81e885df) (w 0xf2212ec5a50e49 0x24c01c42f98c0a 0xbee17387ec8073 0x1732183c4250fc9))) (q (q (w 0x154c017414b8296 0xc263178002805f 0xa188c62b0005 0x199400143198c5a) (w 0xcae33680028643 0xa196c34d0005 0x2b400143378cb2 0xce62e88002815b)) (q (w 0xa1a1c5d70005 0xcfc0014345868a 0xd362408002867f 0xa1acc4ed0005) (w 0xd4c001435586aa 0xd1e1a3800286a7 0xa1a4c3490005 0xd3c001435186a2)))) (q (q (q (w 0xdc623f8002869f 0xa122c2450005 0x1984001438d89d6 0xe6e32e80028733) (w 0xa1d2c65f0005 0x198c00143a98cb6 0xeae268805e8007 0x17a063c0c700bd)) (q (w 0x66c02f43bd897e 0x17e0a8805e8337 0x172098c1370261 0x4dc067405d826e) (w 0x54609b81b0819f 0x6ca0d8c13709a9 0x4dc18f41b3826e 0xc7e30d80ac826f))) (q (q (w 0x11f21dfc5090c05 0x66c03c43c9861e 0x23720cdc5150d56 0x9641ce43cb8862) (w 0xf3e1b883a908aa 0xf4621084471c25 0x113a1e9c4950059 0xe6a064c0c90286)) (q (w 0x4c418543d9865a 0xfbe25d8a3887cf 0x1084235825908c5 0xffe056845487ef) (w 0x162c2ad87e10c41 0x102e474838311de 0x104624586710a3d 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,1126030763626053758),(2,10268639276),(3,14942159955973048942596),(4,1376296),(5,911160443089542837006366154793),(6,57430765657768411509448807),(7,128657491853459),(8,128657491853475),(9,16107511920),(10,56221765789939017529696285),(11,802269773363694759718796132377),(12,3568527589382517885847540987154165152860151814),(13,14295408668),(14,279804977834438360323462602781),(15,990910129816895584),(16,4612231007312975994905),(17,31435797881070761627820037),(19,212945636025510547506212257796),(20,12281905192),(21,179227241136199),(22,1878069770868981805),(23,6003848280394318659732448968122391),(24,84628238598039886771691528),(25,1031441420710125609),(28,65975060070425),(30,137453047947410),(33,9740205143287027277828),(34,37783101282031964329943072),(36,14228750533),(37,11275534473),(39,37783101264017565820493849),(42,3300651863962746514136990435403236947538280452),(43,14227767361),(44,1076465325107781728),(45,1134975283939385449),(46,112159648751645),(47,8117288053044910587932),(48,12885942392),(49,106115154387046),(50,1585320401322631191),(51,131955623403632),(52,7121204404911485362199),(53,1823983139865886726),(54,990909029164458080),(57,1661881593176129561),(58,1630311),(60,11678236816),(62,12282306662),(63,29015916919841163728584713),(64,968378385838825619),(65,9297978736455878959163),(66,100065759666200),(67,62642425164782221028437763178713423913),(68,479135186863247045510128742782848100204550),(69,1062181872851422762905601449992),(70,7047484991408358826129),(71,55617118570335098304102545),(73,8523808833),(75,9445732883617782431840),(76,72844274606351017906864224),(78,1531932),(79,100615515480088),(80,66498779211523657947078752),(81,117658147291287),(82,12214796391),(83,100616656592982),(86,132507191197798),(87,1531274456545337363),(90,9224344931486370267282),(91,297096611490441260397041434127500537899092944210755590),(92,20937795384982467257728696926161182761),(93,52174348958162770623602810949646548998),(94,75566645439072126056595623),(95,1139527813981954144),(96,4612122903329330618397),(97,1581084),(99,10268876828),(100,7969952814325564178460),(102,12953264275),(103,954846693886672925),(105,15385147564608570368041),(106,18777394204012222819145922218060619782),(107,100616656593017),(108,16980516960),(110,9298023796643555967004),(112,999917878961709203),(113,100615985504321),(116,309519165813108849076842373161),(117,132504439734374),(118,36574175502952481117708329),(119,819742003801809042),(120,963857191877664914),(121,117110337642616),(122,963870386419851410),(124,76473192148753621816909920),(125,97020466474680590499651632),(127,12986944728738130288669),(131,117110337642592),(132,63144820480375836908478657478915235846),(133,117110941868185),(134,106115154387097),(135,633898146676459623464479490092),(137,1080969466973888553),(138,972878135094853780),(143,69787005307709456578448478292907524102),(145,7084410014100092207265),(146,12987070831176427577376),(147,12282306708),(148,8191322759757196058720),(149,37783396429922298933616672),(150,120409073926299),(151,13134563722822712401956),(152,981871590588432413),(153,8191327264456335106151),(154,122608030015634),(155,1135012671696248861),(156,117108861214785),(157,207270894870641),(158,1441187618577834029),(159,105565331071040),(160,111225787599524400567001129),(161,121510329843740),(163,34155881029262267035975700),(164,3166850113202586542088909032765238270226497542),(165,101167352062054),(166,2821354637036377812582371508803066949531836436),(167,137453249290418),(168,7084274890716094791709),(169,120960709206169),(170,783719254499467401),(172,4612194978515957162009),(173,16107864176),(174,137453383622839),(175,88520954478620),(177,105560163524672),(178,1026913082138239079),(179,122607426191521),(180,75566055071195379098968215),(181,92367097765989),(182,77380476912861037133086816),(187,125357211508836),(189,37783101295542764218720297),(190,102764340042021911298482249),(191,64986551989824697419333728),(193,100066833408040),(197,1572991),(199,9445818464107209785441),(200,9335106465118758371392),(203,9224371956933029675186),(204,137453652058295),(205,77379443800615671177150492),(206,106114550341785),(207,37782769240623793949745193),(208,106113677910112),(209,1026938926835900512),(210,71633503932166888189853740),(211,95668316930076),(212,869291496448401544),(213,88520954880096),(214,106113677860960),(215,106113677795424),(216,8154442781860312129565),(217,5940563244048148340765),(218,132506520821965),(219,141303418388576),(221,4612226512511858122837),(223,15369257106),(224,1139527262078369888),(225,137453047701667),(226,3894532165182554032576501414961177),(233,13134550210373489074181),(235,37782658542144952042070041),(237,8412580081103282741285),(238,163424709428498568361369796612),(239,16980599013),(240,106115624263846),(241,1135023667216056444),(243,14020660528482567585837),(244,1324114368425951271),(245,10847144912193109418018),(247,92919941062758),(249,96218610196582),(250,100616656707686),(252,360476),(253,100616522457190),(254,100617059360870),(255,100067035119783),(256,783718705347706983),(259,132507057627180),(260,12953510036),(267,121510733455388),(268,58035154519360962029903920),(269,101166412513432),(270,10330320812410021240840),(276,139102919499959),(277,250085953230210760012963512345),(278,125358687854692),(280,1058443780108345388),(281,837765199679471661),(282,131403116503085),(283,1053944579064422445),(284,1053944578863022125),(285,986405426651365472),(287,10920981453922304860198),(288,71333117264268290325086304),(290,141300197212256),(291,564538441273669854351606521897),(292,13134622271816891801641),(293,117108861214840),(297,11879669804),(298,1026926828181200996),(299,27808430090397065503047700),(300,122609975935072),(301,141303418437728),(302,1139543212647858278),(307,564536929673601396509862314020),(308,46524724320453537526805144162753781776),(309,4612231007312976117785),(310,8412670106916408885273),(311,1085497816954929196),(313,1135037413527871533),(314,1896077572308312105),(317,71938096822548198619160678),(319,141304223744096),(321,39553092423020900418542651787701926753215331934214),(323,34155733486834876093374489),(329,111225344855152483302219793),(330,8744788135109963817004),(332,990910129817288800),(333,2072604),(334,122610244370528),(335,1414166021081915421),(336,911200035410135217762245935149),(337,1004424227301081185),(338,1067470223769706658),(340,106114751733804),(341,1153054011597127761),(342,1085468126852464684),(343,132504104607788),(344,16912924796),(347,11274739752),(349,8855234388183416438829),(350,16778977427),(355,1130528865292820628),(356,14228652116),(358,132504104607902),(364,15301681193),(367,117110539100313),(368,131956697071721),(369,83571004325912),(374,7121298996998347890838),(375,104465886945382),(380,117112149827753),(381,1085468126852743270),(384,1441205211434975261),(385,14362279991),(386,4612140935321771122733),(387,1026941675615387795),(388,16845856894),(391,132507057872940),(392,16846250110),(394,563016480653156393),(395,1581100),(396,16846119038),(398,4612172457770383605780),(399,132507191197783),(400,141304224686206),(401,130307497500716),(405,141303418986622),(406,105015911309438),(410,1245208),(411,131406606360702),(412,132507192090750),(413,563016480653385773),(414,1080989263015518311),(415,106115691405438),(416,106115691372688),(417,132507191599230),(418,106115691372670),(419,106115691307134),(420,106115691176062),(421,14362787960),(422,131403384602726),(423,105015911243902),(424,105015911112830),(425,105015642808446),(426,105015642677374),(428,122610245099646),(430,34156213156239381232984105),(435,968374535467466848),(439,100616656568422),(440,131407411134566),(444,13221773458),(445,13355991186),(446,14161297554),(450,4739062180264293245549874890880678384057319428),(454,122606217838688),(455,1711436585461579821),(457,131403519107230),(458,15302492357),(460,1153052361390276734),(461,1153058959533785214),(462,1753287),(463,15973531750),(464,534855084593068141946407288933),(466,1153058958460043390),(467,13288915046),(468,1153058959534047358),(469,121510330736668),(470,1878069771338784853),(472,933462406960855731945949306888),(473,7084112729789736591424),(474,36574175475913289288097817),(475,77380144776890474221011040),(476,130856246362214),(477,89464975092333711976595481),(478,121510732496924),(479,77380144848951917355073632),(482,14698168466),(483,15771910290),(484,77380144857965713075453996),(485,31903764078548770587271433548802064409),(486,475399504041582486403028328473),(487,77380476885810302310727776),(488,8744783632614144270549),(489,1878122549037801517),(490,89464311009550906924777497),(491,881503981245039526144649830436),(492,9445858996500567613566),(493,563009331210444826),(494,128452353245149422426816524),(495,4612149944720518651945),(498,105563317854232),(499,5071142200200922347499324775219229),(500,15302434957),(502,17181605972),(503,986407079945338976),(504,7464206539726112064183526400270375),(505,163424709612943488351884935172),(506,1783450743219552262),(507,968391027940376672),(508,131955422757008),(509,1126028564334477490),(510,563016480854908957),(511,1085476372988543078),(514,14020088508101597437981),(516,12986944727637813633041),(517,68915855830770248959205440),(518,34155881083312061513179161),(519,89464347776934416151158801),(520,484579372508107795608257382599525314723846),(521,12396716473473078755344),(522,132505178579040),(523,1126017017113362601),(525,132505178087520),(526,114912656490593),(527,15973269606),(533,16779010195),(534,77379443800611274406346848),(539,76169410730434827995389980),(540,8855504637150434525229),(541,563016480854909013),(542,131952670613609),(554,130855172620390),(558,9445818464105128927276),(559,106114214813844),(562,1080995317913337959),(563,8191327264457341788313),(565,119311441764448),(567,119311441272928),(568,119311307055200),(570,119311374155873),(573,1585320401255923744),(574,77380144857966262831267884),(578,132507191599206),(580,1751925545827958790),(581,1765436344710070278),(582,8818106679316242563120),(591,1531273906789842973),(600,1531279404348055581),(603,12953509909),(605,121510733455456),(610,121510330736736),(611,139103053717600),(613,139103053652064),(617,131404995551334),(620,9298154428528259072029),(623,141303418986592),(626,7896035226495378194534),(632,1711436585126076445),(636,132503030710316),(638,1328587180855132166),(643,122610379268192),(645,122609573568608),(648,16912449591),(649,9445732885817342951520),(650,9445732885817342558304),(651,9445732885816805687392),(652,1157563658807017569),(665,990909027352518752),(666,117110941622368),(667,130854165962854),(669,828762947891388518),(671,9298226494919463764013),(675,13134568225872583958569),(678,132506923090022),(679,125352446599271),(690,12282167320),(693,7896035226496384942232),(695,8117526766915173908577),(699,262470491963644309505084358662),(700,1058461373099720867),(704,1126017017113288806),(708,8053506088),(714,1071974371340607590),(720,125356540371044),(725,9298240007368015970349),(728,132507057823788),(730,72844569857852184036704358),(731,131403116462125),(733,21542936680),(736,125908377247788),(737,96720264184121595426742297),(738,15772459052),(740,9445818464107209498668),(741,544997681681211424),(743,1753191),(745,16107044949),(746,828762947690086502),(749,1531948),(750,7010591510958326489190),(753,138552827412601),(761,9445872513899808071776),(772,132506923352166),(779,118210252169369),(788,3449113),(792,1080995318114664551),(801,16980598910),(802,1080995317913362535),(804,1026937276159164516),(807,89070643593281),(809,7084238822330750910504),(810,132503030800542),(811,7969952822022749978770),(820,9335119974268373172288),(821,37783359518419753676144669),(826,4464580493529634439193),(827,215421515808933400127878594564),(828,36574175336301700571234329),(830,1053962173263577153),(831,14499438098204019703812),(832,14647012050793696116740),(833,11745296521),(834,2804112281281264459785),(836,1040449),(837,53171270007002193249724695823788646406),(841,3514709),(843,3547417),(846,64986884076261718724296848),(851,129661279064764051601522700),(852,262470491963644302907209203716),(853,9445732885817342435424),(854,106114751733918),(855,3481969),(856,16107618416),(857,3514697),(858,999917329072046176),(860,954868686333870134),(861,534855083523274103454310801556),(862,7010587004609315938406),(864,13288464486),(867,1337586683192983560),(869,16979066908),(870,11342651539),(874,8634071639123921993782),(875,3547421),(876,30528771529028902909714457),(877,64079820709081188481671212),(878,125352446599209),(879,3449161),(883,1441187618846138397),(885,3449129),(886,4612140928722016641049),(888,3547433),(890,3219755),(892,3416365),(893,3547437),(894,563016481123401820),(895,1466488),(896,3383607),(897,633897843854618836906311549024),(898,3383611),(901,106115086336028),(909,3547457),(912,1085496715027357792),(913,3252549),(915,3252551),(916,208922041360492),(918,130848729391143),(919,968391027805913181),(921,11806425149668885504025),(925,125355198398564),(928,107598567364772951415431209),(930,72844901930778955745706080),(932,563009331411796000),(933,111225787599531549472981037),(934,10957928986918277980201),(935,3449173),(937,37782769240634789804220445),(939,64987621946024667106189460),(940,16778961043),(941,117658617004118),(942,16107044904),(943,963886878691082305),(944,105563989098560),(948,563012082606645289),(951,3514721),(952,10872832120),(953,77380144785897674012991584),(955,1878060425221546020),(956,3449189),(957,1715930838636208196),(960,116558433681473),(961,132506520862933),(963,4612231016109606019113),(964,563016481458946093),(965,65977476358213),(968,138549337931900),(969,1085493419110473824),(970,2292179711696774761222180664901661),(975,1085473624411103334),(981,1053962173263904832),(983,963863239258193974),(984,76169411023216640181608493),(990,8892159401528294359193),(996,7969952812676766965910),(997,16175112236),(998,2292162378419719047779151960711200),(999,9445818464105330450590),(1001,15973662822),(1002,12349366420),(1006,77380144785897670455730272),(1011,13134626775416519172169),(1012,1153060609002873052),(1016,106114550341728),(1022,104465886945401),(1026,72846599040244785240850534),(1031,4612194985665668907088),(1034,1130524467246309524),(1036,2150123604822501335320604474130436),(1037,563007134804320297),(1040,9445732883617581105248),(1048,128657491853511),(1053,125352379490345),(1055,1126020867551830112),(1059,1711436584656273453),(1071,89464237222574612355031048),(1085,14610114067294798987270),(1086,2072620),(1087,12214804552),(1088,1876180),(1095,14295916706),(1096,95668317397088),(1104,111225344823623436009480237),(1123,4612194985665668907056),(1150,12953026680),(1152,13134568226422339772457),(1154,128657491853432),(1156,117659959230488),(1158,99136086609449551411879961),(1238,864796144299327633),(1239,9297983260952133558396),(1240,3416405),(1242,7896035226495780937880),(1244,3481957),(1246,31434469602905265302405128),(1249,12282175636),(1251,16778936503),(1254,14295687321),(1257,3416445),(1268,12987070831177568092189),(1274,279796514172965306069961351188),(1275,999917878962200774),(1277,137453652058290),(1278,309519165960714329613159235613),(1281,1135035763589218428),(1283,3449209),(1285,14161477780),(1297,101715094208552),(1298,101715093749800),(1307,4464621025928092917792),(1308,990912329042010260),(1309,3416421),(1313,65289927187904619238072468),(1316,869295345141883030),(1322,208915598712877),(1323,544992733878943776),(1330,1153060609606656197),(1332,131955757621360),(1340,1603340847951945795),(1343,1414166021082112026),(1344,563009333223923780),(1345,37782326356633139330547744),(1346,206716306792489),(1366,32644797613767974040444964),(1369,4612172442925231693872),(1371,7932928714643804045465),(1373,1441187619047579689),(1379,3514649),(1380,3088665),(1381,4464580457792821968916),(1382,16778936483),(1383,119859250946199),(1386,855785096552456355),(1388,9445818463005819019433),(1390,10330505466592283009044),(1391,84628386370159656615223316),(1393,12544240884268099248148),(1402,1441187619047448601),(1410,4464621029774571446304),(1412,4464440864347859001376),(1414,4464580493529634439197),(1424,500914421643819637894367853433639535886352),(1426,16845832340),(1429,4464580475936106160160),(1432,68727597834341),(1433,99135643833548586854195208),(1434,2398292919958219440136),(1435,208915598680093),(1441,10330568524683177787400),(1445,1080989263283986477),(1449,117659958976598),(1450,14362787961),(1458,8191327264457341984921),(1461,1130507972424163494),(1463,7932955736791659724959),(1466,1080989263015518249),(1468,16912900220),(1473,90673421170501635002310673),(1475,105015307264163),(1477,36574175336292354722398233),(1479,16979525696),(1481,1053967671761666148),(1494,31435797881084508140503048),(1495,693303852728554641983300378632),(1501,13134590746069945851940),(1502,1585381974309847072),(1504,10330361346456203501573),(1506,1157564200911765568),(1507,1441187618846269481),(1508,1441187618846138393),(1510,58032903741820955915370516),(1513,1441205211435089949),(1514,12987016787981905403921),(1520,13134568226422339739683),(1523,117660630065216),(1527,138550679928953),(1530,12214804547),(1533,116560447348820),(1534,267425577257171164430682325012),(1535,9482653343878499565664),(1540,1441187617638129681),(1542,864746659497156672),(1544,12544650716782462148672),(1545,37783101313542316703850521),(1548,131953610137712),(1551,963870936913961112),(1553,1441205211434975257),(1554,11806353092075116109849),(1559,1026939476592181396),(1560,89464679944441726964629529),(1561,250085952602926880966257614870),(1562,7121271975400315183248),(1563,137453383622834),(1565,3984965149814021595204),(1568,8321974316),(1578,4612172460519766851664),(1579,4612172460518827106333),(1581,12987070831177568067609),(1587,1878056576125411401),(1610,1139543212782469240),(1611,89070710726776),(1619,1466422),(1625,563009332753702937),(1628,4612172460518826811417),(1630,828762948092846143),(1633,37782769240638638900453421),(1635,37783101313559911037378585),(1637,941353489002733713),(1638,1076461477823897769),(1644,229256563884124),(1648,13134568225872584187940),(1649,116006530498644),(1650,131955422699664),(1652,37783101264007119117721625),(1653,16175161573),(1656,13134568225872584286281),(1663,563006585048506409),(1667,12214853686),(1668,1153054011731583152),(1672,1157494381520748640),(1675,1135039062794502253),(1681,37782916796572980434305056),(1683,4612172460517820334109),(1686,11806353092076055748637),(1688,4612194980717128228937),(1691,544997681681383465),(1693,1441214007528112169),(1697,131956697145449),(1699,1139539363417989240),(1703,9335106465120168443968),(1706,11806425167262682292249),(1712,131949516365865),(1714,128657491853384),(1722,1053968221517553861),(1723,1053962173935091798),(1750,1153054011731837073),(1756,175934678769696),(1758,1085497817693896824),(1759,1085497816954896428),(1766,68727597760604),(1774,1441187617906696224),(1778,864780199165861952),(1779,36573843402994765124673565),(1785,12986998773583396315168),(1786,13909313446075121041416),(1795,15302287460),(1796,12550865044),(1798,12349243512),(1803,12349284499),(1808,12544240884268099280916),(1821,1135008819244875816),(1825,59156690237917128825461407159616364585),(1828,92366024007753),(1833,12544168813476163264525),(1836,828762948562657443),(1852,1441214007527841809),(1854,16979525676),(1857,12214853752),(1861,8412688192240398573716),(1862,1026939476591968409),(1869,37783101282017119312257049),(1870,1080981019430133872),(1872,31435797845041965414219784),(1874,1026939476591673491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf72213c60d1209 0x166c25580530702 0xfc145808a80a7 0x22e0b88168807f) (w 0x5a62d984190bfd 0xc440b8c831073d 0x1b64414428b8632 0xf764bf892d10e6)) (q (w 0x20a220cc4d90185 0x15f430689931966 0xfb417980d90186 0x2204139442989be) (w 0x10c61a283a484e7 0x4da0d1c1a301e9 0xc445c94435865a 0x19f43d5443f8632))) (q (q (w 0x111612d83a88887 0x96c145816d02e1 0x141c0b987ce82e3 0x1362223c3a90736) (w 0x1e2224c0c31d1a 0x1221a3c349068e 0x12629f852d020e 0x23ba225c60d0159)) (q (w 0x2b2227c8290002 0x183c05644538c3a 0x9b222dc60d08b3 0x20a4477844f0976) (w 0xc5c22d8905000a 0x9b62b883eb0b62 0xfac2b880d90092 0x9b43c9853e8093)))) (q (q (q (w 0x9b62b880d907d6 0xf1220cc4190885 0x10aa1e2c0cf0faa 0x1241368419090e) (w 0xf1406c83eb0ae2 0x1241368419077a 0x1262b880d907d6 0x113a136cdb90749)) (q (w 0x110c25d83ed08b6 0xef62b885f507d6 0x116c03084531169 0xef602483bd05d2) (w 0x44007837d0cad 0xf1625d84710196 0xef422d82e50149 0x10a405644198092))) (q (q (w 0x106602483bd0832 0x12ec36a86131209 0x1241de82e50832 0x5c2024c3eb0ae2) (w 0xfac25d8049084e 0xf1a1dec60902e3 0x107c1ce84210386 0x5c42b98049077a)) (q (w 0x5c60b885730eb2 0x30c18b827309b1 0x5c60b883eb01b2 0x5c20e1c6191a0d) (w 0xa405242738c2a 0x5c424a83df077b 0xea21e3c0d91326 0x121c24181b70092))))) (q (q (q (q (w 0x9ce13980608833 0xf1c6df44198832 0xf1e20c8dbd12fe 0xa2410681d9079d) (w 0xf3e1ef82d903a2 0x6dc1e7844710e5 0xfac48285710ae6 0x18fc3dc86f104e6)) (q (w 0x25fc6df83c711de 0x3644c984191b7a 0x1844139c57d092a 0xf3e12c83a8878f) (w 0xf1c12d844710d2 0x1ad220cc5710ae6 0x106429f441f84b2 0x1d6a20cc0d907d6))) (q (q (w 0x44007841f0c22 0x1064213c30f1062 0x106625d827307d6 0x9cc25d83eb084d) (w 0x5c455d88e4884f 0x9641928cd90e26 0x15f424a83a90736 0x14fc2b8857304b6)) (q (w 0xf1c30780d907d6 0x5c61398419084e 0x15cc2b883cf0bc5 0xfac25d81711406) (w 0x5c613980d904b6 0x156c20cc3831875 0x109e497898112ba 0x125420cc41907d9)))) (q (q (q (w 0x5c60b8825b0afa 0x10a618c83111ac9 0x1241e786111245 0x5c412d83eb0852) (w 0x111c430417184e6 0x156c36e80ad0516 0x9cc1f581710a9e 0xf3c116417184b6)) (q (w 0x5c421f827304b6 0x35da0b8c04907d6 0x183c0b643c7878e 0x5b6139825b090e) (w 0x5bc221834501dd 0x1184234846f0732 0x3be007883104b2 0x44007837d078e))) (q (q (w 0x5c42d1804902da 0xe6a024c25b07d6 0x6140a1416d86a6 0xc6418880ee82df) (w 0x402b41718c0a 0x124306827286fb 0x3bc1f085f884e7 0xf3c30283190622)) (q (w 0x9cc12d861112d6 0x264c30680d91326 0x3644c9844b01b2 0xf8612c8096878f) (w 0x3644c9860f078d 0x10a617788b687d7 0x1d7200bc0170a45 0x111e0c285c31bba)))))) (q (q (q (q (q (w 0x1d72225c6dd1655 0x2f4c1b080d90522 0x114e2368c2e889f 0xdca1e8c46b07a1) (w 0xe6a22dc345048a 0xaea230c0ad0656 0x11841cd8373069a 0xbb40fd89ae8577)) (q (w 0xbb61a282bf03c2 0xc441cf83cf0739 0x11ce29485ab06e2 0xdc418880bd08a9) (w 0x11de056839a817b 0x3ee14880fb1aa9 0xb844bf85571259 0x13c4c642e19a86))) (q (q (w 0x9c41cd404f9326 0xb0430382330b6e 0x64c0b742338586 0x5be1ad80010592) (w 0x193a041c08311a9 0x11fe07b82c50586 0x14a240c2590749 0x2b41d440538806)) (q (w 0x2f045648620890f 0x12464e188b6891f 0x119e237838d08cd 0x184430980a7116d) (w 0xd1c1458460892f 0xd141cd4461815a 0x12860568002893b 0x128e063801b0c91)))) (q (q (q (w 0x182a25aca37124d 0x21f44c044b98c86 0x12fe309897e897b 0x1c6c06b8d3b10d9) (w 0x15c259863d0f72 0x130e1ad83250c92 0x7e426186170459 0xd6c324897f097a)) (q (w 0x25fa261c97f0b42 0x183c15644c98b42 0x106c23783e0899b 0x2f4c03c825b1122) (w 0x258c30b832506a6 0x1ee438d80e30c22 0x13240fc84b30c7a 0x19240bb84c312fa))) (q (q (w 0x25fc25e835b00ae 0x1cba0bbc9cd00af 0x3445658dcd0152 0xf8630683f70dba) (w 0x614010861112c6 0x21b44bf8057097a 0x13240fc81771046 0x396412981c682ef)) (q (w 0xb9c093813903da 0x25fc2d081ed857e 0xb6a02bc17700ae 0xd4c16d4177846a) (w 0xba470382d0846b 0xd6c25182538b42 0x49c26444bd92fe 0x234a261c35b0946))))) (q (q (q (q (w 0x64c22544c9813a 0x134400f822c89a3 0x12f441186490946 0x15c261886d06b6) (w 0x5bc22544a392fe 0x130c436897f0946 0x5be02b84bd1046 0x1374225c321090d)) (q (w 0x13fc3218b7502ca 0x844c086891bce 0x377438c876f0406 0x1d5c1164165831a) (w 0x59441180cb05d2 0x125402b85a1057e 0xce40c7416582de 0x63e26783210b4a))) (q (q (w 0x12540c784b512f9 0x2e4c344816f031a 0x63e4c084c1099e 0x5bc0608e091199) (w 0xb72060c2f50196 0x49c4574487865a 0x21b4065818f0182 0x190c20b40c182ca)) (q (w 0x844c086890b42 0x21b4060882308fe 0x8b2060c16f02ca 0x11fc306843f186e) (w 0x59606084c51046 0x32c11683670b41 0x3a2a060c0c102ca 0x32c12941658196)))) (q (q (q (w 0xe943b9843e831f 0xe92129c97d17fe 0x844c086430642 0xa44192897d04a6) (w 0x18a438a836906c6 0x61423180d10202 0x12e44c041018842 0x40423582538042)) (q (w 0x208c23f80570152 0x1a24210816f031e 0x153c2258d428203 0xc8413644178c86) (w 0x2c143d3897d0e36 0x260432184170c42 0x15c080801f0042 0x63c41181850182))) (q (q (w 0x96202bc68902de 0x5bc210805704a6 0x63c411847f0d12 0x30609c812680af) (w 0x15c1164101983e 0x183c0fd873a80af 0x18444b18ab71c2e 0x15c32482e9057e)) (q (w 0x249a02bc5a106b6 0x25fa0b7cb4b198e 0x18344bf405780ae 0x94e3fe897e831f) (w 0x94c43686dd1b99 0x184c457818f068a 0x23a4061897f095a 0x964116425380ae))))))) (q (q (q (q (q (q (w 0x2d2c463422d92fe 0xe642e380ad12fa 0x1fc422d827d045a 0x23a41a281e103fa) (w 0x25fc36e860f00ae 0x15c4748253062e 0x9b62468398845b 0xe344be8b4b067a)) (q (w 0x116c13e86ad056a 0x21b417781f10fe2 0x25fc1a281e1045a 0x94c02b88e9062e) (w 0x8b6457897f0c1a 0x1804684841b08c1 0x12fc1164253815a 0xcf63068244845b))) (q (q (w 0x25f418b816f0185 0x8b402b88e90656 0x23a4116833d031e 0xe920b7c97f00ae) (w 0x9cc2ff418f8612 0xb942d0422d8a2e 0x25fc02b88e902de 0x5bc12a882282df)) (q (w 0x5be4bf805711d2 0x23a212ac3370a2d 0x5bc4c080570636 0x5be14e843080af) (w 0x4d61f4813500bd 0xad4129c24504a5 0xc4432285dc84e7 0xe341d283990c0e)))) (q (q (q (w 0xcde1b982b50d5a 0xb2c218825901e1 0x7c452482db16d6 0xbac08681a10fe2) (w 0x1e2086c345048a 0x1fa165c27906a2 0x8542f5815704ca 0x1ba43c68369047e)) (q (w 0x1564069819f0e26 0xa240e88599131a 0x11bc394851480ff 0x57c30f896904b2) (w 0x201422a4157836e 0x25a41ce832d0c36 0xba4071836705b6 0x1ecc0ab88b5057e))) (q (q (w 0xe0c0ec85250ef2 0x31c496826705b2 0x1fc14481d10b32 0x3dc00288ef10e6) (w 0x27409a415780ae 0x11c40368ea50a2a 0x6dc0ab83ed0286 0x14477887300fe)) (q (w 0x57c07b8057018e 0x4d620588dc80ff 0xc241ec41578592 0x9964e98a54836f) (w 0x7e40b586210f3a 0x264a03fc05700fe 0x2a0b5c07f0536 0x25c1e784010b8e))))) (q (q (q (q (w 0x144405c400b84b2 0x183c02b855d06ba 0x5ac03f88f1131e 0x178a05cc29b03f2) (w 0x36428a826784b2 0x11bc2f1433d84b6 0x36430783c7067a 0x5ac03f815f0172)) (q (w 0x2e414d88748173 0x4414407f80fe 0x184c04f86b88173 0xb640e2892c82bf) (w 0x1fc0b5c82900ae 0x71614d899303f2 0x2372043c613010d 0x74408988ed1716))) (q (q (w 0x1c9c3a38412867b 0x1acc015840f075e 0x1df45d684af0de2 0x149430884190efe) (w 0x15740e880410706 0xb2446e85990c1e 0x2f9a015c25b0bc2 0xac0a1801b003e)) (q (w 0x7140fc8811067a 0x23c2015c07f00ae 0x29a2015c02b0536 0x24ba19ec1d10cf2) (w 0x6c00f833d0536 0xcd400082c90286 0x15c0fc81c5062a 0x178a19ec02b00fe)))) (q (q (q (w 0xcf406c801b003e 0xcd400082c90286 0x7e40e2802b062a 0xae004807f00ae) (w 0xf3c28a80590749 0x16613f864304b2 0x7ea03fc61311dd 0x290c5b28de500ea)) (q (w 0x227415f82e9156e 0x2f9c12c846f00fe 0x162c37e41c591de 0x11a430283ce867b) (w 0x183c0688397015a 0x1b0c39581031666 0x237412c804118ce 0xcf4476861111ca))) (q (q (w 0x23b412d88ef0aba 0x157425980b3067a 0x157437e410391de 0xcf602b858b11de) (w 0x33921adc61111dd 0x11ac14c85130d56 0x12541ad88e504b2 0x40c16488ed067a)) (q (w 0x15c01581c51022 0x81e103844286cf 0xc3c103439788fa 0xe3414e84f9077e) (w 0xc441aa8396840f 0xc3e22283990632 0xe5e1e4845d0885 0xebe1888339079d)))))) (q (q (q (q (q (w 0x22c28a86ab02a1 0xebc22183190976 0xfdc210846b0ee6 0xd9c5f3808b84b2) (w 0x204401581030592 0xd9e02b88ef038a 0x7c06880a91799 0x12541ad88e507ee)) (q (w 0xd9c12d88ed067a 0x71440881030592 0x40e02b802b11de 0x1640c8860f06e1) (w 0x1844472846f079e 0x71613f864311de 0x7440e283cb0669 0x23b443e858f0226))) (q (q (w 0x2f9c47741c581b2 0x17cc26383d1067b 0x190c13f81c50592 0x40e02b810311e2) (w 0x6dc19681770615 0x1d0459041778612 0x1bec3bc820d07ae 0x1ee43d986e90f1a)) (q (w 0xe3c069818902f2 0x7442598559008a 0x24b2022c5990512 0x15c00284b31986) (w 0x15746e641899076 0xac0c481c58966 0x51a0c4c0570592 0x1a4c12883831ca6)))) (q (q (q (w 0x1d043bf877d0df6 0x2634496858f03a2 0x144c9828901b2 0x15c16481030056) (w 0x21f44b541478312 0x190c4b5430b8c22 0x2aec192839b0c22 0xd7413a85c70e2a)) (q (w 0xc2e02b855d0616 0x63e0c7832d17dd 0x185c1d283090105 0xd6e12c8d37064a) (w 0x224438b86af0015 0xe94192827906c2 0x11bc1ad86430752 0x15c14b830b04b2))) (q (q (w 0xc244e180828017 0x63a185c3250736 0x394087418f84b2 0xc64231826f01de) (w 0x11bc12c83cf0c0a 0x4cc5f740e5875e 0x3be2378259015a 0x63c077813701c9)) (q (w 0x2c0e080670bc6 0x40c0158189028e 0x1402289928017 0x1140e285e2808b) (w 0xcbc45b40e582b6 0x5e419285770c2e 0x16342e58d371cf2 0x28ec24f87e70afe))))) (q (q (q (q (w 0x1e9c3ce871b1362 0x156449783830c42 0x1140e289170ffe 0x15c072815b00ae) (w 0xac005827f04b6 0x419a82c90206 0x932005c1030592 0x1bec3bc82191c86)) (q (w 0x1bdc3dc87b305d2 0xd40358109022e 0x8540ba817904c6 0x1ba473c8369047e) (w 0x7440cf80d30e26 0x32c00289130ff6 0x11c42ac82970b16 0x1ae26283c4808b))) (q (q (w 0x34e0e8874d0419 0x2b406981d90771 0x142cc81d1155a 0x4dc098817681a7) (w 0xba4071811501be 0x1aa06fc0cb057e 0x22d40698153075e 0x344411d828901be)) (q (w 0x32c002883b131a 0x40c0158057008a 0x11631b800b08e2 0x162c2ae83a116a9) (w 0x1c8436a815281a7 0x34c30988b316aa 0x1140658471139a 0x3d2022c00b00ae)))) (q (q (q (w 0x5d4088811705ae 0xe34192803506be 0x1bc41d4839b042a 0x3e43bf85710e36) (w 0x1b41bf8a650a4a 0x131c05f85f302a6 0x7442c7864304fe 0x32c00289930476)) (q (w 0x40c02b8559052e 0x2fe005804508e2 0x264c069c0d91319 0x124205fc045017e) (w 0x27345aa40df8196 0x184c06f84c702a6 0x1160058045017e 0x2fe2c58c131051))) (q (q (w 0x2fc4c6808b0605 0x40c02280570016 0x81c16340df8056 0x2c022839b0732) (w 0x13e4120807881cb 0x4e4072835506a6 0x22c0d280ad0b2a 0x2c6888103131a)) (q (w 0x25a2072c02b008a 0x263404580ef8c36 0xa7418740f99a22 0xd5403c841b072e) (w 0x3e4072410986a6 0xac022800b116a 0x2fc68880df02d6 0xac0818057008a)))))))) (q (q (q (q (q (q (q (w 0xc64188867c817f 0x18441f088aa81bf 0x396309880d030a 0x15c0728e9b013d) (w 0x1ac40458b5481cb 0x18441f0896681f3 0x11740a8410f830a 0xe3410384c5076e)) (q (w 0xac1cd839901be 0x424022800b0206 0x43c30780ad0213 0x2fc07280f9013e) (w 0xac081800b008a 0x4ac0c2809e8223 0x2fc07280f90222 0x40c005804500ae))) (q (q (w 0x43c41340f98056 0x2fc07280f904b6 0x40c00580450056 0x39643e8992817f) (w 0x10401b83850e2d 0x74475083690076 0xde2c785590512 0x2e0c12682250ced)) (q (w 0xca44fa86f90162 0x30c41158c330dd2 0x163c14481d1030a 0x15c41f8969125a) (w 0xc4c46984c71226 0xcd44c980d30c86 0x11405f800b01ca 0x2fba01dc02b0206)))) (q (q (q (w 0x20fc5a940b190fa 0x36426388b30c3e 0x61401b8bef0c86 0x34e02b842f066a) (w 0x39613f825b131d 0x2fc00580d30161 0xec0158103008a 0x34e0c285ca8163)) (q (w 0x2c40698109131d 0x11443e83350076 0xc7c05f802b0206 0x34c4c7808b12d6) (w 0x40c005802b10fa 0xec02280bf066a 0x96c069898e8163 0x40c01580b104fe))) (q (q (w 0xec02280bf066a 0x263c04585e28163 0x17cc1e88a6881a7 0x34c32180d9098e) (w 0x10bc19a8185006e 0x2c401b80e500ae 0x2fc19a81850076 0x40c005842f008a)) (q (w 0x2e004802b00ae 0x2272015c2b710ad 0x183c01bc613055a 0x2c0ab88ed11de) (w 0x11605685c88077 0x2c612d81350025 0x23bc30886130ca5 0x34e0fa83fe817f))))) (q (q (q (q (w 0x3a32072c1f10469 0x2c1018471144a 0x40e59888ee81f3 0x49c60f80c50ec1) (w 0x96c045833c818b 0x15c07c810311da 0x23c201dc1f90076 0x2fa01dc03b10fa)) (q (w 0x3e600580bf8406 0xc241e782cb0749 0x26b4381410984b2 0xe9426582790246) (w 0x9642378059079e 0x16606c827f0c86 0x23c2087c13f11dd 0xd4c0cd4111826a))) (q (q (w 0x2b424a845508ae 0x10640fa836f05de 0x1664477855b0c1e 0x15c19e88dd04b2) (w 0x23c4087803b0016 0x446164811111da 0x44208ac35516dd 0xb2400588f10162)) (q (w 0x6c09340b18536 0x2c4087800b0223 0x5dc05184868163 0x58c3a988dc8147) (w 0x186c0fa856a8247 0x43c47282e7057e 0x2372095c00b01f2 0x6442b48371029a)))) (q (q (q (w 0x4ac1e780b3092a 0x48c47888110c86 0xec07c80b10592 0x23428b413180ae) (w 0x18c421c81f507c6 0xb9c098864b0ae2 0xe9413c835500f2 0x3640958259079e)) (q (w 0xb2409188f10c86 0x43c01d800b00ae 0x28c09b408d8162 0xec00582bf05ce) (w 0x28e058810f01f2 0x1d8409b832d15a9 0x48e12c812905ce 0x43c01d800b0146))) (q (q (w 0x1d82051c08d0162 0xbe460f82a5060e 0x131c2f983d1098e 0x2c04680a30c86) (w 0x312046c10f01f2 0x166465982c90246 0x2c4046827f11e2 0xec07c8811021e)) (q (w 0x1201dc00b00ae 0x80c014408d96aa 0x23405380a38c22 0xb240008908811b) (w 0x236046875f0146 0x1144051c0a710fd 0x7e425984188163 0xb242aa858b0162)))))) (q (q (q (q (q (w 0x3e60d587dc818b 0x183c20c857d0089 0x7e4259887f0ab6 0x29c16480c50026) (w 0x1f9c451404588a2 0x19043d987790c26 0x4c2c581f90966 0x14164804504b6)) (q (w 0x1160468451014e 0x125a046c07508cd 0x2c01d8005008a 0x2e4164404580ae) (w 0xb2400080850173 0x402280b9013e 0x1802022c03b0592 0xa41a540b9815a))) (q (q (w 0x48e00580c58406 0x2c06bc0d716a9 0xc243d841298246 0x2e1c3b8412b8c0e) (w 0x31c098c17f0dfe 0x2b8c05481308267 0x12cc1c787b30e9e 0x171c00141318266)) (q (w 0xa442ab8131118e 0x964237859901c2 0x2b4046835681c3 0xf3c1d281090686) (w 0x3840098d1101f2 0x1144053846f04b2 0x264c17a812b125a 0x4a4005803b00ae)))) (q (q (q (w 0x18ea046c2c9008a 0x16642ad83830ef6 0x2c058812881c3 0x23424b805701c2) (w 0x11602282c90016 0xcd2046c0e10f01 0xec1648001008a 0x1661898058808b)) (q (w 0xcd410180290246 0x11401d82c90002 0x18443d740b18016 0x406b83348213) (w 0x2c058803b0592 0x114405380588163 0x402283350162 0x11601d800b0592))) (q (q (w 0x114005847102c9 0x80c01c882880b3 0x16401d800b014f 0x30206bc6130163) (w 0x10d417740c1936a 0x444060841f00ea 0xb9c01d804503da 0x16406b880d0016)) (q (w 0xc941778b5480b3 0x99438983610c1e 0x2d52060c0570522 0x4c1ce860f01a6) (w 0x7e400d801f0182 0x11401d800b0286 0x4045aa40c18162 0x4c12d808b01ee))))) (q (q (q (q (w 0xbba045c0f71662 0x34e5aa8749064a 0x114005808b0181 0xec058805900ae) (w 0xf04567836e8117 0xfa41ca860f00be 0x6c04e81a7089a 0x182a060c2f90286)) (q (w 0x3040f681370612 0x22dc71d82f901ca 0x16423f80d70116 0x11401d800b0406) (w 0x131c29940598162 0x22c1da83348117 0x4c2aa829b10fa 0x114058805901b2))) (q (q (w 0x2e02b800b0076 0x2412002c0051051 0x30c005403b8622 0x15c1238004808b) (w 0x9244ad40598966 0x12cc31f87b30ef2 0xaac1ee408b92b6 0x345c00582af048a)) (q (w 0x12cc02b808b0afa 0x264c4ad805901ee 0x24b2045c04510e6 0x22c0e8859917fa) (w 0x256c25980590166 0x11402b88731326 0xfdc050851480b3 0xc45a1408b84b2)))) (q (q (q (w 0xdc41e7403181b6 0x131425d89050622 0xc0c050c46b0116 0x30618b800a8163) (w 0xf4c292837f00d9 0x35e2cc81d11476 0xd1c07a825901f1 0xa341b9898d0692)) (q (w 0x3660d6824504fa 0x11c4188806b1029 0xd1c15d406b8196 0x1f2403781a281b7) (w 0x36a037c1ad08e2 0x83c035806f03ca 0xd406b86e901b2 0x32c066883b022e))) (q (q (w 0x91416982f30f92 0x6b402b887303a2 0xd641484710016 0x20a401a810b1169) (w 0x3044c980590016 0xb45638030806b 0xb602086e90dde 0x76414683ff1319)) (q (w 0x104016821110be 0x74449682d9073a 0xb4c050896900ae 0x1874005824501ee) (w 0x92c104402d90e6 0xd140f081fb0063 0xb445a8cff0016 0x21cc4c980c1006a))))))) (q (q (q (q (q (q (w 0xb602b804500b2 0xd618883710735 0x2d5202cc6170bc5 0x3361a2806f84b2) (w 0x106c05682cd0459 0x6bc066860f1832 0x9141a28349068e 0x1da460c40cd8ed2)) (q (w 0x1bc1cc845900ae 0x15c00580cd048a 0xb34307825281af 0x1da41c6825914d2) (w 0xb406080570016 0x784269841e81b3 0x18444b3860f00ce 0x91406683990ed2))) (q (q (w 0x35c06c839908b2 0xb40058245019a 0x19e00480570182 0x145c2358495084d) (w 0x3362f68401012e 0x35e016806704cd 0x24bc4ae8a3b0e81 0x1574066846b0f1a)) (q (w 0x178c02b858f051a 0x183c1a687f11042 0xd141cc85c710ea 0x10c418c83111406) (w 0x19c06b80c117de 0x3360058245005a 0xfac1a184150859 0xc4450180cd131e)))) (q (q (q (w 0xd1421883990632 0xb403380d717de 0x314016c00b048a 0x11c0d4406784b2) (w 0xb41a383490d5a 0x2ea062c8290016 0x1c1417e82271c42 0x47c31f874f0f5a)) (q (w 0x2ee2cc80b30966 0x256c20f80750141 0x91406183170176 0x80c01487fb1226) (w 0x1ee07b807b11a6 0x88c0f4811b09f9 0xc0a050c2fd05fe 0xcfc1a380c500f6))) (q (q (w 0x15c0058589064a 0x2a0203dc02d0406 0x112205dc4b30f16 0x32c410851507de) (w 0x30c05d895b08e2 0x6b41b982a90b32 0x19c122882905ee 0x1ec01680570016)) (q (w 0x2c178802c8177 0x12cc1c1831c818b 0x131404540b38166 0x2cc496408b88d6) (w 0xc5c2cc808b12b6 0xe9418c8311120a 0x2c0338029048a 0x1ec016820300ae))))) (q (q (q (q (w 0x22e02280bb01ee 0x12ec482861b0069 0x92a059c3f90a2e 0x11341d380cd83de) (w 0x145c67283a50c0a 0x2cc1e184c50c8a 0xe641b982b50566 0xe4c66640b3848a)) (q (w 0xe7405981a10fe2 0x2c12289690732 0x22c18b86ed12b6 0x1ec05d80c5008a) (w 0xb4005805700ce 0x2c1a2806f00cf 0x171c0b883a880f7 0x19043da86af0bd2))) (q (q (w 0x208404b84950802 0x1d4c40b408b8d56 0x11bc23583ed1966 0x9142aa8b550116) (w 0xd1c0d7834500ce 0x15c2cc807b0016 0x9ca022c0450182 0x11403dc0130c1e)) (q (w 0x116033802d0016 0x9f4356838d04d9 0xb4005824506e6 0x162c0338555008a) (w 0x183c1a6408b80ae 0x22c3f8806f0732 0xb4005824505e2 0x2c03d804500ce)))) (q (q (q (w 0x4a022c067005a 0x43422d82b50116 0xb4005804505d6 0x43419b40458562) (w 0xb4022834505d6 0x2a016c00b048a 0x1e72005c02d0636 0xd82016c621075a)) (q (w 0x2cdc0fc4045864a 0x1be2ae843a80cf 0x234a03dc6130009 0x2acc693809d062a) (w 0x1ee03d82890b32 0xac403d806f1169 0xac02b82c90016 0xecc478402b821e))) (q (q (w 0x1ee164800b00ae 0x10cc10583890d09 0xc9412f82db03b2 0x1d3c1b08251049a) (w 0x60438d86fb0de2 0x348c3dc87b305d2 0x166442388291a4e 0x74414482bf094a)) (q (w 0x2c02b8993000a 0x22e015807b0592 0x25e14b8b0d03f1 0x7e45e9832500b1) (w 0x157431087a70e36 0x76402282da80b3 0x16414481d1041a 0x1bc403781e305d2)))))) (q (q (q (q (q (w 0xafc31087a70e36 0x2c02b808b0aba 0x24015807b0592 0x32c3ab8be68057) (w 0x11608782bf05d2 0x16601588ef1022 0xa242cc8d270139 0x1bc10c88d280df)) (q (w 0x1be00282890b32 0x1ecc5038a8510fd 0xc540fc407b8c7a 0x12b403d408b80ae) (w 0x2c02b806f0116 0x2734015405980b2 0x16602c856500b2 0x270c5f7406f9326))) (q (q (w 0x16441580cb00de 0xff2015c0090056 0x2c06e88ef0aba 0x75c0fc405980ae) (w 0x1e72037c00b00ae 0x16203dc6210eee 0x52037c02b00de 0x16145f040158bb6)) (q (w 0x2f0405580890cfe 0x157c0928add04d2 0x2f1c496848b095a 0x1dbc6118c090dce) (w 0x1edc38d86970ef2 0x234c59b87b90f66 0x244c00a82d30bb6 0x840c980570ff6)))) (q (q (q (w 0x166469340158016 0x16403780150512 0x56015800b00ae 0xa244c9855d14ad) (w 0x2c0c9805703f2 0x16600a802b11e2 0x23c445b8d2d1881 0x1ee2ae807a80df)) (q (w 0x2260208baf0775 0x22400b84ab1be5 0x64c23f800100f6 0x28ec3d386f10d2e) (w 0x18843d2876f0f3a 0x87433f40178aba 0x1c8c00b81cb040a 0x2f1c19283f50916))) (q (q (w 0x295c1b18c091792 0x1c6c34b806f1882 0x157424786210f4e 0x245c3ff80571326) (w 0xac478800b0326 0x379a00bc059002a 0x5c4c9802b8aba 0x15c00a88f100b2)) (q (w 0x1b2c00ac0090016 0x77427080fe802f 0x854108828503d6 0x1aa4372869b0086) (w 0x183c5f080070cfe 0x1dbc5ea87a70de2 0xe245dd8c670f4a 0x129c0e980af0a46))))) (q (q (q (q (w 0x18843ce89b11476 0x21f400a40078aba 0x89c1c5881880b3 0xbfc21984b1044a) (w 0x1df4382869305fa 0x3034292406f8eea 0xe6c45d832500de 0x23b45e280ad036e)) (q (w 0x1f5c321860f000e 0x129c477855d11b2 0x23a003c07f113a 0x17540b48de502ce) (w 0x120c03c80e70362 0xe6c1d483550546 0xba432180ad02da 0x23b45e2864b0c1e))) (q (q (w 0x2274003857d0b1e 0x23bc321842f00fe 0x204400b805903b6 0x1e00a80570016) (w 0x8cc0b98c370545 0x190c12e80350752 0x1c02282c8802f 0x2632003c81111de)) (q (w 0xa6c00a40458642 0x122414f822e80df 0x10c34d86990dea 0x9842b68051037a) (w 0x934128823f0bd6 0x1be437586af1706 0x1c5438b80250e0a 0x744de87110e26)))) (q (q (q (w 0x6340e8828906d2 0x2c02b858f0ab2 0x76003805900de 0xd7c3898c671259) (w 0x187423b8043864a 0x1461448643116a 0x270c19280a904ad 0x129c0c682a3074a)) (q (w 0x16543b840798016 0xa0c3bf407b815a 0x325423c807b0a8e 0xc4c32588d30afa) (w 0x744144864300f2 0x1e60058057031a 0x385c03c80430c2d 0x129c02880e305d2))) (q (q (w 0x15c14482c90ba6 0x164037800b031a 0x20a43fd8913000e 0x10e00a801d008a) (w 0x9746a381530605 0xea40b9835704e2 0x22d430e80ad08ee 0xea2028c3130c86)) (q (w 0x190c6a382a30672 0x26344e1805080f3 0x11441480430196 0x1bc0158015003a) (w 0x2c02b800700b2 0x7673e8014800f 0x28ec06a83750a49 0xc047508713004a))))))))) (q (q (q (q (q (q (q (q (w 0x740e8858f0536 0x5402b8559052e 0x1c477800b0326 0xc9c115892c803b) (w 0xce41aa839a804b 0xae3218d4700f2 0xac32589fb1929 0x22d40ae86430016)) (q (w 0x263418988d3004a 0xb2400e804510fa 0x23bc000847f0326 0x54321800b00ae) (w 0x28dc46e401d800e 0x1e3c04385ea804b 0x9d4307858f0c42 0x1b2a021c55d051a))) (q (q (w 0xd645f34051879a 0x19a430780ad0752 0x1be5e288ed0c86 0x353c19c860f002d) (w 0x144164806f0c96 0x5e32188ed178a 0x10c00b81931655 0x1c00e855d00b2)) (q (w 0x2400a800b00ae 0x23c40818056800f 0x1e744e98066802b 0x7647780178c42) (w 0x4c00e8543006d 0x15c47788f1002a 0xb2200ac0070016 0x1844051401d805a)))) (q (q (q (w 0x6c0938084805b 0x156c36d887e806f 0x12021c005002e 0x7b44514017802e) (w 0x5c002855b0c26 0x1c00580570086 0x125c0024017802a 0x5e00380171056)) (q (w 0x1c13582030071 0xe600a800b002e 0x80c2c4866b03f1 0x14601c85108087) (w 0x49c09c8cbd06c5 0x1c6c02888b71c76 0x15c2aa86210f4e 0x416481930406))) (q (q (w 0xe400a8993000e 0x22da000c0170016 0x40098511099a 0x21f400380391326) (w 0x5616183788003 0x22844964017858a 0x264c31d87b50d5e 0x15c2c788ef0016)) (q (w 0x49c45140398002 0xb24182892c80a3 0x11b435d40599326 0x18242a6839d03e6) (w 0x17c1d58217120a 0x1366708251009a 0x12a420183810d4d 0x90c34081210aee))))) (q (q (q (q (w 0x6041fa804d03aa 0x288c1b28175032a 0xf6c08c87b7018e 0x1de43dc86fb0e36) (w 0x89411382230f66 0x18ec3d6870505fa 0x27446983270b32 0x114a026c2030b12)) (q (w 0x2b43e9805f818e 0x24b4026823d19c2 0x31c5118a0b0026 0x1c1417e87b30ef2) (w 0xc9c2cc863b0f5a 0x244c3fd809d11a6 0x80c2c480570016 0x16400088ef000e))) (q (q (w 0x2c00080391326 0xc9c3a4403980ae 0x20a40c984c9009b 0x264c2c485990072) (w 0x80c005805711de 0x7201cc001000e 0x7624b85550b1e 0xbd4505805f0211)) (q (w 0x1c00e8613018e 0x2c01c800100ae 0x1e744e981e6803b 0x15c2aa80010c42) (w 0x19d40af40598072 0x19c0ac803680cf 0x2c1201bc5550522 0x16401b882b0326)))) (q (q (q (w 0x1c0058555003a 0x7602b80390002 0x1d3c16484a51821 0xb2425286410f66) (w 0x227201bc8f10b32 0xdc00d8613024e 0xe4000800b00ae 0x3840164037800e)) (q (w 0x183c1ce80ea805b 0xb41648a0b00be 0x7400980c705ea 0x1c02b80010072) (w 0x1c24b8038803b 0x234164401d803a 0x6c19d805080b3 0x64c069405180b2))) (q (q (w 0x184c028405985c6 0xb4c04e808280a3 0x1c6c1b183250852 0x156c30786210f4e) (w 0x144415892f0326 0x15c01c8037003a 0xa6c00080070016 0x11dc1aa85b4803b)) (q (w 0x2e4684841c806f 0xea44d681730caa 0x52201cc0ad08ee 0x26e40298cf10b0e) (w 0x6e43aa87510dae 0x129c0548c9702fa 0x40c680571c1a 0x1fec48982f5003a)))))) (q (q (q (q (q (w 0xa4189803911a6 0x190c00980450406 0xa6496800b000e 0xbd401480f30591) (w 0xc9c3e64029800e 0xc4c2c4892d11a6 0x80c02b80290522 0x4005818d000e)) (q (w 0x155c3ca4029803a 0x1c01480a68073 0x47405b887a8053 0xa7c140828f044a) (w 0x2a0c19382fd14fe 0xd441a787bc808b 0x234c26e83090006 0x33c402289e9015a))) (q (q (w 0x1eb438284ad031a 0x1ecc3bc87b90dae 0x166427887b70ede 0xb2416f8136808b) (w 0x4c17a804500a3 0x162449687fb1226 0x412022c9930406 0x17e0e683a307e6)) (q (w 0x1514670851f0046 0x137446983090942 0x1024026813d064a 0x20a457a8c5718b6) (w 0x1a5c3bc876f008a 0x1ee43d987b70e36 0x264c2cc84f1095a 0x4c489892d0b12)))) (q (q (q (w 0x27f2011c18d0406 0xb844968993080e 0x349c49740458bc2 0x144148858f0072) (w 0x24bc03988a08073 0xe469382911056 0xa4011858f0522 0x4005800700ae)) (q (w 0xdc4d64023803a 0x2e4684841d008e 0xea418981730caa 0xc8430780ad08ee) (w 0x109a014c2f50c86 0x40118029005a 0x129c2178057000e 0x20a016c01d0016))) (q (q (w 0x274c5e984f11c12 0x18843d3879d0e36 0xbd4065887f0ab6 0x8c014802d0592) (w 0x15c0058007003a 0x3941aa8154805b 0xbd415f82fb0d7a 0xb42cc8496806f)) (q (w 0x1c014860f006e 0x2c01180570002 0x2e43b78bbc8053 0x5cc22786550e32) (w 0x11dc1d4832509ba 0x6340008203015a 0xc84321800b003a 0x8c30780070026))))) (q (q (q (q (w 0x24bc0108816805b 0x4bc1c3805e806f 0x140424d868b0822 0xcc400184dd09fe) (w 0xbbc04188b70612 0x13c419287ff1056 0x1dbc0298bd314f2 0x1c6c34b8a3b13a6)) (q (w 0x1e9c3ce87a50f46 0x2c343108281051e 0xe6307855b031a 0x140423d81610aed) (w 0x1dbc2fe8bd30802 0x9f4140828f0e36 0x188458687a70f4a 0x16642c387ff122e))) (q (q (w 0x2b401c857d0b36 0xb401b855b0c1e 0x1c02b80130052 0x8c00e8001031a) (w 0x155458640298016 0x15c01180290522 0x8e00e80010016 0x8c014c60f11dd)) (q (w 0xbec1898356805b 0x342420e809100e2 0xea40b986550172 0x2b4321832108ee) (w 0xff447840138026 0x74003802d0026 0x23bc46e80570ab6 0x4fa009c00b0046)))) (q (q (q (w 0x204420682c90b02 0xb632188ef017e 0xde477855b0c41 0x274c016840511e1) (w 0x4c01480370f3a 0x400e802311ba 0x60058057000e 0x2003c4ad07bd)) (q (w 0x1c06140138636 0x2c02b8993077a 0x2003c0130002 0x183c003401d8186) (w 0x18046658460800f 0xcac05682b51a12 0x24011c2f1000e 0x6ec02b402d8002))) (q (q (w 0x1a416a40378016 0xe619283470142 0xdcc11c827b0339 0x9f42e38039006a) (w 0x114203880f0526 0x32c22f892d05c2 0x1c14357803712b6 0x10143d687b50e02)) (q (w 0x1fec2c4899311a6 0x4c003800b061a 0x163c000800905e2 0x7402b802d0eba) (w 0x13745928002806b 0x101c4078c550b8e 0x32c1b6892d05c2 0x264c256803712b6))))))) (q (q (q (q (q (q (w 0xbc4009800b006a 0x1d742c780010012 0xd600e8057005a 0x20a401bccc71259) (w 0x7401a858f1326 0x2c02b802d0eba 0xd14177402d8026 0xe6309870a806b)) (q (w 0x40038035005a 0x8e0118000808b 0x21fa023cb7905a1 0x114c5aa404d9a62) (w 0x1345fd80cb1416 0x2c011875d092e 0xbc402b802d0026 0x1360008007006a))) (q (q (w 0x228a028c03517dd 0x144309880d198e 0x1c01a800b009a 0x163c01680450002) (w 0x15c00980230eba 0x1de448040138012 0x2011c63f0f66 0xb64009402d91fa)) (q (w 0x742568022806b 0x4c0058035003b 0x8e02b802d0b32 0x418d82ed17dd) (w 0x1b1c1dd4007800e 0x78416e81d901a2 0x22dc1a282bf05ca 0x10406181870c26)))) (q (q (q (w 0xc6c003882b125e 0x4c0e880010016 0x72003c02300ae 0x15c2cc80130aba) (w 0x1e0058023000e 0x600383170001 0x1e18c83590749 0x2e3a005c3190075)) (q (w 0x2009c0010126 0x20ec40d401d8c32 0x4c4c9801d0b12 0x4e000860d00ae) (w 0xbc43cf824b1c19 0x8e2728030803b 0xc5a016c60d0001 0xb403040138026))) (q (q (w 0x782000c0010026 0xafc1a0869d03ee 0xb634488f08027 0x32e201ac7cb0001) (w 0x94c300857d0802 0xcac23082b91b5a 0x6d401c860d015a 0x21ca01dc0010eba)) (q (w 0x763ae803b003a 0xc5c2c98cc710fd 0x14b41c884728077 0xec12283170002) (w 0x742f080390c1a 0xb44066821a803b 0x7443982f10dfe 0xd643c1401d81ee))))) (q (q (q (q (w 0xa2c1cf83a9073a 0x40da80ad0656 0xb041848c368073 0x50c00f8b548077) (w 0x183401c8c18808b 0x1462948000809b 0x1342b1813b0c41 0x914058401d803a)) (q (w 0x1342c98036809b 0x3a0c01c898d062e 0x3dc00e88b50186 0xde6128436803b) (w 0x164026c0df186d 0xe44309889d194e 0x3dc294852d0afa 0x16aa029c1830002))) (q (q (w 0xe7c1c880ad06e2 0x15e00085290a5a 0x14c0a1801f073a 0x21fa029c1f90036) (w 0x10dc14481931612 0x6c0fc8053008a 0x61c2568024808b 0x10ac01e40258042)) (q (w 0x110c18c803d8846 0x429685c10b8a 0x8401288ec80a7 0x9607b80528043) (w 0x15c1ce803b026d 0x743068045004a 0x1160308052804b 0xe741c8800b186d)))) (q (q (q (w 0x2e00080570a5a 0x6d4145814f073d 0x11fc0054059815a 0x94022806111de) (w 0x84a005c0f7003a 0x10448685c70e5a 0x76146892f0542 0x65a012cceb0001)) (q (w 0xc6414e84bb0846 0xe741c8804c808b 0x13600080570a5a 0xac202bc0590001) (w 0x117c0df400b8016 0x16600080cb0d9a 0x228c4598d6101d1 0x30c256861310ae))) (q (q (w 0x12b40bd405f862e 0xcc4c684070186 0xc5c02f892d10e6 0x16401c81070002) (w 0x2c0e1833505e6 0x14e1f280528073 0x402680170a59 0x5e1f2881100a6)) (q (w 0x14b4366801505a1 0x5600080cb05ea 0x25a026c0390315 0x227442b88b31ac2) (w 0xaf405a40538c26 0x1ac2388b550842 0x32c3e5800500a6 0x2c01c8017002a)))))) (q (q (q (q (q (w 0xdea029c001009a 0x15c1cf82c50586 0x1e1c4594059815a 0x5430988571146) (w 0x64264405f80b2 0x12a424c871b0df6 0x5040bd8797095a 0xdc41cf4019880e)) (q (w 0x54c6ba839d00c3 0x8ec23881430192 0xf9a033c0010196 0xc1dc838d03fe) (w 0x2aec2f583250b8e 0x1ee43da871b0d5e 0x109401d85930512 0x35d2001c2c10c16))) (q (q (w 0xc394806d00c2 0x164c00a803b073a 0x19c065823b00d6 0x6403381370002) (w 0x24b44398033131a 0x16402f87fb11de 0x5c00a804d00a6 0xe000800b0072)) (q (w 0x5e06582f3008d 0xe645b861900b1 0x5443a83331a6d 0x264c478898f1056) (w 0x32c1858d36808f 0x264c28c80ed0b8e 0x34da026c8f1131e 0x2f46ba40538106)))) (q (q (q (w 0x17aa02cc0010a5e 0x1abc02c857d0d82 0xec1ce86210f46 0x263c14b892f0ace) (w 0x8ec00a88750072 0x11c02680530196 0x5c4788039131e 0x20ac00a8875125e)) (q (w 0x2c00188b71326 0x91418c816e8007 0x5624282368017 0x200bc52b0001) (w 0x16e400040398722 0x1361918000808f 0x2029c5af0001 0x16a400040598a5a))) (q (q (w 0x1863f4800080bf 0x2033cd750001 0x171400040699102 0x1b63c1800080d7) (w 0x2037c1df0001 0xcc00040739b7a 0x1e614a80008067 0x8da000c1b50001)) (q (w 0x15e4009830d00e2 0x108401881fb038e 0x8c15f82e5062e 0xc08582e50c1a) (w 0x1e2474e82088027 0x18c00483171ac2 0x7840fd82bf00ae 0x7840fd8031068a))))) (q (q (q (q (w 0x4e0018013068a 0x1e9c34b84b715bd 0xae404c4023950a 0x14ec0fe87f1186a) (w 0xc63c8804b00ba 0x14dc0e380250029 0x8c186803103f6 0xb9418b80631056)) (q (w 0x4085892f057e 0x603180090186 0x5602083b11509 0x24bc00a810b1055) (w 0x44c7805b051a 0x18c00482e5062e 0x600180131326 0x22009c2e70011))) (q (q (w 0x5a009c0130296 0x560338443009a 0x7e4010804500d6 0xda011c2bf00ae) (w 0x4c0108d610b76 0x113418880668027 0x6c0a1888f138e 0x271a010c2bf008a)) (q (w 0x8409b8309111e 0x15c01180130063 0x8e0c5809f057e 0x14201bc4ad050d) (w 0xdc022804b80f2 0xc2022c2bf03f2 0x263449680450032 0x23bc2c488290066)))) (q (q (q (w 0x15c16980230ff6 0x66200cc2bf0316 0x8c400a40238632 0xd341b88236802b) (w 0x50c00f809d0772 0x1d2c476401f8036 0x1e8c38d86af088e 0xee42e386210f4e)) (q (w 0x4dc6b081130076 0x4c00f81270012 0x71c011801500ae 0x1392018c1fb057e) (w 0x19c2628299059e 0xee201dc0230022 0xec1888371186e 0x5402b80130062))) (q (q (w 0x27c15f802303f6 0xee406883f68027 0x17ac0a285c701fa 0x18a4357824f0c82) (w 0x1c5438b86f913a6 0x7c0c287330e26 0xa5c2c9804101f6 0x20a4019898d125a)) (q (w 0x5400988ef0b12 0x640fd81c70442 0x8c15f805705a6 0x12a009c9cd0316) (w 0x7c0e34015939a 0x84c00e81d90042 0x1e8c37886b30d5e 0x2a141da87a70f4a)))))))) (q (q (q (q (q (w 0x24bc02d882b0082 0x263c43a82971326 0x15c011807d002a 0x2734478802d057e) (w 0x600180010026 0x19a001cbf51225 0x14402c805f007a 0xc009c00100de)) (q (w 0xafc11483fa8007 0x1bc028804700be 0x4c3068912802b 0x1046fa8a848027) (w 0x23d403e843d10ba 0xdd41bb82bf00ae 0xc00089131026 0x273400180150026))) (q (q (w 0x1874000c0690006 0x4e30780008007 0x5a00ac6150001 0x95200cc07300ce) (w 0x106c56c86010092 0x7615a8245068e 0x7200fc0530bfd 0x1a0c3a2401d86d6)) (q (w 0xbc415a821f003a 0x4c00188b4803b 0x5c01c80ce8007 0x17fc10083390022) (w 0xdcc0d9809500e2 0x1c10482cd00e6 0xd140f081150102 0xcac16985890406)))) (q (q (q (w 0xc5c4148ce9131a 0x30c49682bf05ca 0x400a80130006 0x1e000801301de) (w 0x1e003801311f9 0xd1430b85cf0001 0x1e0018007002a 0x1c001800b00d9)) (q (w 0xb341a187448023 0xb9412c81150732 0x9140018345057e 0x7c0074017800e) (w 0x12741cc83110a16 0xa9c1a180f108b6 0x1c005824500ee 0xafc172834505ba))) (q (q (w 0x822005c0170006 0x44005800d019e 0xd1406182e5003a 0x2e00080070006) (w 0x3603a841f0b9d 0xe64188827708c9 0x173c00082590902 0xb9415f82db0016)) (q (w 0x540018345048a 0x14d2001c001000e 0xe0018069000e 0x1e00180290001) (w 0x110a005c32100c1 0xe406f802513f6 0x3e0018015000e 0xd64566812d0925))))) (q (q (q (q (w 0x19c2118a3908ea 0x4600a83090ade 0x264a00bc0351319 0x4c003887d0086) (w 0x1d420f8302803b 0x1c1be8589002a 0x400980050406 0xdc00b401d803a)) (q (w 0x140fc887d1326 0x24b400e8009000e 0x141be800d0026 0x40098007002a) (w 0x6410b856e800b 0x6c0098025001e 0x3ea007c00708fe 0x263449685930a96))) (q (q (w 0x4c14d800f1326 0x3e0008007000a 0x16422089f70605 0x1d409b80110906) (w 0x9400c82030b12 0x1400784ad009e 0x400980070c6e 0x2b3412540038006)) (q (w 0x6418c84230006 0x18dc256804f004a 0x3c0028007002a 0x338c30540038026) (w 0xc4c9806f0c36 0x4c003847f085e 0x26c01340038002 0x2b7c017806500aa)))) (q (q (w 0x18a4375876f007e 0x1c5438c81c9039e 0x12b46128b35137a 0x1c00282890326) (w 0xaa008c0010082 0x2c30e88b5186e 0x11fc00980150642 0x2e000806f000e)) (q (w 0x1abc1ea83f11219 0x1c5438b86eb0dbe 0x264c005898d1aaa 0x2472482890022) (w 0x244c007892d0006 0x40028013000e 0x1c0131052 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,102),(1,14295433313),(3,64),(6,117106444918880),(9,121),(10,127),(52,212),(82,12214796391),(446,14227611673),(1249,12282175636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (w 0xc002c37d1051 0x5400680070026 0x4c00380050002 0x4c05289c30007) (w 0x1a400180010196 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h66 h82 h90 h94 h100 h113 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3936,(R u1 Z5 1),(R u1 Z5 1)⟩,Z966,Z2011,(R Z2910 u116 116)⟩,⟨⟨(R u7 Z340 7),Z4004,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1184,(R (R Z2299 u41 41) u61 61),Z3321⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4088,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z2460 u44 44) u64 64),Z3572⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,Z1724,Z2755,Z3808⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u121 Z2093 121),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4037,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1212,Z2339,Z3372⟩,⟨⟨Z618,(R Z4105 u100 100),Z618,Z618⟩,(R u94 (R u90 Z1545 90) 94),(R (R Z2563 u49 49) u58 58),Z3633⟩,⟨Z794,Z1830,Z2778,Z3861⟩⟩,⟨⟨⟨Z161,Z3970,Z161,Z161⟩,Z1080,Z2154,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u90 Z472 90),(R Z4053 u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,(R u121 (R u90 Z1268 90) 121),Z2361,Z3432⟩,⟨⟨Z663,Z4124,Z663,Z663⟩,Z1584,(R (R Z2646 u113 113) u123 123),Z3677⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),Z2802,Z3896⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3987 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1145 7),(R Z2217 u123 123),(R Z3262 u123 123)⟩,⟨⟨Z523,Z4069,Z523,Z523⟩,(R Z1392 u123 123),Z2386,Z3491⟩,⟨⟨(R u7 Z725 7),Z4140,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2664,Z3750⟩,⟨Z922,(R u101 Z1933 101),Z2859,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,Z2029,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z344 7),Z4008,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1193,(R u101 Z2313 101),Z3327⟩,⟨⟨Z573,Z4092,Z573,Z573⟩,(R u94 Z1477 94),Z2466,Z3593⟩,⟨⟨Z772,Z4160,Z772,Z772⟩,Z1729,Z2762,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3957 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1036,(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨Z440,Z4041,Z440,Z440⟩,Z1219,Z2343,Z3384⟩,⟨⟨Z632,(R Z4109 u100 100),Z632,Z632⟩,Z1555,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3651⟩,⟨Z801,(R Z1839 u44 44),Z2784,Z3866⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3974,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1095,(R Z2166 u122 122),(R u94 Z3204 94)⟩,⟨⟨Z479,Z4057,Z479,Z479⟩,(R u121 Z1276 121),Z2368,Z3437⟩,⟨⟨(R Z675 u30 30),Z4128,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1589,Z2652,Z3696⟩,⟨Z865,(R u101 Z1901 101),Z2807,Z3900⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3991,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1161 71),(R Z2222 u123 123),Z3294⟩,⟨⟨Z531,Z4073,Z531,Z531⟩,(R u90 Z1423 90),Z2414,Z3509⟩,⟨⟨(R u71 Z742 71),(R Z4144 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2700,Z3756⟩,⟨Z940,(R u101 Z1938 101),(R Z2880 u64 64),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3945,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z994 u28 28),Z2034,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u71 Z367 71),Z4012,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1197,(R u101 Z2322 101),Z3335⟩,⟨⟨Z594,Z4096,Z594,Z594⟩,(R u94 (R u90 Z1532 90) 94),Z2480,Z3614⟩,⟨⟨Z776,Z4164,Z776,Z776⟩,Z1755,Z2767,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3961,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1056,Z2135,(R u121 Z3149 121)⟩,⟨⟨Z451,Z4045,Z451,Z451⟩,Z1224,Z2347,Z3390⟩,⟨⟨(R Z647 u69 69),(R Z4113 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1559,Z2594,Z3658⟩,⟨Z805,(R u37 Z1873 37),Z2792,Z3875⟩⟩,⟨⟨⟨Z264,Z3978,Z264,Z264⟩,(R Z1102 u30 30),Z2170,Z3239⟩,⟨⟨Z493,Z4061,Z493,Z493⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2373,Z3449⟩,⟨⟨Z700,Z4132,Z700,Z700⟩,Z1595,Z2656,Z3712⟩,⟨Z877,(R u37 Z1907 37),Z2834,Z3906⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3995,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),Z2262,Z3304⟩,⟨⟨Z541,Z4077,Z541,Z541⟩,(R u90 Z1431 90),Z2430,Z3515⟩,⟨⟨(R u71 Z749 71),Z4148,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u94 Z1645 94),(R u101 Z2729 101),Z3763⟩,⟨Z948,(R u37 (R u7 Z1962 7) 37),(R Z2884 u64 64),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3949,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1018 u82 82) u116 116),Z2053,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z386,Z4016,Z386,Z386⟩,Z1202,Z2332,Z3351⟩,⟨⟨Z599,Z4100,Z599,Z599⟩,(R u94 (R u90 Z1538 90) 94),Z2486,Z3618⟩,⟨Z782,Z1773,Z2771,Z3854⟩⟩,⟨⟨⟨Z156,Z3966,Z156,Z156⟩,(R Z1074 u69 69),(R (R Z2143 u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z465 u26 26),Z4049,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1228,Z2353,Z3422⟩,⟨⟨Z653,Z4118,Z653,Z653⟩,Z1578,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3666⟩,⟨Z811,(R u37 Z1880 37),Z2796,Z3879⟩⟩,⟨⟨⟨Z287,Z3983,Z287,Z287⟩,(R u7 Z1137 7),Z2207,Z3257⟩,⟨⟨Z500,Z4065,Z500,Z500⟩,Z1379,Z2380,Z3469⟩,⟨⟨(R u7 Z716 7),Z4136,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1603,Z2660,Z3724⟩,⟨Z917,(R u37 Z1913 37),Z2843,Z3910⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4000,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),Z2276,(R Z3316 u124 124)⟩,⟨⟨Z551,Z4083,Z551,Z551⟩,Z1447,Z2450,Z3528⟩,⟨⟨Z761,Z4152,Z761,Z761⟩,(R u101 (R u65 Z1692 65) 101),(R u101 Z2746 101),Z3778⟩,⟨Z956,(R u101 (R u71 Z1988 71) 101),(R Z2906 u116 116),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3937,(R u1 Z7 1),(R u1 Z7 1)⟩,Z970,Z2022,(R Z2911 u116 116)⟩,⟨⟨(R u7 Z341 7),(R Z4005 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1187,(R u101 Z2304 101),Z3322⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4089,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z1473 u25 25) u61 61),(R (R Z2461 u44 44) u64 64),Z3574⟩,⟨⟨Z769,Z4157,Z769,Z769⟩,Z1726,Z2757,Z3810⟩⟩,⟨⟨⟨Z61,Z3954,Z61,Z61⟩,Z1025,(R u121 Z2096 121),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z424 65),(R Z4038 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1213,Z2340,Z3373⟩,⟨⟨(R Z621 u5 5),(R Z4106 u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1550 94),(R (R Z2565 u49 49) u58 58),Z3635⟩,⟨Z795,Z1831,Z2780,Z3862⟩⟩,⟨⟨⟨Z163,Z3971,Z163,Z163⟩,Z1082,Z2158,(R u94 Z3188 94)⟩,⟨⟨Z473,Z4054,Z473,Z473⟩,(R u121 (R u90 Z1270 90) 121),Z2362,Z3433⟩,⟨⟨Z665,Z4125,Z665,Z665⟩,Z1585,Z2649,Z3689⟩,⟨(R u65 Z851 65),(R u101 Z1892 101),Z2803,Z3897⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3988,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1146 7),(R Z2219 u123 123),(R Z3263 u123 123)⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,(R Z1393 u123 123),Z2389,Z3501⟩,⟨⟨(R u71 Z736 71),Z4141,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2665,Z3752⟩,⟨Z924,(R u101 Z1934 101),Z2872,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z991 u28 28),Z2030,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨Z360,Z4009,Z360,Z360⟩,Z1194,(R u101 Z2316 101),Z3328⟩,⟨⟨Z575,Z4093,Z575,Z575⟩,Z1499,Z2470,Z3610⟩,⟨⟨Z773,Z4161,Z773,Z773⟩,Z1732,Z2764,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3958,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1038,(R u121 Z2109 121),(R u121 Z3142 121)⟩,⟨⟨Z441,Z4042,Z441,Z441⟩,Z1220,Z2344,Z3385⟩,⟨⟨Z638,(R Z4110 u100 100),Z638,Z638⟩,Z1556,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3653⟩,⟨Z802,(R Z1842 u44 44),Z2786,Z3868⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3975,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R Z1097 u30 30),(R Z2167 u122 122),(R Z3205 u122 122)⟩,⟨⟨(R u90 Z482 90),Z4058,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u121 Z1277 121),Z2369,Z3439⟩,⟨⟨(R Z676 u30 30),Z4129,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1590,Z2653,Z3707⟩,⟨Z868,(R u101 (R Z1904 u69 69) 101),Z2810,Z3901⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3992,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1163 71),Z2250,Z3298⟩,⟨⟨Z535,Z4074,Z535,Z535⟩,Z1425,Z2418,Z3510⟩,⟨⟨(R u71 Z745 71),Z4145,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1635 94),(R u37 Z2710 37),Z3759⟩,⟨Z943,(R u101 Z1939 101),(R Z2881 u64 64),Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3946,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R Z995 u28 28),Z2035,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u71 Z368 71),Z4013,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1198,Z2325,Z3337⟩,⟨⟨Z595,(R Z4097 u124 124),Z595,Z595⟩,(R u94 (R u90 Z1533 90) 94),Z2482,Z3615⟩,⟨⟨Z777,(R Z4165 u124 124),Z777,Z777⟩,(R (R Z1760 u66 66) u100 100),Z2768,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3963,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1070 u69 69),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z453,Z4046,Z453,Z453⟩,Z1225,Z2348,Z3397⟩,⟨⟨(R Z649 u69 69),Z4114,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1560,Z2613,Z3661⟩,⟨Z806,(R u37 Z1875 37),Z2793,Z3876⟩⟩,⟨⟨⟨Z267,Z3979,Z267,Z267⟩,(R u94 Z1104 94),(R (R Z2192 u41 41) u44 44),Z3251⟩,⟨⟨Z496,(R Z4062 u124 124),Z496,Z496⟩,Z1341,Z2374,Z3452⟩,⟨⟨(R u7 Z707 7),Z4133,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1597,Z2657,Z3713⟩,⟨Z880,(R u37 Z1908 37),Z2837,Z3907⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3996 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1171 71),(R (R Z2273 u100 100) u124 124),Z3305⟩,⟨⟨Z544,Z4078,Z544,Z544⟩,(R u90 Z1432 90),Z2432,Z3517⟩,⟨⟨(R u71 Z751 71),Z4149,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1657,(R u101 Z2734 101),Z3764⟩,⟨Z950,(R u37 (R u7 Z1971 7) 37),(R Z2885 u64 64),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3950,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1020 u82 82) u116 116),Z2057,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u1 Z389 1),Z4034,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1205,Z2333,Z3352⟩,⟨⟨Z602,Z4101,Z602,Z602⟩,(R u94 (R u90 Z1539 90) 94),Z2487,Z3619⟩,⟨Z788,Z1791,Z2772,Z3858⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,Z1076,Z2148,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z467,Z4050,Z467,Z467⟩,Z1231,Z2356,Z3424⟩,⟨⟨Z656,Z4120,Z656,Z656⟩,Z1579,(R (R Z2643 u113 113) u116 116),Z3668⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),Z2797,Z3880⟩⟩,⟨⟨⟨Z288,Z3984,Z288,Z288⟩,(R u7 Z1139 7),Z2209,(R Z3258 u123 123)⟩,⟨⟨Z503,Z4066,Z503,Z503⟩,(R Z1389 u123 123),Z2381,Z3470⟩,⟨⟨(R u7 Z719 7),(R Z4137 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1606,Z2661,Z3733⟩,⟨Z918,(R u37 Z1915 37),Z2850,Z3914⟩⟩,⟨⟨⟨Z334,Z4001,Z334,Z334⟩,Z1177,(R u37 Z2278 37),Z3317⟩,⟨⟨Z557,Z4085,Z557,Z557⟩,(R (R Z1468 u25 25) u30 30),(R (R Z2456 u44 44) u64 64),Z3534⟩,⟨⟨Z762,Z4153,Z762,Z762⟩,(R u101 (R u65 Z1698 65) 101),(R Z2748 u113 113),Z3780⟩,⟨Z958,(R u101 (R u71 Z1997 71) 101),(R Z2907 u116 116),(R Z3933 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3938,(R u1 Z16 1),(R u1 Z16 1)⟩,Z982,Z2025,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z342 7),Z4006,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1189,(R u101 Z2307 101),Z3324⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4090,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u94 Z1475 94),Z2462,Z3589⟩,⟨⟨Z770,Z4158,Z770,Z770⟩,Z1727,Z2758,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3955,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1028,(R u121 Z2100 121),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z428 65),Z4039,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1215,Z2341,Z3380⟩,⟨⟨(R Z625 u5 5),(R Z4107 u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1553,(R Z2567 u58 58),Z3641⟩,⟨Z797,Z1834,Z2781,Z3863⟩⟩,⟨⟨⟨Z164,Z3972,Z164,Z164⟩,Z1083,Z2161,Z3198⟩,⟨⟨(R u90 Z476 90),Z4055,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u121 (R u90 Z1271 90) 121),Z2366,Z3434⟩,⟨⟨Z670,(R Z4126 u124 124),Z670,Z670⟩,Z1586,Z2650,Z3690⟩,⟨(R u65 Z854 65),(R u101 Z1898 101),Z2804,Z3898⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3989,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1148 7),(R Z2220 u123 123),Z3292⟩,⟨⟨Z526,Z4071,Z526,Z526⟩,(R u90 Z1421 90),Z2408,Z3505⟩,⟨⟨(R u71 Z739 71),Z4142,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1630 u30 30) u64 64),Z2666,Z3753⟩,⟨Z926,(R u101 Z1936 101),Z2875,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z992 u28 28),Z2031,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u71 Z365 71),Z4010,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1195,(R u101 Z2317 101),Z3331⟩,⟨⟨Z581,Z4094,Z581,Z581⟩,(R u94 (R u90 Z1527 90) 94),Z2472,Z3611⟩,⟨⟨Z774,(R Z4162 u124 124),Z774,Z774⟩,Z1734,Z2765,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3959,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),Z2112,(R u121 Z3143 121)⟩,⟨⟨Z444,Z4043,Z444,Z444⟩,Z1221,Z2345,Z3386⟩,⟨⟨Z644,(R (R Z4111 u100 100) u124 124),Z644,Z644⟩,Z1557,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3654⟩,⟨Z803,(R Z1843 u44 44),Z2790,Z3873⟩⟩,⟨⟨⟨Z247,Z3976,Z247,Z247⟩,(R Z1098 u30 30),(R Z2168 u122 122),Z3211⟩,⟨⟨(R u90 Z485 90),Z4059,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u94 (R u90 Z1320 90) 94),Z2370,Z3443⟩,⟨⟨(R Z677 u30 30),Z4130,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1592,Z2654,Z3708⟩,⟨Z871,Z1905,Z2832,Z3902⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3993,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1165 71),Z2253,Z3299⟩,⟨⟨Z538,Z4075,Z538,Z538⟩,Z1426,Z2420,Z3512⟩,⟨⟨(R u71 Z746 71),Z4146,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u94 Z1636 94),(R u37 Z2716 37),Z3760⟩,⟨Z945,(R u101 Z1940 101),Z2882,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3947,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z996 u28 28),Z2051,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u71 Z369 71),(R Z4014 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1199,Z2329,Z3338⟩,⟨⟨Z596,(R Z4098 u124 124),Z596,Z596⟩,(R u94 Z1534 94),Z2484,Z3616⟩,⟨⟨Z778,(R Z4166 u124 124),Z778,Z778⟩,(R (R Z1761 u66 66) u100 100),Z2769,Z3831⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,(R Z1072 u69 69),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3155⟩,⟨⟨Z455,(R Z4047 u124 124),Z455,Z455⟩,Z1226,Z2349,Z3403⟩,⟨⟨(R Z651 u69 69),Z4115,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1562,Z2639,Z3663⟩,⟨Z807,(R u37 Z1876 37),Z2794,Z3877⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3980,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u94 Z1117 94),Z2201,Z3252⟩,⟨⟨Z497,Z4063,Z497,Z497⟩,(R (R Z1362 u25 25) u28 28),Z2377,Z3454⟩,⟨⟨(R u7 Z710 7),Z4134,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1598,Z2658,Z3715⟩,⟨Z883,(R u37 Z1910 37),Z2839,Z3908⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3997,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1172 71),(R (R Z2274 u100 100) u124 124),Z3306⟩,⟨⟨Z545,(R Z4079 u100 100),Z545,Z545⟩,(R u90 Z1434 90),Z2434,Z3519⟩,⟨⟨Z758,(R Z4150 u124 124),Z758,Z758⟩,(R u37 (R u1 Z1666 1) 37),(R u101 Z2740 101),Z3775⟩,⟨Z952,(R u37 (R u7 Z1973 7) 37),Z2887,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1021 u116 116),(R Z2059 u100 100),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u1 Z398 1),Z4035,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1206,Z2335,Z3353⟩,⟨⟨Z605,Z4102,Z605,Z605⟩,(R u94 (R u90 Z1543 90) 94),Z2560,Z3620⟩,⟨Z790,(R Z1813 u100 100),Z2773,Z3859⟩⟩,⟨⟨⟨Z159,(R Z3968 u100 100),Z159,Z159⟩,Z1077,Z2150,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨(R u90 Z469 90),Z4051,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1232,Z2358,Z3425⟩,⟨⟨Z659,Z4122,Z659,Z659⟩,Z1580,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3670⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),Z2798,Z3881⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3985,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1141 7),Z2211,(R Z3259 u123 123)⟩,⟨⟨Z519,(R Z4067 u100 100),Z519,Z519⟩,(R Z1390 u123 123),Z2382,Z3475⟩,⟨⟨(R u7 Z722 7),Z4138,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1614,Z2662,Z3742⟩,⟨Z919,Z1931,Z2855,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4002,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1182,(R u37 Z2285 37),Z3318⟩,⟨⟨(R Z567 u28 28),Z4086,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z2457 u44 44),Z3545⟩,⟨⟨Z764,Z4154,Z764,Z764⟩,(R u101 (R u65 Z1703 65) 101),Z2753,Z3782⟩,⟨Z961,(R u101 (R u71 Z1999 71) 101),(R Z2908 u116 116),(R Z3934 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3939,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z986,Z2028,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z343 7),Z4007,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1191,(R u101 Z2310 101),Z3325⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4091,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u94 Z1476 94),Z2463,Z3591⟩,⟨⟨Z771,(R Z4159 u124 124),Z771,Z771⟩,Z1728,Z2760,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3956,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨Z436,Z4040,Z436,Z436⟩,Z1217,Z2342,Z3382⟩,⟨⟨Z626,(R Z4108 u100 100),Z626,Z626⟩,Z1554,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3645⟩,⟨Z799,Z1837,Z2783,Z3864⟩⟩,⟨⟨⟨Z184,Z3973,Z184,Z184⟩,Z1092,(R Z2164 u122 122),(R u94 Z3200 94)⟩,⟨⟨(R u90 Z478 90),Z4056,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u121 Z1274 121),Z2367,Z3436⟩,⟨⟨(R Z673 u30 30),(R Z4127 u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1588,Z2651,Z3691⟩,⟨(R (R Z859 u82 82) u113 113),(R u101 Z1899 101),Z2806,Z3899⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3990,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1149 7),(R Z2221 u123 123),Z3293⟩,⟨⟨Z529,Z4072,Z529,Z529⟩,(R u90 Z1422 90),Z2411,Z3506⟩,⟨⟨(R u71 Z740 71),Z4143,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1631 u28 28) u64 64),Z2667,Z3754⟩,⟨Z928,(R u101 Z1937 101),Z2878,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,Z993,Z2033,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u71 Z366 71),Z4011,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1196,(R u101 Z2320 101),Z3333⟩,⟨⟨Z593,Z4095,Z593,Z593⟩,(R u94 (R u90 Z1531 90) 94),Z2479,Z3613⟩,⟨⟨Z775,Z4163,Z775,Z775⟩,Z1735,Z2766,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3960,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1049 u5 5),Z2117,(R u121 Z3144 121)⟩,⟨⟨Z447,Z4044,Z447,Z447⟩,Z1223,Z2346,Z3388⟩,⟨⟨(R Z646 u69 69),(R Z4112 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1558,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3656⟩,⟨Z804,(R Z1844 u44 44),Z2791,Z3874⟩⟩,⟨⟨⟨Z261,(R Z3977 u124 124),Z261,Z261⟩,(R Z1100 u30 30),(R Z2169 u122 122),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z488 u66 66),Z4060,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u94 (R u90 Z1326 90) 94),Z2372,Z3446⟩,⟨⟨(R Z678 u30 30),Z4131,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1594,Z2655,Z3710⟩,⟨Z876,(R u37 Z1906 37),Z2833,Z3905⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3994,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1167 71),Z2256,Z3300⟩,⟨⟨Z540,(R Z4076 u124 124),Z540,Z540⟩,Z1428,Z2427,Z3514⟩,⟨⟨(R u71 Z748 71),Z4147,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1641,(R (R Z2722 u49 49) u61 61),Z3762⟩,⟨Z947,(R u101 Z1941 101),(R Z2883 u64 64),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3948 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1017 u82 82),Z2052,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u71 Z370 71),Z4015,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1200,Z2330,Z3339⟩,⟨⟨Z598,Z4099,Z598,Z598⟩,(R u94 (R u90 Z1537 90) 94),Z2485,Z3617⟩,⟨⟨Z780,Z4167,Z780,Z780⟩,Z1765,Z2770,Z3832⟩⟩,⟨⟨⟨Z155,Z3965,Z155,Z155⟩,(R Z1073 u69 69),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3158⟩,⟨⟨Z458,Z4048,Z458,Z458⟩,Z1227,Z2351,Z3415⟩,⟨⟨Z652,Z4116,Z652,Z652⟩,Z1563,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3665⟩,⟨Z810,(R u37 Z1879 37),Z2795,Z3878⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3982,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1132 7),Z2205,Z3253⟩,⟨⟨Z499,Z4064,Z499,Z499⟩,Z1373,Z2378,Z3458⟩,⟨⟨(R u7 Z713 7),Z4135,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1600,Z2659,Z3718⟩,⟨(R Z889 u26 26),(R u37 Z1912 37),Z2841,Z3909⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3998,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),(R (R Z2275 u100 100) u124 124),Z3310⟩,⟨⟨Z546,(R Z4080 u100 100),Z546,Z546⟩,Z1437,Z2435,Z3524⟩,⟨⟨Z759,Z4151,Z759,Z759⟩,(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3776⟩,⟨Z954,(R u37 (R u7 Z1974 7) 37),Z2888,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1022 u82 82) u116 116),(R Z2060 u100 100),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4036,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1209,Z2336,Z3359⟩,⟨⟨Z609,(R Z4103 u100 100),Z609,Z609⟩,(R u94 (R u90 Z1544 90) 94),(R (R Z2562 u49 49) u58 58),Z3632⟩,⟨Z791,(R Z1814 u100 100),Z2776,Z3860⟩⟩,⟨⟨⟨Z160,Z3969,Z160,Z160⟩,Z1079,Z2152,(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨Z470,Z4052,Z470,Z470⟩,(R u121 (R u90 Z1265 90) 121),Z2359,Z3427⟩,⟨⟨Z661,Z4123,Z661,Z661⟩,Z1583,(R (R Z2645 u116 116) u123 123),Z3675⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1890 101),Z2799,Z3895⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3986,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1143 7),Z2214,(R Z3260 u123 123)⟩,⟨⟨Z522,Z4068,Z522,Z522⟩,(R Z1391 u123 123),Z2383,Z3477⟩,⟨⟨(R u7 Z723 7),Z4139,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1627 u28 28) u30 30),Z2663,Z3746⟩,⟨Z921,(R u101 Z1932 101),Z2858,Z3919⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4003,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1183,(R u37 Z2291 37),Z3319⟩,⟨⟨(R Z568 u44 44),Z4087,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z2458 u44 44) u64 64),Z3550⟩,⟨⟨Z765,(R Z4155 u124 124),Z765,Z765⟩,Z1712,Z2754,Z3783⟩,⟨Z964,(R u101 (R u71 Z2000 71) 101),Z2909,Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
