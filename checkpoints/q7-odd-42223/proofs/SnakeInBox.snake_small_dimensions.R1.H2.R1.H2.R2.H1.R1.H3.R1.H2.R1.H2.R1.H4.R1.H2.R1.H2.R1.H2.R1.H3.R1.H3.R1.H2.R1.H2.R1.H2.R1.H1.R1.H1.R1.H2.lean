import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2478386 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260687) (lf 155653) (lf 155653)) (lf 11476967587) (lf 140200686117023) (lf 53332689952801)) (node (node (lf 5436219409) (lf 3195235) (lf 5436219409) (lf 5436219409)) (lf 468396903785332744) (lf 468418346611163144) (lf 1908841)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 16040452263) (lf 51132995510293) (lf 131407344877742)) (node (lf 2214846487) (lf 2039977) (lf 4501428942933745877018) (lf 1007723))) (node (node (node (lf 11074117765) (lf 3195173) (lf 11074117765) (lf 11074117765)) (lf 95119098552483) (lf 35738289045536) (lf 1859683)) (node (node (lf 3025491222364862709779) (lf 109961363914776) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 102816082649251) (lf 15705260236) (lf 136904835899593)) (node (node (lf 14563877015) (lf 126456320278586) (lf 14563877015) (lf 14563877015)) (lf 797232803100295312) (lf 9002984002601856041108) (lf 2007251)) (node (lf 14966579355) (lf 9224227823600260169882) (lf 6241869853) (lf 8188166236))) (node (node (node (lf 110511187370117) (lf 3277117) (lf 110511187370117) (lf 110511187370117)) (lf 1368103) (lf 11953868503918762827780) (lf 59930162520133)) (node (node (lf 10182981044251920580612) (lf 123155772080156) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 3984766962290204688396) (lf 15906611405) (lf 4501501009324950700074)) (node (node (lf 837756402579759250) (lf 1638472) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550824083) (lf 9076798002144061472918) (lf 16443547861)) (node (lf 53330676293661) (lf 12685107357) (lf 123709890863261) (lf 141304358887615))) (node (node (node (lf 918828891648401540) (lf 3162443) (lf 918828891648401540) (lf 918828891648401540)) (lf 100617059360931) (lf 56630687899719) (lf 61029942616135)) (node (node (lf 1237015) (lf 1376296) (lf 1237015) (lf 1237015)) (lf 3288719399) (lf 6107603027) (lf 13429720636300764741676)) (node (node (lf 88521223397517) (lf 125359358771296) (lf 88521223397517) (lf 88521223397517)) (lf 531454995955236886) (lf 119311307448473) (lf 16712130775)) (node (lf 106113677893777) (lf 69823350956063) (lf 12913288357932669026334) (lf 3227907)))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 1335429) (lf 1335429)) (lf 15235113123) (lf 140200551866543) (lf 53332488618016)) (node (node (lf 14026940557) (lf 3285391) (lf 14026940557) (lf 14026940557)) (lf 32438747504683) (lf 128107132035271) (lf 66527500755017)) (node (node (lf 963870386419859607) (lf 123157516910646) (lf 963870386419859607) (lf 963870386419859607)) (lf 35737416622125) (lf 414377900465750036) (lf 974931)) (node (lf 4228112411) (lf 4501284810151336230954) (lf 14832853147) (lf 8523833435))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565667) (lf 12953460897) (lf 7181492323)) (node (node (lf 10403111059) (lf 126454038577176) (lf 10403111059) (lf 10403111059)) (lf 1053944579064422562) (lf 7315529805) (lf 1117020816129425576)) (node (node (lf 7969714099905612644488) (lf 116561118134336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405347) (lf 47834326425623) (lf 2023635)) (node (lf 8191210140627843104918) (lf 4362575931) (lf 6510321741) (lf 7248511036))) (node (node (node (lf 900812294652559497) (lf 3277119) (lf 900812294652559497) (lf 900812294652559497)) (lf 30239724216359) (lf 125907840344261) (lf 486445941139456036)) (node (node (lf 10537312403) (lf 136349911810076) (lf 10537312403) (lf 10537312403)) (lf 95119232770189) (lf 1712209) (lf 15906726059)) (node (node (lf 33537319477275) (lf 123159530176596) (lf 33537319477275) (lf 33537319477275)) (lf 1548437) (lf 136903762043093) (lf 8523817079)) (node (lf 53330676293649) (lf 106115557073053) (lf 995415378645057692) (lf 9445881521099733975230))) (node (node (node (lf 1302673) (lf 3293515) (lf 1302673) (lf 1302673)) (lf 1035923583082487970) (lf 127008023060679) (lf 4353927054535982596134)) (node (node (lf 47830836387863) (lf 102266124582956) (lf 47830836387863) (lf 47830836387863)) (lf 7449468971) (lf 12470404365078758055954) (lf 130307833233580)) (node (node (lf 103914386186381) (lf 139653010145376) (lf 103914386186381) (lf 103914386186381)) (lf 12282290327) (lf 136903761928345) (lf 16577781975)) (node (lf 123705863905425) (lf 69823216705583) (lf 140202833862871) (lf 3293443)))) (node (node (node (node (lf 1409359877) (lf 3195163) (lf 1409359877) (lf 1409359877)) (lf 55528088969251) (lf 7084410014100092207262) (lf 123710025179297)) (node (node (lf 14027071633) (lf 3187075) (lf 14027071633) (lf 14027071633)) (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 66527500738601)) (node (node (lf 13745439023113) (lf 136351656640566) (lf 13745439023113) (lf 13745439023113)) (lf 35737416605713) (lf 121510330785989) (lf 1007667)) (node (lf 6375858207) (lf 4501284809600976371738) (lf 14698569883) (lf 17114816747))) (node (node (node (lf 40134925950981) (lf 3195179) (lf 40134925950981) (lf 40134925950981)) (lf 11342749829) (lf 1613893) (lf 15504023779)) (node (node (lf 15944596496403) (lf 92369446043676) (lf 15944596496403) (lf 15944596496403)) (lf 59926403964965) (lf 7315628109) (lf 1925227)) (node (node (lf 87421711769747) (lf 126456722931776) (lf 87421711769747) (lf 87421711769747)) (lf 1499315) (lf 531472590289027094) (lf 2056371)) (node (lf 35736342749209) (lf 4362575917) (lf 6241820701) (lf 69826438225983))) (node (node (node (lf 9887797121270329483268) (lf 3195205) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10846928735012546469922) (lf 125907571875973) (lf 128108474425541)) (node (node (lf 117108525703317) (lf 102265856147496) (lf 117108525703317) (lf 117108525703317)) (lf 6936768500368374268044) (lf 1513254010118275088) (lf 9224444023324234498218)) (node (node (lf 33537319477269) (lf 136353669906516) (lf 33537319477269) (lf 33537319477269)) (lf 1499191) (lf 123709622509721) (lf 8523800679)) (node (lf 88521357631641) (lf 35738356244535) (lf 53332690034719) (lf 141304358969569))) (node (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (lf 22542605918217) (lf 1646665) (lf 131407277777095)) (node (node (lf 10256632915856673923090) (lf 117659287601196) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11879702699) (lf 14698602707) (lf 69826438324327)) (node (node (lf 121508719763613) (lf 139653278580836) (lf 121508719763613) (lf 121508719763613)) (lf 1499289) (lf 9150593986187708924056) (lf 2039929)) (node (lf 1335331) (lf 96114251527134608856825886) (lf 140202699612319) (lf 3227913)))) (node (node (node (node (lf 2483134469) (lf 3178785) (lf 2483134469) (lf 2483134469)) (lf 55528088969221) (lf 35738356260897) (lf 9445746397716005191840)) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (lf 102816082665643) (lf 181426532859980) (lf 128108608659657)) (node (node (lf 13745371906056) (lf 116560715481146) (lf 13745371906056) (lf 13745371906056)) (lf 97318524526761) (lf 121510330671253) (lf 549504032302579762)) (node (lf 12819112095) (lf 9224227824150620029098) (lf 53332555817045) (lf 16846119099))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 40134926082057) (lf 40134926082057)) (lf 15369347237) (lf 46734143692805) (lf 15504007331)) (node (node (lf 46731190542357) (lf 105563585773596) (lf 46731190542357) (lf 46731190542357)) (lf 59927477723173) (lf 14027432077) (lf 7449960547)) (node (node (lf 120407060603027) (lf 117661166649416) (lf 120407060603027) (lf 120407060603027)) (lf 12550856883) (lf 9076798002144061571270) (lf 9224480056518695862450)) (node (lf 35736342732825) (lf 12953559227) (lf 123709890977949) (lf 572024230268092478))) (node (node (node (lf 112710479126669) (lf 3211591) (lf 112710479126669) (lf 112710479126669)) (lf 96218610196643) (lf 954875284611965060) (lf 9003056068993060733092)) (node (node (lf 10537312389) (lf 117659019165736) (lf 10537312389) (lf 10537312389)) (lf 8707709974640019669132) (lf 123709085524113) (lf 7315742765)) (node (node (lf 3394345040695296950284) (lf 126458199326806) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 34638307581975) (lf 123709622493385) (lf 7986798647)) (node (lf 123705863954585) (lf 35738356211759) (lf 69825364451415) (lf 141303889002688))) (node (node (node (lf 3288473609) (lf 3244383) (lf 3288473609) (lf 3288473609)) (lf 26940786647049) (lf 44535120437257) (lf 8781695141208057757862)) (node (node (lf 118207768879251) (lf 1409068) (lf 118207768879251) (lf 118207768879251)) (lf 11745452199) (lf 1744981) (lf 1648386740300103726)) (node (node (lf 8117414157133615939724) (lf 2031736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1581225) (lf 6241869851) (lf 16712016089)) (node (lf 6644097059) (lf 106115691405471) (lf 1144036915530088606) (lf 3326221))))) (node (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (lf 15235063971) (lf 105015911309487) (lf 53332622934096)) (node (node (lf 2951695242168969035784) (lf 3309933) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 468400752277372936) (lf 468418346611146760) (lf 66527500755045)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (lf 16040583343) (lf 50583239802948) (lf 139654017663150)) (node (lf 4228128799) (lf 2039961) (lf 14967087323) (lf 1007707))) (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (lf 11342749859) (lf 35738154827808) (lf 6913040483)) (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (lf 129205167022243) (lf 1679437) (lf 136904835899561)) (node (node (lf 14563877013) (lf 1523770) (lf 14563877013) (lf 14563877013)) (lf 864788446912512144) (lf 9003002017000365523092) (lf 2007219)) (node (lf 12819095703) (lf 1548349) (lf 53332555767885) (lf 8188166204))) (node (node (node (lf 110511187435657) (lf 3326269) (lf 110511187435657) (lf 110511187435657)) (lf 25841275035683) (lf 11953940561512800755716) (lf 55531981545509)) (node (node (lf 86321931657363) (lf 125354795368476) (lf 86321931657363) (lf 86321931657363)) (lf 3984766960640735870988) (lf 14832738445) (lf 16040960235)) (node (node (lf 981871590655615122) (lf 136352864600136) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548467) (lf 9076798001593970114710) (lf 2007269)) (node (lf 35736342700049) (lf 103916399599773) (lf 121510330736797) (lf 141304358756543))) (node (node (node (lf 253969) (lf 3195211) (lf 253969) (lf 253969)) (lf 127005875298467) (lf 179226167279687) (lf 61029808365639)) (node (node (lf 30238247673875) (lf 136350717116456) (lf 30238247673875) (lf 30238247673875)) (lf 4228259887) (lf 5704933395) (lf 130307900350637)) (node (node (lf 103914654638235) (lf 126458870415456) (lf 103914654638235) (lf 103914654638235)) (lf 531458844581478422) (lf 136903762026649) (lf 17114783975)) (node (lf 123705863938193) (lf 34638576148527) (lf 12913288357382577635358) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 140200551866527) (lf 141302345490653)) (node (node (lf 10805715081) (lf 3309935) (lf 10805715081) (lf 10805715081)) (lf 32438613270563) (lf 128107668906183) (lf 66527500754985)) (node (node (lf 963870386419851410) (lf 125356540198966) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737416622121) (lf 50583239688212) (lf 974899)) (node (lf 6375596059) (lf 4501284810151336230938) (lf 14967070931) (lf 8523833403))) (node (node (node (lf 1122313) (lf 3260711) (lf 1122313) (lf 1122313)) (lf 15369281699) (lf 17248559281) (lf 6913024035)) (node (node (lf 14161240211) (lf 1245208) (lf 14161240211) (lf 14161240211)) (lf 1417261) (lf 6241755205) (lf 1049465172316979368)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 3691405331) (lf 52232641372183) (lf 2023603)) (node (lf 1318945) (lf 4094124077) (lf 53332555702301) (lf 2089087))) (node (node (node (lf 1155085) (lf 3309887) (lf 1155085) (lf 1155085)) (lf 56628003282983) (lf 112713432342661) (lf 468429893160960036)) (node (node (lf 117108525670547) (lf 139648446742556) (lf 117108525670547) (lf 117108525670547)) (lf 130303739125925) (lf 53331750395977) (lf 16040943843)) (node (node (lf 51129505521691) (lf 125358553464916) (lf 51129505521691) (lf 51129505521691)) (lf 1351829) (lf 119311441764505) (lf 8121147495)) (node (lf 87045020344130017658339344) (lf 12684992669) (lf 1826911) (lf 9445881521099197104318))) (node (node (node (lf 1433745) (lf 3342667) (lf 1433745) (lf 1433745)) (lf 1035927981531660455) (lf 14362935495) (lf 4353900032388126785574)) (node (node (lf 47832447000599) (lf 105564659515436) (lf 47832447000599) (lf 47832447000599)) (lf 4228243495) (lf 14430150867) (lf 130307833036972)) (node (node (lf 121506572230797) (lf 126459138850916) (lf 121506572230797) (lf 121506572230797)) (lf 9076653868811560468630) (lf 9150593986187843240136) (lf 16577781943)) (node (lf 123708011454609) (lf 69823216705567) (lf 123710025162911) (lf 3326211)))) (node (node (node (node (lf 2483101701) (lf 3244315) (lf 2483101701) (lf 2483101701)) (lf 55528357404707) (lf 9371810785588483047582) (lf 141302345441441)) (node (node (lf 14027202705) (lf 3219847) (lf 14027202705) (lf 14027202705)) (lf 10994736881380318609451) (lf 8560262142083443753096) (lf 57731139051561)) (node (node (lf 18143619768329) (lf 139650191573046) (lf 18143619768329) (lf 18143619768329)) (lf 35737416572945) (lf 117112149942421) (lf 811091)) (node (lf 3468267126628559306774) (lf 105015911211163) (lf 16846119067) (lf 17114816731))) (node (node (node (lf 22541666230281) (lf 3260715) (lf 22541666230281) (lf 22541666230281)) (lf 15369314469) (lf 46734412161093) (lf 15772459235)) (node (node (lf 46730922074131) (lf 94568469331996) (lf 46730922074131) (lf 46730922074131)) (lf 33538393350181) (lf 7315496973) (lf 7449976939)) (node (node (lf 102815008792731) (lf 1572928) (lf 102815008792731) (lf 102815008792731)) (lf 1532083) (lf 531476438915268630) (lf 1859795)) (node (lf 53328528793625) (lf 4362575901) (lf 6241755165) (lf 572024230805094494))) (node (node (node (lf 86321394720901) (lf 3227973) (lf 86321394720901) (lf 86321394720901)) (lf 10847144907794660253730) (lf 125908377247941) (lf 9003074085041039229124)) (node (node (lf 10268876933) (lf 105564391079976) (lf 10268876933) (lf 10268876933)) (lf 8707709976289488486564) (lf 1513262256791060496) (lf 1941613)) (node (node (lf 51129505521685) (lf 139652204838996) (lf 51129505521685) (lf 51129505521685)) (lf 34638307680295) (lf 136903762043081) (lf 8523800663)) (node (lf 106113677910173) (lf 35738356244527) (lf 69825498701911) (lf 141304358772929))) (node (node (node (lf 2214731789) (lf 3227987) (lf 2214731789) (lf 2214731789)) (lf 26940786663433) (lf 44535120453701) (lf 131407143526599)) (node (node (lf 10256777031044749778962) (lf 123156845821996) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11879702695) (lf 14430134419) (lf 69826438324271)) (node (node (lf 6936696433977169445004) (lf 1884262) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 2039991) (lf 6376104027) (lf 17249018103)) (node (lf 2617548835) (lf 96114251527134608588390430) (lf 140202699579551) (lf 3326217)))) (node (node (node (node (lf 2483200005) (lf 3211553) (lf 2483200005) (lf 2483200005)) (lf 55528357404677) (lf 35738356162593) (lf 9445746397716005126304)) (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 102815948431523) (lf 1794253) (lf 128108608659625)) (node (node (lf 17593863946248) (lf 117660227125306) (lf 17593863946248) (lf 17593863946248)) (lf 106114751783085) (lf 9003002018649834406084) (lf 2023669)) (node (lf 14966595743) (lf 9224227824150620029082) (lf 6510321755) (lf 1144052309766652090))) (node (node (node (lf 9740205143287027277828) (lf 3211569) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 125905692565637) (lf 55530236715013) (lf 15772442787)) (node (node (lf 46730922074117) (lf 109961632350236) (lf 46730922074117) (lf 46730922074117)) (lf 2213825486369090469900) (lf 14832738501) (lf 8255299691)) (node (node (lf 120409073885339) (lf 123158724870216) (lf 120409073885339) (lf 120409073885339)) (lf 12282388643) (lf 8191327264458147414166) (lf 16712114405)) (node (lf 53328528777241) (lf 106115557187757) (lf 121510733455517) (lf 572022031244836926))) (node (node (node (lf 95118293049477) (lf 3227975) (lf 95118293049477) (lf 95118293049477)) (lf 100616656707747) (lf 1026932878649892996) (lf 9003074083391570215076)) (node (node (lf 117108525670533) (lf 123156577386536) (lf 117108525670533) (lf 117108525670533)) (lf 8707709976289488437388) (lf 114912656949392) (lf 7315693645)) (node (node (lf 3394471143134332141588) (lf 1753174) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 279253416822489110) (lf 136904298930389) (lf 7986667575)) (node (lf 123708011454623) (lf 35738356211743) (lf 69825364451359) (lf 3162371))) (node (node (node (lf 5435957257) (lf 3277151) (lf 5435957257) (lf 5435957257)) (lf 57727649128457) (lf 57729796874249) (lf 9076843046387410583718)) (node (node (lf 118209782161559) (lf 136350985551916) (lf 118209782161559) (lf 118209782161559)) (lf 12819226795) (lf 51132995625029) (lf 1648386740300070958)) (node (node (lf 8117414155484147122316) (lf 2080894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1581209) (lf 6376087635) (lf 9445854497302812360920)) (node (lf 3422904355) (lf 140200686117051) (lf 1843297) (lf 3162383))))) (node (node (node (node (node (lf 141839281831940) (lf 3326223) (lf 141839281831940) (lf 141839281831940)) (lf 11476983971) (lf 105015911309471) (lf 53332622934048)) (node (node (lf 10805715085) (lf 3211631) (lf 10805715085) (lf 10805715085)) (lf 468400752277356552) (lf 119310502125765) (lf 57731273498697)) (node (node (lf 819742003801809042) (lf 116560447045686) (lf 819742003801809042) (lf 819742003801809042)) (lf 1450033) (lf 50583239802900) (lf 1007735)) (node (lf 6375612447) (lf 1116998272919339160) (lf 14832853203) (lf 1007675))) (node (node (node (lf 13221666949) (lf 3162407) (lf 13221666949) (lf 13221666949)) (lf 125905424130211) (lf 12953575601) (lf 7181475939)) (node (node (lf 10403094675) (lf 117657945423896) (lf 10403094675) (lf 10403094675)) (lf 1053937981860438178) (lf 5436448837) (lf 128108474212521)) (node (node (lf 14563942553) (lf 139650460008506) (lf 14563942553) (lf 14563942553)) (lf 1466419) (lf 9003002018649834291348) (lf 2056439)) (node (lf 14966579351) (lf 35738222026797) (lf 6510321749) (lf 8188035132))) (node (node (node (lf 756688309946753156) (lf 3162431) (lf 756688309946753156) (lf 756688309946753156)) (lf 30239321546787) (lf 11953940565911115702276) (lf 59930162274341)) (node (node (lf 10268876947) (lf 126454307012636) (lf 10268876947) (lf 10268876947)) (lf 3984766962290204639244) (lf 15906480269) (lf 15906726115)) (node (node (lf 981886983952621714) (lf 139651399532616) (lf 981886983952621714) (lf 981886983952621714)) (lf 1466533) (lf 123709622509781) (lf 2007253)) (node (lf 53328528744465) (lf 12953559213) (lf 1008927827197329612) (lf 9445881521099734106334))) (node (node (node (lf 385041) (lf 3244363) (lf 385041) (lf 385041)) (lf 127005875364007) (lf 179227241021511) (lf 61029808136231)) (node (node (lf 47830433718291) (lf 139649252048936) (lf 47830433718291) (lf 47830433718291)) (lf 7449485359) (lf 6107619411) (lf 130307497500845)) (node (node (lf 121506840682651) (lf 1835104) (lf 121506840682651) (lf 121506840682651)) (lf 12819292327) (lf 136904298930377) (lf 17114783959)) (node (lf 123708011454621) (lf 34638576148511) (lf 123710025195735) (lf 3260675)))) (node (node (node (node (lf 10872832132) (lf 3277079) (lf 10872832132) (lf 10872832132)) (lf 1351717) (lf 140200551833775) (lf 123710025212065)) (node (node (lf 11879456905) (lf 3342703) (lf 11879456905) (lf 11879456905)) (lf 32438747488291) (lf 128107668906121) (lf 57731273269289)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 35737416605737) (lf 121510599237843) (lf 1007715)) (node (lf 4228112407) (lf 4501284810151336165402) (lf 16846151899) (lf 8255266875))) (node (node (node (lf 22541666164741) (lf 3309863) (lf 22541666164741) (lf 22541666164741)) (lf 11611218085) (lf 17248559265) (lf 7181459491)) (node (node (lf 7748434236364146507923) (lf 136349643374616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59926672416811) (lf 7315497029) (lf 1117020816129196200)) (node (node (lf 10404368998033204142098) (lf 123158187999296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840803) (lf 531476438915366982) (lf 2056419)) (node (lf 18144022470681) (lf 4094124061) (lf 6510321693) (lf 69827243663455))) (node (node (node (lf 42334217805837) (lf 3350935) (lf 42334217805837) (lf 42334217805837)) (lf 56628540153895) (lf 125908377215173) (lf 486444291670442020)) (node (node (lf 14295408787) (lf 94569274638376) (lf 14295408787) (lf 14295408787)) (lf 130303739125901) (lf 53331750395921) (lf 16040943787)) (node (node (lf 33537051025429) (lf 126458065109076) (lf 33537051025429) (lf 33537051025429)) (lf 2007205) (lf 123709622509769) (lf 8121147479)) (node (lf 87046200935750735069642768) (lf 864795044787617948) (lf 53332690034775) (lf 9445881518900173848766))) (node (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (lf 1384489) (lf 15436677319) (lf 4353927054535982366758)) (node (node (lf 47832446984211) (lf 109962706092076) (lf 47832446984211) (lf 47832446984211)) (lf 7449468967) (lf 14698586323) (lf 130307430383788)) (node (node (lf 121508719730843) (lf 1867876) (lf 121508719730843) (lf 121508719730843)) (lf 1581239) (lf 9150562459341049888920) (lf 16577650871)) (node (lf 7084274890716363292816) (lf 69823216672815) (lf 140202833862815) (lf 3350935)))) (node (node (node (node (lf 4630585349) (lf 3277083) (lf 4630585349) (lf 4630585349)) (lf 24741763391493) (lf 1581121) (lf 9445746397716005191888)) (node (node (lf 7674638256168252833928) (lf 85772107743256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736881380318601250) (lf 745549) (lf 66527500509225)) (node (node (lf 18143619751945) (lf 105565599039546) (lf 18143619751945) (lf 18143619751945)) (lf 11215841098488869093392) (lf 121510599237829) (lf 811059)) (node (lf 10805829787) (lf 102816351084699) (lf 9224371956933029675162) (lf 17114816699))) (node (node (node (lf 40133852274697) (lf 3309867) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130181) (lf 55530505183301) (lf 15369789603)) (node (node (lf 46731190509587) (lf 100066027552796) (lf 46731190509587) (lf 46731190509587)) (lf 59926672416805) (lf 14027432133) (lf 7315742819)) (node (node (lf 120407194837147) (lf 136352327729216) (lf 120407194837147) (lf 120407194837147)) (lf 1466531) (lf 119311441748167) (lf 1859763)) (node (lf 53330676293663) (lf 4094009373) (lf 105180088500219139439820828) (lf 572024230805094462))) (node (node (node (lf 95117487743109) (lf 3293509) (lf 95117487743109) (lf 95117487743109)) (lf 10847144912193109426215) (lf 117111747289221) (lf 9003074085041039229092)) (node (node (lf 117108257235077) (lf 109962437656616) (lf 117108257235077) (lf 117108257235077)) (lf 8707655931444491223180) (lf 123709085556937) (lf 7315742821)) (node (node (lf 51131384602653) (lf 123159664394326) (lf 51131384602653) (lf 51131384602653)) (lf 34638307680279) (lf 119311441666201) (lf 8523800631)) (node (lf 123705863954589) (lf 35738356244511) (lf 53332690001951) (lf 141304291852480))) (node (node (node (lf 5435957261) (lf 3277149) (lf 5435957261) (lf 5435957261)) (lf 57727649128487) (lf 40136939708425) (lf 9076870068535266394310)) (node (node (lf 10256777044239291965458) (lf 125355869110316) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12819243183) (lf 14698569875) (lf 69826438291503)) (node (node (lf 8117288054694580748428) (lf 136354877866086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953510041) (lf 6241869907) (lf 17249018089)) (node (lf 2886000675) (lf 96114251522628260181950494) (lf 1008928926708973726) (lf 3195149)))) (node (node (node (node (lf 4630683653) (lf 3326241) (lf 4630683653) (lf 4630683653)) (lf 10773096719422698307588) (lf 35738289143856) (lf 9445746397715736690848)) (node (node (lf 3422740499) (lf 102264782405656) (lf 3422740499) (lf 3422740499)) (lf 129204227498147) (lf 1925325) (lf 136904835915977)) (node (node (lf 17593863929864) (lf 123157785346106) (lf 17593863929864) (lf 17593863929864)) (lf 97318390276241) (lf 8117540287063797563540) (lf 2056437)) (node (lf 10671579287) (lf 9224227824150619963546) (lf 53332555816989) (lf 8255283293))) (node (node (node (lf 9740205152083120300036) (lf 3309873) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 15369281669) (lf 55531042086981) (lf 1053968771944571042)) (node (node (lf 46731190509573) (lf 116558702215196) (lf 46731190509573) (lf 46731190509573)) (lf 3984766962290204688420) (lf 15906480325) (lf 7449960491)) (node (node (lf 102815008776339) (lf 125357748158536) (lf 102815008776339) (lf 102815008776339)) (lf 12282388627) (lf 9076798002144061571222) (lf 16712114389)) (node (lf 35736342732817) (lf 106115557187741) (lf 123709890928845) (lf 141304358985967))) (node (node (node (lf 112711552966797) (lf 3260743) (lf 112711552966797) (lf 112711552966797)) (lf 127004935774371) (lf 1026937276964839556) (lf 9003074085041038983332)) (node (node (lf 14295474325) (lf 125355600674856) (lf 14295474325) (lf 14295474325)) (lf 1433647) (lf 1728595) (lf 7315693613)) (node (node (lf 3394471143134332141580) (lf 136353804124246) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 531458844581576742) (lf 123709622493337) (lf 17114800375)) (node (lf 88521223381137) (lf 69823350956087) (lf 69825364418591) (lf 3187075))) (node (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (lf 216195324652584968) (lf 468418346611163204) (lf 9076870068535266164902)) (node (node (lf 100615985488019) (lf 139649520484396) (lf 100615985488019) (lf 100615985488019)) (lf 16040452267) (lf 51132995624981) (lf 140203773485287)) (node (node (lf 8117414157133615890572) (lf 139654620758136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 2040001) (lf 8255168603) (lf 2056315)) (node (lf 3615787041520735256611) (lf 140200686117047) (lf 53332690051153) (lf 3211535))))) (node (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (lf 15235080355) (lf 140200551866551) (lf 53332622835744)) (node (node (lf 11879456909) (lf 3244399) (lf 11879456909) (lf 11879456909)) (lf 1400875) (lf 128106595147973) (lf 57731273498665)) (node (node (lf 963857191877664914) (lf 117659958689846) (lf 963857191877664914) (lf 963857191877664914)) (lf 26941189365801) (lf 46734747664404) (lf 974947)) (node (lf 2080595991) (lf 1531963) (lf 16846135515) (lf 8523833451))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (lf 11611185315) (lf 12953559201) (lf 6778806307)) (node (node (lf 14161191059) (lf 125354526933016) (lf 14161191059) (lf 14161191059)) (lf 1053944579064430763) (lf 6241787981) (lf 136904835670185)) (node (node (lf 14563877001) (lf 109964048269376) (lf 14563877001) (lf 14563877001)) (lf 3959873587) (lf 1761367) (lf 2023651)) (node (lf 14966841503) (lf 35738222026781) (lf 53332555767837) (lf 67077457805372))) (node (node (node (lf 900812294652502148) (lf 3211583) (lf 900812294652502148) (lf 900812294652502148)) (lf 56627600613411) (lf 117111747322053) (lf 486445941139456068)) (node (node (lf 117108257235091) (lf 1277980) (lf 117108257235091) (lf 117108257235091)) (lf 130304007577771) (lf 8707854109071898083468) (lf 16846266603)) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (lf 1548453) (lf 119311441764553) (lf 2023543)) (node (lf 53330676293657) (lf 12953559197) (lf 1008927827197264028) (lf 9445881521099734106302))) (node (node (node (lf 148437157003280) (lf 3260747) (lf 148437157003280) (lf 148437157003280)) (lf 819750800968704162) (lf 179227241136199) (lf 4353927054535982596166)) (node (node (lf 30238650343447) (lf 100067101294636) (lf 30238650343447) (lf 30238650343447)) (lf 4228243499) (lf 5839151123) (lf 130307833233612)) (node (node (lf 86322065875085) (lf 136354475212896) (lf 86322065875085) (lf 86322065875085)) (lf 12819292311) (lf 123709622395033) (lf 17114783927)) (node (lf 106113677861009) (lf 69823216705591) (lf 140202833862875) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3326231) (lf 1089541) (lf 1089541)) (lf 24741763391523) (lf 140200551833759) (lf 141302345490649)) (node (node (lf 11879587985) (lf 3252619) (lf 11879587985) (lf 11879587985)) (lf 58827831861283) (lf 7969930299079227113608) (lf 66527500738633)) (node (node (lf 18143619768341) (lf 1490998) (lf 18143619768341) (lf 18143619768341)) (lf 26941055115281) (lf 119311307530437) (lf 1007699)) (node (lf 6375596055) (lf 4501275802401721630746) (lf 14967070875) (lf 8255135803))) (node (node (node (lf 40133852209157) (lf 3326247) (lf 40133852209157) (lf 40133852209157)) (lf 95119098552453) (lf 9445602264933595480224) (lf 13060772241828668530722)) (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 33538124898341) (lf 5167947789) (lf 1117020815994978472)) (node (node (lf 10404369013426501148690) (lf 125357211287616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959840787) (lf 531476438915366934) (lf 2056403)) (node (lf 35736342749213) (lf 35738221912093) (lf 6241820749) (lf 69827243663423))) (node (node (node (lf 9887797112474236461060) (lf 3178821) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540203047) (lf 117111478853765) (lf 486445941139210276)) (node (node (lf 10537345173) (lf 100066832859176) (lf 10537345173) (lf 10537345173)) (lf 130303739076749) (lf 53331750363153) (lf 15772442795)) (node (node (lf 18143888187405) (lf 1736788) (lf 18143888187405) (lf 18143888187405)) (lf 1098981675118133396) (lf 136904298930391) (lf 8121147447)) (node (lf 87046201075363972919820304) (lf 1564735) (lf 69825498701915) (lf 9408965512754617893054))) (node (node (node (lf 11678236816) (lf 3211601) (lf 11678236816) (lf 11678236816)) (lf 26940786663461) (lf 15436792007) (lf 128108608643271)) (node (node (lf 47832447049751) (lf 116559775957036) (lf 47832447049751) (lf 47832447049751)) (lf 7449600047) (lf 14295916691) (lf 1957999)) (node (node (lf 88521223348365) (lf 136354743648356) (lf 88521223348365) (lf 88521223348365)) (lf 1499305) (lf 9150593986187843141784) (lf 9372063017957162926262)) (node (lf 8265006124671624741008) (lf 69823216672799) (lf 140202699612375) (lf 3178761)))) (node (node (node (node (lf 1409392645) (lf 3326235) (lf 1409392645) (lf 1409392645)) (lf 55528357437477) (lf 35738356260913) (lf 8302034753247350751392)) (node (node (lf 1204243) (lf 92369177608216) (lf 1204243) (lf 1204243)) (lf 96218878664867) (lf 876635) (lf 136904835916005)) (node (node (lf 17593863946260) (lf 109963645616186) (lf 17593863946260) (lf 17593863946260)) (lf 11215908654132681342992) (lf 121510599237781) (lf 679987)) (node (lf 10805829783) (lf 7010609527555859234970) (lf 1810525) (lf 16846250171))) (node (node (node (lf 40134926016521) (lf 3326251) (lf 40134926016521) (lf 40134926016521)) (lf 11611185285) (lf 55531042054213) (lf 15772475619)) (node (node (lf 15944596496389) (lf 102265050841116) (lf 15944596496389) (lf 15944596496389)) (lf 59927477755949) (lf 15906513101) (lf 7315742763)) (node (node (lf 102814874558611) (lf 116561655005256) (lf 102814874558611) (lf 102814874558611)) (lf 1466515) (lf 122610110881943) (lf 1728691)) (node (lf 18143888220177) (lf 11658630518499585654812) (lf 123709890978005) (lf 572024230804963390))) (node (node (node (lf 95118293082253) (lf 3342661) (lf 95118293082253) (lf 95118293082253)) (lf 10847144912193109418018) (lf 125908377182341) (lf 8707908163813707907236)) (node (node (lf 14295441557) (lf 116559507521576) (lf 14295441557) (lf 14295441557)) (lf 8707709976289488486540) (lf 123709085556881) (lf 59930565189677)) (node (node (lf 51131384569877) (lf 125358687682646) (lf 51131384569877) (lf 51131384569877)) (lf 30239992635415) (lf 136903762043033) (lf 7986798679)) (node (lf 106113677910169) (lf 69823350956091) (lf 69825498701855) (lf 141304291655872))) (node (node (node (lf 2214731785) (lf 3211615) (lf 2214731785) (lf 2214731785)) (lf 57727112241161) (lf 44535120453641) (lf 9076870068535266394278)) (node (node (lf 87421443301523) (lf 126455380754476) (lf 87421443301523) (lf 87421443301523)) (lf 16040468655) (lf 981902380739747986) (lf 1648378493627318318)) (node (node (lf 8117414157133615939732) (lf 139653412798566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711606441) (lf 8255152219) (lf 17249018073)) (node (lf 3422871587) (lf 106115691405487) (lf 1144037465621479582) (lf 3260685)))) (node (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (lf 10773348923200854310916) (lf 35738289143840) (lf 9445746396616225063072)) (node (node (lf 5570224147) (lf 105563317338136) (lf 5570224147) (lf 5570224147)) (lf 129205167038635) (lf 1925339) (lf 136904835915945)) (node (node (lf 88520954929301) (lf 125356808634426) (lf 88520954929301) (lf 88520954929301)) (lf 106114751766673) (lf 9003002018649834406036) (lf 2007267)) (node (lf 12819095707) (lf 9224218816401005428890) (lf 6241869909) (lf 7315628093))) (node (node (node (lf 92918464454789) (lf 3195197) (lf 92918464454789) (lf 92918464454789)) (lf 8412490009117514285188) (lf 55531042021381) (lf 1876069)) (node (node (lf 10182728842672787832836) (lf 117658213859356) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3984712917445207425036) (lf 13758931085) (lf 7181459499)) (node (node (lf 120409073868947) (lf 126457259802696) (lf 120409073868947) (lf 120409073868947)) (lf 12550824099) (lf 9076770979996205891734) (lf 2040053)) (node (lf 53328528777233) (lf 12685107373) (lf 123709890928797) (lf 141304358887647))) (node (node (node (lf 918820095555379332) (lf 3342663) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875314855) (lf 1630279) (lf 1892455)) (node (node (lf 14295408773) (lf 126455112319016) (lf 14295408773) (lf 14295408773)) (lf 3288719403) (lf 5839167571) (lf 7315497005)) (node (node (lf 88521223397525) (lf 139652339056726) (lf 88521223397525) (lf 88521223397525)) (lf 531458844581576726) (lf 136903762026697) (lf 16712130791)) (node (lf 123705863938201) (lf 69823350956079) (lf 12913153249393756520478) (lf 3195139))) (node (node (node (lf 5436088337) (lf 3342687) (lf 5436088337) (lf 5436088337)) (lf 468400752277372964) (lf 468414498119122952) (lf 9076870067985174806694)) (node (node (lf 118208171532435) (lf 102266795671606) (lf 118208171532435) (lf 118208171532435)) (lf 12819226791) (lf 46734814781461) (lf 140203773452463)) (node (lf 2214846491) (lf 1384601) (lf 6376087579) (lf 1040507)) (node (lf 11208532131) (lf 140200686117039) (lf 53332690051105) (lf 3244303))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fe4b6868312e5 0xd7a4c0c44d0a35 0xf6c4c1c52f0e2e 0x14c24c2c0ef0baa) (w 0x804006498781d6 0x262e1c088e09313 0x263611182310019 0x263e0f181d500dd)) (q (w 0x1e444c8c7930941 0xf0c1c982d69327 0x265e3c287a2932b 0x21922e4c49f0b91) (w 0x1424c87e1111e 0x10424cdc43d1333 0x1f824cec06900d6 0x1f8e00287e18fc6))) (q (q (w 0x19c3ef88930ff9 0x80c31e499f800a 0x268e10b86489343 0x71c20f49a58c46) (w 0x16dc2de84a0934f 0xb5c10082a89353 0x10c428349ab85b6 0x1e8c156841c935b)) (q (w 0x7ac03749af8712 0x16b430249b183b6 0x75c0f3806e9367 0x19c3f6880483af) (w 0xb6a3f6c85f03cf 0x1c541b0480580ae 0xd3a4dac7590cd2 0x12f422c49b781ba)))) (q (q (q (w 0x26ee2d887a49373 0x26e632c89b90ca9 0x26f606384ef0a3d 0x14e24dfc6d30f45) (w 0x93433449c189d6 0x271627687389387 0x1eca4e3c4eb0a79 0x8f400649c98b96)) (q (w 0x18124e6c22b1397 0x2a408249cf8ba6 0xcd400649d1833a 0x148a4eac33713a7) (w 0x33400649d788ae 0x276e275853e93b3 0x277622989930e71 0x19624efc5bf0a3d))) (q (q (w 0x218a287c7330a1e 0x12643fe89e19126 0xf9c3db49e380ce 0x279e0d0814293cb) (w 0x1dea4f4c7350cb1 0x20aa4f5c75f0d2e 0x15544ae482b9112 0xdfc46949ed8ad2)) (q (w 0x20ca4f7c8ab06f6 0x2b2419c8151112 0x224c41849f189de 0x22aa4f9c8091063) (w 0x89c10549f586fe 0x27e606689f093ef 0x142a408c8931021 0x1d9429e49fb8b4e))))) (q (q (q (q (w 0x27fe100823e93fb 0x147a500c4df0a0d 0x159c4b24a0389da 0x28161fd839a8acf) (w 0x281e17a819900dd 0x192a1fcc3f900dd 0x1962504c6230d06 0x11ba505c741089a)) (q (w 0x1e92506c75f0ec2 0x1e143d24a0f8e1e 0x284e27785209423 0x1dfc50ac6dd0f45) (w 0x11a43b4853e942f 0x286e3e3897a9433 0xd3a42ec88910b9 0xbec0374a1d844e))) (q (q (w 0xd0419f800c943f 0x288e14d82d29443 0x1ba512c6230c95 0x1ba513c3ff0802) (w 0x66450f43198632 0x1eda0ccc39b073e 0xfdc1fc4a1f8ba6 0x28a614d839e87f3)) (q (w 0x1f22515c72f0a79 0x1ba516c5e90eca 0xe42517c4090816 0xec447946bf8d7e) (w 0x28ce20183989463 0x126251ac3bf0735 0x18d432a4a3790c6 0x28ee23485429473)))) (q (q (q (w 0x28ca51ec44d0ca5 0x10141cd4a338532 0x29060378a3f8266 0x1c443d24a439466) (w 0x1d541f3835e948b 0x1c7402b8a42948f 0x1c443db4a498e46 0x1c143dc4a4b8e16)) (q (w 0x137c29747b98f76 0x6842c785f68f77 0x1acc35c8646949b 0x1e403b8420949f) (w 0x294e3bf87a294a3 0x29561cd858f0f9d 0x192252bc8930fbd 0x218424c4a598c46))) (q (q (w 0x224442747dd8fba 0x1482430c44310c2 0x13c429c4a5b81aa 0x115c32c45e58bca) (w 0x196211ac741046a 0x2976318844d0d32 0x1ba52fc4530a35 0x22244244a61811e)) (q (w 0x19c1fa88499002 0x934346828094c7 0x1a1c126827e94cb 0x192438687a294cf) (w 0x1d64126835c94d3 0x11a434c867a94d7 0xb62536c6310ed2 0x1c343244a6f853e)))))) (q (q (q (q (q (w 0x114432c4a718f4e 0x29d601c811894e7 0xd7253bc19d0289 0xb6a53cc24907c6) (w 0x1f9c4334a7b80ba 0x219e43a87e78932 0xa1243ac3a50839 0x114c32d4a7d842a)) (q (w 0x4ac143838e94ff 0x1740be4a8185b2 0x2a1634d86549507 0x1dea543c0390239) (w 0x10c42854a898d42 0x2a360dd8a869517 0x2802547c4370a15 0x1c4c2834a91886e))) (q (q (w 0x169c5474a938c96 0x29de0548a76952b 0x191a54bc1c7022d 0x6e420f4a998c46) (w 0x219643284989537 0x2a6a54ec74f1225 0x12fc32d4a9f874e 0x2a8e11c834e9543)) (q (w 0x2b2552c4df0a09 0x1a743bd4aa781f2 0x2aae0d081449553 0x45a3fec7fd00cd) (w 0x6ec3044aad81d6 0xc7c18d806e955f 0x2ace230866a9563 0x2ad6075875b06bd)))) (q (q (q (w 0x265a54cc4371531 0x38c4cf4ab78752 0x1c3c2824ab981ce 0x2af62d285049577) (w 0x2afe314862b1331 0x147628e87210a49 0xd3a292c7330cfd 0x1d142908ac18e6e)) (q (w 0x2b1626784809587 0x2b1e2df85590a39 0x2b2627585470a3d 0xe82565c7290a35) (w 0x1cec5444acd854a 0xccc1df834e9513 0x21ae4358498959f 0x1e14568c5ad0f49))) (q (q (w 0x1474275856e95a7 0x1d6c4894ad58a46 0x1d64489495f92be 0x18e439c4ad792ee) (w 0x223c3f84ad98ec6 0x2b6e07181188fe3 0x214a56ec0eb0231 0x1f6c0024853911e)) (q (w 0x1dfc3db47db9122 0x13942e6852c95bf 0x2b8e09b817695c3 0xb42572c29b0415) (w 0xa92573c2210536 0x172c29e4ae98d9a 0x38429e4aeb81c2 0x2bbe3bf87a495db))))) (q (q (q (q (w 0x25b2578c49f0b89 0x137c2984af38dba 0x197438f865695eb 0x197638785028caf) (w 0x12742e44af78f4a 0x1f3439287ca8b93 0x1034207806e8f97 0x2354345893e8f9b)) (q (w 0x1a5434488de95f3 0x160c29c4af995f2 0x13fc32545858b0a 0x137c28144ff8e26) (w 0x2bf6234853895f7 0x17a42a68a2b0f91 0x1e144914a2b8eca 0xeec1fd842e95ff))) (q (q (w 0x2c0e02b81729603 0x247449285d31235 0x1d343a78906924b 0x161c2c4839a960b) (w 0x2c2626085c4960f 0x1e8254ec7491539 0x1cc41cb4b0b8da6 0x14ac3354397873a)) (q (w 0x2c361ac8530873b 0x19a400c8891001 0x1262424c3f11092 0x11a42a0486190c2) (w 0x224c4104b0f8ed2 0x14ec39485409043 0x150637e87c68a77 0x2c463fd88911031)))) (q (q (q (w 0x19a0e5c0670396 0x13fc2814b119622 0x17742ec89e29627 0x1f1c3958398962b) (w 0x2c5e3cb86c30d92 0x2c663cb829f0731 0xf0c58c4b1b8672 0x1a444974b1d8672)) (q (w 0x130426182d6963f 0x218c44988849643 0x204a431c4990dee 0x1f8609680050fc2) (w 0xe6214ec29d0415 0xa6c1cc48138f2e 0x2c96096838e9647 0x82a593c77f0f41))) (q (q (w 0x2a040bc4b298c6a 0x281e0478a069503 0xa12595c5a50f41 0x1a444b64b2d80f6) (w 0x2cc61268280965f 0x21da3efc7df0009 0x177c4f0c49913c2 0x1d9c3ca87ce9667)) (q (w 0x1452b8808966b 0x2006400806694af 0x2cde26f80eb0a5d 0x2ce63b484690ce9) (w 0x1f4c59dc5e90c31 0x2cfe55d87a4967b 0x2c025a0c6230cd1 0xbf45744b018fa6))))))) (q (q (q (q (q (q (w 0x27ae39d89ea95d3 0x2cd252ec74114b9 0xc9c5234b35880e 0x28ce19c8a32948f) (w 0x269252cc68314b1 0x1e6452a49a58d0e 0x29261e18a4894ab 0x290a4c2c75b1309)) (q (w 0x1fac0024a438672 0x1f963f280048fd7 0x19a002c7e90009 0x1fec03347e98ffe) (w 0x19e40180668ff7 0x13a224cc8690931 0x220431744e990e6 0x1ffe44888248c5f))) (q (q (w 0x1fea401c8911089 0x224c3fa47fb9122 0x2096449883e8feb 0x1f7a41fc89310a1) (w 0x224c51b47df9126 0x18be449862e908b 0x202a428c88f10b5 0x223c414480b911e)) (q (w 0x13a644784e89053 0x1f923fbc8890fed 0x21f442a47e59112 0x1643e800490ab) (w 0x1262033c87d00cd 0x21343f9449990fa 0x1fe642687f88fe7 0x205a407c84d101d)))) (q (q (q (w 0x213440e4817909a 0x20be426882e903b 0x210a41bc84d106d 0x21343f54843909a) (w 0x21363ad8b368fd7 0x128242dc3c31485 0xa640374869853e 0x4fe09f800c90e7)) (q (w 0x19e633c87270cf9 0x3409f8341073d 0x1cdc291467d8f32 0x1cbc29047278e46) (w 0xcfc1cf487d8e3a 0x16243cc867d1103 0x16cc3c088648cfb 0x22263d487a30b42))) (q (q (w 0xfe40378133072d 0x3dc09e80ac911f 0x27c207bc34109de 0x1d0432d48918682) (w 0x28de31387189127 0xeec18d831f111d 0x290e3ca8a04911f 0x101c59bc7950731)) (q (w 0x10141cb4b438672 0x12f429144058266 0x12fc2914b458982 0x2c865a28b2105ae) (w 0xb3616682cb0051 0x2602553c0c7154d 0x18cc39c49818e82 0x1da42364b478e82))))) (q (q (q (q (w 0xe6a5a4c53b0a7a 0x147428d80a50e3a 0xe6a5a5c4ef0682 0x170c09b84a10f2e) (w 0x12825a6c341160e 0x128258cc3411632 0x21fa5a7c29b1026 0x15cc2ef807d03ce)) (q (w 0x107c20e87a5030a 0x20125a8c77f15be 0x1cbc28f48058786 0x15c1684b538e3a) (w 0x2a40854b558786 0x1a4446d410b833a 0x7040ad4b5792c2 0x1c141c4415b8b5a))) (q (q (w 0xc9c124828906ba 0x2d663aa835c8513 0x26e25adc2170509 0x119a5aec6970c62) (w 0x83c14047ed8fda 0xdf44994b5f848a 0x2d8e21c850a96c3 0xa225b2c2451571)) (q (w 0x172c3e4428987c6 0x2d9e55a884d079e 0x123a5b2c24916c9 0x2d941ae4b6988d2) (w 0xf9c3aa8327148e 0x21d6186887496d7 0x14e25b6c045091d 0x11a433a8b6f8e66)))) (q (q (q (w 0x2dce3af8aa896e3 0x5f25bac45f0a75 0x222c37b4b7781b2 0xba435e8b7980ce) (w 0x2dee3c587b50722 0x1a745bec5530ef5 0x4b4419829096ff 0x2e06064800c9067)) (q (w 0x138c2824b8381b2 0x138c07180a0970b 0x2e1e01682808143 0x2e26145862b03f9) (w 0xcc5c5c1c50239 0x173c2eb89e2971b 0x2e460968390971f 0x200441a88150522))) (q (q (w 0x80c39c4b9380ce 0x1a4c21b8a92972b 0x2e662a98a88972f 0x93434386230cd5) (w 0x21442324b9b8eb2 0x1d4c50f4b9d8fd2 0x16642d1886a943f 0x1b0c0ff8654973f)) (q (w 0x19d4180870304ce 0x2e86234863114da 0x19d433d83010e05 0x18c434b86549747) (w 0x2e42d38504974b 0x71c0dc88c0974f 0x2eae36187009753 0x2eb63c583d7143d)))))) (q (q (q (q (q (w 0x2ebe26887dd10d9 0x2ec61ef83e10fd1 0x2ece12080e106d5 0x194a54fc3d7153d) (w 0x1eda5dac4490d32 0x166428243eb87d6 0x15945444bb789c2 0x2eee37786769773)) (q (w 0x190e38c86430a0d 0x84410c87df09c6 0x189c27f8718977b 0x175c1f544ff8422) (w 0xcb427f4bbf8f16 0x2f0658881ce89ff 0x2f0e0c181850f6d 0x141428384ab0885))) (q (q (w 0x1ff442787df09c6 0x63c1f54bc58ff6 0x295c07a43eb8f16 0x141252bc4df09c6) (w 0x45a5e3c4e10ae6 0x45a5e4c1b1031e 0xfae3c58bc307d6 0x10725e5c8770bbd)) (q (w 0x4625e6c30b07a6 0x110c000802d01ea 0x1fec400884f101a 0x6c41ea841e979f) (w 0x1da434c8ba097a3 0x1edc5e385de9743 0x2f4e3c583e7156a 0x2dea0aac1550a09)))) (q (q (q (w 0x95a5bdc3e714d6 0x2f56413887717a6 0x2f5e28284ab0a0d 0x2f66016801f0509) (w 0x213c1968a370885 0x2f6e43587dd0fd6 0x142a35fc6bf0e31 0xe125eec4a7094a)) (q (w 0x18125efc34f0662 0x18ac33545d18ba2 0x2f8e2cc860497c3 0x21d25f2c0390501) (w 0x8e44b04be787ae 0x3640064be991e6 0x9fc009828297d7 0x2fb6106827e8027))) (q (q (w 0x2fbe01981c30239 0x19225f8c7e31761 0xfb43fe4bf38422 0xf3c3e34bf587de) (w 0x2fe63a687ba97ef 0x47259ec54d1679 0x1eda5fdc033036e 0xcbc3f14bfd8b96)) (q (w 0x300604d838e97ff 0xa0a601c3e506bd 0x2ffc5de4bb39766 0x1d241f54bbd8422) (w 0xa140f9828287d7 0x107a602c7e317ff 0x2f5c4354c078362 0x1e3e387878d0f1e))))) (q (q (q (q (w 0x302601682190509 0xaf415d84b3009d 0x196a259c20f0516 0x18d40064c0b8c6a) (w 0x2ece5d9811a981b 0x87a607c1c30fd1 0x2d941af4c11903e 0x91413f4c1386ba)) (q (w 0xb453e4c15841e 0x305e60a87e314fb 0x47409681bb17a5 0x2004016881110f6) (w 0x38c5bd8ab90ffa 0x1e2c3db8bc7148e 0xf9c1ae8249048a 0x280407a4b7b864e))) (q (q (w 0x28ee3b48a3a9833 0x26b260dc4f10e71 0x26b65ef865b015e 0x307631886990ca9) (w 0x1b4c3cf8a8b0cb5 0x2fce3138bf29517 0x307e12283e706b9 0x240a610c32717a5)) (q (w 0x2c1454e8909167a 0xcdc0064b3d8e9e 0x5f41a7805b1847 0x309647388b50472) (w 0x1d3c54e87d31211 0x30a65c188c0984f 0x304c1f283e313c5 0xe2a615c033005a)))) (q (q (q (w 0x3d40c68c2d830e 0x1c5c38484e31856 0x213c22185071402 0xb443587dd101e) (w 0xf1c1e288b29857 0x16d643385b4985f 0x46a433c03908fd 0x1ed2618c1b301ce)) (q (w 0x1202619c74907ae 0x1fb4436803909a6 0x141c1ea87fb179e 0x1d343a7874b0712) (w 0x2f3e5f7870b0e12 0x2a0439c84bf1321 0xe1426e87170ece 0xcd431a89ad0cb6))) (q (q (w 0x2f7c06480d9001a 0x1d0c46388f90472 0x23ca4c8c96d12f6 0x23e24d6c8c10796) (w 0x30d64638a818796 0x1acc36a8c331322 0x1e143b886b10db2 0x108a4c8c6d30752)) (q (w 0x278c619c3130386 0x12c42cf899117a2 0x2f343d187a50b62 0x19224c8c7850752) (w 0x30625dec625177a 0x2ef45e284430006 0x47441f880b005a 0x1ff43f48a87022e)))))))) (q (q (q (q (q (q (q (w 0x1bcc3da483f9782 0x2dec41f46f387d2 0x20fe1f587490de6 0x137c50080e517b5) (w 0x4743db802d0bbe 0x73c1f48a87022e 0x20741f5874913c6 0x2dee422887710d6)) (q (w 0x138c38c862317a9 0x2ef660487e3065e 0x182430181b30bc5 0x2114437887709a2) (w 0x2edc5528b8d151e 0x30de27085029833 0x300261cc07d0239 0x8543f58c01865e))) (q (q (w 0xa145de86e10562 0x46403e8bff0506 0x2dec0328033023a 0x2114435874907d6) (w 0x2dee24c888310ca 0x2e424c8c9911265 0x2f545c8c6bd1022 0xf9c071824d0f6a)) (q (w 0xa0c1b6890f064e 0x47408c807d17fe 0xfac41f86f30066 0x25943e9897b0e92) (w 0xf9c35f46f3882a 0xdb4095890f064e 0x231c4bd81770e92 0x2bc27e89650fa6)))) (q (q (q (w 0x243a379c3a30de6 0xfac43b836d1842 0x1f4c4bd88450e92 0x1d0c1a743eb92ca) (w 0x344b08be9066e 0x5f40f88bf300b6 0x230447988650fc6 0xcb460f890e977b)) (q (w 0x21ac3a487eb06da 0x2ec5de87d312f6 0x1bcc1f580af0166 0xeb42d2859f0b5e) (w 0x1e8c3d083a30756 0x270c4b946f38f0a 0x8e4487865b0c62 0x23e44b6874306da))) (q (q (w 0x141428587090862 0x2f564ea834e977b 0x5f43a1823900b6 0x307e46388f912da) (w 0x8e46128335069d 0x18d45454c218e86 0x307c0578bbc984b 0x1b4c35986b50daa)) (q (w 0x1e7c1d683ab0746 0xa341c84bbd8de6 0x1fac4f1812d07d2 0x1b8460c843f177e) (w 0x21ac24c88171106 0x138c25683eb171a 0x142c38b870909c2 0x190438c43e98a0a))))) (q (q (q (q (w 0x1f8c43284e10a06 0x243c3a7832709fe 0xdb454e464186da 0x1e1436d8640953b) (w 0x12644414c198f3e 0x20f418b46e18dc2 0x306460f488380ce 0xfa405d80b3015e)) (q (w 0xeac1d6879f177a 0xfa63c286f30746 0x1ed25dec3e70721 0x243c6138c1987ce) (w 0x25943e9836d12f6 0x13fa613c7850d66 0x21ac3e987eb153a 0x2cc05d8c1f12ca))) (q (q (w 0xe3a1f5c3eb015e 0x1fac095832d0516 0x2bc05980bb02ee 0x21ac3e9897b16f6) (w 0xfac20a88c712ca 0x2a761e388c687d7 0x12c42cf8c2707d6 0xfa43d285b10b4a)) (q (w 0xfa63c289910de6 0x253a1f5c32714d5 0x1bf43e743e987d2 0x20f418b8bfe8de7) (w 0x26463fe80670fbe 0x2a4a5bdc3271779 0x22aa613c43f0432 0x60452b43e987d2)))) (q (q (q (w 0x10dc53a8a870a0e 0x30f641887fc9877 0x30fe006805b02f9 0x2e0a1f4c3e91245) (w 0x17742314c25984a 0x3106432885113c6 0x310e18583df0839 0x278c0d883e1083d)) (q (w 0x311e1ac8282988b 0x1e8c624c3a91265 0x138c5924c4b8f0a 0x106c08e4b258e2e) (w 0x4b40168bd9071a 0x1c64196832f0fc6 0x200440a8b250a0e 0xe3a5e7cbcf0fd2))) (q (q (w 0x2ec3f1812d065a 0x1b5440a8bcf0166 0x1fa440086b50d6e 0x16c43cf878513c6) (w 0x2f442d7859f0b4a 0x2f3e3cf8c33179a 0x313643286270fc5 0x2f3e6258bcf1265)) (q (w 0x47408b8a871855 0x2ec25987e29857 0x73c1838c2b0166 0x20743fc886503ce) (w 0xcbc3f544b390d6 0xe341c5802d0516 0x6040c1817f0232 0xe221c6c86b1856)))))) (q (q (q (q (q (w 0xcb4145838f0312 0xe3405980bb0fc6 0xa340fe418990ca 0x19143f182438486) (w 0x309c38b871309c6 0x90a145c5050a16 0x1f8c19682110c4e 0x90e14580b30176)) (q (w 0x474322807d0509 0x1e92145c0330a16 0xa363c28bcf1892 0xe443a4874f07e5) (w 0xcb4316828f0e32 0x20443ef884b025a 0x304a1c6c7fd00ce 0x1f6c608481d87ca))) (q (q (w 0x2f3e389866a9097 0x243a608cbf31331 0x1c641938c4b86da 0x10dc627c36d167a) (w 0x3146312864709f6 0x118c33586fb0d81 0x2804122862d051e 0x110c6258b3d178a)) (q (w 0x217c42b888d005a 0x2f040f3811d150e 0x243a147c36d082a 0xc9c40e46fb8e9e) (w 0x29d40c08a86903b 0xc9c0738c02978b 0x304a629cc4b1807 0x29e262ac32707c6)))) (q (q (q (w 0xa3c6258c57864e 0x20fc1b686fb18a6 0xdb437d428f882a 0x26c1f986be8df7) (w 0x1f6c19784e301c6 0xfce10f881f1006 0x24f44ab8a271455 0x29b44b946bf92c2)) (q (w 0x1afc401c94112b6 0x120c625824d12f6 0x10541f98bd91402 0x9041428bff01c2) (w 0x110a1f9c6fb0506 0x295c411850710aa 0x1bc433346bf843e 0x2174415846304ae))) (q (q (w 0x280438980f5101a 0x1afc0008bd90a0e 0xcbc31487188d7f 0x207c3ff87db04ae) (w 0x120c27d8bd9043e 0xa0c1428bff0d7e 0x21dc5c887b48d7f 0xc9c5e9835901c6)) (q (w 0xa0c37d83f30d7e 0x46408e807f00fa 0x19403180710066 0x191a147cc51051e) (w 0x315462547ff8c4a 0x14043ff8c1e903f 0xa3e1d1828f015e 0x1c243a78c3b189d))))) (q (q (q (q (w 0x31544f1482b8e0e 0x309c4158c531896 0x138c3218284907f 0x4743f1807d065e) (w 0x20ac41f803310ca 0x278a321cbf3184e 0x314c625832714f2 0xd641c8482b8df6)) (q (w 0x141c500871701ea 0x87c0008bd9025a 0x2ffc14282830522 0x20d4411881500fa) (w 0x1f9c08c811d1012 0x18c01988450932 0x190e321882b00ca 0x307a40ac2e510c5))) (q (q (w 0x2bc05980bb1822 0x167c2d7828f0c86 0xe8c1d583ad0b4a 0xa3e3c287a30f42) (w 0x213c0e78bc50885 0x21143ee8c2b1036 0x73c0c081188c87 0x206c6158643005a)) (q (w 0x5fc1c54643908a 0x73c38b818302ff 0x30ac321881b0a0e 0x8e432d4507908a) (w 0x219c59e46438e86 0x1d343a5846706da 0x215610f82809057 0x2e5c27d8b3d17b5)))) (q (q (q (w 0xe00182111526 0x312c3f1803315b5 0x21941b68003107e 0x1e142d2859f184e) (w 0xe14786db0daa 0x21941218c5313c5 0x141427087090516 0xa3c36d86d50006)) (q (w 0x1e141d689ba8007 0x20ac27f87e28487 0x2cc422886510b2 0x16942cf85010176) (w 0xa2e36d86d50f0a 0x13fe17682e504fd 0x2cc05d828b0c81 0x1e1436a86db0006))) (q (q (w 0x138c38c4003851e 0x2c92320c32f0517 0x207c1c687fd1022 0xc9c1c7438d882a) (w 0x206c4088c4b025a 0xe34016811d039e 0x306435f41cf882a 0x47403f807d07e6)) (q (w 0x19403880330232 0x1ad435b8641039e 0x1bec62986e10d66 0x85460087e2839f) (w 0x2ffc14281190562 0x30ac283807d0066 0x16bc0e786d910ca 0x1e143cf85a50b3e))))))) (q (q (q (q (q (q (w 0xc121828f082a 0x1d0c11c8c24839f 0xe3648588e7116a 0x79c01c88570885) (w 0x141e40e8c551322 0x242c473838d1841 0xb84441438d8746 0x46414080e70d7f)) (q (w 0x141c0168bd9003e 0xfcc1ac87b4803f 0x47403f807d0506 0x1c40198b8d0232) (w 0xe3400f806500c6 0x12b437086b306da 0xeac38484e109c6 0x73c3d285050a16))) (q (q (w 0x90c14784150f0a 0x30bc60f401f8006 0x6260c484b2839f 0x624019830f1809) (w 0x16bc0e786d910ca 0x1e143cf85a50b3e 0x2cc0578243082a 0xeac60f41cf8176)) (q (w 0x2bc0e787a50746 0xa3c1218003003e 0xe3c283e9051a 0x253a00fc32d146d) (w 0xb408c40038006 0xa3644286f6839f 0x5fe1ea817f083d 0x6060c0818f0c09)))) (q (q (q (w 0xe49180031155 0x3072147c6251345 0x18c44b9438d8472 0x140c25284d087d3) (w 0xfce0e385a50c12 0x25044b987430719 0x2e04462438d92da 0x1e8c369838c8967)) (q (w 0x1a543458c490f0a 0x3240be45078d22 0x1ce237dc061001a 0x4e405584a10f22) (w 0x3419b80c902ee 0x30745da823d0456 0x16c446389970da6 0x25ec3b186310e86))) (q (q (w 0x25043d2897317ce 0x1e1449988f912da 0x1a5434585071892 0x1e92283c0030d22) (w 0x1c437d481b8b4a 0x2ed40c484510456 0x17920c4c653183a 0x12842a6876908d2)) (q (w 0x307c0578a0112b6 0x10c459589650486 0x196436986e30dca 0x1e141558239071a) (w 0x25cc31887431282 0x167c0c4445192da 0x231c36986df0db2 0x1e1412187a30f4a))))) (q (q (q (q (w 0xeac4b686310e86 0x23e41d5881b11f2 0x1e144a0897308a2 0xeac5774189882a) (w 0x1a44340818888a3 0x141c455868b0d2a 0x206a001c94f0006 0x90c61a41898f0a)) (q (w 0x167c43545078556 0x1e940f386df0db2 0x6c40e18bcd0f46 0x141c47c830d0846) (w 0x141e1d187851266 0xa2f2c5b115dd 0x90c46345078a0e 0x22ac0018507078e))) (q (q (w 0xcdc39c4003929e 0xc491450789ea 0xf941f187e88007 0x14bc087860487c7) (w 0x137c3a985d3157a 0x1ae438c46538b4a 0xf2c064834e8df7 0x1d743e88bb8903b)) (q (w 0x20ae5f588b4903f 0x12ce46280d90965 0x1e9241fc0af1579 0x6e454349918b3e) (w 0x4b440b886a9403 0x205e1c4838b0d6e 0x140a515c38b0136 0x10dc34986470e26)))) (q (q (q (w 0x1d842a7877a946f 0x29e6180826694af 0x2c963af867b0cea 0x278a4d1c6dd1345) (w 0x10ce2858bb70866 0x2cf63a985d30f65 0x14e25c8c24d0505 0xf1c45b4b978e5e)) (q (w 0x1e043c1886a916f 0x1ccc2904bb58f42 0x17a44e04bb98e3e 0x11345dc8658978b) (w 0x35c5674bd38e82 0x9343354bd98e8a 0x1c545354bdb8eb2 0xd8a5edc68d17b6))) (q (q (w 0x85c5334c0181d6 0xca419587de980b 0x3a4072899e9823 0x3086151820a983f) (w 0x309627284e71331 0x1ed2147c6d7051d 0x2dc08e4c2b8e22 0x12ec5a94c3b805a)) (q (w 0x9422d487d90fa 0x412624c51b0a3e 0x2bac3024c4f832e 0x21444324c51822e) (w 0x271262ac46318a7 0x4dc1cd49c58e7a 0xcfc5914c598682 0x1f7c42c84629647)))))) (q (q (q (q (q (w 0x1d842a489c098b7 0x317e0da841e98bb 0x1cdc28f4c6187b6 0x3196318867a98c7) (w 0x195a633c7d713d5 0x11845ed4c698976 0x33406f800c97b7 0x2df63b08b7c98d7)) (q (w 0x2aa2636c1c70841 0x304a554c75f0abe 0x472384c7170e12 0x18dc39c4c6f84f2) (w 0x31ce070853a98e3 0x278a63ac43508f9 0x2740784c778f12 0x31e626f852c813b))) (q (q (w 0x41263bc78718ed 0x14fc29c81a50146 0x31f6106834e98f7 0x1e9263fc3b10839) (w 0x1c343d04c818e1a 0x3c604c80f09907 0x148a642c1bb1365 0xf844f14c878862)) (q (w 0x191a645c3df1913 0xc043e54c8d9906 0x17542e689e2991f 0xc4c0e484228b9b) (w 0xf640e489e29923 0x324e20e842318c2 0x219264ac57310c5 0x1e943d184b10b36)))) (q (q (q (w 0x32663c187a4992f 0x30441b04c9b8b36 0x37456089de993b 0x311e623811a9583) (w 0x327e05980bb0fbd 0x3744ef4ca18232 0x1b54108899893bf 0x160e2c185f69947)) (q (w 0x276c63d81a50a3e 0x152439e876118ba 0xbfc1334ca589d6 0x32a660887fc994f) (w 0x71c655c5a50c09 0x31ec305851e995b 0x4140d187c8995f 0x14ec39784f31963))) (q (q (w 0xd82659c5e90a72 0x3ac23085310e2e 0x6940824cb58eb2 0x32e61388118996f) (w 0x267a643c597190d 0x21124cfc249048a 0x278a65dc59b0b52 0x283c55e4cbd8de2)) (q (w 0x1b7448f4a0f8b4a 0x71c2114cbf91d2 0x278c36f83149983 0x1e943d487810f06) (w 0x1e8a661c7fb1072 0xc54662c7810db2 0x330c2cd85a910d6 0xf6c0f387fb1072))))) (q (q (q (q (w 0x152428f483987b2 0x2122661c73d09d6 0x1c543344cc785c6 0x1652664ca6b049a) (w 0x2f3c2964ccb826a 0x1ec03b8606979f 0x28f63a08a3c999b 0x18c45368a791671)) (q (w 0x5cc261806094db 0x74c037406182ee 0xb843344ccf83c2 0x6443034cd185ca) (w 0x1bfc1ff87c699a7 0x1f6c427844099ab 0x5440ab86088fb7 0x32662d08c98909f))) (q (q (w 0x276a66ac76319a9 0x3ee07d876d0a96 0x18124edc6251899 0x19222cec59d0b9e) (w 0x1b543d14c4d8e2a 0xf2c4db4cd78f02 0x2aec3d04cd98e8a 0x32e665c836099b7)) (q (w 0x33761a783c50709 0x2a8266fc44f1585 0x1d9460d4aa1898a 0xbfc1054c1b8f26) (w 0x2a2c40d42ff85f6 0x169455e8cdb0e1e 0x29860ca8a609517 0x33863a483dd0f6d)))) (q (q (q (w 0x174c333870d0f65 0x32671c4610ea6 0xccc51a4ce5804e 0x339e3bf8ad0946b) (w 0x33a633b848b0cfd 0x25ea0cec19d020d 0x175c3db4ceb8eba 0x1d545fa87fd19db)) (q (w 0x4be2bf812e99df 0x21aa678c9d90a3d 0x12f422e4cf38db6 0x33de43684d099eb) (w 0x230a67cc3b1142d 0x1f3a67dc00d0192 0x1bd43da4cfd95d2 0x67267fc75107be))) (q (q (w 0x1b2c39c419d8152 0x147c25d845a9a03 0x16ec2504d038a42 0x36467d4d058b86) (w 0x1b743234cfb9186 0x34263bf87b29a0f 0x14b2685ca4d0a85 0x34362e98a1f0e1e)) (q (w 0x343e21a843b1331 0x2aca688c4cf0905 0x5ea559c6850c46 0x181a689c3c3026e) (w 0x7243044d15899e 0x1a6c6324d17899e 0x174c2e78c5498cb 0x150c245853c98ab))))))))) (q (q (q (q (q (q (q (q (w 0x97c3b58c648917 0x69c2c585f684bf 0x18540f185c898cb 0x1c0423684d90c3a) (w 0x346625a84da8b93 0x1e8a68dc24d1969 0xf441f54d1d8e1e 0x347e226852087d7)) (q (w 0x2e7a690c29f073d 0xa641cc4d2383ce 0x349e2d885049a4b 0x34a6019802d1951) (w 0x32695c1c90fd1 0x5f40bb805b026e 0x3da697c3c31a5b 0x1d845cc40c7818e))) (q (q (w 0x2e6639d8ba481ef 0x2a9a554c73d1551 0x1d845bf4aa789e6 0x207619b881c96ff) (w 0x2a625d2c33f1841 0xecc0ad46858d0a 0x28619580a082b7 0x2642196c32d1711)) (q (w 0x1d145604a998f06 0x29b634c8a6c9583 0x2d3a569c3ad15a5 0x1d146784b4f867e) (w 0x30063ad8c009713 0x260a610c7591991 0x1d4c68649838eb6 0x20e620b88389993)))) (q (q (q (w 0x1ba6374849d0dd9 0x2e92376c5a515dd 0x2cc0504ba58c76 0x2d7639d8b5c8143) (w 0x1722678c0b91a4d 0x33ac3bd45c980d6 0x1e5c36483a09a1b 0x2eee1208bba9a4f)) (q (w 0x864189830b1571 0xd8c53282830652 0x9343ac803914d6 0x340c00381049a63) (w 0x13ac4e08c7b034a 0x2d6e3498b5a9a67 0x2b9269acd050a3d 0x2b9619f86390442))) (q (q (w 0x19aa69bca4b14d5 0x188c3aa824d0d0e 0x34ee3ca89229a73 0x34f61e783d10f92) (w 0x46a588cb110399 0x166c4f14d3f8072 0x335c52987a50db6 0x16a43d44d418efe)) (q (w 0x242a6a2c6db1a87 0x3d24b8c97107ba 0x243a6a3c801101a 0x26407a4d4987ba) (w 0xf040ef8ae29a97 0x14c0be40c5818a 0x204a6a7c1e11a9b 0x4ec1cd48138d92))))) (q (q (q (q (w 0x1e5c4404d518f32 0x354e10684fe9103 0x222a6aac0391205 0xcc08d4d5780ce) (w 0x1eca6adc1c51ab3 0xb6a6aec7b705de 0x8ac1a74d5f80b6 0x358e11c8cd89ac3)) (q (w 0x1c9a596c0811659 0x13742824d6588ae 0x2cde1fd8b369acf 0x309a5c2c0b31709) (w 0x28845144d698176 0x28a61e1813b0f32 0x2d62578c49d15e1 0xdc5624b5987ce))) (q (q (w 0x244c3e889089ad7 0x23ec3e888fc9adb 0x155c2b4846a9adf 0x113c06d85208aaf) (w 0x111c2e1851a9ae3 0x25b434989409ae7 0xb4444784129aeb 0xa6c1e1833f05fe)) (q (w 0x25b434389729aef 0x1b942504d7991c2 0x35f61138cd89af7 0x236c46c85d315bd) (w 0xc0c16786d09aff 0x67c42d841305fe 0x28bc31d88810f2e 0x17402b84a107f2)))) (q (q (q (w 0x2451483c3067e 0x1b8c6bd42cf8536 0x35ee3bf8a1e8827 0x29fe11486e514fd) (w 0x23409483670215 0x67c50382f500de 0x8a420982d88217 0x2b9c18e83188253)) (q (w 0x97612e8ae48633 0xf0c02e82cf169d 0x177a167c0091452 0xcfc6be4ae581d6) (w 0x2da62a98b689b03 0x360e38a870706b9 0x5e24c3c4df130d 0x1a444a84d858982))) (q (q (w 0xb426c3c8d71296 0x223e4478d89844e 0x362e167829b0786 0xa6c31c826313ed) (w 0x1a742494d8d867e 0x89c16c4d8f8aca 0xb3c14d83c31b23 0xb3c094896c9b27)) (q (w 0xf0c0048a290536 0x365e01c82829b2b 0xb4410582f30645 0x36660578cda8647) (w 0x10f401d87f31769 0xa0c0098647146e 0x1c2c1ad4a379906 0x44c141435b86c6)))))) (q (q (q (q (q (w 0x25121b1c42106b6 0x15344a989770d0a 0x187c2e585f915be 0x1cfc56c470b8c36) (w 0x2cbc51b494589ee 0x1cfc1c28979021a 0x10540be834f0b2e 0xc14470894f12da)) (q (w 0x365c4a04953940e 0x2ce44a2897892ef 0xd8c3408d750d22 0x9ac4a980cf1156) (w 0x3604005890f1aee 0x1b0c36983cf0f2e 0xbfc094896d11c2 0x9045a782d1060a))) (q (q (w 0x83419180710416 0x22040998319082a 0x2451484a10c76 0xcfc1e1829b059e) (w 0x128431d820b06ca 0x2d3c14d820d067e 0x25161e180091452 0x35d24a9c73f12f1)) (q (w 0x22ac27b836316d2 0x24c12080cf15b2 0x35dc1358305011a 0xc8c17f8acf121e) (w 0x1cfc1b982d10416 0x117419f800b044e 0xf3c3cb863b1b02 0x23840948415169e)))) (q (q (q (w 0x128444081330632 0xb3c14d80091452 0x90413f40938786 0x89c168820b060a) (w 0x25140498979165e 0x18ec094833f11c2 0xa6c44081330632 0x28a425083c3059e)) (q (w 0x223c49940938012 0x24c1e182cf0536 0xf0c14d82cf1b22 0xbce179826a8127) (w 0xd8a17fcd1b1281 0x25cc48788ab049a 0xf3c1368d791266 0xa6c1678129060a))) (q (q (w 0xd8e1e180091452 0xb6426080cf02f9 0xb3c5038363044e 0xd8e04983c30536) (w 0xf0c14d82cf1b11 0x2c8c39689f688bb 0x9b422e82f306c6 0xbce14d83c3067e)) (q (w 0xe5c099831911c1 0xbcc1e1829b059e 0x117657388e086c7 0x3612440c2f311c1) (w 0x88418c82d90266 0xd8c22e8a071102 0xf0c14d82cf05e6 0xa6c167888f0126))))) (q (q (q (q (w 0x6ac21042218786 0x1dfc59589650e16 0x253c4b9897b0ea2 0x12dc3ea893312da) (w 0xdcc18286d30982 0x362c11382d105b2 0x36040048a290252 0x8842028b430126)) (q (w 0xbce1e182cf0536 0x19a21b1c18d022d 0xf84593859f197a 0x24cc31183df0ea2) (w 0x25b44a7897312f6 0x82c36980710482 0x1cb411382d90646 0xbcc6c583cf1646))) (q (q (w 0x2d0c20283191af2 0x24c251833f0442 0xa6c16781291b02 0x8861e180091452) (w 0xbce0be80cf0709 0xc664708b2f12f1 0x1304191808f05e5 0xcfc11382d105b2)) (q (w 0x24c1e1829b059e 0x36346c5825d0c72 0x3ac54b42f38442 0x2da46c7895b12ca) (w 0x35d44bb44059156 0x360467a88ab080a 0x12dc0048a290252 0x2341058241060a)))) (q (q (q (w 0x362c0498d930646 0xb44110863904ba 0xf0c1c1829b059e 0x1cfc56780af067e) (w 0x3634487822705e6 0x23846c589330442 0x182094c22104ba 0x4a4004806f0266)) (q (w 0xb3e1938b5880c3 0xbce19580e306c1 0x211418483110ff9 0x101618889e28647) (w 0xdaa22ec3111071 0x1d94659470b84d2 0x223e21b864e9103 0x357a4a2c5290cd5))) (q (q (w 0x9341ad4977845e 0x169421b8af693ef 0x28de164839e9453 0x3302573c1c903cd) (w 0xd9c0564b39861a 0x19fa5a7c13718b2 0x8e45674b5996de 0x2044f14b698e86)) (q (w 0x2ed6125828296df 0x32ce2d683b515dd 0x1e9267ac3dd134d 0x8141334d5f8ae6) (w 0x361631381fc9aef 0x8f46c4c4ef0019 0x5440aa4d8b8456 0x55c0a8860482ab))))))) (q (q (q (q (q (q (w 0x26de3a289b682af 0x2a8a6c6c99f06c1 0x3b43ef4aa38e86 0x3646230852c9b1f) (w 0x8726c9c55f17a5 0x1072002c0051046 0x202c07a421d87a2 0x36762a98b0e9b37)) (q (w 0x367e30284a70c0d 0x14726d0c2730235 0x78c0be4da3889a 0x11604580449b4b) (w 0x11660118aa108b1 0x147a6d3c58d0e71 0x1472012c51b004a 0x5126d4c0db08aa))) (q (q (w 0x36ae0b9817d0b12 0x36b630485730bc5 0x14fa65bccb70a71 0x1472699c4eb1a66) (w 0x63408d4daf8b2e 0x17262e4806e9b63 0x1ce26d9c6951281 0x14726dac7950672)) (q (w 0x153457e4db7889e 0x36a62e18da895fb 0x36e622986e50cad 0x12826ddc6350e71) (w 0x13443014dbd88a6 0x1a54348893c9b7f 0x370e27987389b83 0x35ce27585471ae5)))) (q (q (q (w 0x5ec0cb808503dd 0xce41b54dc582ee 0x12ac23e4dc7880e 0x25b434789409b93) (w 0x37363c88b469b97 0x25d26e7cccf02f9 0x25626e8c95d0eae 0x37466e8874b0e9a)) (q (w 0x374e37e86370cfd 0x241a6eac6b31029 0x257e4af87550ea6 0x375e3a887551219) (w 0x10c0374ad795ae 0x37663df85388087 0x12826edc7d112c9 0x1d4c4ad4ddd8dfa))) (q (q (w 0x378615482d69bbf 0x8ee22b823b1125 0x31626f1c4bb0b89 0x1e442a04de58f2a) (w 0x379e3f684808a83 0x224a52dc45714b5 0x1d0452d4de98dc6 0x37ae099806e94b7)) (q (w 0x37b61cc839b0532 0x2b26f7c05902f9 0x1c1440d4df1826e 0x28ae6168a2a9be7) (w 0x89c616c2370019 0x994201836a9beb 0x29065208df78ed6 0x37e66ae88630f65))))) (q (q (q (q (w 0x140a6fdc1b50c09 0x2c4c5474dfd8872 0x20542104b13886e 0x16c0064dff8c02) (w 0x2f410887e29c03 0x169c54a8b13016a 0x16b41d98aee952b 0x11942528c529c07)) (q (w 0x2bec30187870f12 0x38162e98a1f1992 0x317a703c5d318f1 0x27438c4c5f87c2) (w 0x2cf450f86b907c2 0x1664422409d8f0e 0x34522ccc6051b3e 0x30f41484d15837e))) (q (q (w 0xe2c1c7862507a6 0x1dfc3da4c3d8e32 0x6261d481889c13 0x341d8823711e1) (w 0x251c1d4881a9c17 0x1dfc56f8d7b124a 0x2e8e3618ba2924b 0x22f2706c5a51625)) (q (w 0x383e20f81c10dda 0x383a708c30d0845 0xecc5684e0f8766 0x6bc0de81e69c27) (w 0x32646628e1110d6 0xbe41344e158766 0x107270bc36b0732 0x67c0b94e19861a)))) (q (q (q (w 0x8141cc4e1b9b56 0x202c5d8420586d6 0x2fe430280f10392 0x38761f085d3154a) (w 0x2c0e09b8b0300dd 0x367c3038313175d 0x20340784e1f8842 0x72463b880117ae)) (q (w 0x118443140f1836a 0x10846cf8e1f0616 0x1e2437a80f11c3f 0x174c50f87b90f0e) (w 0x81470b40f189be 0x388603b8b109c2f 0xa120e8c1d102e5 0x10643024e23999a))) (q (q (w 0x3872713cadf1c4b 0xc4c5884e1d8b4a 0x72a588c41d083e 0x18143018bc300fe) (w 0x158c45e4e299aba 0x16947134e2b9192 0x17fc20f4e2d8dda 0x38c6115800c9c5f)) (q (w 0x1eb638687ad0cd1 0x13743878bfd0a85 0x38d62e9895a9c67 0x38de3ef882704a1) (w 0x1ba716c5d31c59 0x7cc3354e39863a 0x211444286f89c77 0x38fe0ff800c9c7b)))))) (q (q (q (q (q (w 0x246a5f1c5cf17c5 0xce470b4e4187ae 0x347e3a08d1e9c2f 0x3842721c0810c0d) (w 0x39044924e45875e 0x282446e49259c5a 0x388e1878e229c83 0x1134509ca130019)) (q (w 0xe6a723c23d0456 0x2742cc4c6598ca 0x8f41158a12813b 0x284e66682828b33) (w 0x1792724c2870415 0x1e2c5fe45e58766 0x392e31189a297fb 0x147a726cd891a05))) (q (q (w 0x2bc6b34e4f89ba 0x32ee65d87fc9acf 0x1482728ccc50f4a 0x239a729cd03004e) (w 0x23fc5b48e558762 0x23fa72bc3dd07ae 0x1cdc199854317fa 0x396455188e69cb3)) (q (w 0x37c62798df09cb7 0x8ac1d2800d11a2 0x2a8c1a788cd047a 0x2b272ec7430746) (w 0x34685c4f31a16 0x1d0c1a7823d0456 0xc945358e589cbf 0x150c5fe88d09cb3)))) (q (q (q (w 0x2ff672e87370666 0x395c5fe8e591cbd 0x16942814bfd8746 0x241448584371cc3) (w 0x200418980129cc7 0x20244068c111ccb 0x292c37a85d701e6 0x29ac4fb8c210656)) (q (w 0x38cc7318e67849a 0xdc40868e698d1a 0x1c745268a349cd7 0x13741a788e70a86) (w 0x192c731820d042e 0x241421b862311fe 0xf3c1ee897107ae 0x1a341d183711cd6))) (q (q (w 0x165c7128e589cd7 0x150c2e58a4d02ee 0xe8c1b88e6b0e6e 0x3982712c47108da) (w 0xf74719c4371c66 0x389446788d711ba 0x11c4236837117fa 0x2b409b88fe97fb)) (q (w 0x3896473800d074a 0x8f4115868d1cce 0xe8c72b8aa31cba 0x397621b8a089cb3) (w 0x399c48889051216 0x39744824e618d1a 0x39ae1ee89711222 0x235c4718e5d11b9))))) (q (q (q (q (w 0x83472c8e6b1cc2 0x1cac38d8729069e 0xe8c1b8810d17fa 0x39664e6834e97fb) (w 0x1dfc7144e5d8e86 0x210c2a18b9f0b96 0xd3c1db871b0e42 0x19a410682170de2)) (q (w 0x24bc21b86231412 0x24541998df11cba 0x24a4126868d059e 0x2ff448088d3126a) (w 0x51c1b8810d0746 0x239a421c47108da 0x399c1868e5b0796 0xf0472f4bfd883a))) (q (q (w 0x2ff41ee83d711fe 0xf741eb88fe9cb7 0x396c1998bfd1cbf 0x1bb44824bfd8d1a) (w 0x272a736ce671cb7 0x37c41cc834f0402 0x1d0c1e78e5f0782 0x2ff473687250e56)) (q (w 0x1bb446b4bfd8d1a 0x2ff61b8810d17fa 0x86464884e317e1 0x39ac4828e630422) (w 0x2fc673483dd12e2 0x1a341e08e5f1cd9 0x8347358e609cc7 0x2fc4395871b069e)))) (q (q (q (w 0x28a446e4bf19cc6 0x4345fe8bf111ae 0x1bb44944bf186e2 0x15ac236884317e2) (w 0x484092812308e2 0xf7457c8e669087 0x250e48188d51286 0x2fc634583dd1ccd)) (q (w 0x15544f6890711b2 0x24aa4a1c10d1286 0x210c4a189270aaa 0x37c4490484386e2) (w 0x8ac47b800d074a 0x1d0c1a78aa3047a 0x1e2c67043a58746 0xccc2a189210b96))) (q (q (w 0x1bb24a1c72b0e6e 0x83470643a5874a 0x27b6719871b069e 0x27b45fec3a30dd9) (w 0x2be44a183a512d6 0x15541ee846d127e 0x24c44ac894d121a 0x484091884312ea)) (q (w 0x3c448243a586e2 0x292c3878a6b0a5e 0x3c62e98a1f1992 0xd7470386650f71) (w 0x3c2421cce10e22 0xf7442140f1821a 0x174c46788d711c6 0x244470e89049087)))))))) (q (q (q (q (q (q (q (w 0xdc408680f107ba 0x3c61b883a51086 0x4dc62c872f0159 0x1c643d786689087) (w 0x397449786231287 0xd541e083331086 0xb3c3dd83cf122a 0x93434584df1a6e)) (q (w 0x240446989351252 0xdc4090812301e2 0x218a078c3a50ba6 0x1ee41ae89ed8492) (w 0x1c443c387890b46 0x24341ee8ce11c0a 0x25d446f8931129a 0x174c2b5847101e2))) (q (q (w 0x3c61b883a50a4e 0x8ac71284f30019 0xe8c551834f047a 0x1ff21d2ce5b0e86) (w 0x211421084ff0626 0x18942d185ff0f6a 0x10dc3258b130e1a 0x1ed24a6c5d70b9e)) (q (w 0x1b5436d847d1bfe 0x117c3bf85a5164e 0x8341a787210a86 0x2b7c2e585cf129a) (w 0x396a4bac4370d2a 0xe9448589750746 0x24142aa87691206 0x197c0908123120e)))) (q (q (q (w 0xea41d888e8874b 0x48c0068df112eb 0xec44784dff8242 0x8f41158dff1c3b) (w 0x48c1d18aa3069e 0x1bb44774dff8e86 0x2a8c712c41d061a 0x3892719cdff0246)) (q (w 0x37fe6ff8e330796 0x389647a843711d9 0xec447a8b1311d9 0x8411b817d0b2e) (w 0x38ce1a7820d1b82 0x2534325870d19c1 0x370447a88ed1c4a 0x1ce429a867e929b))) (q (q (w 0x33843dc877d0dde 0x26428245358ed2 0x1f7c60884e306be 0x54549893c9cc3) (w 0x1ff473080310022 0x72412485350bfe 0x108413f8285036a 0x18e40ff894d061a)) (q (w 0x8346e0823f03e2 0x37c41d4891e9527 0x8347068e63801a 0x1af44f982909ccf) (w 0xe443da824501e6 0x1e2c1678a4718ae 0x2b448b812b064e 0x3404b84f31be2))))) (q (q (q (q (w 0x89c56f85d71cce 0x37047198a930556 0xec447749f3869e 0x31d2549c34f046e) (w 0x180412489e30fda 0x9fc01b85cf0bae 0x2d6c14785350842 0x23bc31c81ff061a)) (q (w 0x252c106865f047e 0x91435e8b928a6b 0xb3c62b83910f6a 0x4ac6b583270f16) (w 0x37c4056845f1232 0x175c04b84f31a16 0x89c56f800d0b9e 0x24dc54985350556))) (q (q (w 0x1da40a3834f13e6 0x9e421045359b82 0x253423e847f0c02 0xec46e088ed1c4a) (w 0x2b7c2e5854308be 0xa42c48de29297 0x253602d817d02e6 0x398c1d48d95123d)) (q (w 0x108413c8b1293e7 0x11f423f86010bfa 0x4a40064a93886e 0x245c63acdf11727) (w 0x117c4f98a930752 0x253456f85cb0a86 0x252e6e087691296 0x37c4094894d0019)))) (q (q (q (w 0xea41d8891911de 0x14d4390834d1296 0x494091810d0aaa 0x14d61d28121024e) (w 0x1fc401d8011184d 0x6d40e482490fd2 0x1a44210827f050a 0x27ce21f864a9297)) (q (w 0x3cc1af87151822 0x1fa43fe80971016 0x8dc11385d7001a 0xc2c18688f115be) (w 0x1a44106894b0626 0x218c16e82669297 0x1b6c2e78ce90252 0x2b7c37788f10daa))) (q (q (w 0x38243bf83b11656 0xd3c38f871b124a 0x251c4ab84711296 0x48c08685350ad6) (w 0x2de2133c3a50cbe 0x14d667087b90f0e 0xc41398c1106b9 0x1ff429a86010902)) (q (w 0x7243f686ed126e 0x310c20f841d18be 0x180632f85551b82 0x99c30086ed128d) (w 0x17fc29a4267874a 0x2bbc621841f18be 0x37fc13383a31922 0x3c432f8371074a)))))) (q (q (q (q (q (w 0x248c43a88fa84cf 0x31fa1d2c3c10796 0xea44914601861a 0x89c0068df10e3f) (w 0x248a492c34f046e 0xd344a683a918ea 0xe9430088fb124a 0x99c4a8895d0dda)) (q (w 0x48409381250246 0xe961d488e884cf 0xccc4ba894d13a9 0x253447749258dda) (w 0x249448c800d10ea 0x48c19a83370666 0xd141a18127024a 0x395c72d426784ce))) (q (q (w 0xdc69148ef87ba 0x85c1478b5b1626 0x8dc4a64919861a 0x239c094800d124b) (w 0x1a5447789711232 0xccc6f885551206 0x244448389050782 0xf741f083df1cbe)) (q (w 0x49c092812304ce 0x2112133c3710242 0x1e2470288590b46 0x381c50f84650f0e) (w 0x168e32f8471129e 0x2b40b9872f146d 0x168c07848ef826e 0x168e13385270ad6)))) (q (q (q (w 0x217c0e4880f0139 0x381c2328b9d10b2 0xf7c48284df0f76 0x11c42d183dd07c2) (w 0x99c29385d30ad6 0x3c432f8371021a 0xeac1c5409d91c2 0x4ac3be832704cf)) (q (w 0x2b44758739122a 0x397455184f31be2 0x168e31887430ed2 0x84410c84e30fd5) (w 0x2c4c28185cf10d6 0x2cac56f86d50db6 0x24bc21b877f0b4a 0x1a544948bfd0b46))) (q (q (w 0x85c70645a3926a 0x24a4492891991d6 0x4a448c49258d2a 0x39744978925001a) (w 0x168c1f389151be2 0x24d434a892917fa 0x398435c8b9e8b47 0x79c4cf8cef0c82)) (q (w 0x1bbc33f845f1ad6 0x3c3da8241048a 0xf9c1678c57177e 0xcd448a800d0f16) (w 0x168c39a8333066e 0x15543b489270d2a 0x48409381250246 0x24d449483711202))))) (q (q (q (q (w 0xd7412486f6824f 0x287c52587b90f0e 0x1f472145a38ba6 0xa0c72e8b1e8c83) (w 0x333432083331086 0xfb41ac8915173a 0x221c2d183cf07ce 0x381c077846510a2)) (q (w 0x24ac23885d30f76 0x24a45fe81270ad6 0x27448088d3126a 0x48c1b880f10cbe) (w 0x7fc5ae409d8242 0x18c4592867b0012 0x2761c1809c81e3 0x20244068e650fbd))) (q (q (w 0xcac0c786f501e6 0x34dc4fb8c210652 0x49e1ee824d14d6 0x15ae1d18e191359) (w 0x34dc4fb8d830739 0x29e21cec24d0d16 0x7fe33d867503fe 0x25922d1c8ef0019)) (q (w 0x4079409d813a 0x1ff43f48e611016 0x2fa3ddcd170302 0x86427187e5100e) (w 0x2c4c54785030422 0xd046f840bf886e 0x24fc2d280be8fcb 0x1dfc67040bf92d6)))) (q (q (q (w 0x3e46f848878ba6 0x4a461648ef8682 0x1d7c34b80f09233 0x24961ee8d7a81e3) (w 0x148a011c02308b5 0x72470f49379b7a 0x30b249fc2490a6a 0x242c67c88e71b02)) (q (w 0x26dc0908843139a 0x35ec1e08333079e 0x152c4838bad11fe 0x8dc2d1494b81a2) (w 0x24942a5895a8b47 0x249604e83711296 0x23ac711828f13c5 0x3974006892f1afa))) (q (q (w 0x8340be88430042 0xccc4db81250242 0x16a42cd89150782 0xf3c1f383ef0b2e) (w 0x1dfc6bd8d5d1c52 0x24ac49385d30d2a 0x249448088d3126a 0x158c0a38371021a)) (q (w 0x27406885610a96 0x360419985a2924b 0x168e1e580d117b2 0x24741d48c571621) (w 0x23cc09281210b46 0xf7456f86010bba 0x242446d892d12aa 0x51c04e854b124a))))))) (q (q (q (q (q (q (w 0x2da204ec371021a 0xecc72d41238246 0xdc44638e0f07ba 0x6d457345a3813a) (w 0x252e4cf835c924b 0x254605e843913f5 0x1e241ae84cb13d9 0x292c3dc86030f0e)) (q (w 0x1b824aec7b71a6e 0x18242658865152a 0x252a4b8c6950b4e 0x6fc0aa871709c6) (w 0x1554493895112e2 0x24ac2e785d70d66 0x32cc6bd8adf0f6a 0x252e3bf8b2b0dda))) (q (q (w 0x34540ab86b30865 0x2192219c5a71a12 0x1a5421985cf152a 0x2a92219c6db0daa) (w 0x155449585d302ae 0x48c4978433124e 0x24544a583ef07da 0x1bb4595824311d6)) (q (w 0x240449a877f1966 0x22e449485a706e2 0x2742d188d30706 0xc4c0de84208247) (w 0x23042f289488867 0x48e091892d013a 0x1e1c3c4893f06b9 0x332450f8a4b0f72)))) (q (q (q (w 0xf742e98bdb130a 0x38ac45888bf1176 0x152c2b08e03116a 0xdc404e812309f2) (w 0xbb42d58c768aab 0x1ee44ae80ef06ba 0x34544c18a1f1496 0x83453345a38ba6)) (q (w 0x2f6418b86f7125e 0x342447586b316d2 0x35c65985ad164e 0x79c033888d107a) (w 0xf9c1f783ed122a 0x249c2e98d150b46 0x240446988b91256 0x158404e83710aaa))) (q (q (w 0x14d22aac1230a96 0x1ee4077835d05da 0xf741ce89831496 0x12c46ea45359212) (w 0x294c3da8aef083a 0x14d42ec877f0766 0x25541ee839d0866 0x236c49688c112ce)) (q (w 0x158c2a585551212 0x2761b8809d0246 0x243a091c0c311dd 0x1cdc632443386e2) (w 0x14d65878a19149a 0x1ed42e586ef16b1 0xd7c12087111496 0xd722aac76906b6))))) (q (q (q (q (w 0xc345f6456385da 0xb3c19288e9069e 0x37f22d1c3dd06ba 0x1ff41af8c110e2e) (w 0x379a2d3cd170f76 0x17f4210831304e6 0x92412285a70bfe 0x16ae11b834e8b4f)) (q (w 0x28622aac0e10aa9 0x3843b484690a4a 0xd7c37789210482 0x292c3dc878b06ba) (w 0x2c3a292c3dd19c2 0x39623ddc4690aaa 0x1d0c06781230666 0x24b61ee8ade91df))) (q (q (w 0x248449fc3a90dd9 0x168c1928aa29297 0xf7434a85a706ba 0x168e2eb874317e2) (w 0x24b42d1893f122d 0x149c067810d11de 0x107c2ff892c8b47 0x24fe1ee83a315de)) (q (w 0x14944a585cb0f75 0x2fc41ee88ef0b46 0x2002292c10d0a4e 0x1c846b5834f1aa6) (w 0x14ec29e880d08be 0xcac07087b501e6 0x169c1ae835b0e22 0x175c2e583dd0a4e)))) (q (q (q (w 0xa0c009803a8b47 0x205403282490fde 0x1ed436a88630fba 0x1dfc59585a78db6) (w 0x2fc3b485a3127a 0x149c5f883dd1b82 0x1a442d340bf8b9e 0x1eec4b5877f1656)) (q (w 0x172c2e780bf08e2 0x33c1ee8333125a 0x1494086852717e2 0x1cdc576835e8b47) (w 0x1eec05f45a7864a 0x252c2e587690b4e 0x24fc29285a3125a 0xf7404e810d17e2))) (q (q (w 0x253c29380cf0866 0x149610c89f2817f 0x248c47d8919159d 0x25e22d1c3a90762) (w 0x1cac2d340bf817e 0x2fe05f88e08b4f 0x2fc2198e351259 0x179448240bf918e)) (q (w 0x51c70747ef86e2 0x2fe05f87ef07ba 0xc523f7c2271445 0x20448cc067107a) (w 0xb94615835c925b 0x934167493d85c2 0x286448a8931127f 0x13cc07c81231692)))))) (q (q (q (q (q (w 0x252e4ed864a81f3 0x24ca4a8c24d1681 0x2dd433540bf817e 0x1a2c4fb8d8301c2) (w 0x117c639495d849a 0x934345866d136a 0x2fe1c180be92e3 0xd0409b8d210941)) (q (w 0x3c623580f09307 0x2bba0cfc19f0285 0x1d0428f89ad8b2e 0x2bbc7178ce093db) (w 0x2fc24f9c77f07ba 0x33624fdc3dd073a 0x24c0918333185a 0xec445a88ff11ce))) (q (q (w 0x12ec57783b30752 0x1d1428f85210b2e 0x23ba049c4eb01ae 0x20744e948ef8782) (w 0xe8c1d282391546 0xf74477860115de 0x1d1428f859714b6 0x23da477c0d709d6)) (q (w 0x25ac0068cf91afa 0x2864234855492d7 0x394c013896b0aab 0x48c19983c1136e) (w 0x35c3a2852107ba 0xea44f9496b89d6 0x7442fb49d39242 0x16c4db85a7149a)))) (q (q (q (w 0x1d1428f85bb046e 0x2bba0e8c0d709d6 0xf2c0e843a5874a 0x274c2aa8d03074a) (w 0x27ec1ee896b0c02 0x1d1428f8597021a 0x231c47780d709d6 0xdc44bc80931c06)) (q (w 0x2342049c0bf013a 0xec41d488cd16d2 0x296446f41d193da 0x233439c86dd0ed2) (w 0x9c0068d7d0406 0xf043cb89b7041a 0x1d1427581230666 0x23441d48aee874b))) (q (q (w 0x12840e888dd074a 0x14842e185bb0b2e 0x35c3a288b10a3e 0x13ac04988e31c06) (w 0x79a049c0bf013a 0x1bdc431888d099a 0x273427789ec83a3 0x1d14199834f1cae)) (q (w 0x147a1d2ce5f0782 0x8dc00684ef169a 0x242c67c88e7044e 0xccc1e0834f074a) (w 0x22d46bd83cf1cbe 0x1dfc06b87451c26 0x1e5c4c143a5920e 0x170c2dd85558942))))) (q (q (w 0x89c70584ef0a3e 0xea4478891b17b2 0x35c4f983a30762 0x380c46345f78e8a) (w 0xe961d288870bee 0x7042fbc3b3083d 0x24c1d28978910f 0x24e05f809d06e2)) (q (w 0xe9669b8aeb13ed 0x67e1cc819f073d 0x341cc8da910d1 0x1cdc39784ed09de) (w 0x434cd810786 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544757697216952384430357291049),(2,1623493642814782324740),(9,468400752277372933),(15,4501537034272000925731),(17,1026932878649893005),(18,9003002018649834406021),(33,905319193217540233),(34,756693258285949060),(48,465521978473571079637641101456),(51,222654191878160),(73,42208019458407956816948007773718454337),(78,628941247809623310370184618102),(80,382836206641291283),(95,5152286700545276884034265923108961),(98,8302025727902194278547),(99,959369535638675603),(120,616563963479774794375490879656),(123,1153058409174196425),(124,302206635342873029500223567023976768528425),(125,968391031162069145),(133,65289890325938369132175508),(145,968376734759198867),(147,314468205850213194672860635160),(148,102815948365981),(151,10404391531424638001170),(159,986391133604241540),(170,382851052397142045),(171,436900844995321877),(173,436884899929210900),(191,4501298320950218342431),(192,53332488216599),(196,53332018733115),(204,75564800543957035869487248),(206,117658147291287),(207,619035913036677177452637946002),(229,19344510362924130330935312),(231,184661330094096389),(232,274854729019146898384798203934),(235,106114550341785),(243,224853215133712),(255,609136625549358428175966994597),(258,5071211524843159262822411359510678),(270,292766965087789104),(272,1035930730243580061),(282,8560320698775009304709),(285,8707894651364685750405),(289,5704736797),(302,1040434329870999715),(303,1040457421293019305),(307,4501284809600976396314),(324,2213875031462885302313),(325,4501537032622934736915),(326,1765472083938951214),(327,481942341511651369),(334,71032730632416633300484259),(358,71636086715060426458071173),(359,69822948237350),(377,531454995149824019),(383,7379161548077886939161),(396,136354744041577),(401,32039854976030249945767966),(406,3800295016303744548899),(429,34088551759894),(433,283744370790965268),(454,1062944626661163080),(459,855787295844155546),(462,314473344338425452346902765609),(466,4990007617582793217380838076244009),(497,1783460091014864912),(500,15369789542),(501,463906499706937385),(505,831925025987217026776547139600),(508,106115691405456),(514,262470491963639807555798409246),(521,130307497607341),(537,1253430),(552,69825162862637),(556,604183958513321706073128992909),(558,29318849486141356111142952),(581,74357535088955371766227094),(588,222658218901580),(601,1035916984737120284),(628,14647120165776485146642),(639,499956736397221924),(643,9224480056518695936147),(647,73753035317186206864400548),(654,990910679573102740),(658,3837377684775725506565),(666,42208060040567997848007791489848926358),(669,999917878962077846),(672,9445881518899972595902),(682,65893984287358909412515987),(683,136903761911961),(689,4353931535042644164655),(691,119310501748832),(693,67706819200060398510612508),(705,1144037465621504158),(706,9076793500193768792262),(716,73752924578172769286791316),(718,572010485097168925),(721,614092009753489360891675156541),(723,67103352950424095817187383),(725,9002857882568352759941),(730,32040076413534074370097180),(740,42540143930533009022108661474844328094),(742,32040113316027771239383056),(744,436899747496984607),(754,69824693149725),(763,35738288914461),(768,35738289020969),(791,14499618279578013556770),(800,53332622581777),(801,1062975421309026477),(809,572010484829167641),(811,1062977070777794724),(814,67626139820100),(828,1071984270166769830),(830,8154447272264659714180),(834,486445391383535689),(863,2361403942008437063696),(880,4021867644610805334060),(884,15906668716),(886,69825498619964),(889,77078245480484181116698814),(893,4501537039771236974642),(900,25087498400989216531152900),(901,4990042272347110940979743367118998),(911,12482781245),(915,990909029164671124),(967,1837536273637007380),(982,38387933203288546393972774),(988,69826371108926),(989,4685786329110905841208892808740919),(997,1153061708313116862),(998,140200551833744),(1005,25390246441303525124358148),(1006,213862125879372),(1007,216056316706820),(1008,27202085455049552476389380),(1009,218255339962372),(1010,7932942211147155800211),(1011,220459195646028),(1012,217706389553168),(1013,224852409729028),(1014,3763523139640452431888),(1015,8707709982337003790499),(1016,3252489),(1017,3350793),(1018,3219725),(1019,3285261),(1020,3350797),(1021,213858098855952),(1022,215507366297616),(1023,486447590608248900),(1024,220455168622608),(1025,1031415580978757704),(1026,71333523232275341860118673),(1029,3252503),(1031,3350807),(1032,3219739),(1033,8744815141316982169778),(1034,4095654622005155168305),(1035,166075907614465589604080917810401662697490),(1037,67076719550524),(1038,1098973427841343635),(1039,1148554809546907849),(1040,3219749),(1042,3219773),(1044,3252519),(1045,6715344507893325414428),(1047,3350823),(1048,3219755),(1049,17614096474918247351157474233877225490),(1051,3350827),(1052,29318849486141356111101968),(1055,81920126525522),(1057,470474041341850402655652970643),(1058,216061149134924),(1060,38083524784860919274651664),(1061,3689546993468761587716),(1062,423386199433338905),(1063,436893148413927445),(1064,3252551),(1065,3252549),(1066,5922721126019228111402469926436868),(1069,9224214310602019152016),(1070,3285319),(1072,32040223973968167777640452),(1073,4095654622005155168302),(1074,217710416576588),(1075,3837251568591855493145),(1076,65289853522529363233710237),(1077,224307486343244),(1081,842268249550995600),(1082,292768064599334953),(1086,1130522268021661844),(1088,633902377437122862257838407832),(1089,2361403943108284235792),(1091,53330676531229),(1092,217710550548509),(1095,3984965149813551734820),(1096,7859155233203050152083),(1097,8707894651364685938852),(1115,869298644414054428),(1164,1807988108998335512592),(1170,1842025578270933025),(1174,2988593241614409072670),(1179,604185469781312727495552417940),(1182,4686004453566807679023),(1183,572013781484757033),(1185,2576158204948905274243567503949862),(1186,292185285143130405016711774231),(1189,257522056869060610790890029060),(1190,37222684218331365459690509017707249797),(1192,35667370430758769628995625),(1193,2007160),(1198,4503229787091869566228587098857513),(1199,139652339515511),(1208,4503229787091869566232438141018153),(1210,102266124640317),(1211,71333560125763489614766213),(1215,126459139006569),(1216,8449599696438547857609),(1217,619035913626977496358974627987),(1218,436896996973273119),(1219,4353823461296977666073),(1220,94019318333572),(1221,2039848),(1222,11342749842),(1223,123706736386205),(1224,67076316897340),(1225,17114816716),(1226,584365431650461100515561529484),(1227,7248248891),(1228,3911115109376611991556),(1229,262473817026242664836754456580),(1230,864796144299327633),(1231,16624242828372074685399044),(1232,1053968771944571045),(1233,468429893160771625),(1234,486445391383207977),(1235,436884902144081945),(1236,128657961754837),(1237,584378427639960483573290868876),(1238,14832099388),(1239,36874635854231938275885101),(1240,123708011561121),(1241,53332622442525),(1242,4058752127205888016406),(1243,959370086669648029),(1244,604184865318429938479321612420),(1245,67075914039325),(1246,9003002018649833939091),(1247,15905800252),(1248,9076798002144061595846),(1249,35667370430758769427669033),(1250,75567051312472798621507762),(1251,9076798002144061595798),(1252,1004372544080232558),(1253,125905155670162),(1254,15369281682),(1255,572010485164728352),(1256,100065961246871),(1258,1466500),(1259,73752924596187168735658117),(1260,117108861214852),(1261,3726688208735562776580),(1262,5172623589183428988410565947334834),(1263,9003024536647971258525),(1264,192971404951628),(1265,3911115109377417396240),(1266,4686022498754260066359),(1267,1004422574141300882),(1268,9003056068991047327908),(1269,1153058409308528856),(1271,4295295000),(1272,7859114700806403817619),(1274,1384472),(1275,463904850170945558),(1276,959364587500781715),(1278,9408839395470833500310),(1279,8412490010766983078020),(1280,2693517391279308349460),(1281,9003002020299303198868),(1282,77078245241767559389659290),(1283,12819243169),(1284,544992186539212836),(1285,8560320698775009566884),(1286,16712130759),(1287,53332018692116),(1288,6174507067),(1289,31435650401695414199042065),(1290,67076987781165),(1291,69825766850605),(1292,8523368657784919367830),(1293,9445859000902036734078),(1294,9002857882568352882836),(1295,572024229395619902),(1296,12550824068),(1298,468430992873914404),(1299,140200686117008),(1300,454916894383218748),(1301,20272937941218944043466908912402530327),(1302,9445881521098324631742),(1303,140200551866512),(1304,1008900880973963325),(1305,9224218816401341014189),(1306,1126004372998037658),(1308,9003074085041038721187),(1309,8523395679382683590806),(1310,8707908163813708046537),(1311,75564800543959785789448349),(1312,5071174386037480880101553681383568),(1313,9408708775686597656730),(1314,6174507059),(1315,69822948237334),(1316,9039746869864923635853),(1317,69825297104947),(1319,499958389490360388),(1320,35738288791561),(1321,8523710524),(1322,631423777755086811763161129138),(1323,9445854496202495369431),(1324,544994935452770340),(1326,1040457422299799716),(1327,73752924596188818204934349),(1328,97318457319579),(1329,38083487868852574695440400),(1330,3800358072196287201288),(1331,3800484172986323378212),(1332,486445941139144740),(1333,463904850171019305),(1334,69823915659915026832359586),(1335,71335294173757310690951308),(1336,3984965149814021390372),(1337,73753035317191153861034117),(1338,328785314464317460),(1339,119859250946199),(1341,71334187369106840803901597),(1342,3837138964855463813125),(1343,73752924623208766164541603),(1344,12684861484),(1345,66498484090646673965162644),(1346,73753182900152593737392292),(1347,328785314934104084),(1348,9445854497301805596873),(1349,73752924623181820881182740),(1350,3578997135614385790996),(1352,454911396825079828),(1355,436884899660742676),(1356,6107603004),(1357,292768064666312729),(1358,12953559068),(1359,571992890763616281),(1360,9003042556543501631629),(1361,1031427680707649684),(1362,50583374045204),(1363,7933059316282608001171),(1364,1153058409308397769),(1365,1004422576154566802),(1366,391843406298685460),(1367,436899746758762521),(1368,106114751766686),(1369,4353895527688249614374),(1370,391847256133091353),(1371,7248289851),(1372,16624427273292065200537604),(1373,67626139820052),(1374,53332018872340),(1375,3800475185030400983044),(1376,8302007727799416422557),(1377,7969952814327913545876),(1378,3837359656632313847816),(1379,8301994210404001357972),(1380,9003002018100078518420),(1381,9113790571682373214404),(1382,5071181814282179479670321510105242),(1383,1098981125026775188),(1384,67076719345693),(1385,6510043165),(1386,5030641764152748955901420025086100),(1387,139653413257335),(1388,77078245471474781429055651),(1389,247711724743057416),(1390,391843405828882440),(1391,69826907979838),(1392,531478088451285062),(1393,66497856896837421186056339),(1394,866587045224723671739441291287),(1396,131403183644834),(1399,8523579452),(1400,129207650459860),(1401,15301713965),(1402,531472590490353686),(1403,50583239688252),(1404,1035937876733272169),(1405,50583374045252),(1406,74357461315493724436447433),(1407,1523835),(1408,77077322904563323418026144),(1409,3813556047655863219273580453986451),(1410,117659958976631),(1411,8154447273364238590130),(1412,1067476271821963476),(1413,15905800284),(1414,35666521781434042695475239),(1416,1947272272896231480638395224653848),(1417,3837377681477190885412),(1418,38387305910397901178519568),(1419,77380661362296176107815099),(1420,65893984296366659362726035),(1421,8670825501939333521581),(1422,8670825501389309190301),(1424,4949435369223912697051987509067924),(1425,9224227824150619988131),(1426,616564265785070709825361739938),(1427,8523710556),(1428,8449410519962276364451),(1429,67077457846357),(1430,468418894219214865),(1431,125352446599209),(1432,3837386668332527419400),(1433,32040076422541273759055902),(1434,1148548761762881719),(1435,9408708775686597656746),(1436,3578961117263801163801),(1437,77380661308244735987212448),(1438,572024230268117079),(1439,50583239622676),(1441,1148521271623344298),(1442,9003078578194030895252),(1443,75566940582470409327886514),(1444,8191327264458147430550),(1445,544758907139022296324505034899),(1446,66801010702470958015553683),(1447,5071122392555830894130007918149779),(1448,314472436832327428843508301870),(1449,1130524467246309524),(1450,56523776100114064710279313),(1451,8412724196295184293984),(1453,3726571092053426774024),(1455,3837170490052855488520),(1456,2039872),(1457,414377899861377029),(1458,16624242828369326241873924),(1459,5192928283521803088329183917916185),(1460,125906632155284),(1461,38385571736285695195611140),(1462,4381515518200931758853165467959428),(1463,32039854998554295396581406),(1464,609138438975003869461706629321),(1465,9445854496202428186825),(1467,8117414157133615825029),(1468,4095654622002202001424),(1469,4686022466316049661978),(1470,9445854496202495287497),(1471,9445854496202428178633),(1472,89070979162244),(1473,10872922261),(1474,50583239335955),(1475,3837107435809445978117),(1476,8117540287063797284996),(1477,436862909092601864),(1478,436871705521192977),(1479,38387305919409498479771664),(1480,3837386668332997222408),(1481,842268248611373188),(1482,75566940622992358264578211),(1483,9261373532570816012486),(1484,1121526065091354788),(1485,463926291654434857),(1486,3763460089245669244944),(1488,628947292955396876607883231400),(1489,628947897713490627246704836806),(1490,1058448727910678691),(1491,436895898602283033),(1492,1008892082800304153),(1493,131407546204334),(1495,3911115112128210075664),(1496,1783495275789672464),(1497,40877614981350712323733611348555407368),(1498,3837386664484639416328),(1499,53332421550100),(1500,1022435876964696212),(1501,9076843046387409870887),(1502,38387896044061079367925786),(1504,29016581061176261829951504),(1505,572024230804463647),(1506,77078097811945552831226054),(1507,52232909922324),(1508,427877700808679444),(1509,14462679751585358856222),(1510,292766965087723561),(1511,35667149065321336745279526),(1512,292766965087592473),(1513,70126147119328882098208916),(1514,1098981674178478212),(1515,46734747738132),(1516,959369536578289817),(1518,46734680629268),(1519,614092011044941602134019997844),(1520,4353900032386247475235),(1521,572010485097603104),(1522,3837251552646923583513),(1523,571992890763747369),(1524,1008897032951955500),(1525,89070979162258),(1527,292756517445337105),(1529,486445941138989091),(1530,1765480877145907216),(1531,9445881521099734106175),(1532,544987237797502998),(1533,184663529318678545),(1535,468400752277348360),(1536,391847256132993049),(1537,531457195313979417),(1538,3800484172986323410985),(1539,292768064666329113),(1540,3837377657284981891077),(1541,9003074083389556687011),(1542,125909316288644),(1543,14610114065644726239257),(1544,216057726263300),(1545,292172589650920822259486687236),(1546,3837170491702391414819),(1547,982955825293259964260374749202),(1548,4686022498755333808183),(1549,9408938480160462266546),(1550,9003074084491283210404),(1551,26295833830209098598187012),(1552,4058752127206357917737),(1553,12013813892),(1554,3911101602428839280644),(1556,1008895386972848156),(1558,95118830092434),(1559,106115556016156),(1560,436879402505281544),(1561,292766963879583761),(1562,12683935772),(1563,50583642480708),(1564,220690126978818056),(1565,184665178854596613),(1566,11145265866102550199589576959313884792795395473424),(1567,544750443182392329141432254610),(1568,2576128491667399616553449010085904),(1569,571992890830872617),(1570,2576128490155725783654904025522192),(1571,257510570782376071020819980296),(1572,604183656060523895077528502472),(1573,1581110),(1574,486445941139071012),(1575,819743653069250706),(1576,4990007617582793082266799927664660),(1577,179777265418316),(1578,38387305919409498479984711),(1579,531457195314110505),(1580,9224227824150619857043),(1581,3173164278886158188548),(1582,1121518367436087494),(1583,572010483352567839),(1584,436884902009823263),(1585,9003002018649834152084),(1587,76775977064535082988667072),(1588,8707908163813372436644),(1589,14295515285),(1590,436884902143983641),(1591,1807965587151371051028),(1592,75566940623006105717063858),(1596,531476438915391558),(1597,609131789255712101706524459157),(1598,1098981675118002213),(1599,35738289045549),(1600,6644531260),(1601,7248568412),(1602,53332622417945),(1603,9002970490149544894533),(1604,314468809833462620075262853136),(1605,38387305887873854989656080),(1606,486445941139406916),(1607,9445881505702812704935),(1608,436884902009708561),(1609,262472608100382515613655294000),(1610,33551602663468981058895918),(1611,1783492529762345020),(1612,6107398173),(1613,6510305340),(1614,14499672296930857369604),(1615,1769961385082691605),(1616,14499523666597409636360),(1617,269901457261914398696541405188),(1618,628948803854353926367921750168),(1619,860287595661549730),(1620,2029371556979827408900),(1621,53332622876704),(1622,436900846606229529),(1623,2865980636406253242922690956658657241719029912),(1624,5192928283521803696368466437267602),(1625,69825498292253),(1626,3800421132487614578713),(1627,4990007617582793537179848369430674),(1628,292170473846228521325665894420),(1629,3911146643920657825808),(1630,314470321470415540719135735824),(1631,1026922981165473850),(1632,436884902009765913),(1633,1121517267924459668),(1634,7181140013),(1635,38083524784860919475978256),(1637,75566055071195379098968221),(1638,53332622319625),(1639,106114550341789),(1640,4353900032388126613551),(1641,436893148548169759),(1642,9445881521098727104687),(1643,7181475900),(1644,959364588775964829),(1645,59379802611732),(1646,5030641751457478143284042659987604),(1647,65289853477492265904668805),(1649,38387453524891685003911241),(1650,108312969625746),(1651,69825498415133),(1653,16712130686),(1654,4686022498754461417503),(1655,118479416344720865891827728),(1656,46734747344921),(1657,1837528578465243226),(1658,4685909879624235933721),(1659,1747441190741540880),(1660,69825766891565),(1661,1026909785482362908),(1662,631424986976067842369496899746),(1663,572024229798092847),(1664,75566940623008305008754866),(1665,604183655912936430039030988932),(1666,128657693253789),(1667,468429893160960045),(1668,69826908110942),(1670,9445854496202495295614),(1671,32040260867454665727688722),(1672,3837359656632179630088),(1673,66497819940297229112336524),(1674,436900845800628241),(1676,114912388489360),(1677,3800421132487614603289),(1678,7248437308),(1679,8449581680390569533588),(1680,75566534542408513138040986),(1682,75564874335441879278411949),(1683,8744815141316914987162),(1684,16624611794784794387357705),(1685,14610258191279034998814),(1686,544750443698950703900913803412),(1687,66497819940299978696794260),(1688,2109625644955936975099355940069401),(1689,40878710342895401940827433942558097560),(1690,73753109045613507321766036),(1691,4685936917165052977193),(1692,4685936921013880545321),(1693,17114816570),(1694,77380661402821417538936887),(1695,328785314934104086),(1696,38387121451949517917372432),(1697,59380138090556),(1698,55531847393340),(1699,25993897577256564964868112),(1700,100064081485887),(1701,10256777044239291965461),(1702,66497856775238581375606917),(1703,66498041368780108037496965),(1704,8080529691580627828893),(1706,7379517314305567694857),(1707,201763470950416),(1708,184665178586136593),(1709,436871705521209361),(1710,572024230804963375),(1711,67076585381948),(1712,9003042535650968756372),(1713,1031441424602996893),(1714,8449599694786998206597),(1715,116008476704853),(1716,3837377677625947004933),(1717,3837359656632314044433),(1718,9482747950257939415094),(1719,9482639858369324580908),(1720,73752444949314405024374917),(1721,9002979499001893167261),(1722,125357748199465),(1723,819750801170038951),(1724,126459139391593),(1725,69825498636350),(1726,959364588775956637),(1727,67707741861557345777598504),(1728,959369536578281629),(1729,54429986775078),(1730,3726467505962992566307),(1731,9150611997834485768276),(1732,117112149655684),(1733,125908377297061),(1734,2393460521748304015173008079585284),(1735,14499532685342140456964),(1736,4353895523839958990921),(1737,75264192591702293503836308),(1739,3837251556495415623705),(1740,81920864780373),(1741,14647102133782165250066),(1742,9187519002281500024982),(1743,53332622811168),(1744,1807965588250882678806),(1745,8449599696438547783828),(1746,68010194767478374821666956),(1747,74357940935343790536409266),(1748,972894631258988677),(1749,465521675725584822268471689356),(1750,866596112242180292797012377630),(1751,972894630654935133),(1752,283744370790965256),(1753,109959283810345),(1754,77078097897519442973647031),(1755,8117540287063193190533),(1756,8560320691627646886052),(1757,75566940623002805772632227),(1758,1053968221517553861),(1759,101553347939368097936900112),(1760,1026930674324283433),(1761,75566940623001156840734867),(1762,4543804502870635766708869174321300),(1763,9408947465916823945366),(1764,3837341646082565283910),(1765,125357748330601),(1766,77078097856988695796269234),(1767,66498041368789454490337420),(1768,136354878636151),(1769,9408947492308324499622),(1770,4095668132804037279793),(1771,126456052047991),(1772,636378258290560457245764239558),(1773,141304358969440),(1774,1148549312122929356),(1775,14362337399),(1776,4787228079226556281432398798012556),(1778,9408695264887715373203),(1780,71032841529075849917472932),(1781,842268798367260816),(1782,619027450555939875048616337552),(1783,66498484090639526938181777),(1784,64986662688296940915032211),(1785,65427452108860),(1786,11611185298),(1787,8523238035801391882390),(1788,314473646569893875051563532364),(1789,436900847075991583),(1792,779211806514233485),(1793,69825498456093),(1796,69826908110910),(1797,64683619504590394753556541),(1800,292766964148150304),(1802,2804197858471418601501),(1803,5071211536932491250450796930990230),(1804,292768064666443817),(1805,472949921383446610264605212812),(1806,963864884029169725),(1808,29015916919841163728584713),(1811,38387748641266718827094077),(1812,2576168112700238546999183409381400),(1814,4686004472810408943681),(1816,125905155539076),(1819,16322195845417702990692356),(1820,797232803167412382),(1821,35667149065323534627414051),(1822,4649079464413601824814),(1823,91820295078020),(1824,68914970369034813691985956),(1826,292758717542432797),(1827,73752924578172769622335636),(1828,8338730053320861573163),(1829,468430992873725993),(1830,604183655912936424538922713220),(1831,9003002018649833898067),(1832,36875816436837758911365136),(1833,604183655912936430039031128212),(1834,819749694543994934),(1835,69217718454382918730506301),(1836,9003042535650968633490),(1838,1031427680707444882),(1839,837769594772398143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478386,get4 s2478386 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478386 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e82049c3830125 0xb4436980271b5e 0xa7c1cf810b132a 0x346d4805b0942) (w 0x1cbc27684ef10d2 0x36041e180d10e6e 0x24c43dd8e528217 0x169c4ae8e5d069e)) (q (w 0x34456f85cb01f2 0x262207cc74509d6 0x1e5c1a78399004e 0xf9c48a81230666) (w 0x12841d180f9079e 0x165c2e185bb15de 0x13ac3a2851f0a42 0x24d406888d31202))) (q (q (w 0x397401389fe81f3 0x31641a783990216 0x1d141e083330a3e 0x165c48a8b530a3a) (w 0x35ec71483cf07ce 0x1dfc07c892b0ba6 0x274086814701a2 0xdc40498901017e)) (q (w 0x42e504893081f3 0x2a9c1cf82011859 0x2454475833317b2 0x16242c383a3076a) (w 0x12ec2e38ce715a6 0x35c275851f0a42 0x1602091c8b90e8a 0x12a42d3c9e309ca)))) (q (q (q (w 0xfbc35981bf0292 0x2cf46ae86050c06 0x174c5778b271af6 0x1dfc2d681231256) (w 0x2fc04e80f91172 0x24e04983711202 0x2763468461179d 0x49a049c3830125)) (q (w 0x2fe1ee868b073a 0x174164867d0b89 0x259207cc17302ee 0xebc20f40938126) (w 0x20430441238382 0x24b2093c1c90842 0x6fe210860905ca 0x2c4a3ddc5d71bf5))) (q (q (w 0xec440d48698d1e 0xdfc049481b8efe 0x23be42c84648127 0x2bd2496c3110845) (w 0x166456148ef91de 0x166452e4931889a 0x24c4bd4599889a 0x33142028c928127)) (q (w 0x1e5c49b493598c2 0x324a49bc72f0f32 0x193a191cc610646 0x1eda4aec4ab0962) (w 0x1ed23c4c7890b9e 0x18cc32a41bf837e 0x1384271812c92d7 0x274e42984409313))))) (q (q (q (q (w 0x46a4f6c02d0239 0x331420249f3999a 0xf43f98870880b 0x1ec5ee847909a2) (w 0xf62858609023a 0x36fa3f9c2eb0cd1 0x27ee0f38b8f10e2 0x2d6a4ffc6b310c5)) (q (w 0x1a4c5894a23861a 0x29361998398946f 0x142a52dc6cf0549 0x2e0a53cc11d002a) (w 0x22c44668a8f8252 0x2a5640e8bea9527 0xa14176868b16f1 0x267c1ad4ac384fa))) (q (q (w 0x6fe3dd81be95cf 0x21a436d84ff13f5 0x2e0c55188a70d22 0x49c3dd81290d66) (w 0xec419988990f6a 0x2cac44a889d0746 0x169470181890dda 0x62645688970efe)) (q (w 0x1acc5c784a90c11 0xc2c18981c71656 0x16943db87b518da 0x16940df47bb8efe) (w 0x71c3dd8aeb8efe 0x2c3e1d889a695db 0x626049818915da 0x1b54142807b13f5)))) (q (q (q (w 0x2a8c453869110d2 0x182409484a91706 0x106420b88951132 0x2cac19883a30762) (w 0x1dfc2d286ed0bca 0x22b444b889b113a 0xf7c1f083d707ba 0x3d469f84d0915b)) (q (w 0x2ec40f3880b10e2 0x21c61ef83e107ba 0xdac3b5876d12b1 0x256472b890a92b3) (w 0x1a2c34889230666 0xa1407080af0482 0xcc6ad8b8d04fa 0x2e1430484a910e2))) (q (q (w 0x1bb459584170ca6 0x71c1eb83dd079e 0x1e82329c5a50efe 0x1b543d049598db6) (w 0x2f8c4ac89e315db 0x21ca589c5a50efe 0x4dc421839701fa 0x1c442d871d0b46)) (q (w 0xf7c1f083cf1626 0x2e0c551896f038e 0x248c46483c10252 0xf74488833107ae) (w 0x169432988fb15de 0x366c08d46539c06 0x1b6c36a807b10ca 0x21ce5f186091626)))))) (q (q (q (q (q (w 0x2a8c46e8e2d170a 0x2cac1df83311526 0x23443bf85a50bca 0xf7432988cd119e) (w 0x71c1ef83e107ae 0xe434a82848ca7 0x22b440d8652963f 0x2baa0c4c0930312)) (q (w 0x206c13688ab038e 0x22b61b7889a8ca7 0x199c38b825503f9 0x11ec23b8c9f0a06) (w 0x134408d8a9708f2 0x202c414886d01ea 0xf745d887fb0ffa 0x2e140e383df07c2))) (q (q (w 0x23e45b4896c84ab 0x95403d811d015e 0x2f8c37086b50d6e 0x9560e386090952) (w 0x397a23cc5a510e5 0x11e412a847b86de 0x389c7168b850f62 0xf7413686ed1656)) (q (w 0x1dfc0e383df07c2 0x206c1ee88ad0b4a 0x62604981890ca6 0x27b212ac0931155) (w 0x5bc16d44798176 0x194e1b9890e82df 0x4a411c8a951545 0x2c4c46388f912da)))) (q (q (q (w 0x31b419983130616 0xe8c5878e030e7e 0xea449187b70bae 0x6240e3877f134e) (w 0xe0447087ab082a 0x9543d584150312 0x194a40dc7ab082a 0x10540c4881b07ba)) (q (w 0xf0446341898f56 0x21ce1eb89229037 0x2322456c27918d9 0x9524f6c8fb151e) (w 0x20aa12ac4150f56 0x239c45a80c90252 0xe8c1d883b3069e 0xf7472f83330dda))) (q (q (w 0x22b408e4a95841a 0xccc1a780af1526 0x2c3c1d183a91246 0xdcc54a8e03134e) (w 0x71c106873f0702 0x2a5c5c28d46915b 0xf742d28e2d171a 0x2bc54ac3e107be)) (q (w 0x2bae20a826d17be 0x22d4094881d1055 0xd3c549836f11ce 0x11ec4684b138666) (w 0xf741eb8aeb1626 0x327c10888c288f7 0x3d470b88091482 0x21c40388d5b01c2))))) (q (q (q (q (w 0x2cc71686090952 0x71c2d28b27152a 0x9b41f083dd079e 0xf5c13683851246) (w 0x1d0c38e871b0e46 0xe8c1d883b308f6 0x83412a88ad0dda 0x10543d580930312)) (q (w 0x6261b788e08127 0x24c1ee847b921e 0x2c3c3dd81be8127 0x1dfc12a81c70126) (w 0x2552049c9650b4a 0x6fe07080eb1be2 0x17439784f51305 0x4dc6e28d13015a))) (q (q (w 0x13d61158a3884ab 0x1ed23ddca2b148d 0x1ff2404c2cf1776 0x12f401448718386) (w 0x26346fa88cc915b 0x28ae1df88f89307 0x26ea51cc5af1089 0x2a5646389bb8766)) (q (w 0x2dc2101c2030019 0x4c40564aeb8ed2 0x37d447c40fd81fa 0x2c3e2e0817c8263) (w 0x392c4b64b138942 0x6145884b419af2 0x2b3a588cc43083e 0x2d6645a881d1056)))) (q (q (q (w 0x2d762dc85c10aa9 0x15c0cc87990aa9 0x344c0bb8b7180ba 0x8dc006813716ba) (w 0x8842598b75959e 0x34dc57289f68967 0x6c40f3887f1322 0x17ec621841f1866)) (q (w 0x26461ee877f0126 0x884572cb8316e9 0xea447c89230666 0x231c4c883a30762) (w 0xdcc455890f0bca 0x25cc04983830e7e 0x2d740bb422191c2 0x33ec5ba4991826e))) (q (q (w 0xccc46188f50252 0x23345498ace96eb 0x2b7c2bf886296f3 0x1dfc62b838b0f6a) (w 0xe0c455457f864e 0x2b960948ae4973f 0x248a5d6c3330782 0x1b5447c8bad0afe)) (q (w 0x25b45298af30db6 0x1794463873f0126 0x2eb4491457f87ba 0x8e430088f89763) (w 0x15fc52986d31732 0x197c1b9890f07ba 0x2eee5d688c68aff 0xea41d988f91246))))))) (q (q (q (q (q (q (w 0x1cfc2bf8bbf8762 0x88611088e10126 0x5ca2bfc1b1181d 0x12cc47b4bcf8726) (w 0x1552259c333118a 0x345ae8d1300ba 0x4a45ac82370696 0x2f6e45a83c111ce)) (q (w 0x6625eec237159d 0x16e40bb8bed83c6 0x2f6c1a587990276 0xf2c199812916b2) (w 0x153c4f54bdb91ce 0xe0411040f181e2 0x21c60d888708443 0x22aa5f8c56516e5))) (q (q (w 0x2fc4874bfd86e2 0x2ff411088e112f2 0x1b6c2cf8c44817f 0x1e8c5778c3319ae) (w 0x16bc4ac4c0f8efe 0x309e4c78b1292b3 0x28cc58e8d511492 0x19145614c2b8e3a)) (q (w 0x2f1c3d08503022a 0x70c4f1859f09c2 0x4564ac84210362 0x9bc2cf8c410cd5) (w 0x188c52c8b270d0a 0xb6a137c77f12b2 0x1b4c1a68b4f1c02 0x454182831304de)))) (q (q (q (w 0xf3c3da87b70de2 0x1c743908b831856 0xea44918bad0252 0x30d44638cff181e) (w 0x2d0447c83310bca 0x1dfc470897912da 0x197c6bc82210126 0x1c6c39083a4822b)) (q (w 0x25045d6895b0a9a 0x34c449188c7073a 0x9341ee82cf0bca 0x25b45a0890f11f2) (w 0x2fc08a88e112f2 0x197c11080931af2 0x9be11c8b78822b 0x167c64586010dc1))) (q (q (w 0x1e8c6198aef0962 0x2ec447c4ac38efe 0x21ca5a0c3b10752 0x1acc47c87b5175a) (w 0x2d043d18ac30db2 0x23843a185e5118e 0x2fc31f80930efe 0xf7421940bf822a)) (q (w 0x77c0628c3e822b 0x1282062c129019e 0x21ce11b805b14de 0x2d743d0800d0da6) (w 0x29be2cb85b90b82 0xea44918129018a 0x30d408a87b71622 0x26ec67c88c711f2))))) (q (q (q (q (w 0x1dfc04985fb12da 0x2c443db40c59156 0x1dfc04985fb1376 0x45645588e1022a) (w 0x452561cb41118d 0x24c0628743177e 0x16c61340c591c2 0x31645198115801a)) (q (w 0x354458d8b830e3a 0x243c1998129175a 0xf3c1eb83dd1246 0x310c2cf88629623) (w 0x1dfc4ac8cd715de 0x2ec60948d2c969f 0x31ba537c12914dd 0x18943ff86490a02))) (q (q (w 0x25643d0859f102a 0x1bdc2ed8d56978f 0xc4c5e386d510c6 0x2ec40d584210616) (w 0x248c0948b8314de 0x1ed43db8b4f0752 0x256447c8c351622 0x24c597896d19f2)) (q (w 0x25e42f288c70efe 0x2eb447c45db8442 0x322c49186d91623 0x27fc3da4b4f87ae) (w 0x294c2d7859f169e 0x2d046198aef1886 0x179446385db0e86 0x24c3bf88e1018a)))) (q (q (q (w 0x170454140bf817e 0xa6414f8114818b 0x4a46a8839918b2 0x176e38e8dec822b) (w 0xf744ffc36f121d 0x24625a7c0bf1507 0x1774172840500fa 0x2b7c3da841d083e)) (q (w 0x2bbc2cf85af0efe 0x2f1e1bf80be975b 0x2eb420e82e516a1 0x1dfc3da80930bf6) (w 0x21145e48bca96a3 0x1e84323859f0a02 0xa644c74bad92b2 0x2ab2607c2d31793))) (q (q (w 0x188c3238bad0a02 0x1dfc3d086f10d06 0x13145e482d0955b 0x2ab440a86b10dce) (w 0x303c36987a10b3e 0xdbc210890f060a 0x2e0c5d889590356 0x8b40948a6f12da)) (q (w 0x2d0447c89230e86 0x2d441d183b10752 0x17944638adf0f6a 0x17ec5a78bc71156) (w 0x1dfc05f826d0126 0xd7a049c22112f2 0x6f421140bf9822 0x14263898508837b)))))) (q (q (q (q (q (w 0x8a17cc2f91aed 0xcd46be4023897e 0x17963b18dd2897f 0x371a2a0c7630a81) (w 0xce46fb4a6f8ece 0x13d63a184f4955b 0x36d253fc63514fd 0x1d042874b418ece)) (q (w 0x15561e185548a1f 0x2aca3f7c3bf0fdd 0xce451f4ab38eae 0x3f619e80fc947f) (w 0x210a19ec3c316b9 0x1a1c4a848438682 0x1eb638287ac8d0f 0xa4a8c3c31321))) (q (q (w 0x4a4697400384da 0x2c0e1e18b029323 0x1662102c33b0409 0xce4520433b8e82) (w 0x2763ab809c8673 0xe720dfc341037d 0xf0c08a439d8ea6 0x16666eb8d7e822b)) (q (w 0x101249ac3b11269 0x1d0453f44058762 0x1a1e3ac86869483 0x22d2447c68f111d) (w 0x1d644b84a7f97b6 0x1016184840492e3 0xd7a5a7c29b033d 0x61e0c581871496)))) (q (q (q (w 0x24220c5c1010fc9 0x8b456747e594fe 0x2d4647d89ed1497 0x24a5aec6db0c8d) (w 0x12c440b40938e92 0x2eb62b989e2902f 0xec444e8b691131 0x16ec2aa4bb18752)) (q (w 0x9545edc5c3178f 0x1b44180826a84ab 0x25e2180c2a3174a 0x36c0064c0f973e) (w 0x36f428d40cb8196 0x309e39787970f32 0x6f206ac0d50a39 0x115c06a41bd8626))) (q (q (w 0x30ae110894e81ab 0x30fe61587550ca5 0x287a620c3b11429 0x10ec23f4c4587ba) (w 0x15cc272852c98c3 0x31be2778c2c98cb 0x1cf42a487611a65 0xf7407589f698e7)) (q (w 0x31de4ef88c698eb 0x243c664c3dd083d 0x5f2674c1b919c3 0x180428e8c350046) (w 0xf7406e85bf0356 0x156c48788c719c2 0x33d44b24ce999d2 0x13942974cfb921e))))) (q (q (q (q (w 0x33a66748cfa9a17 0x33a267dc9a712c9 0x33a66078c3f06e6 0x345e46d8cf5119d) (w 0x26da674cce91315 0x13bc7054d239ca6 0x22fc0948cd913be 0x277a696c33311e2)) (q (w 0x22ec0948cd918de 0x2b0a637c33311da 0x382a561c3b30e7a 0x4a466c80dd04aa) (w 0xe8c20a88f1117e 0x31144604d2f8666 0x9540064d31916a 0x10545188129046e))) (q (q (w 0xe8c19989b701ba 0x1dfc622890e84ab 0x2b0c6978d3104aa 0xecc1d8877f021a) (w 0x152439e8c7684ab 0x945c44ac389d6 0x2d24070811a988b 0xf743bf87b70b96)) (q (w 0x22ec5d480390eaa 0x22ee2a484eb116a 0x2b0c45d80dd1a45 0x13ac2a4873d0666) (w 0x30fc607837304aa 0xea449183b30746 0x68c5a6425599d2 0x22442ad81091b8a)))) (q (q (q (w 0x260c27781371ca6 0xe044588a9316f2 0xe8c39e841506e6 0x22ee08683b30762) (w 0xe045498e5316f1 0x13ac1d983b10e7a 0x248c12a88bb0a92 0x30fc6078ce90752)) (q (w 0x22ee011851c84ab 0x243a561cddf1855 0x24225a6c2210eaa 0x1d841d24ce99be6) (w 0xf7465a895b09d6 0x25044b9890f049a 0x9bc4664cb58ab6 0x32d665a88e084df))) (q (q (w 0x144c28c8c270e71 0xccc11c8b690cb2 0x23e41ee8e188a33 0x1a5c3188519121e) (w 0x238439d855b0ebe 0x13ac63b4cb5996a 0x156c39d8d1b1a5a 0x13ac23581fe9a47)) (q (w 0x146445989df1582 0x1cec3af86970c62 0x348c13745198ab6 0x29fc63785190966) (w 0xecc1d1855b0e76 0x303c1b98cb50762 0x243a137cc3f04aa 0x2022259c973127e)))))))) (q (q (q (q (q (q (q (w 0x1a5c318890f0eaa 0xf5c3bf84b30ebe 0x9bc491837311c2 0x295a137c38104aa) (w 0x13ac3b08c5d195e 0x18a433344b38ab6 0x133c65e45198d66 0x2b843038ce30996)) (q (w 0x20262e984610d1a 0x1ce453fc7991b79 0x143c32c8c5d8d86 0x18c433a81ff1732) (w 0x2024486875f0d2e 0x241c4848333038e 0xf841ef88cf1206 0x257c235873b07ba))) (q (q (w 0x258a637c5490f56 0x24ec4aa89091a36 0x287c2a4895a92c7 0x31bc2a4877f12c6) (w 0xcfc62e4caf86e6 0x2c9432a86590a1e 0x1a5c318867503fe 0x1662287c73b0ebe)) (q (w 0xdcc2878c6f195e 0x258a287c54908d6 0x31761d483d7134e 0x2e622b5c56b069d) (w 0x18c433a81ff1746 0x345c62e875f0d2e 0x143c49183a906e6 0x303c3d5854908d6)))) (q (q (q (w 0x143e1378c3f04aa 0x242448681c71011 0xf7c4678903120e 0x1eac4af83dd07c2) (w 0x1dfc50f895a87c3 0x319c1f0859912c6 0xf861b987ab082a 0x36f4290834b0cb1)) (q (w 0xccc39c87970f32 0x329423686970c62 0xdcc1f084eb0ec2 0xf8639d810d0f56) (w 0x105468b8c6718b9 0x11b22ccc3a90f56 0xdcc2cc8ca518ce 0x105428783e11246))) (q (q (w 0x954607810d0f56 0x9561c0826f187e 0x170402e8d131be9 0x354438e84a1159e) (w 0x26da08ac3c3022a 0x27b408a426f8782 0x23ea08ac8fb1192 0x25e21f0c115163a)) (q (w 0x2f3c5aa425584aa 0x1e5c5a3450f80ae 0x1b7c36c886a8b33 0x24361988d629013) (w 0x9ba4afc59b1011 0x15cc6ea426f8666 0x258e5298aef0962 0xe7a50fc7770a3d))))) (q (q (q (q (w 0x1a7c3bd4ba38d92 0x4dc4c6469f8ebe 0x2f3e06e826f02ee 0x22f262ec0391445) (w 0xefc45948bd969a 0x33e44b64b4d8782 0x31be1df88f918cf 0xf5c1c0860111c1)) (q (w 0x30d2657cc6f1246 0x31bc4918caf153e 0xd245e94a9f981e 0x2a7c1a386a10aca) (w 0x33a254fcc3f04aa 0xe92110c2210eaa 0x1f5c07b4bd387ba 0x2a7e54f896498df))) (q (q (w 0x2a7c1b98cf5121d 0x243a54fc3a3181e 0x31d64ad897318ea 0x303a657c3271569) (w 0x31d61b988e118ea 0x30b265ac3dd1535 0x231c2778ac1097e 0x180447c8cb518ee)) (q (w 0x1cfc54f890f07ba 0x238460782550abe 0x3112560c3731586 0x2efa65ac7330c72) (w 0x2aa2560cac10e7e 0x2b0c5608c750fae 0x1f5e12a87ab082a 0x13bc70b8a3f020d)))) (q (q (q (w 0x33dc3034ac18e5e 0x89c47c4ac39b3e 0x243a63ac00d177f 0x2384275897317a6) (w 0x30fc2a9876106e6 0x12ca5e9c2550fae 0x2f4c34e846906e6 0x1f5c607810d187e)) (q (w 0x2412259c73f04aa 0xdcc110894919ea 0x30aa110cc0f0966 0x24163d5837315ae) (w 0x27440d285831b89 0x11a450c853918f6 0xbe40d183988b07 0x13cc33d8535020a))) (q (q (w 0x22f42c187330e5e 0xccc482869d08d2 0x8841d483b31246 0x1d8454f8c0f021a) (w 0x1f5c2a984b306e6 0x88620a87ab04aa 0x14d66078ba919c1 0x88406e89ad1985)) (q (w 0x12cc1b985350fae 0x22d469c88c48a6b 0x155400645839186 0x1a7647385558252) (w 0x1a741d2855511ed 0x35c466185bb1a92 0x1d842c180dd1ae6 0x117c275873f0aa6)))))) (q (q (q (q (q (w 0x4343d58ca508d2 0x330a1d2c255181e 0x23346b98983178e 0xe944588b791526) (w 0xea41d883b31246 0xdcc1108c6f0a6a 0x1f5c3d584150e7e 0x1282110c4b304aa)) (q (w 0xe9628d8255888e 0x882259c63518d5 0xcc41f042218702 0x8844bc43e19192) (w 0x1cbc3cc83a48443 0x155611683848a6b 0x37e2049c0930441 0x2fb22c1c8451796))) (q (q (w 0x167c61b469d826e 0x2264547889c8ec3 0xecc1d883a9112a 0x4a447347d79762) (w 0x230e164834e917b 0x2542421c0c91085 0xccc0648d1316e2 0x23de3cb8d20918b)) (q (w 0x28d41cb871d1185 0x328c32348c38666 0x1d863b089db0c96 0x82a482c7971745) (w 0x174250425984b2 0x23346a88b1d02fa 0x278a4a4c8b1119e 0x37ac45a49518b5e)))) (q (q (q (w 0xdbc46189ad8532 0x230e11682db05a6 0x278a54fc4050845 0x1c6254fca9f0386) (w 0x2b5e370879d13b6 0xa645b8cdeb118d 0x1df41cd839911f2 0x1c427e8ad70f46)) (q (w 0x1b8432281fc95af 0x2bdc3d287a90e1a 0xa4c1ac832915ae 0x211c41b87eb07ea) (w 0xe1c1e7884510d6 0x239a1fac0bb0166 0xd54461883786de 0x1b4c35a84fd0e32))) (q (q (w 0xf3c3c087a30f4a 0xfd227ec0af169a 0x13f45a683330b5e 0x12b41fa48c380e2) (w 0xccc4618af70f52 0x2a6403884fd169a 0x108c18280790236 0x26b41cc43f58126)) (q (w 0x2b3c38e836f0736 0xfd43a78837045a 0x2bc5a68333079e 0x216c1c243f580e2) (w 0x22c447288cd0f2a 0x13f4189842289fb 0x1054086807107ea 0xe121fac7710126))))) (q (q (q (q (w 0xd4448c88c384da 0x1054086842314c6 0xfd43b883870126 0x2a8c1b7890a87eb) (w 0x335c42248e78666 0xc5441d88f911ce 0x20da4d6c26d169a 0x26b241bcb4d11ce)) (q (w 0x2bda473c0af1532 0x239c4d6c5af087a 0x252241bc0af106e 0x22c427e88db03c6) (w 0x25b227ecb4d0666 0x239e19988f91546 0x13f413c827b1296 0x2d3420a85970a02))) (q (q (w 0x361213dc771015e 0x239c18a864504e6 0xe6441e87e3050e 0x1df43c0849910ca) (w 0x2bdc3d28a450f52 0x2bc5a6833304f6 0x239a13dc8371532 0x13f62d78af7087a)) (q (w 0x108c08d8cab04f6 0x2bc5a68093021a 0x6340c880bb0166 0xf3c1fa806307b6) (w 0x23ec2ed88c880c7 0x2d34199838116a2 0x37944c18b7884f7 0x238c45888e50e7e)))) (q (q (q (w 0x1cfc1c243f5969a 0x1e0425687e68bb7 0x2a643d287a915ee 0x9ec61983f48efb) (w 0x24c1e7806300e2 0xb3425e84a0906f 0x34402829f007e 0xd340948d510732)) (q (w 0x232438e831d1bca 0x2d4413d897d11f6 0x9ee5a683330702 0x239c166ccd713c5) (w 0x238e54c80af1163 0x238a472c78113c5 0x2d3427e8837169a 0xdcc3f24837815e))) (q (q (w 0xf8448847e58e7e 0x32ac1f0c7e512ce 0x18c41b83db0322 0x1e448c4063879e) (w 0x1f960318423023a 0x105408683510709 0x298c3f2826d0ee2 0xe1c04987e517de)) (q (w 0x1f96031836300c6 0x9ee13d838113d9 0x13f654c84fd1161 0x18b43d186b703f9) (w 0x16bc59f462d8f02 0x9e455c862d13c6 0xd5454c811d08f2 0xf3c13d83f506b2))))))) (q (q (q (q (q (q (w 0xfd45f78423022e 0x18c04983cf04f6 0x1e544bd462d8fca 0x2fbc3168a62906f) (w 0x9ec1fa8063070e 0xfd604983cf0fca 0x25ea316c7d11459 0x1b6c3d448b19bb6)) (q (w 0x335c4d689e291c7 0x2eec4b248e79532 0x2d345ba89609293 0x2d6409488b49297) (w 0x2b5e39f8373135b 0xfd41ed8a0f07c1 0x18e1e780630fca 0x18c1fac2e30845))) (q (q (w 0x26ec3878cf080c7 0x23c46b78a2c8fcb 0x1f9403149bb91e6 0x1f96188895080c7) (w 0x2bdc3d484ad0809 0xf6c54c8cc50fca 0x108c031830d08f6 0x376c516406387ea)) (q (w 0x1c1c0fc836087eb 0x11ee36f87a883f3 0x1c1e4b383731211 0x1f96489837312f9) (w 0x21ec42285af0ef9 0x241a3bec5e110ee 0x25e21fac91107ea 0x1f941fa891386e6)))) (q (q (q (w 0x16bc23d43f58e0e 0x27864f085e092a3 0x283e04983db109a 0x2a646628a390f51) (w 0x28e454c88089473 0x6c443881e71473 0x2d6603183d90386 0xb0415e8019009d)) (q (w 0x79c51c87fc8033 0x2ba41048738809f 0x31643e3839909ee 0xfd215ec7951aa2) (w 0x1e543f243f5879e 0xaf445a43f587ea 0x33ac39f83731ada 0xccc27c87e512f2))) (q (q (w 0xfd429383cf0556 0x22d41b988c887eb 0x24c5ac83f50782 0xfd603181c70372) (w 0x456199811512cd 0x316427bc5ab0019 0xccc31688c11852 0x2dda3f2c73f1646)) (q (w 0x344b3c5c100ba 0x354462c8a398942 0x1f9445f895516eb 0x26ec591829f022a) (w 0x1f961998b4d0732 0x232c591829f16e9 0xe643f2896911fa 0x2faa3f2cb4d0666))))) (q (q (q (q (w 0x1744c88179014a 0x232c25081290b82 0x1e5c3cc896911fa 0xaf20bccb4d0f2a) (w 0x23ec6b78ceb0e7e 0x2d3419988b311e6 0x45439f8948857b 0x1f9429382bd053e)) (q (w 0xccc5a6839909f2 0x71c1fa8179079e 0x24c03181ab0372 0x3406c8aa291f7) (w 0x2c8c62c873f1296 0x23f4465897d11ce 0x6c419983d911f6 0xfd40bc8b4d0386))) (q (q (w 0x18c0d581b9038e 0xfd41f08093079e 0x18c0e381b9079e 0x372c3a189b887c3) (w 0xe424143f58d02 0x134c4a088e10862 0x6436989ff098e 0x2114435886f0ff2)) (q (w 0x15341fa8a99198a 0x170402c84d70c2e 0x824250806f0946 0x1b3457480090402) (w 0x13e42f487cf05fa 0x35441cc82870556 0x1d94199839b0266 0x345788d4c8033)))) (q (q (q (w 0x259202cc2a51852 0x5f21fac3cf0032 0x1f1c06c80530c16 0x2ba4006806f166a) (w 0x298c10282dd098f 0x241c4aa819d0ece 0x43462c813307ea 0xe641cd82ab070e)) (q (w 0x24c4638333079e 0x70c0d881b90356 0xf84031841b038e 0x8f41a743e196b2) (w 0x25ea1fac74301b2 0x6e440d809307c2 0x81426343e180c6 0xaac0d5890f0ece))) (q (q (w 0x434293819d0732 0xccc1cd813318b2 0x1d9c1028058898f 0x4cc263890900de) (w 0xaac0d584f918b2 0xccc1cd819d0732 0x6e4463810d0a4e 0x206c049897b038e)) (q (w 0x25445078a6305ba 0x24c1f08a99198a 0x6c40dc8387079e 0x20dc03181c70386) (w 0x30a427e40598126 0xe6414f8b231472 0x5e45a68c591aa2 0x6c447c88c70666)))))) (q (q (q (q (q (w 0x6ac0dc81c70386 0x18c1e783d90126 0x20ac06243e180b2 0x2c3a062c9090942) (w 0x131e00684a101b2 0xa7c062885b00ae 0x354462c8b230732 0x13f60bc8333169a)) (q (w 0x2c244a6808d1009 0x34046c17d046e 0x216c02b84fd1852 0x23e4591829f018a) (w 0x2d341cc8d5118b2 0x13e4463833302f2 0x6ac0dc81c70126 0xf3c031805907c2))) (q (q (w 0x47401788ec80b3 0x185c3f18c9f0a9a 0x1c426b87e90ffa 0x12840f885c100de) (w 0x1f3c17e86cd15d2 0x28c447887650bd2 0xf861d18a3880c7 0x8dc4a6803f0709)) (q (w 0xf84614800d00de 0x18c591829f0532 0x10543f287710142 0xec41d9809309f2) (w 0x4341a8812b0732 0xe6c0998c591aa2 0xe12031c3330746 0x1f3c38d834f131a)))) (q (q (q (w 0x1dc41d1841515d2 0x1f8c03887e887c3 0xf840f882a100c2 0x28408b80af0176) (w 0x43415e8bf90b96 0xec41d9809309f2 0xccc1cd812b0732 0x149c1d18c5906a2)) (q (w 0x172c297406181d6 0x45467587d11a7a 0x1d6c07584df0126 0xccc1e78399053e) (w 0x7e43c18718822b 0x21ec3f18c110bc2 0x7e640087e90ffa 0x2ec0fc807100dd))) (q (q (w 0x4545fc80a1022e 0x4ac1d883b30126 0x3ac26f839b0266 0x18c03082990eb6) (w 0xe6420c83d907b6 0xccc1e780590746 0x1bc02d808c822b 0xa6408a8c29001a)) (q (w 0x13e403180611646 0xf641cc83b30832 0x4cc62c8d5107b6 0xf3c02c83a30736) (w 0xbf44c740618666 0x23c43b285e90f9e 0x22b440240639462 0x7bc53082370116))))) (q (q (q (q (w 0x263c046c00d0942 0x18c591829f0532 0x31646a88399082a 0xe6c0b0815f0266) (w 0x1ba031c3330746 0x2fe42e583e10542 0x13e451882bd03c6 0x4cc62c83990766)) (q (w 0xe6c031852702be 0x4561d883330746 0x3ac08a8bc90731 0x24c1a883b100c6) (w 0xccc1e78061021a 0xa6404680590746 0x3ac08a8b23053e 0x1840af816100c6))) (q (q (w 0x10546a88c590266 0xd441cc83b10126 0xf3c02c83a30736 0xecc463810d0666) (w 0x263c062406180b2 0x263c6a884c680c7 0x18c42d80570666 0x23e4591829f0532)) (q (w 0x35441cc83b10766 0x18e1d18c590666 0xe4014844b1275 0x236c5ab8bb30056) (w 0x15c551823706de 0x1d9c614800d0942 0x2c8c14f829900de 0x18c47987071212)))) (q (q (q (w 0xecc6a88c590266 0xe8c1cc839b0762 0x105c03088c70666 0xf3c02c83b30832) (w 0x12844c7896680c3 0xa646a88c59001a 0x23f44658b23053e 0x24c1cc806112d2)) (q (w 0xecc1d18333079e 0x13da030c0590762 0xa641cb815f026e 0x23f4465898f0252) (w 0x1c743ca817912d2 0xccc1e7809300c2 0x1641d883b30746 0x18e1d888f880c3))) (q (q (w 0x327c0508a790fbd 0x3160318058811b 0x2cd408ac5cb1959 0x5e6199839905fa) (w 0x2ba43e383730fb1 0x1d9c1cc85fb082a 0x2bc08b41f98666 0x176c56742bd81c2)) (q (w 0x9ec5478df507c3 0xec41d98093082a 0xe8c1a880c518b2 0x9ee08683cf00b2) (w 0xd3a20bc7d90f91 0x1c6c5f5844b8aaa 0x1dc465585cb082e 0x1054086835104f6))))))))) (q (q (q (q (q (q (q (q (w 0x1842fd84190666 0xf3c0628b2318b2 0x2b5a13dc0590746 0x2c8c62c8979185a) (w 0x135e62c800c8833 0x10543ec81150f91 0x10643b885fb09ef 0x3411b89ac8833)) (q (w 0x9ec20c871b0ece 0xf3c62c80c51646 0x18402c83b30746 0x3161d988c680c3) (w 0x24c4bd805900c2 0x18606c85aa80b3 0x166049883700b1 0x263c03785c11bdd))) (q (q (w 0x9ee15082a30942 0x279a27ec0610019 0x1d3463c45558b1e 0x176e1e8890e8b57) (w 0x164491897906e6 0x194e32989788c2f 0x248a383c09312f5 0x176e2ed87e580b2)) (q (w 0x5ba3fcccc5153d 0x239c4b68aa30472 0xdbc47083130006 0x231c20288f9186a) (w 0x2a64182833109f2 0x1e8c2cb85af0da6 0xea408682430f4a 0x5be1d484230f0a)))) (q (q (q (w 0x1e942cb80030311 0x1e141d4810d09f2 0xf540b7c16f0356 0x1642ed87e507a6) (w 0x153c44040598c2e 0x233450a88dc87a7 0xd8e0c183628bb7 0x185e0d0858f0be9)) (q (w 0xcb23f2c1ef1b55 0x1412196c20f048e 0xbf438044e189c2 0x18f439c482b8d9a) (w 0x1a9e3538b7c90b7 0x1012440c579071d 0x13a456c9511532 0x70c47c804f8612))) (q (q (w 0x16420f841d0362 0x232c59184fc9197 0x232e463833318b2 0x70c0d8804f1621) (w 0x13e02c841d083e 0x2014614899501f1 0x23cc094806100ae 0x13e402788ad145e)) (q (w 0x71c0d881ab0666 0x16420e8305083e 0x1644d3404f918e 0x13e02788ca81f3) (w 0x1e041ae82e113c5 0x6c40e185af0e22 0x107454c87a90f46 0x1644bc874f083e))))) (q (q (q (q (w 0x248c027890f0da6 0xab4419404f9a76 0x38c17081f50d6e 0xe2420e8a990f46) (w 0x300c1af835d0716 0x1e1402c89790e9e 0x13e027890f064e 0x4b44c485790a09)) (q (w 0x79c408878f0716 0x43c17081c310e2 0x300c20f841d01c6 0x1d3c02c835f06ba) (w 0x20aa35bc90f064e 0x1e3e3e487cb0ec6 0x264a402c7950732 0x1bfc4b948338b82))) (q (q (w 0xc0d5841e8dff 0x284449148339066 0x263c00185971197 0x6247dc407081a) (w 0xc344c7806f00e2 0x28fc5a18b1105fa 0x1f3c0c485fb06a2 0x5ba00cc7670bd2)) (q (w 0x644918bd1179a 0x1e5441940198312 0x5be02c84f9021a 0x6240b788fb0031) (w 0x231c27c810d12b6 0x5be1b788da8033 0x6607c801912c9 0x1e943d484ad11c9)))) (q (q (q (w 0x13e4001859715f6 0x2c4446348339532 0x624300830b1066 0x6c40d5841d021a) (w 0x239602c841f0386 0x1e5426bc40709ad 0x23cc41980610252 0x23040b788ad0616)) (q (w 0x6ac0d881c311ca 0x3e400c841f083a 0xcc402c810d12f2 0x1adc4914019809e) (w 0x13e4bc88c70782 0x62461a80590c01 0x172200cc019009e 0x102c20487c50ce2))) (q (q (w 0x295c2a785e907a6 0x13e3ca862d0fa2 0x11b20b7c98b0031 0x17263e8881f01e2) (w 0x2dfc4a0803916b5 0x25b41868c0512e6 0x32461a817a8c5b 0x27440d1810500ba)) (q (w 0x18b44fe85c111f2 0x1f143e5872f1326 0xc9c53589730ce2 0xf4c49185c9121e) (w 0x13c2a78a570bd2 0x33ac02c84f9021a 0x1f440b7826d0126 0x2592027c95b0032)))))) (q (q (q (q (q (w 0x231c02783d381f2 0x3ac4fb8972809f 0x2c44511896c8b93 0x13e407889410072) (w 0x164657892304da 0x1f4402c85c917e2 0x13c0b78019121e 0x641b988c707a6)) (q (w 0x4dc19e88c48033 0x3c643d85e0809f 0x107a0b7c40f0be9 0x122c236433d80b2) (w 0x16454d448b8a86 0x17264a980198032 0x18b6390871b15f9 0x70c20e8cd111cd))) (q (q (w 0x188c341833d0362 0x11f235bc0590e96 0x2144436846709a6 0x335c0e188650fba) (w 0x2a6457b85af083e 0x3e402c84370d1e 0x1adc4b9862d1282 0x149c2f485c912da)) (q (w 0x256c1e980190e86 0x11f63a1896c87a7 0x21dc23285e10b55 0x2a44432884510a2) (w 0x2fe2269c4df17ae 0x335c269810f0efa 0x1adc19e81b11532 0xf4c23e80f90126)))) (q (q (q (w 0x24c4bd85c90032 0x18440e800c8033 0x2a1a07cc22d0252 0x101c1c2433d838e) (w 0x27b42d18c5907a7 0xecc1d184151192 0xea449187950762 0xd3c1068a3688fb)) (q (w 0x641d1833d015e 0x8bc014433d8b4a 0x2d4423e422f807e 0xea449183b10766) (w 0x250419e896c88fb 0x4a40308b8116d2 0x231c19980190746 0xecc4c588f91292))) (q (q (w 0x252219ec0190762 0x18c00c44d38766 0x13cc47b885a80c7 0x342d1c129026e) (w 0x641d180f716fe 0x3de094809319d6 0x1dd43e187c115d5 0x345b48c590b46)) (q (w 0x4a42a987951706 0x3dc19983a300c2 0x1e5400c83a300c2 0xcf4031809319d6) (w 0x641d988c70666 0xea4491810d08fa 0x262c23e40f78032 0x18a19ec019021a))))) (q (q (q (q (w 0x2b9a269c01909a6 0x175451780bb00e2 0x213404b8c59154a 0x1644ad800d01d6) (w 0x18c03081290f2a 0x169419980190746 0x641d988c709a6 0x248c07b833d121e)) (q (w 0x11f41b980190752 0x336a07bc019021a 0x17bc29e433d8da6 0x1304373447d89e2) (w 0xb6c14f839302f6 0x28bc02b831d16aa 0x3de4a980f68727 0x25da269c5f30f9d))) (q (q (w 0x3414c81331c72 0x4a462c83990736 0x27f4242854289e3 0xe6417e87ce8b47) (w 0xec44c145c98812 0x2b94031462d84da 0x1ade19980190746 0x1dd600c8abd1461)) (q (w 0x132430380eb0bc5 0x59c0af887f012a 0xe641cf81e7145e 0x1ce41ae820905c2) (w 0xac3ba84dd0e2e 0x2edc182807901ce 0x1d3c2108a97023a 0x324006836f1caa)))) (q (q (q (w 0x16404980af01b2 0x71c07b83330746 0x5da0afc0191462 0xa92042c17b010a) (w 0x28bc042816795e2 0x4dc62c839f0812 0x57c1a782230c5a 0x6419983a309f2)) (q (w 0xe1415e820482bf 0x1dc41d18415021a 0x32406c800d01ee 0x105408683d30032) (w 0x28c40e380f70ee2 0x1f1a15ec15f0032 0x80457483d38fb2 0x2f7c1c284071686))) (q (q (w 0x1054086815f057a 0x6407b87710746 0x29441708ca882bf 0xd6c1af84210176) (w 0x3ac54b811b130a 0x1d943b38e1d1caa 0x28c40e3815f0e8e 0x3e20afc01900b2)) (q (w 0x3e619980190746 0x43407c84d70709 0x4a407b8771082a 0x641d1815f00c2) (w 0xf207cc6b70666 0x1694285811d002a 0xb8441d8314807b 0x57e3a7835b017e))))))) (q (q (q (q (q (q (w 0x1c6c3918cfd0731 0x13c06c8b92857b 0x2c4a18ac0190746 0xe8c037898f00ae) (w 0x4cc14c829f0032 0x1c8c51a83991aa2 0x18c18a80190746 0xc7428744d781f2)) (q (w 0x1024205806f131e 0x641d1831509ae 0xf8218ac063045a 0x43418ecbeb185a) (w 0xe8c0278129082a 0x292426344d78032 0x101c58e8d51131e 0x4a402784d71466))) (q (q (w 0x641d1831500c6 0xaf2027c0f90e46 0x641d18a31022a 0x1443484d080c7) (w 0x182404680bb10de 0xec42d2803d11ea 0x1c405081c70032 0xa84250806f0946)) (q (w 0x4cc03181f10546 0xe646a8839b0256 0x3e43a187230746 0x3dc02780191462) (w 0x168c2b8406384da 0x2bec2e58e1d13fa 0x13e408685a5195a 0x3dc390871b0ee2)))) (q (q (q (w 0xa421880191462 0x3406c8053007e 0x64086862d020a 0xe7c0b38dc4807f) (w 0xfc0648137015a 0xe8c27c8415021a 0xfe39087230032 0x21a41f9871706b9)) (q (w 0x2ae4002886f05c2 0x2e1405d8c9f02be 0xec42d2803d11ea 0x164210874f0032) (w 0x1c401f81f1038e 0x18c204840b145e 0x395407c874304da 0x3dc02780191462))) (q (q (w 0x1dc420a810d070a 0x1dc427b400581ee 0x8bc25e84f0807f 0x34250806f00b6) (w 0x316409481471852 0xa6451a81331aa2 0x3da031c399053e 0x641d18063007e)) (q (w 0xf201fc71b0e46 0xe4c0578c29038e 0x1d0c0a380190746 0xfc116826d0252) (w 0xf6002804f01f2 0x10540868c590639 0xfe09480190746 0x2e340e384790e11))))) (q (q (q (q (w 0x2bc6148a93157a 0x3684210406380b2 0x6fc581835b0356 0x23609488db001a) (w 0x46c05d827302bd 0x2b4070835b152e 0x1084093800d026e 0x8dc04681c70b4a)) (q (w 0x1054086806307c2 0x1c84391814700b2 0x102c48781290556 0xf407b803f0812) (w 0x1602780f9000a 0x1824437843709a1 0x35a40598c9f0ec2 0x38425081170946))) (q (q (w 0x7c410282a300e2 0x7e4466806f0d22 0xec40bc85a511ea 0x28fc5a1840701ee) (w 0xdbc0e380190746 0x106201ec0191462 0x51c20380190746 0x354401e896506a2)) (q (w 0x1c8c203871b0e86 0x13c00280190746 0x1c7c00c400581f2 0xfe209865a807b) (w 0x62002c0050079 0xf2002c005018a 0x332a002c0050f2a 0x15c03740198be2)))) (q (q (q (w 0x14383403d9356 0x13e1e08bce800b 0x25e202cc5451789 0x1e0c64b40639316) (w 0x144a7408d90ca 0x2b639485228143 0x1baa06cc38112f1 0x2440f640f78982)) (q (w 0x2b3c12e8c6a81f3 0x31aa08ac22d0e8a 0x151459d41279646 0x11b43518c7282bf) (w 0x1cf4353869f1a1a 0x2ad44ad41678a92 0x6fe1e8841e82f3 0x2da20fcc6e312d5))) (q (q (w 0x27145a742058966 0x81413780cd18d6 0xccc1df823916d2 0xc4441c89a6840b) (w 0x8be1d881c70846 0x102436586730e01 0xccc51687c50e72 0x9762f487650f2a)) (q (w 0x57c30a819701f1 0x15142f484eb13fa 0x68c181806e81f3 0x1e4451687c5133a) (w 0x277c12e80f91352 0x27f43b280590e8a 0x4342a285e909d6 0x37940064059882a)))))) (q (q (q (q (q (w 0x9bc1e082230462 0x2004078852e81f3 0x14ba078c8bf01d6 0x3ac3c184e51abe) (w 0x3c20afc8bf13c6 0x57c24a86df1a3a 0xc2463f40f1998a 0x1784297415f87b2)) (q (w 0x14ba118c70f0f06 0x1e8c40484e50ae6 0x79c43d82310f4a 0x13a118c0eb1002) (w 0xf444d7404f8b7e 0x260a12ec785064e 0x37413783c115c6 0xc9c1e88ab484e7))) (q (q (w 0x18b434e8272857b 0xccc45989b70b7e 0x25d41d883b30f2a 0x8c44ad42738746) (w 0x108c20f831107b6 0xc0e582890f02be 0x248c0af804f01e1 0x6ac2fd87ab04ba)) (q (w 0x243c0e181b10372 0x2c142fd87ab0606 0x16413988f9009f 0x296a02cc0630142) (w 0x4dc6f2839f0812 0x1ce413782230c5a 0x2592078c3331166 0x9761d8842308ba)))) (q (q (q (w 0xf3c12e80f91751 0x9ce1d88cfa81f3 0x97407c81c71239 0x28447c827307a2) (w 0x70c496405980b2 0x70e118895481f3 0x70a118c3db180d 0x8c40af80f9045e)) (q (w 0x16448741c38e9e 0x7cc02682c280b3 0x1fe4404836103ea 0x79c64c8c110fbe) (w 0x31dc00880b10ffa 0x57c07c811b022e 0x1363a2874f0462 0x277c02681b9118d))) (q (q (w 0x17a44fe80e10e8a 0x1be2026c54509d6 0x1343ec40f99aae 0x18c02c8771082a) (w 0x1d144ef404d8142 0x8c6255864680b3 0x3c2026c04d11f1 0xec41d987950e8a)) (q (w 0x13ac02683a312ea 0x70a026c0a10eca 0x2843d583b1009e 0x243c47c804d00c6) (w 0x13e21887fe809b 0x166275854500b1 0x19aa078c1831b61 0x70e3a684610d12))))) (q (q (q (q (w 0x107416f82ad1231 0x1e143d1838902fe 0x13bc276814484bb 0xdcc1b8856e84e7) (w 0xb0e1a3817c855b 0x17d42c6849f10b5 0xc0e3c9859485bf 0x1e4439c86cb0f9d)) (q (w 0x1d144f884a106ce 0xc5600687670662 0x85c326431d8606 0xe4e47c896d15e6) (w 0x163439c862111c2 0x111c18e819b0bea 0x148c2b78431089e 0xf2c0b181710a3e))) (q (q (w 0xdcc06e87670e8a 0x5c6198836f06e2 0x3218ec79118e1 0x7bc04283e18272) (w 0x264c042c4a10032 0xc742918027088e 0xdc406e836d1a0a 0x1d9c18e8171136e)) (q (w 0x34d21f9c7450662 0x1d1418e83f30ade 0xdcc1b880dd0ece 0x2f3465d43f38662) (w 0x2f443d28c910833 0x247a22ec7850752 0x24ba24ac9211412 0x42e24a845d0216)))) (q (q (q (w 0x22a222ece4111bd 0x117408588a71412 0x2d5c3258be88217 0x1ac45a189790216) (w 0x1ce404286210d9e 0x10c410687670662 0x264c013823f0556 0x3741b68523088e)) (q (w 0x26dc1b7837106e6 0x1d14198817107e6 0x3f607e800c810b 0x9c07e82df0629) (w 0x26dc06e87670e8a 0x5941f9833102e2 0x1c2a085c5c30b76 0x1d9c036840f032e))) (q (q (w 0x42c3548490832f 0x22c1b9846f010a 0xdb40cb81ef0122 0xdbc1f9833106e2) (w 0x2142b78e52810b 0xdcc1b88171136e 0x21606e83310e8a 0x3772085c975083d)) (q (w 0x65c00687cf1b52 0x1cbc3b3840f0336 0x9a20b8c4ed09de 0x65e3b383650de6) (w 0xeac134c6dd132d 0xb7e4758915125e 0xdb411b810b8216 0xc5620383cf0356)))))))) (q (q (q (q (q (q (w 0xf3c0d5836d0215 0x27c400643f3880e 0xcc43a28ad502ca 0xd9c1b8837301ba) (w 0x5961f984bf062a 0x5921f9c3a9083d 0x8fa0b2c40d131e 0x5140058a071bc2)) (q (w 0x12742e184bd02f6 0x594011845b0936 0xd1c1b780dd062a 0x596207840d080e) (w 0x24ba18ac7851881 0x1176475891504d2 0x1f12248c9cd14b9 0x151c2af85f50fb2))) (q (q (w 0x1b2c2df852106da 0x1d9c19887910e72 0x148c2e185bb0942 0x12ce06e874509de) (w 0xab2263c77101b1 0xe444e44d78b7e 0x6241d48285122e 0xcc44db820d083a)) (q (w 0xdb44998407079e 0x8fc16b83051af2 0x5ac0b689b706de 0x135c07d810113e2) (w 0x1b1436784b308da 0x12843c8831d0e72 0x148c29085bb0b86 0x1d14003800b09de)))) (q (q (q (w 0x103c3b3833101ba 0x36ac0b283d281f7 0x1ce436586cf1686 0xdb425080210f22) (w 0x170c2dd85bf0ece 0x37419889b706e6 0x264c5ca416d8e8a 0x1c034816c87a7)) (q (w 0x37427585210a8e 0xcc44db80270e8a 0x1f3426987e482db 0x1b2c3678b4302da) (w 0x1d9c1b684eb0e72 0x3743a283710b7e 0xcc44db8021000e 0x170c2dd84a10f22))) (q (q (w 0x386c0d087ce82db 0x1b3c0b98b43028a 0x1d1439c80850d96 0x16fc3b3833101ba) (w 0xdaa259c7910b76 0x5cc53b81a1032e 0x1b42078a3f02e2 0x105a0b8c7910ece)) (q (w 0x6ac08541978b7e 0x65c1e784071b56 0x12cc28681710bea 0x1284010816d0f22) (w 0x1d9c1b68007046e 0xdcc2e185bb0b7e 0xcc406e836f136e 0x1f6436587c482e3))))) (q (q (q (q (w 0x16fc1b684ef0e72 0x170c2dd84a106e6 0x12ce3b387450662 0x225a0b8c1710019) (w 0x71c44e889910ea 0x12fc16f810b12ca 0xdc41b784b302e2 0x17d40cb8407079e)) (q (w 0x1d9c1b985bb0b7e 0x13bc72e410b86da 0x1d9c250810b168e 0x16ec06e83310b86) (w 0x5c62e189928217 0x27c41b580211c7d 0x66c0d081a502e6 0x5c4085840f032e))) (q (q (w 0x3741b9876706da 0x32085c331136e 0x5c42508b4702da 0x42c27583d30b76) (w 0xcc43b385c3136e 0xea424a416d8e8a 0x10c44bc8933083a 0x1f643e383cf01f6)) (q (w 0x1b2c36782d7060a 0x1ce411f816b0d8a 0x1e4418e8b4713e2 0x1c0c584a10202) (w 0x42c27583d302da 0xdcc4db836f041a 0xdb419880dd0e8a 0x170c2dd85bf0ece)))) (q (q (q (w 0x1ea43c28cbe81f7 0xf041e5810b8f4a 0x5ae2cb80fb0746 0xcc40b58dcd0941) (w 0x5ae2e185bb0ece 0x1f643e3816f0f89 0x5b63b388930d86 0x244c3b883470216)) (q (w 0x1cbc27585110942 0xf041e5816b0e66 0x16ec2e180fb0746 0x3ee1b685970b7e) (w 0x1d344ab8c4111e1 0x2ce4452416b8e0a 0x14ba0b7c95511e2 0xbac1b580e1175a))) (q (q (w 0x9fc1e781830482 0xa1420e807712ba 0x1a441868e11042e 0x62e5e689e282e3) (w 0x23a45e88c330831 0x25820cbc89911e6 0x5c40cdc8a71672 0x176a0b7c16f032e)) (q (w 0x23d20b8c8d10f0a 0x5bc207ccd7198a 0x11740b581710216 0x9bc66c83a302d7) (w 0xcc406e8745069e 0x5be1b8836f06da 0xdc41b7833102d5 0x23ac1d5891482d7)))))) (q (q (q (w 0x5ae0b5841992ea 0x28fc10085f519f9 0xcc40b584070732 0x13f224ac3470ece) (w 0x5bc1a38495097e 0x137439784ef09da 0x1d9c1b683310e8a 0x1b2c3e687ce82df)) (q (w 0xf843b385f50942 0x264c3b383310e72 0x3f40bb817d00ae 0x1d1425f83cb010a) (w 0x5c2042c0fb01ba 0x8fc1a783a30726 0x1c4c218836f0662 0x113c223808502d6))) (w 0x148c1b9851f0ade 0x5bc07d80dd0e8a 0x5ae1b6876706e2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66498742336049359281397801),(2,5704785945),(9,468400752277372933),(12,77078245363381793302241437),(15,4501537034272000925731),(17,125357748953229),(18,9003002018649834406021),(30,4787228079226556281432398797979805),(31,73752924623211514339631268),(33,905319193217540233),(34,756693258285949060),(38,77075736389987489166983193),(39,887268507401388133),(44,123709488275613),(48,9002857882568352833669),(49,983080),(51,222654191878160),(66,347125901801026756772856621628365152166020),(70,1783483733065171004),(73,8523522113),(78,3800452665382795550758),(80,14227611673),(86,9113790571682171748500),(95,14499672300780288917508),(98,10469515325),(99,959369535638675603),(101,117108861280405),(106,8449599696438547390597),(108,1384568),(120,34636696854536),(123,130307833176236),(124,4649079464410648657936),(125,1148539415310033053),(126,63475357767769570713698436),(133,1026922981165334588),(138,1040448624461717673),(145,436884902143959069),(147,75565722894677019532304533),(148,102815948365981),(151,10404391531424638001170),(152,11074158636),(159,986391133604241540),(170,382851052397142045),(171,436900844995321877),(173,436884899929210900),(175,35737819275309),(178,5172579013971769543908535668318365),(179,633900563679445029897114943614),(181,42373767309695649020016001382530392185),(182,190836492498618288455208734617707833480331023105843364),(183,5172579017296832155777415939072121),(184,8412553061711521218600),(188,963804408809144345),(191,4501298320950218342431),(192,53332488216599),(195,4686004453566807531547),(196,1499176),(197,2150158270166137353043843026763792),(203,37222156836061240258450236480451608617),(204,75564800543957035869487248),(205,564568363368292418696379736105),(206,117658147291287),(207,619035913036677177452637946002),(222,292766963879616529),(223,292766965087789088),(225,4464575990481239482406),(229,19344510362924130330935312),(231,184661330094096389),(232,274854729019146898384798203934),(235,106114550341785),(243,224853215133712),(252,9003069581441411424420),(255,609136625549358428175966994597),(257,124805643911300),(258,75567051312474447486083245),(270,292766965087789104),(272,8523808833),(279,3578961114515022086169),(280,3984965149814424313933),(282,8560320698775009304709),(285,8707894651364685750405),(289,5704736797),(298,1053962173867958469),(300,68310876637340193592213667),(302,19647332235251280664395792),(303,1040457421293019305),(307,4501284809600976396314),(308,55529364217901),(311,117110539059357),(313,959382731590189211),(317,4564081959505167645564283223515284),(324,2213875031462885302313),(325,4501537032622934736915),(326,1765472083938951214),(327,481942341511651369),(334,71032730632416633300484259),(342,1008925627905540279),(350,391848905669009433),(353,8117310574342186369164),(358,30528697701509214496866320),(359,69822948237350),(367,1026926280640397376),(377,531454995149824019),(380,100067035119783),(383,7379161548077886939161),(384,41543162098846422859991187079067631779),(385,9408839397670125191322),(394,55529699762221),(396,136354744041577),(398,77078097897524392185446578),(401,262472608100382515613655293997),(406,463903200232415267),(412,619039842045590927745362346128),(413,8523427205130032324756),(414,130298302603284),(429,34088551759894),(433,34636696854548),(454,1062944626661163080),(459,855787295844155546),(462,38387859348748908544581673),(466,604185469449262325870014120137),(489,631423777976407215946939539619),(497,1783460091014864912),(500,15369789542),(501,463906499706937385),(505,35738289135648),(506,1031427680707518597),(508,106115691405456),(514,3320756242576816054302),(519,125355869167676),(521,130307497607341),(523,631424987049962923750445285566),(524,105565599924285),(537,1253430),(549,5030641754480161667739984596238484),(552,69825162862637),(556,604183958513321706073128992909),(558,8412580091006135304252),(572,382828510462550021),(573,50582702751789),(574,9408947483511224983702),(581,74357535124988017411506326),(584,1040457422299799698),(588,222658218901580),(607,117109599527069),(611,2039977),(624,50583642480660),(628,14647120165776485146642),(634,129757943210147),(639,499956736397221924),(643,9224480056518695936147),(644,445906946349367316),(652,4353922552585689817158),(654,990910679573102740),(658,3837377684775725506565),(666,621519652830324527554660737211),(669,999917878962077846),(672,1153061708111863998),(682,122606016749714),(683,136903761911961),(689,4353931535042644164655),(691,119310501748832),(693,40545997571947377502609284303633588252),(703,1783461189653897241),(705,21103969179243074555277377280701726750),(706,9076793500193768792262),(716,74357608907455764484284594),(718,572010485097168925),(723,20272877103898490028426391917888225296),(725,544987237797503046),(730,32040076413534074370097180),(740,631424986976067841270991962287),(742,32040113316027771239383056),(744,436899747496984607),(754,1148547113099509926),(763,35738288914461),(768,35738289020969),(779,123160269340827),(791,14499618279578013556770),(800,53332622581777),(801,1062975421309026477),(809,983094),(811,1062977070777794724),(814,67626139820100),(828,1071984270166769830),(830,8154447272264659714180),(834,486445391383535689),(835,495452590638030889),(863,2361403942008437063696),(880,4021867644610805334060),(884,15906668716),(886,69825498619964),(893,4501537039771236974642),(895,140203772993638),(911,12482781245),(915,990909029164671124),(944,257522056684593170054130057220),(964,572022030372397118),(967,9445881521098123100331),(982,4686026994657910317094),(988,69826371108926),(989,172883715333777958383437767484250989674524),(997,1153061708313116862),(998,140200551833744),(1003,1031407881914130456),(1005,25390246441303525124358148),(1006,213862125879372),(1007,216056316706820),(1008,27202085455049552476389380),(1009,218255339962372),(1011,220459195646028),(1012,217706389553168),(1013,224852409729028),(1014,3763523139640452431888),(1015,1062952328209211555),(1016,3252489),(1017,35667370430758769427734575),(1018,3219725),(1019,3285261),(1021,213858098855952),(1022,215507366297616),(1024,220455168622608),(1025,1031415580978757704),(1026,77380661294717442551406770),(1028,224307687669805),(1029,3252503),(1031,3350807),(1032,3219739),(1033,8744815141316982169778),(1034,4095654622005155168305),(1035,166075907675347480736135919729940592033810),(1037,12685107228),(1038,1098973427841343635),(1040,3219749),(1042,3219773),(1044,3252519),(1045,16040902827),(1047,3350823),(1048,3219755),(1051,16845856894),(1055,81920126525522),(1057,7010609527554449784979),(1058,216061149134924),(1060,38083524784860919274651664),(1061,3689546993468761587716),(1062,423386199433338905),(1063,436893148413927445),(1064,3252551),(1065,3252549),(1066,5922721126019228111402469926436868),(1070,3285319),(1072,32040223973968167777640452),(1073,4095654622005155168302),(1074,217710416576588),(1075,3837251568591855493145),(1077,224307486343244),(1080,1765446791144415257),(1081,584373592526986848661799149701),(1086,1130522268021661844),(1088,36875669002504455204519978),(1089,2361403943108284235792),(1091,53330676531229),(1092,217710550548509),(1095,4464598510128509558820),(1096,7859155233203050152083),(1097,8707894651364685938852),(1112,141303955308640),(1115,869298644414054428),(1117,68916889258320926084333709),(1118,6899902028320287932460),(1121,1116998272919207977),(1125,12483002428),(1137,55531511849020),(1143,118479084213250051027828758),(1147,8670816494189718904986),(1154,8744815140217403359386),(1158,1031441424938541213),(1161,1499256),(1170,1842025578270933025),(1176,73752924578172769622524052),(1178,29319771881897334705340461),(1179,75869098223371226216620180),(1182,4686004453566807679023),(1183,572013781484757033),(1185,2576158204948905274243567503949862),(1186,292185285143130405016711774231),(1192,46734412054573),(1196,67076987985997),(1199,1837528577861197869),(1201,4685972950362333085745),(1208,549710667369612979760716505129),(1215,126459139006569),(1216,8449599696438547857609),(1219,4353823461296977666073),(1224,8117409660681015500948),(1225,17114816716),(1227,7248248891),(1228,3911115109376611991556),(1229,262473817026242664836754456580),(1231,16624242828372074685399044),(1232,1053968771944571045),(1233,468429893160771625),(1234,486445391383207977),(1240,123708011561121),(1241,53332622442525),(1242,4058752127205888016406),(1243,959370086669648029),(1246,9003002018649833939091),(1247,15905800252),(1248,9076798002144061595846),(1249,35667370430758769427669033),(1250,75567051312472798621507762),(1251,9076798002144061595798),(1252,1004372544080232558),(1253,125905155670162),(1254,15369281682),(1255,572010485164728352),(1256,100065961246871),(1257,14647093138680357363716),(1258,1466500),(1259,73752924596187168735658117),(1260,117108861214852),(1261,3726688208735562776580),(1262,5172623589183428988410565947334834),(1263,9003024536647971258525),(1264,38085074460002242498494494),(1265,3911115109377417396240),(1266,4686022498754260066359),(1268,9003056068991047327908),(1269,1153058409308528856),(1271,4295295000),(1272,7859114700806403817619),(1273,3579091706258489786385),(1274,1384472),(1275,463904850170945558),(1276,959364587500781715),(1277,2576128492271936313337056757792784),(1278,9408839395470833500310),(1279,1384502),(1280,2693517391279308349460),(1281,9003002020299303198868),(1282,77078245241767559389659290),(1284,544992186539212836),(1285,8560320698775009566884),(1286,16712130759),(1288,6174507067),(1289,31435650401695414199042065),(1291,69825766850605),(1292,8523368657784919367830),(1293,9445859000902036734078),(1294,9002857882568352882836),(1295,77682671487787901484941460),(1296,12550824068),(1297,3726571101399275610120),(1298,468430992873914404),(1299,140200686117008),(1300,454916894383218748),(1301,12685107244),(1302,9445881521098324631742),(1303,140200551866512),(1306,1126004372998037658),(1309,8523395679382683590806),(1310,8707908163813708046537),(1311,9224218816401340883101),(1312,1031441426414936227),(1313,9408708775686597656730),(1314,6174507059),(1315,69822948237334),(1317,1098981125026816148),(1318,1126004373065261226),(1319,499958389490360388),(1321,8523710524),(1322,631423777755086811763161129138),(1324,544994935452770340),(1326,1040457422299799716),(1327,73752924596188818204934349),(1329,38083487868852574695440400),(1330,3800358072196287201288),(1331,3800484172986323378212),(1332,486445941139144740),(1333,463904850171019305),(1334,69823915659915026832359586),(1335,1148520721598955670),(1336,3984965149814021390372),(1337,73753035317191153861034117),(1338,328785314464317460),(1339,119859250946199),(1341,71334187369106840803901597),(1342,3837138964855463813125),(1343,9261319493223376789691),(1344,12684861484),(1345,92917255905343),(1346,73753182900152593737392292),(1347,328785314934104084),(1348,9445854497301805596873),(1349,73752924623181820881182740),(1350,3578997135614385790996),(1351,102815948316821),(1354,85770094944321),(1356,6107603004),(1357,292768064666312729),(1358,12953559068),(1360,9003042556543501631629),(1361,1031427680707649684),(1363,7933059316282608001171),(1364,1153058409308397769),(1365,1004422576154566802),(1366,1040434330542137494),(1367,436899746758762521),(1368,106114751766686),(1369,463926292795432998),(1370,391847256133091353),(1371,7248289851),(1372,16624427273292065200537604),(1373,67626139820052),(1374,53332018872340),(1375,3800475185030400983044),(1376,2743304754758003472755484549831941673941442712),(1377,14315110302044345597968),(1378,3837359656632313847816),(1379,8301994210404001357972),(1380,9003002018100078518420),(1381,9113790571682373214404),(1382,5071181814282179479670321510105242),(1383,1098981125026775188),(1384,67076719345693),(1385,6510043165),(1388,77078245471474781429055651),(1389,247711724743057416),(1390,391843405828882440),(1391,69826907979838),(1392,531478088451285062),(1396,131403183644834),(1398,67077390770268),(1399,8523579452),(1401,15301713965),(1402,531472590490353686),(1403,50583239688252),(1404,1035937876733272169),(1405,50583374045252),(1407,1523835),(1408,77077322904563323418026144),(1409,463042169349179571497212215443),(1410,117659958976631),(1411,8154447273364238590130),(1412,1067476271821963476),(1413,15905800284),(1414,35666521781434042695475239),(1418,38387305910397901178519568),(1419,77380661362296176107815099),(1420,65893984296366659362726035),(1421,8670825501939333521581),(1423,4464440855001540362265),(1424,4949435369223912697051987509067924),(1425,9224227824150619988131),(1426,616564265785070709825361739938),(1427,8523710556),(1428,8449410519962276364451),(1429,67077457846357),(1430,468418894219214865),(1431,125352446599209),(1432,3837386668332527419400),(1433,32040076422541273759055902),(1434,1148548761762881719),(1435,9408708775686597656746),(1436,3578961117263801163801),(1438,572024230268117079),(1439,50583239622676),(1440,9408938480159858057399),(1442,9003078578194030895252),(1443,75566940582470409327886514),(1444,8191327264458147430550),(1445,544758907139022296324505034899),(1449,1130524467246309524),(1454,468429893161033796),(1455,3837170490052855488520),(1456,2039872),(1457,414377899861377029),(1458,16624242828369326241873924),(1459,5192928283521803088329183917916185),(1460,125906632155284),(1461,38385571736285695195611140),(1462,4381515518200931758853165467959428),(1463,32039854998554295396581406),(1464,842268798232952860),(1465,9445854496202428186825),(1469,4686022466316049661978),(1470,9445854496202495287497),(1473,10872922261),(1474,50583239335955),(1475,3837107435809445978117),(1476,8117540287063797284996),(1477,436862909092601864),(1478,436871705521192977),(1479,38387305919409498479771664),(1480,3837386668332997222408),(1483,9261373532570816012486),(1484,1121526065091354788),(1485,463926291654434857),(1486,3763460089245669244944),(1487,2039832),(1488,628947292955396876607883231400),(1490,1058448727910678691),(1491,436895898602283033),(1493,131407546204334),(1495,3911115112128210075664),(1498,3837386664484639416328),(1500,1022435876964696212),(1502,38387896044061079367925786),(1503,11074297900),(1504,29016581061176261829951504),(1505,572024230804463647),(1510,292766965087723561),(1512,292766965087592473),(1514,1098981674178478212),(1516,959369536578289817),(1517,8154420250116200046739),(1518,1098981125026644101),(1519,614092011044941602134019997844),(1520,4353900032386247475235),(1521,572010485097603104),(1522,3837251552646923583513),(1523,571992890763747369),(1529,486445941138989091),(1530,1765480877145907216),(1531,9445881521099734106175),(1532,544987237797502998),(1533,184663529318678545),(1534,1499160),(1535,468400752277348360),(1536,391847256132993049),(1537,531457195313979417),(1540,3837377657284981891077),(1541,9003074083389556687011),(1542,125909316288644),(1544,216057726263300),(1545,292172589650920822259486687236),(1546,3837170491702391414819),(1547,982955825293259964260374749202),(1548,4686022498755333808183),(1549,9408938480160462266546),(1550,9003074084491283210404),(1551,26295833830209098598187012),(1552,4058752127206357917737),(1553,12013813892),(1554,3911101602428839280644),(1555,75869098223371226418159803),(1559,106115556016156),(1560,436879402505281544),(1561,292766963879583761),(1562,12683935772),(1564,220690126978818056),(1565,184665178854596613),(1566,11145265866102550199589576959313884792795395473424),(1568,67076987822125),(1569,571992890830872617),(1570,9003002018649834406050),(1571,257510570782376071020819980296),(1572,604183656060523895077528502472),(1573,1581110),(1574,486445941139071012),(1575,819743653069250706),(1576,4990007617582793082266799927664660),(1577,179777265418316),(1578,38387305919409498479984711),(1579,531457195314110505),(1580,9224227824150619857043),(1581,3173164278886158188548),(1582,3726571101399275610137),(1583,572010483352567839),(1584,3837377671030823256069),(1585,9003002018649834152084),(1586,531475889428029510),(1587,125352848924717),(1588,8707908163813372436644),(1589,14295515285),(1590,436884902143983641),(1593,616563056268896739142911049880),(1594,90719508267052),(1598,1098981675118002213),(1599,35738289045549),(1600,6644531260),(1601,7248568412),(1602,53332622417945),(1603,9002970490149544894533),(1604,314468809833462620075262853136),(1605,38387305887873854989656080),(1606,486445941139406916),(1607,9445881505702812704935),(1608,436884902009708561),(1609,262472608100382515613655294000),(1610,33551602663468981058895918),(1612,6107398173),(1613,6510305340),(1614,14499672296930857369604),(1615,1769961385082691605),(1616,14499523666597409636360),(1619,860287595661549730),(1621,53332622876704),(1623,391847256401567769),(1624,5192928283521803696368466437267602),(1625,69825498292253),(1626,9003051564293519245525),(1627,4990007617582793537179848369430674),(1628,292170473846228521325665894420),(1632,436884902009765913),(1633,1121517267924459668),(1634,7181140013),(1635,38083524784860919475978256),(1636,571992890830938144),(1638,53332622319625),(1639,106114550341789),(1641,436893148548169759),(1642,9445881521098727104687),(1643,7181475900),(1644,959364588775964829),(1645,59379802611732),(1646,5030641751457478143284042659987604),(1647,65289853477492265904668805),(1650,108312969625746),(1651,69825498415133),(1653,16712130686),(1654,4686022498754461417503),(1655,118479416344720865891827728),(1657,1837528578465243226),(1660,69825766891565),(1663,572024229798092847),(1664,75566940623008305008754866),(1665,604183655912936430039030988932),(1667,468429893160960045),(1668,69826908110942),(1669,531476439183843350),(1670,9445854496202495295614),(1671,32040260867454665727688722),(1672,3837359656632179630088),(1673,66497819940297229112336524),(1674,436900845800628241),(1676,114912388489360),(1679,8449581680390569533588),(1682,75564874335441879278411949),(1683,8744815141316914987162),(1684,16624611794784794387357705),(1685,14610258191279034998814),(1691,4685936917165052977193),(1696,38387121451949517917372432),(1697,59380138090556),(1698,55531847393340),(1699,25993897577256564964868112),(1701,10256777044239291965461),(1703,66498041368780108037496965),(1704,8080529691580627828893),(1706,7379517314305567694857),(1708,184665178586136593),(1709,436871705521209361),(1710,572024230804963375),(1712,9003042535650968756372),(1714,8449599694786998206597),(1715,116008476704853),(1716,3837377677625947004933),(1717,3837359656632314044433),(1722,125357748199465),(1724,126459139391593),(1725,69825498636350),(1729,54429986775078),(1731,9150611997834485768276),(1732,117112149655684),(1733,125908377297061),(1734,2393460521748304015173008079585284),(1735,14499532685342140456964),(1736,4353895523839958990921),(1737,75264192591702293503836308),(1739,3837251556495415623705),(1740,81920864780373),(1742,9187519002281500024982),(1743,53332622811168),(1745,8449599696438547783828),(1746,68010194767478374821666956),(1747,74357940935343790536409266),(1750,866596112242180292797012377630),(1753,109959283810345),(1755,8117540287063193190533),(1756,8560320691627646886052),(1757,75566940623002805772632227),(1758,1053968221517553861),(1760,1026930674324283433),(1761,75566940623001156840734867),(1764,3837341646082565283910),(1766,77078097856988695796269234),(1767,66498041368789454490337420),(1768,136354878636151),(1772,636378258290560457245764239558),(1773,141304358969440),(1778,9408695264887715373203),(1780,71032841529075849917472932),(1788,314473646569893875051563532364),(1793,69825498456093),(1796,69826908110910),(1800,292766964148150304),(1802,2804197858471418601501),(1804,292768064666443817),(1808,29015916919841163728584713),(1816,125905155539076),(1819,16322195845417702990692356),(1821,35667149065323534627414051),(1822,4649079464413601824814),(1826,292758717542432797),(1827,73752924578172769622335636),(1828,8338730053320861573163),(1830,604183655912936424538922713220),(1831,9003002018649833898067),(1832,36875816436837758911365136),(1833,604183655912936430039031128212),(1836,9003042535650968633490),(1839,837769594772398143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478386 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ac18681c71131 0xf3c0b8841d083e 0x81c1d1836b08ba 0xf4c0838739069e) (w 0x51c0b5800b1326 0x111c042836f0662 0xdcc28f856f089e 0x3ec06e87450a46)) (q (w 0xdb43b3837102de 0x6431d84a082d7 0x1d9c07e89930e72 0x9bc1e9823e8033) (w 0x111c042801902d6 0x148c28f856f089e 0xcc406e874502de 0xdcc1b780fb0ece))) (q (q (w 0x9c101401986e2 0x1e541378b4118b2 0x1d1429183c1080e 0xf2042c0fb01ba) (w 0x8fc0f7806b011e 0xdb406e83470586 0xf61b8836f01f6 0x23e44c8cc111e5)) (q (w 0x9fc04782170335 0x2c7a047c1711b82 0x234c44f8927042e 0x23c0b5c8eb125e) (w 0x5be18688e0811f 0x90404782df11f2 0xcc4006810106d6 0x151c1b8836f06da)))) (q (q (q (w 0x3743a284eb0a3e 0x71c1f941718746 0x226447988e90337 0x225c0cd88da83df) (w 0x66e0f78e1911a2 0x27c40b183050129 0x66c006816b0f9a 0xe8c0b883cf06ce)) (q (w 0x12d401e834f19b2 0x11c07e849d168a 0x1d9c1b6833108b6 0x151c011837106de) (w 0x3743a285230a3e 0x64275808501f6 0x14dc4c98416807b 0xc34047824106d6))) (q (q (w 0x11740cd83cf0ece 0x237413488d0808f 0x65a023c04702c7 0x5ae466810b081e) (w 0x33641d1845d008e 0xf422a8027069e 0xdcc1b7836d0662 0x148c28f854706e2)) (q (w 0x21407d80dd0e8a 0x5d2013c01909d6 0x9040d5836b14ee 0xf3c186808f0846) (w 0x58c22e816b0336 0x51201ec45d02d6 0xe8c0bd817d032a 0x12fc22d849b007a))))) (q (q (q (q (w 0x214013800b0012 0x148c28f85470046 0x3743a2801909d6 0x3ec3b3836d0662) (w 0x1e8a00cc37106de 0x29a2013c78515e6 0x1a4401ec2170dba 0x9c48f88d1008f)) (q (w 0x9e1b6841906de 0x10c421d8ac711d9 0x307c38a82190c96 0x15e400f852f187a) (w 0x2f4461984e50ae6 0x1b5436d85b5179a 0x1a443c2810b0f46 0x23d446688e90e9a))) (q (q (w 0x9c478889911d6 0x3740a384f90832 0x17ec1b8836f06da 0xdaa00fc01900b2) (w 0x184c308806f191e 0x5f40ce81e302ca 0x277c01180fd02f6 0x3743a28d890a46)) (q (w 0xdc407d87670662 0x36244ef402780b2 0xf2c11b80270ab2 0x1d1400f84bf19b2) (w 0x369200fc0190662 0x67400683390042 0x35440428ac104f6 0xe641cd8c59147e)))) (q (q (q (w 0xf04203879504de 0x37400c8059003e 0xdbc07d87670662 0xfd4718401986e2) (w 0x1e541378c59003f 0x8619883c1080e 0x5a403480490051 0x183c3e7402784e6)) (q (w 0x12202cc6fd0a82 0x2160ba802903c6 0x2a8425080590d59 0x1d9c5638027010a) (w 0x841b8837306de 0xcc41fa84ed0e5e 0x196407d80dd0a3a 0x1ccc22b8745047a))) (q (q (w 0x1284550802880b3 0x19642b7816d091a 0x14c042408f88ae 0x2b1c02c80270f9a) (w 0x115c11e851d011e 0x13bc276800d07ea 0x1d14399872f09d6 0x3ec1b6833101ba)) (q (w 0x841b8837306de 0x4042f382ac804f 0x36f409c89f10606 0x37342268457001a) (w 0x1d1401385230a3e 0x3ec3b3833101ba 0x179435640278032 0x13d4605844d08d6)))))) (q (q (q (q (q (w 0x1e445a386c909d6 0x10341b2820b054e 0xdbc3b383310e8a 0x18d4486802106e6) (w 0x16600c80270456 0xa9a042c9dd0a45 0x82c2f2867f05fa 0x1d9c52e826308d6)) (q (w 0x1b42fa408f8c6a 0x1f643e387c91756 0x224c32c86ad158e 0xdcc1b7836d1b7a) (w 0x21427684eb0e5e 0x374198876701f6 0x2b1c0b640fd8e8a 0x70c4904101889a))) (q (q (w 0x1c343c2891b122e 0x1b2410582410f46 0x40435686550da6 0x13ac276808f01fa) (w 0x8ac02c80850e5e 0x8420c80270c6a 0x3743a28019121a 0x3ec3b3836d0662)) (q (w 0x66489837306de 0x2dba010c26d0099 0x182425487810322 0x32643d487a5190a) (w 0xecc2d68cc105c6 0x3345674027838e 0x3bc5ce40598e8a 0x11aa042c52f0a5a)))) (q (q (q (w 0xa8c1cc408f8a92 0x3ee1bb816681df 0x349207ec26f1129 0x40638e872307ee) (w 0xd741c482411c91 0x14643704139864e 0x5163d187a50962 0x31120b1c5d30a65)) (q (w 0x1da42758739066a 0x1ed44b1841c82cb 0x1dfc110874915be 0x5a6094889882cf) (w 0x5ae1eb83a902cd 0x1e541cc882b0f8d 0x5c63c08aec82db 0x65e2f28ca70a81))) (q (q (w 0x22e20cdc79714fd 0xcd450e41ef8782 0x81e3468d968407 0x363211fc0bb16c5) (w 0x2162134c3271806 0x2e7423280331942 0x91412682490322 0x14c44268361156a)) (q (w 0x306213dc0eb09be 0x18ec1d242a38f16 0x28c62742ad8e66 0x1c6c56540a3823e) (w 0x1e4468087c6823f 0xd740c680f28587 0xc424040f386c2 0x278c3fe84cb0fbe))))) (q (q (q (q (w 0x163c55540319ad6 0x83c10a899885bf 0x254454c88648673 0x18c45424367998a) (w 0xe26641864886ef 0xc21c9c741126d 0x360c1b082ef01da 0x175438a862b0c52)) (q (w 0x2740e18ae10cda 0x1a543a6824d08c2 0x193c6438b268063 0x18240408284813b) (w 0x2c7a1d2c1c50066 0x38821e0c2b70572 0x9fc142818305d6 0x257c3d142eb883a))) (q (q (w 0x1ccc01f43cb8f4a 0x104c605403f8e82 0xf863508d9287a7 0x1af414888310519) (w 0xb3c12283910f6a 0xf9c3aa83270efe 0x15e40a58816851b 0x107c3d187a50136)) (q (w 0x1d3c1af838b02fe 0x1e141d483d1064e 0x9e01388868297 0xfa0bfc4310c9d) (w 0x1f1a01fc4ed0a26 0xb843f6438b8eca 0x1e543e98a2c8723 0x6b408b43f387f6)))) (q (q (q (w 0x6dc6ac43f581ce 0xccc09d8a04882f 0x11761998b368277 0x1ba2246c5f50b91) (w 0x12ce1378495939a 0x16a430481c503cd 0x173c2eb81d110c6 0x27920e8c6f7111a)) (q (w 0x166c3d044b58f16 0xcdc4fc44d38f06 0x13c6069834e89af 0x13de275854b0a3d) (w 0x2c19f85550735 0xbae175842289fb 0x23844ad82ff121d 0x71430442ff9156))) (q (q (w 0x143e0e289f28a1b 0x144611c86331bd1 0x2c7c53283910501 0xe459843918072) (w 0x9fc03c82808a33 0x14de3888b2a80f3 0x46a25cc4b909b5 0x167c270415382a6)) (q (w 0xccc1dc8a4289b7 0xfec3ca838a89c3 0x15ae32f876e8717 0x11b22bcc65f0d59) (w 0x197c237446d8cbe 0x163631b897288df 0x26822d1c65f0c79 0x19bc4b945db8cbe))))))) (q (q (q (q (q (q (w 0x178e32f897e8bc3 0x25ca2f8c67512e5 0x19dc4b9460f8cf6 0x18b633c89728c27) (w 0x1c02318c67f12e5 0x197c13546378cbe 0x18f634c897284d7 0x25ca326c76b12e5)) (q (w 0x1d7c4b9466f8d36 0x19d63b489728ce7 0x25ca33bc76312e5 0x19c44b946798d2e) (w 0x19ee32f86aa8ce3 0x25ca31cc63912e5 0x11a44b9467f8dfa 0x98e131897288d3))) (q (q (w 0x25ca132c26512e5 0x28644b9469793d6 0x1a6e52e89728d33 0x2be234ecad912e5) (w 0x2e844b9469f8cbe 0x1a9e5cc89728d47 0x25ca354cc1d12e5 0x2aa44b946ab964a)) (q (w 0x1ade53689728d5b 0x25ca362ccd512e5 0x197c6bc46cf9476 0x17962f289728de7) (w 0x37422a0c54112e5 0x2ab44b946fd8cbe 0x7fe0ff89728e03 0x25ca19dc33b12e5)))) (q (q (q (w 0x2dcc4b9425f84be 0xc0632f83008e0b 0x25ca383ccb512e5 0x197c2454115822a) (w 0xc7618e89728917 0x5b2248c49112e5 0x5944b9416d8cbe 0xdde1bb897282cb)) (q (w 0x25ca384cd9d12e5 0x197c4154197832e 0x1c2e65b853e8cbf 0x157c29047118a92) (w 0x2f0c302471b8e7a 0x22f445a47478bae 0x118c5f0475f91fe 0xfa433c86588ec7))) (q (q (w 0x85c44747698e76 0x1dbe4d88b008ed7 0x1ea23bac36d1265 0xee4499477d8b5a) (w 0x16943d447c19246 0xa645c18dce8f87 0x36641a747cd9646 0x1f343748743139a)) (q (w 0x379458484a1098a 0x11743ca86d30276 0x16941fd83331026 0x22aa3e6c94f12ca) (w 0x1c3c5d387d186f6 0x25943e688c71656 0x1dba3e6c94f0da6 0x22aa3b7c2c70532))))) (q (q (q (q (w 0x186c1bd85cb109a 0x2db23ecc7d31362 0x155430882ff000e 0x1f2c237837b03ca) (w 0xbc417e86c5085e 0x12dc25e87d900d6 0x1dbc07b86eb06f2 0x1f343e983f312b6)) (q (w 0x13844a7890f0f2a 0xfec199881308ba 0x25e207bc9330eea 0x1de435543f386fa) (w 0x333c4d988c68d57 0xb1e163842f0356 0x2ba434e87410dd1 0xe2c0b682fd058e))) (q (q (w 0x259430b876509d6 0x13842e583950f2a 0x5b649983fb01ee 0xa9410089b709f9) (w 0x1dbc308842f05e2 0xe5458b879502da 0x24cc1fd80f709c2 0x147406e855482db)) (q (w 0x130425e816d1696 0x138458b858f0942 0x1e3c49983fb01ee 0x5b649983fb0f2a) (w 0x36c163cb450941 0x1f2400685550b1e 0x1cac39b833f0682 0x5b459b83970e46)))) (q (q (q (w 0x24cc1fd8795162e 0x2c1c4eb416d81ee 0xbc65a284a10dce 0x172415282cb069d) (w 0xfec3ca82f10e52 0x242aa83950d92 0x1ea2178c0df0e8a 0x1b4c14d88f9076a)) (q (w 0x1d145a2438b8b5a 0x4fc05280ab0942 0x1c17844fd801a 0x1b24463838b09fa) (w 0x1ca4275848c85e3 0xa6437487410a46 0x1e5406d8d4f00de 0x12ca06dc3fb1aa2))) (q (q (w 0x12f406d800d0252 0x354409984a10982 0xfec1ca82f11bca 0x117427086c912ca) (w 0x1f0407b816d0fa6 0x1ba206dc9331246 0x1d141a789cd046e 0x24003833318d6)) (q (w 0x3de35786128013 0x4a4374822b136d 0x5b6510800d033e 0x1b4c47c83b50f45) (w 0x2721c5c8c705e3 0xe2c371896d0632 0x1d141a78379041a 0x2ac3b8877f0da6)))))) (q (q (q (q (q (w 0x127c0b680a5026e 0x288448286c90d8e 0x1ce20b6c3f312f6 0x25021c5c4eb0cea) (w 0x15ac075869b14ea 0xb1a1cac90f12b6 0xb1e006813f014a 0x2c14d8129033d)) (q (w 0x13bc0668b44891b 0xe7c16580588967 0x12cc25086eb0f32 0x342778745058e) (w 0xd3a163c16d1442 0xb2e0058203092a 0xe541fb826b0ce9 0x2ca43cc87391646))) (q (q (w 0x288431a8413007e 0xfe14d80af11c2 0x16b41cac61b12c9 0x10a41cb87a10aaa) (w 0x12dc16884250856 0xfc37384c1098a 0xd2c46382f10536 0xde445582cb01ba)) (q (w 0x1b4c5b0836d06f6 0x25ec3bf816d1442 0x24cc00482c70016 0x1b9c24d848c807f) (w 0xfc38e87410dd2 0x24510816d058e 0x2606d89331246 0xfe14082b30505)))) (q (q (q (w 0x5b619f82a104b1 0x117c234898712b5 0xace01a8ac484b3 0x1c12163c0d709ed) (w 0x289c3e442f18ad2 0x12561fc839a87ef 0x12ce1ea81af083d 0x47408c81b71571)) (q (w 0x10840aa841c836f 0x108611b84f0883b 0xcee24880cd0675 0x19cc31c89c50919) (w 0x12de17786f88923 0x305c14180330fd1 0x13600c804c89e3 0x2f7210ec3a90439))) (q (q (w 0x2c2a27ec74501be 0x115c39388930b2e 0x11d45cd45698e6a 0x4e22b5ca0914ca) (w 0xfb458a413987ce 0x2122c7c7b50f66 0x13fc4318b1509ca 0x21607584170b1e)) (q (w 0x166c2d48c5f0809 0xd8c676440595de 0x132c2d4860886c7 0x181404085cc8b93) (w 0x23c3bd45cd8c12 0x2592047c73d0d5a 0x11a430745658aca 0x130463446178cea))))) (q (q (q (q (w 0x15662ac89648c37 0x25920f2c1e512c9 0x153c4b2455b8ab6 0x1a763e989648a9f) (w 0x25922aec55d12c9 0x77c4b241e383c6 0x16fe2df896483bf 0x259226ac4d512c9)) (q (w 0x16f44b245c18b82 0x182e30589648b7b 0x25922f4c5e912c9 0x17b44b245e78bce) (w 0x17ae2f589648bdb 0x2592306c60d12c9 0x15344b244d989b2 0x15462a889648a9b))) (q (q (w 0x25922a2c54512c9 0x16dc4b246118c22 0x16e62dc89648b6f 0x25920edc1db12c9) (w 0x7544b241d983b2 0x7ae0f5896483ab 0x25920f4c1e912c9 0x18544b2461f8c3e)) (q (w 0x186630c89648c2b 0x17d230ec61d12c9 0x17ec2b745f58bf6 0x17162fd85c48adf) (w 0x15c22e3c5fb0b8d 0x1d5425a45718bf6 0xa8e3aa82a2896b 0x58a2fdc3b11671)))) (q (q (q (w 0x1d5c6c841638ea6 0xe9e1d384b28d8b 0x14620c3c755030d 0x9b402644b38d1a) (w 0x14663aa858e809b 0x185212ec3a904b9 0x28f2048c6190122 0xcea2c7c63d07d2)) (q (w 0xa8459b46158ab2 0x6540a081ed00de 0xcd406b80dd0692 0x147c04885950016) (w 0x13b42db8619188a 0x7ac30e41418f26 0x14455419589b2 0x1ce226cc0cf03db))) (q (q (w 0x369a2c8c5910b26 0x1c1c0b2458b8b16 0x164e06b820282cb 0x1104374c85310c9) (w 0xc9c1f382668df3 0x1c1e42e887a84cf 0x1cf6198864d0e71 0x1dbe27685b71301)) (q (w 0x1dd625886b30dc1 0x1de62b2854f08d5 0x1e3e3b285e90f91 0x87420f807d04b9) (w 0x9760f2842e843b 0xc3c55c43bd877a 0x81c5af8215060e 0x1ece12680390966)))))))) (q (q (q (q (q (q (q (w 0x17123e0c6dd14b1 0x7ac03745c58976 0xecc54d41db83b6 0x19d4234858483d7) (w 0x126c24f86e68f9b 0x1f4e31b87c48dcf 0x196a3e3c4110f8d 0x1d0c1f486a908b2)) (q (w 0x1f661d68c9888b3 0x1e0c68780ed0a61 0x191c3d18cd70e1e 0x188c3a583b10dba) (w 0x192a3f2c4610d06 0x265a3f6c21b0876 0x92464a47f98756 0x1d241ae87b515be))) (q (q (w 0xfe41cc47ff8efe 0x1ff46c789b4902f 0x33141ed807701f2 0x57c1418013182a) (w 0x1a2c12684230c02 0x350a40fc3b1061a 0x78c037482b9012 0x1a2423086669067)) (q (w 0x17a42a785389073 0x3ac38489469077 0x1acc41c470981c2 0x1a9450548538d6a) (w 0x1cdc19b870a90b7 0x21a610c8b8690bb 0x1d0c1f4833d0cb5 0xb6a19ec50b0862)))) (q (q (q (w 0x266a02ac31f00aa 0x1e8438686470a4a 0x7f243ac17117e6 0x276c1088329048a) (w 0x142429241fd8fc6 0xd7205ec0bd087e 0x7ec122829305ce 0x21944cc883503fa)) (q (w 0x5c443a86db0932 0x125409e806e83f7 0x9143ef413d8682 0x304405f835d01c6) (w 0x46c0d6899e8527 0x9140db8b650162 0x2ae44288762836f 0xd0607580e70fd2))) (q (q (w 0x2cca284c3371b85 0xc4c5c84763831e 0x22362e9864090ff 0xc5a447c5d31426) (w 0x180a44cc283007e 0x1d4303489f80fe 0x198c59e407580e6 0x25144a146638e1a)) (q (w 0x1c4c331852c9153 0x22a41b0452d8ba6 0x1c5c1aa852e9153 0x8545af87de86ab) (w 0x195213cc279062e 0x227c302431787d2 0x14b41aa88a8913f 0x174c3a7824d0d16))))) (q (q (q (q (w 0x1b6c4fd48ad9af6 0x22ce0b88b27113e 0x181c0b180eb0395 0x217c37884d108ca) (w 0x1fec0f389e310da 0x132c2d348b58ba6 0x2c9c30181490d66 0x16b44d98ce71a2a)) (q (w 0x278a0a4c77f0ba6 0x72c26580eb1a16 0x181444f86030d66 0xf742e9874f164e) (w 0x72e6bd83ed07de 0x7ba2d3c8b71229 0x393a0f7c5a70772 0x1ae41bd87190ade))) (q (q (w 0x253c6fc874501ba 0x165c2d2859b0b52 0x238445683550396 0x174c293874f06f2) (w 0xf7449987af08e2 0x72e3b888c71af6 0x174c0e5874f1a11 0x174c0a48d088397)) (q (w 0x35ec1f683ef0e9e 0x199445441498396 0xfbc5ce852d0cc2 0x72e2e9835507da) (w 0x52426884a9164d 0x227c3fd886d0c06 0x35ec1f785d307da 0x72c29944a98b5a)))) (q (q (q (w 0x14b62e980eb0a1e 0x7cc12982150fbd 0x1acc3d183b7057e 0x2094422882f0d7a) (w 0x1994232885910be 0x7ce297836109ce 0x198c35c8c5308c9 0x166c0f985290e32)) (q (w 0x227c03a888d0b52 0xfb41f383dd0396 0xd543bf84a90292 0x1d3c2e98d091af6) (w 0x3f607e88a280eb 0x1a442d4888f1169 0x210c00f88a71166 0x227444a833301fa))) (q (q (w 0xd644f7893306f6 0x1d40b18ae101c2 0xf3c3a78d090a5a 0x52425481ef07da) (w 0x35ec1ee83e707de 0x1d42d5401f8ba6 0x32a00fc5d3003e 0x1d644e889502d2)) (q (w 0x32e27380ed0a5d 0x1bea0a4c3dd02cd 0x2f0408d41638f0e 0x2c7c01c8307061e) (w 0x9c41f6835a82d3 0x2bc08c8cb91a52 0x5a60b4820d069e 0x2c0a0e5c0a11155)))))) (q (q (q (q (q (w 0x28bc204840b03ba 0x1e541e180c318b2 0x7a40ec806e8187 0x7760c889b283b3) (w 0x25ea0f4c5b1167d 0x19c43e241ef8442 0x94e235863083e7 0x1b42138c5910b29)) (q (w 0x3ac27442bf8b1a 0x1594382409f813e 0x102e275883a8787 0x1cfc2af8e4707c1) (w 0x12a62de84a087c3 0xf7c67f87ad0f71 0x2cd2294c6f50496 0x41c12f81a50c6e))) (q (q (w 0x5b453784eb08d6 0x96c5d28b4110b6 0x1d040058635044a 0x6740368acc8017) (w 0xbb4128406d820e 0x2f92083c6670cd6 0xcac145416d8d2a 0x1d3c34589c2834b)) (q (w 0x96e1828282844b 0x14943ce81a50ec1 0x6962d786230c8e 0x46008801b0501) (w 0x1c4c2718b5d0ec1 0x97e3918c628037 0xa2e1f486eb0cb5 0x138e31a833f0e71)))) (q (q (q (w 0xd845e080b7036d 0x4641938c0318ae 0x33cc3d041198236 0x6cc2e841b782e2) (w 0x14b636686308a4b 0x4722b2c0d70a39 0x1106220801d002a 0x39c0c385d70325)) (q (w 0x64e1ec8562830f 0x1dba2b1c6bb0df5 0x151428f45958ab2 0x6842fa45a789d6) (w 0x113c06f85208343 0x1e41a045d18e8a 0x3044177821106c2 0x118c42c82930fbe))) (q (q (w 0x9343438b9b05e6 0xd82149c6910e9e 0x2aba1aacc0106aa 0xfbc0c345d38b5a) (w 0x65451341878366 0x175e2a685e90f1e 0x3ba31bc4d50941 0x256a077c797067e)) (q (w 0x1e2c09c4661803e 0x98c2968b288273 0x115c006846b0af2 0x195432d8dbd089a) (w 0x13ac27784ed139a 0x14b619887330e52 0x1fca32ac1d51065 0x1a3c683466385de))))) (q (q (q (q (w 0x63c6c846658c46 0x20b427380670a62 0x199c17681071c6e 0x38f2083c74b08c2) (w 0x33e41d884d3081e 0x63e155863f0dba 0x7260da81c90ff9 0x63a207c5730c0d)) (q (w 0x180a0c7c665086a 0x942273c57d0aee 0x180a0fbc1f71822 0x2112298c57b0aea) (w 0x3312273c4e70f02 0x1b5c3608a59055e 0x1c642988845055f 0x288c334843b03ee))) (q (q (w 0x199c23984e708ea 0x188c3328435031e 0xaba0fbc74b0d1e 0x103c30442af8c46) (w 0x103c0da8d2a881f 0x20a441782af10d6 0x11cc21a84e703ee 0x1994311818f0cce)) (q (w 0x9420fbc74b0d1e 0xec453489350426 0x209c0e4840f0dba 0x11cc23a8a2303ee) (w 0x1d2c0c786670cd2 0x199421a86230d1e 0x188c3318c7e831f 0x1d2c347818f0612)))) (q (q (q (w 0x7de2b18844831f 0x25ea128c68f0fd9 0x15144e042af942e 0x1d942f4894f0877) (w 0x63c238846d055e 0x1b74342418f92b6 0x1f94083418f831e 0xc4436e8a690426)) (q (w 0x188c1288ab30846 0x41e0c78e110d1e 0x14cc27280e913c5 0x46a074c4610d8a) (w 0x63e01a848100fe 0x21d2109c6e90889 0x9462d28b8509a6 0x402157c19507ed))) (q (q (w 0xeec47c41018776 0xfde26483948777 0x19ac3778bf71b05 0x140a222c7590cda) (w 0x10dc6b4801b8036 0x267c64e44738d26 0x11d63aa83ef17ea 0x13966ae889f0ff9)) (q (w 0x139e3a485dd0f6d 0x147c21885971919 0x16a423d45038a42 0xec464d815f126a) (w 0x1b6464d83228a63 0x15d61d887c30dbe 0x1c343878b0d0385 0x22fa0e1c4610e9e))))))) (q (q (q (q (q (q (w 0x233a2bbc2bd15a6 0x15dc487457b9aaa 0x15dc56988948aef 0x2c1c49189330aef) (w 0x168c3e681090346 0x161c2c4873909ae 0x340c25d85c7093e 0x1cfc00684ef0a42)) (q (w 0x22bc1f5831c8213 0x6fa2bec8971136 0x9542be890f038e 0x1dc411085211a06) (w 0x248c499857d8752 0x16ec6c4800d17b6 0xd143b987770212 0xe0c1b983470696))) (q (q (w 0x8b411b82270472 0x1232084c37d0e7e 0x1e54635829b0cfa 0xccc1df8acf09fa) (w 0x243c1d481be844f 0xe0c45581bf838e 0x2d8411389230032 0x231a00cc73f0212)) (q (w 0x89c491801915a6 0xb6200cc1090e7e 0x19f42e384c10986 0x13f402c800d0536) (w 0x1dc40f74109877e 0x1e0c4158c9283df 0x89e1d88cc50796 0x72a116c6ad1ae9)))) (q (q (q (w 0x23e2178c22d05e2 0x3ac08d43478032 0x376c1c188ab038e 0x9dc1be893305e2) (w 0x9344b686931282 0x1ccc6ec862c85e3 0x2df430b84690aa6 0x250433b82f112b6)) (q (w 0x934340896d0d26 0xbc64bc873f0482 0x1a743c985e7055d 0x18742f68042855f) (w 0x109c21482d68087 0x130e5b08978884f 0x1a5a114c22911f1 0x7b22a9cddb0ef2))) (q (q (w 0x1a5c047894f0aae 0x1a041f4860f0986 0x93417886770482 0xcec384811a8aaf) (w 0x186c3754587838e 0x5941a280190d4e 0xfa4235894f0716 0x6634085530e76)) (q (w 0x6419d85871145 0x183c2a9867f04ee 0xfa430987bd0f7e 0x19dc34083830482) (w 0x1ddc1c181ed049a 0x6626182f10aae 0x112426a80430925 0x25e2021c56703b2))))) (q (q (q (q (w 0x88449940198032 0xcea0ecc97b02cb 0x640ec42f18abe 0x1a54401401987e6) (w 0x2cbc120824d0032 0x327c477433b8032 0x18bc442434581d6 0x1ed438c81630dee)) (q (w 0x1dfc3a7835906ae 0x185429888f882c7 0x1b4c3fc44498472 0x135611c88f88927) (w 0x282c51e80db0926 0x7c30a449387d2 0x282c224849312f6 0xe8c40b444987d2))) (q (q (w 0x1ad438187a305fa 0xd4c38c862f0d62 0x1cac39280710f6a 0x183c42c8b9d0dde) (w 0x117c23285dd0c5a 0x291c57a8bf91246 0x9044bd877f02c6 0x12821a9c4df0e9e)) (q (w 0x22ac0218567055e 0x19dc499869d04b2 0x231a021c6ff0cfe 0x1f0c041813502aa) (w 0x12bc26681a90942 0x289c03784a3095a 0x267c42b80710886 0x3b400e81d70fd6)))) (q (q (q (w 0x2bd455e88ab01c2 0x2bec2e585d504b2 0x1bfc02185a50b56 0x183c309845f0cfe) (w 0x92449983530cee 0x1d3c13b8275048a 0x137c1f486910d2a 0x1a046d98449129e)) (q (w 0x6419d8241049a 0x231c26c8b688087 0xd64300841d11f2 0x248c307845f15ea) (w 0x24c4bd814b0cee 0x11244a784df0086 0x93412083e91b66 0x643a782750d02))) (q (q (w 0x6600c8b2f0676 0x1e143fc8c9b0f75 0x10e1d583e7064e 0x10e02185a908a1) (w 0x1e04256801d10c1 0x1e943d48af7167e 0x29429140839532 0x15cc2da40a58156)) (q (w 0x4d628888f88157 0x59a0aac5591301 0x6a63bf8cff07be 0x10141e589250845) (w 0x25620d4c1a90efe 0x29ca0ebc43d0cba 0xe2a13ac23d0c7a 0xefc09342778e8a)))))) (q (q (q (q (q (w 0xea410e412796d2 0x1f3a10ec32707a2 0xe6432f8a550342 0x27244b841a18736) (w 0xae415b827e855f 0xcee19a8d608573 0x4462382e31571 0x316a088c111021e)) (q (w 0x25b21a9c2070026 0x4442543cb8d0e 0x2a1a202c07d150e 0x101408888830836) (w 0x93434584b30f66 0x30e2088c2e301ce 0x1f7c0f3802d0022 0x444231885910be))) (q (q (w 0x9341a982e301ce 0x19b4610862b0d16 0x1d3c17989b5044a 0xf2c31f824d0d16) (w 0x3ac4da40119156 0x22ac008824d0d16 0x324425889e28023 0x4463d18c9b0f4a)) (q (w 0x44202c37b1265 0x10f61068078883b 0x9fc03c82e31105 0x11266d686068887) (w 0xdc224870708c5 0x215203dc87f00f6 0x3cc231800108ee 0x2034411885f0892)))) (q (q (q (w 0x200403381e710f6 0x87a000c24d00f6 0x72413f80131042 0xf7412680010836) (w 0xec4088400187b2 0x1a1c008810d0002 0x26d40c6874f0cda 0x18ac3868715049a)) (q (w 0x10741ec82250c52 0x1fa2000c68b1842 0x4c14187e3199a 0x106c3fd8ac280f7) (w 0x3b4295807b0626 0x10741ec80010062 0x19b4610818d0c56 0x1a2c3a789b5044a))) (q (q (w 0x1a2c6104001849a 0x1ee1e988f88063 0x2a52076c37b0021 0x2f645b4894f019e) (w 0x89447c870d0472 0xc449183dd103e 0x256c00889330296 0xaba018c3cb01da)) (q (w 0x15443a7897b0efe 0x3b600880010062 0x17a4008855112e1 0x6000803101da) (w 0x461bd83eb1265 0x25446628a991c79 0x3ac45f40318756 0xf2412e40ed912a))))) (q (q (q (q (w 0x17a42f68ab101da 0x24cc076c69d0f96 0xc447c897b0dde 0x40088243079e) (w 0xd841678c5707d6 0x1d3c1938a6b049a 0x1d942f4853c8063 0x24a449584eb0a8a)) (q (w 0x1acc2d98e3c8223 0xeb43ec87a30f4a 0xc3c07c418d8f0a 0x23e41d58cc509e2) (w 0xbcc075811101da 0xfac377818d1156 0xf941e782cf18ae 0xc9c1b080e114d6))) (q (q (w 0x4345897b049a 0xc43a7824d059e 0x2b4c018c3eb080a 0xa0441e827881db) (w 0x44c03387fd0506 0x446126868b038a 0xf8c4f184e90ac5 0x311a089c3e5064e)) (q (w 0x44a0e2c0330c82 0xbcc62b80010b36 0x1d3c126836101d6 0xc40e28d9f0c0a) (w 0x1694345832714d6 0x315c1f581110c0a 0xc9c53583e506c2 0xc43a7824d05e6)))) (q (q (q (w 0x83432c896c8227 0xb41a0421f8502 0x2e6c238821f0066 0x122c22f846d090a) (w 0x1c7439789fd0a86 0x256c3b287cf0e5a 0x437781130b96 0x38453583cf18ae)) (q (w 0xc9c1b080eb0d16 0xe3a089c74f049a 0x134409680391132 0x204424b878d0d7a) (w 0x1ff407c883d10da 0x367c0e280670ff6 0x9341f283270c0e 0x44e08988aa80cf))) (q (q (w 0x16a42d2809f03ed 0x1824207887910ee 0x311a04fc0eb0892 0x1acc07c80330102) (w 0x19c04f85fd0f42 0x22bc17987850222 0xfac00080ed0226 0xf941b082cf18ae)) (q (w 0x934018832714d6 0x46008874f0d16 0x23e2018c2d111f1 0x2bcc52940678532) (w 0x13411983b112f6 0x248c525826f11f2 0x253c3a280dd057a 0x256c1bf88ab000a))))))))) (q (q (q (q (q (q (q (q (w 0x1d1406e85bf0b4e 0xdfc4558005129e 0x8745258922809b 0x243c026822f11f2) (w 0x253c1b780dd0e8a 0x22ac1368933000a 0xa72026c37906fe 0x1d9c4bd409f8c76)) (q (w 0xdbc10e890e81db 0xde4499892304da 0x2c09380208223 0x25ea005c10d0f2a) (w 0x253c088800b1506 0x23e2005c3cf000a 0x2c20f41138fde 0x2e02688c70766))) (q (q (w 0x243c0108cc912f5 0x2c6358a4b06de 0x231c00283b3129e 0x2e3a18111009a) (w 0x2c093c3791265 0x2c0dc81268017 0x292a005c04d118e 0x1e540108b2318d6)) (q (w 0xdbc48783dd12f6 0x253c3a283cf0222 0x12ac4e9412d800a 0x86c32388890f52) (w 0x23e43e0810715e6 0xecc20f812d077e 0xde449980050372 0x178c088804d118e)))) (q (q (q (w 0x25b431184c712f2 0x24ca005c9f50016 0x4540104107804e 0x840a4897a8043) (w 0xecc005811106a2 0x144a7804d118e 0x49c4ff837f1156 0x2cbc21f81fa8017)) (q (w 0x1d3c00588e112da 0x841f486428043 0xed4369843111f2 0x136c5c2850b0486) (w 0x16c405c81e919b6 0x1361fd88048043 0x175a010c021129d 0x17a42a68469172e))) (q (q (w 0xb43ef40b98cee 0x11941a2885915ba 0x9ec57a83290656 0x8dc53d411181d6) (w 0x23e40948ab1001a 0x25b459784a11346 0x4cc17c88030bca 0x138422e813b18b2)) (q (w 0x248c06d879507f6 0x2c4708715064e 0x36e49983c706a2 0x267a05cc69d0171) (w 0x75c0b889990a4a 0x200c4b68d691ab6 0xd841208019048a 0x16945c2800b11c2))))) (q (q (q (q (w 0x267c2218c12822b 0x1d845798645074a 0x2cbc6b481d704a2 0x2c470800512da) (w 0x49e2d28b850e9e 0x13d416580af1515 0x18f435b81ff066a 0x39c09383e90e86)) (q (w 0x256c06d80b9022a 0x238423882590222 0xf1c3a783510016 0x2e633b80051266) (w 0x1374279883f1cb1 0x9a449140db8e86 0x172c3ca80e10a1e 0x36c29c87390a7e))) (q (q (w 0x43400588e110ba 0x220a08ac74306a2 0xd841718ab9041e 0x196c36985371826) (w 0x267c0b68283041a 0x117c23f82b30862 0x25b41f48743022a 0x30c45c28473047e)) (q (w 0x4343b885a50ae2 0x1449983c70e9e 0x250401c8db30cee 0x253c01088c70172) (w 0x248a08ac00b11c2 0x1361928327009a 0x3c4217899f04b5 0x1d82096cc13079e)))) (q (q (q (w 0x2ffc155884b086e 0xc1419084a3163e 0x1e3c21786ff1326 0x4b40388a270f96) (w 0x2c47080390e9e 0x24cc34e85e9009a 0x2cc56d412d800a 0x120c2cb83f68167)) (q (w 0x17a40968439047e 0xf1c08a81e50d3a 0x2cc6d980051266 0x231c05c89410072) (w 0x253c00588e10042 0x2d9c2e08992822b 0x24cc34e804d0c32 0x13642685cb000a))) (q (q (w 0x9a41418cc706b5 0x6140268d5b133e 0x2b7408d80bb0356 0x256c2b680eb109a) (w 0x36cc01c80b3022a 0x1eac33b80b91282 0x2c470810d0ee2 0x8446383c70e9e)) (q (w 0x1364a780051266 0x5cc0be85890b89 0xcf432d8459015e 0x23e41f487430472) (w 0xf1c23983c112da 0x1bb42d280051266 0x2c470894f12f6 0x11d41ad40b38da6)))))) (q (q (q (q (q (w 0x7ea05ccd5b133e 0x2cbc0938af3064e 0x1b3c39b80db12da 0x43c6558be30b96) (w 0x1d1c05d80b901c2 0x2c470874f1656 0x256c2d28b850efe 0x1d0c35140b9803e)) (q (w 0x141438b81270177 0x1dfc3a383510172 0x256c3a785a50016 0xb6a05cc97b003e) (w 0x333c11c831b08b2 0xf04059896d11f2 0x1b4c05c894108e6 0xf1c2d286ed1656))) (q (q (w 0x144998021118e 0x1344bd877f129e 0x2ef2059c00b11c2 0x2a8c0958923064a) (w 0x2bc0b9828716d2 0x8e419e845905b2 0x11cc1e0896d11f2 0x2cc0f2877f078e)) (q (w 0x144998021118e 0x253c59386d315de 0x2c470804d12f6 0xd3c6b3870a8173) (w 0xef206dc85d103a 0x2b7c491860b079e 0x172c52381771562 0x14e407089d101fe)))) (q (q (q (w 0xd4406484f30d32 0x153433a81e5078e 0x18463a80da81ff 0x23e407f870b0e42) (w 0x153442e80bb15e6 0x44412c895b0cea 0x43459380b91282 0x231c1e3874f06a2)) (q (w 0x253c00289330042 0x2c470804d12f6 0x2a3c4c840618166 0x1ffc1f785828173) (w 0x2cbc4d1828f0e2a 0x4444ad80bb12da 0x1dfc3a7835108e2 0x167c00588e112f6))) (q (q (w 0x2bcc3b540bb8b5e 0x36e00588e112da 0x1d3c1f7835902d1 0x14040b18a7481ff) (w 0x18c422f847f09f6 0x92407f87b50dde 0x1dfc3a780050482 0x1e8a087c03916be)) (q (w 0x5b4141803f056a 0x139c0b4403f8072 0x43c33a895b01d6 0xfa43a1803f01fe) (w 0x25046d980db0c7e 0xccc05c88f90176 0x79403085970006 0x1344bd877f0166))))) (q (q (q (q (w 0x43401088c7078e 0x14499800b11c2 0x1fa2001c74f129e 0xc3c18387e301e2) (w 0x81c5af821513ee 0x93401c84b30f66 0x1ec40c883f08043 0xc9c3358463109a)) (q (w 0x211c42c80050e2a 0xc3c278404d85de 0x1341b080e71572 0xbcc10a87df05de) (w 0x118a030c20f049a 0x360c1ad866b01d6 0x83c3ef885900c2 0x18612682f3042a))) (q (q (w 0x27dc1b08c110099 0x1e427f802d0682 0x401080610502 0x1d3c126868b05e6) (w 0x327c0e787de8043 0xbcc1b08329009a 0x1f4441402d849a 0x13600284790026)) (q (w 0x2bc5b480111245 0xcc141807d023a 0x134149834112da 0xbbc01680eb01ce) (w 0x1d3c126868b0002 0x2c470802111f2 0xb9402687de805b 0x39c231835310b2)))) (q (q (q (w 0xd6c194866b01d6 0x40168a6b1b06 0x1d3c126868b05e6 0xb600588e10042) (w 0xce23984370349 0x2bc21889e91545 0x1f40408a870906 0x27da026c7430072)) (q (w 0x13444180e701e2 0x834172803312da 0xe425982070af2 0x23e41e2802d08e2) (w 0x1a2c12680010042 0x23843b8874f0006 0x253c00289330016 0x253c00289331896))) (q (q (w 0x16941d880828007 0x2c47086950d22 0xcd460d895a8043 0x141c218800d15f6) (w 0x8e420986590f26 0x9d401088f9071a 0x36cc33b83e90e86 0x1a443458b2f0d2a)) (q (w 0x2c47085a50d02 0x243c0a589228043 0xce1b88b69005b 0x2b4c61a404d81a6) (w 0x1d0c5b48bd51246 0x2a52030c8f90472 0x1f605780cf1576 0x13647c804d00c1))))))) (q (q (q (q (q (q (w 0x1f402685750865 0xec4023404d8b4a 0xec185828480c3 0x21143f886090392) (w 0x2345d78645087e 0x1ea457b8c911532 0x16940b881d71452 0xa402089408103)) (q (w 0x6c020c431086e 0x34007823700b6 0x231c49181290186 0x23e404083b30752) (w 0x1f4026896d00c2 0x2384049897b0042 0x10142d288ab0016 0x77c05c401b9156))) (q (q (w 0x862cb85b1118e 0x342dc85c110e5 0x77c09480c30172 0x2a640fd404d877e) (w 0xecc05e81e9016a 0x16c0208c8c8103 0x13400686d3046e 0x20446381290186)) (q (w 0x52c491802100fa 0x23e41b8890f0e9e 0x23844b68b2f00c2 0x33c01940218016) (w 0x1f45b489228067 0xcc46385b10486 0xb9c19c82ba8067 0x38540f480b5029e)))) (q (q (q (w 0x331470889510c02 0x95a020c3b11532 0xaec345801903ea 0xa5200cc28504fa) (w 0x2502026c2b10ff2 0x1aa423386810902 0x1d3c00080cb062e 0xb043698371121e)) (q (w 0x8341078339009a 0x1dc039807f0032 0x12dc02081cd00ca 0x278440c88351116) (w 0x20a40c187dd0932 0x38446628a9910a2 0x5bc300836712a2 0x1d0c01988f90762))) (q (q (w 0x24cc049897b0042 0x22ac00588e10fa2 0xf6c07c40198036 0x6e0008a6b0326) (w 0xe0018019129d 0x2e7a00cc37d03b1 0x253c1be8933000a 0x23e2010c00312f2)) (q (w 0xc7c47c4033878a 0x19611b88f88083 0x23e2039c2ab0799 0xb4c47c407d85b6) (w 0x20637288f880ff 0x23e202ec05d11f1 0xb5447c408385ae 0x2ce16c88f88127))))) (q (q (q (q (w 0xa9205ac2ab054d 0xa6c47c40b98556 0x16e02d88f88177 0x1baa05ec6e311f1) (w 0xa7c47c40c38556 0x33e18d88f88197 0x23e2069c29711f1 0x15c47c40db8592)) (q (w 0x3fe56788f880af 0x23e2087cb1b11f1 0x2ac447c41119642 0x47658c88f8822b) (w 0x23e2093cbd911f1 0x28d447c41299a26 0x4ce52088f8825b 0x23e209dcb2311f1))) (q (q (w 0x2a8c47c414f897e 0x5a65b488f882c7 0x23e20b7cdb911f1 0x81447c418591ee) (w 0x6960fc88f88323 0x23e20e2cbdb11f1 0x80c47c41c98896 0x16602c88f8839b)) (q (w 0x23e20e7c2ab0831 0xaac085409f813e 0x40608088f88217 0x23e20ebc48d11f1) (w 0x13f447c41d98922 0x7d621088f883d3 0x23e20fbccdd11f1 0x15447c41f98b26)))) (q (q (q (w 0x7ee11d88f880ab 0xa2a101ca4b11f1 0xaac03642058556 0x42608488f880db) (w 0x146a107c42711f1 0x339210ac4bd0982 0x11b442e421b977e 0xe0c1b9869702c6)) (q (w 0x663b88018843b 0xc617d82f50061 0x217210fc4f90041 0x32c20f9c73103e6) (w 0x20ec29d872f014e 0x1d74544821d08da 0x17a41c183731bb6 0x3622053c54f0032))) (q (q (w 0x1e540ec421d80ca 0x33408884a083b3 0x104408282fb05ea 0x1f2c18e89fd0346) (w 0x7cc2f484eb1836 0x102c2f486710bc2 0xdcc1be875d12b6 0x1eac39f8d0d0706)) (q (w 0x376c10f894f0ab6 0x31ac72641058032 0xccc088c1e903b2 0x1cfc3568697020a) (w 0x376c10f894f0ab6 0x28c38d41058032 0x1224243861d13fa 0x256c20585e909d6)))))) (q (q (q (q (q (w 0x376c2ad8d0d0eba 0xe041b9867b0f56 0x376c39f855b1a1a 0x29c17f40a38f56) (w 0x1d7408280a31512 0x156c1c1838106e6 0x646ed821f129e 0x1dc41f580628147)) (q (w 0x2efc6c48e52814f 0x68e1a5810580ca 0x29e1b980a7121d 0xc9c1e88ab51155) (w 0xe0c5b08373121e 0x1ab408840a38146 0xccc2ad8ddb0e7e 0x643ae87950322))) (q (q (w 0x5062f381408223 0x10c41068a2512d9 0x31ac6c48521069e 0x1e540c8811103ae) (w 0x28c491833303d2 0x1eac68686810eba 0x87c4a7855b0282 0x28e39f80191bb6)) (q (w 0x28ac49180a71265 0x12a2053c37d0146 0x5e427585a7063a 0x243c19383d11156) (w 0xd240a08933014e 0x842ad83730686 0x28c51589230706 0x643ae8ddb06fa)))) (q (q (q (w 0x17cc3e340198e7e 0x105463981f30ce2 0x1cfc68686ad19d6 0x1cc434b87710442) (w 0x36246358db68147 0x1cfc2af80a7988a 0x19461a834e8223 0x1cfc39b8d8918d6)) (q (w 0xd3c39a86aa8283 0x11ac06f8065186a 0x44439f8c450a92 0x89615e893883e7) (w 0x240a117c0390af6 0x6fc00c4225844a 0x8c09488c6837f 0x6fc49187950322))) (q (q (w 0x7cc00680cd0a46 0x44439f80d90282 0x2e7c3b8822119d6 0xcd451581d88253) (w 0x4a40a788c6837f 0x4a456980188253 0x35d4325896c8253 0x1884031820d0862)) (q (w 0x1ce408880590a46 0x6fc6c4800d18d6 0xccc0f487950322 0x33ac39f81291246) (w 0x256a088c7710442 0xc2c21a86d50b9a 0x108c32586490a92 0x1ce410681a30c42))))) (q (q (q (q (w 0x1e540df81091b12 0x2b4c491833303d2 0x51c1d9896d1282 0x71c39f86ad0b2e) (w 0xe0c4558063045a 0xd1c3b8822119d6 0xc2084c0190222 0x28c00681a300b6)) (q (w 0x11ac19b83330a92 0x12840cb8541063a 0x53c2dd85c30282 0xe0435688c7186a) (w 0x88467583830e7e 0x6408883470ee2 0x145434b40318212 0xd1c01884d50ed2))) (q (q (w 0xc61b980190222 0x28e399873f143d 0x2ca084c5771245 0x28bc3738113010e) (w 0xd2408481a1033e 0x35c06e80cd06e6 0x31ac1048635177e 0xc400c83470146)) (q (w 0x1cb43b8822119d6 0x11f44e88302810f 0x1c4423682ad0bde 0x21c1b985490e66) (w 0x28c06680d718d6 0x33ac00c873f068e 0x21e01887710442 0xe7c20485550fa5)))) (q (q (q (w 0xc400c81090342 0x82431d80dd019a 0x31ac1a4838306e6 0x1cb43b8822119d6) (w 0x93422240a3810e 0x1c44379845f121e 0xdcc1c080630146 0xc40668c6b0c6a)) (q (w 0x21c1c187330e5a 0x28e3b8822119d6 0x171c2be81c51245 0x69c2fa8cc30a92) (w 0xb0c00686cb0f8a 0x176c032849d093e 0xe040e68373069e 0xc400c873f02c6))) (q (q (w 0x21c1c187330e5a 0x28c3b8822119d6 0x171c24385848223 0x1dec25d86510cf6) (w 0x3ec66185491772 0x3ee67583830e7e 0x28ac49183830aed 0x28c0888a8101f6)) (q (w 0x643b88221010e 0x2712043c3730062 0x8741a740a38f26 0xfac48740fb839a) (w 0xdcc3ca89230062 0x1cfc39c877100c6 0x1dc41108ceb010e 0x7a40eb8d8880c7)))))))) (q (q (q (q (q (q (q (w 0x3ea088c72f1456 0xdcc0848a8101ba 0xe0c03184eb0222 0x21c05180190e7e) (w 0x18e3b8822119d6 0x21e0328bbf1b11 0x641a3877704bd 0xcd419b800d01be)) (q (w 0x36417f401980c6 0xcc401885490abe 0x28e03187710706 0x17441c084570cf5) (w 0x64051877b0a42 0x3406f80310e7e 0x1dc41108ceb0e6e 0x660318335066e))) (q (q (w 0xc606f806519bd 0xdf4499801903dd 0x1c9c07d85228033 0x6600c802080c7) (w 0x2452051c1cd0019 0x7d206cca2b0066 0xdec00689150666 0x2c4704109839a)) (q (w 0x50649282268253 0x45a0a7c3b11c21 0x134a072c0e50162 0x21a20c8cc9b056e) (w 0x65e3488293049a 0x67e19b80cd02c5 0x37c0fd873502c5 0x1ee114807a8343)))) (q (q (q (w 0x85c36e83b514e1 0x1e141448e50834f 0xd2c29041bf8756 0x2c7a0e2c745010e) (w 0x766267816d0d7e 0x2ed201ec3b10079 0x1b7464141ef8616 0x129c6e441f39346)) (q (w 0x4420facc650b6a 0xcd46dd411189da 0x205c020807e8413 0x302c05d833f0336) (w 0x284203fc3bb0e82 0x3204325419b875a 0x71428f84310b2e 0x21e093820d010e))) (q (q (w 0x502093c1e5118d 0x5060a7815f061a 0x6a0e2c7430675 0x11840fa401b8e9e) (w 0x9840698b2883cb 0x7d62df88c681a7 0x231a068c0d1118d 0x165403d41df83be)) (q (w 0x151c68f407b889a 0xec40d4421d89d6 0x37606e88c68353 0x297a113c62b1c75) (w 0x231a116c7410b7a 0x31457742378b76 0x7ea062c5970b7e 0xee44094239817a))))) (q (q (q (q (w 0x18d41158a0a8477 0x5f60be88c6847f 0x13b42ae85b70a3d 0x147c12f80fa8487) (w 0x1cdc07d42518e8a 0x6fa12bc74501f7 0x17a44bd41bf9a22 0x46c04c8d4684b3)) (q (w 0xafa04cc039150e 0x17fc055425b8196 0x14f212ec52f0157 0x40e3b681030bd6) (w 0x97e39985131125 0x231a130c5e712f5 0xdc43f42698caa 0x9e62ae856484df))) (q (q (w 0x94a13dc0eb06a9 0x2d1213ec3e90c2a 0x22425c427f98d6 0xa1600c89788113) (w 0xb1a145c00b0631 0xccc08842938e8a 0x8e631982388223 0x309a14acd891711)) (q (w 0x283404742978e82 0x7e63a281f8811f 0x75a13ac3e904e9 0x8a406941d7867e) (w 0x8263a1820881a7 0x96a03dc74100f5 0x1d1413f425b8f2e 0xa663a2893084ff)))) (q (q (q (w 0x396214dc00b05fd 0x1a44094429d8e6e 0x18e3a28062853f 0x20e203fc22900fd) (w 0x1d3442942298eae 0x68e1a681a2854b 0x14b2153c63b0601 0xfb449e42ab8e42)) (q (w 0x72600c81c8855b 0x9ea0fbc01903ed 0x1d5409c427b8eb6 0x13602682908273) (w 0xe42148c0190709 0x1d1c27242af8d2a 0xace2a389c68563 0x25ea15bc76512f5))) (q (q (w 0x1e4c4bd42bb8f22 0xafe33b897a857b 0x25ea160c40712f5 0xfec4bd42c387fa) (w 0xb2637f897a858f 0x25ea165c40d12f5 0x10044bd42d187fe 0xb56204897a85a7)) (q (w 0x25ea16bc67f12f5 0x17b44bd42d98d3a 0xb963e5897a85b7 0x25ea173c7c912f5) (w 0x1eac2fc42f58f9e 0xbfe3d5870285f7 0x1e6a180c7ab0fa9 0x4dc46343038f56)))))) (q (q (q (q (q (w 0x5860b088c6826f 0x231a18bc5c3118d 0x324463405d80ba 0x7860f088c68193) (w 0x231a029c053118d 0x15c463405b80b6 0x74e0e988c680af 0x231a0f1c1e3118d)) (q (w 0x5dc46341d583aa 0x5ee0bd88c682ef 0x231a0bac175118d 0x51c0a1417382e6) (w 0x17e0a3805e8287 0x1ca18cc1470b8d 0x1d4c0424073828e 0x51e09b8184810b))) (q (q (w 0x2e2a0c2c1370019 0x84c4f1802f003a 0x20dc16082f4803b 0x165c0d381f4805f) (w 0x3440fa851c834f 0xc6e11b8a028427 0x13da18ec5b71405 0xacc5a4431f81a2)) (q (w 0x13ac2a282b704b2 0xbb452788628567 0xc9634881f28643 0xca63a183e90e79) (w 0xce615e82bb0941 0xb4e16982d100dd 0x8ee19982c70475 0xcee12c82b70875)))) (q (q (q (w 0x46a19ec3b10f51 0x4dc0bb433f82a2 0xd0e40d834e8683 0x3721a2c02302f9) (w 0x31aa1a3c0af1402 0x7d412843498276 0x4a21a5c0dd186a 0xd3a1a6c1b91c8a)) (q (w 0x80a111c3350446 0x1be2101c7450692 0x22ec0be4353894a 0xd560fa8545024e) (w 0xd9e1d080690285 0x25b21bfc0670731 0xccc49187851882 0x31ac19b800d1aca))) (q (q (w 0xe0619a8005129e 0x248c487814b12f1 0x1c8c0058bde870b 0x31ac3938ce5021a) (w 0xcd420a8005129e 0xe361c08019066e 0x8bc2fb80f10599 0x16cc2d083130616)) (q (w 0x9c3d284230a8a 0x1e141d48005129e 0x30d4094826d0372 0x1c8c0128331071a) (w 0x1c9c006844f0e6e 0xcd4002894f18d6 0x242a012c381066e 0xcc4012896f0296))))) (q (q (q (q (w 0xcdc0068c6b1aca 0x64002894f066a 0x9619989230702 0x232a117c8b112f1) (w 0x9601285970666 0x9601283330e3d 0x42e19985970215 0xeac48f832511a1)) (q (w 0x42c0e783790666 0x286a085c3330b2e 0x15403e82d30856 0x443d082d70da6) (w 0x16c11b83170942 0x248c0948785075a 0xe8c2cb87310e56 0xeb40e881f480ab))) (q (q (w 0x24fc62b82a3096a 0x2c9c47086d51246 0xccc02ac59700aa 0x2754085837900ca) (w 0x286c0958b7a839f 0x10a414386cd02e6 0x1f405984250856 0xc5c25087a10da6)) (q (w 0x1e141d6805b046e 0x1cc439581cf123e 0x37c1d183330b2e 0x42e08589d500ca) (w 0xa041578c61133d 0xe407180e701d6 0x91c113828082e7 0x3d607a87e308c2)))) (q (q (q (w 0x73e41b8a2b0405 0x80e16180ed1435 0x217c608880f01e5 0xaec17340f390b2) (w 0x1b6c11881b6844f 0x17742ec8b1503ce 0x20dc16a837e8463 0x148412a8d02850f)) (q (w 0x22440a381210636 0xd82003c007026e 0x1252090c74f01d6 0x1740be42af96e2) (w 0x15641a242cd862e 0x3741a581f500c6 0xc6e199828685ab 0xe64173865f057d))) (q (q (w 0xd6a1a2c83705ca 0x39e5fa824d01ce 0x646187819113c5 0x278c4cc80e31ab5) (w 0x64453e8c1506c3 0x9241798c168323 0x1d3c4328191060e 0xab615688828323)) (q (w 0x25e2183c99f0506 0x13e4001437f8706 0x15741a5438186fe 0xbaa1c0c381129e) (w 0xbae1d88217061a 0x4a21c6c00306fd 0x24cc1c0829f05d6 0xa7e086896d06fe))))))) (q (q (w 0x2a4165826506d5 0x86c037817b1412 0x78c2188023041a 0x2f7c2ac80ed03aa) (w 0x94414882d500c6 0x9461a80dd0e8a 0x253c0fa87711156 0xa7c142893303da)) (w 0x12c16240a992da 0x1b74186821702fa 0x25c3b112da 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,544996034964021289),(1,1736825),(2,5704785945),(3,2721001287134323078458166814857959412374798364),(4,1067470222292156474),(5,169),(8,544992183720534057),(9,468400752277372933),(12,2039852),(13,2555883223589952077274952252071952),(14,144296340892041806108411976518814000201753),(15,572023679639806007),(16,212),(17,125357748953229),(18,12013019161),(19,53330676260889),(22,102266796187713),(23,9076870063034755113086),(24,7969952817076692361260),(25,12953559084),(30,468429890946179113),(31,302093943428927684454069354521),(32,106114751537196),(33,4685909876325365424156),(34,756693258285949060),(35,544991084275933225),(37,4624934140075283570540569174548508),(38,10994736874783047458850),(39,887268507401388133),(41,79724056453148),(42,1354885461279444223014998021786027838510466594522907639833),(43,79724055724060),(44,959369535974170668),(45,77524495597596),(46,112709404557340),(47,918813498284212253),(48,544991084611477545),(49,8117526766917589827628),(50,11074052140),(51,102816082649132),(54,340321251180721301172892796558322024202285),(57,864795044786577437),(58,64380908375745644525223960),(60,468396903785332753),(61,8449568162991462678572),(62,8707709976288884260908),(63,71335072925421716334993452),(64,130307497500716),(65,8707709976289286914092),(66,11602029736068157888697698564871902016966679044121),(67,40545835399333302547386945447129481260),(68,14027391117),(70,1783483733065171004),(71,9445854489604150321254),(72,9445732885817342435424),(73,8707655929794820931628),(76,1744467981481975171897052941721616),(78,4949435369221809493470619324162084),(79,8670771446647633502252),(80,14227611673),(81,9002857866073866272812),(82,9003002016999425663123),(83,9003002018649834332322),(84,68915856024432180499677212),(85,32040039520042627878887452),(86,9113790571682171748500),(89,8707709972990349377580),(90,1053944579064422445),(92,1053937981793255469),(93,102815814148140),(94,130307900350508),(95,14499672300780288917508),(97,130307833036845),(98,995412624160849985),(99,959369535638675603),(100,10000424988),(101,129205167022124),(103,106114751782956),(104,117108257234972),(105,8449433042359063699500),(106,8449599696438547390597),(108,103908144267308),(109,94019318292524),(110,14295408668),(114,391830761713639443),(115,970583377994787899702952271888),(116,19608263128289557262021155495000350736),(118,16577388670),(119,1058450378654703779),(120,34636696854536),(121,809648452177405030894561017860),(122,36266609340486183654442706781542286865915007008772),(123,5030646720144441672525694362763366),(124,4649079464410648657936),(125,9002970490701985513516),(126,6899820957474782150680),(127,1098981124422664236),(128,1103488024128643116),(129,7969961829223414095968),(130,604183655912936424539124039724),(131,105559626063897),(132,604171564330157761290601709612),(133,37887480819813303407769975343441960985),(135,8670825501939333521452),(136,117112149860396),(137,1062952328209129516),(138,106114751643692),(140,19608060207623618399386353480818098184),(142,65893984296366659362512940),(143,1112510068736827588),(144,4464503909245218242585),(145,436884902143959069),(147,106113677393948),(148,40),(150,1126004372997881900),(151,10404391531424638001170),(152,11074158636),(153,1031441426414854188),(154,1058471820809240620),(155,102814740275228),(156,559602701007230947991688273975),(157,9224227824150619906092),(158,75564985015906321267056784),(159,986391133604241540),(160,436884901674197033),(161,981871590588432413),(162,2474746156930646931135429018615852),(163,71031328720402175523913756),(164,572013232131637303),(165,66524816039991),(167,35737148137504),(169,3431225015844542259208),(170,8449599694789079015520),(171,436900844995321877),(173,436884899929210900),(175,35737819275309),(176,88521089064988),(177,1031427680707444780),(178,12885942392),(179,572013232131653692),(180,125906631950380),(181,69825834000443),(182,4464440851153048338457),(183,8560320691627646812204),(184,7181475932),(185,20106683056931585212575470298595516432),(186,8117288053044910587932),(187,8117414157133414563868),(188,963804408809144345),(189,8117414153834476961820),(190,8117414157133011845148),(191,887268507200036900),(192,53332488216599),(194,842262201163087900),(195,572010482681241625),(196,1499176),(197,2150158270166137353043843026763792),(198,567514579903823901),(199,3837251568588969656337),(200,164714279970289152802619467455450644201497),(201,4353931536691911606319),(202,77379443782593027605930080),(203,299612623073546755270229958681),(204,75564800543957035869487248),(205,6174498845),(206,117658147291287),(207,1031441425273872428),(208,8707894644216182120492),(209,8412688192242479046700),(210,9003069581441411350572),(211,66801010315113555198058537),(212,69825498456109),(219,1837535724955205722),(222,292766963879616529),(223,17281931519695260211343106917257166856),(225,37178933529134280108138551),(226,125906699182228),(228,604172774547402601064867987500),(229,14228324417),(230,1098981674111369260),(231,7859168762145149009964),(232,314470321581150059905082048537),(233,106113677910044),(235,9224353924940186279980),(236,20106541030546758411522198547042910233),(237,106114550341728),(238,436883800618950685),(239,88520954478620),(240,106113677795356),(241,88520417607708),(242,19608263130768157755804011180010840092),(243,224853215133712),(244,117110538805292),(245,35738288889881),(247,3837386673830488252424),(249,468429892758118441),(250,121510329843740),(251,604169751863855624926375608364),(252,959370085662924844),(253,8707894651364685422636),(254,8052366703741283899272020667547652),(255,609136625364764877852272533606),(257,9445858996500970266750),(258,604185469781240657803597365293),(259,3800358068347996520473),(260,1126035162142490787),(263,8707732490988284903468),(265,7969952814325564178460),(266,9003078579843499704525),(270,1031442526463664276),(271,85),(272,8523808833),(273,1098981674514145428),(274,64684910866706863630016537),(275,9445840980455139557502),(276,4464607518428148457545),(278,8449581680390569566304),(279,141295700869216),(280,21103969149531909112633965169216962576),(282,8560320698775009304709),(283,121510733455388),(284,1058471820808724524),(285,1067482317256614014),(287,1044961021927170211),(289,9002997513396912554080),(296,8117540287062320775212),(297,74357719574409956944035942),(298,1053962173867958469),(299,959382731724324908),(300,122609975935072),(301,8781713157802972463148),(302,19608263103528640745475783199864094742),(303,8707894644217725878421),(304,122610244370528),(305,100616522457190),(306,100617059360870),(307,4686022466316049686554),(308,95668316930076),(309,819750800968704103),(311,31435871668058053327265809),(312,5071211541165059937815837818896562),(313,959382731590189211),(314,1099004216649752678),(315,9224389968582357172326),(316,990909029164458080),(317,423386197419933721),(318,609138438864246838874625327200),(319,1067470223769706658),(322,983084),(323,6936818042713389645868),(324,2213875031462885302313),(325,16644866153),(326,314467599763850286837285593114),(327,481942341511651369),(328,864791195288797228),(329,120960709206169),(330,990910679572824196),(331,9261296970277639069883),(332,8449581680389965447316),(333,963880283635122279),(334,9003042548296023441554),(337,69826370822199),(338,4464603017027879886921),(339,5071186779642752109867098759782503),(341,74962108710751226557817000),(342,314472435651596187740347285520),(343,619028357250304586020564369436),(344,118479416344732413582884956),(345,968391027940376672),(347,16577650814),(348,4021858615968053665830),(349,16846250110),(350,16846119038),(351,16576921702),(352,105015911309438),(353,106115691372670),(355,106115691405438),(356,131403384602726),(358,64382863906313925277614108),(359,69822948237350),(360,106115691307134),(361,106115691053182),(362,68916630877773960545927196),(363,131407411134566),(364,141300197212256),(365,122606217838688),(367,122608030015634),(370,1153052361390276734),(371,9445859000900962992254),(376,1121522215592468582),(377,531454995149824019),(378,9224480053219892379774),(380,100067035119783),(381,1004422578033639551),(383,131407344418943),(384,141303888740479),(385,1130532163961700479),(387,1416257950665143408047516895960226247460585476),(394,55529699762221),(395,121510330736668),(396,995415378107310109),(397,846779546027933740),(398,9002997515050206527584),(399,9003002018100078125084),(400,274854124556255105468384968743),(401,262472608100382515613655293997),(402,544991086423416873),(404,1126025815018365030),(406,463903200232415267),(412,16845996158),(413,968391031161602144),(414,59379802447917),(415,2250633395127130955784),(416,66497856896837420582068252),(417,9002853378968121409564),(418,77379443665492290066333822),(419,7858984051881284018201),(420,75565722894677019532107820),(421,972894623943196700),(422,35737148039193),(425,32039855012067844601454596),(426,4624921768232153031584759398793244),(429,34088551759894),(432,144295842289531848452478812990923767750660),(433,38387896309796545851760660),(435,5071142200200922347499323969904669),(443,9003074083387744747622),(447,1253496),(450,136351925583937),(452,486445941139406884),(453,75566866754954021261688934),(454,1736857),(457,9261296970277437530260),(458,9445732885816805687392),(459,855787295844155546),(462,38387859348748908544581673),(467,35738087579677),(481,9445854496200413986912),(496,1121522215592468628),(500,15369789542),(505,1581176),(506,247715023881969684),(508,106115691405456),(514,1253440),(523,184663529318694929),(537,1253430),(542,743151115872550929),(544,97926090784102505085403161),(566,13423403111),(567,14362927207),(573,50582702751789),(596,1053963823471042656),(601,3800358072196287201305),(602,69825297080375),(609,983104),(617,7248552027),(618,15369281580),(619,117108324352147),(625,75566940623002805772705955),(634,129757943210147),(639,499956736397221924),(641,604180029024783576819332612197),(643,9224480056518695936147),(644,9224480056518695903379),(646,436899746758729745),(652,314473646274745961624665251856),(654,990910679573102740),(660,4685941425712683933737),(666,621519652830324527554660737211),(674,119311441764448),(684,119311307448416),(686,119311307055200),(692,69218862292147423706914938),(693,36573806527525414932652068),(695,9150562459340244189281),(700,1117020814115668071),(703,1783461189653897241),(705,21103969179243074555277377280701726750),(709,9076897086833958805682),(710,15772442726),(711,1062975420436652134),(712,9076897086833690034331),(714,1031444725486919776),(716,74357608907455764484284594),(718,572010485097168925),(723,9003002018100078084192),(731,121510733455456),(734,121510330736736),(740,53331481927712),(744,972894631594893445),(745,53331682893849),(760,9076870068534930620518),(763,35738288914461),(765,436884901003075609),(768,35738289020969),(774,122610378874976),(775,9076843043636752203878),(776,122610110439520),(778,1031441426145919072),(780,9445732885817342558304),(783,9445723876418527690848),(792,9076870065234516426854),(795,1053962173599522912),(796,15235047526),(798,128108474212454),(806,16577388646),(809,983094),(811,1062977070777794724),(816,963840147366617143),(817,4353900032388126728239),(823,128108473950310),(825,16712130662),(826,16577650790),(828,136904835899494),(835,495452590638030889),(845,1031441426146426982),(847,900812292571865191),(851,1121526064956604518),(880,4021867644610805334060),(884,178677753790540),(894,136353804116071),(896,842273747377504358),(911,12482781245),(915,990909029164671124),(926,9224471039422762508390),(931,4686022498754461663263),(943,6715348961458999623708),(945,32040076422541273759055895),(948,1121522214451314790),(954,4095668131704727093292),(958,59380137951261),(964,572022030372397118),(1000,1581080),(1003,1031407881914130456),(1004,6107389981),(1005,25390246441303525124358148),(1008,27202085455049552476389380),(1009,218255339962372),(1011,220459195646028),(1012,217706389553168),(1013,224852409729028),(1016,3252489),(1018,3219725),(1019,3285261),(1020,7248240685),(1022,215507366297616),(1028,224307687669805),(1029,3252503),(1031,3350807),(1032,3219739),(1034,4095654622005155168305),(1035,75564985015906321535680656),(1037,12685107228),(1042,3219773),(1048,3219755),(1051,16845856894),(1058,216061149134924),(1060,38083524784860919274651664),(1063,436893148413927445),(1073,4095654622005155168302),(1074,217710416576588),(1075,3837251568591855493145),(1076,3837377653436489867269),(1080,1765446791144415257),(1086,1130522268021661844),(1088,36875669002504455204519978),(1089,2361403943108284235792),(1091,53330676531229),(1097,8707894651364685938852),(1121,1116998272919207977),(1137,55531511849020),(1183,572013781484757033),(1228,3911115109376611991556),(1231,16624242828372074685399044),(1233,468429893160771625),(1234,486445391383207977),(1241,53332622442525),(1246,9003002018649833939091),(1247,15905800252),(1253,125905155670162),(1254,15369281682),(1255,572010485164728352),(1258,1466500),(1260,117108861214852),(1265,3911115109377417396240),(1271,4295295000),(1275,463904850170945558),(1284,544992186539212836),(1288,6174507067),(1291,69825766850605),(1293,9445859000902036734078),(1301,12685107244),(1314,6174507059),(1315,69822948237334),(1318,1126004373065261226),(1321,8523710524),(1329,38083487868852574695440400),(1331,3800484172986323378212),(1338,328785314464317460),(1342,3837138964855463813125),(1347,328785314934104084),(1350,3578997135614385790996),(1358,12953559068),(1360,9003042556543501631629),(1363,7933059316282608001171),(1369,463926292795432998),(1370,391847256133091353),(1371,7248289851),(1375,3800475185030400983044),(1380,9003002018100078518420),(1384,67076719345693),(1385,6510043165),(1390,391843405828882440),(1399,8523579452),(1407,1523835),(1410,117659958976631),(1418,38387305910397901178519568),(1423,4464440855001540362265),(1427,8523710556),(1430,468418894219214865),(1443,75566940582470409327886514),(1449,1130524467246309524),(1461,38385571736285695195611140),(1478,436871705521192977),(1479,38387305919409498479771664),(1485,463926291654434857),(1490,1058448727910678691),(1495,3911115112128210075664),(1500,1022435876964696212),(1503,11074297900),(1510,292766965087723561),(1514,1098981674178478212),(1519,614092011044941602134019997844),(1523,571992890763747369),(1529,486445941138989091),(1530,1765480877145907216),(1533,184663529318678545),(1534,1499160),(1535,468400752277348360),(1537,531457195313979417),(1540,3837377657284981891077),(1541,9003074083389556687011),(1542,125909316288644),(1545,292172589650920822259486687236),(1547,982955825293259964260374749202),(1551,26295833830209098598187012),(1553,12013813892),(1554,3911101602428839280644),(1559,106115556016156),(1560,436879402505281544),(1561,292766963879583761),(1562,12683935772),(1565,184665178854596613),(1569,571992890830872617),(1572,604183656060523895077528502472),(1573,1581110),(1574,486445941139071012),(1576,4990007617582793082266799927664660),(1578,38387305919409498479984711),(1579,531457195314110505),(1582,3726571101399275610137),(1583,572010483352567839),(1587,125352848924717),(1589,14295515285),(1590,436884902143983641),(1598,1098981675118002213),(1599,35738289045549),(1602,53332622417945),(1604,314468809833462620075262853136),(1605,38387305887873854989656080),(1606,486445941139406916),(1608,436884902009708561),(1612,6107398173),(1613,6510305340),(1623,391847256401567769),(1625,69825498292253),(1634,7181140013),(1641,436893148548169759),(1643,7181475900),(1650,108312969625746),(1651,69825498415133),(1655,118479416344720865891827728),(1663,572024229798092847),(1676,114912388489360),(1683,8744815141316914987162),(1691,4685936917165052977193),(1696,38387121451949517917372432),(1698,55531847393340),(1701,10256777044239291965461),(1709,436871705521209361),(1714,8449599694786998206597),(1731,9150611997834485768276),(1732,117112149655684),(1733,125908377297061),(1745,8449599696438547783828),(1753,109959283810345),(1758,1053968221517553861),(1788,314473646569893875051563532364),(1793,69825498456093),(1796,69826908110910),(1800,292766964148150304),(1802,2804197858471418601501),(1826,292758717542432797),(1836,9003042535650968633490),(1839,837769594772398143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478386 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x206c02581ab0845 0x25b418683151246 0x253c06e81f50762 0x4a449980a9043e) (w 0x2a61d689148097 0x253c002838d1155 0x1d1404341d59266 0x16cc471408781ae)) (q (w 0x6bc1ed85f683db 0xf40438384835f 0x23fc1d3818a807b 0x6f464c8cd7010e) (w 0x21e34883b303da 0x1a443b883510079 0x25b41d9837f0866 0x7542ae89330096))) (q (q (w 0xf0c62e8940807b 0x25e4186821714ce 0x7544558745050a 0x194c499803d12da) (w 0x32644f1418b845e 0x107c3d183d50daa 0x86e3c283b303da 0x148c10684310c95)) (q (w 0x31ac02c86210b7a 0x3409f87390942 0x444087812d0276 0x248c41b8a2b03d2) (w 0xc2c18983cf0436 0xecc3a28423083e 0x6e472280250d22 0x6e4722829101da)))) (q (q (q (w 0x12c4b6818b1156 0x4a449981d5007a 0x3740e4403d8016 0x434025c745186a) (w 0x30bc16a4059804a 0x7fc1a7410f824e 0x8c29187270e66 0x62e3a286af08d6)) (q (w 0x2b720e4c37d0079 0x25e20a9c0eb02a6 0x20dc52641c98392 0x13bc0a141d58772) (w 0x1ce41cd82db04c2 0xee441b833305ce 0x128210dc74505b2 0x16f42db800105ae))) (q (q (w 0x8be17286190dde 0x286a148c7d10079 0xa7e15f82bb05ae 0xb160938c2f085d) (w 0x315c4418c091825 0x1d3c49183271806 0xb1c1e78691082a 0xf448782d300e2)) (q (w 0xcc21742cb92da 0x1fa40f887e285d7 0x45c1fa829501c6 0x94405780df17f6) (w 0xb140198c3b0006 0xb74308860d0356 0xb6c08a82eb03b6 0x243a0d5c90f05b2))))) (q (q (q (q (w 0x7c637782c90002 0x256c30782410241 0x15642a286af08d6 0x248c1938003045e) (w 0xafc173872d106e 0x76c4878001045f 0x6ac17286ef03e2 0x1dc401e82d90596)) (q (w 0xa440e4803d06da 0x5e448741ab8252 0x1a4436e8c4d02f3 0xb0c12c83cf042e) (w 0x15140d38090858b 0x243c55a895b0006 0x85c34886dd189a 0xf3c16182d3058a))) (q (q (w 0x1c4c4d141a785b2 0x243c4ad80eb0a5e 0x172c12c8b050d22 0x269411742c392da) (w 0x76c36e8771121e 0x69c16182e503e2 0x69e01e896d05b2 0x6ac0d3836d0079)) (q (w 0x2c09481c90522 0x69e10a8c48807b 0x1ce20d5c7710515 0x7263108623057e) (w 0x33142698d450645 0xe0c48883b10dba 0x7a400641db850a 0x201a0f8ca2b03f2)))) (q (q (q (w 0x128c06080510fee 0x56c0ae811d002e 0xf3c096812b027e 0xecc0378071110e) (w 0x1c06385ad0382 0x7e414381f1012e 0xf40f481111456 0x20dc06b874509f2)) (q (w 0x4940be40178666 0x94429185610046 0x30d406b874501f6 0x18400b802c8183) (w 0x8401e896d03b6 0x5d200bc8ab1266 0x5a016c52304e6 0x4dc096401786e2))) (q (q (w 0x22aa063c8370582 0x13ac1294017802e 0x5c09441258e66 0xf42fd8284802f) (w 0x1894374844082b7 0xe2432786490b52 0xd4c646415d89a6 0x5d6269860902e2)) (q (w 0x1a4401c81730235 0x1e7c0bf806282e7 0x26420f81810b2e 0x3841b58527079e) (w 0x90417083130ade 0x5b458f81a30236 0x71c08684710072 0x25b434880610ee2)))))) (q (q (q (q (q (w 0x1d141a7820d06a2 0x334c4f14099804a 0x30cc64d830b175e 0x1b6c38f8423083e) (w 0x1a44002815d0daa 0x340638099038e 0x734076820d00ca 0x37461a804b069e)) (q (w 0x4340ad80610e8a 0x253c01e802512da 0x1600b8933000a 0x24cc00280270079) (w 0xd3a002c8e1002e 0x1200bc2231846 0x52c44d40058016 0x13e407e836f113a))) (q (q (w 0x1b741da877c80c3 0x31e1bd80048133 0x1ff2076c3f30009 0x64205fc849017e) (w 0x243c14784d30b52 0x5740d9836d03e6 0x1423880c71156 0x1b740948691042e)) (q (w 0xc27c803d12da 0xa3c0c840c781da 0xc942cd85a91862 0xdb4455890f0072) (w 0x1a44063894106f6 0x4a4002803d01da 0x5841cb40c792da 0x57620a89ee82b7)))) (q (q (q (w 0x23820b0c7d10009 0x4c407f41a386f2 0x20dc163812d026e 0x267c4418c088367) (w 0xd7c1ae807101c6 0x76e20a83cf05a6 0x8dc0f8c3170941 0x192c2c684310a46)) (q (w 0x7ce15f81c90e72 0xaa417e844701ed 0x9fc107806305f2 0x128402e8317059a) (w 0x7cc39682bd0576 0x641068131066e 0xd444b6869104da 0xafc01981cd04ae))) (q (q (w 0x3740d989230022 0x31c00280030e8a 0x18a02ec0ed0252 0x3de06e831708aa) (w 0x16a4031804f06c1 0x2fcc26987a100aa 0x25b4348826d0f46 0x3b401e81290e9e)) (q (w 0x31c019834f02c2 0x3e0078745000a 0x10ac067829f0551 0x3c36980b300fa) (w 0x76c02e8bd500b6 0x441938c571806 0x7340d989230f0a 0x1d3c001874501ba))))) (q (q (q (q (w 0x1a4400280c70066 0x584076812912da 0xa02007c0051896 0x192c01587db048a) (w 0x1c4251809502e6 0x10ac216820d01b6 0x3fc04b813d0942 0x32c635800d027e)) (q (w 0x7a409d83450392 0xc6c199812d0222 0x1d1441b82c703aa 0xcc001892309f2) (w 0x26c097402b8d22 0x1fd4408805102b2 0x5d436d84d110de 0x2a345c681170302))) (q (q (w 0x26cc2d6819b1876 0x13e34885d30376 0x66c61d802b1895 0x6ec4d985cb0b5a) (w 0x3b400785d30992 0x1406381610252 0x130a002c96d007a 0x218a007c0050442)) (q (w 0xf9c62b82a30f12 0xa3c0c88c4a8057 0x2c9c2cd85a906c6 0x2bc06e8d8711ae) (w 0x25b436e87490ee2 0xf600780050efe 0x1014028cc670009 0x13ac330890e80ab)))) (q (q (q (w 0x26401e809d06da 0x14449980551156 0x85c27c87450dba 0x6ac094800b0006) (w 0xf6002896d001e 0x7d406e817f0a39 0x25b409482170dba 0x842ac800f0356)) (q (w 0xed450b4055807a 0x156002896d00aa 0xa6c01180ad0315 0x3741b6835502fa) (w 0x49c1bd8a9d03ea 0x1dc401e80210e8a 0x3c00580511266 0xed4023403d80aa))) (q (q (w 0x25b4094800f007a 0x11e3778e08807b 0x14cc12786f10461 0x11845598229031e) (w 0x1d24347877f0c46 0x146075896d000a 0x14645fa82ed06b5 0x21146fc8035162a)) (q (w 0x335c0f68c9902a6 0x143a4877f15de 0xd602880eb12da 0xe5a028c0d704a1) (w 0x19c3808403033a 0x1761d980a880ab 0x1c7429a40718696 0x25601e810e80fb))))))) (q (q (q (q (q (q (w 0x146c0d380230165 0x1d1408880bb007a 0x94406f8295177e 0x38c1834099807a) (w 0xab4604803914ea 0x1a440028749007a 0x2dac48b409b92da 0xab460480990136)) (q (w 0x9440578bfb07ea 0x1a440028749007a 0x1e5c0eb409992da 0x2a404d89168153) (w 0x2fec1fa800d0942 0xf405780df019a 0x2a408281f68153 0x16f4577819b0216))) (q (q (w 0x9b404c85970b6e 0x4a40028749082a 0x26601e80330e8a 0x24e2054c09b1281) (w 0xfd4054409b8136 0x2a6094841517f6 0x176449c846710cd 0x168464c814d0b02)) (q (w 0x189c3f5899910be 0x192c50486d50e26 0x116c10684a3013a 0x1dfc01e81e901fe) (w 0x1d144b68691000a 0x10c405b80b1015e 0xd4075833e815b 0xd648b891b0072)))) (q (q (q (w 0xa8c0f68cd710c5 0xeb43ec893f18ae 0x95c03180ad006a 0x143a480a9015e) (w 0xf4019812912da 0x21201ac0990a8a 0xab404d8b1f14ce 0x1d2401e8bfb07ea)) (q (w 0x2164b68691000a 0x46c1ab835902f1 0x5444a0803902da 0x1b6c0fb820d010a) (w 0x2bbc0b887a10216 0x151401a85970a2e 0x1054136803d0132 0x25b4002877f0e92))) (q (q (w 0xd648787450252 0x22aa042c3ad0271 0x1f201ac36d006a 0x205c02f80ef0b7a) (w 0x44c0598041084a 0x31ac09880090176 0xcc2ac8031082a 0x1061998387019a)) (q (w 0xcd4042893f0c71 0x243c63581311246 0x1040668005007a 0x106094803d06da) (w 0x47412d83cf008d 0x248c0028749007a 0x282410681f6808f 0x340cd8047066e))))) (q (q (q (q (w 0x16f412a86d30862 0xc7428185210b2e 0x10412b81cd04a2 0x1d14019803106da) (w 0x1a4404a80350ab2 0x4a4136803d12da 0xd63af800c8063 0xc61bd8031001d)) (q (w 0x10601e83a300a1 0x24fc62b88630545 0x335c01e890101b2 0x143a4896d0746) (w 0x1460188932808f 0x32646198c431911 0xecc0f58cd703da 0x22ac4b6805100fb))) (q (q (w 0x29a04ac129000a 0x6bc4f140998e8a 0x11c0438c43037a 0x294c0f686d51932) (w 0xf406b825106e2 0x106002804112da 0x25402080c500a1 0x10600281290062)) (q (w 0x24cc002807d12d9 0xc4020855d1156 0x6140cc40418252 0x10401e834a808f) (w 0x1274181873880fb 0x15432686210936 0x9a4504864b08b6 0xb5410680650862)))) (q (q (q (w 0x12c07d8bdf00c6 0xf43a280dd186a 0x9b402081f50ee2 0x94094896d0d22) (w 0x14400280311156 0x30403e85590a8a 0x59401e804103ea 0xc601080050062)) (q (w 0x1c8c38e8101055d 0x2cb45d74041985e 0x140ab884f0b9e 0xc007404b8062) (w 0xac202ac4f900a3 0x7c48740658b9e 0x1f9a03ec031000a 0x1b6c420882500ca))) (q (q (w 0x1e945938171076e 0xc43a4803d12da 0xaa032c0050efe 0x2c9c0b880650db6) (w 0x25b401880050e92 0x612043c5970057 0xc84151409583d2 0x16a404a889d059e)) (q (w 0x8c0bd802b0b36 0x21c0318ac90862 0x22943a280dd039a 0x1f41bd88a31136) (w 0xf4617841500aa 0x3c3488031000a 0x8e1b6815d12da 0x25c231801501e5)))))) (q (q (q (q (q (w 0x34504856b0502 0x3f40e68b9b041a 0x227403a874503d2 0x30bc02a824d0022) (w 0x25b43418751007a 0x8c028800f003e 0x141bd889b0062 0x56455837502ba)) (q (w 0x1bc033815b0105 0x74c0f0811507f2 0x8dc2504023985e 0x4dc02080a28057) (w 0x5f40bb805b00ae 0x240114041985e 0x21c61784150082 0x8e4918415007a))) (q (q (w 0x18943f082190c91 0x38c0e8828d0daa 0x12d462b8789048a 0xf9c15182cf148e) (w 0xc40c38691007a 0x106002874912da 0x5402080dd0045 0x166c2d489988047)) (q (w 0x5b437880650422 0x1a1c0cb886905e6 0x7c011893f049a 0x25b40188691082a) (w 0x243c0028749002a 0xdb400780510252 0x356c6a58b8c801f 0x5c40db89e3101e)))) (q (q (q (w 0x1dfc3d086db0e8e 0x25b400287490062 0x253c01e8058802b 0x3c499802380aa) (w 0xcac00981fc8083 0x21940c9824905d2 0x38243c4881510c6 0x1d24018869107ba)) (q (w 0x25b436d86d5000a 0x7a4003803480a3 0x1d1461a82570666 0x22ac068805111fe) (w 0x1544a7803d0082 0x4a4499800502d6 0x3c0114007801e 0x8c06088aa8047))) (q (q (w 0x1c020cb270b2e 0x1544a7803d1266 0x24ca003c005001e 0x9bc62a4051801e) (w 0xf745cd8d37171e 0x14294803112da 0x7a40a3803480af 0x12841d488ff0666)) (q (w 0x165c18b823715de 0x22ac02b8c350182 0x1b6c09489330046 0x1544a7803d0daa) (w 0x1c341800f000a 0x104499400792da 0x3c4a7803d000e 0x3502003c00500aa))))) (q (q (q (q (w 0xc46218c9118be 0x31b2011c00512da 0x173c00a83df0616 0x8c3cf89cf0c0a) (w 0x2ff40028031038e 0x14400383510252 0x8e0c48006802b 0x95c1a7820d0139)) (q (w 0x8c348874501ba 0x22ac0128a530746 0x25b402a894f007a 0x560288015000a) (w 0x59400a8371000d 0x12a003c005001e 0x2c44cc821103b2 0x30ec304859d0e8e))) (q (q (w 0x15401e81bb009e 0x339c34885ad0efe 0xc400280070e92 0x1b5436d88ab12da) (w 0x144b68129164e 0x3e00380310b5a 0x3a00ac24906b5 0x2a9c084402386f6)) (q (w 0x162448a80d90666 0xc401e831915a6 0x152c29084bb000e 0xa4c06b874509d6) (w 0x8c480801f1256 0xdc40078031000a 0x3e02a894f001e 0xc40028e03000d)))) (q (q (q (w 0x1601e8285001e 0xa5c1c540078c7e 0x141f487410a8a 0x8e163821a801f) (w 0x2b7408d815115dd 0x2fa018c0eb02a6 0x46408d80b7035a 0xe40758add082e)) (q (w 0x58c2b48bd4806b 0x1401ec74109aa 0x1e640f883928083 0x19d419987390b32) (w 0x10c4ad892309d6 0x1d043bf801f0082 0x10e00280dd07d2 0x1b4c00487f909a9))) (q (q (w 0x12e002858f0d36 0x140b48aff0081 0xccc41b838a8083 0x13e00283e90e82) (w 0x326c66286df0039 0xeac14487f9037e 0x7600380391862 0x20dc1a78d8b0e71)) (q (w 0x7449180518666 0x12c6d989410082 0x13e44878043057e 0x2a7420a83e90e82) (w 0xf200ec00501ba 0xaa01ec0050efe 0x3411c8d6501ee 0x3740b1819f038a)))))))) (q (q (q (q (q (q (q (w 0x1d04028402b800a 0x4dc72c4041800a 0x5dc3a089230666 0x7d406e8a9d024e) (w 0x1dfc01e8267000a 0x2a7409381770256 0x36f2021c1f501ba 0xb7c1e780a5053e)) (q (w 0xe544918caf04c2 0xb64020808912b6 0xfa44878043057e 0x5f43a085a70c2a) (w 0x37454e812702ee 0x7600e800503ea 0x248c0d0807f0019 0x2b4c019819f0da6))) (q (q (w 0x142d68cb3164e 0x31ac100825e8087 0x10400487390732 0xccc1dc8837058e) (w 0x10c15f8ad31246 0x1420a83e90e82 0x248c004807e8087 0xf46358335010a)) (q (w 0x1420a83e909aa 0x256c01c8030807b 0x1d042d380319282 0xf41da8aef0b2e) (w 0x52025c0050c2a 0x2fd42c189e301d6 0x12c0578bfb07ea 0x331464c85b3108a)))) (q (q (q (w 0x1dfc01e83b515de 0xfd200ac0430e92 0x149c2d385df015e 0x37e43f3887b0062) (w 0x331464c85970b66 0x541d1803315de 0x18543a4877f0e82 0x5648780050086)) (q (w 0x117c070818f0231 0xd44ad833b0566 0x248c3a7803918ae 0x8c4878db31282) (w 0x10541f48015057e 0x7400280430c2a 0x2f7a00ac9790252 0x13543a080dd186a))) (q (q (w 0x230c094401d800a 0x8cc00b4023821a 0xfa43a0866f046a 0x17ec4994017800a) (w 0x5600a80228063 0x43461a80170039 0xb5c061401781ba 0xddc32c85f108a6)) (q (w 0xfa43a0866f0466 0x24ca011c005057e 0x8240064035870a 0x128415e84ed0a0e) (w 0x19bc11a816f034a 0x135415f83e90e82 0xce413b403d800a 0x196434d846b08a6))))) (q (q (q (q (w 0x1d0433782330046 0x9c2011c00507d2 0xaf413085b709da 0x272a021c0050e82) (w 0x12e00280fd026e 0x4ac02582671139 0x7d409381c502ee 0x1dfc27c8a9d01ba)) (q (w 0x543e8404b800a 0x8d44ea802280a3 0x8e00283e90cde 0x2b4202acc350055) (w 0x15e3bf805500ba 0x1c402cc1491265 0x5a448780570aba 0x14400a88ab01ae))) (q (q (w 0xec40b34057800a 0x240202dc93307ba 0xbea02dc05b0352 0x187c30c8d1900d2) (w 0x7d40ef82130526 0x35c3a082430aba 0xed402c4063800a 0x18541808063121e)) (q (w 0x144455805700b6 0xd202bc005002a 0x14445580d702d2 0x11ea01ac005002a) (w 0x10440d8e150b66 0x24cc0af83b1070a 0x1415f83e90252 0x15c01a80d7121e)))) (q (q (q (w 0x5600a80511156 0x1201ac7410009 0x1a9400240418d42 0x15e226800480a3) (w 0x1202cc7430009 0x18cc002405b8466 0x19632b800480c7 0x12033c65b0009)) (q (w 0x114c002407588ae 0x1fe040800480fb 0x12040c22b0009 0x19640024083847a) (w 0x21e05e8004810b 0x12044c8930009 0x1c3704095968e 0x26e5508004812f))) (q (q (w 0x1204ec1330009 0x36f400240a382d2 0x29e4e68004814b 0x12054c2990009) (w 0x35400240ad89ea 0x2de3eb80048167 0x51205dcc0b0009 0xe4c00240bd800e)) (q (w 0x31e3b480048183 0x12065c6790009 0x368c00240cf8d4e 0x35634d800481a3) (w 0x1206cc63d0009 0x1c3ba40db87d2 0x3862ca8004800f 0x12071c2ab0009)))))) (q (q (q (q (q (w 0xf8400240ed8b1e 0x3ce102800481df 0x1207bc29d0009 0x9d400240fb89c6) (w 0x4060aa800481ff 0x12082c1350009 0x1354002410983f6 0x43e0b180048217)) (q (w 0x12088c2f10009 0x82400240d381a6 0x1ee03d8004822b 0x1208bc21d0009) (w 0x8fc0024119838a 0x4ae13e8004823b 0x12096c22d0009 0x3034002412f8652))) (q (q (w 0x4c61b68014800b 0xd403a80830109 0xc60188128810b 0x1b1c06141339156) (w 0x42c6c4812f04fe 0x35406c811d01fe 0x24a06ac03501da 0xbf403582f700be)) (q (w 0x135c1b4863105fe 0xcc432684a10b22 0x36c01a806700fa 0x1ac404b405f8216) (w 0x342d3846b00be 0x326436985970b66 0x28c02e87a315de 0x17e4ec877f006a)))) (q (q (q (w 0x7a4084805d137d 0x36c00b810700be 0x17645580d50efe 0x17e499816b1245) (w 0x1cf45ef84ef014d 0x3740fa80c11036 0x24ca033c0db006a 0x17c033806b869a)) (q (w 0x174099812904da 0x244037405d9156 0x16dc2c585450206 0xbfc250812b024a) (w 0x274069809f020e 0x193406d8035002e 0x22ac06a83010662 0x17a048c2630102))) (q (q (w 0x4aa049c36f00ce 0x2e94150800f05fe 0xed4577805f0b2e 0x82c04881330126) (w 0x36c02e808104c6 0x3e1b883310c9a 0x294250807f0111 0xaec071809480bb)) (q (w 0x41c021805d010e 0x36c0858017007a 0x29200bc3310c9a 0xd409785230576) (w 0x22c034802c807b 0x1d401a80290092 0x1bc16d82f4805b 0xb5c318826506ca))))) (q (q (q (q (w 0xb404d805301e6 0xd42d3846b06de 0x7d401e872f01aa 0xcc4326804301ba) (w 0x3624053807501b6 0xdbc033803d09de 0x193402180dd03ea 0x122016c0db0662)) (q (w 0x1c0401480b906ce 0xa6250806d098a 0x349c01782db0285 0x362403a802905ae) (w 0xb0439e84ef01c6 0xd3c0398837009e 0x10c06a803506de 0xb406d83310c9a))) (q (q (w 0xf415d84a88053 0xa40418d89025e 0x36c00b80310086 0x22ac63583310c9a) (w 0x13b439e4017801e 0xa606d8035057a 0x2d2016c09f00b9 0x206c09582c905ae)) (q (w 0x3740fa81190b4e 0xb4018806b006a 0x36c040820b0052 0x22ac32682630662) (w 0x4c41b8800f002e 0x454006400f802a 0x17c423584eb0a12 0x1f406186c30672)))) (q (q (q (w 0x21401a80c7019e 0x1dc40b2811101b6 0x19cc065837d0032 0x142443e8338802b) (w 0x34047846b0eee 0x5404081ff18d6 0xdf40b280230222 0x21400c8771006a)) (q (w 0xdcc33980cb01b6 0x1b4c529400f801e 0x3c01040158112 0x5e05780a2801f) (w 0x2122011c0c90681 0x356c4fb85d505de 0xaa014c0eb04f6 0x175407c402d953a))) (q (q (w 0x256c358801f04f6 0x1e427f84a11156 0x1a2c487824d0002 0x148c18b8237001e) (w 0xd3c10680831b12 0x15c01a83330346 0x37408b8a9d0232 0x13bc07b402f86da)) (q (w 0x7c0144031806a 0x227448d824d0002 0x3c20a81a311fe 0x7c1d58a10803f) (w 0x165c08b802d005e 0x37454e80310a46 0x25e41b6803500ae 0x2c9a00fc21f129e))))))) (q (q (q (q (q (q (w 0x3c3458aef0572 0x7e1bd801e8053 0x15640fa80dd01a1 0x7c4bc8003005b) (w 0x2ec006401f86fa 0x32cc593810b0da6 0x16b40dd8c51056e 0x13ac2e8805700b2)) (q (w 0x45c06680af0a8e 0xbe010801f1156 0x27dc6ad82ef017d 0x4a400080eb1876) (w 0x175400781bb121e 0x2b4c642895b139e 0x7c0dd85ad082a 0x1bf44bc88ab06da))) (q (q (w 0xdf41bd800f005e 0x12841698226805f 0xb6412c82b7032a 0x1564275812d01c2) (w 0x1ec1da8014807b 0x33402b8c6b014e 0x17440668005002b 0x7c2758117007a)) (q (w 0x52002c02f0ab2 0x7c08080d10e66 0x1e9200ac02f0ab2 0x16f42508105076a) (w 0x7c3bf80150b2e 0x5601780e100ae 0x80c50d82d104d5 0x3c36486c30416)))) (q (q (q (w 0x123c022861e807b 0x37c05d803d0c6e 0x1cdc39784ef014e 0x47c06880990e66) (w 0x38402b80350202 0xf616c83790ab2 0x93449183270241 0xdb4054890f0772)) (q (w 0x2bfc3d34043801e 0x29c04486d30476 0x4141da8043019a 0x22ac4ad84a100c6) (w 0x165c2de805712f2 0x11bc0948015007a 0x7c0708559000a 0xdec010800f005e))) (q (q (w 0x133c286400586fa 0xc3c01b8282802b 0x7e007824d17ea 0xa017c0051281) (w 0x644bc8a9d0056 0x33bc21e80fc8033 0x16a4422803f113a 0x1bd4378859b0b4a)) (q (w 0x1dfc00880010052 0x64126802f0d1a 0xfcc0078129121e 0x17242ce89e28053) (w 0x1bd42d681bb002a 0x4455800f0de2 0x1d443bf85ad0e8e 0x5c5464015801e))))) (q (q (q (q (w 0x2b4c00a889b11fe 0xa1401780290252 0x81c15a87a8802b 0x243c455824d0966) (w 0x4a40178015076a 0xdec00780290b5a 0xd3c6728522802b 0x37401181190062)) (q (w 0x5e199805903ea 0x27dc69b839d0ec5 0xfc48b401f803e 0x44001804b002e) (w 0x49c487824d0032 0x543bf8005153a 0x6600781290d16 0x15e400480ad18d5))) (q (q (w 0x1420a80a30042 0x248c00780330ee2 0x3c094801104da 0xc3c07381e68013) (w 0x1d4445082f3182e 0x211400f800f049a 0x3264258880910ca 0x241da87a315de)) (q (w 0x1dfc00086f50de2 0x4a4002868b002a 0xfcc487800f0032 0x31ac63e400986f6) (w 0xccc1dc883701f6 0x248c15b84eb0966 0x1414d80031156 0xbc007800900b2)))) (q (q (q (w 0x243c00781290022 0x161b683f306f6 0x2602c80dd0685 0x20404181e3008d) (w 0x24060881b002e 0x2362004c0dd004a 0x4600788d503ca 0x2ac48b80e91235)) (q (w 0x440a78c3317ce 0x1d4406e85a70012 0x33fc06284f900b2 0x1b7c6628aef0efe) (w 0x22ac34f83b114a6 0x56002800f02ca 0x140b280550005 0x5e00289328007))) (q (q (w 0x38440e3802d0029 0x5c05081290762 0xe45580030016 0x7a4051811313b1) (w 0x1b4c1eb8923002b 0x108c3d1841f060a 0x2840dc877f0766 0x6600188ab002e)) (q (w 0x5a00fce110251 0x22ac0018019069a 0x31ac5dc805c8007 0x3842ac807b020a) (w 0x19200cc10b00ae 0x182011c05700a2 0x30d400e810f004a 0x3743b880170216)))))) (q (q (q (q (q (w 0xec400f401d800a 0x7e00b81c7003a 0x1c343c2866314c5 0x7c4554029801e) (w 0x7c0138016803f 0x1b4c1828014804f 0x2b4c3d48423113a 0x7c0e080b70b5a)) (q (w 0x1df200ac027002e 0x225c02d80230da6 0x541d781c11c22 0x8e0138017003e) (w 0xc4426581dd13c5 0x182409187810612 0x22845688c9b0846 0x9c0e085ad0046))) (q (q (w 0x5c00f8015075e 0x4450888d0802b 0x46007869f0e96 0x1b7c6128c1f04b9) (w 0x1fe45e6832d0f4a 0x331448b89390f0a 0x3c3a58c331c22 0x1344408808803f)) (q (w 0x20c419787f90f4a 0x79c3f18a630052 0x2ffc126857f10e2 0xe458f820703de) (w 0x29f461981b1003e 0x441868e110c02 0x1d2c662800b0d3e 0x16406e85a709f2)))) (q (q (q (w 0x241d88003005a 0x5c00e801503ea 0x89448b4009801e 0x11840e180bc8017) (w 0x32643a5891b11fe 0x4600786890766 0x241c00ec2a5012d 0x66c0a58ab70b66)) (q (w 0xdbc0e7800b0022 0xecc64c846d0676 0xc00c81eb079e 0x3c00b8009002a) (w 0x28ac1a480a28017 0x19a2008c003106e 0x16cc3f18abf048e 0x66c072818d0fd2))) (q (q (w 0x24e461d8313074e 0x326400188d5122e 0x1d2c21181eb05c6 0x1a7c00b83b30372) (w 0x16cc00e401f801e 0x234446c819b156e 0x7600783b31932 0x7dc405835101e9)) (q (w 0x46c07887e90162 0xe41898a87068e 0x4400f801d1876 0xf3c171800b0d3e) (w 0x1641d9842303d6 0x240dc80250e96 0x11b419d810b002e 0x3c00180150032))))) (q (q (q (q (w 0x22ac00b8009069a 0x240e580168013 0x25e2005c2850013 0x17ec00540098012) (w 0x31aa005c129002e 0x460778041023a 0xa6a005c00b1155 0x441b9846d0676)) (q (w 0x3c00580030012 0x434001c0170396 0x1b7c2d4833c8013 0x118418f89068017) (w 0x1e9401d859706e2 0xbbc01480130cda 0x278c64581ef0496 0x240078003006a))) (q (q (w 0x180404681410fe2 0x326c6628c910016 0xc340a781b50762 0x3c345874b00aa) (w 0x28c00d88fe8013 0x3914648878106e2 0x2b4c5778a450f4a 0x242d681c10766)) (q (w 0x3c06b8129002e 0xa004c9790006 0x26004800b8706 0x294c5778c99000d) (w 0x15741a580711c12 0x35c051874b0012 0x397c0078003000a 0x5c06b83710146)))) (q (q (q (w 0x1b4c15340058006 0x2941b880a711fe 0x2d4c00683dd14a6 0xec413c89bd0166) (w 0x90c2ae80c518fe 0x9b4004803501ae 0xc0078be7061a 0x160948017000a)) (q (w 0xdc400b800b0709 0x1e00180d70146 0x57c141807701f1 0x31fc0c18001049a) (w 0x10cc007830d0d16 0x4a41d88e11198a 0x5c00280070006 0x400589788003))) (w 0x42 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h56 h58 h64 h90 h92 h120 h126 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478386 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z843 65),Z1589,Z2444⟩,⟨⟨(R u7 Z344 7),Z3767,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z994 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),Z2647⟩,⟨⟨Z535,Z4035,Z535,Z535⟩,(R u71 Z1174 71),Z2135,(R (R Z2855 u103 103) u120 120)⟩,⟨(R u7 Z710 7),(R u92 (R u90 Z1435 90) 92),(R Z2299 u173 173),(R u62 (R u57 Z3110 57) 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,(R u65 Z67 65),(R u65 Z67 65)⟩,Z891,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2488⟩,⟨⟨(R Z410 u137 137),Z3948,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1060,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2687⟩,⟨⟨(R u92 Z582 92),Z4060,(R u92 Z582 92),(R u92 Z582 92)⟩,(R Z1231 u120 120),Z2167,(R u121 Z2933 121)⟩,⟨(R u71 Z746 71),Z1499,(R u62 Z2339 62),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z182,Z3602,Z182,Z182⟩,Z917,(R Z1734 u33 33),Z2547⟩,⟨⟨(R Z464 u26 26),Z3973,(R Z464 u26 26),(R Z464 u26 26)⟩,(R Z1100 u150 150),(R u101 Z1939 101),(R Z2722 u181 181)⟩,⟨⟨(R Z646 u69 69),(R (R Z4110 u56 56) u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u121 Z1280 121),Z2221,(R u121 Z2980 121)⟩,⟨Z774,(R u90 Z1532 90),Z2370,Z3246⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3661,(R Z296 u69 69),(R Z296 u69 69)⟩,Z954,Z1773,Z2600⟩,⟨⟨Z493,(R (R Z3995 u56 56) u120 120),Z493,Z493⟩,(R u7 Z1135 7),(R u57 Z2070 57),(R Z2776 u56 56)⟩,⟨⟨Z680,Z4147,Z680,Z680⟩,(R (R Z1365 u28 28) u155 155),Z2264,(R u121 Z3028 121)⟩,⟨Z798,Z1563,(R Z2406 u39 39),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z856 65),Z1594,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z364 71),Z3823,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1025,Z1850,Z2655⟩,⟨⟨(R Z544 u67 67),Z4043,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1184,(R (R Z2142 u58 58) u170 170),(R u57 Z2921 57)⟩,⟨(R u7 Z719 7),(R Z1469 u157 157),(R u101 Z2311 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z87,Z3501,Z87,Z87⟩,Z897,(R u92 Z1649 92),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z424 65),Z3955,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1075 u69 69),(R u37 Z1908 37),(R Z2695 u120 120)⟩,⟨⟨Z594,Z4070,Z594,Z594⟩,(R u57 Z1250 57),Z2185,(R u121 Z2937 121)⟩,⟨Z754,(R u62 Z1504 62),(R u62 Z2343 62),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3610,(R Z192 u67 67),(R Z192 u67 67)⟩,Z922,Z1750,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u90 Z472 90),Z3977,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1108,Z2011,(R u101 Z2736 101)⟩,⟨⟨Z655,Z4133,Z655,Z655⟩,(R u92 (R u90 Z1326 90) 92),Z2252,(R u57 Z3000 57)⟩,⟨Z778,Z1540,(R Z2380 u126 126),Z3260⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3668,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z966 u67 67),Z1799,(R Z2616 u179 179)⟩,⟨⟨Z500,Z4001,Z500,Z500⟩,(R u7 Z1145 7),(R Z2086 u33 33),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨Z686,Z4152,Z686,Z686⟩,(R u92 Z1375 92),Z2269,(R u121 Z3039 121)⟩,⟨Z802,Z1568,Z2414,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3443,(R u1 Z37 1),(R u1 Z37 1)⟩,Z868,Z1600,Z2468⟩,⟨⟨(R u71 Z369 71),Z3866,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1046 u5 5),Z1867,Z2662⟩,⟨⟨Z548,Z4047,Z548,Z548⟩,Z1196,Z2148,(R u57 Z2925 57)⟩,⟨(R u7 Z725 7),(R Z1473 u157 157),(R u101 Z2320 101),(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z157,Z3519,Z157,Z157⟩,(R u90 Z904 90),Z1712,(R u121 Z2516 121)⟩,⟨⟨Z441,Z3960,Z441,Z441⟩,Z1083,(R u37 Z1913 37),Z2700⟩,⟨⟨Z626,Z4074,Z626,Z626⟩,(R u121 (R u90 Z1265 90) 121),(R (R Z2194 u44 44) u171 171),(R u121 Z2941 121)⟩,⟨Z764,(R u62 Z1515 62),(R u62 Z2348 62),Z3231⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3633,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z938 u3 3),Z1754,Z2570⟩,⟨⟨Z479,Z3983,Z479,Z479⟩,Z1123,(R (R Z2034 u39 39) u56 56),Z2748⟩,⟨⟨Z664,Z4137,Z664,Z664⟩,Z1341,Z2256,(R u57 Z3010 57)⟩,⟨Z785,Z1554,Z2386,Z3296⟩⟩,⟨⟨⟨Z334,Z3696,Z334,Z334⟩,Z973,Z1818,Z2626⟩,⟨⟨(R Z514 u3 3),Z4009,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1158 71),(R u121 Z2102 121),Z2817⟩,⟨⟨Z694,Z4157,Z694,Z694⟩,(R u92 (R u90 Z1423 90) 92),Z2275,Z3052⟩,⟨Z811,Z1577,Z2424,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3469,(R u1 Z41 1),(R u1 Z41 1)⟩,Z880,Z1609,Z2484⟩,⟨⟨(R u1 Z389 1),Z3941,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1051,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2676⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4056,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1209,Z2161,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z739 71),Z1495,Z2330,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z161,Z3545,Z161,Z161⟩,(R u90 Z908 90),Z1727,(R u121 Z2529 121)⟩,⟨⟨Z453,Z3965,Z453,Z453⟩,Z1094,(R u101 Z1935 101),(R u37 Z2712 37)⟩,⟨⟨Z632,Z4106,Z632,Z632⟩,(R u121 Z1274 121),Z2217,(R u121 Z2945 121)⟩,⟨Z770,(R u90 Z1527 90),Z2359,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z288,Z3644,Z288,Z288⟩,Z944,(R Z1760 u97 97),Z2591⟩,⟨⟨(R u90 Z483 90),Z3991,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1127,Z2055,(R u62 Z2762 62)⟩,⟨⟨(R Z674 u142 142),Z4142,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1358,Z2260,(R u57 Z3014 57)⟩,⟨Z791,Z1558,Z2394,(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3753,(R u7 Z340 7),(R u7 Z340 7)⟩,Z982,Z1831,Z2643⟩,⟨⟨Z523,(R (R Z4013 u56 56) u120 120),Z523,Z523⟩,(R u71 Z1167 71),Z2117,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z702,(R (R Z4162 u56 56) u120 120),Z702,Z702⟩,(R u92 (R u90 Z1431 90) 92),(R u37 Z2285 37),(R u92 Z3098 92)⟩,⟨(R u1 Z827 1),Z1582,(R Z2434 u103 103),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z847 65),Z1590,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z360 u136 136),Z3816,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z995 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),Z2649⟩,⟨⟨Z538,Z4038,Z538,Z538⟩,(R u71 Z1175 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2856 u103 103) u120 120)⟩,⟨(R u7 Z713 7),(R u92 (R u90 Z1436 90) 92),(R u101 Z2304 101),(R u62 (R u57 Z3111 57) 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u90 Z892 90),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z415 65),Z3951,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1067,Z1905,Z2688⟩,⟨⟨(R u92 Z588 92),(R (R Z4061 u56 56) u120 120),(R u92 Z588 92),(R u92 Z588 92)⟩,(R Z1233 u120 120),Z2168,(R u121 Z2934 121)⟩,⟨(R u71 Z748 71),Z1500,Z2340,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨Z185,Z3604,Z185,Z185⟩,Z918,(R Z1735 u33 33),Z2551⟩,⟨⟨Z467,Z3974,Z467,Z467⟩,(R Z1101 u150 150),(R u101 Z1940 101),(R u101 Z2729 101)⟩,⟨⟨(R Z647 u69 69),Z4111,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 (R u90 Z1315 90) 92),Z2222,(R u121 (R u90 Z2981 90) 121)⟩,⟨Z775,Z1534,Z2373,Z3247⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3663,(R u7 Z304 7),(R u7 Z304 7)⟩,Z958,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2606⟩,⟨⟨Z496,Z3996,Z496,Z496⟩,(R u7 Z1137 7),(R u57 Z2074 57),Z2786⟩,⟨⟨Z681,Z4148,Z681,Z681⟩,(R (R Z1366 u28 28) u155 155),Z2265,(R u121 Z3036 121)⟩,⟨Z799,Z1564,(R Z2408 u39 39),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,Z859,Z1595,Z2464⟩,⟨⟨(R u71 Z365 71),Z3824,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1028,Z1852,Z2656⟩,⟨⟨(R Z545 u67 67),Z4044,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1187,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2922 57)⟩,⟨(R u7 Z720 7),(R Z1470 u157 157),(R u101 Z2313 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z141,Z3503,Z141,Z141⟩,(R u90 Z899 90),(R u92 Z1650 92),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z3956 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1076,(R u37 Z1910 37),(R Z2696 u120 120)⟩,⟨⟨Z599,Z4071,Z599,Z599⟩,(R u57 Z1251 57),Z2188,(R u121 Z2938 121)⟩,⟨Z758,(R u62 Z1509 62),Z2344,Z3211⟩⟩,⟨⟨⟨Z247,Z3611,Z247,Z247⟩,Z924,Z1751,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,Z1109,Z2022,(R u101 Z2738 101)⟩,⟨⟨Z656,Z4134,Z656,Z656⟩,(R u92 (R u90 Z1328 90) 92),Z2253,(R u57 Z3001 57)⟩,⟨Z779,(R u90 Z1543 90),Z2382,Z3261⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3670,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z968 u67 67),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2618 u179 179)⟩,⟨⟨Z503,Z4002,Z503,Z503⟩,(R u7 Z1146 7),(R u121 Z2093 121),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z687,Z4153,Z687,Z687⟩,Z1393,Z2270,(R u121 Z3040 121)⟩,⟨Z804,Z1569,Z2415,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3445,(R u1 Z38 1),(R u1 Z38 1)⟩,Z871,Z1604,Z2480⟩,⟨⟨(R u71 Z370 71),Z3868,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1047 u5 5),Z1870,Z2663⟩,⟨⟨Z551,Z4049,Z551,Z551⟩,Z1199,Z2152,(R u57 Z2926 57)⟩,⟨(R Z728 u143 143),Z1487,(R u101 Z2322 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z158,Z3522,Z158,Z158⟩,(R u90 Z905 90),Z1723,(R u121 Z2519 121)⟩,⟨⟨Z444,Z3961,Z444,Z444⟩,Z1087,(R u37 Z1915 37),(R u37 Z2703 37)⟩,⟨⟨Z628,(R (R Z4075 u56 56) u120 120),Z628,Z628⟩,(R u121 (R u90 Z1268 90) 121),(R (R Z2195 u44 44) u171 171),(R u121 Z2942 121)⟩,⟨Z765,(R u62 Z1516 62),(R u62 Z2349 62),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨Z284,Z3635,Z284,Z284⟩,(R Z940 u3 3),Z1755,Z2588⟩,⟨⟨(R u90 Z480 90),Z3984,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1124,(R (R Z2035 u39 39) u56 56),Z2753⟩,⟨⟨Z665,Z4139,Z665,Z665⟩,Z1352,Z2257,(R u57 Z3011 57)⟩,⟨Z787,Z1555,Z2388,Z3300⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3701,(R u7 Z336 7),(R u7 Z336 7)⟩,Z976,Z1819,Z2632⟩,⟨⟨(R Z515 u3 3),Z4010,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1161 71),(R u121 Z2106 121),Z2821⟩,⟨⟨Z699,(R (R Z4158 u56 56) u120 120),Z699,Z699⟩,(R u92 (R u90 Z1424 90) 92),(R u37 Z2278 37),(R u92 Z3085 92)⟩,⟨(R u1 Z814 1),Z1578,Z2427,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3470,(R u1 Z43 1),(R u1 Z43 1)⟩,Z883,Z1614,Z2485⟩,⟨⟨(R u1 Z398 1),Z3943,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1054,(R u101 Z1891 101),Z2677⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4057,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1210,Z2164,(R u121 Z2930 121)⟩,⟨(R u71 Z740 71),Z1496,(R u62 Z2332 62),(R Z3155 u126 126)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3546,(R Z163 u3 3),(R Z163 u3 3)⟩,Z909,Z1728,(R u121 Z2532 121)⟩,⟨⟨Z455,Z3968,Z455,Z455⟩,(R Z1097 u150 150),(R u101 Z1936 101),(R u37 Z2714 37)⟩,⟨⟨Z635,Z4107,Z635,Z635⟩,(R u121 Z1276 121),Z2218,(R u121 Z2974 121)⟩,⟨Z771,Z1528,Z2362,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z290,Z3645,Z290,Z290⟩,Z945,(R Z1761 u97 97),Z2592⟩,⟨⟨Z484,Z3992,Z484,Z484⟩,Z1128,(R (R Z2060 u103 103) u120 120),(R u62 Z2770 62)⟩,⟨⟨(R Z675 u142 142),(R (R Z4143 u56 56) u120 120),(R Z675 u142 142),(R Z675 u142 142)⟩,(R (R Z1362 u28 28) u155 155),Z2261,(R u57 Z3015 57)⟩,⟨Z794,Z1559,Z2398,Z3317⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3754,(R u7 Z341 7),(R u7 Z341 7)⟩,Z989,Z1837,Z2644⟩,⟨⟨Z529,Z4014,Z529,Z529⟩,(R u71 Z1169 71),Z2122,(R (R Z2831 u39 39) u56 56)⟩,⟨⟨Z703,(R (R Z4164 u56 56) u120 120),Z703,Z703⟩,(R u92 (R u90 Z1432 90) 92),(R u37 Z2287 37),Z3099⟩,⟨(R u1 Z828 1),Z1583,Z2435,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3390,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z849 65),Z1591,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z362 71),Z3820,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z996 u28 28) u148 148),Z1846,Z2650⟩,⟨⟨(R Z540 u67 67),Z4041,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1182,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2919 57)⟩,⟨(R u7 Z714 7),(R u92 Z1445 92),(R u101 Z2307 101),(R u62 (R u57 Z3112 57) 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,(R u92 Z1637 92),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z418 65),Z3952,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1072 u69 69),(R u37 Z1906 37),Z2689⟩,⟨⟨(R u92 Z591 92),Z4064,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1235,Z2169,(R u121 Z2935 121)⟩,⟨(R u71 Z749 71),Z1502,(R u62 Z2341 62),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3606,(R Z188 u67 67),(R Z188 u67 67)⟩,Z919,(R Z1737 u33 33),Z2560⟩,⟨⟨(R u90 Z469 90),Z3975,(R u90 Z469 90),(R u90 Z469 90)⟩,(R Z1102 u150 150),(R u101 Z1941 101),(R u101 Z2732 101)⟩,⟨⟨(R Z651 u69 69),Z4113,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 (R u90 Z1316 90) 92),Z2250,(R u121 (R u90 Z2982 90) 121)⟩,⟨Z776,(R u90 Z1537 90),(R Z2376 u126 126),Z3258⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3665,(R u7 Z305 7),(R u7 Z305 7)⟩,Z961,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2613⟩,⟨⟨Z497,Z3998,Z497,Z497⟩,(R u7 Z1139 7),(R u57 Z2076 57),Z2798⟩,⟨⟨Z682,(R (R Z4149 u56 56) u120 120),Z682,Z682⟩,(R u92 Z1372 92),Z2266,(R u121 Z3037 121)⟩,⟨Z800,Z1565,Z2409,Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3427,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z864,Z1597,Z2465⟩,⟨⟨(R u71 Z366 71),Z3825,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1034,Z1864,Z2657⟩,⟨⟨Z546,Z4045,Z546,Z546⟩,Z1193,Z2144,(R u57 Z2923 57)⟩,⟨(R u7 Z722 7),(R Z1471 u157 157),(R u101 Z2316 101),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z155,Z3505,Z155,Z155⟩,(R u90 Z901 90),(R u92 Z1651 92),(R u57 Z2506 57)⟩,⟨⟨Z436,Z3957,Z436,Z436⟩,Z1080,(R u37 Z1911 37),(R Z2698 u120 120)⟩,⟨⟨(R Z621 u5 5),Z4072,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1253 57),(R (R Z2191 u44 44) u171 171),(R u121 Z2939 121)⟩,⟨Z759,(R u62 Z1510 62),(R u62 Z2345 62),Z3225⟩⟩,⟨⟨⟨Z267,Z3613,Z267,Z267⟩,Z926,Z1752,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u90 Z476 90),Z3980,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1112,Z2026,(R u101 Z2742 101)⟩,⟨⟨Z658,Z4135,Z658,Z658⟩,(R u92 (R u90 Z1329 90) 92),Z2254,(R u57 Z3002 57)⟩,⟨Z780,(R Z1550 u126 126),Z2383,Z3262⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3689,(R u71 Z330 71),(R u71 Z330 71)⟩,Z970,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2619 u179 179)⟩,⟨⟨Z509,Z4005,Z509,Z509⟩,(R u7 Z1148 7),(R u121 Z2096 121),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z688,(R (R Z4154 u56 56) u120 120),Z688,Z688⟩,(R u92 (R u90 Z1421 90) 92),Z2273,(R u121 Z3041 121)⟩,⟨Z805,Z1571,Z2418,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3446,(R u1 Z39 1),(R u1 Z39 1)⟩,Z876,Z1606,Z2482⟩,⟨⟨Z386,Z3939,Z386,Z386⟩,(R Z1049 u5 5),(R u37 Z1875 37),Z2667⟩,⟨⟨Z557,Z4050,Z557,Z557⟩,(R Z1205 u56 56),Z2154,(R u57 Z2927 57)⟩,⟨(R u71 Z733 71),Z1490,Z2325,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z159,Z3524,Z159,Z159⟩,Z906,Z1724,(R u121 Z2523 121)⟩,⟨⟨Z447,Z3963,Z447,Z447⟩,Z1089,(R u101 Z1932 101),(R u37 Z2706 37)⟩,⟨⟨Z629,Z4076,Z629,Z629⟩,(R u121 (R u90 Z1270 90) 121),Z2198,(R u121 Z2943 121)⟩,⟨Z768,(R u62 Z1520 62),Z2351,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨Z285,Z3639,Z285,Z285⟩,(R Z942 u3 3),Z1756,Z2589⟩,⟨⟨Z481,Z3987,Z481,Z481⟩,Z1125,Z2048,(R u62 Z2758 62)⟩,⟨⟨Z668,Z4140,Z668,Z668⟩,Z1353,Z2258,(R u57 Z3012 57)⟩,⟨Z788,Z1556,Z2389,(R (R Z3312 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3746,(R u7 Z338 7),(R u7 Z338 7)⟩,Z977,Z1822,Z2641⟩,⟨⟨(R Z519 u3 3),Z4011,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1163 71),(R u121 Z2109 121),Z2824⟩,⟨⟨Z700,Z4159,Z700,Z700⟩,(R u92 Z1426 92),(R u37 Z2281 37),(R u92 Z3096 92)⟩,⟨(R u1 Z823 1),Z1579,(R Z2430 u103 103),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3475,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z885 u26 26),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2486⟩,⟨⟨(R u1 Z401 1),Z3944,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1056,(R u101 Z1892 101),Z2681⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4058,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1220,Z2165,(R u121 Z2931 121)⟩,⟨(R u71 Z742 71),Z1497,Z2333,(R u62 Z3166 62)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3550,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u90 Z910 90),Z1729,(R Z2537 u97 97)⟩,⟨⟨Z458,Z3971,Z458,Z458⟩,(R Z1098 u150 150),(R u101 Z1937 101),(R u37 Z2716 37)⟩,⟨⟨Z637,Z4108,Z637,Z637⟩,(R u121 Z1277 121),Z2219,(R u121 Z2975 121)⟩,⟨Z772,Z1529,Z2366,Z3239⟩⟩,⟨⟨⟨Z293,Z3647,Z293,Z293⟩,Z947,(R Z1763 u97 97),Z2593⟩,⟨⟨(R u90 Z485 90),Z3993,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1129,Z2064,(R u62 Z2771 62)⟩,⟨⟨(R Z676 u142 142),Z4144,(R Z676 u142 142),(R Z676 u142 142)⟩,(R (R Z1363 u28 28) u155 155),Z2262,(R u121 Z3026 121)⟩,⟨Z795,Z1560,Z2401,Z3318⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3756,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z991 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2645⟩,⟨⟨Z531,Z4016,Z531,Z531⟩,(R u71 Z1171 71),Z2124,Z2843⟩,⟨⟨Z704,Z4166,Z704,Z704⟩,(R u92 (R u90 Z1433 90) 92),(R u37 Z2290 37),Z3105⟩,⟨(R Z833 u145 145),Z1586,Z2437,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z853 65),Z1592,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z363 71),Z3821,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1023,Z1847,Z2651⟩,⟨⟨(R Z541 u67 67),Z4042,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1183,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2920 57)⟩,⟨(R u7 Z716 7),Z1447,(R u101 Z2310 101),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 Z895 90),(R u92 Z1644 92),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z422 65),Z3954,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1073 u69 69),(R u37 Z1907 37),Z2693⟩,⟨⟨(R u92 Z592 92),Z4067,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u57 Z1248 57),Z2170,(R u121 Z2936 121)⟩,⟨(R u71 Z751 71),Z1503,Z2342,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3608,(R Z191 u67 67),(R Z191 u67 67)⟩,Z921,Z1749,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z470,(R (R Z3976 u56 56) u120 120),Z470,Z470⟩,Z1106,Z1957,(R u101 Z2734 101)⟩,⟨⟨Z652,Z4132,Z652,Z652⟩,(R u92 (R u90 Z1325 90) 92),Z2251,Z2999⟩,⟨Z777,(R u90 Z1538 90),(R Z2379 u126 126),Z3259⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3666,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z964 u67 67),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2615 u179 179)⟩,⟨⟨Z499,Z4000,Z499,Z499⟩,(R u7 Z1143 7),(R u57 Z2080 57),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z683,Z4150,Z683,Z683⟩,(R u92 Z1373 92),Z2267,(R u121 Z3038 121)⟩,⟨Z801,Z1566,Z2411,Z3324⟩⟩⟩,⟨⟨⟨⟨Z35,Z3430,Z35,Z35⟩,Z865,Z1598,Z2467⟩,⟨⟨(R u71 Z368 71),Z3854,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1041,Z1866,Z2661⟩,⟨⟨Z547,(R (R Z4046 u56 56) u120 120),Z547,Z547⟩,Z1194,Z2145,(R u57 Z2924 57)⟩,⟨(R u7 Z723 7),(R Z1472 u157 157),(R u101 Z2317 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z156,Z3506,Z156,Z156⟩,Z902,Z1656,(R Z2511 u33 33)⟩,⟨⟨Z440,Z3959,Z440,Z440⟩,Z1081,(R u37 Z1912 37),(R Z2699 u120 120)⟩,⟨⟨(R Z625 u5 5),Z4073,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1254 57),(R (R Z2193 u44 44) u171 171),(R u121 Z2940 121)⟩,⟨Z761,Z1514,(R u62 Z2346 62),Z3226⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3632,(R Z269 u5 5),(R Z269 u5 5)⟩,Z935,Z1753,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u90 Z478 90),Z3982,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1121,Z2029,(R u101 Z2745 101)⟩,⟨⟨Z663,(R (R Z4136 u56 56) u120 120),Z663,Z663⟩,(R u90 Z1339 90),Z2255,(R u57 Z3003 57)⟩,⟨Z782,Z1553,Z2385,Z3263⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3690,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z971,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2623⟩,⟨⟨Z512,Z4008,Z512,Z512⟩,(R u7 Z1149 7),(R u121 Z2100 121),Z2806⟩,⟨⟨Z689,Z4155,Z689,Z689⟩,(R u92 (R u90 Z1422 90) 92),Z2274,Z3050⟩,⟨Z809,Z1572,Z2420,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3449,(R u1 Z40 1),(R u1 Z40 1)⟩,Z877,Z1608,Z2483⟩,⟨⟨Z387,Z3940,Z387,Z387⟩,Z1050,(R u37 Z1885 37),Z2675⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4053,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R Z1206 u56 56),Z2156,(R u57 Z2928 57)⟩,⟨(R u71 Z736 71),Z1494,Z2329,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z160,Z3525,Z160,Z160⟩,(R u90 Z907 90),Z1726,(R u121 Z2525 121)⟩,⟨⟨Z451,Z3964,Z451,Z451⟩,Z1091,(R u101 Z1934 101),(R u37 Z2710 37)⟩,⟨⟨Z631,Z4105,Z631,Z631⟩,(R u121 (R u90 Z1271 90) 121),Z2203,(R u121 Z2944 121)⟩,⟨Z769,(R Z1521 u26 26),Z2356,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z287,Z3641,Z287,Z287⟩,(R Z943 u3 3),Z1758,Z2590⟩,⟨⟨(R u90 Z482 90),Z3990,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1126,Z2052,Z2760⟩,⟨⟨Z671,Z4141,Z671,Z671⟩,Z1355,Z2259,(R u57 Z3013 57)⟩,⟨Z790,Z1557,Z2392,(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3752,(R u7 Z339 7),(R u7 Z339 7)⟩,Z980,Z1825,Z2642⟩,⟨⟨Z520,Z4012,Z520,Z520⟩,(R u71 Z1165 71),(R Z2112 u97 97),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z701,Z4161,Z701,Z701⟩,(R u92 Z1429 92),(R u37 Z2284 37),(R u92 Z3097 92)⟩,⟨(R u1 Z825 1),Z1581,(R Z2432 u103 103),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z889 u26 26),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2487⟩,⟨⟨(R u1 Z402 1),Z3945,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1058,(R u101 Z1901 101),Z2682⟩,⟨⟨Z573,Z4059,Z573,Z573⟩,Z1222,Z2166,(R u121 Z2932 121)⟩,⟨(R u71 Z745 71),Z1498,(R u62 Z2335 62),(R u62 Z3178 62)⟩⟩,⟨⟨⟨Z179,Z3599,Z179,Z179⟩,Z913,Z1732,Z2541⟩,⟨⟨(R Z461 u26 26),Z3972,(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1099 u150 150),(R u101 Z1938 101),(R u37 Z2719 37)⟩,⟨⟨Z644,Z4109,Z644,Z644⟩,(R u121 Z1279 121),Z2220,(R u121 (R u90 Z2976 90) 121)⟩,⟨Z773,(R u90 Z1531 90),Z2368,Z3245⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3651,(R Z295 u69 69),(R Z295 u69 69)⟩,Z952,Z1765,Z2594⟩,⟨⟨(R u90 Z486 90),Z3994,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u7 Z1132 7),(R u57 Z2067 57),(R u62 Z2773 62)⟩,⟨⟨Z679,Z4146,Z679,Z679⟩,(R (R Z1364 u28 28) u155 155),Z2263,(R u121 Z3027 121)⟩,⟨Z797,Z1562,(R Z2404 u39 39),Z3319⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3757,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z992 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),Z2646⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,(R u71 Z1172 71),Z2126,Z2850⟩,⟨(R u7 Z707 7),(R u92 (R u90 Z1434 90) 92),(R u37 Z2291 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u65 Z840 65),Z1588,Z2439,Z3385⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
