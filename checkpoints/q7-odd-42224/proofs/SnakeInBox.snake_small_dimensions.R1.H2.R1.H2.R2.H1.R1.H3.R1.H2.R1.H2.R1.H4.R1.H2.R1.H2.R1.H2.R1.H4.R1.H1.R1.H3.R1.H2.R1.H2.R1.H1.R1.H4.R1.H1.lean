import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (lf 1400875) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 11879456905) (lf 100067101294636) (lf 11879456905) (lf 11879456905)) (lf 132504104607889) (lf 136904298930329) (lf 140203706269886)) (node (node (lf 51129237020685) (lf 117661166649416) (lf 51129237020685) (lf 51129237020685)) (lf 139101174472861) (lf 123710025212065) (lf 3424553)) (node (lf 2886000675) (lf 15369576645) (lf 136904835915977) (lf 3539297))) (node (node (node (lf 1368199) (lf 100065759117336) (lf 1368199) (lf 1368199)) (lf 90671650296583557193433100) (lf 14832836805) (lf 111225898279995991999184976)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 11437260579666835849238) (lf 68725987057693) (lf 70926620958785)) (node (node (lf 86441664369572614550798358) (lf 16107044943) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148527) (lf 128658297356450) (lf 3359035)) (node (lf 11342749859) (lf 99135754527527676485877828) (lf 1925227) (lf 3408241))) (node (node (node (lf 900812294115631238) (lf 94568469331996) (lf 900812294115631238) (lf 900812294115631238)) (lf 16040468655) (lf 999917878962077846) (lf 991333)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 139103053652125) (lf 3383707)) (node (node (lf 53330676293663) (lf 126458870415456) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309471) (lf 13208364209916567142438) (lf 3211591)) (node (lf 88859811084653856798556166) (lf 876623) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 1302663) (lf 94569274638376) (lf 1302663) (lf 1302663)) (lf 35737416572945) (lf 14564384969) (lf 16980345020)) (node (node (lf 972865490711117960) (lf 131954281152576) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738221912093) (lf 140202699612319) (lf 3424537)) (node (node (lf 88521223381137) (lf 139654083887216) (lf 88521223381137) (lf 88521223381137)) (lf 96718788228421268019740704) (lf 57731273269289) (lf 3408215)) (node (lf 89462576903014139050622984) (lf 15906513101) (lf 132507057823917) (lf 11275395112)))) (node (node (node (node (lf 1409359877) (lf 15436144742) (lf 1409359877) (lf 1409359877)) (lf 58827831877675) (lf 62127843385361) (lf 110620845065368920025317422)) (node (node (lf 14027202705) (lf 11543371820) (lf 14027202705) (lf 14027202705)) (lf 12684927125) (lf 6241869851) (lf 70927023808609)) (node (node (lf 85837127663781805736280076) (lf 131954818023496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100905906333) (lf 1013431976714764496) (lf 3162411)) (node (lf 1351843) (lf 56630687899719) (lf 132506789388457) (lf 3408231))) (node (node (node (lf 40133852209157) (lf 109961363914776) (lf 40133852209157) (lf 40133852209157)) (lf 97318390292645) (lf 14765719700) (lf 111225898279994892218925104)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 12752183446) (lf 123709890977949) (lf 3187075)) (node (node (lf 14966595743) (lf 16912449615) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 15369543845) (lf 3350935)) (node (lf 15369314469) (lf 128106595147973) (lf 1630363545496281130) (lf 3506545))) (node (node (node (lf 24740957888517) (lf 10469531676) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 1777753) (lf 13872528070709319761976)) (node (node (lf 84628054252200188107210772) (lf 131953878499386) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105016045559963) (lf 53332690034719) (lf 3178765)) (node (node (lf 35736342732817) (lf 139653010145376) (lf 35736342732817) (lf 35736342732817)) (lf 140200551833775) (lf 16040911047) (lf 3424585)) (node (lf 100617059377319) (lf 1925325) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 1695919) (lf 11274838056) (lf 1695919) (lf 1695919)) (lf 97318524526761) (lf 136904298930391) (lf 69826438225983)) (node (node (lf 50031738724379) (lf 13422362691) (lf 50031738724379) (lf 50031738724379)) (lf 12953559227) (lf 9371950412022486253726) (lf 3277083)) (node (lf 123705863938193) (lf 869299194305052832) (lf 66527500738633) (lf 3539287)) (node (lf 89464347826477860678582280) (lf 15906611405) (lf 139104127590605) (lf 12483354682)))) (node (node (node (node (lf 78582687194285503361908741) (lf 16644104312) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102815948431523) (lf 132506252353737) (lf 140203773485287)) (node (node (lf 1220629) (lf 125355869110316) (lf 1220629) (lf 1220629)) (lf 1343636) (lf 14832853147) (lf 70927023611969)) (node (node (lf 8117288054694580748428) (lf 14362001487) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356244527) (lf 1013431976446263456) (lf 3522861)) (node (lf 1351717) (lf 127008023060679) (lf 136905372803273) (lf 3539303))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 1761367) (lf 132507057856689)) (node (node (lf 84023517438318590189256710) (lf 131953610063926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953558553) (lf 15101305037) (lf 3326211)) (node (node (lf 12819095703) (lf 123159664394326) (lf 12819095703) (lf 12819095703)) (lf 106115691405487) (lf 1062977070777794724) (lf 3473729)) (node (lf 30239321546787) (lf 8560262142083443769540) (lf 1958123) (lf 3424633))) (node (node (node (lf 647185) (lf 117658213859356) (lf 647185) (lf 647185)) (lf 35737416622125) (lf 66526426882121) (lf 16712007896)) (node (node (lf 88520954929301) (lf 12885450816) (lf 88520954929301) (lf 88520954929301)) (lf 104466155389082) (lf 105785658223678075989245982) (lf 3244303)) (node (node (lf 53328528744465) (lf 138553766936676) (lf 53328528744465) (lf 53328528744465)) (lf 9371810785588483047582) (lf 66527500755045) (lf 3162443)) (node (lf 6715398561535624495238) (lf 128657491869900) (lf 110016824881924623630630956) (lf 3506559))) (node (node (node (lf 5435957261) (lf 117659019165736) (lf 5435957261) (lf 5435957261)) (lf 132503030849705) (lf 15101272265) (lf 14093889002892771967038)) (node (node (lf 102265185861787) (lf 15301640259) (lf 102265185861787) (lf 102265185861787)) (lf 12685107357) (lf 106390194929471084095537232) (lf 3522847)) (node (lf 123708011454609) (lf 581699) (lf 66528037642281) (lf 3244383)) (node (lf 128104984289445) (lf 778319) (lf 8855504637150434525356) (lf 13422362631)))) (node (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (lf 1417261) (lf 8855446076609906966728) (lf 62129856946225)) (node (node (lf 10537345173) (lf 138550008840236) (lf 10537345173) (lf 10537345173)) (lf 34638307581975) (lf 68725987057755) (lf 70926889525313)) (node (node (lf 2214846487) (lf 15301640271) (lf 2214846487) (lf 2214846487)) (lf 35738356211743) (lf 1876131) (lf 3424567)) (node (lf 55528357437477) (lf 1646665) (lf 9150666052579048063176) (lf 3211631))) (node (node (node (lf 110512261177481) (lf 136349643374616) (lf 110512261177481) (lf 110512261177481)) (lf 7449468971) (lf 1540279456911376406) (lf 1085498367919390896)) (node (node (lf 819742003801809030) (lf 105565599039546) (lf 819742003801809030) (lf 819742003801809030)) (lf 66524279136281) (lf 123709890863261) (lf 3457285)) (node (node (lf 18144022470681) (lf 136353804124246) (lf 18144022470681) (lf 18144022470681)) (lf 106115691372703) (lf 61029808136231) (lf 3178821)) (node (lf 56628540153895) (lf 647245) (lf 62129722712165) (lf 3539321))) (node (node (node (lf 1187975) (lf 131951865233436) (lf 1187975) (lf 1187975)) (lf 62125695672361) (lf 53332287234073) (lf 14020102025498287898684)) (node (node (lf 7969714099905612644488) (lf 117660629778496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311931) (lf 140202833862871) (lf 3522835)) (node (node (lf 123705863954589) (lf 138553901154406) (lf 123705863954589) (lf 123705863954589)) (lf 96716463925156082222497824) (lf 62129454243913) (lf 3457357)) (node (lf 57727112241189) (lf 5167947789) (lf 139104127639781) (lf 10201653272))) (node (node (node (lf 5436088337) (lf 131952670539816) (lf 5436088337) (lf 5436088337)) (lf 106114751766673) (lf 14564270233) (lf 17114710206)) (node (node (lf 18143888236565) (lf 16912449603) (lf 18143888236565) (lf 18143888236565)) (lf 12953559213) (lf 106390194929471083827036192) (lf 3260711)) (node (lf 8265006124671624773776) (lf 55530236715013) (lf 136904835916005) (lf 3440993)) (node (lf 8560081976655523119240) (lf 1827023) (lf 62129856929895) (lf 1695879))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640199) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747504683) (lf 53331750395921) (lf 69826572574767)) (node (node (lf 14026940553) (lf 102266124582956) (lf 14026940553) (lf 14026940553)) (lf 7084346957107568115856) (lf 136903761928345) (lf 70927023841377)) (node (node (lf 51131384569877) (lf 123158724870216) (lf 51131384569877) (lf 51131384569877)) (lf 12684992669) (lf 123710025179297) (lf 3457321)) (node (lf 1306066984232058915) (lf 15369609413) (lf 136904835915945) (lf 3391845))) (node (node (node (lf 1630343) (lf 102264782405656) (lf 1630343) (lf 1630343)) (lf 90673421238059478307651620) (lf 14832836757) (lf 111225898279995991999184944)) (node (node (lf 30238247673875) (lf 109963377180726) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036613654) (lf 12839492372788972978204) (lf 70926084087873)) (node (node (lf 10805829787) (lf 16107823216) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 1876069) (lf 3391803)) (node (lf 11611185315) (lf 99135754527523827993837576) (lf 7449976939) (lf 3441009))) (node (node (node (lf 15944059559941) (lf 100066027552796) (lf 15944059559941) (lf 15944059559941)) (lf 11745452199) (lf 122060287959190) (lf 1024101)) (node (node (lf 48929945346069) (lf 123157785346106) (lf 48929945346069) (lf 48929945346069)) (lf 11584834534455803985946) (lf 1826911) (lf 3178761)) (node (node (lf 18143888220177) (lf 131956428636256) (lf 18143888220177) (lf 18143888220177)) (lf 140200551866551) (lf 16040927463) (lf 3227975)) (node (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 68727060930661) (lf 3441021))) (node (node (node (lf 1433735) (lf 100066832859176) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 16711885015) (lf 139104060407996)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (lf 68723839311917) (lf 140202699579551) (lf 3473689)) (node (node (lf 106113677893785) (lf 138555109113976) (lf 106113677893785) (lf 106113677893785)) (lf 96718788228420168508112928) (lf 66528037642341) (lf 3424599)) (node (lf 89464347826477860678582308) (lf 14832738501) (lf 139104396091597) (lf 11543830572)))) (node (node (node (node (lf 2483101701) (lf 16107044871) (lf 2483101701) (lf 2483101701)) (lf 10994520702001000833058) (lf 62128917192721) (lf 140203907735787)) (node (node (lf 7674638256168252833928) (lf 13892943916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12617810068) (lf 6376087579) (lf 70927023808577)) (node (node (lf 85837127663781805736230924) (lf 136352864600136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9298023808194401632412) (lf 8302034753247350751392) (lf 3195179)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 136904835899593) (lf 3424615))) (node (node (node (lf 22541666230281) (lf 10201194520) (lf 22541666230281) (lf 22541666230281)) (lf 130303739125925) (lf 14497120404) (lf 132507192107241)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 12282282134) (lf 16980353243) (lf 3195139)) (node (node (lf 10671579287) (lf 16913129596) (lf 10671579287) (lf 10671579287)) (lf 69823216672815) (lf 130307766132933) (lf 3375425)) (node (lf 15369347237) (lf 110514274869385) (lf 16040960235) (lf 3539313))) (node (node (node (lf 42334217805837) (lf 109961632350236) (lf 42334217805837) (lf 42334217805837)) (lf 16040452263) (lf 53332287348809) (lf 16712007896)) (node (node (lf 84628054252196339615170568) (lf 136351925076026) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104466222637226) (lf 69825498701911) (lf 3244301)) (node (node (lf 53328528777233) (lf 126459138850916) (lf 53328528777233) (lf 53328528777233)) (lf 140200551833759) (lf 1071984270166769830) (lf 3457353)) (node (lf 127005875314855) (lf 1794255) (lf 68726792429613) (lf 3383707))) (node (node (node (lf 927837191354318982) (lf 109962437656616) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783085) (lf 123709622509721) (lf 1720445434923434078)) (node (node (lf 50029859659795) (lf 1695811) (lf 50029859659795) (lf 50029859659795)) (lf 106115557187741) (lf 1843297) (lf 3391773)) (node (lf 106113677861009) (lf 106115624206496) (lf 66527500738601) (lf 3391835)) (node (lf 89464347826477860678565896) (lf 1695823) (lf 139104127590573) (lf 12885426183)))) (node (node (node (node (lf 1105927) (lf 16912449543) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 123709085524113) (lf 8855513644349823500462)) (node (node (lf 15944596496403) (lf 126455380754476) (lf 15944596496403) (lf 15944596496403)) (lf 12617810068) (lf 14967070875) (lf 70926889590881)) (node (node (lf 8117414157133615890572) (lf 14362992726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356244511) (lf 1013430876934635680) (lf 3457327)) (node (lf 24741763391523) (lf 963883583378350214) (lf 136905372803241) (lf 3178857))) (node (node (node (lf 79791760533807327459983364) (lf 125354526933016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 52232775720983) (lf 1085498367919587536)) (node (node (lf 100615985504407) (lf 136351656640566) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023607) (lf 16980386013) (lf 3350935)) (node (node (lf 14966579351) (lf 125358687682646) (lf 14966579351) (lf 14966579351)) (lf 106115691405471) (lf 1892455) (lf 3506497)) (node (lf 56627600613411) (lf 7969930299079227113608) (lf 16040943787) (lf 3449251))) (node (node (node (lf 647199) (lf 123155772080156) (lf 647199) (lf 647199)) (lf 35737416622121) (lf 48934106505241) (lf 16712007896)) (node (node (lf 119307280507029) (lf 109964048269376) (lf 119307280507029) (lf 119307280507029)) (lf 1548349) (lf 123710025195735) (lf 3326223)) (node (node (lf 53330676293657) (lf 139653278580836) (lf 53330676293657) (lf 53330676293657)) (lf 9371806279240076607646) (lf 57731273498697) (lf 3195211)) (node (lf 8486285992611741450374) (lf 1679437) (lf 110016824881924623227781164) (lf 3539327))) (node (node (node (lf 3288473609) (lf 123156577386536) (lf 3288473609) (lf 3288473609)) (lf 132504104607919) (lf 16711950553) (lf 1720444884026638398)) (node (node (lf 119857371906203) (lf 15435874371) (lf 119857371906203) (lf 119857371906203)) (lf 16980091067) (lf 106389051217826615441096736) (lf 3391779)) (node (lf 7084274890716363292816) (lf 1613893) (lf 62129453998121) (lf 3342687)) (node (lf 128104447385737) (lf 909391) (lf 9298226494919463764140) (lf 13422878792)))) (node (node (node (node (lf 581639) (lf 85772107743256) (lf 581639) (lf 581639)) (lf 26941055131685) (lf 8265082710607389065360) (lf 62129856913489)) (node (node (lf 10537345173) (lf 139649520484396) (lf 10537345173) (lf 10537345173)) (lf 1396149973103861798) (lf 53332555816989) (lf 70926889394241)) (node (node (lf 6375596059) (lf 15302516836) (lf 6375596059) (lf 6375596059)) (lf 69823350956087) (lf 1925351) (lf 3473719)) (node (lf 55528088969221) (lf 44535120453701) (lf 8855486620552901755048) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 138548666662936) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 12617996333166656798742) (lf 1085498367650955440)) (node (node (lf 963857191877664902) (lf 109963645616186) (lf 963857191877664902) (lf 963857191877664902)) (lf 35737953443865) (lf 139103322218653) (lf 3482023)) (node (node (lf 53328528793629) (lf 138552827412566) (lf 53328528793629) (lf 53328528793629)) (lf 140200686117047) (lf 1612349146718330950) (lf 3195205)) (node (lf 30239724199971) (lf 745549) (lf 68727060930667) (lf 3187075))) (node (node (node (lf 1302673) (lf 136349911810076) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 66526963769369) (lf 139104127525053)) (node (node (lf 972865490711134356) (lf 123158187999296) (lf 972865490711134356) (lf 972865490711134356)) (lf 33539064438813) (lf 123710025162911) (lf 3195157)) (node (node (lf 106113677910169) (lf 139653412798566) (lf 106113677910169) (lf 106113677910169)) (lf 96718788228421268288241712) (lf 62129454243881) (lf 3211601)) (node (lf 26940786663433) (lf 100344827939109294114897932) (lf 139104127639725) (lf 10469212167))) (node (node (node (lf 82209907429036952849055752) (lf 136350717116456) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833297) (lf 16711884953) (lf 17114579134)) (node (node (lf 51129505521691) (lf 17046683715) (lf 51129505521691) (lf 51129505521691)) (lf 12953559197) (lf 106390194929469984315408416) (lf 3326247)) (node (lf 8265006124671490523280) (lf 11953940561512800755778) (lf 136905372803303) (lf 3473761)) (node (lf 1044928033423917192) (lf 1958095) (lf 69826572574827) (lf 14362001415))))) (node (node (node (node (node (lf 1335431) (lf 15301927012) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 62128917192777) (lf 69826438324327)) (node (node (lf 11879587985) (lf 105564659515436) (lf 11879587985) (lf 11879587985)) (lf 8855234388183685070992) (lf 9150593986187843141784) (lf 70927023841345)) (node (node (lf 85835946946058649289785356) (lf 125357748158536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 16980091053) (lf 123709890961617) (lf 3506473)) (node (lf 11208532131) (lf 125358017413317) (lf 136905372803301) (lf 3539301))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (lf 90673421238059478307651596) (lf 14765719748) (lf 111225344864161882050265136)) (node (node (lf 47830433718291) (lf 12214460470) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 15101305051) (lf 116061638510497148659695712)) (node (node (lf 10805829783) (lf 16643981391) (lf 10805829783) (lf 10805829783)) (lf 69823216705591) (lf 13134568226422339960868) (lf 3440955)) (node (lf 15369281699) (lf 99135754527527676485877768) (lf 7315742763) (lf 3457393))) (node (node (node (lf 42332338626565) (lf 102265050841116) (lf 42332338626565) (lf 42332338626565)) (lf 12819226795) (lf 118761685827734) (lf 2039929)) (node (node (lf 31337759301641) (lf 125356808634426) (lf 31337759301641) (lf 31337759301641)) (lf 1414164371881812010) (lf 53332690034775) (lf 3211529)) (node (node (lf 35736342732825) (lf 136354475212896) (lf 35736342732825) (lf 35736342732825)) (lf 140200551866543) (lf 15638257863) (lf 3342663)) (node (lf 100616656707747) (lf 1695949) (lf 62129722662957) (lf 3473789))) (node (node (node (lf 1433759) (lf 102265856147496) (lf 1433759) (lf 1433759)) (lf 62125695639569) (lf 14564384921) (lf 139104060407996)) (node (node (lf 32437673631771) (lf 138551351017536) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311901) (lf 8265145767599913156766) (lf 3490073)) (node (node (lf 123705863938201) (lf 139654620758136) (lf 123705863938201) (lf 123705863938201)) (lf 106115624304816) (lf 62129454227529) (lf 3473751)) (node (lf 89464347790445215167578120) (lf 15906480325) (lf 139104396091565) (lf 12214255623)))) (node (node (node (node (lf 4630618117) (lf 16107233392) (lf 4630618117) (lf 4630618117)) (lf 10994736874783114616866) (lf 101553901283135817486237712) (lf 140203907735783)) (node (node (lf 1812111379) (lf 117659287601196) (lf 1812111379) (lf 1812111379)) (lf 1540260) (lf 1558297154291458074) (lf 70927023743073)) (node (node (lf 121506572230805) (lf 138551887888456) (lf 121506572230805) (lf 121506572230805)) (lf 1564735) (lf 1013431976714764448) (lf 3326251)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 136904835899561) (lf 3457383))) (node (node (node (lf 40133852274697) (lf 13892780056) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486564) (lf 14765555860) (lf 132507192107217)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 104465886920854) (lf 14832853149) (lf 3227907)) (node (node (lf 12819095707) (lf 17046683727) (lf 12819095707) (lf 12819095707)) (lf 69823216672799) (lf 130307766132901) (lf 3408193)) (node (lf 1026915284316102818) (lf 128107132035271) (lf 1941739) (lf 3252619))) (node (node (node (lf 9887797112474236461060) (lf 10469629980) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040583343) (lf 66526963769431) (lf 2040040)) (node (node (lf 84628054252200188107210760) (lf 138550948364346) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104466222637210) (lf 53332690001951) (lf 3162383)) (node (node (lf 53330676293661) (lf 131956697071716) (lf 53330676293661) (lf 53330676293661)) (lf 7084410014100092207262) (lf 1908841) (lf 3490121)) (node (lf 127005875298467) (lf 1925327) (lf 59930162339885) (lf 3441023))) (node (node (node (lf 1187857) (lf 11274936360) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 136903762043081) (lf 1720445434923434046)) (node (node (lf 10404368998033204142098) (lf 14362001475) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139101174472891) (lf 53332689952801) (lf 3440927)) (node (lf 123705863905425) (lf 106115489988768) (lf 57731139051561) (lf 3195229)) (node (lf 128104447402149) (lf 663631) (lf 139104127393965) (lf 12886007872)))) (node (node (node (node (lf 73735) (lf 16912539772) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 132505178546321) (lf 9372026984762365821102)) (node (node (lf 15944596496389) (lf 131952938975276) (lf 15944596496389) (lf 15944596496389)) (lf 1499191) (lf 122060556427418) (lf 70926889590849)) (node (node (lf 1302559) (lf 15033172047) (lf 1302559) (lf 1302559)) (lf 69823350956091) (lf 1892581) (lf 3359031)) (node (lf 55528357404707) (lf 1035941177416278150) (lf 132506789159081) (lf 3457387))) (node (node (node (lf 79791760605864921497911300) (lf 126454038577176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 1540282755513507910) (lf 1085498367919587504)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 31339772715033) (lf 15101304989) (lf 3375365)) (node (node (lf 14966841503) (lf 126458199326806) (lf 14966841503) (lf 14966841503)) (lf 140200686117051) (lf 61029942616103) (lf 3522881)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 1925291) (lf 3473785))) (node (node (node (lf 647215) (lf 125354795368476) (lf 647215) (lf 647215)) (lf 35737416605737) (lf 66526426882073) (lf 16712007896)) (node (node (lf 88520954912905) (lf 12885549120) (lf 88520954912905) (lf 88520954912905)) (lf 35738222026797) (lf 140202833862875) (lf 3490065)) (node (node (lf 53330676293649) (lf 131956831289446) (lf 53330676293649) (lf 53330676293649)) (lf 1581121) (lf 57731273498665) (lf 3244363)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 139104396091627) (lf 3244417))) (node (node (node (lf 5435957257) (lf 125355600674856) (lf 5435957257) (lf 5435957257)) (lf 106114751766697) (lf 15101272217) (lf 140203773386943)) (node (node (lf 119859250970779) (lf 16107044931) (lf 119859250970779) (lf 119859250970779)) (lf 139100906021037) (lf 106390194929471084095537184) (lf 3195173)) (node (lf 8264866511433774596240) (lf 55530505183301) (lf 66527500509225) (lf 3375457)) (node (lf 792726454291169416) (lf 1712335) (lf 9298240007367613317292) (lf 1695751)))) (node (node (node (node (lf 1122439) (lf 92369177608216) (lf 1122439) (lf 1122439)) (lf 26941055131661) (lf 8855378520966094717072) (lf 62129722695761)) (node (node (lf 1253525) (lf 102266795671606) (lf 1253525) (lf 1253525)) (lf 1396149973103861782) (lf 68725987057741) (lf 70926621089889)) (node (node (lf 6375596055) (lf 15435874383) (lf 6375596055) (lf 6375596055)) (lf 69823350956079) (lf 1892515) (lf 3506487)) (node (lf 55528357404677) (lf 57729796874311) (lf 9150634525732254580904) (lf 3342703))) (node (node (node (lf 756688309946753158) (lf 139648178307096) (lf 756688309946753158) (lf 756688309946753158)) (lf 91277957943850287122169894) (lf 122610110881943) (lf 1085497268139327664)) (node (node (lf 7896026205551489900678) (lf 12482895930) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524816023593) (lf 16980353229) (lf 3522821)) (node (node (lf 35736342749209) (lf 139652339056726) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117039) (lf 1612349146718330918) (lf 3227973)) (node (lf 56628540137507) (lf 876621) (lf 62129722712109) (lf 3219847))) (node (node (node (lf 1433745) (lf 138548935098396) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 66526426767385) (lf 16980476124)) (node (node (lf 972861642219094152) (lf 125357211287616) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723570860077) (lf 140202833862815) (lf 3326231)) (node (node (lf 123705863954585) (lf 136355548954736) (lf 123705863954585) (lf 123705863954585)) (lf 96718788228421268288241696) (lf 66527500755017) (lf 3244369)) (node (lf 57727649128487) (lf 14027432133) (lf 139104396091621) (lf 10470088732))) (node (node (node (lf 9731940489) (lf 138549740404776) (lf 9731940489) (lf 9731940489)) (lf 106114751733905) (lf 136904298930377) (lf 140203706269886)) (node (node (lf 51129237069845) (lf 13422420040) (lf 51129237069845) (lf 51129237069845)) (lf 16980123837) (lf 123710025212121) (lf 3375401)) (node (lf 1335331) (lf 11953832472922519257092) (lf 132506789404873) (lf 3490145)) (node (lf 1044931881915957384) (lf 1712209) (lf 62129856929839) (lf 14362402902))))) (node (node (node (node (node (lf 1327238) (lf 15435874311) (lf 1327238) (lf 1327238)) (lf 58826892337187) (lf 53331750363153) (lf 69826438291503)) (node (node (lf 14027071633) (lf 109962706092076) (lf 14027071633) (lf 14027071633)) (lf 8855301943827497320592) (lf 1794139) (lf 70927023808625)) (node (node (lf 85837127663781805736280084) (lf 126457259802696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16980091037) (lf 123709890961569) (lf 3522857)) (node (lf 11476967587) (lf 1630279) (lf 132506789388489) (lf 3359079))) (node (node (node (lf 22541666164741) (lf 10201096216) (lf 22541666164741) (lf 22541666164741)) (lf 90673421238059478307602444) (lf 120960776175764) (lf 111225898279995991730552880)) (node (node (lf 30238650343447) (lf 13893025846) (lf 30238650343447) (lf 30238650343447)) (lf 12752183462) (lf 139103322218715) (lf 3162371)) (node (node (lf 12819112095) (lf 16644694136) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 15906709733) (lf 3522875)) (node (lf 11611218085) (lf 114912455614661) (lf 7449960491) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 105563585773596) (lf 24740957921293) (lf 24740957921293)) (lf 16040452267) (lf 122060220711062) (lf 8121032761)) (node (node (lf 84626873552489231146975240) (lf 126456320278586) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1414164371881811994) (lf 69825498701915) (lf 3227913)) (node (node (lf 53328528777241) (lf 138553498501216) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866527) (lf 131407277777095) (lf 3375433)) (node (lf 127004935774371) (lf 1794253) (lf 68727060930637) (lf 3506557))) (node (node (node (lf 1695903) (lf 105564391079976) (lf 1695903) (lf 1695903)) (lf 62126769446929) (lf 123709622509769) (lf 2089087)) (node (node (lf 32437539397651) (lf 139650862661696) (lf 32437539397651) (lf 32437539397651)) (lf 68723570745373) (lf 9371954918371161129118) (lf 3522841)) (node (node (lf 106113677893777) (lf 139654889193596) (lf 106113677893777) (lf 106113677893777)) (lf 106115624304800) (lf 62129454227497) (lf 3490135)) (node (lf 89464347826474012186542088) (lf 13758931085) (lf 132507057627309) (lf 12214919222)))) (node (node (node (node (lf 2483200005) (lf 16643981319) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318601250) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 1234000593027235859) (lf 123156845821996) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1540244) (lf 14967087323) (lf 70927023743041)) (node (node (lf 103914654638229) (lf 139651399532616) (lf 103914654638229) (lf 103914654638229)) (lf 35738356244535) (lf 1013431976714698912) (lf 3391789)) (node (lf 1400995) (lf 98531217821735768159698950) (lf 128108474212521) (lf 3506535))) (node (node (node (lf 40134926016521) (lf 117657945423896) (lf 40134926016521) (lf 40134926016521)) (lf 8707655931444491223180) (lf 120960776175764) (lf 132507192074417)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558569) (lf 139103053766813) (lf 3252619)) (node (node (lf 14966579355) (lf 17047347326) (lf 14966579355) (lf 14966579355)) (lf 106115691405495) (lf 130307497435301) (lf 3440961)) (node (lf 1368103) (lf 128107668906183) (lf 15906726059) (lf 3375481))) (node (node (node (lf 112161730035853) (lf 13892812828) (lf 112161730035853) (lf 112161730035853)) (lf 1450033) (lf 53332287348761) (lf 2040024)) (node (node (lf 84628054252200188107194376) (lf 139650460008506) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103366643761306) (lf 69825498701855) (lf 3211535)) (node (node (lf 35736342700049) (lf 136354743648356) (lf 35736342700049) (lf 35736342700049)) (lf 9371810785588751483038) (lf 62129454243941) (lf 3539273)) (node (lf 127005875364007) (lf 1925339) (lf 68726792233005) (lf 3473791))) (node (node (node (lf 2214731789) (lf 13892911144) (lf 2214731789) (lf 2214731789)) (lf 106114751783081) (lf 136903762043033) (lf 1720445434923302974)) (node (node (lf 102815008792731) (lf 15033172035) (lf 102815008792731) (lf 102815008792731)) (lf 12685107373) (lf 53332555800657) (lf 3490079)) (node (lf 123708011454617) (lf 565315) (lf 66528037642313) (lf 3211615)) (node (lf 128104984289447) (lf 647239) (lf 9298240007368016167084) (lf 1105987)))) (node (node (node (node (lf 188423) (lf 17046683655) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 132506252353681) (lf 1974385)) (node (node (lf 1243008891927830546) (lf 136350985551916) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 31339772698647) (lf 1810525) (lf 70926889525345)) (node (node (lf 2214846491) (lf 15034081376) (lf 2214846491) (lf 2214846491)) (lf 35738356211759) (lf 1925349) (lf 3408183)) (node (lf 24741763391493) (lf 1035945575865442438) (lf 136904835670185) (lf 3195245))) (node (node (node (lf 110511187435657) (lf 131951596797976) (lf 110511187435657) (lf 110511187435657)) (lf 3154468903) (lf 1540282755513507862) (lf 8892402629997261095088)) (node (node (lf 118209782210711) (lf 139650191573046) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136297) (lf 139103322218701) (lf 3449251)) (node (node (lf 1318945) (lf 131955757547606) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 57731273252903) (lf 3547567)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 1941613) (lf 3506553))) (node (node (node (lf 9961593105864873607174) (lf 126454307012636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055115281) (lf 66526963769417) (lf 2072701)) (node (node (lf 720660063086346376) (lf 13893107776) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738222026781) (lf 123710025195679) (lf 3391763)) (node (node (lf 106113677910173) (lf 136354877866086) (lf 106113677910173) (lf 106113677910173)) (lf 70922862583841) (lf 66528037642343) (lf 3342667)) (node (lf 1384489) (lf 6241755205) (lf 132507057873069) (lf 10200743943))) (node (node (node (lf 3288604689) (lf 126455112319016) (lf 3288604689) (lf 3288604689)) (lf 97318390276241) (lf 16711885001) (lf 17114710238)) (node (node (lf 1286173) (lf 16643981379) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 106390194929471084095471648) (lf 3227943)) (node (lf 8265006124671624773784) (lf 42336097181701) (lf 108807456308923179341512744) (lf 3408225)) (node (lf 1044931881915957412) (lf 1695943) (lf 1957999) (lf 1105999)))) (node (node (node (node (lf 1237127) (lf 94568200896536) (lf 1237127) (lf 1237127)) (lf 59926672416811) (lf 8855446076609906966672) (lf 62129722695729)) (node (node (lf 1286293) (lf 105565330604086) (lf 1286293) (lf 1286293)) (lf 1396146674501730326) (lf 53332555702301) (lf 70926621089857)) (node (node (lf 6375858207) (lf 15436734566) (lf 6375858207) (lf 6375858207)) (lf 69823350956063) (lf 1925283) (lf 3522871)) (node (lf 10773348923200854310916) (lf 44535120437257) (lf 9150666052578913616040) (lf 3375473))) (node (node (node (lf 900803498022609030) (lf 92369446043676) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879702695) (lf 122060287959238) (lf 1024121)) (node (node (lf 963870386419851398) (lf 13893058618) (lf 963870386419851398) (lf 963870386419851398)) (lf 66524816023577) (lf 16980353181) (lf 3547567)) (node (node (lf 53328528793625) (lf 125359358771296) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117023) (lf 1612345848116068390) (lf 3162439)) (node (lf 56628540203047) (lf 745551) (lf 59930565189677) (lf 3391869))) (node (node (node (lf 1695889) (lf 139648446742556) (lf 1695889) (lf 1695889)) (lf 62125695672337) (lf 15101272279) (lf 16980476092)) (node (node (lf 972865490711134344) (lf 126456722931776) (lf 972865490711134344) (lf 972865490711134344)) (lf 68723570860061) (lf 140202699612375) (lf 3375385)) (node (node (lf 123708011454623) (lf 138554572243056) (lf 123708011454623) (lf 123708011454623)) (lf 96718788228421268288176160) (lf 66527500754985) (lf 3359063)) (node (lf 57727112241161) (lf 14832771277) (lf 132507057823949) (lf 11274616839))) (node (node (node (lf 10805715081) (lf 139649252048936) (lf 10805715081) (lf 10805715081)) (lf 132503030800529) (lf 123709622395033) (lf 140203706269886)) (node (node (lf 33537319477269) (lf 13893173320) (lf 33537319477269) (lf 33537319477269)) (lf 139101174472877) (lf 123710025212113) (lf 3408169)) (node (lf 2617548835) (lf 13758963909) (lf 132506789404841) (lf 3514795)) (node (lf 1044931881915941000) (lf 53331750395977) (lf 69826572574823) (lf 15033171975))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e3e5875e95c712440794ae185d20a3256fc129010a01aa56ec38308492b4e3208ad295b7134c2844ad98c1617543194ad789a610fa56ac31b06b52b4e42a8ad18fba2682138c27100d52b3e28e8006959b145442b4273850209cc0354acb8baa1d462f183d084830214120806a8d531aa43a883c284cf099c564c40b0c512b1e09680f082f717fc2ad897e82ef05dc02d817a958b0c9414e4ac384220b2a560c5ff0c412afe28b83d0957b1d4c1e14a95813e2a5255dc2d3051d2ae616a88cc956f06a41484ab5868a0d1c0354ab389b219ea558c32511cd026e04d8a948cfb19f449746b38d661d5a4e0c4cb0cdd09164e082ca8247048c16682cf024e0912557c4bf05ee1982556c69b12c510be217838115252aae04d80d88b4b088411385a5041d2aa62c8864a954f0e042174aa589762a8e183866093cb1f644f24aa1861a0d7a54fc30d05510c0625f83010cc12a7619e833f00d507f60fe818503fd27b64f6878695370cbc1544a99842208b254bc34305512a5625f8428848b09140354a938c8221d2528c5e514a12a4628a8876951f18fc43e4a8d860a2a2e0d1829295131f8432089a110e928e60d18a388dd71f043754a8783520e042ee8530950b0c14332c5e50cc92a0e0c68006950316dc24b865c94ff1424289812902e5263e32e8517131d0f8e1f283e30cb929f60d38a3894f7177432e4a798c1a19e253bc983052129d6187835894e70e442224a71932e0d8a537c33b055129b6320883294d7069c51d4a698c7e20ea533c4770ca1299619d867894c707140034a61824e01aa52fc7ed134129760e282aa94b709bc03547838f821e0a52cc1a105191ade35b877894af061c0d64a5589b2110a529c99706c1294617f865e949f1cb4387c7c10e1d29362cb8a34949720340034a498fda260a523c811000d09d613a81a703e926de4db8782948b069c1484a438fc6001a385c7bd0e15290623c8a3f870202742154a3d8fb2268251dc2f9051928e6182828c946f26dc3754a3589061952519c4771463165c32a4a2f83522412516c4110a2528ae3f6800694531fa40034a2785fa1982512c09d085d288e04e847901b91e6e26c86768df31e6c37c4a218af2192a50fc58d0ca928763e4835e93530c3c4d44a1b93d61dd24f3c9a50df9267e3f9800711fe267c28c89050c86243428f8992933f1fcc003899f13cd04be09780f293cf279c330890c94330f8c1c24a1788c6193a50ac4230cc1284e0c4828c9423061400349ed8f961e7a4cfc7f3133e001c04f884b013a20a4048864f089211cc23189031202051c4f3890d05fa0bcc46988bb031a27f4451830f01560ac414e80c90e2b1c543e586de93cf190c28c8904935f18042fc89a380ae0f0c36787bd0ea5267e3f9899f11a60bf4486864313da24124cfc2d30fe6268c45182910c9a193c4d681911306267c4d789e70a9a118c414886b120a221c15d864304aa243417988bb13fa06bc0f187010d6e1cbc1ac830d062a0aa448780bb026619ea4fec2a7055604c405d49a393460ac44d688289347268c14889e78fe6267c4828643121a0c1c4fe884a9347268c44382d30fe60a444c1899f10d6241412a8643121a0bcc45d830f06b21cac360864f135a1c54231882913ce0a72507c73506c5268e18289a2941b0d744d3829c9347243432189a2941712d42144a098b0a192a503c47313f5281625f86609407177432f4a01861a130c33d49ff8b0a19324d7c305035626bc48649fd828a0534414890308f627ee259842893f315e432647bf8e661df63bf877c8eef1efc3e0877693ef188c33589f593d61e7a4e6c1ab05191f264e687c88f171ecc3c549f3813a27c617e828e8e3f1afc38f49ef829a13d24f6c99f052127ae3e587c893d30aec1b049e7815624024f2c9830519278e3c587b30f9927863d987b093bf1e1c29e49dd8d821adc38a87c90f620a6c33685350c91276e09580b893b31b043af843693af05141b149d58f9a1c663d9871893a7072c153854b0a36093430a49d18f9a273e3d98762939b1f2c39549cb88aa24024e4c33b0cf5271e187829c806b015c01a86cd0f761b0a4e2c09f0525270e17882929383084400349bf8e8a1b4e02b86b30da526f625084f49377057c0b8806a93631e1c4bf499d933a243431f89b1121526e64cc886a936f1f0439649b58e5a26ce3e087be936319342c289af8c8624124d6c47b0c9d267633b88ff0c16183c33d899d0cba19842f182fd060e0bcc1e889ad11460d2c0788494935b0a541a6812d092926ae3e5878693530abc12a81b906b20a6c4d3c72b134b1f2c38a499d8c1626724d1c9050fe6268628c8006933f0694003499d91fe264a4cdc1890a4126662c9864c932f1ec44cac7b30e5d1abe00180570d561ef436746ad80061abc35647358d7e1cd24c9c4ab097a0f424c8c44701420a724c7c4a7096e0f424c6c05b00ba0d324c5c00307861ab43d68754931312cc32e498785fa197a358c0030d661ac20b4c715053905660b4815900d526163078678930706840034981830e001a4bfc1b90a7925f6055844f087125ee0df86010a7925e605784cd086d25de200849f09f525d624d84c509e925ce4b9844d08ae24024b9c93108a2240a4b8c44d08b620ba4b7c381084925b6454844d115525ae12e835a92d31f9c3f682b31021) (q (ReplayFast.packedGroup 6 0x192a5e5c7ad1793068c1464bc78dae1b8a5e2c3090cc12f0e2bd864c978326945784b0384aa2c0a5dfcaf113ce078a5dec03108b22bd25dbc1b5176d2eee186867a9773080c3574bb783622cf25dac6f108712ece12c8628976318a438087a2975f0fbc4df838e975b09743144bab855e0ac440e4ba99752210416a884497530b5c1708882974f15ec3254ba5808e101c03d4ba3833207aa5d0c86d10d21aba58cc8ef122a1ffc3574abd882e18f23b9c6d30ee51d2e3a587590d5d272e26a84949033245c22d882c8fbb1f7448b47f98f4e11543cb47f78f66116c3d347ef9292113449e47dd889a244a3e0c83d08ba243a3dec7bd139620a23dec45108ba20ba168c34305a10f961f483e508591eee22c8b188247018409147b39002001a3d6c815000d1e9e3ec80068f4b1f9c00347978ffa001a3cac7dd000d1e3640280068eff2064003476d8fc2001a3b5c7f3000d1d9e3fc83d08eb31fdc00340138026001a3a6c023000d1d2e3f78006872f0fdc1cb439387ee0e4a1cac3f707291ca63fc8006871f0fbc1c7438d87de0e321c5c3ef07150e3e1b8838e871b0dc41c6438b86e20e2a37dc7290df51b7639486dc8def1eb437b47438f5a1d0a3a4c7bd1579000e3de80028e7f1ef43cb473b8f7a1db239bc7bd0e751b6e3de86da80af1eec02b47098f761c22391c7bb0e7d048639b8120811f1cdc04740118e6e0042383c7370e0d1c4639b87108e271ecc3a4448d8f8212320c1c7c103051b363e086cc8de71f0439146d18efe1b4203dc77f00f51bc63bf87668ddf1dfc3a645a98f4e16a21edc7a707b508f63d3823c8d731e9c35c46ed8f4e1e9236cc7a70f191b5e3d3874a8b531e542d4448d8ed612321edc75907b508f6389823c83071bcc0c141218de2048236ac6ed02411b463778120811f1b6404746cd8dae023a03dc6d500f5015e36680568d7b1b4402b40118d7a004235cc6b900211ad635a80108737112c1cd4ae58d1a2b9258cc57316312cf600b8b3c962f15cc58b43c387e60f0a590c2af1641048e033812293530b544d44035802a00d2133c6a304cd070e00c81c2838300640e0440d87da10321bdc36f06f518261f9860889a30fc4268437d86de0df2019c01500650e3e00d838e871b006c1c6438b80360e2a058c01701610f7e1fa83de95bf0d0c340424187f6090230ac3f915bd010600e8040807f007401f441d87ea107220dc3f50835107e1fa841e88330fd420c40bb803e02ea05fc01f017d02e600f80b8817b007c05e41d38042074a309c3fb0c25074601081d083ab00840ea44e787f2139a2d9c3fb0c2913a61fc84e889cb0fe42724247848e16ca01ec01d007904360868ae293b7007c4ed49b187f20fdc22389128f970cec1b547998f9626c2355c0ab053d000e35580028ea715ac2b8894c8e4f1cdc39347218f961c8213dc4d50cf509b613d826d00d51c363f68189000d0f0e1e186090ea61ef43cc46b393d61eba106c20d07861acc3864b9f898610fa5cec48f0cf51e1e3e587870a752e6e05a84409733007c01082a4972f16ac33b4b958c1619e25c9c33505952e4626185f70d010e6e278839b08692e3e28a8808971b17dc3134b8b87f20fd42884b898bfe14f237ac7bd0de92e1e0d7829a87bf0f7c20f4b85835e17dc2a54b8389220b324efc7cb13bd2e06050829e96ff084c1654b7d8a2a22ba5bdc3fb07ee152a19bc809000d0bae19c833700d503be19a82eb059a0da4077827296f3136421f4b7796ee15d42ae887696ef21ac2af890694b709f452d4b7586920d2c0354b6196c223725b9c27d00d52dc62e585c912992dbe00f800696db0aa4153801f14212dae202862896d3145449f4b6783960aaa5b2c0a108852d8e28a893496c3145446f4b5f81422d7626184428b6716cc10a4b5b898a10d25acc6830cdd1a9e3dd86a700051cf63d6873c8f631ec43d987a28d8f1eb4363476389ea1ade35b876281ab178c32e403d80fe035401e4b578e2a03325aac9ab0df919562c986548eaf1d5c1e14b538c7e25925a8c64312a52d3e59b89a706b92d3617782929697033457c8362969311842144b47895612525a2c4070749298615582a9049229825a1c63f12cd2d06158830f06b22cfe4d38b368ca711f43294b3d814e028c3574b3b86060a3259cc4690c9d27f60e289fc966f02ac14e4b35871214fa135c27904d601aa587c45916391b9e22c8b0e8dc31ecc37046bf8d7e1b9a596c25d057e2cb2367c6cf00ad2cce1c4853a9663027414746c1813e0a3a0b4c6c1015605a2597c5810c951c0e23e864e8d771aec3814b2d8d3e29c2595c1cb054d2ca6350814d14e329c43244b27932a07aa380c7b30e012c960d4828c964706ac1494b21861e06e457889e703d12c7e0f58361132b26543804b1d880a13ea58dc2d716351d563aa83c2963705141ae4b1982a62c5e13182bb006207ac58ac0cf16271c0c3d386e2962302d4222446f88de193a587c14716152c362c5864a961700c40674b098902193a583c1c5054d2c160cb81ea96070b541ad4b01814229ca57fc1af0a7d2bf632480c915f71edc372c77f0dc92be64ca86e095ef115c3244af58ae610141d24af388ba1922578c1b905352bbe055893c95db005c00c829e95d715540dc81e295d30c6c347835a95cf12ac2164ae58bfe132c31384350f3e) (ReplayFast.packedGroup 6 0x231c46288c91176190c466809f013a2114411808b145228e4146888305a60bf42e288b9028a0974327844908c611cc46088c307121a8c20286290f3e1eac3d1875f0e6a1c4c21c8363018a0e92647c04f013a022c514818d0ca207dc0fd8477010200fa4c9c8bf13252c4e0a380c895cb27ac4e04abf871232d2507caf1134e0d82503c6f10f1d1066397835883e716ac32f41f18ada00c40f6c1eb162603320bbcc1f1959022e0d08a28809f323c4628643119a33c4027889d157e232c675842b08f6208c1588c8f118a33d44328643119a22fc573842d097a0f4450388c3097e21140a38463118211dc45d8291051e146c0d382d3118e220c4cc8389119225f4351825d141e1da2027cc8f118a2afc4658cf510ca190c46688bf19d62b9c21684bd07a210ac23188c108ee22ec25f847b0892281c46187e9052227c40d388b902ee146c0278883118e19344cc8553071207b40f981f111921064153808b080a09745ba8ae5119d33d664788c503ae190c4668291051e062418281ac99d72afc4658ceb19e711dc3274cf193e222e23bdc6d70ef533be15d826317b933b666b8362943328642144ceb991e231432188cd19cf0f8c1c246af86321aba672c99503d1337e4d5853e964f2c9c1b147c38f86196255fc63f0c8223344628abf060e339a55fc641118a18fc466884519be22e467382d3060a220c6728ae7085a22fc25e8abe99cb339455b886499cb0e0445d82bd04aa15d467488c309663394411814508ba2cb453d88c899cb0e0445d82bd0aea33a446184b319ca10a2674c4571651339e14981a514513396224847908ea22ec46185751651337e32088c50c7e233417e8cde99c706a41454ce18966198266fc8bf0cbe17642f4866109560f42297c42d0a5e198a66ec4790855324e16c8c9299b70d7c66cc62919af1bb43984cd588c610fa669c249049619e2138c27f04e13346325857b0b220e52634c69118d1333e01486ae999b11a45bc4ccb834e0bbc1464cc9826602ea4dfc53d0a7606dc4df838a97fb2ff41544cc78d1a2fa2662c1250171330e0dc8af10a82330636c871a997f0e142124cbd894a13542864cbb804e02540674cb9815202943574cb783322bac5e086fc996b15840dc82af0a7e1e4438f8af099670e0421549f593ea1882658c30d184d32be0dc81e899270b4c171888319260a32656c4cb0cd532ae15a8ca683c3033406780a101220aac14881af0322078208ec2f90239275e13189d699530ad415d889e8273039409c8106935f18a4311840b080226ba653c325138232964ea8b368f871c4c3e14ca38346292a191c32515e227545f4432186460c8435e4ca18a2a327e28c8336993b1464462411d86ce0db413c8a9c8233046408e84f4822f0c4c08b835c993722b428c87a4822f045c1634c6d814e31b264cc60b0ced325e3ed8849134531ee26c8c7a992b0a640f44c93834628a2648c8c5191f14645144c8d835628ea641cc83127d322e52f88dc9913202c47a89a2990f214c181888e990b14643bf4c838a321eca640c2fb05f2210263fc1ab034a290a576caed0fc931f648c88f11006268a63dc4670a1931e612e886086730db419c8366960b009c5824c77832606c40f14c7585362edc14e4c73804e066c0f54c7197ce2542637c1eb02fe07a2636c323053931ae49583d098d3054c1ae475198c61d42633c40f0a1d050e0158143019d31962f285ed18c1318e2ee85e918c3248c1e84751929a246c3a845eb8bca17aa62fc8950bba224262ec30d0cf1316e261867698b30964131888498af052c27d4c558322078a629c185054d314616b814d06b9002e0f1800b03d1313e00186ad0d9e17f43aa4c4d862a2c0a625c017002a0332623cc471135312617e8307108d311e546877e8993132427a4c4587da0fcc3134c43860a0c1c42045eb8bd62532529c57104c6294c3244c4187da0fc427c4c3f84a60c441ad4c3d827a0474064426582a2099261dc3f307e219aa132c02b04ca102c03d4329899e0ca261cc3270c0619b237cc86f07a11ba63e786d90a7503b6187835d0e56269439089eb158a0a6c16282c7186a19bc33680a3014e08ec0c0848b01da070437c86e8986f0c543374c35862a2fa219cc33904e530ce186866c98630b4c16a8c2f851a30b644c81a30f5930ae0c287ac985306943d64b0d81422a7a23ec47d1619309e0d782a6984b1bdc0e14c238bfe19aa2dcc5fb0b72188a194c3290cdd27de2ad85ff13ed30862ff8be9183f27d43114c1d8a3a291a112c2010449306e28c8a468eaf1d5c05486d298330c5458d4c178bee19e2364c2270446013410486a90d911b2e39e86ca982b235c1e84c13863a0c7c35e4c118412268a607c7070d7e302a606c3151381302e0f581e9032206bc14882ab012202840654c098b56184a603c2a70556301609880ba9807054c0a288529803229c1e84bff932a078a5fec2ab04922fee0c281d297f31df43d44bf7834a28aa5fac9c111512fce4e8843497e30c545f7c35b17db1f245f44beb880e0ffc5ef4be98bfe19b25f3c51512b12f9635e874307192f362c88bcc97c711b45864be18a2a253a5efc4c7099e268a5eec0310ae607aa5edc51512ad2f665468a4697af0ad406780c900562cf25eac02703cd2f4e12b8047044d2f461698660979f11a43254bcd88da))) (q (q (ReplayFast.packedGroup 6 0x9bc33d83f9154109be02e806504de3642550c33b0c9a19ec55081ef84fa07bc035813305492a8619d836b1a7619ec680864f14ca184c1e78d3509c91f0e22c8777880a1a5c3bb44a989521252184c82d0fb2266441b830905a6022c41887c30d461a5c412850710751f0e5198829133220dc68088350612022c41882d30c9a15346eb883b0cc2197c2db8aa08613340441a864f133220dc326854d1a7228cc4148dd7107637746ef83090cc2197c2db8aa1106213f433d87c30ced2a862758405142e12ac4178389196a17dc6ec4309904a20cc3278449106e19342a68829011620c42028de50b6e171432e881f092e0c2440d814d09f61dd43c089ab0e6a285c41783890a7617dc30c8aa10cf13796414883710621014326854d142e20bc1c48cb50bee19e433b813509ca0f1c1e784ab1bc719746f0c3050be132d665a86209bbf20b43ec8ddb85fa141e680864f1332185432f866106da0d941f485071bb53776680864f133220dc41687d908e620c4351882505fa185432f866106da0d941f48ddb824e376c64783d09bb70f3c2d58677142e13926ecc6790cee04d42724dd79a72365a50cca190855375600f80210555374e28c88dc9937190c64d4777828e128427d87770cb1374632188ac9b9f22d415888e49b9b234c15888a29b9736141684dc983ee02041434dc783920d241534dc583220a424f6c9ed0c45370e1538a638042298a6e0c125017505de2a785ff02ed36fe18e86070cd9107e1f0841e9b7b02441484a4994920a32329c5970ca536ee52c87b29b7306843cb4db78342290a6dac2f1051d2fb65f6835e9b6706843bf4db185e60b326d7c843060e36b614681a10f4936ae0d08a4a9b5320544fe87ac9b4f364c1534da583421eca6d1c2fb051d368646f825d1125367e24b8d529b1b0ac46c64d9d91ce0ac445b4d9b865e0d926ccc1a10f59261619e89849b2f190c4194d9593aa27026c9c1c50f5936460ba836a9b1f0c941514d8d910209744584d8b807207fa6c4c6911381232e17982fd11960c544714d8782a60aec6be4d85825602ea6c1c1cd0555360634d86a312bd02060fb808103f535fe00f8ace909f213c1e84af58712112c2658af497e31a3c5f84acb924e2b2a6bec03108b2033a6bdc8cf05be217a1a9c06700d20d4a6bcc3f707f2111a6bbc2db058d35d65788b37106935ce3b380069ae30fec1fc8676945b11c45164d6f8936131c27a4d6d880a13c2262c0b508ca11121cdc4c507351a9e353873906f935ae070812501b91bde37b86bc9ad318343cd4d6782ce055c0354d6588c210fa6b1c5d50cbd358619d836706ca34ec1204c8f891e2e7464786769abf118c3284d5d88c610a26adc1530d360d8a56ac68515a9185613e826f153a0d9c30a867a9ab318144d14d578f9231a26a0c0ab08a60e246a084389983330429f4d419a821d920e8c57b03a135565f489e302f529e60a989c1019a1afc3e941d18c1a29e42a5851d049207426a7c6f11a9d354e3378a1b09e935462318d149a9f02ac1c48438983f307c3364d4d83d2279c1504c95856a1afc3838c950199352e2398a0a9a93024c3564a0b813e282a6a3c091018d35160d38b3a83ab14640ea4d438b0619426a0c6d90a7d34fe26684c513452aa623b8aa89a7b18bc5324d3b824a0aa269cc58d0c9934de33d8d35887a0aa257fc9ab15fe0aaa699c6030bf6268a698c9eb16b134be1ae8af90199264e2028559132534b60a389bc9a57160c2a5446d88da28c2694c19119dd349e2ac83890749349635b84349a47153c6894b898a9e2e22690c09d03560a42599c5ff1665274633789d10875347e04e82909a3b0b8c1ad4d1b839a0ab2503ca07087534662aa897e9a2f101427c4d15888a345421f45ed8bda198a68ac1330171344e2ff853a9a231c7437884369a1f1efc27c4d0d82aa0d82685c4ab0851309e4d58c270a7934262f28d07860a197a682c30d06b127662278c6913b21caa681c7c913d11f0e2d587c29a03160c3264cff996a189a67ec6770cf2130c18684f919f71efc1b04cf9880a15cc3134cf78b8a188a67ac4ab0cc12cbe23b8b2e99e317c4675c3e90cc127a60a989e88a4f149c32f4cb593da14ea648c4970cc1323e19e8612962b17dc33b4af58a762b063c786f10869264e3468ac0908b06e435547e988e6192a3e1c24d0c251eee1b984248af304a4274404f9452323c64887e90f76233432188c5034a15e42c2858b118e0e5446488bb009e1a5c461808b88e6193a027c08b10ca013c04e88230062027c42280910f8622e417282bb028a275c39786e1019e031c22484530142111446047c381162194027809d104600c404f88450c862314646828d1106285c32782d30b92230422484730712230c57a84a10f8519a615d86688f771eec0278a150c9d1eee4c988c9009e0274411808b10ca024418282fd110622e4327847308ee230c28c88bb0f7606644624993992215340458865009e02442c28591118a22ec04f809d108a208c0188993060a0bf444188b9142e066415d814504aa23040f584531629264e32f85d51326198264ec1a5051932463268c8f991e232a334c15304c600c42028573019e1b8c37086ed0e5e1de431383610cd213e2647c6411939022e04588cb0c823242062c97b1679022e0278c8f0a9a160c2c685930b2e) (ReplayFast.packedGroup 6 0xd3c153818d03a50d4e327852303ae0fdc03383f9051a0a3c0d681850556034c66a80ba86a30bcc3308e3d059d058e2bd891f06a2222c0b1825511ae0bf41b243519ae201a4033835106a60bf433082cf021a27c20b1c8a711160fe41fd816311ae0abc65b830d063619f20b1c8a711160f2c03382fd06da0d941868cb7056a20b40b180f31ae20b3c1a945d792460f2c63186430bad178649183cb1c76178463185d71c97190c48d4e49867619fa0e3c1c70e5138ee71d886e9c8f0f2c1e6863f0c821d444954e438c82246a71dce3b1c85391618686809c870f341e285f31c8314643944e3b92460f2c1e68751133238ea71fc145168138f6086828e9c7719044934e3985e6296210bc069079a085c71bc18f0429085e10b82110e5138d622a843f122538ce224843f0fb9085e03483cd031e085a718c3350cfd37a64a58de9127d38be28c89529c5b0fec1fc8677125d38ae321894a9c53190c43a4e279bda242257ec0a115f92e7e4d589eb1a46308c1c38b9e9c4b2d7c3374c25984a304a711c64311b9388643982631285387e4a38e1d8c8624fa70dc8751c33190c43e49d190e621ac438887d10c621dc40e84cb07121a0c05589d09c2f068c59d4e1390e621ac4388e1310ed2fd65fa88aa9c2b38542b38573120938564a6856d121133ae675865e805f00bc5a24e1390f2366443f4e11864a0a6a707c4ab097a3002702ce050519383635989c087bb0f742134dff9bfe2cea64dcc9b1169381e70388b49c1706943d24e098062228a668c46319a23542703c63f116538160c487a49c07061c3d24e018b5e0b2a6ffc1a30f4936d64a9831b115934c66348d310e552bde15e8af69a7f12840a684cb0896354a66ecdd5159d311604c8db488331c0420c4ba38ada2e8a38ac0cd0e2a0a822ebc5e70bae31aa529c38119b919a6255865c81db0ac40764151805a05422fac4590cd117be34f8a52879317bc1e485f4935f31144d740ed8d1e03b2627c3f3189d31d615a8c7493b3132c4ec415188b205425ccc36f1731140e229850297d70fc45f541778d1a05da647c3cf191d34ce1f98d3299730fc469f46698d4619a2507c01719711d2e1578a0e8027004c3a54bdf87e22f7a353c36f0d4d32264908c8894a70af45294c97909a325a5d2c14b17492e863ef8ba094c3375453049fd800a27f2599c54f166537f61a58d3a99a3008c668461581821852606c691181930d63478c3498630b646184baf80362eba091c05b0245319604c87a698c7176c6324c5f8bb2318a2f5c5eb18bd37ee45f83d09bf3249c1e8439780460e5a1cac023072937de17e8a029ad7156c13181e282a3101c0a883a5178f2f1c06640bf9ad602fa6fac5db0cbd37ce34b8658962702ac2278b129be30c14179889b1352233a6f7c2f30cc137b60dc85611a8137ae49783d09bd324146cc89329bcf1cbc1b04de594b21dfa4ebc2bb13ad0cc619882cf030e0852588c44908b2112c41c8b111271378e60d894e983b30744ab4ddf859608445234ddd892e13c21d7c3af088d376e0e28a46875f0ebc2214dd78bb2197a6e6c01f004611126c8c5c912a133060e58c068727008c1c94c5b865e0a9a30ac99903de28cc6e68d9d1b22340430a808b18b6366450b8cc09b3315642ff8af49b2322c415888e09b1b1d7c21a4b739baa001a040c08116e534d6203815509f5336e20384f88d6f1adc21d4cc98aa62cd265ac8350a2a365a5ccc37506f2262a5b9c03f03f52a861558131054d0c2646e82b1115907be4cc8b7303de2034491895f1bb607bc327830911c20ac455088b096e707bc4ddcd39133209d6321894c83df0c2469c864f04ea07bc46e82b1115a118c3c4c80513fa1e320f7c64303dd1dde1a186788c2b237c15888ae84eb07bc1848a330c9e190c13a4183837a08140ca853f03061e2216ec36d06ca0cf46b34275889234e44828805123629ac44885c904ea18541b68365067a0cd44dd8d67009e24fc42a82dd0eed09d622482d305f621543bb8473127d07be327864d0a9a34041848d39146607bc13a8b991b9a285c6608cb5113e2dcc23988da96e7237c1c484490c2e13ac6648cdb0cee17dc29d878f16e6237a66dc4c309ca140c09a8c16996b340450b8cc10c9a153432786171a720ac4457838908e6316c20286a3196a17dc33c8677026a1394664c3c7079e12ac6f18660996b185c65a8cff0b6e341c6c64cc191b20ac44544c5b91560ac446d4b998c9e2a862318aa1069602ec53182aa95430aa4664867a84eb07bc32783091b9e09d455045078b8a07ca13ac4311b5107ce3518153080a336a0f7c64f089219342a68d010c2e0c2451981ef03e60c3419f8275102a24ac4868959116a2a7413e8a1708e624ec4a383890156141c01282a3035e36640fa42a399820a8a283c4050712349c3a3875f12f90fa652c87ac84eb193c30b8d391ae20bf428386610cbe007401083e904ea17c41e785ab0cee13f423184e496e70e24378897c84df14ec21d85f718b507ce30b81ef061228cc30b8d0103e6193c224864d0a9a19ec33c84c30bee09bc4868959116a140c550c4631275140e1c480ab140e14ea137cd711bb507ce03188150cf20bf40f9861283df0cec5cc833b1b8e19ec1fc864d0a0609bc6b381ef06d5140e3278dc7067619ec1fc850309ba2dcc3e5426f8676)) (q (ReplayFast.packedGroup 6 0x249c08182b702c615c40b289170d3a19243d7875f053235e4086891282f702ac4d8417580be249c495810300d2229c15b81630ae2059448b869d0c921ebc4f589a502ea264448989c11c5905d61fc83fb061a0c9433e4165925600f446b84b3144d040e1fa83f90bc103fe08180ff09e9050e01e88d705fa24aa034c03d11ae24ac17e8069166220b2034c05f124e24ac6b8892f02c61a1c03488bf0ae20f2c1e683c5058217cc32487af0f721edc4f586bf0efa0a3c0488165109e050c0ba8ce1122d05d60b188eb0fea0ca40a38d6f019225dc0508d3318660aa20b2c03d0fba235a034c03d11ae24ac03483cd065e0bb41658e37007a235c495832f05da3922086c4cb086d00f6495803d079a0f2c1e2830d02ca24bc18a8dfb021a085c165410d879a0f2c1e2831505e637ea01ec175114e017c49382bd02c61a7c131892b0ae20434169835b0e5e278432485f3007a20b2086c92b02ea229c086805f124e0af40b1869f04c60f2c1e683f507f20f141fd817b15be24bc115882d0be617bc09b813d029e051442784bb0a16017c49381630ae217cc32487b50dda1ee438387f507d611c433188ff0b6e00c431181e918de17fc30186f7038508ae02f8927021a058c01e85ef08ea04dc1fa83f90966142a01ec10d00be249c0eb83f707ea0fe4224822b1226114447f84b30a16190448d8381084e00f41d9417b925605d4453810d07ea0fe40bd84490bad08ae1fb83f9173505ee45f892b02ea229c086805f124e0af40b1869f04c615c41e583cd07ea0fe41e286490bde1ee409b87350e0e0d6c58182d71116213c25d850b08e223fc10a882d19de064459d410d80be249c15e81630d3e098c2b883cb079a0f1448b83530c921ee439a817b021a0d841ad814d05a6213c10ac099051d043602f892706a6245c1e583cd078a0c340b2892f062a37ec086805f124e0af40b182630ae20f2c1e683c505a60bdc594884e82f7017c49381630d3e0af42b883530c921ee439a891704c60fe41fd882d13d20c34340805f124e058c34f826306a60af42b88917105a054c53882d30c921ee439a89e9061a0f2c1e683c5125e0c546fd810d859a0b2c03386610cbe0854086822b169905d64958175125e05ec18d891700be249c0b183cb079a0f14219884f029a38cc2f74433860e28120bdc31b00be249c15e81630d3e098c1fa83f908661ebc3dc89ab0e6a1c1c0bd8ae906c2247c16981370966142c238828d00be249c15e816304c615c40eb86170322078c0d78b7b0cc614b42cf44338636017c49382bd02c61a7c131857107ea0fe432484490966142c09b83610e5626944f5829d132219bc219891282eb017c49382bd02c61a7c495857107ea0fe40ba89a50f5e19242f0c4490bae38ca0bace3500be249c15e8af1123e1454721416587f20fec340410f9c82392a05cc1890359017e05c88d702ea229c716831b02c61a3c1318bf900be245c0b28913050a398a02fc0b9021e019c02f8b0902e62e2a0bace5b0172235c1e283cb079a043c4278bf902c6098c4d6882d028a193c224864d0a9a1a8c0b2817505a60d8c39786e10e02398460541758172235c1e283cb079a043c4278163135a20b40a2864f089219340eb806900ce0a340ba80bb11fe0aac2c08bfa821f043c3274285967e27a2087c9ad08ee043c48b80b911ae20b40a9864d0a9a11240b186a304c62fe447f803102ea027c169828482cb0fdc1fc8cd4821f02e446b8bf91672244c5c58165105a043c38188fe821f04dc0b1845302ea043c18386991255043e0188573026e098c0ba82d3021e0a166e28b2682eb0a34147819101222c5a05cc08b135a20b42f088a703ae058c30b806900ce017c48b8e2d0d1a02e44898cab009e0ba457086c10c6205d4142836c817326b405c85e19cc6193c1e583cd078a022c48b8729109e11dc0a3864d0c9e178449781630116245c34684490a9a2fe41fb83f911fe00c466a89131476132c4458d1704b2303c3c0472985f60a340c4872897f32fe472dc08b122d2fe61fb83f91cb638b43278e5f0996058c346864d0a9a193c6cc891f0a2a246c4d68163080a11241e583cd078a20b415d88d714761f74445884f04b217140a3862917f2345a51dc6311475398e4d6882c9cc300c472fc47711fd39761fb83f91cb7335448949e7853e279c0f34b8b88e62e2a72cccd70c4d248e3e48d8882c7396448d86431256058c491898711ad248e728816312460fd41fd8e5b0b2618ca72dc3551cb624ac0b1892300d2017c1fa83fb0c72341c1414e5b9c963966728816312460fd41fd85850c65395e572872a9cab0c6c6984e53813a2ada728c9270c82390448d4e3387ee0fe47194e4f966e26444894e4d861e3142724cac30e5108560348067079a0b2c1668215021a061c1494e4785e60a3a40cc25515d50d4e1a988189c8b117c21f4e3d83562d3271dc2551ab538d61fc83fb1c89270e04f89c282ab05543694da383720a8205cc3f700ce0fe405c844693230fdc1fc899098c70bb432f47dd813e368a318c1a30e5117ce1fb83f9089238d21a9c3f707f211241a945e187f20fec724416382c6391c49345d7896614221a9cb9b0fb9058e491816313fe246a1a8c51903a5058e2f081d7042e248c0348067079a0f1429185d70be61934318857b1ae2058c1a8835305fa) (ReplayFast.packedGroup 6 0xa425c5ca5d0f6528be4608a2f11c6190472988dc945f2304517801f01a629da517c8c1145e2e2a731c8cb12c528be23c84651182337404e8291034206a47318a2f09961e5a731c641129528be4608465013a0a440d4828f0892190472d8a2f12660bcc5f98c0d009d39860d78cc896b327ac5ac8d891275396e31f8d718c8225425f9c38917e5230623d8cdd1182256c43f88e7129225942af8479013a0a3c4878b4305a60af40bf830510be35c444d48c19182396c460809d1cbb0a443208bf711b9230623d88c0932f146449f48c1918221cc66e89410892251434582bd0abe19243dc8735132e394631f8946932f05fc716885301a61ecc51c888f05c20954626835b11860c341798e5d054923064608e5119ba230443b844908ca11e404e887110d60a3c265838917e6303443282f3151d230623d869119ba11244608997099639844ab896308f2242c04e8389051e398c727814d1a4a26f2731c4cb05e2013c5f98c0c9cc3132c2188691089238cc3d787b90f6e27ac39a877d16e602741478e611ae6053471889bd11320bbc6b34e61981a0bc40274997932e337446084651a6f18fc49d48c182fe23042188d371c9e02740a68a1d051d34de5b9869108920af472f809d051e0c14179847916ee192459487af04aa27ac69b4e5f82fe2b4a5b9c2d316612306460899788ca24e2460c2bd02fe1a442248b7308ca24d442888c10abe265a72ec18505192dce179828f051a034c155818516e5396e23d88e29cb30ffc2784e5188f621ea727c47b10b5392e23d89389b8b18fc472437186e237144764e498a2e3052720c395088d38be717877e848739041214d0f9a1e1eba722c2e104aa2ca2721c017003610ea01bc01d006d3906156818b0595090e15682cb0486074a71bc5170ecd38d612a888e9c5b0a3c18282f31c5a223a719c6a108920af4324863f0aea11e44864e31857a09541b14e2d989a230a614c63f0c820a44614895099b7052c66d4dfb9c2e1eca6e2c4cb08692f961f78be49af327ac6c488ec9ae718fc42e4997862a19244cb8c509ae309546744d6d95ee1982609c6bd1826094c1b04af789562bda6b3c93b181a23326b0c9970c9134de4468c0d110534ce6778290943b0b4c34888cb060a0bcc44b804f04aa2874606405b80b6049c02080d697c3190c5f04d2b834a291a688c68d1ad9343e4f58d8899f331443e4c7c9181933be0d08a4699cf29645234cab91b20aec438474d9b9a2682262c74d098931be34a86a1128d315e5b1893295ef12f428d83d082d715d457b415b82d6056c0354c3389be19da044c08908352fee186835c97f3119404d4b9b85ea197a5c8cb75111d2e2e6ed82aa96f7147c6fc46338c66022431a4b79896237e25bac5db07a1151e23484d9179e19dc2a38b7896bf0c345c84b4d8f7e0d8a01bc03700d52cfe1318cf89673160c2cb8394963b237c28e8a2a8d971b2c1be4b178d322572260c4af098237e22efc5df1bf126c628b89b095d312f41e8456f8ac625342b489088ac715bc2b1890495bf0dfc1e843f588c20fd255ac4bd153b12ac6f543dd87ba144a530c45f1362109252dc4670a2128ee2ba856b1209274e28e878c93630e0c1e84991897a17a432e498f8cc233ac2558df8925f14541ca492b88ce12cc4b7492789b239120e6c1cd180d174e2ee85d2923f37544d0491b87aa245e25e84ab0a2e37e2489c60f00d523fe19d8d3691d7243c2cb887e91af29946ea8d60917f1a8c58e48a78d32250a445c69b06b921be12e884f82a61a8c1b1482d897a30523fac90708a624d2394c72910d6154c43b47298ada15544834421884214c40c485171ae51c0e25583f68d6312cc1fb468182a6343c1ae467d8986345a332ce170ed900f601e8a5a85bb00f416e4631807a359a08ec03d023909c601e8270867300f419c426b807a09aa1e8c03d07a10bae01e82ea8c0700f45ba45f3807a2ad22f0c03d153903be01e80ee84db00f413645d7807a2982139c03d04e5174e01e898e8ba300f44e9406b807a01aa0acc03d02b10fee0648b5f1a2d0fe625584bd1bf10fde673842487eb0e4468a43eb8b06160443543d588c225ba1e6c6bb03cd0f2e2c28bce878b357449943bd916a12fc42143b392ae24e4087890a86a7216c25f8962866313d41ea84f88457258c44b866512b9085e6ae893a82c717441de85d2821f14742308b6f14e504364ab859312a900f6728810f12560fd41fc803d122e11cc2eb403d807a0fdc1fd8163021a247a10ac4cb1a21058e72e8e2d007a058c6cc8a3311fd071e72c836083871a7c12e82d502f505fe183821482f70acc187835a82eb102c62b416581560ae414e41438d621d12086c1c71a5500f601e886e820711dc6594069871210d2033c17f053d017e131835a807b017c493863f02c6017c493857107960f341e2892b007a235c03488a7056e050c0818165122e1a7432487af134a05d46fd810d00ce393c41640678796019c1e68c4515c203cc3188331059904361e683cb078a05d46fd814300ce0c34166810d105a3114079410d80d2050c1e683cb078a05d46fd892b061a0b3402f89270206229c15b81630ae2059448b869d0c921ebc4d280c113b604340bd829e821b01a41e683cb078a05d46fd814312560c3416680c113b6229c01e88d707f60fe4718892f00be)))) (q (q (ReplayFast.packedGroup 6 0x3a2c1ae48c18656026c21887ef0cca23043208e0f099e304c4a5809d15ee10a2609c09d085210ac25589b0899f0c6c34881b90abe3a54578816b15a61c6c4d28719029a1b6439587cd0a7e382c61d866f00360e2c26787431825383e456809d0852145c70748c18136027421483f91c66253c460851b12ad230642d814d013a22cc18d86650d2215544608bd9912e02745ec4e33813a245c21448c184aa26a44608e0d85e6013a08cc1b50231380e2ff89de9adb1b644bf4215842a0a72079c12d01e5344674882f30596380c1464b6583461e5251acb651b45275670889d50cdd16062c08a349a1f385c3c64be18372157c29e4a9983462a62580ce2515892ba628b86f895872c0414e45a195861e92195c7ef08922f8423d8479065622ac43988db10a62514481831b055e1a2c2ba86490f5e2f0472888db128a0abc34584490c921ee439a831b02aa223c4a083051ad90cb62558ae88657119423c847b17c211243f781db1a1e227c433884711c6236446986650aea132c32487af0f6e1df466d8ae5064a0cb419588b91b8a19940ed88e3089215d432487b70efa1ebc4f589ab11b2227c1798d3711ba383433087eb11aa1b4c3ce84cb092e12ac25e8d11182a16843048cac9c1b06e46644d378cc212ac25e8e489a1f11ec0ed847908ca2f8422487ef1d320534687886310f621c4547831b05663a72687c7ef17c2119423c847b03b63a642248e9b0636343c69b8e0d121634fc4b14d0f8fde112423d846508f22f840ed8e991d360c6c332814d1a1e3a744804d0f88920c6c0ed8e9f157e343c719844903b6053418d84cb19f62874491865702aa2bdc1154cfb84c633ec68b4d0f96ee255c68786489d3f0c6c0a681db127205ac74787b9126a1cd41ae82d31ad93a762658d891aa61f4c24b873517a20d7274dc665029a076c45988a91146132c2ba816b0d661edc44e877d09ea26f424b8def11693a664218e4f107e2144425831b1c67343c0b54e0b84c205241b0415584aa0b841ad4141828205526fdc01700320a825f0c4490fde11ec23c8be1115621cc46d894512060c6c157868b0aea19243dc87350866251c68e8dfb111d2f8623d8be111c610cc6e24be188f61fbc2198a8f0cca2f82547ca8f10f52f8623d81db08f2382c18d8e991c1a242c4b18abf17c2255a706c31b1c1a38ca74cc46508f634de69b89389c1711e4232847b116622a445188b50aea1acc44e82f1138a382c6e846658cca227c15b88e28ccb0abc15e88b289db199443041db8d221a24471414382860e3208ccd3502322ebc1d183a103b60d84276866e96ef2ddc4ab85611215347612a8d1c8a5b14b432f4e978526068c5234e9586363a3a749c30516453a4618d831511392fde5fb82929d1f2f043d74e8d8c8222b2745c2d3052631560d2876c918306e41b0872f0e02315414947ef9182260c3f74e89946628623f7c42f11ce230443f87ef1a4326b44b247ef813a0a3c73789490fde3a2442f8d210aea15ac4878a5312a5348615e82d31652095444d83051a42396a744c17f16853a06321896693073a1c4c1442f885e23047408e8780760274742c29103522862741c6d70f693a0621788c11307027406e8291003e260a73fcb390ca1163e33084ab07a1131605a8a5d0989130601d83810b1e0eda17bc2f70cc2197c70084c09cfb007406e4b1d963a224a73dc4ab097a28ba73cc2a9054e02840d78a0698ff31fc1464a079992112c1c48a069ceb24ec32189329ce724d466e89369cbb215c42c8d99109510be460864f085d33761318bf0963b22344438d99112910be2178b1d19ba2502416c4ab10592c7672e842f1639397672e842f1839397604e8e5c9cbf132c49a4e5d918239747378871089a2a3c737887109961a44723817f10ca20fc18a814d1aa6125c2144e5d885e230472e8e6f18521a4415e8e5f0c82013c18a8c510e5627ac6068c569cdb0c540274e5d9c8e30a2716c2ef113135ce44989739c2e0cda217c8c1085e236c4a2809d0d1621cc15e855f1cde35cc324864112e6294c49f4d738d160af43dc87351c5a3942217c09d085e39744714d2b94a62372588c33112ea268a217c42f10f6027429988c11cda24e414782911622258c674c6431a56253a588c17f143a053442d442f813a2c4429988c1085e39b4547855f057a34dc359804e885f2c443488533118239b40bf828f16e60c14674886510e220fc18a8c0d099611340a68d5317e6125c217886a99d31a442af82bd15a60534674844d0d6629c412a888299d30af42af888d04aa33a4480864114a624ca588c09d0d2214cc4608e6f072e35cc49c8e4712c6311442d814d1cea2c44739890a9cef190c4a743b18702161c1d84e75899626f43ba86430ebe10d44a7838914a6242a739c64314a6253a6b9ce47151e2304737828f188a0b4c1778d73089a34da6b9c2bd0abe1a4432487b90f6e1cd43be8d37099635cc0a689bd1c622262738c2f3051939be05a85d781ba036c03f85d696bb2d7449c46b38d22113460686b30c9139b605a8445072a110c214842b091e0eac273812901b139ae0a68e6985c238c2733c5190f2d28be28b83d0918311ec51788c112ca399604e82910352394e32089529a2715646894a2f88f628ba5c5cde9129928be4608a2f1716034c7294b8b945e2e2c4604e539b4a) (q (ReplayFast.packedGroup 6 0xabc43b4d778cca21ea6aacbab104134ae12e8cf69a43255c23e89069a3b31547384d0d85c205246864d138cc2197c2538aca9a1b096c1af4cf998aa0a42641c1a5149531961c48d1298af33bc43d4c5583523152623c2f31c59069e0d38db6988b06447384c118c86320a50dca1b1a2d2f463be8c4097970aec15e883896e70c6c45a4b6985e20fa25a1c3031795273617789cc966b21546878890963300c42ba81ea9577013c4c0c2f313020b2a547caa104e207d2526c61510c526061468dd5130128de3708de68e2b22046ff884289db13b441f4017802e005400c871485ef013c17b885a820f0b841b18a37020d292615d89ef99ce21ea4f2ccef0525234612a8ba28fdf0bcc4f247eb860e0a3c1838a5918c915a61798db10cbe198467584911c020f421bbc5fb0ea908b636c86e28437125c53d4215815608520edc5db042608b207dc4c70cdd026604c8d2101322d0c4d6809912ca399404c88e7129225943f788b710fe03ec219885f029a076c6f8895b0a2a394a0edc14d05661a840ed87b90e6a39a41b1835d1136098c186830f12c2233c2f282cb1b62198c1098491097a37aa0edc09d0d4205ac48784791966394a07dc09d11ce0b4c502885f05c2311a06bc1b91ad5026604d80fb0132251c04e863f128a11ec0ed409981f6026c04c894508f6260a04cc7ef01f622ac04d85690132236c04e89ef17520c6c34582b301ae3a1c07080dd026e03e60508a0c81af02642b4809d13de2ea444788531186112423284791262240c06b8b351281035e159868b06361ffc47789150aba19243d787b9134a1c844f587351c222b141628d77022e36fc336835b06ba06f405080ad0b4e087410d80e901f2096c09b80d71632268c012837700211ace73d83d4813302641838da5051515a61798dba81f715a407d88e50c7e26b447141db949a3a1207dc09b0ad22924169809d0fde227c6248e47060a22e4442832513061fac46888d5089211ec232847903b6236446984cb13821f4c3e887270efa35dc1628cdb01ca03a410182091622268c07d8e588ad3026c3f7856916d226b404e8abb1c0e1acc31f8643156e253a359c31b0d22258c49d82b309962a3c0a6885d188a359c46687d30d66275439a854d035e05ec72d824f035207da5b4c465130515a64d68568913b397442845698136260c348809b0fde11242328479113a0c6c2b484cb16d205345b98bd10566249447b880f1216339c18282f3112e013c6068d530fa61f4424f849b0e6a1c9c3be835f1aee0b1466d825101ca30425e8c14d151d2dce5b4809b0d22119423c87ef0892227418d8569029a132c18d86911b3e2f425b4c17f15a6393a547c31b0d22395c1ae45698892392c48082b316d221440a68b7306ba1cbc4f086490ad2157462b489d916622a44518a8f099622746068bf3115e14547464c91915e1c0e45888a91b32228a236ce7f08da33542228a1f02661c0c2734c1586a61982609cad310b52fde2e28c20975b15942e2840517592f6612e88bf0f7e0d7a5b4c307013236e41454b3b87e60fc43384a8f85e636b2195c14d05c20d7204dc32b01362a3c4a3863f0c9e2512547c32b0c9e026c5478941128a2cd63208b68951f026c46d89450d16027443987ef11560abc18d864115e224fc4d284330e56214c0aa8e93111d295e18d8d5493df2a343d949238f9e1b64432c5611669026e195864f0136238c6e287ef0136219c33288e303b6227c195886511b2113404e89230f5e2b94186832511720bcc1658429095612f42da8c149247192432085751a56234a432c09b10ce1fbc44f832b013a10a425584bd182a248c186832511720bcc14982cb10ca084c52b4923813a10ac3f7866511c6076c44f864111ba0e0446984570aea192460987ae90cb02745fb43bd8a3a237a08cc64310a903ce16580f3059d026e04d832b0c9d026e3f7811901362a3c3488665077a22cc4b18939063627043e9873510ca216c460c14d05ca0d72432c31b0d22347444b84cf9c2e291a1dec6911c0e0c6c31f8813118224ea04dc1190d220cac1de831b099e21ec43882b30996113404d883f029a25b443282f31922354a267c3bd02320cac2678923127125b63488cf89247026c3f7831b0d22248c42d866502aa2f62267c7ef0cca0ef418d81190d221904267893310062306265844d13821f4c3e887cd0e6a1c7c37889e105362bc44bc843502d619240da8be503ba3432267c7ef0cca0c6c348843315a6133c460804f18a21cac4f58d8916c52306348843315a605341798661092e2d8c265844d1aa5133e18d869115e2365426743bd8cae046434887ef1166218c454896d0996027432088ad1676303444e82f3118219843998497077a1df44f74b3b915a027445986910f9a27840b58a531145230617988b30cae38f433088811cd60ef208cc8c102322a3a0d5c1890ed9046646084310d220cac3f786651c0e0c6c08c89630c8602744a78c130e56347444b81ab1c7a2cec0278c5110b5304e4d289eb1c4a0a7208cc31b0d22396c31f809d085210ac24b83730702243422b857502d63a3c3d787b90f6e26944f587350dde1df414e811905350226044863495ef226416c888291831a4419587ef01362304431887b107e0c6c159809d029a10ac3208875070221ac22b8a9110d6157432487b90e6a) (ReplayFast.packedGroup 6 0x29e6342826303d21c0439789d71bfe309c70782f110ad276615d8651144221e44e6854d0f3b21dc430825d0f391e2642982f10cab32743d946539c1621621f4c72b06b90f9e3428c3b122a1f440a98bd08227285c089430993d62694580422585a60892089c309121a254404c83551276044c43e83e7116a373c32980ab0caa251c4ec82d307d1195623986551a8636b44af89e312b10f9e184811310fa02641e6c0c11b51044e184890d013224ec15d8031079a22d40898a79128d044e486893b1bda2564055831b00620aec22988f9125225442398ce91b5a257c131878905a628dc09b814510ba027c25a811307ce109a51bca3701991e262b682bb06b63894395872f134a1c046398c74879b0c244a880990182022c4a383cd05a60a346158c06879b1a4404c8153121a15b401882bb12760f3442e809f16860a4444c81910dc7095459343cd89961a4404c815305760f34186835d16b21caa1e6c4cb0d2202640a9856d00620aec22982a91cf20a9c05086e3035e0f3406643098c86285c04c8b3510ea0c244cc8d0117150c2649986850182199c1aa84730caa350c4a6894b0f1222b46da83091949343e4fe8006966b343c17182e51669343e482809900620aec49984530d0a022c49f8153099629e469888ad061a0aa405080cd16961b8412a8779112226f46874e9f8576210c4258853006229e274eca0b10a11d8e5ad84990ec51dee27c877b074937c617282d3051a1b046f88c069cab21cc438886309960ac472a4e97863602ac4ec4e6b85e21b02732ca0b107d392e505884a9aab23b44508a7911dd309650588588dc7026415d80c1032206646128893039a290a1e6c3cd0dc533a62398ba6996b0aa4155830d035e0d744ca81e6990f214c64386c098f3132c6984c2f88b2114c4984a79863602ac53c4c2581320514146829105de02440278e6b019d2d760508b5c96f312945bc41fd8b2a09c40fe4b73959e255a584cb07148d27ee18e8c24936f12c428b8c6a841b060411b820c9247342c5658988899f133c42d47ef8cb218a424b83fd0a111fae2b381990b8a05544db8524885f198404dc4bd0956358c1e840998cce0d5404d842f013a026423a8c7913f6258a1cfc5c503321cb439787310f061c04376852503d60e7c3144653985e2dca217c09b0cce0d5458480988137026c333883910420c6c217881d0fd6350c41a87ef1076195441b868f0ca620c4236882f146633a2329cd390ca6285c419882913c620ba3f7c7eb085e3a7c40e47eb885e2074410831b089211cc2318477106220bc41486910996248c41d87eb103605343f7882312da303450d8d54924711cc41884771052118c4178d3f1036027c3218e96885f193c491883b085e20d45e188370d1e2084157831b089211cc2318477106220bc41484cb19f60534219881a885f2084217864e924732d4045883110420c6c2998e65085e20840dc8533155220a41ca8d15105e248c74c442f8636118c23b8e4a8137199c1aa809b1d3a3a8443d898308ea10ba750c9ad1d3b026c3338839103a28cc4148e9d1076266404588371a0220c423688351b3220ba74ec81d1d3a3a7e50f8d969d3b118c74dc9fd0f4d3a5e55b88328137199c1aa81d718f238cc74b8963013a026c4fd80988137199c23a809a97ef1a3c5fb4e979c66075c33383551612026a719c839142e301c0c687a699d336644144c798cce0d5460f8099161202746748290984f09542ad879c983f1e9c28c8d968f3b17fc34285c90c46307c3cf830d184d1bee2ae85511209182600d80190a7d08864d2872113d63844162866d0476169c11086090df61e72621c6431bc525ae49d80b5107516d60a289d718f20d8a290c2d312d6310a0c7c5b5031e1482652cca517d1344618a8e3f009d2aee1868315157530be186831b1a2108961708c2e844338cc708414981223a5a084c2f30292011c1128091052606445e982210b6e080433182cf092e038c08442258216041424b80e30cc60b3c2db822494f31a4453c4d3f8d0634fa5f9c45117e52c466208b1094f3113c53c4bd98d462f62142c2b105092a3e6ea8a8e9c7f0bcc67349d5864a2752236c46308d9016e098805a91831a6c46040d7855e035a4b6c31512d92cfe3518b3e87bb12c41ee42f585ae38fa0edc2f503b529366548a4c97cb006c5f2416b8d4205aa54cc2ef1531381617d8e049d331a0c4e04b7783ae2dda74ac2fd14b10f9e1f383848427084c0794e9385b2337252bc87114ae22a25b2c28d16ca2102748c58d1d1f06a40404e8b8bca2e6a743c5ad0a41274e4e9894a966709d44af49e397d2278c5994e7f843216be2f885af01e539ae57c8c1898030c347488db10596198432f8ceb092216bc6004e65906e208441a8e5d8d1e295a72cc5151bda256272bcded115935ce6b988569ca3302c3974e4b90522afc4174e3d881231d2605c6e10e02302a719c2c5038306040e04d0f9a1e2152716c03103d138960a7802d1695383e1468337034a38aa705c2f11c0f32745254dff966a273442082f118fd328e651889497df098c5f74df1830a1e525f6c68f062a0b5c5f641c98b2a09c46c581c903ed362e2ca82711b1601aa6f3ccef148e07140fb4db793fa291a6d6c6850d1e257a6cfc4b70cb935566aa8999106d19961aa86651aee0acc4314d95915e))) (q (q (ReplayFast.packedGroup 6 0x125c39a86f10efa2a1427c833110c2101c16a835f04a22f0c43b872907122bd45ad843b0c0a1d5a27dc2bb006210cc60184fb0d2224fc42982d70832342444744fb80620aec3288c0309f624bc74f82d712da34bc05588aa925f214416b8d09136d13ee60182bb0c9a15344e6825509f6223c420896d111913ee3278305150a1026211828e83c3168c328878903c221c443c8873099630340a98a1a83c3168c3288e15001f10cc007407b82d222aa007c03105761e2460189d1163e0d8451b872b0e5e1ccc4f586e10e021df459d80cf03c207a40078d55125e2fd45db80ab081201ec4988851020213ea4e8c2631c4224dc4b68858939b0aec7288360936f24cc20c888c925f21e449b88b110b200c422980ab028a2d5c56247e590a2210c6f688568833095420c8ba28f131a4434789428b5f0bcc21785ae8ec719842ea832c8b5f0bcc5578ceb0cbe198425585af0bb60cb23a6c6510cce384c52b8e5d02a6397c67d4715851a37545088c068dc70e546a845a182260c542d0804e8d6f2c74447468590e6168e23986b08b430c6c55d82f3180113b622389db0929133e28a8b7687cf0bbc6ef41138226306c08983cd9cee258a1e5c09f1a650d460608db6863b0664371424585de0912112c897028a133a089c09902260c7411283cb07ce24344a3845906aa24ec1e688b51b9e0d421e5c31d022621f41e583e788c61d321e5c09905760c74112894702260f2c0278d67062a1f4c39a8c3118d10f2e4a38be71276132c486803108b2054c1c48ded116a0aec4e68d8d11321b7c37e825503c1089608985a1063a044c04c887d044a22d41f383cb12be39745f343e7916a21f44868e591275089618e847302260264504895f07ce013c112892f15ae26dc4ea4225921a089449d43e7857630c466e8be6844b114c2398a0912be15cc6d6803104c60aec7358c0b10ba1cbc11289d6863b044c69c831c86a30c6c10a431f9baa343a18ec4ed0226026406089d9063a013c1a8831f0f3a0b6450f43518e9a19441a8431d8182168c18e831f925e354218ec5a30a2a1944060831d13a2295c0a9879d0d0a399c2658d891aa634c43e984a105c61c7c59b8714863b19441f3868506360c7c18e8863114622843f288a9115622bc01881530ec5168e3a685150b4519466178a791205168e3c4815314f21adc2d1865094f330bc22789008d6f1e2435b86518ca239ac2c2889c8d6f03dc35b478992061e246178e6b028a1adc2d149d989da044c04c844908c6276402782d906a21e7450fce550a2a0b6418a8a5718d234c439584cb134a22a4578893486a30c541a8886b10e621c469f883f013e33e21a8c51505760b6418a868506a2054c6348d310e5e132c37089351202361c2b08031012234bc14880a1032232d21a8c2bb0d0a240c4a080310ac20d4464382551ca231321a8c03105760b6418a8685028a34bc05082a9055609241a849d988c6276428a84490182287c4e889d9143e118c3ce8a5714f2132c6c48d310fa60b4c17182e50e3e3a7c59b8881013e2c8a53cc4631ccd295e4818931115637b44a04a1f8892118c1f3868506360c7c18e8863114622843f288a9115600c40a98b7d0ec7132c1c485610ec61dec57a83ff080e35624ecc5151cd6276423184490182300c2d18789107e21446f882bb18f1168e34282e5143e0d74395872d0e5e1ccc4d986e10e021df462585a314ae21ca2d1c68513d619b433782e5094235e474c865909f624d448085a31b7e2faa52bc9030062273471a81e0943f0d5415d8cab10d634fc43949d99cd60c3423184490a46030435b883f1be237fc12a89d88d6f0c3434282e50d6e287c52b886b10e221dc2658a61871234946964a5798060c344ec8255055227344cf80a11126223401880cd09960e246c686de93b3276405082a8944306bc4324a1f90e60aa44e680a1111e09544ec46b78d0a0d5415d8cab055221ac439887709960e2405086b71a59276615d868518062d2c018899e93ab2b5c28b8a608ca715642ad886a89db044c27685a188e6287a276c113013213b402785a10f3a11cc3428653123e21e4548831517d21f4c39a8c191cc9194e28a879d05b20c542398395123e194c457895504c62b5439589a5158a2cdc050844516c5194e3ce82d90d0a3a4c329491f88e62822329c3950f3a22c448481b91bda27545808e728b43247c08944ed8226026432985a105c60b9423987151c9614546b984ed08e639746f68e9d079630922d0c473141214543ce86850b4221e443b88630bfe0c6c33687d30e6a2b541ae825d028a13b22d0c79d08e61a142d0895511620c6c6128bc1028a0fa22d0c79d0d0a276464f8e5d17de220418682ef0b412766131879d0d0a17244ec8907123a23cc457857306362b54395872f0e62269438086ed160a38f431449d98b92098c1ca86851cba156c2ff89f71146188c261879f19aa26ac6328a568f3b0d541588a4c8ca7044c32982d305c631fa329c09908e628244ec86850ca228844e6854d0f3a29e40d782ab054e02841868b351212194c44a8031028a055412a8b1f0e5e06443708d4705212cd61ca868504c62fbc1ad89070e561cbc01889eb181619bc3fa8b01898633523cec79d10f129e64e6809914f200c46908909184e221a53cc9cd0d0a148c53c8653112a051412a8ce506c5) (ReplayFast.packedGroup 6 0x148400780c106aa12cc238821312ba248c2088d13131228b453f85090a8a1794094805d112e026406080bb05a614841108811001e199c1aa828911960bcc00381c9069e073443d82a512ae0aec12a8199035e15545ff83588427148404c8145044220441f3821314920bcc0278bed16e50f9e131825d10f629f444b42138442253c1f3868f0a4212cc04c814510220d8439886ed0426225c1828a7d0cc621ec2db85670c4617fc5b942138d1e08844a783e7001e148423884b30426167c0274213929e0bcc673821310f5167e04c81450d1e0f9c1b0872b13d608844088c3516e51676179866287cf1a3c290822101320c3418a83e711963444027889710f60b8412e85c50332275c165872d04021c3c11145459596196c56d45218442306c290453988e2145c5bc896e8a4308841e643e784420c3418a83e7009d13ee505885a898f093c2ca8de6866f062419b4215889e0852236c84f149e088a20ccadf08490e3e1e883418a3e001a124cc0700ca092405d82a885ef17fc695426d84ba21e212dc58b14cd0886679800e84271eec3f541498c862172089c64311210206689895c801f003c089808119cd044e00780810226052448b86608293003c04081130cae253c60a80990226003c12d8081128a054c34881e110f6242c018856d0442225c109804f18321cbc37081491af9084e33084ab07f212fc1094221863a106416a82e1061a0bda0f0ca49013102060078c1b001e044c183885b060a225c179804f11960b4c04c890b04b6251422c869102a6249440788f7129e0204195821b0e561cbc398873310f61b8438986ed0efa35bc5d6822103c222ca110cd330122032452380a114b907864f586910cda19bc4d284590442384456285531b7e14e430281bd01460e3a040c11305e6078400780990182199c1aa82b1057622cc43d8b091a660a245238a5d038a147405b8081069e166402e803f151d086e018821a84b7003c40889a10226078422f86b084870c5427d41e183c2003c60d422b84ba2fb20f0c1e1001e253c48580991272203c47b81130cae08ac4a281530d22339c1698e6305e60c14183804f112e216c606896d0fa61f4415887350de21df44598d0d06be094412189571afe2d9a121c4cb08a6154c1c48af5087618140548b108457044c0f0800f1216026449c8453124a203c47b80c10456013c18a84b30486344c54282d3060e225c42d81451b6e22cc15880ab16822cdc128825b0e321c7439286e5058a0b1c06680c9040a03940468cce848708ac02781e1001e2574673800f062a242c4a789390a8a255c08981e1013203041828307112e216c12e82f5198222ca115c11303c2003c71f422599de270a0f0c099001e07844a28153022621ec15d89390cae2874112804f12da3052112c00f10f607844a281130132054c49c8a1d1216114c265822512ba1a444a7856d00620aec32b82430832225c11585e507f2146c265894f121621ec2b6803108a620444ab859d1bda0e2457a88b30ef617dc1fe863716fe0d04136441984aa066458f42438226003c04c893910220304186831b1b6222cc6c282431a36001a121c113001e21ec04c8153143a090a112c6910132054c007887b0576242c08985f51a2e33ec048878111960a4c3838d2883c3044c007890b013221ec4a784b303c2013c18a82251a260b4c01882bb150a0c1c44b885b028a1062112c1e1009e0c54007894f121621ec2b6809900620aec1c9893912ba167c34782630a8a255c2368b03044a0d82236c72b0e5e27ac380866d170a07a20f0c1e102250f961f2838481db1014340400f801e044c333808b08da003c69c800f133203b21c7cbeb17320e821bbc2f3142a391a076c0990226003c04580c101da0ddc02785af0f3a27f452543779c72292a076c113001e022c3c485a1013217ec02780ed1202240c60681530fa61cd453e888705aa09741af40ed81161e2432883550ba2185435b85330a4203b44b68377126503b60a983550c2a075c6d780ed194e0b4c360885086ef10140a9896d05ae2c6c48888ed0ff622a4340872b0e66168c26389eb0efa0e3c33689770e860dda290c3550c2a24c445581690e562c6c2908dba8d6f1e246f486b714721e5c4f183368ba30e4c3338a7d0d6e160c2e846b79bd21adc2b282d50b8a09745fb81f3128117ee045865101820d541798ccb1c721b0473887150c2a36946dc879514861dac265840505c21a022d1c565080a116458d82d70e561cbc34089a50e4227ac38984c71c222b14162866d0742028c0c085fb1731151634789e2850b15142cd400f942e003a10dc2d5083107861798ce0801f1684089809903c20a14027800f10d621c422985a3123e21cc0a986910996086c6a945a3801e022c2d144078bba39ec32e400f93fe022c15d85af001e101c48045af926e250c4b6843310b1003e04586510ae6003a142c667050a16ba2d1c6670b4516be1798a0319c2168e28a8e12850b03041798a0319c21e242d189011212240c38a8263050a228a2d1ca0319c21e2415d80c10e2a145452b8c910e9a24dc6f6895483c3168408980990b5e078402744fb9aae30320f0c1e110d6240415d808b120625b4219884a880f1a3c131808b1206340c60641e18b4619440f084fb10ea21b43ef886910e221cc0a98691099630346a987d30fa2)) (q (ReplayFast.packedGroup 6 0x87e459894512da258c44b82e3096a00fc0a7813d136e013c187829d0e2e269437989b30e560b14163835b0412080c10f80e30cb21224321894f03f3145c4e583d2807f276c01f89d90116251c34c8999128500fe4ed887b112e08944b18773128a09fc171803f079907563218962825b04b4348403f835214e4459804f0ee603dc1aa80c104f62634096803f1682145412781f919a6075213fc5891ced09ee408867904f61684305827f0bbe2af24edce6b009e084c4ed89e310c621cc04f830f096a0d746ae872b02d221c24f1c213018228cc0458681128e22ac1ae872b0c86269414d893f035e3a424edc8b3128a0c3c4b68a0c93b3352c43949d7861a2eec33c89d5898617dc28149d184ba34ac6c88622939b282471449b7844a21ea4b6c0a1015624e422f8a549187094403945478156368a1d6c8c30a8e0eb2497c4e50ba219da491c65f19d61faa48fc5f71a31244e59c844491db051445a893b1b022c4c57c835c8a870bcc71c8e870cbd0eb626c8469199a2f3c5598677072a093460483ad0cbe144417987ba839721ec0e58a7d1b8e136433b8c570a863722465c6610cba2b2c26f84950cf60b24563477b981219da1d7c447075e0e521f0c3e10cb90d3655984d90cee09346b488c30f760d343bd81311c81230e2dc84d919322acc1e884a7092a0b2433048a78f321eba20ec39508390f8655984d907c2049c33b824d06990f8655984d918f6263433b850f0c5a0f8240cc5f719f913b620d8638883b137c27643e187c210723fdc3d10baa250a3a8cc5f0ea217544a647eb8b5a0f423e4c55917b51eee093834c81db1a8c076479b8bb20f423c4ca590f191386270867a8ef7104426c8a5a8ee71a5458b475b921a2eb44a88d931d21124e1a184928eaf1e1429242498492074a02fc69900bd1d3634d88a68e4b2f1c1d144b986860a9a254ca591495056613185711ac20d6a096c3550d2a1a64408885b1272257426c879b0c1609341a68159025a12e42548df8854308dc15044b98972319a348c69112761a5449c469195661a4455689448e2b2a0c60346b79b6639c2039c07304aa00d2358c5e307a118de68b802d0c6d1a465598c6e8d03230c18788aa810302044a2466b8a9e26ba31bc77309a117ee18788b48beb19e43308b9d0ba333ac32f85ab07a116e62f18d9e8b5f159c0cc81e287a723dc40789251bf20f4c4d145a39162266443145a18cf619e426e891289270aa433d843d0c9d0b3615d8e3a825f0b3433d8493025d161e0c382468a8b0f4c1e84521848e19e227dc2bf05621e7445943b391ee2664434435392722664438434f840a0b12110c1a10525084e57b81fd85c62ae2094c51f07a10426320800e813306843c6407f9cb6003e110800f129e148448b81fc801f0884290807f03fa0fe40078df5112d003e00782210132042445982b1063614840fe84b3128a1a4410a893908c212fc601865706a6125c03f82e106561cac396872f134a1bac380812912ae084c43d834f021602444f2434f8442003c08488b301320ac418d85210966251434882151272118432b835306561cac4d2812912ae249447b804706130124121c29b053a06fc0de8b3c8427066440c41fd8a4201fc3304129958624e203fc2d304420424459831b01320ac4290800f05e6013c03f84b3025101fe110810911661484179804f05a60c6c04c82b1001e01fc094c9450d223a5c63489390e561184184407f81320884290830710b60514179804f060a225c16981091166204400780c106aa11c4109868f0cba25742088a2d0a12151453f812900fe291c49c81fd1682095443d4213801e11c4110810911661484179804f060e216c18d80990562306439589a513d62b1459b8b5d0cdd042611085210212084c48b86610a41084e00782210a42042429c838105a60c1c42d83b30bba161c29882890a2e0fe421641e1830a301a084c5210cae0884084885b06a607845e2889683c30884084885b04260d3c4a28521001e02640f08aaf009e0b54121893908c22a521a7c3070a410d0607184c3168d084e007822108e213ec084c221129e084c11085211022042444b83050cc20bde1a083f882130bdc11089450d2202640a280f70a420b84084834f0b42339c43d825503320d8c39687830b3a339c43d8663102216dc00384250a3a0dcc4ab85550a49168611089450d221484007809911960bcc1ae804f0e56090c4f589390cde130c22180b701e22d1c263859d87f2147c52344c790221094003837f16f50d3e110800f01320aec524887b102234cc1448a4703920714550410985c2185c3488099028a1484110892511ee003c1cc844908c224e4265834f12da013c1798ce710f609540cc83630e561cb439989eb0dd61c3c3be810909f235bc19884f5081a125c3ad859d0e9216dc11185a70cd50d3e110800f08c224e41708099028a0aec524887b098e0d3a17bc52104420bdc44b859f860a0f9e3308df507f10bde110894512ba14841f38691052a249440788f701320b842e283b303c2339c437887b0e561cb439787310332159c4f5870f0e021bb45e9846d044e078c2dc862305ee08e40c0804b17be27ec33743b3844225144ae852107ce02640a2800f07320bcc1a7804f17da0eca1a7c6910a42088446582f306be1f2402742138132051407b8221129e) (ReplayFast.packedGroup 6 0x17146958267018617dc0538679012a0c3412141bb8d46101422c8b8d19f9043625983ad07c1042e01f8035107e2184170887b10c6042c12e86990b9216d4395872d0e6226944d986ed0cb2128443987e908e6153431187ef0bee136443880ab18ba0a72085c87b10c6030443c8aa910d63344438839308a6074443b838900e61cac3ba810b08e621cc34d88c1140234b2085c9cd10f101ce055875f02d2280421d406788c62e9c3714035807e019c01a8073021a05140448d010c9a022c085864f1a7228cc2a684490376220445188a9115e22ac12e83890d46101440c8cfe83772ea4027830f0376223c10f888c8377013c1878ba904ba031c480811b0a0e24ca0cac6a3042504360398067006a00fc0608841108609fc12e815301022144063810b86ee193a063c04f17522d02039c073006903164c885dd14f619a421040a38cd228ba044c0c10103118c3258b391aa101ce2d189991a021934327810d0a9a165c2248463121224dc4eb80ab07122cdc38d871d0db21bc4137403580ce00fc44b885b00e60b84040894510de1cc4376872f0dc21cb4387872b0ebe2694351825d028a22cc4928089127202ac2278b13168225e45a58091012a013c1798293032206a44a785c5175a11b41138201008e0b2c01a830d054102264598081128a0b8443787310dda1cb43c1872b1356269435188f7124a203c06080a3129e17145d6890b08c20fd44ab854f12f6099c0448091012a024c21583730a4a0654062810a8113249404480a785c221bc39886ed0d462eb42e2872f0dc21cb4375872b1356269412e854f0c5225ec13380c681130b8443787310dda1a8c5d6890b08c2171439686eb0e5626ac4d2825d028a23dc492880f0142029c2228a73070e255c2a789af0a7e099c24d80888147246c21882e1128a21bc399877d0e5e1b8439886a3028a22cc47b8925101e199c060890b08b222fc4bb84970936028c048842d0706145c28a841d1bf1028e35184591a2e097406780c9187a18dc01480a309a20c5c3b8876f0d5a1d240dd82070bfa08f2085c6af0539031e0a282e1018e0324277810b009200d4082c3190539030e2a680a1014e0ebc22289af09860e1c24d84f50a7e030c044c2990612042a040c25d0966198417984b311660d5402783e105ea24e2039c95d04a2216c04084eb11662494060810505e607e410e804f127202241cc807284a3358c4c74073889e02ac0a282f5061e094414e871d0dca2c4c066809500e6089626680e50da1022613d84bd09560fe45658ad90c16022210ec91714f507e640888cb09560fe4565860b193218d42718270820b13ac42d88b306aa03042a6857f0b2a255c4858105090a24e4055838902a235040de81bf09d623dc492880f13ae05a436f8b13012202540498d0b0d5a2b2c35e865d022a0fe42728c98820b204446584bd09560fe4565860b1932197c33c84e305e6263413884ec8103257445988f7101e195c3338355128a02044b6898909660d34565893909aa12540718e0d028a0b8417a830f053a1c5c4d286eb0de61cac161835d040a087435281050faa02546a44067807e04b4112806703f20f141e5889887a711641fd43cb85c221bc39886ed0e5e1b8445a86a3146624345d689510b1a06a46af893b1b7a2c4a1e2c2e509420d5c0a98355018228cc4438459117e1f0c3ba87810b8626ac39a88911ab63a4428a861f0c3206bc29e8da086af172443789b51be507e6351885d10820b8c2e4825d10de1cc43768a33109610145d6862910aa1564566406784fe019c045894680cf07e4033808b111d019e2e4869905ca051412e83630e5a26cc32c872b134a28cc045890311de24543ff83571abe24c432880ab053a0c5c18c806686af163470e427f8116214a112c12d044a26644af4225937604b208dc4631261040633c89d50cf5019e0a282e106c61cbc370872d0e1e1cac4d28b4b01923894014809302021b3c0018067044d00fe219811b1132030401f822510c2044c2c68d5f13fa290a08dc225023621f4714827f0b9227fc43c427f85c627fc43c8699011621cc437872d1366196424b809f052214a4216411b844a046c69c899916e2257c2e28950842721bc66b8bac8237089401f899904fe36040a98d39146603047358dd5013e3a140278213052211240c88dc3061a180c1ae806d0e561cb4398872113661bb4599825d0eb611b432c82090406190c4cf82c7093a126463e811b01d909fe1128d390116387a13dc48507ed08961e5887a807f10cc01f421f8d462d3a10bc2d3140900fe64d812d007e054c10f821711321a6c7358c9306ba1cac4d28643166e08944484217843e054c13d887d16d2027c4cc804f042628cc4af890d04ba11645ec8b41092e085a13dc21f02a61a6c171835d0e561cb44d289b3013e2cdc112827b0b962dc44cc887484f7196424b86430789089604f822510e2118c6ae842b095a26c2112c09f156d087e1878e6b009d04b66218962807f00fc4ec8e6b009e084c09681f9811622aa096c0c10116251c447830f133228cc4a1869904ba190c1ad893f0e563a444d28b86807f00fc43d8897128a087c4b18225096a03dc73b8963009e22cc09b8773145a242c1ab896d05c6053c09e812d166e114c38b871d0a2a1bcc3788957058a0b1c1c482090406038c21d848b03f1))))) (q (q (q (ReplayFast.packedGroup 6 0x26b441a841504aa028c4a084b3154a0f8442b82f51269028e1fd88930382237c210800f12b6255c4d6841504aa20d446382d5046622bc0a98b41126a33442318955152a028c42b43fb860a198432f8ceb09562dd2051c42112ae070446f80a312961a8c46382d7029a08cc457830f112636841af87310dda2eb46798906814710844ab80c5132225541fd85b701450fee21089570c9a070446f86a30842255c11988af118e0c3c2a6858b0b1a241c43b8d95080a098c66c8c50866f096458241c183820cdc17e89590c7e26b44ab41c1906a0cdc17e89590c7e255c1fd833705f2224c17e8959038225542e482fb10ae0b4c3e1890719e610ea0e0c33705fa256421d833705fa07044ac40e581ca0b1a21dc63f12ad08ce119842112ad0cde19b828c87f7022c4a04233901226b450b8714838327fc715411792b2190c1fd4077861e0acc39a871f0e4e05ec1ae829b058a045c119807703ba1bdc0e044219012001c3208519129510763d7864886ff11f44a5837f0c86256220ac8770c8a20d41fec1ef00690fee4d0894a828710dc21a80a502850fd60d089c487d7019c471432f89421a5c19743e9858e0b1407280e717710f66374867281a3034466243d38c8222421bfc3d309662624238842506fe1faa094c42506fe04a21e9c4b308e225bc1e783c707a626246f0866087a726242dc85d507a211c425984110a12135453d89530c9e0f2e3208964878b173411383d90a490ef601a893d142e25921d8c601036e15021d6c64b132234dc1d686691c910eb6295865b08490e0e306877680cf23844cc83ad0c9e285c239838311a6193443388df135a209446c8ded113e019c1488bfd11c2161446e88db0762314c73c82a703a6130c265824b0cfe239a1d8c9ad18090ebe26680e50876273c36a43ad955223821c1cbc311c103162c280c5141108b62b08e2c80cf238403388d30b22192c033847711a5019e3278067142e11ec4128351180e063451540679916285c46c806711c2266443389ad104a022c46d80910c9a027c2bd8c07108e237c0d786e7045a3322033c8e100ce23641c1899910cd0e0e51589ad104a227c6f683bc80cf26b41cc806711c105a6055875f02d21e1c5af843a868b0d1446c43518c2a32a443343458a2a0d121a6ca5f1c450d166f688de865f172417386588377054c0dd4309882a18ea17bca3d14d90b464e1881a8587053417083628493092460342a1864e0b1411c866c85330f1c1e785f084ff10dc21a80af17c909ee12c85ae84df26ac4f58b8919622fa206ec47b1d1102fe05f80dc84db007c73e426791ba22140cc8866848b0c3c57842439baa001c04f8189052108f618389c5013e14ba10fce5b0a32001c10ec63f1029084e12a826c841b190c3c642078abe3152100c20110ce0b044124201857e0af440e41ff9baa29da0fcc1a90b1207fa0e8c343065e259c00788e482cb14541cb83b082630c3c0b2412188be13642218dcd124e04845598677131a04c4126806a824313645598677068a16c42a48612821714841684035821600d400b83050241072e4c8866915d10486675865f0cc2176c08ac4ab0df1042e00b8a7d006903b60558114818f054c445408981d21a6425086590536171c2dd820c802f005c03dc87d0fc2268471440178216030400b8a17063d005e01a80170122291200bc10b006a005c40a88b51332332c6a2808b1466257c063804f10ba251c48682d708b223b40768d5f09862ce466a40178216199c01a8121009e022404589991a8a28cc3a686511806324c69c864f00f6072c187801706ba1cac3978733134a1c84370877d166e31b414d82c7058a033c6208851126e240411b80e90c6d072e42188b11146029c456407b82361a0403d83e88243332c01a4115861e2832086c4df168d042e01a859f0259031e186830f048a013a01fc37900521c9201ac035007e031c3f080c10e29041e0c68c06818f00fc01a80c1063d029e2e187c280e70b84039403f942e00fa039c4a106ad00fe01a887b06a2225c01f803510f601cc053895d04ba216c0a282e106aa031c4a286a310de1cc4376810708c2242c5d681bb0f92253a083cdc719ce0bcc027885b020e0244699410785c2257443787330efa1cc4376872f0dc21cb437586a304ba051447b8811101e0f4c48589a1129e1714085849707f2041c09c851b01d219ac4ab410b9022197456784c7181230ca063c87b1b8e13644c481cb0ef5029e40882f7119501ce1aa8ce706162a5c1a18b0716dd00d601f803510f6218c41f8861028a0b84085887d014e21c4039825d018e030e1798ce10cc217d42558347125d01ce4318871015621ec0a28879155221ac1c9845303a221dc1c480730dbe1cac3ba80c9019a024404a8093005a030c2398873021a031443a87291a82275c0df81bd06b22e8412784cd0a0610ec2fb87690c7604841fe80fd09e5043643d847310e60514554886b08a602ac1c480730dbe0324066802d012602542a68d4106ee06fc0de804f1742275c63680e5099a1b4438e40c390f22aa443588710c962824685854d0d0a350427581bf037a2e8408a84cd09ca2c5428140a785c205143ef886910da218c1aa80c108c6334432588790a9a097408688730d4621bc395872d0e621ccc4d289ab0dd61bb43be81bb10d60fac5f1887710ea) (q (ReplayFast.packedGroup 6 0x1ca054c0a10c9e09c4224847b08ee11cc49b883712120e4c4a180a901561934458854d083e1f7442c823f14de258211fca9b11920e2411f8aff07120a1c0a387470eea00b41398605153e0f62143c3270c0e0f62139c27309e60ffc6448b5b01d212343b042738936127c644402d805a2d12138c4631226357a136cdab15c109ae15482a7014206bc0668cdf0dbd08fe26184cb19aa24da042c367047e049404280208393072413542118422385c079426b851a320c65182190791072646488e10b5a07240444241935a20da0e4c4bd09563182002c005039108ce0028d8a843b0014263415b800a056a01ec0050079083600282dc838f0014318411d800a04720e1c00504e10706002833882f300141354169800a0baa077c0050c05036600285f2811700142f0406b800a03ba030c005048101660028272804700144d04021800a01aa00fc2db07d1007612c8622800f001400340138c1e0cf433f4005803a0e0c00281c101161ecc06c81c30b2e1dac00f8233052a008c0098d990a35004e0e18383000a00740eb81c10f4e09b4515808b0f66165c3b5845901b2101400f854d04661dfc0f781790f2e02ac6a08389043a04040a881bf037a05a43d6830d066a1b7c3a38301009e349c3ca8029028e2c4c1d780930025007e00e8383083e070a00ec383000a0074679876a803b001400e8a4b02f21e5c1c1876d046607043d38ded0931007600281790f2e0e0c00e87ad135a1e9c143820c803b001400e8a2b02f21e5c3b68383046626b43d38ded076e0184513401d800a022c3d98405003e1db402c802104660abc0078263003a1a8c3bf8cfd0bee2cfc0e387a917761df433e401f800a022c3d98023003e112422584450f2d0076002808b0f660e0c00e801f026e05340a987950f4e11ec555451b9aa21e5a1c1c0211021036606c880c831f14cc0c7405f8706017a28ac58100bd043e087805e849314cc12445078a663022277c5330a8513b629987e489c714cc74344d18a662272263cacf00bd13066c1805e839b073402f449d9656017a24ccbc300bd122e2998c8e89132cbc02f447d9a02017a0e7c1cf00bd0e461c8805e88db184402f443b8a3a017a210c5330b35107e2c1805e882b15f402f41d38a66074a1fdc5330c250f862a5805e87bf183402f43dd8a66266a1dbc51b00bd0e5e2998396876b14cc2cc43958a660e521bfc57b00bd0d5e4fc805e843b08cc6f6821d0fc10a1e01088110466145402f8ded0fc216340e1426d800a0084007877f102208cc14a879d0069087601088111a72190c4024207897a19720e1c0210c9a20420bcc1790042118c40841c18042204423d81798042193c40840598ac215b402c40d980422664408408b8042022c4084021843a0fec01040638baa1972030c4ab06ad00860108061101a1a7c51387ec80c329ec0e0405990121454402402187ba070c01080590c921124030809d04d9016602c863f102a19044028023003a15340318381076a0edc23880d907be107c33140d98a9a177428a8531040e017a031c641100a1fcc2ae8b8e80c300143d3863f102a190440287f70ff2117449587f280430164031863f102a19044028021003a0bf418283e1050e01843f08c5503e9018631f881500c212cc00282f314520bf4515823307c2203418782d307ba008c00f815908920dfc2248641100a02740398aa70ffa11443f940618c7e205417e805900c60c141f08287101a08cc0028a2b05e628a418783070f2a018400e801f0f6605e40a684150fc217bc22487f7013a036220ac641100a008400e81a903e90f86002863f102a0bf451582f314520c1c3ca83050fc619044028021003a0f843d9814d082a1f8462a858903f5105611989a9171d0f8632088050c7e174c40a41c387ba18fc40a8641100a08cc00287b90e6a0f84515841505e60c141838a290fc61e5418781c318a220342e98800882b18fc40a86610c7e20541fdc641100a12f42558e3687c30bf432f866119d61764255876687bb18fc40a8641100a19141198295057225a415b87d905fa1f8404e8ce2871f0b04324437f888a1fe21abc4bd0ecd0bfe2b981bb19ae213a119cdd50fcd07063208804829f20dc43c89371c4e22c209ec79b0cb904862308442822f0bfc6fa40c78d462d3445f40a388f21302046c263109d0226176866080e71194214405f9012045c02f82f30cc233ac32f84ab0fd5017e2108957135a231c05189590382237c16c8421001e256c4ab8233115e0c3c4048835082a0ac4039894108e6022449a8b3701561c744d286e50e56017c4aa8aa9120e1fd401880cd019604dc0488cbd07ba0e3a044ccd1024101ce0398893046622bc0e088df106a0ac4210800f12b6255c20a88c70146256416c830f123a23cc063872b0e5a269439089b31aea0b14163893519a225544b9808910ad01ce11988af0382237c41a82b10842003c4ad8957082a231c051895905b20954046894102a62d0449a8cd112aa01cc1ab8857092e027c6ae408d8382237c210800f12b6255c20a8255046622bc41a82b1118e028c4ac82d9061e247447988070fd20dfc2a68395120e249c01889350fea2cdc0558b410e2e1c6c38e8d4d027a053c37986bb0dca06c40da86cf058e2c14065808d0005028e0e088df0842003c4ad8957118e08cc45783fb1126) (ReplayFast.packedGroup 6 0x2d452e875880e701cc0bf82ab0f6e1df4620814d109a0c1c52c875885570aac039821d00d20f041df83b900aa014c02886490c82157463e83d511f90aae1e083bf077201540298051097a12ac32083d10a2e31f2039c17f00d20f041df83b900aa014c02883f107da112422d882b17f20274262848d192e01cc4528e47029a125c45e84f70f7e39320bfc27302fe112422b845b11fa20ac04e842b070214a20bfc86d04e60aac15e86a1043a05fc20e42ab91aa0aac490833984e60bf45018528855709cc46a83af10da05fc1f883ed0d3a0aac3d48a270efa377216ec21d0a3a1f3a155c3f307da18842db898684e7249450b806882ff01a410e855f0ac2156c49288fd179a2482034c2dd1222087403483390556246413989ab0f3e143c1a7892102fe24941f883f30b2e23f46cc892d14fa26b4444882b0a02140c46a88a505fa235a16ec21d0556143c1a7842102fe33cc49242ab8a1e0d3c490833902fe24940348911043a0fcc2c6858b10da23f46cc892d05561e7c59f88d505fa261c16e8a26869f05fc4928069043a244428785910b2623f4436844b069e26b4415450f82fe1934492433982fe249410e8339124215642ad850e867305fc492821d067224642a985550a1f23f4519886c867305fc062892482ff08741e083bf07720154029805102fe15342af855d0aae154443688fd12422a1c63e417f80d20ce446a86a11222113410e82ab083a1dd415f8c41105605340bf4339922201a4226821d07e20fbc19c84d7843a155c490821d07820efc1dc805500a60144287406980d2135c28988d48a1f1544287447188e2193a26bc521043a0fcc1f6847309ae13cc24681370a5614241698305111219742db851b1242155c12e8ced0c41146e239851b09b914ae23984dd0d3e248432e851b882217741fb44d788e608741e083bf07720154029805108920e9423a88fd1056157415f841d0d3e2484320865d0bba31f220ec2ab0839123615e82bf0a3501a626b8069125a244424688d50a121a2c10e83c1077e0ee402a805300a20fc41f9830705e6325c45e8473062a19c43e98bf30e6a23f41d2852b013a20ac15f8c188a572a9c294c64112311236034848c89af01a4496800f11aa123617e8661094e135c24684e880d301a4290c92509770fa43274069896a12ec10e891107e20fbc03488fd0a420ce422484550a2220aa290c21d0a9a157c2ab855110da24843a881c3082218f2034c21d0aba01a43b2851d8db209ca034c21d122211441f880688a3721b44c1882a8a2711cc51344e7813a01cc68584e708e505fe0bf884c8a23027423984288a1f37dc63e450d8cc233ac285c4a707a114262398660875f116c4f9882a803f0b6c00f413b82760eba277c4ef08f9141623d810684370aec10d43b18d1e2fba1cfc565073d08f625f823c811b0aec046406b866a01aa180c3a5060100b622c802c85c7156c1d8410b8686042a166c2e3059914063518bac89d7049c69d43fd81820ff2242c4eb0909106e275841a89cf13ac27344e589d61392069c51101a513fe28580d289fb143c06944f38a1a034a26ec50901a5136e28980d282db05b4069417182e2034a0aec15d01a5057e0af80d289a7134c06944a7894e034a252c4a501a505be0b780d288bf117c069446b88d6034a233c46701a511fe23f80d289b314140694417882e034a209c41301a5104620880d289af140406944d589fe034a263c4db01a512ee26e80d2896f135c06944b589aa034a259c4d901a5103e20780d2896312c40694491896e034a245c4b501a5120e25d80d2890313f4069447588ea034a239c4b301a511c624080d288d311a406943e988e6034a1d2c47101a50e8674183a0869f0fbc1f680310ac20e94155874686732b0413942ab935609ca13bc45100d109ce1f783f30a7509a63218e2e848f33ac33085db153908a628f8006838f114c693412f84ee09a4010406b930a04bc0e3806a82370a3419a8b9306ca19e40c38229048d034e6088339128a193c24588db128e0ce4007894501a620c42198853129209cc0628491111e0b844a183fd10e6096c48185730062388460182bb0892118c08d80c3009e2d04455835718160e24135872f1a09034e1398339128a122c46d83e908de34e43278ca1126221cc241890301a622ac3408abe81a70ce44a282730c9e1ecc0d2818d0522034c15542738672251413989ad106109ce19c8945128e131c684888f0c2e24fc060834f05e609cc50b84e1820e001a263c93f0672251424588db001e25244a389430922223c12e89ad10620ff44398199057610cc60184c705e6013c139864f089211dc481821b161a07c2139c339128a013c24588db001e26b441889470866300c4a483fd10e60aec45586811352086c13944c78672251424588db001e251c4a486610cbe0cb425585ab142e37621fec1d707f912464a38219060a1984675865f09562e42245c339128a122c327448d826a0d9a245c48b128e108c4f8448b944e251a0c2c2fd051a06b40c28a17180d10662ba8af287d3251c179865487b3119473743c987be19da1c9c18f05950e0e1708b2c869f251c330865f19d612ac3fd43398f6619044cb4327811613840104301865a106200fc34f003d0bae24883d085bb33ac2ec848b07a109ce244890284e31e6437e423f813a))) (q (q (ReplayFast.packedGroup 6 0x10e43388791bee21d200cc4cb089a1a2402187750f5e18fc324864113821f4c3e8871f0de20a6c21a80190a6e31c4038804515a60c1c04b40458296336c27c838d08161c8c02240718d12010c3d7844d0c7e19044e087d30e3e0a6c324801909961f4437884350a6e31c4038807709362b4c1838ca110ea0fd4003407780e20eec34480430f5e11344e087d30e3e0a6c0d7864909961f443788435070e14dc2a683e10eea199c278839d04fe0e3411887430eba103430b83b70b6501c6344844d00861ebc4e087d30e3e0a6c0d786490a9a132c3e886f1086a14dc1c383e10bee006421883710f9e19043ba807109e20e7413f838d046e1d0439187930aee187420085a9074101c634480430f5e113431f864113821f4c38f829b0c92006426587d10de210d429b8c71053a02bc2188371015a01dc650807080ef1c7c6fd868905a61c9c18282fd05e6013c03b82c5110a03f61048203077d02b62268649086a14dc320863f093e2b4c04b830718e1025e65080798c8201c643a806f94b2001a022c7930aed010e3448ae4803306c40da81b9035e006434482b7042a132c22684310a9a15c42ba81dd03b215ac0ef89c10fa61f443e789eb0e4e1c44378877d06e210dc31f80ad04fe10d41c3838d07c21d042fb87370db6000c022837b00f2010c24d80970d7201bc03884f880871cec385873f00860e8203ccd5300f213c2021c4a300861ad407f80fd058e169410581630b5101162018331008a13c40a583d7012e1ad2144c4750851091e1308cae8467381442141f992ce0e6429183e90a5d066e34b8b6a82e70b2c167833315c504c6123865e80bb066c5ea40519c5e014429880070796285c4fe405180ba379402882fd12cd01460288b52819f117c214405d80a225945a9896700ba2ad4320851712a5017647381f900a22d4c4b386610cba2a5442f82d9119e259445b85310852024414480cf0d3e258453d85d507ee1a84180841109ba136c25b817300ba08ca067c83d028a0c3c15c8b1b0e561cbc4d286e113c204c414d893d035e10740678649004a15340fd441d8f820f5472942d98d6e2d4c4b341f980a225940fc841d119d07e6298883d116e0b6422f893d01561124028896505720c3c098871d134a1b94395863f12ce10cc42f814516360bd4066869f049e00944b081f91ca50b6622488b70a6220f4028896505721a840a9841d119e0c3c16c872b0e5e26944f081310536192449e81af0c8215342308e8f12a5107631f837712cd0b661878e4d06ba217c16c843312cd014645b8531107a075c50b847d0c9e14e469c8999127a11241f4895312c202ac20e88e71b3a014438e87a90a02226c66589c7119d1076327841d12ce289c2118db308311076299885f1332258469c89530c9e0fa40eb85390a6220f420e80a71136332c6bd453991d61932299c2fb1bc914c66d98d1e8a5f11cc1fb452b88e61972257c4af154514a6157830f048a269c58144eb932a08b20e0c2e90382366c275805880d70ba403543dd8baa0f72290c4910cb914760f18b5519910ebe2ff89f517d1083617d820c81d70aec2b3819905aa09742e286a302a6213c18e872b0e5a1cc41cf802b004e1c8438787830dda088c1e285251a56081410482030d4e0df42fb87390cf20ebc02b830d01d60b1a1afc6a3029a0d7c5008d168a371404287ccd706bd048e1b28367024600f2074c0e701d20fba0bcc33b1bfa05e41b2450d82be05c401045038c9a193c2a684491815139e259843e89af18b433b44d3896619ea263c09d01b51316252896e891b04a400344698cba13742ea84d30601107620e8961085727fc5a8441d883a33cc487441d8b920b9c3e184ba834b0694003441985fa0a2a1a7c37d0e7a0d3a20bc09d1515104e3518b6a87e712d41e8413d932211cc09e405187122ed200fc051003d01de028807687e3014446143ef80a2262a0a0c05102810fb60288a0e878301444df432180a20c821dfc05113450ee602886c8875f014435443a180a21d221c8c0510da50e0602886ce80af014402b434f80a21d5219cc0510d790c8e0288bd685bb0c940dc82b5177d0aae34382b7064509ce17e828c84570f4425a849481a7104c0b880d2816b0b0420c405180460142043c2c1161501ce20784b109b901a620b808a80a3246402886431251018e1c88d6480ab13cc04384dc80a309cc0398473016a23540398069045612cc496868b09a6131c028892100aa0874212848d09ce0dcc415806311fa1574155406380c60c02155c3ef07da2bcc22e83a0845701cc028892100aa02d4034821d09e613740438411072a11040928a95085202740b9405580e6117c03440538922142a028c21d016a2354039806907e60fbc1f686170d3e155c028892d096619ec33b824d0a0e197c182888904ba33fa028c21d0aae02d446a869f000e0144029826314b221b2029c3f307de0fb467f4051816a23541e0805100aa014c1dc83bf043a01cc034845f152a325c2398429013a20ac0a2830505e6222411588bc816b08740398339124202d403482ab124a1a1c26b83f105ba308a155c4690c9d05fe17e8d630a1902d603982fd00d224b44c384b3172e1432039c17f00e6235474a875880e705fc05a86a100e502d60348925001e24b41fe846f105501ce0bf806900e60acc15f88a51056) (ReplayFast.packedGroup 6 0x277c3d7401d8d3a00721afc35f080f12ac513435f85fa248a04dc2fd0136289a0e9c7ab0f521cd43be835e8267193c0998349142e14140e98c068267193c32686790cf60aa4315843d0266058c32e42f785ee38ca201c4b90eee04bc125818b03a50b6616c8a64880311dc21041e1851a07841244305860a044a1fac25919ed0f5e2e28bb2845719042038832827b12ec41c83f5107a08ac33d84b5027a29b2115c40105fa12ec41c830d0456080441282b31042100c1eb84730a5616b451e85f107c6063c74d422b87ae20dc201811308020bf4412825d097620e434f82f310460b4c1fa883d06b61cac39084730a561904163883301c617a42ec822a880312ec41c840114d910361e7882480ab13cc02a80d88813044c201cd07060a19842ed8052880319841fbcdd700a50f5e1eb883d07eb0f3c289882487af0fd41eb805315b2135464c43d78cba178c2ea83d1096a0fdc26e83d707d220e21fbc5e30baa0f4425a84d687eb11cc32e85e30baa18ac1e884b50ced0f86029865c81ab0f4424880d482d705ac3d88b3e87af29ec536422984520cb21e9ca3902250f3e17b800e87971c3414642358c5208d431043bf85fa381a1ddc961001e019a1dac953001e23721d0c1b904390766330867903b214220a4c56702910e76679890c872f3664650427f833215b412c868d080a09fa1c6cb391abd0b4612a8821055e12646688561037220bc1c48cdf0dfa1cac0f182c303220b4201ac03510390dee41d833111690dc64d6882486673824431433182a60ac40768e7486030be45e4800685ff104423442ed88e61094259843f074e137216cc33b13920b6427283cf07f6334c15342d9826629ba129c253036e13ac61f42ad86f20fb205dc0bb05590b3e5cd8112829327b468c407190aa01c40a4429d85e6142214bc5bf0b9a0e8212fc25f159109fe2e2827397622f7211bc039116508c633b8679067e1392117c3b719e2197a069c4670966134c069808a842b0c3459b420b874a13120fbc6a11c9904fe09f84c88387117c1fb4135826a1392042c08506c906ee09280208027004c28684fc831f117c212411380460f4c089416588220e940b241598cf2161c165411382b2225444b820b113227fc0894159842a06ec44b81591a7221820acc897031e00c40fb840508b2082c44c8159142e1de444687131a4e0d5c089415982b22214105889903ee08bc25081c2845f0564442820b113207dc34b818f161e051c0e1c84119021b020ddc20b03850566105889903ee1a5c0c7800f02b2226c4308263042a00c422c8573045e15cc13182bb037508be0c7815910c20aec44b81f702a61eac3d187350a0627a464a8880842b225c105888704b6070a105c215110a063c0ac88610576003c44b889b03ee082c169822f110e08c424c889518b20bfa118c8970462193c50b8505000d08c60c78215110a0564430822f110e158401886570416311c44180c1112e22046f68b21111a098c6688894845f33cc44b421585fa082e44b864f081219820fbc1f70c9e225a0fbc3e9112d07d63e58d3d0c99076633b813502c5070e44886431131063e40f89ad112d056644b800f07fa226a097cdcb152d043622f843e8073315c523803904e614641e64039825e30740ac887b11c6003c4b2824319ce371c0e184b9154200e40108c5703ee301c52380f1021a0c2c28c81f500fa07dc1da818f0a3e08bc2f3862b186637e2086c10d0a32147c1da83f9159619720e1ca6310f500e643d88e3001e25946e3812f1542008401c8c5703e904be0ac887b0386242c0ec88e3001e25946ed824319ce2a8425c812f061612e45508243180e001c0788461021a147c1fc812883b3076443d41c390f6070c0ecc03d1bb62a820e1c87b1bb62a840ec81c312b9076643d8aa1025e008c471800f12ca21ec60e86171b8e0e641da8c571b9105660ec887a824f11e44c140db8c822532041c0e10106136a059c2bd0d3e056202dc0b3013a0aa4093805b08f2036a0fdc675133907160e281a103f5077e32089048313001c0c48d1e83bb05bc23a80e083b326b46778d1e8363134442f41a98c7e24320b6c38919bd058e24784e4829711cc331411588be139a07fc3a512dd03be0b6815d0041036633b867b01de036412687ba815b120c33040a3874a104426d409788ea342a038ce950f29010e3d789ab17c100660218019064a0c6c31f804f1cb623941748b2510fa0adc04b883b015601c46504097813a30a2021c019064a013c186831b0d1211340218641012e028c26589f3194220cc15c80ab086e1d7c4e787750f5e1f343248cad0c3613e43ee814710a9028e02286610cbe3804416409796c20bb43308c6317061d42021c043057202ac038c4cb089a1a2421b87690ebe273c38f87af0f9a0a7c32485351959010e00c8325063611343448043056e06e42af86490f5e26ac70188650c82013c038882511a6290446e407193e601c2021c019064a0c6c02140778baa0452038c2ed106e1d8c63140438c82013c0218d1d10e9010e022806e8033132c22686890862006415982b7057208741cb86410c8e27043e887cf17e61bc436c843701420a5c29e85ff00e2010c03b8825106637dc41b407780ee241401d8a2280ef02740d480a30832234a038c63f1cb621f441d80a31219011617982fd1171)) (q (ReplayFast.packedGroup 6 0x239432282468263034c14640178c8a003c00b8131048907be0ee80068263005c322800f060a04c20b7c16f07a106360ed800681ff08441368660802f1914003818d0a3226b410e8355097607743278a1707a60b4c07f8477180e013c00b81ef045d005e00b869b04e1005e45a883b127624341878abf002d09a645a8269107509e61aa822f975608ba13bc84b09da206a138cd9706f60cc46e8426d82de0cb2134c93b1bda2432133c34511a5098641e88b706fe33446f6893c848f190c28c83b4848b09a44b3424186a20dc2117ca4d1041039e073800682270abc53a40438086044a115c3010225086610c8298843f08641174159843205620bcc179022508466838112841729ac08941f78bda044a098c131022507a620b811283cf08440894185843206120eecbc90225045e08b811283b72a2c08941c38432099a0deca51022506b61f381128217086408541a383b6044a08ec11d0225067e10c8c5883132a34089416f8bb6044a0b5c2190be1059610c81ac82bb0864141415184320c2a0a0c5e5022503fe177811281cf068c08940df84f2044a06dc3030225034e17c81128173086405c40b1991a044a054c30d0725028e54c8112811f09341fd407580362574525851901b5006e00d88e10c8a0eec1fe82408037006c136804e8037285c00d88b103120c7a01fc0e70126023c3b484388037285c49b80a911ea202c00d885900ea258469c84bb1466193432789ad08fa07bc4a689090a9a112441b83891a82051c0a881bf037a00fc04486ad01ce024c047876912f90226190813b067101d605489ad00ea02246c78a33035e3a4413a4089864a285c49b87190f9a3a6425d407592be3a54525401b85f612a2000c21f003600043208043022614a46454043813a2a34003401b8002157c15b80430c92112431f801b104a20ec1228a95027a269440d872b03ed006e2af82b70086192400084490c7e116c05a84550036070c04488e504ee0c3c131848b0e960514569401b8c8218fc46e8e5b045624144998e5d086d000615b855f00861904324801b000220cc72d845b0a25000631f8001008b0d7c41d4001856e157c31f86490002116c05a8455038617fc044890d1276034c4b3401b8892006c0b781b90abe0adc04e84c703ba0a4405080250322279a00dc44908ae27cc00d4043856e1ebc4d28af1061a00042fb80430cf202c2021c043056e18fc3d789a5037238444b382fd0cc212ac17e8ceb0cbe37ac2ec8e5280870adc3d789a515e20c3460b80008017027406740018002010c00584b302d611ac15b84d3061a01d451a400b8002028c06f80ff0016190418d88dd1b8a22e402283f71bdd03fe72980df119e002c186863f12ce0bcc6d88def19d6375c17540df81460adc058807515e102c61878ab0814701d40b5800102de010c23581b90abe0adc005820b061a0dac12781e9004a2e0406f4043808600040b581b90abe0adc14a820b03d2009423a809d017d010e320804304c6322c021825902260be40b5800102de093c005830d06d1010e31f804312be000405188e502d606e42af82b7013a0a440ee8191004a082c0f340a3927600042af82b7014619044a88165121a0e2466140a382d60274000830d0636259c14484a509622e546354097882211fc239809d01461374685815d09d1010e000816b008619043a8809d012d010e29580018002010c22b844902d6006c011864113e6237200dc6410c7e254451f890c801701d415b8af080030adc03a8af10d4201d4021844d08ae11240b580c10372157c15b8295061e0c6418b80010a821e444d587350e0e1e7c31f8641009e2bb414f80a10016006c05880ff1275002e1318627001607a420580330d8e0ce2058c0b104aa3a2c08940ff92a2027413840b18d423a2c557811305862b4a00dc94d147e2422000c075003606e42af82b712fe0a7c3c88707000101d62af8d6d0e35006e2af87990ee900060218457089a0e2c3a286dd063205ac06080b10002028400d831707220adc2af824700ea06e4130800b03c605043a086f5070e0c3c350844917c21e4439a863f0c82013c0cf82c315a603fc1558441098613dc24b8bf904ed0aae557893a84ef24ec1ea890c81ff24cc4a88bf910a9010e021816b0372157c15b863f0c9219044bf86a10d3a1a243c8878f0e3e1bc4578829f061a028407f843512a103fe13b80ff077e238213bc967013a09c449d867b098609dc529890c82b7056c1b5427188ca1114659839482d7008c0b540ff9bee297a044c473011203fc3de408988e60f541ca81150f82397415588d3011222ea105c55f04e1070e22e820b08e629ec0e1420b921a24ec10583d50a2e12c463541c3926e0f54484416b82d618fc20c81c2845725344a88905126611cc17f41c38372157c15b8e5b0c8225fc3c8822b08e61c7c4998def15e2117c0278325038610de1768952883310642af82b708b6010c32086491cb61a8421ac8dd144e10764c384ab0ea110660dc855f056e107422d869d0832192220ec55f056e107472e869f114e1904579864912a2254c482844908aa0bb4499441d8c82254428988dc84571e4438f86aa82d7157c15b841d104a18fc41d813d04561a8441b816b105210d4320864910661acc4b8443583721ebc3dc89a50e0e09146b58c45104510761af8a688833) (ReplayFast.packedGroup 6 0x444b082590186051c06280eb12a6066432786430892259c6798185121e22dc15a81f108c62bba075c0eb12ce0bf4326852d051503ae0088961002e172417387c30206243a062c0c312ca03144a9801112c2005c326858b121e03ac4b385c905ce1f0a075c64d05fa149a062c9650c9e190c4b382fd1429030e03882fb14261dfa057c5730335028e230848c8137045422f82ed07290256051800680e3304c00880710976025450b8cf3036101c625d864f00e211dc42540718c9e1124008885900e220fc04a855b0c8a0e642028e4f142e206c428809b04ee00c442381c704c60aec607874e812b285c25d835710aa025442e8071107e004442c88490fb6005c4d6881b015e217c061804f01d6211c624898719d60764236816a815f26b440d801709761224425835710aa025442e8071107e004442c8645001e09fc42382b5030a08ca04dc81b00e220fc00882d909d901c63228071108e003c42f83fd135a206a038cad100e1025656881188117314c0b24077814a024c064407380460ed202ec4331d0100be0398424802326b4008802f0c8627fc4194011805e190c24c89ff0022285c499401180ba185c045806713fe004401784bb0d06132c03b87dd10a901de22c8a6080e70e141e3840f00e615e426d4011805e0044215405d9552267a017c64f07d200bc02e89ff12a1017630b808b00ce289c017861701161074033402f805e017430b808b00ce266403b84bd144d01de17e8a2700ee197a02ec02f133221f2017c6170116019c4d6802f013620ea017ca17005e075c29180950c2e022c03389ad002e126406280f70c9a16443f888e9121a2404057804f00ba0614451405d8aaa06640dc82b5108a0c9416e87170e36095c37986bb00ba007a062c02f0c2e022c03387dd1552212a017c1d70a46185c0458067135a0e6400b8499005e285c06282fd140a061413b40c58fba2172017ca1701ee185c04580670932005c2b6839903ae148c04a89ad015e013c062818511f224ec2658389050e0e242b6803108b2075c1248c0702fa06bc6648a070f1e1bbc1d1802f0559031630b808b00ce12641cc89ad013609a2057c1d703820ba457082691bde05940c38172812b185c04580670022259c4ff89990c9a33cc008890f037a21fc4d6818504c1022e0088645001e022c4cc887e8117022c008864506aa008c1da86430022191400789ad1552243c1aa8023076a15b441e80310576259c0fc84990c9a10cc50b815308b2098442f893d0712005c135825505c23412045c0110c8a0d5401183b5001e26b4554890f107a1cbc380899910fe0aec01888d1002d017e1d0829a80b302bc0824011935a022c668864500be013c02c8aa90976185c00880671332005c24c827905aa00d413482550d3614a44518821114222a419984590ac2054c166825307122d2c593872f0326065c389802f07d9022e02f80590022266424c80170486285c0a881e080bf022c4cc805f0926100a045c0590116307c41d408b8116334402c8aa90976185c00880670c8a0ff427d8499006a09a400b89c305e20b340ac872b061a269432180951146151c4804095834a082a045ccd100b22aa425d86170022019c322808b07fa13ec24c803504ee09a400b84fb059a1cac4d280951146211448040958d360b9425082cd0e5a26cc32c85cf0b8213ec39589a515da1ccc3be872f0e0209540a98459045a34d44de81b9036e228465c88a88117016455484bb0c2e0044033882910761a6c4cc801705a2207202cc059009e0bcc217405980b2266425d8133093101ae334820707a1016666880c5155212ec30b801100ce19144cc8017093210cc13c803504aa09dc0a689a91146208445688a11152158422c8031033223440f8821b0a3a1c1418881b30dca2e9465d83ec802301640bc801100d62aa44dc406b955201641ef85f7002227fc0a7806b1202022c45181b91a321e4404a871f10520ad4355409580b200440fd813081170cec098811a80d700440ad811d1145016633c833f011601640358011133d01ae2c88308802307d40358c33135a0042035c64d0c560772008c01103ea27fc0a784990732046c203818c802312644ff81f5130a0c9c140814f041a01b42438645002e01ac027864d0a9a193c224899907660d4c3ef881d107e0e2425d811b10c6060c0558101007e0c3409d82a3037e2e841c0809506f206740148049052e00443ab420b9266395c41941f58c9a07743158a17046212ea0eec9ad142e27fc0a78987093226641cc811b1c320636321826882f318bc326415b88de0a54668414f935a20cc4cc887509321934554854d120a056c45681b91a82053a0adca170235053e6688932826326140ad411d91fe193a08dca6f1b8207d2073c6970d061a6c34983eb142e193c23b89ad12c2039c1ab827481cf01d416c814e816301d443c40178162034c00b80e7022f33cc46940e7802e02c40698a2b01b6211c1b88067060a239416984bb014e374a058c0b101ce108c32740e78456076c11740b1831a19843278017079611dc231809f1662039c25d820b023a046c09881dd16ca02c43b68179009e30b43d387970ed61e343d282df1bda029c24c8a4a81cf039c1828661022e039c00b882d0a3e08bc08bc0e7022e0cb451380e781ce0842117c0171455084600380170262)))) (q (q (ReplayFast.packedGroup 6 0x11e428841f58c822312043c091013e051404341ed985a0a4a0eec2d300dd076e3208962800322b400088dc83b3064c0cf410d80be04320e9c05f00a1073e6b8896283372fec0d241978336065c01041cb90660afc46e41c38b9a127c025837507b5070617e8132837f04b458d8c69013e0b4c16a81da826b238400988e4824b237408bc0670c82238a08ac45f00be110a05ec0bd0851019e03380cb869a2392033c0cb00ce04541d6847708c60fa4469839711b1045608b88dd0196019c08a8a1711b2366425d4115822a285c46c411588fa219c1b88453002e032c03384bb080a1a3426581590f521df41e58d17028e06aa065c011024a219c065889f135a33cc469864d0976285c08a8421039a001a08aca1711b2019c202882500620d5c0e387471356288460340cb824a219c0088295002e090408a81bf11ba070c06588d3091232dc575830d0dfa067c4d5891e8197019c00b81bf11ba171409288670ace070c0088115052a09041b889ad07322f7437f87050f061b942928373026a192c06588d9050a3452065c0310156114c0f680cb0122109c2398147036104d60df88dd002e04940e1886700ce159c2e28011022a0a54120837117ba1bfc3c1852506e61c043d187050dca00c4224846307d2236420280ab0c4a032c2fb809100a2067c5738134837f0dc40928867075a096c2318266837b06c433041258c9a26b450b831f083e15344d68825142e236451988d308a6227c09281bd1a9e0c3438e8b36837b06944ea819e83770c340cf41b999d6040432f408f80a2023c0d241b7832600820a8ce61054d04460be863881ef03dc0a840f181ee03c2038c11100e1036e06d80708367120c038415782ae01c20b3c16700e105860b08070836312fc03841ab860e01c20d4c2fb00e1014633b8050834b19ec028419f8cf201420cec34700a1066e19f8050832f0cf40284193869201420c6c34b00a1062e26f8050830b0cd4028417f867601420bec60b00a105ee1ef805082f30d0c028410384ba040a07ec2db01f9050e7218142814b18241e0403f814a00fa00ec571003903b615880ec82e705141c1415b84b20e7a072c2d701c905662b383d6829f159c1fa408788ba021a09dc00f077904e61608b1882470ba4091413380220942098c2790cc904be0088aca824b13ec09240d5802e035206cca3b01b1014e22e805281cf004407340eb857a03aa00dc011003504b6345800e824b227c1a882b911c5047623a8a248237242c008890881cb0c4c0724119901e0044405400b86aa1a5434f86a112a2002c4a640f39072004441b40d191ee004447a40ad897a07da042c2a7010a0aa2039c2f100e1017e25980508003046c039805f0026253434f80ad118a000410e40ad823601cc02f82f3002602b46f78ceb0232197a039c11b05c2085c038405f81a2046c12a805f118a1a8415b80f30f721cd4161807281e7231408d82f30d420adc0eb86490892113422d893310662a5411f809d09560a4c0b2818701e5017e35082b702f60c3c39589a500bd046e31f89508233129c73f410b84aa1a8c1cf82c2805f11d401740d5948e0f4c09640d181aa034408585551bc5042e0688c1d01ab035423b854d0c95035606880d501b103f61138223009603f206cce150022242c2b6894e81ab035465081d70ac2194c48440d58022133a068c55f043902f62568070812f3a543b540538352116c224805308e6008c65f405388b611240ef84b115b900be2528428802705fc005c00b00a6129c33084af00e237bc0098a7b05a60144008810b017a2374462868b057e0c5460c872b0e4227ac1638341186d002e02984a714f6004c09e84750016025c01740bd80a20044320810a81370a9c15481cf037501a609280d1019e02f202ac5510abe21d2029c11901a9004e08c80550bc60fcc04d8053002601a433d409b80aa178c08c850a80ab04641f0405380aa148402940558bc6014e029811907a212d4253805480a7046402984b50d62014c240865c80a7014c26c86770c5a1972035c509154601aa029c0530cf501ae17980f080a711d408c806b00a60f2408c85e307a2026c28482c9168d026e4c6809b09c1014e08c805301b213f208cc5d50a55045612a819f11c1042e00788e2813f027c0384105806a06ac14641018b5a05aa01aca8910f6004400b80b10202219c0078213006a21f4183864d0c9e01c425d854d089211dc351886b080a040c31485010b6e072c43a410380a20b4c0e94035951221ec4d681030cae2a2443d810110ce003c0288017006a09e41218151152e12e40978d850316042a081ca89142e21ea080ca8910f60404679886a82032a2443d8017002202c417e887d0b920bec03882d3002202c44d684bb0f862072075c3550402027467c8a92818724346cc893a815f0e3466a4073955e01c202ec2590b9202ba028cc851ca6259402889ad107901464b284bb12ca030c473807300e2014402e895280a3027c00b805110fe00444b082590206243c2b9823d12ce17241668cd7033501ce06188e700a221fc4b2801112c2005c47d881700e6031612c82bb0d460b0c39886ed0e5e1c0439687830e1e1bac17081990ace17142808c73078a149413d83f504462f4c1be823b0302169c39c86a7069e1c2402b8093093604e410740c38182259400b805110fe) (q (ReplayFast.packedGroup 6 0x18a00ec4c311e2200c1f785bd003a313c2fc84cd014502d624b800b11ba0214513895081530a94260830d198e05fa051c0631265021602a80b680d705fc04240558976002c46e805500bb06a40df405580aa2544008894d002e01ac43a832f0f8a1bb402e8cf3120901ae00b805512a2002c46e878905a606a44d68833097600445b8894d0f8628cc4824069880a09ca02ac00b11ba0bf400881b9002d014e67581008017002c4a78011129a014c35184ba80a7002c034800b001e02e4059894f0022253412e80551066014c45682f5009e10c427d806b05e60a742b48def19ea06740b185d100a101ae17081450022253412e83630e621bb439689b30e5626944a8832f07d2192c2a689d10bee08540cf40538016014c034c933142e253a029c00b129e02cc008894d04ba02e4170805300aa20cc0a283630e5a1cc44d986ed097602e40a280b30016253c008894d04ba0b84227832f12a2193c32684770a9a24142098a81018d015600589ad129d014e005894f135a10c441982bb063e21d2005ce5b00a624cc02a80b9019e20cc0a280f9001602cc1708def118a03b418f88ac80a7014c0678833000203e405c80b300d2062c31f8951014601ac2b1817280d71d4432e40698002014c05c80cf1066051407580f9001602cc1708069169201ac32487b90e6a066a035c6fb015215ba034c00100a602e40678833028a03ac00580b30122001c034846108760e5437d8afd088d01a60a2800b05c2110c05080c90dc21cbc0cd405380aa033c419800101f21124029845508b624cc08a810d00be063c00383a907560e9c0e2806909fd015605c80cf10660514075800101f2002c05982e110ea0954718872f13c202d448280d912661184003821d00aa04a472d8a7103162d1c22d8121025601aa06cc0cf106621d400580b9028a02cc1708e310e5e278405a86e10e561d7c390800101d603e447884550c9232ec72d80550ea605ec0cf8def00a20c3446284c3058a08140a140cf81d603e405980b905c20274067887504aa10a4224847908ea036459440eb86aa03ac06781ca81f702745b6829081f318fc1148950819f027406740e3835606f205cc09f0172033e04c8290817302cc04f80b90521026e0b080210326026a01bc0e102ca00dc0c98c52816f18fc4a740b3802e253c31f8951060a03fa03bc07707dd02b665d8afb0c9102a60bd8050810f0ffc0e1407f82fa067a03cc5fb1199010e16b84fb10de1cc4376850111d21fc445180c5007702c401ac13b04ba0bd200cc01112c61214009400582f6067a000c001001e03ac1aa82bf081a02740ff800f05663a32000c07f000a000404f81ab036210b41f28662800300d4002807f025a003c01d80431476000418280790c921ee439a86bf010e006414740879176314416b80130166242203cc00f06aa1124029840d013a10a4239845703bd00060078a3b025a0d540aa872f0dc227843208649120a0004029801908a210341ec8932808704b400783550086021c39789e100f2004c239856f0c9204240298905081a114411f893280f304b402180870e5e278439589eb0e42003c1aa80790892014c22b840d130621aa03cc00f025a03ec17086490c82013c2b186fb0cda19bc16388f1058a0a8426180e30b4e0f0c5a383b70a89010e007830500f100ee01a800500fe0bcc01d8043015a0b3c67a816e8087003c09680870e5e2784021809d079e014c32486fb0439021e170832b06b6004c12e80b08087003c1798641008621d201dc035000a01fc007812d147600ec0aa872f0dc227843208649120a115c228801908e6033c499403b801e001451d807f05e600d40968007031207a40f383cf0956014c0a286630c9217bc0a087b912121afc00c403580fe003c18d8e8d061a260418a81f5001d0066007809d010e0f3a002c07f006a052c10e801900de0b4c1798e6d001e049c1e7812d18d21cac32089eb13822fa43378933129a130c0908007016e0684002401980fe00d40078641043a052c007812d115a0c6c00c893303f602a40a6803b00de288c16980f8815322b418d800f025a0f3c22d815303f207dc0548c6906c2231412782e1034e02b40d1858e83f706c404f8b4883ef0c6c007812d03ed07e618d800f025a0b4c1ae81f78e56277439741bf813e0a3a05fc3a5013a00ec05f414b8212004c03a806f05a60bcc18288c504ba2fc410e40958356027c021c221000d00d603f800f0c8200d402183cf03ee1ee439a814b043a0254054c315037e001a04ac875079e003c22d815303f204b446280a913d2093c12a85eb012902a605488c483f3003c2f7830d062a15a4462414b83ee1ed43768875006a04b40a5800e83ef21d401a812d001e07dc3d181f90297004c0a58753129a16dc13186230bfe08720fcc043079e003c096845b0c9201544e941f780860f3c007812d0f1607dc22d864900aa08720fbc875006a010c1e7800f025a004c0a58753129a16dc324826308aa24cc10e85ff13ee14ec26183871ac900d602183cf001e04b416982f3060a06ac01a81451cd21cac39789eb13c21904462831503ee004c4a683b1043907de0968c3709860c54007845b13821924499805500c5010e007812d06aa11e404e804303ee2cc417981ab006a0534734872b13d6190400088c51cde0c544e0893283ef) (ReplayFast.packedGroup 6 0x49c002402b800a006c04e8d330009009e32e802707f2263403f40278cba12f41fc841b0221005600a8095000900560018641000a000c00a80258036075200ac063004200140eb80130006171412e8025046e005404f8a3303ba190c41d88b5121a15942808e8503e61e7c231830d135624ec0a8849c802b00140eb8025002a08da012c0630006004c002802503aa027c14a86a3010207741478073009e190c41d893b02a603b2012c00303aa0056002809f01b9003600b81da800b041400186410056030400680130006018c0a9801501c600cc170802512ba04cc179804f006e22cc00280270b3a1974097818b034a12540c680f0804f004c013865d020e138a013c3f9008205f40c6819e800b018c0a980e30066257409982f3009e00dc45982e10332095408c80d105760014186821b06b2046c396872f004e043c38786e10b6e04bc49c82270446121c2278049009608241028076806f095417a830f135224e410d810f0235009600180330332095415d801302a6004401288b10c9e118c23b8377126e046c02780ad161a086a012c011000600cc0cc82550576004c0a9803713522bac027870105e61cbc0308024806f00440018489023611640f880ab142e24da00ac02b00c60aec0098153001a000c351856704c600dc0cc85c501c60b84161831d0e5a00543c180c506de149201bc00d0067195c054402b800619040068013006603cc015809d135a35dc026895c8057003401980f3023203440928013005605340018021033202744d6895d006e013602d83d90522087402083dd0cb901061fc816302fa014201bc13305e6013c4d682e104aa22cc4d481130e561cb44d2870f076e0fe432e823f0b6e04bc49c8bd3090e016407e4033824a008401582e1002605340068003006600dc4d6809d1aee016c1ec80130d46185c001804102c6139410c865c8083095402881a50bee0c34287814e806717142b386a305c205340cc825506c6042c593872b0e5a1cbc39880150e421c3c38086ed17a6088c113827b0c4608e42d38049030200cc36286c30e16015c072820e806f0bdc098402b81c60032013c17b082a0764319815d0c690086001864101a9003603d800d0026000c00e88e5102623e415d8021004e03144af801112c615ac22d8e44804f007400b81ce8043007400688e50576004c0a98003013e00dc12a802712c61a842b5845b0c9229c43dc82d303fa1cd414989e9061a00840c38164804f066412a809f0576054c0088d8112be159c2e28069051e0b4c0468b270e5a00ac013870f0f06089c29283c50d96013201bc09f01b607b2006ce1b0006190400e883b01960274009800301aa258c598847b00be0a442eb896b001a03dc0e8808a801b0274001801300be016c4b1801112be1714326854d16620b4c6c0847b0332095447c80bd00e6013c07a8037121a1084280809b0f3e1eac3d087a901c21d7c38887830efa010403e82270a4a0f14038800d092e014a01bc09d052200dc0b28161036e314a02fc9630022257c6c08b310332095445a82af00be01cc161810b0e5e243438080d70911017e45a82af12c600444af804f00f214a4581851502b6243201bc479006d014e1cd844b1a6a0ee2017c8b3002222c2010c0730595004e010802f05fa0084017801300be065c0b8836d01be014c4c3405f80be067a030c65f19d616ac0b5405f86ce0d940af8060807722c459b8936805f000c3208098804b06ec1ac402180aa00840eb8025097608da012c12501320094009802103ae00bc09e8067056200ec14e804e805f0a5404c8473004211d404e823f017e2862012c6570169008608280030c8202840928025003a02cc05a80850976258c017829d009e14ac25d80830006185c10e80210b56141c04780650496093402f80ba8043203c47b81d3127217142b382e104aa06640a281d9033e0c340c6835904360084396872f00da1c3c3c1870104460f142928337040a080c10486a701d20fb404986cc816b005c20489628167049401280a1003a021405484bb028a258c459829d009e26a410e40ad88a607c2054c01703de0c144b1408389762f2a012c0030c82007423a8125004a0abc23880a311660274239805b01f6064c07780830041009600e802508e2258c017c01312b9009600e8475024a0284001856704c611c404e80d512c600bc0cc82e10b8a11cc295811d06e60f8c29283d10f0a16ac39a8707033e07ac186802506b204dc07040a3935a258a050c0030c82019c04cc01d0976258a042c13d1075019e0d981ab0cc1018e03388e280ab1904001401d8c86000a005c179054e06bc0b6400380162374042895105fa142405c80b3000602144a8800b11ba289c30b841c800702144a88055129e002c46e800308b60072001c00300aa253c4a6869d00162374042895105fa27cc419828d013221d43a9838e800702d43da86ed0f6e1df43dc87070d7e1ebc4f589ab00aa253c4a6800b11ba02144a882fd051a026443a8753000600764f988328007002c46e808512a20bf4146809910ea09640c88055129e116c0a382c10272078c0d78003115a27c404880c90f1a0284054400385821a740a3845b015a09644788c77036a000c04983228007116c34e814709ea130c482897702ea23c440186ad00061d0400e813f12ea0ce4499838b05c6))) (q (q (ReplayFast.packedGroup 5 0x3c03180070012041400580010d1a000c2e28993001a1e7c2318b9e801b002c6cc80c31d2a1e5a005c0971219001e0018643001200140078063135a001c1cc800b00220034289839c80231224004400d800a000434680030ace09642e285ff029e1e7c3d4817713ee30844d584c3023e348c0528387008e3354132882e8017002423b8a31020900260018643043a0014000800f00c6258c17e85090d1a002412c80030b8a17fc0a4814f116609bc3cf400992c60014007806305fa27ba003c005001e017403140018006190c02a8009000a000409a8513000d002602a80030c86002c079800d028e000c00480b10332001400783eb12ba01d408c80d1000e0bf44c38a170b6e072449b844f002200bc0f081cd1495004616d80b1052a0ad4192803b0e2e1c7438786f30dca2f4c65d801e801b0014007805d07d5002e00489ad12b90026004801d000d0026002800f03820faa002c0030c86001400180150019001e4b1801112bd001610e80550006004c0028007002a002400c81d70c86002c4b140198162041400d802b00d6041400c802105b607543278a330892009c0128029014e228a015c019020a008416982e9009e07543278a330892009c0128643005322d40bf8da6804f23e405388e8804b28cc50b86430a9e204c486893b080a02ac1c4803f030625f43b286d70db2071c016897b00521ab404440218a9e171441c88270fae20ec32780e7065e128451984490f8a1f1c41486ed0efa1014043825f0c4208d427885f91972285c4174019820a06a400c827d007a065c0ab83668013005400480028037013c0c28122803306a41b2836d02ce065a00ac35f0009002e32684010c9d001e02a8003000e190c051400980220752003c9f3000b000c08b8055002a008400980050006001c0048025079a26b4321825d0b8a1a8c170814d1076243422c85650a0210140f9879f0f561ea418687350efa213c27c84fb098601bc24e80af01ee002c49d4009800e00140018a3303a9001e00a802105c2004c00281d7000600ac00480190036285c32784ef0892001c027861713fa296402188290206140200dc2371072242c1588194803300840098005002a00ac00481d71466006402782f313ca004c00281d7004200540158009146620e411b82b105c221bc39786e101222c4c09d4019907208dc15880348013195c170814d03ae01d400d80f3046e00e4158813302760bcc218844f0156013c5a0830f049e2cdc38e86e5019a2c4c0048091044a0fc41cc8019004e342c097402b802a00841708013029a00140eb800300561a8c12e8033013a26b472382371216013c187851a8067) (ReplayFast.packedGroup 2 0x27ac3838713000e20ec45a8031177a07940d782a718b60c340b4804f138201b41d7832918722eba003c00b00020014004800f00c626b40eb80070c2e0bf450b821f03c21c0a008c005001600240078063135a00340228001000a000c15a827e801b0024003899e8017000c321800909760414004847d000a)) (q (ReplayFast.packedGroup 1 0x6b44b14003801e018a000c0030c82000c321800909760004001800b0ace09640cc8009000a003c03185c50d1a00444d6800d080a05643cf87ab0f46) (ReplayFast.packedGroup 0 0x8c00280550006000400b80d3003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h58 h66 h73 h90 h92 h106 h113 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1023,Z2025,Z2813⟩,⟨⟨(R u71 Z366 71),Z4000,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1228,Z2268,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z670,Z4106,Z670,Z670⟩,Z1542,Z2465,Z3510⟩,⟨(R u1 Z823 1),(R u106 Z1752 106),Z2681,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3943,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1097,(R u106 Z2154 106),Z2880⟩,⟨⟨Z493,Z4036,Z493,Z493⟩,(R Z1366 u59 59),Z2345,Z3283⟩,⟨⟨Z728,Z4124,Z728,Z728⟩,Z1564,(R u113 (R Z2537 u97 97) 113),Z3589⟩,⟨(R u90 Z892 90),Z1839,Z2700,Z3827⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3961,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1165 71),(R Z2218 u105 105),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,Z1414,Z2375,Z3341⟩,⟨⟨Z768,Z4148,Z768,Z768⟩,Z1591,(R Z2619 u59 59),Z3644⟩,⟨Z940,(R u37 Z1880 37),Z2762,Z3875⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3980,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1199,(R u106 Z2251 106),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z598 u92 92),Z4075,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1514,Z2424,Z3434⟩,⟨⟨Z795,Z4164,Z795,Z795⟩,Z1631,Z2657,Z3718⟩,⟨Z991,(R u101 Z1934 101),Z2792,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1032,Z2030,Z2829⟩,⟨⟨(R u71 Z370 71),Z4006,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1331 90),(R u37 Z2285 37),Z3270⟩,⟨⟨Z676,Z4110,Z676,Z676⟩,Z1546,(R Z2482 u128 128),Z3517⟩,⟨(R u113 (R u65 Z847 65) 113),Z1773,Z2686,Z3786⟩⟩,⟨⟨⟨Z156,Z3948,Z156,Z156⟩,Z1103,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2885⟩,⟨⟨Z500,Z4042,Z500,Z500⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2359,Z3318⟩,⟨⟨(R u71 Z740 71),Z4128,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1569,(R u113 Z2577 113),Z3613⟩,⟨(R u90 Z905 90),Z1847,(R (R Z2722 u49 49) u61 61),Z3831⟩⟩,⟨⟨⟨Z264,Z3966,Z264,Z264⟩,(R u71 Z1172 71),Z2223,(R Z3077 u59 59)⟩,⟨⟨Z569,Z4061,Z569,Z569⟩,Z1476,Z2386,Z3372⟩,⟨⟨Z772,Z4152,Z772,Z772⟩,Z1597,(R u113 Z2632 113),Z3654⟩,⟨Z948,(R u101 Z1892 101),Z2768,Z3880⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3985,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1209,Z2255,Z3231⟩,⟨⟨Z609,Z4079,Z609,Z609⟩,(R u90 Z1527 90),Z2434,Z3446⟩,⟨Z799,(R Z1656 u128 128),Z2661,Z3724⟩,⟨Z995,(R u101 Z1939 101),Z2796,Z3908⟩⟩⟩,⟨⟨⟨⟨Z61,Z3934,Z61,Z61⟩,Z1054,Z2054,Z2843⟩,⟨⟨Z440,Z4011,Z440,Z440⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u101 Z2311 101),Z3274⟩,⟨⟨Z700,Z4116,Z700,Z700⟩,Z1555,(R Z2486 u128 128),Z3534⟩,⟨Z864,Z1799,Z2690,Z3792⟩⟩,⟨⟨⟨Z161,Z3953,Z161,Z161⟩,Z1129,Z2170,Z2898⟩,⟨⟨Z515,Z4046,Z515,Z515⟩,Z1400,(R u106 Z2366 106),Z3327⟩,⟨⟨(R u71 Z748 71),Z4140,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1581,(R Z2593 u122 122),Z3617⟩,⟨Z919,Z1865,(R u113 (R u101 Z2738 101) 113),Z3860⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3972,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1184,Z2231,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z573,Z4065,Z573,Z573⟩,(R (R Z1499 u89 89) u125 125),Z2408,Z3385⟩,⟨⟨Z776,Z4156,Z776,Z776⟩,Z1604,Z2649,Z3661⟩,⟨Z964,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2775,Z3885⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3991,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1215,(R u106 Z2260 106),(R Z3236 u59 59)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4091,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u90 Z1532 90),Z2456,Z3467⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),Z2665,Z3753⟩,⟨Z1009,(R u37 (R u7 Z1973 7) 37),Z2802,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3938,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,Z2058,Z2863⟩,⟨⟨(R u90 Z478 90),Z4015,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1358,Z2332,Z3279⟩,⟨⟨(R u7 Z710 7),Z4120,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1559,(R u121 (R u113 Z2523 113) 121),Z3575⟩,⟨Z877,Z1818,Z2694,Z3820⟩⟩,⟨⟨⟨Z186,Z3957,Z186,Z186⟩,(R u7 Z1145 7),(R (R Z2194 u41 41) u59 59),(R Z2909 u128 128)⟩,⟨⟨(R Z540 u73 73),Z4050,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1404,Z2370,Z3334⟩,⟨⟨Z759,Z4144,Z759,Z759⟩,Z1585,Z2613,Z3632⟩,⟨Z926,(R u37 Z1873 37),Z2754,Z3864⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3976,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1195,Z2241,(R Z3182 u61 61)⟩,⟨⟨Z594,Z4071,Z594,Z594⟩,Z1504,Z2414,Z3410⟩,⟨⟨Z788,Z4160,Z788,Z788⟩,Z1627,Z2653,Z3675⟩,⟨Z974,(R u37 Z1912 37),Z2784,Z3896⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3995,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1222,(R u106 Z2264 106),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z653,Z4099,Z653,Z653⟩,(R u90 Z1537 90),Z2460,Z3503⟩,⟨Z808,Z1728,Z2675,Z3760⟩,⟨Z1019,(R u101 (R u71 Z1999 71) 101),Z2807,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1025,Z2026,Z2815⟩,⟨⟨(R u71 Z367 71),Z4001,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1229,Z2269,Z3267⟩,⟨⟨Z671,Z4107,Z671,Z671⟩,(R u90 Z1543 90),Z2468,Z3512⟩,⟨(R (R Z833 u25 25) u49 49),(R u106 Z1755 106),Z2682,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3944,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1098,(R u106 Z2156 106),Z2881⟩,⟨⟨Z496,Z4038,Z496,Z496⟩,(R (R Z1367 u25 25) u59 59),(R Z2354 u42 42),Z3284⟩,⟨⟨(R u71 Z733 71),Z4125,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1565,Z2541,Z3591⟩,⟨(R u90 Z895 90),Z1842,(R u37 Z2703 37),Z3828⟩⟩,⟨⟨⟨Z258,Z3963,Z258,Z258⟩,(R u71 Z1167 71),(R (R Z2219 u105 105) u123 123),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z550,Z4058,Z550,Z550⟩,(R Z1468 u25 25),Z2382,Z3351⟩,⟨⟨Z769,Z4149,Z769,Z769⟩,Z1592,(R u113 Z2621 113),Z3645⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),Z2764,Z3876⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3982,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1200,(R u106 Z2252 106),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z599,Z4076,Z599,Z599⟩,Z1515,Z2427,Z3436⟩,⟨⟨Z796,Z4165,Z796,Z796⟩,Z1632,Z2658,Z3719⟩,⟨Z992,(R u101 Z1936 101),Z2793,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1044 u5 5),Z2031,Z2834⟩,⟨⟨Z386,Z4007,Z386,Z386⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u37 Z2291 37),Z3271⟩,⟨⟨Z678,Z4111,Z678,Z678⟩,Z1550,Z2483,Z3519⟩,⟨(R u65 Z849 65),Z1787,Z2687,Z3787⟩⟩,⟨⟨⟨Z158,Z3949,Z158,Z158⟩,Z1109,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2886⟩,⟨⟨Z503,Z4043,Z503,Z503⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u106 Z2361 106),Z3319⟩,⟨⟨(R u71 Z742 71),Z4129,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1571,Z2579,Z3614⟩,⟨(R u90 Z908 90),Z1848,(R u101 Z2729 101),Z3832⟩⟩,⟨⟨⟨Z267,Z3968,Z267,Z267⟩,(R u71 Z1174 71),Z2228,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z570,Z4062,Z570,Z570⟩,(R (R Z1495 u89 89) u125 125),Z2388,Z3375⟩,⟨⟨Z773,Z4153,Z773,Z773⟩,Z1598,(R Z2645 u123 123),Z3656⟩,⟨Z952,(R u101 Z1895 101),Z2771,Z3881⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3987,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1210,Z2256,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z612,Z4082,Z612,Z612⟩,Z1529,Z2435,Z3452⟩,⟨Z801,(R (R Z1657 u92 92) u128 128),Z2662,Z3735⟩,⟨Z996,Z1958,Z2797,Z3909⟩⟩⟩,⟨⟨⟨⟨Z88,Z3935,Z88,Z88⟩,Z1058,Z2055,Z2855⟩,⟨⟨Z441,Z4012,Z441,Z441⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2317 101),Z3276⟩,⟨⟨Z704,Z4117,Z704,Z704⟩,Z1556,(R Z2487 u128 128),Z3540⟩,⟨Z865,(R Z1813 u97 97),Z2691,Z3793⟩⟩,⟨⟨⟨Z163,Z3954,Z163,Z163⟩,(R u7 Z1135 7),Z2177,(R Z2906 u128 128)⟩,⟨⟨Z525,Z4047,Z525,Z525⟩,Z1401,(R u106 Z2367 106),Z3328⟩,⟨⟨(R u71 Z749 71),Z4141,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1582,Z2594,Z3618⟩,⟨Z921,Z1866,(R u101 Z2742 101),Z3861⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3973,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1187,Z2232,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z576,Z4067,Z576,Z576⟩,Z1500,Z2409,Z3390⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,Z1605,Z2650,Z3663⟩,⟨Z966,Z1905,Z2779,Z3886⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3992,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1217,(R u106 Z2261 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4093,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u90 Z1533 90),Z2457,Z3479⟩,⟨Z805,Z1712,Z2666,Z3757⟩,⟨Z1012,(R u37 (R u7 Z1974 7) 37),Z2804,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3939,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1077,Z2059,Z2865⟩,⟨⟨(R u106 Z479 106),Z4016,(R u106 Z479 106),(R u106 Z479 106)⟩,(R (R Z1363 u25 25) u59 59),Z2333,Z3280⟩,⟨⟨(R u7 Z720 7),Z4121,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1560,(R u121 (R u113 Z2525 113) 121),Z3577⟩,⟨Z880,Z1819,Z2696,Z3823⟩⟩,⟨⟨⟨Z187,Z3958,Z187,Z187⟩,(R u7 Z1148 7),(R Z2195 u59 59),(R Z2910 u128 128)⟩,⟨⟨(R Z541 u73 73),Z4053,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1411,Z2371,Z3335⟩,⟨⟨Z762,Z4145,Z762,Z762⟩,Z1586,(R (R Z2615 u49 49) u59 59),Z3633⟩,⟨Z928,(R u37 Z1875 37),Z2755,Z3866⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3977,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,Z2242,Z3204⟩,⟨⟨(R Z595 u92 92),Z4072,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1508,Z2415,Z3413⟩,⟨⟨Z790,Z4161,Z790,Z790⟩,Z1628,Z2654,Z3690⟩,⟨Z976,Z1931,Z2788,Z3897⟩⟩,⟨⟨⟨Z360,Z3996,Z360,Z360⟩,Z1224,(R u106 Z2265 106),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z656,Z4101,Z656,Z656⟩,(R u90 Z1538 90),Z2461,Z3506⟩,⟨Z810,(R Z1733 u42 42),Z2678,Z3761⟩,⟨(R Z1020 u92 92),(R u101 (R u71 Z2000 71) 101),Z2808,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3928,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,Z2028,Z2817⟩,⟨⟨(R u71 Z368 71),Z4002,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1231,Z2274,Z3268⟩,⟨⟨Z673,Z4108,Z673,Z673⟩,(R u90 Z1544 90),Z2472,Z3514⟩,⟨(R u65 Z840 65),(R (R Z1761 u66 66) u97 97),Z2684,Z3783⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,Z1100,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2882⟩,⟨⟨Z497,Z4039,Z497,Z497⟩,(R (R Z1388 u89 89) u92 92),(R u106 Z2356 106),Z3285⟩,⟨⟨(R u71 Z736 71),Z4126,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1566,(R Z2564 u49 49),Z3593⟩,⟨(R u90 Z899 90),Z1843,(R u37 Z2710 37),Z3829⟩⟩,⟨⟨⟨Z260,Z3964,Z260,Z260⟩,(R u71 Z1169 71),(R (R Z2220 u105 105) u123 123),Z3052⟩,⟨⟨Z554,Z4059,Z554,Z554⟩,(R (R Z1469 u25 25) u61 61),Z2383,Z3352⟩,⟨⟨Z770,Z4150,Z770,Z770⟩,Z1594,(R u113 Z2623 113),Z3651⟩,⟨Z945,(R u101 Z1889 101),Z2766,Z3877⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3983,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1201,(R u106 Z2253 106),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z602,Z4077,Z602,Z602⟩,Z1516,Z2430,Z3437⟩,⟨⟨Z797,Z4166,Z797,Z797⟩,(R (R Z1654 u92 92) u128 128),Z2659,Z3721⟩,⟨Z993,(R u101 Z1937 101),Z2794,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3932,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1046 u5 5),Z2034,Z2837⟩,⟨⟨(R u1 Z392 1),Z4009,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R (R Z2299 u41 41) u61 61),Z3272⟩,⟨⟨Z685,Z4112,Z685,Z685⟩,Z1553,(R Z2484 u128 128),Z3525⟩,⟨(R u113 (R u65 Z853 65) 113),Z1788,Z2688,Z3789⟩⟩,⟨⟨⟨Z159,Z3950,Z159,Z159⟩,Z1124,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2888⟩,⟨⟨Z509,Z4044,Z509,Z509⟩,(R (R Z1393 u89 89) u123 123),(R u106 Z2362 106),Z3321⟩,⟨⟨(R u71 Z745 71),Z4130,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1572,Z2580,Z3615⟩,⟨(R Z913 u66 66),Z1850,(R u113 (R u101 Z2732 101) 113),Z3854⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3969,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1175 71),Z2229,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z571,Z4063,Z571,Z571⟩,(R (R Z1496 u89 89) u125 125),Z2389,Z3382⟩,⟨⟨Z774,Z4154,Z774,Z774⟩,Z1600,Z2647,Z3658⟩,⟨Z958,(R u101 Z1896 101),Z2772,Z3883⟩⟩,⟨⟨⟨Z334,Z3988,Z334,Z334⟩,Z1212,Z2257,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R Z621 u5 5),Z4087,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1530,Z2444,Z3463⟩,⟨Z802,(R (R Z1658 u92 92) u128 128),Z2663,Z3743⟩,⟨Z1000,(R u37 (R u7 Z1962 7) 37),Z2799,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3936,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),Z2056,Z2856⟩,⟨⟨Z451,Z4013,Z451,Z451⟩,Z1341,(R (R Z2325 u105 105) u125 125),Z3277⟩,⟨⟨Z705,Z4118,Z705,Z705⟩,Z1557,(R u121 (R u113 Z2516 113) 121),Z3572⟩,⟨Z871,(R Z1814 u97 97),Z2692,Z3806⟩⟩,⟨⟨⟨Z164,Z3955,Z164,Z164⟩,(R u7 Z1139 7),(R (R Z2191 u41 41) u59 59),(R Z2907 u128 128)⟩,⟨⟨Z529,Z4048,Z529,Z529⟩,Z1402,(R u106 Z2368 106),Z3329⟩,⟨⟨(R u71 Z751 71),Z4142,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1583,Z2601,Z3619⟩,⟨Z922,Z1867,(R u113 (R u101 Z2745 101) 113),Z3862⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3974,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1193,Z2233,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z583,Z4068,Z583,Z583⟩,Z1502,Z2411,Z3397⟩,⟨⟨Z778,Z4158,Z778,Z778⟩,Z1606,Z2651,Z3665⟩,⟨Z969,(R u37 Z1907 37),Z2781,Z3889⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3993,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1219,(R u106 Z2262 106),Z3257⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4095,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1535,Z2458,Z3489⟩,⟨Z806,Z1724,Z2667,Z3758⟩,⟨(R Z1017 u92 92),(R u101 (R u71 Z1988 71) 101),Z2805,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3940,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1079,Z2060,Z2871⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4034,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,(R (R Z1364 u25 25) u59 59),Z2343,Z3281⟩,⟨⟨(R u7 Z723 7),Z4122,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1562,(R u121 (R u113 Z2529 113) 121),Z3578⟩,⟨Z883,Z1824,Z2697,Z3825⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3959,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1151,Z2203,(R Z2911 u128 128)⟩,⟨⟨Z544,Z4054,Z544,Z544⟩,Z1412,(R u106 Z2372 106),Z3338⟩,⟨⟨Z764,Z4146,Z764,Z764⟩,Z1588,(R (R Z2616 u49 49) u59 59),Z3635⟩,⟨Z932,(R u37 Z1876 37),Z2757,Z3868⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3978,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1197,Z2243,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z596 u92 92),Z4073,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1509,Z2418,Z3430⟩,⟨⟨Z791,Z4162,Z791,Z791⟩,Z1629,Z2655,Z3691⟩,⟨Z977,(R u101 Z1932 101),Z2790,Z3898⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3997,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1225,Z2266,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z659,Z4103,Z659,Z659⟩,(R u90 Z1539 90),Z2462,Z3508⟩,⟨Z811,(R Z1734 u42 42),Z2679,Z3762⟩,⟨(R Z1021 u92 92),Z2011,Z2810,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3929,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1030,Z2029,Z2824⟩,⟨⟨(R u71 Z369 71),Z4005,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1232,Z2276,Z3269⟩,⟨⟨Z675,Z4109,Z675,Z675⟩,(R u90 Z1545 90),Z2474,Z3515⟩,⟨(R u65 Z843 65),Z1765,Z2685,Z3784⟩⟩,⟨⟨⟨Z155,Z3946,Z155,Z155⟩,Z1102,(R u106 (R Z2165 u105 105) 106),Z2884⟩,⟨⟨Z499,Z4040,Z499,Z499⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2358,Z3317⟩,⟨⟨(R u71 Z739 71),Z4127,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1568,(R u113 Z2568 113),Z3596⟩,⟨(R u90 Z901 90),Z1845,(R u37 Z2716 37),Z3830⟩⟩,⟨⟨⟨Z261,Z3965,Z261,Z261⟩,(R u71 Z1171 71),(R (R Z2222 u105 105) u123 123),(R u58 Z3067 58)⟩,⟨⟨Z567,Z4060,Z567,Z567⟩,(R (R Z1470 u25 25) u61 61),Z2385,Z3353⟩,⟨⟨Z771,Z4151,Z771,Z771⟩,Z1595,Z2626,Z3652⟩,⟨Z947,(R u101 Z1891 101),Z2767,Z3878⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3984,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1202,Z2254,Z3211⟩,⟨⟨Z605,Z4078,Z605,Z605⟩,Z1520,Z2432,Z3439⟩,⟨⟨Z798,Z4167,Z798,Z798⟩,(R (R Z1655 u92 92) u128 128),Z2660,Z3722⟩,⟨Z994,(R u101 Z1938 101),Z2795,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3933,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1049 u5 5),Z2051,Z2841⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4010,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u101 Z2304 101),Z3273⟩,⟨⟨Z690,Z4113,Z690,Z690⟩,Z1554,(R Z2485 u128 128),Z3528⟩,⟨(R u113 (R u65 Z856 65) 113),Z1791,Z2689,Z3791⟩⟩,⟨⟨⟨Z160,Z3952,Z160,Z160⟩,Z1125,(R (R u106 Z2169 106) u122 122),Z2892⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,Z1399,Z2365,Z3322⟩,⟨⟨(R u71 Z746 71),Z4131,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1580,Z2586,Z3616⟩,⟨Z917,Z1852,(R u101 Z2736 101),Z3858⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3970,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1182,Z2230,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z572,Z4064,Z572,Z572⟩,(R (R Z1498 u89 89) u125 125),Z2392,Z3384⟩,⟨⟨Z775,Z4155,Z775,Z775⟩,Z1603,Z2648,Z3660⟩,⟨Z961,(R u101 Z1901 101),Z2773,Z3884⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3989,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1213,Z2259,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z628,Z4089,Z628,Z628⟩,(R u90 Z1531 90),Z2446,Z3465⟩,⟨Z803,(R u37 (R u1 Z1666 1) 37),Z2664,Z3752⟩,⟨Z1003,(R u37 (R u7 Z1971 7) 37),Z2801,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u69 69),Z2057,Z2859⟩,⟨⟨(R (R Z463 u26 26) u42 42),Z4014,(R (R Z463 u26 26) u42 42),(R (R Z463 u26 26) u42 42)⟩,Z1349,Z2329,Z3278⟩,⟨⟨(R u7 Z707 7),Z4119,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1558,(R u121 (R u113 Z2519 113) 121),Z3574⟩,⟨Z876,(R Z1817 u97 97),Z2693,Z3811⟩⟩,⟨⟨⟨Z185,Z3956,Z185,Z185⟩,(R u7 Z1141 7),(R (R Z2193 u41 41) u59 59),Z2908⟩,⟨⟨Z538,Z4049,Z538,Z538⟩,Z1403,Z2369,Z3333⟩,⟨⟨Z758,Z4143,Z758,Z758⟩,Z1584,Z2604,Z3620⟩,⟨Z924,Z1868,Z2753,Z3863⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3975,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1194,Z2240,Z3158⟩,⟨⟨(R Z593 u92 92),Z4069,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1503,Z2412,Z3403⟩,⟨⟨Z787,Z4159,Z787,Z787⟩,Z1616,Z2652,Z3670⟩,⟨Z970,(R u37 Z1910 37),Z2783,Z3895⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3994,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1220,(R u106 Z2263 106),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z652,Z4097,Z652,Z652⟩,Z1536,Z2459,Z3501⟩,⟨Z807,Z1725,Z2670,Z3759⟩,⟨(R Z1018 u92 92),(R u101 (R u71 Z1997 71) 101),Z2806,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3941,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1080,Z2061,Z2872⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4035,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,(R (R Z1365 u25 25) u59 59),Z2344,Z3282⟩,⟨⟨(R u7 Z725 7),Z4123,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1563,(R u121 (R u113 Z2532 113) 121),Z3579⟩,⟨(R Z889 u26 26),Z1831,Z2699,Z3826⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3960,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1161 71),(R (R Z2217 u105 105) u123 123),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z545 u73 73),Z4055,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1413,(R u106 Z2374 106),Z3339⟩,⟨⟨Z765,Z4147,Z765,Z765⟩,Z1589,(R (R Z2618 u49 49) u59 59),Z3642⟩,⟨Z935,(R u37 Z1879 37),Z2760,Z3874⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3979,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1198,(R u106 Z2250 106),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z597 u92 92),Z4074,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1510,Z2420,Z3432⟩,⟨⟨Z794,Z4163,Z794,Z794⟩,Z1630,Z2656,Z3716⟩,⟨Z980,(R u101 Z1933 101),Z2791,Z3899⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3998,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1227,Z2267,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z664,Z4104,Z664,Z664⟩,Z1541,Z2463,Z3509⟩,⟨(R u1 Z814 1),(R u106 Z1749 106),Z2680,Z3763⟩,⟨(R Z1022 u92 92),Z2022,Z2811,Z3925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
