import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 327687) (lf 155653) (lf 155653)) (lf 10994736874783114616866) (lf 1744981) (lf 68726792429645)) (node (node (lf 253959) (lf 117658213859356) (lf 253959) (lf 253959)) (lf 132503030833297) (lf 53332555816989) (lf 9445818464107210014896)) (node (node (lf 963857191810515078) (lf 15301640256) (lf 963857191810515078) (lf 963857191810515078)) (lf 55530505183301) (lf 53332622835744) (lf 17249050861)) (node (node (lf 53328528793629) (lf 138552693194836) (lf 53328528793629) (lf 53328528793629)) (lf 1925339) (lf 9076843046387410583718) (lf 3195173))) (node (node (node (lf 873787397950718084) (lf 1695879) (lf 873787397950718084) (lf 873787397950718084)) (lf 59926672416805) (lf 120960776315076) (lf 139104396091597)) (node (node (lf 2214731789) (lf 14227767336) (lf 2214731789) (lf 2214731789)) (lf 549471593488007194) (lf 105181121517887267174711324) (lf 2056439)) (node (node (lf 10404369013426501148690) (lf 15033983072) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 117111747289221) (lf 6778806307) (lf 140204578824415)) (node (node (lf 123705863954589) (lf 131956697071716) (lf 123705863954589) (lf 123705863954589)) (lf 15906480325) (lf 62129454227497) (lf 3178821))) (node (node (node (lf 1122439) (lf 16912539772) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 9076770979996205891734) (lf 69826438324327)) (node (node (lf 7674638256168252833928) (lf 116559775957036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738356244511) (lf 9298167940976811344028) (lf 2089207)) (node (node (lf 51129505521677) (lf 117661166649416) (lf 51129505521677) (lf 51129505521677)) (lf 57729259970569) (lf 59930162274341) (lf 141304157569248)) (node (lf 15235080355) (lf 62127843418185) (lf 1925227) (lf 3342673))) (node (node (node (lf 109960827576454) (lf 15301640216) (lf 109960827576454) (lf 109960827576454)) (lf 35737416622121) (lf 8255168603) (lf 9372022478413690945710)) (node (node (lf 15944596496389) (lf 117660227125306) (lf 15944596496389) (lf 15944596496389)) (lf 4362584112) (lf 140202833862875) (lf 16980599003)) (node (node (lf 4228112407) (lf 15435874383) (lf 4228112407) (lf 4228112407)) (lf 8560262142083443753096) (lf 61029808365607) (lf 3244303)) (node (lf 10847144907794593103878) (lf 132506252353681) (lf 15772442795) (lf 3195245)))) (node (node (node (node (lf 548883) (lf 12482723847) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 50583239802948) (lf 110016382146554406048989228)) (node (node (lf 1187975) (lf 131951865233436) (lf 1187975) (lf 1187975)) (lf 3959840787) (lf 53332555767885) (lf 9445818463007429755056)) (node (node (lf 18143619751945) (lf 16912449600) (lf 18143619751945) (lf 18143619751945)) (lf 55531042086981) (lf 123710025179345) (lf 2089087)) (node (node (lf 18143888220177) (lf 126458199326806) (lf 18143888220177) (lf 18143888220177)) (lf 6241787981) (lf 62129454243941) (lf 3309863))) (node (node (node (lf 1409392645) (lf 14362402902) (lf 1409392645) (lf 1409392645)) (lf 3984712917445207425036) (lf 531476438915366982) (lf 139104127590573)) (node (node (lf 5435957257) (lf 15435874344) (lf 5435957257) (lf 5435957257)) (lf 1532077) (lf 123709890977949) (lf 2056403)) (node (node (lf 120409073885339) (lf 15436636262) (lf 120409073885339) (lf 120409073885339)) (lf 56630687899719) (lf 106993846205060452603936802) (lf 9445881521099734106302)) (node (node (lf 123156108132496) (lf 131956831289446) (lf 123156108132496) (lf 123156108132496)) (lf 8707854109071898083468) (lf 66528037642313) (lf 3227975))) (node (node (node (lf 1122313) (lf 327704) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 119311441764553) (lf 110621361578709332567638062)) (node (node (lf 3422724115) (lf 126455380754476) (lf 3422724115) (lf 3422724115)) (lf 69823216705583) (lf 69825498701915) (lf 2056315)) (node (node (lf 414348759850450956) (lf 131954818023496) (lf 414348759850450956) (lf 414348759850450956)) (lf 468418346611146760) (lf 486444291670442020) (lf 3227907)) (node (lf 55528357404707) (lf 62127843385361) (lf 7449960547) (lf 3195229))) (node (node (node (lf 9887797112474236461060) (lf 16912449560) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26941055115281) (lf 14967087323) (lf 62129722499121)) (node (node (lf 10182981046450943836164) (lf 131953878499386) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4362469408) (lf 140202699612375) (lf 17114816699)) (node (node (lf 10805829783) (lf 983119) (lf 10805829783) (lf 10805829783)) (lf 745551) (lf 4353900032388126785574) (lf 3227925)) (node (lf 1035923583015338118) (lf 6107603027) (lf 62129722712165) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 548871) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 121510599237843) (lf 139104396091627)) (node (node (lf 1302663) (lf 11543085096) (lf 1302663) (lf 1302663)) (lf 1368215) (lf 53332555702301) (lf 974899)) (node (node (lf 17593863929864) (lf 1695811) (lf 17593863929864) (lf 17593863929864)) (lf 97926681115943859833552900) (lf 8302034753247350751392) (lf 572024230805094462)) (node (node (lf 53328528777233) (lf 139652339056726) (lf 53328528777233) (lf 53328528777233)) (lf 5167947789) (lf 66528037642343) (lf 3326251))) (node (node (node (lf 4630814725) (lf 15301927012) (lf 4630814725) (lf 4630814725)) (lf 1062946280693907596) (lf 531476438915268630) (lf 9298226494919463764140)) (node (node (lf 2951695242168969035784) (lf 17046683688) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16980074669) (lf 139103322218709) (lf 8523817079)) (node (node (lf 981886983952621714) (lf 1597560) (lf 981886983952621714) (lf 981886983952621714)) (lf 127008023060679) (lf 15772475619) (lf 9408965512754617893054)) (node (node (lf 2885984291) (lf 16107110512) (lf 2885984291) (lf 2885984291)) (lf 778319) (lf 132506789404901) (lf 3195211))) (node (node (node (lf 22541666230281) (lf 548888) (lf 22541666230281) (lf 22541666230281)) (lf 12819226795) (lf 123159866687688) (lf 140203907735783)) (node (node (lf 5570224147) (lf 139649520484396) (lf 5570224147) (lf 5570224147)) (lf 11732696719070832476190) (lf 69825498701855) (lf 8389615675)) (node (node (lf 990879889489084556) (lf 14227767375) (lf 990879889489084556) (lf 990879889489084556)) (lf 119311039013061) (lf 130307766132933) (lf 3350935)) (node (lf 55528357404677) (lf 101553901350691461298487312) (lf 4501501009324950700074) (lf 3211615))) (node (node (node (lf 95118293082253) (lf 102265050841116) (lf 95118293082253) (lf 95118293082253)) (lf 62125695672337) (lf 16846151899) (lf 508967238280806448)) (node (node (lf 47830433718291) (lf 548928) (lf 47830433718291) (lf 47830433718291)) (lf 680003) (lf 9371954918371161129118) (lf 2072701)) (node (node (lf 12819095707) (lf 17046683727) (lf 12819095707) (lf 12819095707)) (lf 1695949) (lf 131407277777063) (lf 3326231)) (node (lf 468396903785332744) (lf 102157552558725185994768402) (lf 59930565189677) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 13422362631) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 990910679573217476) (lf 139104127639725)) (node (node (lf 1695919) (lf 1597480) (lf 1695919) (lf 1695919)) (lf 279255615845777434) (lf 68725718556701) (lf 811091)) (node (node (lf 50031738707987) (lf 14228676692) (lf 50031738707987) (lf 50031738707987)) (lf 125908377215173) (lf 9445746396616225063072) (lf 141304358985967)) (node (node (lf 53330676293657) (lf 15033368672) (lf 53330676293657) (lf 53330676293657)) (lf 14027432133) (lf 66527500754985) (lf 3211583))) (node (node (node (lf 73735) (lf 16107233392) (lf 73735) (lf 73735)) (lf 7449485359) (lf 122609976533143) (lf 62129856929839)) (node (node (lf 11879456905) (lf 13087637548) (lf 11879456905) (lf 11879456905)) (lf 16979959965) (lf 139103322218653) (lf 8523800663)) (node (node (lf 51129237069845) (lf 17047249022) (lf 51129237069845) (lf 51129237069845)) (lf 1646665) (lf 1876069) (lf 141304224686305)) (node (node (lf 3422871587) (lf 17046683768) (lf 3422871587) (lf 3422871587)) (lf 1827023) (lf 131957033582820) (lf 3342667))) (node (node (node (lf 79791760533807327459983364) (lf 1695768) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 6241869907) (lf 140203773485231)) (node (node (lf 115459056910483) (lf 109963645616186) (lf 115459056910483) (lf 115459056910483)) (lf 17114325151) (lf 105784551419033653416149022) (lf 8255266875)) (node (node (lf 4228128799) (lf 15033172047) (lf 4228128799) (lf 4228128799)) (lf 8560262142083443769540) (lf 129757741859012) (lf 3195149)) (node (lf 56627600613411) (lf 123709085556881) (lf 15906726059) (lf 3342687))) (node (node (node (lf 918828891648401540) (lf 109961632350236) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446929) (lf 9224371956933029675162) (lf 132507192107217)) (node (node (lf 10256777031044682629126) (lf 1695808) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1728707) (lf 53332690051105) (lf 8389607516)) (node (node (lf 14966841503) (lf 125358553464916) (lf 14966841503) (lf 14966841503)) (lf 1794255) (lf 131407143297191) (lf 3178785)) (node (lf 32438613270563) (lf 14698602707) (lf 62129722662957) (lf 196615))))) (node (node (node (node (node (lf 286725) (lf 1105960) (lf 286725) (lf 286725)) (lf 10994736881380318609451) (lf 51132995624981) (lf 68726792429613)) (node (node (lf 647199) (lf 123155772080156) (lf 647199) (lf 647199)) (lf 97318457409680) (lf 68725718605909) (lf 8892402629997261095088)) (node (node (lf 18143619768341) (lf 15435874368) (lf 18143619768341) (lf 18143619768341)) (lf 55531042054213) (lf 53332488618016) (lf 17249050845)) (node (node (lf 35736342749209) (lf 139652204838996) (lf 35736342749209) (lf 35736342749209)) (lf 1053962173398220994) (lf 9076870068535266164902) (lf 3227941))) (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (lf 59926672416781) (lf 1761367) (lf 139104396091565)) (node (node (lf 5435957261) (lf 14362001448) (lf 5435957261) (lf 5435957261)) (lf 4501284809600976371738) (lf 105181121531399715324264476) (lf 2023651)) (node (node (lf 87421711769747) (lf 15301640259) (lf 87421711769747) (lf 87421711769747)) (lf 125908377182341) (lf 7181492323) (lf 140204578693311)) (node (node (lf 123705863938193) (lf 15301804132) (lf 123705863938193) (lf 123705863938193)) (lf 13758931085) (lf 66527500738633) (lf 3195205))) (node (node (node (lf 1237127) (lf 17046683655) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 9076798002144061472918) (lf 69826438324271)) (node (node (lf 1204243) (lf 117659287601196) (lf 1204243) (lf 1204243)) (lf 69823350956091) (lf 9298167940976408625308) (lf 16577781975)) (node (node (lf 144131132739452940) (lf 123158724870216) (lf 144131132739452940) (lf 144131132739452940)) (lf 468418346611163204) (lf 486445941139456068) (lf 3162371)) (node (lf 124256223805603) (lf 62128917192781) (lf 7449976939) (lf 3195219))) (node (node (node (lf 24740957921293) (lf 15435874328) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688745) (lf 6376087579) (lf 1974385)) (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (lf 4362584096) (lf 140202833862871) (lf 16980598971)) (node (node (lf 6375596055) (lf 15436734566) (lf 6375596055) (lf 6375596055)) (lf 647245) (lf 61029808136231) (lf 3260687)) (node (lf 11745419427) (lf 8855378520966094717072) (lf 16846250155) (lf 3309933)))) (node (node (node (node (lf 548899) (lf 12483354682) (lf 548899) (lf 548899)) (lf 102816082649251) (lf 50583239802900) (lf 110016824881924623630434348)) (node (node (lf 1302673) (lf 10469965852) (lf 1302673) (lf 1302673)) (lf 1378133375235407890) (lf 68725987057749) (lf 1007735)) (node (node (lf 17593863946260) (lf 17046683712) (lf 17593863946260) (lf 17593863946260)) (lf 55531042021381) (lf 141302345490649) (lf 69827243663423)) (node (node (lf 35736342732825) (lf 131955757547606) (lf 35736342732825) (lf 35736342732825)) (lf 7315529805) (lf 66527500755045) (lf 3326247))) (node (node (node (lf 2483134469) (lf 15033171975) (lf 2483134469) (lf 2483134469)) (lf 486415151055323148) (lf 423386199232135190) (lf 130307497500845)) (node (node (lf 3288604689) (lf 16107044904) (lf 3288604689) (lf 3288604689)) (lf 1532061) (lf 139103053766869) (lf 1859795)) (node (node (lf 837756402579759250) (lf 16107044931) (lf 837756402579759250) (lf 837756402579759250)) (lf 98530627489893313900199942) (lf 15504023779) (lf 9445881521099733975230)) (node (node (lf 123156108116112) (lf 15436021862) (lf 123156108116112) (lf 123156108116112)) (lf 1695823) (lf 66528037642281) (lf 3260743))) (node (node (node (lf 22541666164741) (lf 11543085080) (lf 22541666164741) (lf 22541666164741)) (lf 12819243183) (lf 123709622509769) (lf 110621361574202983892762670)) (node (node (lf 5570207763) (lf 131952938975276) (lf 5570207763) (lf 5570207763)) (lf 69823216705567) (lf 53332690034719) (lf 8523849851)) (node (node (lf 10805813403) (lf 13422755912) (lf 10805813403) (lf 10805813403)) (lf 114912455614661) (lf 486445941139210276) (lf 3252619)) (node (lf 24741763391493) (lf 62128917192721) (lf 8255299691) (lf 3244381))) (node (node (node (lf 9887797121270329483268) (lf 17046683672) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695672361) (lf 14832853203) (lf 508967238281003088)) (node (node (lf 10182981046451145187332) (lf 12483231802) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1597507) (lf 140202699612319) (lf 16846250171)) (node (node (lf 12819112095) (lf 1695864) (lf 12819112095) (lf 12819112095)) (lf 876623) (lf 4353927054535982366758) (lf 3211543)) (node (lf 26940786663433) (lf 5704933395) (lf 68727060930667) (lf 3260783)))) (node (node (node (node (lf 1335429) (lf 1597447) (lf 1335429) (lf 1335429)) (lf 1053944579064430763) (lf 119311307530437) (lf 132507057873069)) (node (node (lf 1433735) (lf 12482723880) (lf 1433735) (lf 1433735)) (lf 12819161239) (lf 68725987057693) (lf 1007715)) (node (node (lf 1269787) (lf 1597519) (lf 1269787) (lf 1269787)) (lf 117111747322053) (lf 9445746397716005191840) (lf 572024230804963390)) (node (node (lf 53330676293661) (lf 125359358771296) (lf 53330676293661) (lf 53330676293661)) (lf 7315628109) (lf 62129454243913) (lf 3178801))) (node (node (node (lf 13221601413) (lf 15435874311) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 122610110881943) (lf 1957999)) (node (node (lf 10805715085) (lf 102266124582956) (lf 10805715085) (lf 10805715085)) (lf 1417373) (lf 123709890928797) (lf 8121147495)) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (lf 7896134315035445444742) (lf 15504007331) (lf 141304359002353)) (node (node (lf 3422855203) (lf 138554572243056) (lf 3422855203) (lf 3422855203)) (lf 909391) (lf 128108608659657) (lf 3244363))) (node (node (node (lf 40133852274697) (lf 1597464) (lf 40133852274697) (lf 40133852274697)) (lf 16040452267) (lf 123159866671304) (lf 132507192058031)) (node (node (lf 3025491222364862709779) (lf 12482773050) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819325103) (lf 69825364451415) (lf 8523833451)) (node (node (lf 1302559) (lf 14228774996) (lf 1302559) (lf 1302559)) (lf 128107668906181) (lf 1062977070778040516) (lf 3178761)) (node (lf 10773348923200854310916) (lf 132505178579145) (lf 16040960235) (lf 3244383))) (node (node (node (lf 112710479126669) (lf 10469507100) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 14967070875) (lf 508967238012370992)) (node (node (lf 47830836387863) (lf 1597504) (lf 47830836387863) (lf 47830836387863)) (lf 811075) (lf 9371950412022486253726) (lf 68727732019293)) (node (node (lf 14966579355) (lf 17047347326) (lf 14966579355) (lf 14966579355)) (lf 1679555) (lf 131407143526599) (lf 3195163)) (node (lf 468400752277372936) (lf 14430150867) (lf 68726792478765) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 13422878792) (lf 1335443) (lf 1335443)) (lf 59926672416811) (lf 120960776315090) (lf 139104396091621)) (node (node (lf 927837191354318982) (lf 13422362664) (lf 927837191354318982) (lf 927837191354318982)) (lf 549473243359494186) (lf 68725718491165) (lf 811059)) (node (node (lf 10404224882845128286226) (lf 14362001475) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 117111478853765) (lf 1859683) (lf 141304358985951)) (node (node (lf 53330676293649) (lf 138553498501216) (lf 53330676293649) (lf 53330676293649)) (lf 14832771277) (lf 57731273269289) (lf 3277119))) (node (node (node (lf 188423) (lf 983047) (lf 188423) (lf 188423)) (lf 3154468903) (lf 9076798002144061571270) (lf 69826572574823)) (node (node (lf 11879587985) (lf 109962706092076) (lf 11879587985) (lf 11879587985)) (lf 138550948757660) (lf 139103053717709) (lf 7986798679)) (node (node (lf 51129237069837) (lf 13422420040) (lf 51129237069837) (lf 51129237069837)) (lf 44535120453701) (lf 59930162520133) (lf 141304291885296)) (node (node (lf 6644129827) (lf 139654889193596) (lf 6644129827) (lf 6644129827)) (lf 1958095) (lf 128108541542600) (lf 3178833))) (node (node (node (lf 79791760605864921497911300) (lf 14227767320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 8255152219) (lf 140203773452463)) (node (node (lf 15944596496403) (lf 12482895930) (lf 15944596496403) (lf 15944596496403)) (lf 1144019321196232862) (lf 105785658228184424664121374) (lf 8255135803)) (node (node (lf 6375612447) (lf 15034081376) (lf 6375612447) (lf 6375612447)) (lf 7969930299079227113608) (lf 129757943210180) (lf 3326221)) (node (lf 56628003282983) (lf 132505178579089) (lf 16040943843) (lf 3195235))) (node (node (node (lf 253969) (lf 10469629980) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 1810525) (lf 132507192074449)) (node (node (lf 10671546515) (lf 14227767360) (lf 10671546515) (lf 10671546515)) (lf 1859779) (lf 53332555735073) (lf 68727664902236)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (lf 1925327) (lf 9076870068535266394310) (lf 3277089)) (node (lf 58827831877675) (lf 14430134419) (lf 68727060930637) (lf 1105944))))) (node (node (node (node (node (lf 548869) (lf 11543085063) (lf 548869) (lf 548869)) (lf 10994736881380318601250) (lf 46734814781461) (lf 59930162339885)) (node (node (lf 647215) (lf 125354795368476) (lf 647215) (lf 647215)) (lf 131953275027600) (lf 51133398294557) (lf 9445818464107209818288)) (node (node (lf 13745439023113) (lf 16107044928) (lf 13745439023113) (lf 13745439023113)) (lf 46734143692805) (lf 123710025212121) (lf 16980484317)) (node (node (lf 53328528793625) (lf 123159664394326) (lf 53328528793625) (lf 53328528793625)) (lf 1679437) (lf 9076870067985174806694) (lf 3211559))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 1409359877) (lf 1409359877)) (lf 216197523944275980) (lf 52232641470487) (lf 132507057627309)) (node (node (lf 2214731785) (lf 15033172008) (lf 2214731785) (lf 2214731785)) (lf 12819325099) (lf 123709890978005) (lf 2023635)) (node (node (lf 120407194837147) (lf 15302418532) (lf 120407194837147) (lf 120407194837147)) (lf 8412634141899923931268) (lf 6913024035) (lf 140203773386943)) (node (node (lf 88521290514576) (lf 138553766936676) (lf 88521290514576) (lf 88521290514576)) (lf 15906611405) (lf 66527500738601) (lf 3227973))) (node (node (node (lf 1368199) (lf 17046757502) (lf 1368199) (lf 1368199)) (lf 7449600047) (lf 9076798001593970114710) (lf 69826438291503)) (node (node (lf 1543675923) (lf 123156845821996) (lf 1543675923) (lf 1543675923)) (lf 69823350956079) (lf 1826911) (lf 2023655)) (node (node (lf 414348759850500116) (lf 125357748158536) (lf 414348759850500116) (lf 414348759850500116)) (lf 468414498119122952) (lf 486445941139456036) (lf 3187075)) (node (lf 24741763391523) (lf 62128917192777) (lf 7315742819) (lf 3293523))) (node (node (node (lf 24740957888517) (lf 16107044888) (lf 24740957888517) (lf 24740957888517)) (lf 62126769446959) (lf 6107586587) (lf 62129856946225)) (node (node (lf 46730922074117) (lf 125356808634426) (lf 46730922074117) (lf 46730922074117)) (lf 35738289045536) (lf 123710025162911) (lf 17114816747)) (node (node (lf 6375858207) (lf 16107044943) (lf 6375858207) (lf 6375858207)) (lf 745549) (lf 4353927054535982596166) (lf 3293455)) (node (lf 15503515811) (lf 1728595) (lf 9224444023324234498218) (lf 3342701)))) (node (node (node (node (lf 9518817198302440767492) (lf 524295) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 46734747664404) (lf 110016824868412175078228012)) (node (node (lf 1433745) (lf 138548935098396) (lf 1433745) (lf 1433745)) (lf 1564839) (lf 53332555767837) (lf 974947)) (node (node (lf 13745371906056) (lf 13422362691) (lf 13745371906056) (lf 13745371906056)) (lf 97926090784102505085681668) (lf 141302345490641) (lf 69826438225983)) (node (node (lf 53328528777241) (lf 14362280022) (lf 53328528777241) (lf 53328528777241)) (lf 6241755205) (lf 57731273498697) (lf 3195179))) (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (lf 486413501586505740) (lf 531476438915366934) (lf 139104127393965)) (node (node (lf 5436088337) (lf 983080) (lf 5436088337) (lf 5436088337)) (lf 2072763) (lf 121510733455517) (lf 137455464104146)) (node (node (lf 981871590655615122) (lf 16107724912) (lf 981871590655615122) (lf 981871590655615122)) (lf 98531217785703672605851654) (lf 15772459235) (lf 9445881521099197104318)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (lf 663631) (lf 62129453998121) (lf 3342663))) (node (node (node (lf 40133852209157) (lf 12482723864) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 123709622493385) (lf 132507192090855)) (node (node (lf 1812127763) (lf 11543707692) (lf 1812127763) (lf 1812127763)) (lf 11732417495893935505438) (lf 69825498701911) (lf 8389615723)) (node (node (lf 10537361549) (lf 138551887888456) (lf 10537361549) (lf 10537361549)) (lf 119310502125765) (lf 128108474425541) (lf 3285391)) (node (lf 55528357437477) (lf 101553310987325458780586000) (lf 7449960491) (lf 3277149))) (node (node (node (lf 86321394720901) (lf 10469310492) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605713) (lf 16846135515) (lf 508967238281003056)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 565315) (lf 140202699579551) (lf 16846119099)) (node (node (lf 14966595743) (lf 16912449615) (lf 14966595743) (lf 14966595743)) (lf 876635) (lf 131407277777123) (lf 3227927)) (node (lf 26940786647049) (lf 6107619411) (lf 62129722712109) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 1105987) (lf 1597573) (lf 1597573)) (lf 1053944578930204834) (lf 121510330785989) (lf 139104127639781)) (node (node (lf 1433759) (lf 524328) (lf 1433759) (lf 1433759)) (lf 135252682260630) (lf 68725718556749) (lf 1007699)) (node (node (lf 32437539397651) (lf 1695939) (lf 32437539397651) (lf 32437539397651)) (lf 125907840344261) (lf 9445746397716005126304) (lf 572024230268092478)) (node (node (lf 35736342700049) (lf 126458870415456) (lf 35736342700049) (lf 35736342700049)) (lf 7315496973) (lf 62129454243881) (lf 3211569))) (node (node (node (lf 107761535877253) (lf 15436144742) (lf 107761535877253) (lf 107761535877253)) (lf 3288719399) (lf 119311441649815) (lf 62129856929895)) (node (node (lf 11879456909) (lf 11543248940) (lf 11879456909) (lf 11879456909)) (lf 2072749) (lf 139103322218701) (lf 8121147479)) (node (node (lf 18143888236565) (lf 16913031292) (lf 18143888236565) (lf 18143888236565)) (lf 8486430125394151096454) (lf 15772442787) (lf 141304359002337)) (node (node (lf 6644080675) (lf 139654083887216) (lf 6644080675) (lf 6644080675)) (lf 1712335) (lf 132506789404873) (lf 3260747))) (node (node (node (lf 40134926016521) (lf 13422362648) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 1794139) (lf 140203907735727)) (node (node (lf 10403111059) (lf 12482797626) (lf 10403111059) (lf 10403111059)) (lf 17114325179) (lf 52232909938719) (lf 8523833435)) (node (node (lf 2214846491) (lf 14362001487) (lf 2214846491) (lf 2214846491)) (lf 119310502109321) (lf 129757943210210) (lf 3227913)) (node (lf 1368103) (lf 114912724066449) (lf 15906726115) (lf 3277151))) (node (node (node (lf 112711552966797) (lf 10469531676) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446953) (lf 14698569883) (lf 508966138500743216)) (node (node (lf 10256524826167014998022) (lf 13422362688) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1614019) (lf 1843297) (lf 68727664902236)) (node (node (lf 12819095703) (lf 117661971955796) (lf 12819095703) (lf 12819095703)) (lf 1794253) (lf 131407143526567) (lf 3277083)) (node (lf 468400752277356552) (lf 14698586323) (lf 68727060930661) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 1695751) (lf 1597587) (lf 1597587)) (lf 59926403964965) (lf 118761551708356) (lf 132507057823949)) (node (node (lf 1187857) (lf 647208) (lf 1187857) (lf 1187857)) (lf 549473243359494170) (lf 105180088500219139439820828) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 14362894422) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 125907571875973) (lf 6913040483) (lf 141304358887615)) (node (node (lf 87046200935750735069642768) (lf 139653010145376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 15906513101) (lf 66528037642341) (lf 3309887))) (node (node (node (lf 319495) (lf 1106040) (lf 319495) (lf 319495)) (lf 4228243499) (lf 8191327264458147414166) (lf 62129856897071)) (node (node (lf 14027071633) (lf 11543371820) (lf 14027071633) (lf 14027071633)) (lf 1564735) (lf 121510330736797) (lf 17114783975)) (node (node (lf 18143888187405) (lf 13893173320) (lf 18143888187405) (lf 18143888187405)) (lf 40136939708425) (lf 55531981545509) (lf 141304291885280)) (node (lf 3615787041520735256611) (lf 1712209) (lf 131957033582792) (lf 3211601))) (node (node (node (lf 110510650499205) (lf 14362001432) (lf 110510650499205) (lf 110510650499205)) (lf 26941189365801) (lf 6241869851) (lf 8855513644349823500462)) (node (node (lf 46730922074131) (lf 13893058618) (lf 46730922074131) (lf 46730922074131)) (lf 35738356162593) (lf 105785658223678075989245982) (lf 17114833147)) (node (node (lf 2080595991) (lf 15301640271) (lf 2080595991) (lf 2080595991)) (lf 8560226109437932765320) (lf 1892455) (lf 3162383)) (node (lf 10846892702916925472774) (lf 132506252353737) (lf 16846282987) (lf 3228003))) (node (node (node (lf 385041) (lf 13892812828) (lf 385041) (lf 385041)) (lf 91882494649641645491191824) (lf 53332555817045) (lf 141303419347177)) (node (node (lf 14429642899) (lf 14362001472) (lf 14429642899) (lf 14429642899)) (lf 1613893) (lf 53332622934096) (lf 8389492828)) (node (node (lf 18144022470681) (lf 131955623329876) (lf 18144022470681) (lf 18144022470681)) (lf 1794243) (lf 9076870068535266394278) (lf 3326241)) (node (lf 32438747488291) (lf 14698569875) (lf 68727060930605) (lf 10469212167))))) (node (node (node (node (node (lf 286739) (lf 11543830572) (lf 286739) (lf 286739)) (lf 96218878664867) (lf 51132995510293) (lf 68726792233005)) (node (node (lf 9961593105864873607174) (lf 126454307012636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840803) (lf 68725718605853) (lf 9445818464106941382832)) (node (node (lf 18143619768329) (lf 983104) (lf 18143619768329) (lf 18143619768329)) (lf 55530236715013) (lf 123710025212113) (lf 1153060609606910172)) (node (node (lf 53330676293663) (lf 125358687682646) (lf 53330676293663) (lf 53330676293663)) (lf 5436448837) (lf 1908841) (lf 3227943))) (node (node (node (lf 4630585349) (lf 14362001415) (lf 4630585349) (lf 4630585349)) (lf 486415151055323172) (lf 52232641372183) (lf 139104127590605)) (node (node (lf 3288473609) (lf 15301640232) (lf 3288473609) (lf 3288473609)) (lf 1126004372998013082) (lf 139103322218715) (lf 2056419)) (node (node (lf 120407060603027) (lf 15435874371) (lf 120407060603027) (lf 120407060603027)) (lf 1630279) (lf 7181459491) (lf 9445881521099734106334)) (node (node (lf 123156108132508) (lf 139653278580836) (lf 123156108132508) (lf 123156108132508)) (lf 15906480269) (lf 57731139051561) (lf 3211591))) (node (node (node (lf 1630343) (lf 10469212184) (lf 1630343) (lf 1630343)) (lf 11879702699) (lf 123709622509781) (lf 110620845065368920025317422)) (node (node (lf 1812111379) (lf 125355869110316) (lf 1812111379) (lf 1812111379)) (lf 69823350956063) (lf 53332690034775) (lf 2023639)) (node (node (lf 414348759850500108) (lf 126457259802696) (lf 414348759850500108) (lf 414348759850500108)) (lf 468418346611163144) (lf 468429893160960036) (lf 3195139)) (node (lf 55528088969251) (lf 53331750363153) (lf 7315742763) (lf 3178845))) (node (node (node (lf 42334217805837) (lf 983064) (lf 42334217805837) (lf 42334217805837)) (lf 35737416605737) (lf 4501428942933745877018) (lf 62129722695729)) (node (node (lf 46731190509573) (lf 126456320278586) (lf 46731190509573) (lf 46731190509573)) (lf 35738289045536) (lf 140202833862815) (lf 17114816731)) (node (node (lf 10805829787) (lf 16107823216) (lf 10805829787) (lf 10805829787)) (lf 876621) (lf 4353927054535982596134) (lf 3326223)) (node (lf 15503581351) (lf 5839167571) (lf 1941613) (lf 3211631)))) (node (node (node (node (lf 1106053) (lf 1105984) (lf 1106053) (lf 1106053)) (lf 837765199746654370) (lf 50583239688212) (lf 132507057873125)) (node (node (lf 1695889) (lf 139648446742556) (lf 1695889) (lf 1695889)) (lf 1564823) (lf 68725987057741) (lf 974931)) (node (node (lf 17593863946248) (lf 13423370312) (lf 17593863946248) (lf 17593863946248)) (lf 97926681079912863791333380) (lf 9445746397716005191888) (lf 572024230805094494)) (node (node (lf 35736342732817) (lf 138552827412566) (lf 35736342732817) (lf 35736342732817)) (lf 7315497029) (lf 57731273498665) (lf 3309867))) (node (node (node (lf 4630683653) (lf 15301640199) (lf 4630683653) (lf 4630683653)) (lf 486415151055273996) (lf 531472590289027094) (lf 9298240007368015970476)) (node (node (lf 5436219409) (lf 16912449576) (lf 5436219409) (lf 5436219409)) (lf 12550774941) (lf 123709890928845) (lf 2023543)) (node (node (lf 981886983952629915) (lf 983107) (lf 981886983952629915) (lf 981886983952629915)) (lf 98531217821735768159698950) (lf 15369789603) (lf 9445881518900173848766)) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (lf 647239) (lf 66527500509225) (lf 3162443))) (node (node (node (lf 40134925950981) (lf 524312) (lf 40134925950981) (lf 40134925950981)) (lf 11745452199) (lf 119311374647496) (lf 140203907735787)) (node (node (lf 3422740499) (lf 138550008840236) (lf 3422740499) (lf 3422740499)) (lf 11732696719620923834398) (lf 53332690001951) (lf 8389615707)) (node (node (lf 14832378013) (lf 139651399532616) (lf 14832378013) (lf 14832378013)) (lf 128106595147973) (lf 130307497681093) (lf 3326211)) (node (lf 55528088969221) (lf 101553901283135817486237712) (lf 7181459499) (lf 3342685))) (node (node (node (lf 112709673787525) (lf 94568469331996) (lf 112709673787525) (lf 112709673787525)) (lf 62126769446957) (lf 14967070931) (lf 4169459615997977296944)) (node (node (lf 17044108140563) (lf 139650460008506) (lf 17044108140563) (lf 17044108140563)) (lf 581699) (lf 8265145767599913156766) (lf 9372081034554964132026)) (node (node (lf 10671579287) (lf 16913129596) (lf 10671579287) (lf 10671579287)) (lf 12175328519692063703106) (lf 128108608643239) (lf 3277079)) (node (lf 468400752277372964) (lf 5839151123) (lf 68726792478821) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 1597575) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 121510599237829) (lf 130307900350637)) (node (node (lf 1695903) (lf 548904) (lf 1695903) (lf 1695903)) (lf 1531963) (lf 51132995575837) (lf 1007667)) (node (node (lf 50031738724379) (lf 14227767363) (lf 50031738724379) (lf 50031738724379)) (lf 112713432342661) (lf 9445746397715736690848) (lf 572022031244836926)) (node (node (lf 53328528744465) (lf 131956428636256) (lf 53328528744465) (lf 53328528744465)) (lf 3984911095072614285324) (lf 66527500755017) (lf 3195187))) (node (node (node (lf 1105927) (lf 16107044871) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 118211661586583) (lf 69826572574827)) (node (node (lf 10805715081) (lf 11543273516) (lf 10805715081) (lf 10805715081)) (lf 2072733) (lf 123709890863261) (lf 8523800679)) (node (node (lf 51129505521691) (lf 17046683715) (lf 51129505521691) (lf 51129505521691)) (lf 8486466157489704943750) (lf 8634112179769926238370) (lf 141304358904033)) (node (node (lf 2886000675) (lf 16912449656) (lf 2886000675) (lf 2886000675)) (lf 1695943) (lf 132506789388489) (lf 3293515))) (node (node (node (lf 40134926082057) (lf 647192) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 6376104027) (lf 140203773485287)) (node (node (lf 14161240211) (lf 13087752250) (lf 14161240211) (lf 14161240211)) (lf 17114325167) (lf 69825364418591) (lf 8523833403)) (node (node (lf 2214846487) (lf 14362992726) (lf 2214846487) (lf 2214846487)) (lf 128107668906121) (lf 127558718603460) (lf 3178765)) (node (lf 25841275035683) (lf 132506252353741) (lf 16846266603) (lf 3318163))) (node (node (node (lf 918820095555379332) (lf 13087506460) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695639569) (lf 16846119067) (lf 132507192107241)) (node (node (lf 10256777031044749778950) (lf 647232) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 1630403) (lf 53332690051153) (lf 8389607532)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (lf 1925325) (lf 127008828350631) (lf 3326235)) (node (lf 32438747504683) (lf 14295916691) (lf 62129722662989) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 1105999) (lf 1597603) (lf 1597603)) (lf 26941055082509) (lf 120960574963908) (lf 132507057823917)) (node (node (lf 1140957193) (lf 1695784) (lf 1140957193) (lf 1140957193)) (lf 549473243359428634) (lf 105181121531399715726917660) (lf 549504032302579762)) (node (node (lf 10404369013426501156891) (lf 15033172035) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 125908377247941) (lf 7181475939) (lf 141304358756543)) (node (node (lf 87046201075363972919820304) (lf 126459138850916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 14832738501) (lf 62129454227529) (lf 3350935))) (node (node (node (lf 581639) (lf 16912449543) (lf 581639) (lf 581639)) (lf 7449468971) (lf 9076798002144061571222) (lf 69826572574767)) (node (node (lf 14027202705) (lf 13892943916) (lf 14027202705) (lf 14027202705)) (lf 35738356244527) (lf 139103053717661) (lf 17114783959)) (node (node (lf 51129505521685) (lf 116561655005256) (lf 51129505521685) (lf 51129505521685)) (lf 44535120437257) (lf 59930430971973) (lf 141304291786976)) (node (lf 11476983971) (lf 53331750395977) (lf 131957033566408) (lf 3244369))) (node (node (node (lf 109960357789828) (lf 15033171992) (lf 109960357789828) (lf 109960357789828)) (lf 35737416622125) (lf 6376087635) (lf 9372026984762365821102)) (node (node (lf 46731190509587) (lf 116560715481146) (lf 46731190509587) (lf 46731190509587)) (lf 35738289045536) (lf 123710025195735) (lf 16980599019)) (node (node (lf 4228112411) (lf 15302516836) (lf 4228112411) (lf 4228112411)) (lf 8560262142083443769480) (lf 61029808365639) (lf 3211535)) (node (lf 10847144907794660253702) (lf 123709085524113) (lf 16040943787) (lf 3178861))) (node (node (node (lf 647185) (lf 116558702215196) (lf 647185) (lf 647185)) (lf 132503030849709) (lf 68725987057755) (lf 9445818464107210014928)) (node (node (lf 14429708439) (lf 15033172032) (lf 14429708439) (lf 14429708439)) (lf 46734412161093) (lf 53332622934048) (lf 17249050875)) (node (node (lf 35736342749213) (lf 14228062292) (lf 35736342749213) (lf 35736342749213)) (lf 1925315) (lf 8781695141208057757862) (lf 3178789)) (node (lf 58827831861283) (lf 8043744303020015894674) (lf 62129722466349) (lf 10470088732))))))
set_option maxRecDepth 524288 in
private def p2462740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc41f8452985e614a2324c3b30c910f3e1d683ce861f0bb418746478766191a325c3b30c9513761d884dc89b30ec426c44db8762136a188c2ed06210c36176830c80b700e402d405980720162197c03f065d0cb601f832c865700fc19543cd875a0f321e8c3ad07a103e601d80f881ef00ec07b4a7785aa29ea030c3b914ed0106020806087c70ed41f14101808604020f4c04503d119761dd865c89e30ee427843ff85f20ffa192c2f50649197e1dd865e8a6f0bec29b44f3877213ca277c3b909dd0cde17b833686670bdc19946618776198219ac2f70669017e020805e95fb094c57e4b478c7614742b34b4595b61be25a1c6c3066215ea5a0c76f0ec71d8c0434a5d801a29743b54a7b8d821ba439842cd8e2219b4131870f0cda059413b8a7b059927e626c836f13f21f423a3c74700192cfe2d285ab13412cf624586f4942302ec5084b3b8a5e070a59cc4e3166f0f74225850e84ff0a0413f809a966b04741504b338412070a3d8c36f0c8e1ec43fb87e69663010c02288450d820a52405c8dd10152cbe35586a90bc92cb6327872896571b2c37a439b87360e943424b298c3e156a593c4d709a627ea592c0870eba1fd43bc44438cae1ca221ec43d0d4a110a3c0c7f70f012c8e3618331088529ee53d80868ec71fb43b14b1b8ca2298c5794b138c4a1a124efcb131635235e46b89df10e12c862da86510d0d2c7e024835e947f1afc271844b147e1caa587c3dd161d2c761f38408880b1a64202854696371a1c34483a50ba60e0a235c46b08d210ea58cc0ed0859278e31989e2962f1aa43934b159132277c4364b11962216bc2cb88a896270bd417b83589623226c2cc8946961f161c2cc867f0ca2240a397c2d705b2026a396c72f0d421cb2586c3bb076a1a1a585c6f90d2a1022584c3e7085d2c1e30185fd13412c161e28674898716dc2a944c189860dd42604b038d961be2580c52b15e5202e405809a95ff1b1c3564afd8bbe084257dc3ed098e10a257cc6cb0e251d0e3fa874300192bde34c84288f4b1fcc3d24af58b6615ea3aac7f30ea92bce35e86510af52bc620f842107e61142577c6d115db124c37c47b98f720dba575c1d505292ba610882a695cf0fcc572c44908352b8e255847895c312cc226842095bf148c29289ca95bb122c2054adb8d2a102a56cc303129d2ab61818aac95af13142224ad583b215a2569c3290ad11e4e3c9808695a306342814acf84de0ba23afc75f010d2b0e15a8ac312152b3628e856495970bf41a24ac99216062c563c2b7111d2b1636e8a8f92160adc15a8a8e958722c4560c8d1157f099c1744abd810e1eec3fa875c9577064c1744ab987ce102a55bc3a30ab12a3e4478a8f11a12ad62d88554951f22c41338a8e9567038c5504ab1878a140a3d9c7b306dd2abe0c582e2955b14742a14aab8606167c2a54aa983aa07ba553c19902152a4e06a8a92954b151c34c840c95470c0c2074aa1831a2a7e02b8110953b131428a4a9b863e156254cc1cb03e92a5e13782e08f6b1f343a6c36f0e9a1ed254ac24f037e085a549c16f02612a4602b810c951f0ba40c5886a951b0c742ab4a8b8df62a263498544950f16b4542c3c5068d2a0e29586c3066216cc2c04a818a8a1a4c37b47af87860f2c1b780690f5e1fd43ab4a7f895629ca3a2c0ad03de07d412080870eba1d143bc87bb033a015c1e64a7d810e0b4453dc7630fda1e6a53cc5f50ded29de0b680bb013529d618f841894e70fd420f4a718a560c642d9855694df188433f4a6d8c9e29ae308867e94d31934298857a94cf05ec1714a658c1e14b42a94a638d4e1ca2510c6dd144129863a287af06dd297e28e854494bb1fdc3a34a5b879619d20d5c6cb0ded069e0d3808b0355296605380a505cd295e1f3842c8e2f0d1405483428e2b1c5c345871494ab25f439c897694a70f9421f4a518d2e1be2527c3190aa529361988444949714bc2aa4a498f620dba523c5cf05452916480861b1209290e39a8a4189c61afc3954a3f8d5210fa51ec4bf14770fcc20d4a39899a1c4a51bc225045e171c1024a358d56106a519c48b0a0528c62958552945f18a42aa4a2d8bce11ec3834a2b87420e7c3834a298d661ad4431833110b9289e32a809a944b1b743834a238d7a288632887288f571fb43d54a1f8dd20a9a50ec3310d86110250dc6cb1433180c37b4a178da21be250ac3190aad284e28e858b0a8d2846125816b0135283e1fa841a941b0f9c2064a0b891a103a3b9c7f70ee51e363fb878c923324640104a098d561062503c82512a6026a502c3dd0a31280e1fb80d89403235c405802093ff1cd447f49fd8d7e1c9a4fdc08706de1d7c4fcc7f70f6127de35584130aad27d6259841a93e70fcc22049f1891a064c27f49ef8dc61ab24f6c3f70d5927ae31d866c93d3133427f49e784ce27960c582e893c7131438749e187e610fa4efc4b709520e0a4eec3f30875276e2f386f693b3126437c49d7810e016c3ae87f50ea51d9e3d68751810e1d443b349d5892613fa4e9c61f0aa927460cc82e2939f0f8428a474b801a021c3a387f70ebd1d26006874b0e9127361fc8444939700341b787490fe61eca4e4c6d10ded1e4e3ae87f50f25271e0d181a101352716181840886ff0dfc01049c38786124428149c18902131c27f49bf8632250a4dec3190831) (ReplayFast.packedGroup 6 0xfac08a840b0d3e0a8424284970b9e1f0a608cbf309b1303e5e38bc90a420fa434f4c0d8cc61c2427a873e978f0bc4176840c978b04440258a9f173e1d743d0875f0b561b5c3588bef178e2ae45e28a0c9817060c604c2c105c5301e4ac873912c930165cf875d0ec61e843b7830f0002300e0258c0181f204325ffc261057e0b825fec90b0e6624125efc5ab176e2f6c5cf875f0e9e2f9c3a387a900ae2a441e28349068e0fac07882ff065e2f7c34f4bfb823a2d6a5fcc6d717c60b2c0854bf784e606541734bf58f861f5426c8ab9071a28325f9c3e908ae102a5f8c2c30dae2f7438484f503322e64553873f153e04441738663009609843b1876f01f2001c14483eb019a2f9c34f851d16b52fbe5db8bc897db0fa423e84c908cd2fae14381b105412fa61f383eb14bb297407c42cb8dae058c1654be78eba1d7c3d0874707d6102c2068be5871a0c3a5f1c15902b61c4a5f0cb25033d2f7e29187c297bb0ecc1d8870e97b70bc4179869e97ab0a1c5ea4bc7821604445db8b6d00961d7c3b1879717921dbc5e380f897b31b5c26882ca97af07140fa4bd5838e1484202869e97a709ac5be8bd18bda17fc3e14b7d8cea19b41e18b7c979f1b5c164863f0e212f265e4869d050e0a24206830b0e8d2f265e68bb917922a925e6c1c7039e1d1c1f5869f0a7a10325e5cbb90a962f2618487c2978f0fac205840d178b12241874bb3976622b25e0c89f17812f0e16187129783005400f801d0fc12ece5d989b6977f09d45dec19905d12eee31d86b70e1d2ee62f4851f0a892ede1f4847d08152ed631b85e90cd90b2e16587129767219c15a82b7120e23344f3888a89870c542614bb185862d4a5d7c27513c92eb618a85b30aa5044e071848d1716051427f83e50226131423c4bab8a8a07bc28d81d50af92e1e1618b86975316842a24853802a214a5d3c2c3155d2e960ea80ed05292e8e47c8b60969f00545a74ba1919622fc30d86890e0e1a9c36f86e10aa60e645ab4b9f807600e40864b8d971a11025cec2c5058e1d3a5cdc3cf14c21eea5ccc6d7058628e25a5c86f110e2d2c4424b97839a15125cac5d30cb92e4e1818348972306640c58882971f06641734b8d81fe13c421d4b8b81c612342054b898dae28e25c3c6d716f52e1628d82fd0a8d2e0e13585f916092e0624487b896ff0b0c1704b7d8c6e1f0a51cc6b914712dee35b863b0e212de63a787a906592dde28e856896eb169c1818aa496e7038c4464b51802a2d425a6c01516992dc604387630f1e1dd4100811d05452dbe26484d113f52db6028819702212dae02b85ad03e92da60fc85250379018e1348063045d2d9e45f88cb0c422d5e00a8b5696cb00743f64b6387d6102a5b0c01f003a00544034b5f88c604725aec5f915552d6e36b8711054608fc2e680870fde191a5acc3c106912d5e00e801f0fb92d5613a82e696a7099c1704b51803e00745004b4f803e00743f94a8780ae2a1a429c01f10a52d3600f801d10252d2e0e68a5e969309ac33a4b0d875e1d9c1974ae384de19d2524c1cd03e9287e35e86570af524e62498193028924d64c985a5114924c644e88970e9524b6354841a9253247c4ac882b0e9524961f087370a31248613285eb13f524763658af905c60b8437c815b08ae136405587510fb1246632b85310bc924563768478922710f421f86c30669243e29686ac91e70b5450f43a1874a0e8420f48b98a3e1a7a44cc5210d3d21de37e86f7090e126c36687b28b071aa420e457f8afe1a8c2c14853803a1ffa41cc2f5083d20c601980768e8b05643a2402190720082416c82d117120864208898902f1fec4294813907a21da403c80f10251ffe41289188fef20a43fb47f5906a1fd23f9c7ff0fe51fb641887ec8fd721143f547e190061f823eec8070fb91f6e40d87da8f931b84571438390420e0a3cfc81f0f9100de01b879e85ef011c17b42eb902a0baa19bc3b7066d0cce1db8332866b0edc19a47d790421f5a197c3af065d0cb61d7832c86570ebc195432f85de0cba196c2ef06590cae177832a8707205c1c1401f803e0e0a00ac0150705007600e8382804324b401048b99242008244cc9350041214e429802090ef24c4010481391e600823fbc91d00411fd649480208fe721dc01047ed924a00823f5c93900411f8644c80208fbb22e401047db921e00823ebc91500411f2648980208f3f204c010437d86fa008217bc2f700410bae175802085f30be4010437386e6008217ac2f500410bee17d8020801b1e7c00647918f3e1e423c5c79f0f151df63cf877c8eef1e7c3bb47718f3e1dc23adc79f0eb50fc63eb83f086df1f5c1b740878fae021a3e2c7ed0fd514a63f985288f0f1fcc3c347838fe61e0a3b6c7f30ed91da63f987688f531fcc3d4428b8fee0a2a3b2c7f70ec91d863fb87608f871fdc52447478fee1d1a3dbc7f70fc11e8e3fb87c88f2f1fdc3d147598fee1d623aec7f50eb914a63ee85288ecb1f6c29443f18f8a0fc23b0c7c307e10dbe3db836e85171e5c14540878eca021a3aec75d010d1d3e3b08086801b1d3c0064745875a1d124efcb0d13bd1ebe1d687ae8f630ecc3d84adf85e62b7a4ebc03913ad2c5644f8b1491af237446b4ae387ea2b8a536c73314d929ee2c58a5e83c300f40f041dd807a077207ac03b01e9077e01e81de87e3)) (q (ReplayFast.packedGroup 6 0x102c206860d0db6117417082750a7a062c15f875d010e1d7c3bf8789150a015c1818b6b03e606bc3a381e103a60a2434f82a10ac208743364a858f761e8418783cd0cea17e43efc2b50e8b0adc437460d893e1f345ff876283ff16ac5cf82750d221a2c34786b3081610345fa81fd03160b8413a82bf0eba021c3e387df0fde127c1b6845d0c960a8433686730e8a150410e860c836b1a5c0da86910d1607fc0c2810b148f05840ae829c8d2f23dc294c1990b9d07fe0da868f17ea1ad45db81ff033207f429483048a77012c088452990861ccc41b430583322a7c167cbdf05471d743b187bb0faa0f3c26e850085330be417d86ac83ff06d43478bf5081a102c35986b50d161a445fe85ab03fe14f4185830504c630120ffc5ab178e07fc14c82630a750a665cf875d010e1d7c58687a10f3a0b3c14c830f00ae2a1214ccb9f177217a40e3874705360a742e680cd0cda07b408641ff8b562e7c5db8bc70f8629843af87a10a520c3c0ff84fb02162bd414e8263048209140f785410cd907fe13186730cea090c2a081ee836b2edc5e38b9f036a020c0c28a9f021604440b0816301de0574025850109fe122414c82e704ea0f3c3df87bd0e921f0c14386d903fe0a8a14ccbc717fa16ac52386970d261a5436c840d0f72298400687a1061e071c2a2866903de06dc14c4a47948e1a7414e4a47978e10345f58a47050e1d0c3d0830f177217a414f81ed0b9a19b2523ca470d3d2fae3dc8a61001a1e843b5c28711320c3a0dac1b503321dac5efc2610f6f0afc173476b8332173c088804b153e2a9c5cf8bbf0475173e1d683b10a0108ee0cc8bb7178e1d743af87630e9e1e843dd87d50ede08fc5fa823b0db21f0a11fc3e707d603e211dcbb7178e10345fa87c3079e0c3c280851f09ba1a7c07882870e9107f613a82e8836b2edc5e388f717fa16ac2e782630a7606d43e183c3091219d41c7840e836b16ac2948263173e2edc5e387a7036a1a5c3498695081a2fd429e87b914c21e84187823f047619b4006854103fa075c0de452984c6015c1e281f3048619ca11dcbb7178e2fd453087a10b56098c206853d08160c3c11f86730cda13ec2a0810b03de033411d8241053108fe5db8bc717ea29843d0840d0b56098c29e830f0816091431e823f04860cb40f785410cea13dc27d829908522bd408541b58fa21dac13185ab173e2edc0da83e707d6137460087b7009614a229dc6390cda17b415a88b48a532edc5e387b914c21e843bb8bb7178e00340eb81f303de015c0e3830f141604745f541b584c62e7c5db8bc7081a2fd429d853d036a1a7c14387490e861ecc3d086390ce619b41e285e9061d06d613181b50a5114f6025803103e906d60eb81b503dd14ee131800700020a2434f85298a5217242e2866c8a53098c53087b30f4214a4339866d078a14ec187452984c618f412185290a7a07ba2e7cb9f176e2f1c3af85cf0d2a1b64321cbf50f85173e5cf87630ede1f543af8773010e1e743c4875d0f4216ac5db8bc717de190c2e7869d050e102c2068b8b17ea0b3c3a38031023a1f0c02581f10222078427d86350cd6171c14f45cf973e2f1c2d58bef176e173c1f384dd0f6e1f0c6018773173e2edc5e3874703fe2f7c559830f14152f7e08e82cf05451ede1e1848909f9173e3b98bb7178e2e2c34f8bf5023a173a321c00700020a245ef41378d621b5c5ee8b9f17f22f1c09b82c30e261c445fb8aaf17e61edc5c08b890c8a190c5f884d90fa21dcc3e18bf50d3a0fac5fd4bf588160e342064bf1978e0f9c506840b071a2f963a687cd093d2e265f9875d0ec61f1c3ea84d907ce2834205838d093d2e061618bf7178e2fe45cf8bf08f6f1ac436b8bdd0e12198c5e786370e7e1d7c3b184f517e904de09b8b6d1702157e3588051022202b4055807d178e2e7c2d5867503e619cc0fa85c30c7606bc2af869d051210340f080310e8e1e122afc1af178e1b5c2af87650f6e2f343a380310396103c1c9860c8ecb1e140f0455f835e0fac206869f03c215043b28784826f04dc2af8b8191fe1ce4482455f8d622f1c5fc8b9f0dae2f745db8be5153e042c088804b0abe0b243888b89047e190c57a82a30d3a0a1c144840b001a2e0257acbb7178e033407c876b0ee61f0c08e848914160e1c281455f978e1b5c5ee875f15ea2f743a787a90ec61dbc5db8c0d01f20f9c26684290d3e1c3c2af832c981b1d7c5e3800707d62f9c206869f0612147c3e14be5831a2f2615b88728a1b17c43e141378d622f1c5fc8b9f0dae2f743848bcf0ebe303409b810b153e0444024804b0a1a2bd614382890e8d14363b1876f0eba1e843af85ab0cc62f1c39f850d01f21d1c55c8a0d181e2f92286c8f501da2f1c00383eb01e22f9c206869f11fa0bf428e844b12060cc41ad850d087904de3588bf90dae2f745cf8bcf0ec61dbc3ea80870f121d743bc875f0b562f1c0cf8467179204dc34d869d050e0a24205840d0e8e125c018830500961f0c60281f1021a18dc0f0870f084e159209bc6b10dae2e7c5e38bdd0b56119c5e4890117f2304c57a87470096043407c83e715721a7c24b81370b9f1f0c2e782a088cf0fa408b848517e6119a57ac6b117ba30541f388fd01f213643638a910e1e23d4319863b120614ac1988af4982b2f1c205869f092e149c3e14c13978e) (ReplayFast.packedGroup 6 0x6bc0f941b586120c0c20381b4979b1ac45fc4b8192da20fc4cd8737121226ec60782610d621b5c5d382c317121c4a3bfcb6d03322a9c1308b81153e1dfc08847b783321eda5e5c1e103e52efe0e38bd317991dfe025823a860b2edc4b6883f0d1e1ac435a8bf5060a242203ac0750751046613589e505d206545ff860d0eba1d5c5f08bb1010e1fbc5e587a10ea22d4c15e8bbf0efe1ee41f48119081a072c1878c0380ae2a44600cba503e51dfe2ff877e97c309ac1b385ed03f6089c11581cb00d12f2e13585f9039a19b453d8bb90c9517de35985648bd32ee45e585f70f85158606682a081df0374077810a83af17dc2f485410f7200341f580dd0819046636d836d06ca09d45b581ef03ea012c02885610ce60f343df87bb0eba0afc0eb82e718061d2408382890232034a2b0c243010e1d3c3f7864b0d6615840ec869f17a70a243a44bc58cda19d41218abd957a0f325b2c96f003e005400e882093fb1b043984137826e216c15a82b711f623044f3887e90a7062c56741ff858627420a0cbb1118104f65d889828277254c4294137976604dc09d884d027a0ad44258bb1109d04f64358ac5027a16942d588610abe219209ec13d10c2157c38388650bce18a4425826b0cda18cc4278b53057a1b04394413d856a0adc383884f1096211c2f381cd04ce2aec42f8b5305d208bc15e813d0282290455c885c827704dc5d9813b03fd157e30d870683ff0ad415b8c1711a504ee0ff855f027616942d7859918022e9c480890311ea29142958bad0e0e1b7c3708ba28c872e844fe413b8c8604ea5adc26903e914365d18621120904ee3588bc7173e2fe436b8bdd056a30042338ba7120a22d45b287070d4e1b7c3708bd10a1a24045ad8bc50ebe2e8c1c284c30f8604ec47a85c315661c3c47f84c5045b0f5c28a413b8d622e7c36b8bdd17f22f445e2875f174e24042338bc70f8607ec1168bd3081a103c34e813b05412f4e17e855896b71ac45e38b9f17f2072c0e285590aaa0bf42db840d11ea2fa4548450d8d622f4436b8467178e2e7c5fc8bdd039a2dd45528bc506120c2c3af850d16b52f46028818902212f1636b82c904ba1c4412181ee96b7073435886d717ba29ec2a2806316b52d963588ba70dae119c5e38b9f17f22f742f38a45039a2dd45528a7b0a8a018c184830b16b71a6c34c851f0f862fac3af811505922d6a316c6230c5a2d925d0c61b0c4e2d964b3801f002a007401049fd9342257c310801f002a2d922afc1ff158a157c07189fd0b4a1c1c15b8a2293fb038c562870713fa2f222afc1ff0abd2d8635a8a5696970f7428a455f958a1c1c15a82b70abe16945118a450b4a161c0c582e904b6099c5d088c69447222430d88848abf2b1438385e7056a2e7c5e3855f144624145e488f7116a23fc30d8901039a2a942a28b7506120c2c34d868d0d261a6428f88f508ce2fac1ee811501a603c428c844b11f9288e15a8ac513fa062c55782e9057a099c46888cb118a1b04308872b09c22d9a4fec5e7056e0ad4562888f0fbe22245a9861b057a288c5a5455f8abe24145e488f90c2218840c6811316c1157e27a82b7056a0664610826711961f7c45f86110c42044c5ab41ff83fe157c321c0e31801157e35885ab0dae2f745fc8b9f179e157c3a887d90ebe2f1c4fe864305860ad46008c27116a119c5e88bc48c872f1c5ee87130e222fcc26c863707ce190a5e2cb9f0ea21f043af8bc70dae19d433681b7079a18dc54f87c308ce2f824fec5ab0d622f3c5cf8bf90dae2f742af875f178e2edc5e28bd3031a1f7a0ffc1ff01c6037407285ab056a0adc5e487df184e1ff443a887b0c1a2ffc174819502121d7c0fa81c50e8d18e615e872883ff16ac5e38b9f158a1c1c15a85e7184e19d433683ad077a18cc4fe81b703fe23e4407890b179223fc45a8515098a138c47e86b514ae283455c80f101e614f424286c10e521cbc04e8639038a07e411341ff981e07fa4fec2b7158a13d4610890b179206342468ab909fe23f426289fc984f09ac13a88b498432e441744137826e30844694c25838e1512611c18502c2042a610c84d056a0adc60bc8b313ce21c2575c2bd15d5303e0288bde826f04dc607884e96fb19d45be83cb0ebd303e60782c3182e219439c885f1762212c60fcc1b183b0ae44234c1b83260b8a60cc28907d61a7c2058bf50b9213e43e182e704e609843af4c17981e0b0c609c27505c12f965fa8be4981f21ac39a873310be2194606c84f04ea2aec5f746398e8e1d243af86390f652fee2468bef856e211a09bc13701c62fbc6008bfa980707d408482e698031f7c5d88bc897f70adc4418735111d2fde02b81f097e300ec01c810e97df038c5e480e303320ba413387de836b0f3c2814137976604dc0da805116da27fc5efc195022106d60da8b4103fe27fe4ff890a96832bd44da873913392bd639a8733132d07fe2d582750c1a07fc542c3ad076619ca306c2c103062d520ffc5ab04ea2f1c0ff836517ea1a7434a83e707d618340d882e08eff19d40dbc389070e103a0d8c18b173e0afc3af87630ee61dbc08e80f9054204340258747036206dc0f7460d973e042c5aa82bf168208fa0ffc1ff0b562e7c0fe818b0efe0fa4306840f17fe09d42d5853d03fa062c5cf875d0ec62a143b7823f15211dfe0c58275178e))) (q (q (ReplayFast.packedGroup 6 0x23ec36886f70df217cc2e188c116ea260c39b897709260acc43f45618c120dbc3f144038da227e448288f711e2203437b86f90932122c1c9848310e623fc39b890b0d622f843dc87770ac203740728403001a0a1c34f81bb05420a6c0af811c8ac30dbc3f187b30f861ee43588bcd00fa0144088810d0156101c0f981f50eca182410e81cb001a0a242b04be18be62f7e15988b495470fa42044185976e2ae45b68aa30f861ef43e883cf0a0613f40c284dc8ecb2e043a4828907d61a7c28e8764979b1f0c3e887b90efa2f343588527033e0b2454f810b02221c4c02584d907ce28340788bea93f31b445ff86f70df21264245839309062f7c6058be117e6149c2018c03180a1cdc60486b105860b8c3898103182a00fc408842f13f130564fd891d05de10ba604c843126e27ea602c837125627ea601c82b123e27ea5f9c27317cf06541744be1876625644b28b750e6e25c25efc6d10be6170c5ba8b0d17661cdc5ebc8d1177f0acc4474bb391120acc4654b0d91060acc4624691981e2e7c348868f0d6a1acc14d840d05821d746028b0d0f76015c1e88346972726844c98737134d2dd635882c30e212bae000873f15d623ea5b9c05706891ed63da849c95d71b4437b86f9148f17f424c8a9c8ee3012c5e387b914c21dc43d0830f081a283434e83eb148e03e254ec8b5056621ca54cc109080d296627a8740949b12542fd86f48f8f0bc417684088f6f14f418747838a4230923bfc52b0b66155239fc60d04ea1b444f2887f0dee17f415988c08c1b09d43688a790c1a0ba40ca8bff0dee1be42fe85fb0bd6120c542852701ca04240f981f5007a06bc3a7878303a5149e5cf8bc713f50b3e45e8805116e27ea001c95d124620bc4fd40019766000c000889283ff09bc448411387f21ab2000c0011142212445781ff115622540898ba70475044e4588ac50e0e0adc310861110da2f040c58aaf02260af445284e10d821caa0ffc849115e225415a82b71122214c43640019142212445780010e721ccc44a88a503fe22c209bc2c305c50006000889480a7014c088404d8d862932000c849115e0004071823a800322ac4578801113a000438486b10dae2f3c1618bcd174e1cfc38984f5171229645ef400191621cd44528199059e0c146048137033204445538bb7112e200444e875f0ec61d443ea877f000201341e28ab10a02122426e87c307ce03c449882870a4e1a7a24fc6350ac90c1613c82e880031d3c4eb876d0002009c50680f8859f1a3c5c5823b856e21b209bc2650f6d000e5d98137130221a447683050006161c2d285af0b3216ac4d2894d135a242429589b30476060c4e98abf119d08ee29589b316e626cc1338bb1137608ec57983270662263c1f386b505d2040c217423b936625b441f89bb15e60c9c198898f07ce1ad411d899b07ba2a742144003826e000c484411980962a62001cbb3026e21a44c0830511da04640018c0b10d2038c446849f13762ec4167449f90d2038c446849f072a21a407280dd12da24cc41f87c713362bac28a83dd129a015c0fa81f3035e1d245ff82e916e306543a74aeb898a138c4c78a5701da041408181f305ce1b0457547c7977a21a224fc86901c62234420896f0d6a1acc4c789ad0ca22f4c4cd819905d20e5613382cf8566233a001c13710d223b46058002847f0cac2b44003976604dc4c08305023221a4476896d126620fc16780030dae0b0c3898711098a08fc13082430f6e07cc4cd80570a2a0f744a6423f8dae0b0c3898bf30e222e9c607876317121dbc5538b99183203e2001cbb3026e260443488ed060a0464167866312da20fc4dd823b16ea2ffc00141b18a5e1562001c98110d225b4499883f0362012c001811104ce062c46782b3111906c6499896d107e303c3a8877f0ec61dbc3af81b104ce233c159888d0316119c54f810b17ce08fc1438c148363303c4b6883f0eba1d5c49989e505c2223415e82b3072a233a001c04b0222062c0008003181e1d443bf875d0f8e14f40fa840d141a103c0e5869d07d2127c0d8836716e10e56360822518062f9a112c1c503f2089c112839500d12dd641f896d11da198c167823b133626ec6078b930a2a138c4c78a0d06162ffc5ba4b93877a0f744a6805717252dd64b68933107e1d443a7875f0f5a1dfc5df8b75129a0f7428a84c509c6263c1f3842914ae03c419687490a3a0a1c34f423b981e06645538a9f0222012c11d82610f6d0b3e420896f0d5e1a3c35886b50d662fd44dd898f135a19441678a9f0332266c5e9c4e3139e1cbc39642cf937619444c78c0f0cc625b441f894d0b6a0cc42bd86a70e4e138c4cd8199176e0b3a08cc86911da25b4499883f1366183413a89e5111a0acc5ff82e105d2233c161819513761d3c08c80dd01ca04245eb8748823325b4499883f0d8204625c0c04b039e07d23bfc6950db21b6c5fa87b8860b2ecc09b886911da0c1448485a5134a16644d6852b0b5626cc2c3877f16e7274c467477f84ce1dfc5d889ba8eff1cdc5de899a860b2ecc09b8869130223b41828c0b12110c164848bd313662f8413388cf05662dcc4d9896d107e303c5c083050efd2f8617482e103320b0c4cd873713752f4e484866312da24cc41f827517fe1cec4f282e9111a0654159874f119e1b0408c80dd01ca04243a4840783ea) (ReplayFast.packedGroup 6 0x1dfa348c2b313a614ac4d78887063b126458142a38da216ac2cc82a3063a1bdc37c839309061df218ec58713a62ca4295852f0a5a2c444ca883512c60c7418a8b4b05ea138400e429f8b4a16bc2cc85ab0eca183436889010d2214f437b86f9110a179c1c9848305660a7c3c847658da220dc4958965120a1d94465826705d2060c0ca8bff0dee1be449ac7510c0e17cc24187b88ecb086429e8bb2827b230447d813d0e6e1d945a5861d0c1e138409d489990c221544318865109e14ac4e9884b113224d43288af3064e28a4198885d07ce10a45a984c513c70af43964899909e1b4444c8935976221aa44cc7370806217a3dbc5e70da216bc2c3877d0f2223d448588ff07ba2d2c35889e30cfd1e463688bf317fe302c54e8791176217cc6044791859e2f34468477d8bce16642d785a50b0e0a7c3be8bf317fe302c3c887651192258441989270be627ea3b2c6bd0ec91e4646285f30e7d1df62d788f5161e23fa3b2c52b0ca215f433f868107c20924141473f92b2300a348c9f912011836368840389161be2151c2a30e6e27e447f42a393f2241214fc587128a267c49a83dd0ca219fa0aac52b13a504260aa884d11be236c46a88090002234c08486950d9a1b3c14f86f31616102c1c7802f01c603743dc8871001a0acc151429f97e6236c46a88090dfa126424a887114c20acc3ab829e854722cc1338a9905d10a7e459826705d20b8408c818300d227ec11e822a8213055442688df11a62fcc46d88d51012000437c86f70932120c24a8871056622cc13385f30c060ba4170811914c21ee40c187a113f609040f981ef00ae04240e287b7001a0fac206419f97e630920c2c51f172d05560008185033e05520abc15702c613fa0aac85b109e1b4437c84950906122c29e88470dee0a8c43281550be61d920aacbff10ae21443dc87910c1a0b042018b5305c60a1c1008155053d183642b88510f861f4442f8bff0ff227ec04e827305d20b8405282bd058607cc43584db03aa21643fd86c1052a03b45b0885d17a603fc51344038582100c17142a395d6211a112c49310fd067e0cf8185000223ec39f88fb12fa302c411895117e62ffc3ae87570da21bdc37c83930ebe245c3be82a30be6099c4fd82e913ca116422e8119044a0a2434882a102121832112c2250e8d1a4614480d30542041c306c21d03e90a8e4bc88fb1816208c4a88bf317fe021c3f185e707261d3c48b88c10c120db42e185c50b8e2dd415182b310fe038406d81390c1a1d22151c82312a225f45f98c0b17fe1d8c3e682a312ee1274348818b13ca04440f580570ace24fc3bf897a85472544411819905d204440f58057127e0a8c3bf86b50ace25ea3bec82312a2021c3c7874f0ed20e4c48b86d10bde180c4fd848708fe116422e89770d222094100877d05421a6c14480e9005e00b42a34825850e22623bec201053e0a8414487490096291c5c04691904a254c35886b50d66260c4ba869112f51dc614483eb0d3d17de121823903dd14f636889d88807055414e429b82ae0432134c2390f6107e628f8542833f0004368819f0df106d632786e50e4d067e00081b50806179c36884990916120c24a853d0c0617cc2fb88f711e220343dc81f9033e0144134840703ea08740e5800d0512037415080cd021907e63d9877101ba03943a4828703f20a840af829a8ee31ee43b8815702b20554086829f053a012c0fc82890019067e3dc877d0eb61ecc3a8819f04ba1dc406e80e5044a1d223b8c11102162a7c3b845f797e62ffc60582671762000c1748c2d12ca17dc1d783ad185117de1d983af0a3614ac2fb8960985b149c084840703e600f404389fb0f121fbc17782f303c219242fb4c298ab2155417e85b7068624ea5e6c5c316e92a761d98b7512e114f60008499036a14f454e4b9f8f6614843a4453d892a120c245849908061b445f98bff18162e7c159887b0ffa21d429e8b34973f1254241848b09321b4445e8805116e0b3c29ec74f0ec617142e385ef0eea14f406e80e50e9204743064b358ffa21d44fd46918ca22f4a306c287054114f65cf86910e9e1d8c3ba860d081a1a7c14382890e920474025853d053e291e16e81108c1b1a741f58b3488071b4437c860d148d06d64e48000830b100c42688df11b6235400088d3179a061461888e9185a30c44748499072621c461482b3036930c613a85fd05d222cc0c58c2f856621c2616cb030df22c2c47786cd0d9e0e3c39b856111c630ae1338bbc836b17cc459418597e6236c46a85f50bde18044748c2916061be458588ef0d9e1cdc3e188e30f7a06640da818498532fcc46d88d51012122c24188e30e6e23bc612cc19184327ec0c182c705c5306613082c505c12f3620188df00022f3447481ab0dfa23bc245873711c5305e3c6875e982b16d4602c6c50a6607942be4bcd91a6213446d88d5101209d43368bf30dee1bf417482e10d9a1b3c24a8183048a27ea201c00108062f3442d4be18616073c5524bcd909e215c3fc88510da22ffc37b86f909160e4c241885f179a219439b886b0d620b0c5ba82e305c2170c5f1827313f52f3636886f90932211c37b8aeb8bfa1d96159884a88070004575840312fa254448b88230da223ec5ff8c0b17e61bdc37c875107261d943dc847f08ae25dc39b89830d621dde1618af88ecb)) (q (ReplayFast.packedGroup 6 0x33fe3608c9699fb29dc4b94cfb8da2276a67cc6c50b0933de24586fc99eb22ac59f89b099e7041c0f94cf1914225e42d2897e99df03b40854ced8f7a0f3254dc62b153533ae4528275132d33a630b862b003d16262c48ce9133e16544d04ce98b1e16844d44589914e22ac2c488a899cf26e44cc873713612f860728be096c703745b147af87ca102a114c7af04510e76343839d0d01339619a8444999f107c57885b7199d320e1818c8299c7193c3964ce18e2609143874cdf80a2043a66ec0870fdd2cb63728b2c8a7f183c2aa410587ce2ae452b8409020a150429f81f499b71d8c3b780f899b3180424786fc99af015c0874cd58c3a183c5b24b25964a0672524c5a71491334e12a829499a318943098b64922b1bac2ec82a6825304a448a4ccf8d56154a666cac5199712ac3834bc5807a2f12523c2ef148d2fa61788be8841b14d41064cbb8dd21b943738b5099670edc1dd857e9963122c5814beb85da2faa166cbdd0599099613c8264978b2a145e24b8987622e225c1c5ad170530f61768cb28d731ae46584c09876630f2263c3b1098d1d2e01d874a89ab0ec426a4b2787622c9a233c6db08cd2dbe1d88b6e97a71aec5e94a478762291a3a1c2ed0e8528a61788a2897d300ec5f44b8d92e2302259ac87b16692da63638b8c926320044984b1b8d7a2c6a2e4c6cf0b912ab61438b688b1b16345564c6f8d7e31ba55ac52b15692fb636a8bec975b14ac5d644c38c3a130a5b3c61916cd31de3638cba98eb16d463a462d8c3631da30cc6190c592e8630a8ba092331b9448c4a1f8a62287a5abc8bf16ad2d4646e8b50969b25ac5a64c8b8dd6322a418c3a310610cde0238336866b011c19a4cc392e60054661449f87d20fac006849e999306fc0f4449f8f5a1ee4195849e998f165413a81ee998b0c6420e4cc392e6007c00e87ea998325fc1f9898c997f02b4055867097a72f4c2174cbd8d461552523c4cd0992291a199c04706652dde2c68b7699770fec07e844499730f1c0cd8502996f0f1c2804ad38b1a14745694cb5990a312a659c301060e272a658c4cd14721a542144caf8d961c3a2e8c6e905aa1ca20fdc63503f61742656c3ff0d5932ae394872702f213ba654c73105261112653c41d08360e7c1924ca58bb61ab264ac5fd0355035606a8c9499471adc16286450e2132860c98846993f17d40d54c9d81c612642054c9b91f609bc4604c998a3a16242a24c9787760ee4393411d8ec61dd44fd811d0db20a7264ac16f0201324e27086e70e553246298864d0b09323e24c8ab8969f1b2c576487d90fa2d3a646c96b0c4218445a64c8b8dc61bb45b241138dce1afc0894b17876e0ee41dd86bf162e111255bc3a7156d32261be87f705ee010c35f89cc940b11345024c8795b61bd2642c6cd0bde1bda641c40d0d32150a640c69b0a89120624084c909fd31fe1e284fc973f147c5cf4c7d8c76159a626c48718991d0e3a187a1061931ee0bb84ee98f31e1c3a74235847208d42b34a218e661af45104c778b6228c20aac5b102a931d63268531168531ce32685310af931c647585ab112502a605380a90ce92c062d88b0098df138c39b872698db194435e872702f21ca2635c0a9014a1402634c44d02110496092847898cf038c55c4c658d9a17cc37b4c63865210c2630c7d109b5317e23d8c3e98bb122c27f4c5b8bde071c4e54c598bea19b262bc5f50a85315606e80e50e8d314e24189fa98a3036c3a44c4f88fe313636786f898971be437b839308fe1eca624c19b13f5311e139819b05d1131e26784c713f5311631d870e98870c441a44c41858a0b1c4fd4c3f85fa107a490c5eb187d0996132892113f630fe36686f6987b18fc31b89fa987706344ea4c3980aa0f2461b40f5818a03d261bc59306520d1a5a3c589168d30d623d86f894c71af4328873714c61612619c3c50a0130c63ae875700d1300e3698c02985b0f9c2144c29858a09941734c2587e61062601c6d513f52a662a3804915312f4e34c8564979b14c43564b818956106a5bac6d50e1d2d2e344867f049a198259ec3290ac92c4e1e285ad0ce52c3e2fc866c95e7066454f4aeb87e61ab256ec18705c5095612a82570e512a763d3832a95330bf41ad4759828a05240af806b0eb21d7a523c32b0f521eca3b3c5670aca076c3b3832a8b07160c1cf892c9467012c0708110830b17c40c24a2987da0fbc4e5420d841a070a26ac7b309aa1d3a3a5c0f301e21d2a513c28107b62c4a4fcc3190aae2266355841c906b196439447b78d72133438747918bea27223bec603172d1d962a1869908111a46071818b153d172624186f8854703f41fd8a1c832f0f2c0cb8a32853f172434f419f8bea2cf209ec48b07ce1ae42668add085a040c27f4109800204242c385a50b5e16642d5813d11be213447288e711d214ac46c88db11aa20244e988b3053e122c241849511c60a8c47788d30d961bdc2f9819e85470f7446e87370ca22d2c33f84e10c3a183c5a8429f853e2c0c477429f8a562bcc19888e1163a0bf42ab413d821216ac2cc85af0b4a161c14f885b12f224fc4bd897d0a56274c46088fb027a30ac4bb429f821216ac2cc85af0b4a161c0008899000204242c385af0b3216ac30686d10eca0a7c15186910efa1bdc37c839309061eda3bec6d113f223d448186f70bce) (ReplayFast.packedGroup 6 0x1cc26a9c3230ab1354646686250c262d326a7c61d0c1e2d326a6c6e709d21c9a094c4e90251352e00e88169a93005400e801f0fd9351e34584029a8b1b9468c40bf8cfe02fc340462d9602186c3168333069633a26a1c6e71a3135060f285809a7f243c68c4d3d898a1cb2589c2751625271634789c49a77170c1344d398dba1cd43934d378cae14c42c24d358c2a1562699cd330d661ad44c44d33931a1aec4d54d318dca243a697c41b069a107a696c4bb1a3d34ae1c683429a530b5414a437b88020de41bd4d278bce150a692cd190aad348e1fd86ac804300740104d11896a3442690c015003a007c3fb4d1f803a005400f882c9a3b0ef43424d1b8b5e16944a24d1986460c7c1c18d17803a007c17a4d15803a007c00a87f49a2712ec688c62714490eee18c852b0b6618b4527898b17420fcc25583ba9a1f14bc3564d09863e18ac2ad4c6f8ca231ba682c3dd19d131e663c897a9a031cd439b89b299fb19442d88b010cfe0c9c1de834699d319442da867e992f02ec1414c7992ea25f41988b0098d31ba435647db803e1f6a624c31b0841143648286110a192c6e2d785ab12912c5e399855e955318841e9867e94231cbc395872909da27f632a809a93e725dc25c887e938f0584087497389d227324b7c6bb12e925ae328857c92bf12ec5d1495b8332043a4a9c10f01da27ca488cb1b0ca20a342bf48f98fb2137246ec50308ae13722f1c5e3038522fe3458aec913f0fcc1dd408f811e33a200ac08f00290076047801c803f023c00f481d811e2842397c08f0e5d09fe047827e8137023c04d47d7811e271a3d6c52b0c3e293a1b0c05d062e0f541b046ef895612ec5a643bb889226f2094c3f902510ee634685f90b422e5a1dbc4710d590ed618c8420875713fc1c4850086f7260444684bd095a2d921bcc4bf095612ec43e437183322b3a142c00d0f59085e19e8564811f023c44f4099865210a204bc5fb0df9023e47c837911ba254c378837b06e20a5c377808f076e198c04c828504ea1a9c67e809712d60ed41dc83bb0dee179c2fa85fd12be22fc17082e90df215542ac82bd02f611ec39687410a2231a42de8aa903ca1f5c10b803304610dc61db827511ba254c67e86f10cc6244440e83ab076a0ee41b88cbb12e61cec37b85fb0bd60b841748c190df20b1c0bd847b0a2a256c23f8c4891bb0edc47c827512a633f41dc83bb0dee17f445f82e1057a0aa446e82c313fa25ca4b3c2fd0a9521662fd849b0df9025e4a9801b012e2374368837b0132085c00883b70cc6023c1b8828510b20acc03b86f70bce08c242cc8dd12a61bc442c82ba812f025c1db895301320dec15488bf184e084447c85fd0dee1b2468082a690b3254c3688967076d025e1db895306f2025c42c88dd025e1b444b3c6f70bfa0acc45f485990b20edc1bc837b06e20aa415588f9184e279443e49638bfa1bda4a9c8f912de258c15e895312e60dec1bc8371058634124b1cc13076d255e63c81e092a70ee41dd86dd13f924f60bd80008cfb03b421843b787760ed433e896712c61a0c1db895b10b2096c5de88f8876f216464b896f07760ed433e896712c619fc341825b12d6244440e83ab162e1cdc47c89730d9624f445f8d0916060ba40c5819503060b840d58c65058a181c4fd875109061f3c3f883b6927b19f44b383b50776258c341867f0e6e25cc47c825b06f20dec1b882e105860aa45a843b789ea254c24e83b7089a0db422c845712ae24f438784290652191a686cc550ebd34261da83b916060ba423d817b0a21325e4b1867d12ce0ed41dd86830cfe1ccc64b4cb383b607ca64bc97311f2096c1bc8099011e0dec1b88b7f16a20ac4141496391f2258c4b78cb3076a19f41dd89670e721a1412d837906f60dc464b897316fe34161568b509967258c65982b512dd325e3608c96996723e44ad8d09117e0ba4133889e876f0edc1dc84471a09258e4b58cb311f2259c4ad8b1712c6227a58bc6b1162e1cdc4b9496392b6259c6868973183233f437b86f90726244440e83ab06f20dec1b88d0f04ce09cc45f8d11058e1d443ec82b310fa31344fd85c312c6136438749638b0e17142e185ef12be16dc2d8893d167a258a688c6f90726244440e83ab0e261c4448e85c3164d343e1bc837b06e20b841618b5110b22794155887c9a1b19f44b383b507720eec39b86850e5a342e12d8d01857a0b82659c8f907720eec6598973113e29dc68088dc9a13066442c4d0186f20dec1b88aef10fa0acc45f8c2b10b133fe0cd875099f30c0c5854cb389ea23e4378867d12ce0ed41dd87090e7a1a1412d83790132023c1bd837105062aec159887c95530edc1dd86a70d42161233ec96706f2179c44f8aa90cfa32cc30f8ba1117e25bc47c82671a0132ce554889f12be23e465988bf039a33e2659c9670bce0de46594b17876e0ee41dd86af0d621acc35a897312c6255c3968cff162e1a9c149858499f325ac4af85870bce0edc1dd826714f6258c0f78b9703aa146c67c4d078606152a554c96b113e34242f3896706f22aa4659c6191a0e3342554c8f912be16942f388bf039a099c53d8963155232ca684c5e706f22e844b78d078dee33f61bc837b07720dc41dd86d10d9633f45a84d058d8e2772681c26d13f534061dc83bb05c206ac15e872d12e5325e36e8733192d)))) (q (q (q (ReplayFast.packedGroup 6 0x316602180ff0135314e13c8c21831e0ba25dac18b01c6042a55ec6cb0e2204dc27a8abd05c208e448e4abd9606120c24a86cb15f21c4417082e309ae08e468180ab04f51ec6174819518811a7636587111b921bda0e9c6d30daa1a5434e4123824622bc4d9827503a60b8416188ed175e336a0e9c8690247048c36581d3115624ac18e8889160630640d58495090630843d8871081f703ec38941d383a60c744368c9503af0acc448405b80b6043a0e9c1d304ea075c55e82e0974b101c62a4b47974a043a55ec2c7058a1b2c5268c95080207f4581892117e605ec23d848302121e0615482ce83af09d417082c3192a2d1a0e9c8490d96048c09b827503ae219c2d58bdd05c214e427a82c7058a1b2c5268c9513b209d41748b031242120c2c481f303ea101c0f087850f021f0c00281d28b1300e46ba41d78d961bdc2fa8860824704dc27a81d70b12048c457883f126625b44d9859504ea18ec339866d07162af434986d30daa159c3e181db1b0a0ba255ec63b0b2a09d4336867307162dec5dd8ca3058e2af42038bf3175e34345c441238a721b2c09188ab106e2594495831d11121bdc5da85c30e22308615582c311d12ed636586f717e62c0c1c9848318822d4c2b041238d96048c5bd8c95058636e2091c63b0d96165413a812317ba2dec16282c71b86293433685eb17e6314c5814b47919a0aa4475458990d22194424863b0d9604dc27a859504ea048c5ee8b7b1946276433982c71b3a0ba20ebcc59184215742c4813709ea22bc41f893312da26944d982750c762f845a38bb50ce619b40ed81d90716375c36a87b30f86075c3a48d8501de331a6ebc38b16f62eec1638cc70a82075c1f48457081130863658dd7115620dc4b2892b1342328c36586f716062fcc6428601090630826ebc6cb193e229c37b8c13160607f42f585fb058a0b1c24181950005316643488650aba162431d884904ea31644304dd58baa14da6c2c1831b09374e25c893c9ba31d2c21647db803a00543ed4dcf80ae30a26e6c4a710f9372e0ad8b2496e3060c5b84bcb880e2f2a6e4c66505c1371e17682f30a8535ee02b81f2998f165413a8cc703ea076c55ec05100ae2af2091c039007a07ca07dcc1905c6056c6bd40d981f6048c06c43c187822c9a587c26f161d371635185e49b870bbc17985649b830f9c04c4dbf839a17e464c4dab91260aac4364d8f8a3a163c5cb446588ca0fac0904aa7954e23b415a88b2954f0ab46c74931909a0aa44254137826e229409b8aa712622d4c4624d85832a1d7a498c2b5056624c2650c17b02112a9e09b82c311c60ab415589319b56266a09bc13713a232c44348ca1026f32c409b82c3126221344768893154e038c15b8870926332c449882ad115d24c609b8cb112620ab455380e319b70aac4464aa7833204440f682e892630ab4434411d900224c4143811c8a7700ec66d43fb81ca14ea101c3fb01fa10fa09bc1371b0a2a9c1018c2b196222ba6dec0570b5e07d26dcc8910552224a101cdb9091a06645f882029b7332c46dc4dbb8bde1bd26dcc2c3111a23b415788ce9b0b04dc4e88aa697cb0e2c2814adb9b0a1a12553ccb110d104de09b8db3056e0ab44418ba711c5275e55f88a48d3b2f9456d41379b660adc1568137091a066434e8c1b05860ba413388928d3b06645f8820305c504de0cc813710e1080e0cc8503040602bc1744203833213fc26685030b9e2d8c3e382c5058e0b0c5ce80870ebe1db43c780f9154e043c1748c5513ae09ec6dc81eb06ce0e1c10184090d3a1a640de49d7833207f44eb4db98ea21f0413d8057079d36de13a88ac9853099c52449d7858e066461484ff0a062d8c55884cd07962e743b680f9021e042c01289d69b6b094c3304db39b662122650c2b719420b8a3d8c5c30f6136ce6d78db1856a0b84133884a9b5f0b0c156884c9b5b09042b34d0398ca340a6d5c31d11051ebe3d2830c8f271ab423d87ae84f71e4c13d4da98a5a15526cfc38d1b3d34d6139826117192e062968d3495c70fd45c0459f8b3e17e41e28ae2959b162c5664d6189a235826d3c3b307621c526d2ca1312052f6e49986cb17b5365631d8d949b47184409d4d99839e3662696c4ab1a5928be2d9852b145d33fe0c38cfe806700cc1924285850a0cb26d0cb111356166c4a54d9f8726152a6cec0ad1649366e5a98b0c9b0f02ac6c34d998616151a6cbc303142536562b386931775364e1f2842892bf12ac4af4d9182c210b26c7c2a9119d363613388b29b1714742c7877c9b130c642db83589b0f02bc2804d85877a140a6c1c7e70c9106be0d785689b031d1c6bfc78503b935f6194834490730be441c4cc9849e33226bdc2e105c609cc5924d7998d607d26bbc4cd085135d60528b249ae70ca443c4d7184ce2aea6b7c03b007e10c26b6c3290f6135ae30d85b70aa932de6268c65157e1ee40bf818f0ea1305e34f829d0542147c15f8c17040106460c88cb69ad305fc0c7874e9acf0b1c56e4b79875e2de26b2c03b007e2c244134d63895612ec2088d5b0d5a0e0c00a801f003a0bea6b0c18709fd357e30d8ab49abb33843d8870e85a71b140f382d30529356e36f8bcc9a8314cc6a04d4b802a007c6a5432f865e0d126acc6e50dce007a4abc03d12ad18b6399862c9aaf185c2ac44438dca110a6aac6e709d2) (ReplayFast.packedGroup 6 0x26ac3eb8b4d01360f5c25b80730a32113c4568d8b1346187418a83a8823b233427a842312c6077a015c02b12d200ac15e811d0a52256208ec0ab12e20ebc1d8808112aa1ba41b5836906c60214041807f07660eb4520873712ca1e0413785fd0ce1020635a8c2c805702040c58e030456020416e819503060a5c055802b0d4e1b2437486eb0dda210c6618a7d0482204437b85fd0c0626d44d384c3129e01a62d78d7a805708ac04082dd033206540c1818b052e02ac034842307ce1ad46b285c918ca074c53e8233047a0aac44788750f861ee43e8875b09b600ac5b08c2d0bce17f430180ed02060c9c44488851a52103458082fd03d207042ac406981020b740cc81950306062c14b82bd01560aac08e88750ffa17f453e823d0b9231940e9806885a3246c41389fa845702040c58df280d31ee43ad802b8456089c015806884372bf439440818f36020210bc07d05a1020604082e883a712540e941df99ce29044c640818f62099c04088ac83a7181c37e40818eae0ba43d880ab04de09b413382970b92319449a86f90dfa1a2c34986070c06088410d8799161602040b082ed021e042c5b1836f0f6600940e987890fde1e9418781df0c920d0410b4935902231942e48297057a12543cc816102ca2d84245811c90231ba4458411d852e0aac706888f11120474441479985a229f440887988f63380c3cdc9d90d2a327209bc2d1026e1e6a3abc23705d10a762e48c8513f6125411cc6010df9074e2e48a51037a272a09bc5c90df21bf458587c70d9a0e3c3a6411d8e6e290204bc495012d033644788831112221c6378880815704746f886b10eae0b8c0c1818b05c202ac066893d024204dc27a883f11da24cc36b87110e2608e40e98b711b0a037407287490ee60a1c5af829c823b37c4358875705c6060c0c5817b05c202ac066893d024210043658b0303561c4423d8483092a08e42e181090a4e0374072811d11251d5e0668df10d6224f409082c3101223544768b03090612543ab82c718ca340c3d84757819a0b0c3ab88b28eb305ec08488928eaf0334161893d11da0c7461740cd819a0b8c0c5893d19b637c435880cd05c6060c0c582e101561b2c58181ab0e22120c24a82390b8624d2090cbdd0d9625b2066c1210eae065416282c7052e03343ac8b0318ca120c24a893585562cd23acc297019a24f466d4757858a0b1c49e82e917e22afc13688af113a225c581893503551196179854682430a5c70180cd927a0c74457818b01c60b8c1638bf1127a0c744b682c505d2044405387630eea04845da8abf07f60332090c49717ea11940a240cd8eba1d5c3b187750eb201ac2428143019a04820e9cda7178e1ac40e98b890e2524f609b8401055a0ad43788c5b127a21b444984b90586299c000493d8de224f41618bb105c6374c437493d8de221c445984b9127a2afa62dc18b174e0ba46c6889295472a8c179854718b6150a408c8110f8503ee07d8daf1b6336c44244ddf8dc2129c6ef4daf9b5e03ee42b88510ff2384c27a88691c1603ec1618e1b1099048e091885a8d3b37c4358869c9547120c55141239b66048a70ec2b5109a212c708cbb110912af62c682211b2d048e705886910ae21443fc8e111c2613d407dc6cb1be21ac409180fb1579386e7058e198556211a70bc017001e205a708cdaf1c21385623d8b029c2704dc42d4e1190c2216c161884d1c22212c70582af108d384650d88689c1f16944244e0d91c20aac4404e0b863a21a21e7c50107560f3a704c47b13d12b561958ad49c0f18ec5874e0584de22aa39fc6010e7d075e0eb886c9c070aac154886e9c030b0c54b4d3b83562c0c1c984571a7537d623f8dfa9be337d44758df1115937fe0d58b0318ca0e4c3da4dfd856623326fdc6070be61ee26facdf5115937e65de89989beb0aa446682ab1bea222a6fbc6eb121d37d613389e510cd3006600810c9be30b0c4338b531be137ce155888a9be30b8c466818b0566222a6f7c75d0f760f4233ec67d052937b630e85529bd71bb43564de98b86379e29185649bcb18943444de38c0231026f0c45707da10a203ac3d70c4a01d229fc52d0a7d377e39c855e9bb709cc6104dd98d521bac3768d190831331e22b89fa807f00fc01e85688f171e2c3f8423b8c02150a0aec15d019a14ea0ffc18b175e07fc1744123998e376c11d8122998f37646638ddb1bbb2e9c4494ddb84ea0b841618cc70246376415b8baf10e13766156812296ff005400f82988247198c09186b1115a198c09186b104ea37645bf88ea9bb3198c09186b1136e325415488cc998f331c35888669b970b8c17080ab1b95331e3318cc6823b227408e449f87ce127a681c25f1a0536763638aea9a0f168c68341fb8bda07ea08ec8970239127e347849e83a71b2c0e94d95875a36725cfc6b71b290bce1798b9e94231b0450841fb8db207ea6e0c2c31835355635d8dc096f300fc5bc4ad38d762b4a682c7371a0931a63608c688f5b16c43d64a9b8a5e2a6a101c6c7040534b62588d2c9a231cd46884d4d8d7e35526a0c6bf1a9934a63608d2888871af42214d378d7a34da66ac6c51a8133463118cd08747186c66a4033874600ca6ebc8670b562122663ccc71b93304c4244db9807200f440082751aeb16ac0f94d0d8cda19cc1c583cc998f0b0c42682ad0245)) (q (ReplayFast.packedGroup 6 0x423d82b50e061cac26284ff114a2afc462439d803a2dfa175c5a105a307340f7429d81da2ed2124c1c503b22ab203ac11d052e0014200898f04921b9c3728b6500ea22bc14e81fc80eb001414b86e70dca2d942008075053b05ec0c581990002223425b899a80eb001445782bd08020ba413388cf053a26cc37386e516ca138c1ce8d010e5a223432880e319de01d2124c11d032e0a5c15f82c10492066427a8005080222bc1748267119e0a7615981a709820002124c2bd000a263c35f899b09c61cc43198a411a0224cc4b6883f080208ac0bd819505ba36143ae87bb115e00042d5847b16c6343429d8057174a2a420cbc005136d047608e800500e60af40cb88ed11c2290c47181990ce1065e08e8197055a0922140c1fd11490926002899b046706641154197800a01cc15e819714821cd4155888d031608ae0fe88ae832f0ab44c7411d857a001408e819713660ab447441978d82001415e819700e6238c47687330e56131415b89f110e1065e002819701c60ab466d4197800a065c15680ab000a22bc4b6883f0332303c611875714f9065e156899a823b01cc6808a41131e0ab447040738dba1ba4476405b87b60a046f2403787621ec2015c16102ca2d82010c95505a10016055802b00e60014364802b023a008402d86f10042198c01b8741000a1b94364802b057a02ac40488db1976238c0cc848b1562236437a8c5d032e179c2fa84c502ca23943968a7d175a08cc32e40378042047400286c9005600dc02dc2bf0582100437c847b00b6042409bc17b03f9016e6dc889d112e08aa01bc0050dca1b2401589d911ae00ac08e8401006e08dc3ac40378056235446d8809004208ac0ac86708043008401b82bf0582016a01bc0210056236c09b4021823a00140158401006e23a441b82c1049204cc0108385096e199c1748ca11155008637286e7002a356401042498a7a222201bc005057a02ac598811d0dca1b9c36486a7005619a415f82c1049200545e08d59003a0bd401b879f05d62fcc37b829d0bce15646a442498cd21d4c39b80ab16621b243538401070a0f5c12486a117e614f42e486f90dee2cd443a87fd10f608f423d85e7190a21bc442842b0986113c287442b8e6e139c390842a8d4314f4436424987ae1cdc0558b310d921a843538401096e09e4262872104920a540768b61114604240bd86f70bce1a1412d82e8849312dc1eb81df0566130c3c081090fae09244ed86848f03224450c88a68ea71cdc0558b310dca1b9c36484e30e5a1954328807518b21e6c04e83e10f0221f461a87528f031cdc271872d0ca201d4076879b0c66108c3648385073a1ff443d886d110e1acc2cc86f70b921be459a847b0b8a14543b3817b19ad19a637286c90802276443888d70566224c459810902f62afa215c27f0d090e7639b84e30e5a09e4328804300e909e61eb84b70ea5077e25b83d7089e14643eb824903ce0e74342861d0b7504760ef80050d9204720efc2bd0056001447582bf0582077c21586c904f222b2215c4f501562cc447586e50dce1a845a6898d1362339c1eb853d111612dc3a984c50cd20a5407683e714ae10ac699832714c519a636485c90cd21bda3a9c72d0a2a19543eb46698bce1b9c3728b4d07ae25a441d892f09ce1c84342827f0492233404d8dfb013a1d420efc02b11d6001445682bd03be1b2413cc6f7175e222c2fe8dfc83bf138c27a80ab16621b943738b4d1362339c39686510caa01d462c81df0fae12dc4e7407589c61a843548a3f19c9001601580ab000a01ce47782bf058202ac47786d1126e25c442185c90df2125411e88d111de14f45df400580e600ac15e8781057e0b04002805b8da214f42e486f9091612544ac891f105608f45864005800a06540c5817b00ea1b4402d85c90dee248404b85fd0cd1016e20086f908f60424455400585d201d4368800500b6359429e85c90df21bdc24a866704f209bc2f58669966a0acc16746678b9225943cc405b8d6a262c004c1fd1145001603a86d10a7a1be437b849517e200144b281fd11390016211881104f208ac0fe86670cd21d74177800500120bb43a9853b0686016a408c5c90f3324ac6818bb280eb1b4436080ab1662100439b834114821cac3948c93098a19443278d331aca14f437c86f708f612542f387b10f320ba40bd810910da17244518b610102040c1778a0d047a0bf4448807517811ec61d78c2d12a91e661f085c9013a10043cc81a3016621d4440888710fa0a746aa83a9110a0c5443c4799813a198c084827b112e340a3c0c02b11b61e0409bc8e303322ef411b813702ca317209bc48b015604da3c0c2bd00e600ac3c0879900fa0914120823709ea1b043d888e911aa236c63885c91242025c33987c30f7a0f346bd88928f63100439b87290c9e279446b87598eb20ba23c0c07300560af40ac816102ca2d844708a410e6e1e023ccc02b11b6202436082bd01562cc453e809d032a0d043c0c67111d11bae360872b098a139c5b0809b01da334a338c1fd11250d0639b872b0e52139c4fe423d98ca340c5f389fa84571724490809713f609945f34073815626e401582bd11d601cc0efc53d111501ce47586d100e60476201899880e723ac15986c10da202ac20088cd023a258c27a883d19ce26c439587291926194432a864f09ce) (ReplayFast.packedGroup 6 0x125623784f288c724941a043db8bea1bf21cec0e3191d0e56360809b0e5e196c39443418d821cbc1a04009801200de0c58036845b184448c4037800a0b8a004c005006e00245c882e2820b27444524009856e0022066cba10c8618444d0403780120adc4458009056e001401b8889182621b201bc6c10156002439a82b7158a00dc43c83dd045a220435a886d072a2214066864f0c2206d43428d050e0e131412d87df110e11ec0828d8e819b0e7439a8a250fbe0734066439587ba0e542db8a6c819b179c3108a7b10fa221c27086511a7100de36080ab056e033443685af00ae00dc61487de806f198c39a8a23110a33f41ca8887006e06d2066c6630e6a13d45628881019a138c0da8395110a16342f3839d0e0d08b639a84e3045a06d41cec4b51b990e566888ddf10f909e62d18303190628b420741bd95be159c2e681bc845b1cdc59c404786a61a2201bc4c51aa900260028009111a0acc4678b53115e002600284010cce00dc43a87fd10f60b8c170817b0306002470188710da21be423d810910d900de3338005055600dc0238bf305c60b840bd818304c20f6a023c0050566011c5a988c2808f001460982b305560e743608463161a22cc5d9873709c6011c5ff8c0b0ea61caa01bc2b30556199c002822d08461ad46b282e305c2060c13c86d10df212540eb8423006e06540c185c91aca319412f8d030a4e0bbc0818b0884f3235446d8009116508b611681d7000a2a5c455422d873a229439b8279045a138c451427991461cdc3608c931006138c5208279072919c602b8a488cd318742db867e8ccf222c15988cd115a118e0028b5287b71ad42e484231aca1004084847b163a1be437e87c7071e1b3436888db13f50e7600289d0872b1b945e0409f94ce0422023c6c1072a005c021800f0032011c64484450d52299c04f439585ae1b0439787d7139e11ec254809f060b1b2437c422d90060b5c360872f0fae273c254809f0dca2c520aecc350211027e393864f03be12dc116400983a617246814005801202ac00289bb158a05740c582b511a22b3c04f847b091a2d04383818b0156001400483051375027e633809e853b11ec55c415d801202ac14e888e813f00240558005137625c40ae8199072a223c24682ad11de0afc04f4395801202ac14ec005056e26ea0aec15d001202ac00289bb16822b1c5d788b082bb02ac004829d133a00144dd819902ba0c1645881fd136a188c560409f81c6027c088429d801202ac4dc8009015600144dd82b7111e038c0c5899102ba1c1415a88d1053a22c40fe89b50c3618444d38cc30b4a073426f8aa5166e2b6214ec621159e26d20aec009015600144dd82b7111e038c56282ad11de062c15f870708f6044400480ab12e2027e071818b176a05140a4809f02b9095651586271461065e310887c823b1174150407381c6123455c402b8a6e1ab2004c00900e600aa03ac6c10e56065c14a407387ce0af403a82b7023a01cc5c881fd05022e2c436407381562cc43608ac50846100439a8c930e561bac262808d056a2d84076829500e6075422181ff03be1f7c4368d1104de0bac442411d8d8202ac5628423057a100408e82550e561ca4262829d1442195403980ed16c101ce0398294853b265c4f8888884ab0f9c3998af51716222208ec2bd01562cc43608ac508021cd439584c516c21b0439a82bd19261ca415a872b055a139c211803b01da0584078829504ae026c04e811d03d2288444488cb1156062c13382bd1256259444488e9119622ac15f875f04aa28cc3a342558e6a1ca412b81d5192606b40e281e903de110c59f8d1103bd08ce0838103180106ee2628ce280eb06ec6db80750e6a37e203ac1bb057a108c6db82b711162ef44cc829d1b6e1b0414a88ad01562b1412a81d50e52100464982b5119a08cc5a684430bb601d40f442339a220bac4d141df87060e720ddc0ab158a108c15e8401037603b44d880ab0d822b141f384230e6628843958d33098a10b20ddc6c1052a26c43998a210e56065e12a807383d2006c0e086ad08de0ffa015c00907ce001415e81970d6a1b04039802b03be2ed45b08233060a0014446893312da20fc1ca800501560afc0dd4305832a0c120ddc75f0ea22e2462a87d9050e136c36d84630d3e06ec1504395855623b20efc0ed052a22bc0ea827503fa16ac6794073800a0f6c36486e70dca01cc5b281df111a2ed41c282c1057e0014499896d107e22bc071818b0d6a0f9c607875f0f2e1a445198a0d061e20943a541df87b6001415e83950dca1b9c5b286a713661b0435a8841084610046808279098a1c840ef80ed14ad077e4208295115e07540ef82b30986233c4d28267039a16940f743db800a26cc35a884107ce0af42008667111a0f6c5c5899a87b71b0421183411a02023439587291926131432883db0859199e00282bd0cce0e564cd819905d200141ca88ae8ccf26cc3608841084610041a08d01011a1cac3948c93098a19445b083db81da0a540f4811d838201d600d8cac80130af403a811d07b6262c15b8881031600221edc0ab0d822b14399872b0e52131432782b711020f6c4f8898487b71ccc6498d210c4212d4512411d80ea0f6c08e442b87d2102a1edc2bd01562b1452183db056e2e421edc2bd01562b1452186bf052e001420082b7034e))) (q (q (ReplayFast.packedGroup 6 0x1b042a885bd0c9e2cbc3988729037e1cdc63d8294826315640988556859f0c64570893484671b04182814d07ea0fcc3548d1903be15642ab861d02622b843a087290e562e5404a84ee838314bc3608a7103ca0ccc0e18d370b0a094c109414d883e34c46a186ac82632bc42de87370cee1ca2060c02b006e14bc00c82b305560c1436082bd05ae0a340e182130dca243c2ec83f3149606c42c382fd0632104c1998d370b7a030409888c31096224408288ba829722bc434898f020a2532098c131112a212417189d102f6118c452413196a6213c47e88f5020b015c6be40c19192240c5a988a8806f00ac15987090066005c00788031662203c3ee82bd16a500ce18286c10066107c20d8d3106320c8c17a8d19024e280c3cc80fd09c21142019c2ab060a1b0435586a907e60fdc1fa8299064610840828ae1006e00cc397806d0181041619185570d82114449a835703be2adc01a40378d560c8c2ab830508420fd435482ab0d822b8401980c100da2adc1a08015006e16f2060c151006a068c02040378cae110c285873080671d640a6808b008200d2015c2ab056600ac37584f50266100401988c3109622d44678805116e22f4463889111661ad42d286d111b61bdc2f786010f6a2ffc6058bf307da115c22e8825085a305c3a5869b039e151c17e830715c222ea019c02b0dd61b040198037134a22bc43485a511e6099c6de894d15c20bf42a58a130bce17e44d68d05136500de01b88e5112601e62d2805f839a00e63018a80806f1bac27a86c10e121b4401b87811a36099c1748bff05c21bdc15e82c10c0621844178923130e065411986b509b500de1828781157e1bdc0bd8b070e6e2812019c90911a6240444a884f0c061b442d281cd0066259c5704033839a169430188f500ae363c53c8903120a194419981f10efa075428d858480570c14360802b07e6107c20d844900660aac02f801305660c941ba87f5018200e43fa80c1020a0af4133803705d207540bd82951526054202fc02b07e60aac182841f08361124019805f06420acc3fa80790183233c448892513fa0b3a03cc0790073229c01c889280f31fd408282bd0d82099c01b82e903aa05ec14a815101fe10cc54981310e560e046a681130e82194429b405f80560fcc1558305083e106c22480330d821c24192805f07320acc0e082bd051e0414407880700f21cbc501814b04b60302082c35516a6041442443559096274446241c187e6107c20d8449064a0e641d080d900be00cc598883901fa280c14a814b03aa00dc12d80c10136095c0f385bb0fea1a0c675814f109622440cc87d6829f099c7024037806e01e645a8901112a213c47a81cd1b7900de01b89ce80731f8445740379a3607bc01b81cd138d00de4258bbd118900ae182887b083e106c228831b062600dc155802a806f1b0406c8d590d5a00dc29a81de80571b0443d8305083e106c2288313056604cc015801b1ab2040435681c1052a1fd415e89cf05c20b8c6cd82670332212a015c6c110f60c1420f841b08a20c6c1898353056600e434c868f06aa0d44697833905fa04cc0a787f5139e24f4506891902a200ac50180790aba06a40768291013a1ec42bf84c50ca210c42a48a1f05ba05645bc8bff048222cc47282eb11d1287e6cd8c130332219248cc6c1029a04c409386ad09de077c48c85db0182342c3984a0d905a205c61587dc82631b9c372801d0261246636084ef0262077c00b85db0e5e1cc243dc6c107ca0aac15980398fea21ec4e78925007224644fecc8518ca231a4e7c893115e1b443c04039927a0b3c01c89c790c230ac4c942cf9096231446788b318162fcc247847f17fe0b3a01cc5a504ce2afc0e681f505c202946cf81ef00720af40ac81d504820a54076842f0d4210b41d78cc6927b26144618c2b10b921ee34586b5130e263c50c88c2860b1b0423d84bf096612b425e82ab05660c1435586a907e610540ef887b126b1b042ac860f0ba61d046554305897a12b423d86c1026624d469881df060a0dea49ac4bf096611ec15582b310f721ec492c8db1233266c46788af185621a2479c1cd115d236e37c86d11166239446bc6030df921ee4848a1711a520ee5a988489023066455847f5921222d446989010fc3180c4e440d98122036417a44719b4a24020d4c6e51799053e0bd86c1056e0acc0a5814f0836107c22882fd1a5e0c6c1a983130056287c3d8816d09de11c40d486ad0112146c17a8a03052215fc32885491092224444a88a506e222aa2a4c7d70fc2152448481fd13651f864808acf13411f5e46581fd1169152658381cd0a911ec620f87990f620e0c17a402b883e106c228831306361b043eb80d900561e643d847d78fea1fb441087e11b161f723d8c6c11406007414786e50d5a176c39847998dce11e2015c4ef08e20e04015475987ee0fd409847578d6a0ca42cb85688ea705644e346eb87e6111c4fa46db8766337432444db89b60ebc1d884308d430bbc178842e89b71d8c3a887d509b61be437b8dfb07da115c21644db8d2a1b3c26d842c84371b04374821b11e51a461fa81de8ccf185c6d4464381da131421846199a3237b22e6cad7186513ae3d986cf189504961c487b481571b7458b403789d60492004c61916ce18444654005801202ac00288b1006e223c5a982b311a1) (ReplayFast.packedGroup 6 0x157429b43378a6208f219ac52b047904f62ae8336820b157433040938aba16e2048c55d066902262d8823c808b15742de40438c1e19fa015c483085500662968d56802f29ec0188542801f041401586c1108a006400b800f100e0b0c70b8803155e2d4c3f982b30fb900ae00c800f002e00ac40380450086385c15b82950fe60af4557402b901e041414b8093012202240228019001e010c00b8e17000a281c41e8295057a0b6c0158aaf0fe5041604980910112202c082813c81f7001407d413d8086011400c8017001e0a5440382bd027a0aac3f9413d80322abc70b410581220224049880b027a1b1c414883d0ff61b1411e86a5012602440448019001e005c4038005140e200c2cc83ab096627d4226841f10360bf408243ab8032003c00b87f303162afc15487dc827b1fec36388290086011404880890126202c69488450032003c00b882d07562054420813d0112024c0488a070d8e20a43528019001e005c403841b0332382240ac0910112024c156880a87571b1c4148019001e005c4168043008a02440448093101634a442286c5047a1abc2288339055a006400b800f100e06642668815103e21043658caf177627a428083ab0c8211fc5cd8d8717791e2e3c5864a91931b444b140a5814a0d1a454c5f5190d06062468180910f0af460d4863824a2afa41ac733144920ce2db8a4e8deb1b3c23f86f48feb09ac08c47c98312337a3ccc6bf0e5106060c084fe847b240c3fa823d120600cc44388330f921e644d647c9906608f40198887106a265448184b10e6a1b7438382ad056a232445487c90c22218a3e4c7c91a2922a631088639352214c43147c98dba1cd436084e119260fd43e44833920608f401988870d8220d44ca88a910661aac35483f510c6062c5d78abf05c626a446482bd0e6e187c39485590c9e3462419c8a91bb61b044b089271a6220cc226844710c6251c4c4818b175e28cc02b82e905c626a4087825b04c20af439b80ed0e96324c14a81ad1a3234540f482570736107a419cd31083610742528d188743107c1d08324847b218c48189af047a26b441988f290f7179c4b34833974e246211ec23d12051e663cc88a8847b26bc4b089271066136c47382ab110e062c58182e905c631340d58393046e0b1c11e82a9119120d64818927106a218c43d89ad015e136c44382ab11cd246615688e691e70adc443487b920622a44318199157e0ad44644835920626bc41a89af10f6218a3e4c6ad05b21f2429b801b025521ee002897b0066221c45482b51ae2232241ac903135a218c002897b015e00cc44340af815e306a3fac97b000a218a092c5fd12421bdc37e86750d9e13ec09247d78c1e187400a408f811e06c23d8c6f91bea1bda3ccc86303162afc46487991bb631343d882a911cd1ec64cf8c8512c2249c41986d117fe1bdc30089fb1816218a3ccc2b3110d0a16216842901e20a12196c909065a23ec24586f90da20aac46940e581ca2a92196c32d17bd011e20d841f06a2011a196c909065a1f5c3d889010b4a1e623d8c9090632107c23d84bd095a2e8c29687f516561ec23fac5e70bfa293c2db89048faf0cb43fa884f121213d447a85af00ae0aac46986d10df211ec20d841f08a20bf4211834909f613dc1e38111021e1f5c06288f70a7600cc48586cb19c11f5e3eb87f58d621ec23ebc75315f21ec6019890a8f33086448080370c062a2c62f854a865b0cb447a890907e623f435a83e511e20aac63288d300561b4448586f90dee13346578ce1091e11fc2fe8d6d08510cb648486ab06720cb418c85590bce06ac015890a865b24241f988fd0d6a0f9410c88f711e2240401b85a51b16180c0c2854b15160e3423f87c300561e9c485832d1aed1e0635e81a88e83168c48346eb98ca074c2e487b28d1f124c2a8467d8dca329439442659242313442c89fb04ca3082189c31b0626345a332c6e5106918f659f88a70b3a33d21c1c8951206363c48042f58706007c00a801d05ea0be420c463595c6106c35281de8723181411783910a9518c631e81db0ad5176632885d08b9f166c6bd4589855621ca2a8c5fd0df915263668dba8a171e943df44db858612563658df10d622be438882e10356199469d44638d862baa22ec16d0929104e07d885a86af05642c443558dee1be41c98de90ac10d0637e848f0f650c1631a8de6854b313417082e302fe0992128c2a504a2083a175c6bd12d50b3e1ba83810c6108ce13582ea83831c3c38a82371805052e360867c804b042c087802501d2032c064869e815f06642498b03177a08dc5f88aef1876140c2e78165015e29f2098c0db022103063658ddb189a378c37b4037920222d40e6889480670c1436082b7005622b4483886700661a9c35486e70dca107c0a68b4d13460c4c4a58057185237f2019c2b70056219c41e88ad060a1b04200803705660aac019852f029a0fcc66081c11356030417e83191296368408240c1806e0acc15582b7005620f401986c1060a14bc0a683f303820fd42ac80c102620b3c11940c185ae0a340e185d9042500de15b802b134626dc15582b311d61f84466402b860a1b0401582b3055600dc29780c1029a1aa41f983f5038208cc1678b1102620bf41a085550bce17640e181d506aa052c4d643558dee1a4c36888e111b21d5c47343418d52)) (q (ReplayFast.packedGroup 6 0x8d42b3824505c223fa082c85f020a0534431899b0de223fc511873c829b06cc0ea814d12862294431809110be015c08286c707e6266c378810f01da111414a871f0e7906ce0a68943114a217c02b8423118a25642e782b311fe220c5c88ddb04c20b8c08781110ea6031429d414d933224743bb8992820b22940d98105123a250c02b885e820b229408281d903b62314159888311fe376c42f8b91021e044451982e3018a1d4c494410592ee2614363886312ee26141f988a5036626642cc856b064e041422284c50a9a11244a1885f0d66173c12d88c50502265c30f82570c66159c28d86930ab2105c0a689f484af250c452885f00ae218c4628281132e187c34283bd06920bf42ac8af10a5a0e6c4ca4105914a25dc4c288630a9a11244a1885f00ae06cc4cc85990d66266c2e7825b118a0a044cb861f086604142b386330d0a0ef41a482fd0ab22bc4353847b0e4e2c0c4ce410592ee2614431854d0892250c452885f00ae06cc4cc85990b9e096c1f988c50502265c30f851b0ab20bf41918417069203f41de814d0d5a20b434285dd0aba041412b8b3a8a9b22940d98977133216642b5832710c626141f988c50502265c30f882b1286217c02b85cf04b6275c17e8349077a1a242a686c7083611ac3568d4516d127d6387899c93af0fcc20e482b8b6e27e22b5c1b313321acc4628281132e218c2b5882b128515ae452885f00ae231414089970366187c2b585cf068e18cc12d8d1c92ef26640d98423114a166448e89430652218c4628281132e187c42f845100ae0d1417e88990ab1247643188c50502265c415c5b706322ca20d9c99910c6275c3598943114a264c2c7899b05022564415885f00ae23fc4bb8bf3133a1b2c65181b303562c0c228860108f6108c578891d05fa0b1c6f7834893af264c4cc877790be22944cd886312b2247c41588ff13ea11244c28c850eee238c4eb888317220b8c060897713391dde35988a513362fcc6428959123e20ac3688bff18161bdc3af860112ee1f0c4ce84d30eed27d647f885f12ee26740d9c6b3114a266c3658ca310c6217c28e8959123e20ac0d58c8517e62c0c300847b083610841f283f305fa1a7c4c28a1303662c9c0e78dd092ef229443188c50066220c5c882e904c21cfc15488e28e7f266c4528c85189a376c368869d933e1cfc37b428191fe25dc47182811336218c019899d05861a72140c85f17220a024bbc8a510be2ebc4eb888290c7218c4bb49d7855e231645289d711c6217c47f800512ee23144fa8bb11439275e47f885f118a0aac4eb4a2380662e42510c499190d28562db8a14943f11ec37e450b870e0c3428583cc943b00cc4ce4863943a217a42cc26b0b56001443140318b3a1bdc34985430a8a1bf442c8877006212643d74a1d800a23fa508c2450c91283629782fa940f022419a82ea940b16ec2b7872894030cd4356499b91fe266c50082b51189280642f8a01140a275e5c889d6940b00cc42f800512ed2806452899b133a2ec415688e293eb2e4455f49ef8ade1c9a4e7c4490cad271e696841a935f1b7c19b85bd0bc926b629989ab8b661ab24d4c6c10ba1267e160817f05c526562348d1e93131ca405f872e92f71854512496b81e20432189c5b30529003e0078312872b003c1ca4839801e20e2489c00f14210bee00782fa86ff003c1bf42f9801e0be2410c00f12252076007881c8e5f003c397427f801e09fa030c00f00c1026e007809a807700ec52e47ff89a22f8c27f47f7889210ea1b9c81705331fdc410837305311fde0078373000a1ffc41c896b06fb11ec50b4379889227e214cc7eb001e1b741bc87f70d7e0a621bcc6c112f50dce0078995000a1ffc17c82fb06e60df41bf8989107234b41bc819913d22e9c3fb8b510d8e27ba4c4c00f000a26243ff4995801e208400287ff1606262623d883892f7003c00287ff05f20bec1bf89ef14020a6436e87eb173234b441c496b801e1fac17c82fb06e60df41bf8c6916a1259e135866c829734f40a545d98d6237c22aec55d1b6908f62ec823c88c7118c11e47818f0208f21c1c55d070511c62ae8470835306a411e42eb85d608f203ac55d00e90e561ca823c845b08b411e425584aa08f24b1ca69047925862ae8dd4928f15746d0493d9ac608f249aca2f0479249e6af823c85a70b4c11e49259ab608f21ddc3bb0479110e221823c923333a411e49119a6e08f2316c62d0479240e488823c91e7335411e48e78aba3322422cb2304791eb63d6823c809b013411e4841992208f20aac155047920f62ae8b4a90532d0c11e481f946208f240dcc7504792056639823c901f2ad411e480b944208f2401cc6d04791fee580823c85470a8c11e47f3975a08f23bfc77f04791f7660a823c8d8b301411e46c3975608f235ec55d16211986590823c8cbb29c411e465b950608f232bca1d0479079e0f3823c8af315e411e41e583ca08f2198c3310479194e329823c8ae315c411e46518cb608f2326c657047916f6326823c8ae715cc11e45338a6608f22ddc6bd047916e6361823c8b6b15742dd45b38d8a08f22d8c5b3047916162da823c83d315740f445818aba19722bfc585047915f62bf823c8af715f411e45778b0208f22bac57b047915be328823c8adb15dc11e45378ada08f2298c575047914ae2b7823c8757) (ReplayFast.packedGroup 6 0xc4fd476380062faa2b0c0030ac11d7e00187b48bd3000c2f445278006149a1b7c00306dd1d760018a608e9b000c3a6475180061f0a3a7c0030f711c7e00187508d2f000c3b1455d80061d7a043c003010d1536001875c88ef000c3d9447580061d3a237c00310ed10660018ade882f000c53e43b787ae14621d9c5a911350ec66f8890687370ebc35386270ab20e7c15a8315158a0e6c37182b70de200040bd83b3076222821d9c0fb112a2f2447a884f01c62a7a1d8c8fb10fe216c4f388c0875f1b8436f837287371b8436f86a71a320e6c2ac43ad84d62daa1cdc62706e72e8c1b5c01d003e00541b943698dce244a1b1c46f076d0d6623a84770d590d0642580051169048600187d30fa21ea43e1832b06090186030850e810b0cc422583588007000c20b407f8b720cc440d846b001d000e42b869700fe000c4b8873710bd000e00188c512d101fe4b4808512ba01fc2d2889c81070f7422684df0662206c007835880ff0ec403f812109c6020c4b841218242113442b8363127504864aa83b100fe02144ae81211276218c1d74121824225941d8807f010a25741ee808312e2139c1a085850cc224642dd856f04b609fc2f3889d117a073436143418a3a0d02090c00312da02144ae83b3075a17d43354085824225944b4808512760e6c3c0436391062272090c3b1024224ec04289688243113418c85b714ca048438f84af1412130a090c46908de1062042c89d1106215a041c003024101fe1b5836906c60214041807f0d621ad4452897087630ec449d885f0aba25a439e88e312e223dc38f81b50b761afc2cb854d12a923de1fa84a508350ec61d8885f0aba1cf41ee83190b6e143c53284a50e3d238e00188c58d6204821d8c96912ba0ec4431c58b0a3a1acc1a043b18006217c2ae873d076216141ee89690a1e0414252871f13be206c2de881d12aa1cb435a88c48763217c2ae873d06d60da41b18085010601fc4b483b10d5e1ac435a8971004206d42b78d410e3d0ec649d895d0aba217c001873d06d60da41b18085010601fc1d880210b7228ec252871f036a231239ec3d7095e143a1d8c55d12d2168c1d7c00307620ebc1d6842902420d0c1f2873d12e1157642f83af075a111c226896912aa215c49d83330aba25742d188628abb238c2ae889c91c71ad400187fb118b04844b84863868e015c44e485f92ca217c431473d85fa1cf23c0c5b10f01217e42f895d0b3a25a242fc5870f0224ec2d6889c8f0311344fc473d883212bc25287810e3d05a619887f6817b144c05e850e800725a447b8003118a238c4b28c0702d212c442f873d12e214a635f84e3036905a600188f7118a05a427189710e7a000c46288e3180e259447f852907e6309417e869d1276165c48e469d8d3a145c3088706923b0ebc1d6834282d3000c4718c0712ca23fc46285290a26143c05e83dd012210f40b48417147a069220bc41711ed23fe47b8003118a111c20b485f800612d442f48e38a520e6e2c88862800722744b488f70a521acc47f88e306d60da41b18085010601fc1d883b3075a0d0438784fd0a3a25c423d839b000602ac4b248ff8a5216644b448e38a521a4c3458340918b25a42948955118a153635d83b1075e1532462c5290b322272452c4e3004114a642b889d0a5224ec4b48883875e0eb42b543fd87fa26aa431c8f7150a09d444e45298b6625a447b8883114a254443188c512aa215c35883b1075e14a42588d930835231647b8883114a2544431870906620fcc22089dd02ee2b8c20d84f10961229647b800510ad220e4b8836b06d20d8c042808300fe215c15b82b5166a22f447b818b159e2abc4b282bd1015218e226852910ad217e253871e905b138c39341bd800e06f2018c5f5006120ae01e8d808c330dd430c469d889a271a334c6bb013118c62ca863084370b5410d43d387a619a228bc44d0d3913d625889f288a713d4229445189ea11420d3c4f5034d13c627a84f089df13d427744c189ea1302082c5170209144628881048a2b145408245138a260412287c50f0209146628c81048343068408244df89be0412254c4a90209129e2538104894b12940824447888e0412225c44b02091426284810487b30f6408243e187c204121efc3df02090f761ee81048a0f141c08244e589ca0412273c4e702091386270810489c7138c08243d787ae0412257c4af020912de25b8104896b12d408247378e6e0412259c4b30209068e0d18104897312e408245058a0a0412258c4b102091ce639c81048e6b1cd4082444d889a04123cfc5bd14d51dde30a8a4e8e7f189c3f9473d81f6254238fc01f003a00543cf469d8d521b7c4e345dd8b720cc42bb4417882e215a2b5c5af00ae0d1a2aec3af075a015c2cd83468a9b10a434c8340882f00144a8439b8b320ecc1d682750ce50d061d783b30ac90a0664d897c84af32141a042358e1a13fa0d9cb0308fe123c6b38d02820b23fc4628219161a266c0828993190a22944628c4d1bb60aa447186d117fe1a720a6c3d3123104160828281132e05544624105918a0864586899b189a05344628281132e264c30f821910c604144c2899b133222942cc86b312b2247c15488e30da21be41aa847b065226fc667414d8a3a053411a81b311c508d615488c483671cfc47f414d933222942cc86b303b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22844118917118a0aac43f406980d2216a0a6c4e1132501a60fa8069124e2602034c97f114223ec1b488c11046245c0348983137e0952034c3691182099c0fa8a0703aa0534034893e829b16ec0fa8335029a130c3078a2b027507d61b488c112f225fc0fa807911410a060ea851b0afd07d642d88a103ea23ea125c9550a0507d64bc897f130207d414083691182099c5de825513062b142dd899309c2288c0a68dcf127d07d61b488c110b6228447d8267177a0da446088a111f6099c4bf8979039a28b449f858b0a3a0a041ee824b1306199409e8d8f0bce180c0fa89810d82289428284a713eb12d44fa466587ba112c27186bf0a1e06d423d88d71302129c25a813a8497216c4bc83691182286c50e8980848f092c1238dc50cc907d654c81f4945b25e41b488c111f622846e7885a943b0adc156887f174e237a4f9c4b50e0d1e860e883070a8d0a06140897e8a170754193857e8503142c46f897d12f216741b488c10bf223ec14088a10cda18cc4d4898314362872285c97d12f216741b488c10bf222840e6826b11f629ec70085b313062d4c464866d057a26043198ac50e51045e08a8117127502a62ce85f9039a09ac0fa854b0cea02a4013833f0a150da61b482b513010da647d82b306d105362b78585029a262437386e502750da643f82a911be208c48b836912fa228434bc1fd1826056415f8264826f04dc28a436986d20aa446f86d1147a179c34b856f13e62bb427084e7145e0f841eb813b0e5e110a34bc91709b6260a16dc6530ade0b6a26cc2c115b90da6159887f148225f41b484d9145a0f7226cc369148225f4159887f0552237c3688a3d0bce208c48b88a115de267c5ff8ddb189a1be438f83930e9e170464289790b6e1a2441e8cbd0aaa09fc35382d909ce1caa1b4ca41056621fc4bf86b3147a0aa446f8219127e165c577836911421b4437c839308f631344cf8823122e2ffc6ed86970a9a247c3d987d50f4232142e185c506aa159c194897509b21c3c4c184e30a2a05ec174885b03d628cc6214369947a0aa446f897f0da21acc49f85970df20e4c159887f189a267c5778a4112fa0864411891707ae0f844508bff1bb61a5c3d987d50b8232142e1813b06aa0ca44ba84d90e1e0da44c14a41856621fc15488df147a208c48b85fb133e099415f82a4947f138c21d4a3d856a28f44c049978a8a29ec4cb4a3d8552272446f446b8b720cc42354a3b93ae2aba518c5d915f128be13f8684945b02bc42d4a2b8dce264c50284e1057a2742514c39b0abd288e3108da2943b26045d88a09855a237a4fdc60314f527d60da813a93e71cb4360872f0e4e06d451386e7027527be35f84e30e551c76344871d0d05271e307861d02750ac61c985c30ac109564e588fb082609544bc89c70586237c15888c114360ab44c042b191f6271c16188df139609544bc89ef056226024f7c8fb0586237c411891713ae0abc43f49d7990a03024e3c8fb122e271c47d89cb04aa25e44eb893f00ae30a415a88c093af1ce447d86b107ba16143cf89e313ae1b24370871106e618cc53749e3894e12d41b949d78e0e188c5a988c084ab095448b8927138f12544c042558112198c41182c5058e095449f8057124e260436586f903562fcc1c985e7123e0d2417e881e84ab02241ee89c713020e6c39c825513ad271e1ee89c706720cd441189171606055426188c10276099c40d89ef12e9271e16382c50112208c48b837508aa275c4e38980939723ec41189170b0e16642d585af19e225f449f83350986272c1ee89d71302278c09d84550826125416282c7138f2fcc0d5871f1286271a4f1c5ab12fa23ec2cc8cf10b0e0cd42d7893f0986272c1ee89d71302208c48b881b0b7a183c4ba868304b6278c42d89ef8d62279424a82e9058a0b1c48c819503561e8c5bc83931bc212724f1c5ab12fa16646788587066a16bc49f84c313960f744eb8b031301275e1cd87390abe1e7c253813a9397166467883350b5e24fc2d5897d139635ac4c049cb99e2166447d8823122e26fc4e3c155118126fe3658495058a0b1c623871f0f6111ce23984f0933b26544c1499b8a7e34924ccc3f5094a26f23fbc319113e299425784a51985020e1f985b906621fdc2c28082932f146c4d54995800a242a021c5bd0085264e2dd89ee930b22d41d6889482d316e41f9816892f70c344bbc7a508ed25c657c82e105c6115c0ad82730f6525b639b825b04fe0b8427389e292d328d4231412585d205642fe866d024a091413249658bfa2caa4aec39b1a2612c44bd81de92b31d2423a425781f62282001c00304ad13ae00184ea8367000c0d9485980062162018c00300611ec600187b0824b000c09249578006255a375c0030dd50d5600183548383000c0e0435780060d5a4aac003173509960018264854b000c15240c1800603020dec003037925460018aa29287000c6fd493b8006272a494c0031bfd247e0018dee88cb000c232491d8006310248cc0031b09244e0018b7091ff000c6e548e38006340a13dc00304f514ee001853a918b000c65b48bd8006300a179c00305e522960018cfe913b000c60b4883800635a243bc0031649127e001849e90c7000c65a485f800630f242bc00318611f0e0018a288e97000c3a5476780061d9a3dcc00316f91ed60018b9c8f67) (ReplayFast.packedGroup 6 0xba454f810f09360ac406d891f038214ec213856a87572abc1a0c2ab10dd07fe01888bb109622d4004834111822014468803310de062c15d829711220ba4557823700ae09cc3a9841683770ca45e94009916a002436e86e311a222cc161884b155e1f7a004c341118207fc1fa884b112222d43ef818b055a07f445988cb001206ec3a2883511a107fe4258341118222d40188a3b1176233436086ad0a3607fc1d58925140224f4463841f0b460bf422887351a4e0da21d5c84b03fe00cc437818b0742114420d8ae308f612ec27f8b57098a176a1d0c6c10d5a12c439a8369074225842a7841e8743004c29783a083ff1b0445d81ff0122212c1d58447147d0eae211803310de062c4488aa100ae376c55d82e301b6043c3a982610a7507fe36086ad0a3600cc43788cd124a280449e88c71096107c2d182fd0a86179c41a81ff11950d4e20d8a51084100c645a8341118200c4448884b0fbe062c4618639089a2a8c15688b31b8207f446888cb06a60fd4208800910690d4e36e8733112218e4226867d106a02ac30886ad083e34bc1d58353120519f63ef84bb09562d5c156870311662abc6e082bd11a21b0433e46398fbe062c31c841b08f612c425d84ab16ae13fc26289590bb71b7c36086ad0bb61c0c39346398fbe1a9435483f707ea0be418d8421055a12c425d870303fa22cc00a88cb1b822344171864f0c71230e45a83411182212c01887df0316224446183f3089207f446582ad1166106c57181ba8bbb079429985850bb9230e0d688b5109600c43ef8891156a230c4acc97111a1230e45a8341118200c444888c310961f7c36e818b116e201415681fd1166232c3998ac115760984139874b0216302c06d8958958312c42268369141e00224b8cba712e12ad60c58a32954722d4018884b0d8228ee46887458e8a25c615688b28e8b2e9c3a241bb831611ec25884bb0e06306c5ab8ba709fe0af40dd88d08093233446788d10d961ac445a88b7100a22cc16184db17fe302c5f981ab16061c44389855d08ae0e4c32087508063224445a88cd119e0d0446088b7100a00c44378e03006622cc46886d705861ac426d86f70e22328c5818641072625c2018c891119e22d41a088c1109604cc05782bb089a012446183f30d8e00c44cc889f1bee12bc5ab40318672231c466818b015e22dc402803105c6232c15e8a3b11a2024e374873713dd012614b88cd015e11340c58891116e201421189e503fa098413988cb07ba2abc54c88c71476234420b86c10e6e1d4c11e804903da04f4049835e95330f742268781027a3622549c737140924962d9841b097612ac4928b56950b0cc432b89dd02ee13c2541c3291bc210bc334875101e631822f1c5350bc61ab20b7c16f08f129f61ac8478859f29fc1674a798fbe2232175c2eb0ade1614538c3330afd07d630087b2812714e4509809305fa07d2537c75118c129ae07d897489df11a42774a6989322d12533c16513a9298e22383f30d7e28fa530c3f705f1144623d851094bb00142008ac50736048a52bc72f0e5521ee43d870694a30fdc18d82f89487145428983dd089d29062798514947b11341ee8518945b0dd41eb851502f213ca515c3dd0cfd288e1938d931a5d0cb619688728b131624469485990b213fa4e3c3350aa925be2e186468e4713343918d7881470ab446940a18142028c2804859815a13f2391c4cd1b0d19963a687d4864b17142e1821a8023004420d841f089a0c9224bc4b3111d00362d183030a86320c2a581f90d32148401680df0812003424284970e9d1016204840f07d20fac0738405039224ea321c7511b050e7e576888e86d312c4383425588fe1eca112c72907c21cba10dc597167906d632781b509ce28ba0fac3dd06b5052e09282e08283068c04d407592fe01d415b898100d225f41b488c10266245c42d88fb10b2228203ac85b00d225f443f88a1175e23ea034c1f500d2186c4c089c70bce052c0a089830d821bdc36888df05aa1bf439582ab044a1382034c14b00d209544b7897511f605044c181f506d2230410d85b7114224fc19486c116a60af4395864300e9086e0fa897f0282260c0a586c11312193c52588a111f60da4460814b00d209540a089830d82099c174817b16a60af4395807510b603540cc89e50436138443f8109096e04ea0a5c141130607d41b486a70dce1b9437489c702761c8c32a814b0aa625fc1cc839f11421a2464b81088297052c12a897500d207d4353814113061b94373813b098624fc194838506d21b7437488df13021b244b786c111f62304411891711421bdc133866505d22d4c2f98afb188e061c50ec2bf0f651c8e0a58141130623ec1b488c10e5a0af45a988a0829709544ba806903ea1a9c0a089830dca1b9c09d84c3127e0ca44b784c50e461c844bf814b0cd2075434c8756937f154c1cc867e84ab23ec1b488c10282260c12a89bf09c5281e5de885a84ab07d40a089830d8223ec503839b0156095415b872b110e21fa503c97f11f605044c183691182260445086c104ce0ba40bd8b53057a1cac36486e902b927d61b488c111f626fe450867b9856216a332c26705d205ec5a982bd0e5a1cac33d86c9186a145212ac6bf094e138c4fa4141914223ec12a88df06d2050212ac2ad13021b2c47d8369118201a40d586071946)) (q (ReplayFast.packedGroup 6 0xf241f740c981922af417440c9957e228c00183390122032435f84e31142032e22389dc8193000c45088b1088e0fcc50d88af0962106a058c85b088e2172003c5a30f41000e00180071835028628e85a30d6600fc23a87870e3e1f643d985f114f607240ee8ad30ace190426e400781a2097c00181930d66168c55f822f060e0c04176859f0a3a02840038d6702ca057c280833b16ee15940588a7b0be21d443f38a108163072410f81dd1056050c3c280c901960a7c3a840a18d66168c28e82e501620282003c51d0b461acc01f822f05da034412f826d08ea1e1c0018193157e06e418080070f6506e628e85a30d6600fc068826d04be1c7c3ec800303262afc1178b7715a6159c19d836d0a021c3426e40d19576000a050c33b0ac9000e2d1800304be02840e681db03dd028635985a30006097c28e82f906fe0b9a001c22f06020c0c176851d0b461acc01f80a10aca159c19d833d1852000c3c282350a060b9406884a10f9a1d34003c5f1000e29ea068c6031502001e0e481dc80071acc2d1822f0a3a02842b2833d18520cec2b38003060e0c0418182ed007e0cfc003878901a21a7c0dc8747019e0f1a172c2e50a05034622883f101a20f1e4ad8848800f1acc2d1851d007e08bc17683030602000c050856506760cfc19e8c290ace0f1c34f84510ec2001c0ee433f8f460cfc3a886cd0da6128428184fd030e229447c445188be116427e43c78372077219fc46108b613f20e5c4c916e90286117830706020bb428e85a30d6600fc2cf80a1039a061413381ef1492158c0ec8055067e072c2808187046a1b6c42b878d176228da050c0a106fe0db6117859f05c602c635985a3078e0db428e803f08a21e1c05886db0e1a1c2c27f850108b20cec34f8b7703720122058c6b30b46147426580b109fe140422d845906761a7c0dc8b7688a31fa43da8648878f32e41e382e588ae1402058c1650162140211ac18703361572050c59f0d66168c11782ed060208d4181851d007e0b942f8859f0d66168c28e803f045e0bb41818301046a0b94320800314f6072405087a3094211cc0c3845109fd11ce65c803f0c821c7c23a87d90f0e137427e80b186760122050c6b3007e1e143e8847309ba1574050826d03360f1c63580b088e71acc0c3804906761404228c16505c50b963a8874d05ca1f9c3e6826d0c9212846b087b2846b086429c860314361bd44fe8642800708bc176851d0b461acc1948afb046a362c3018a7b00060724202c787009108d635985a315a61474194856504862bec117830106060bb401f859f046a061435985a30b3e147401f822f05da0c0c18083290aca2bec5698243046a17c453d81c9060e10143d184a119720fba202c2431afd08d63a8874d0e9e1f9c3e688a50c92128411a86b887df1acc1948565048600fc024882b0f120fbc043842f02c60262172c7510e9a1d3c3f387cd114a192425082e519722472117c51d0b46151c0e6822f06ff0664424431b88fa102217cc2451b5908be28e85a30a86151c11082e88397147401f8b770aca090c5b786490db61f9c2658750838b18142f885a306061f1c20241738b7615bc4c4414183420502013c02712021c0437f8703014607144828bfd0e721ccc0b986ab07ca0fcc41988fd101e23d4266866882e7106c20f8319064605cc35686c708a105ce297833505f6024422880fd18ee05cc50141c591e220340048663112a16ac0c8841f05fa0c6419188f5045e146c351852f066a0bec69f80c308aa213c4c28057039607140fd8b59127508be331819113561ab40228cbc83231aac35283f307ee0fd42aa85591a320c64191837f066601140f284731675009e37f87030146009c00482b710e62014004819111ea2e0c44a41918a7200dc2ce80090bf223c4406833915ce23f435a8c990a8a2ee434c8521112a309c0318227045e0e4442781f700ca131c14240278a720adc439890517fa1ce401b802710961b5c40e88fd099a1ac429c8bd90f6e33840c882f905fa0c6c2388547100e16cc28d89ec85f3133436b86b111e2107c1f283f705f2213c2168825112a008c391874a8323203447a81910e3e1fc443782fd08a21082437c53908e225bc2a5481d95ce0fcc36388f5083e1ab43a08b84804f14e401b8009103a009c425c5a51129009e47e84cd035a1b5c3588539101a1edc319884b0a3a11c453d82fd0c0a107c1f2869f0cd210a444a82890ac61d0c01381f0909714cc0f285b30fba29c240ec53907e626b420f82fd006e11c2348c27114b519ae1cd85b30d2228022ffc5ff0cd519f620f867d0841201605488948e8b0f2433a467d87e6114231cc49315a118be1ee85cb113e16dc4ef45df863610722edc3f3088e106a294c7370a51172e2268998853f172c14f4111861a00bc01381108a9f20740824123800a048a0facddb0dfa321462681f488e7177c2bf417382e611ca208c7351a250eae19a85570ab2022431741f98a8607e428e864a86831b34367847684771a641f5823b12a10ac62d78bf683ff0e6c50041c187e611245424101888e309206ac6e9152501262b2856904860772018c10101aa02545744009912200c445d884b0012233c45a81ff0e1201241d588b7100a07044eb834083830eac16282c71c06015c46686b1116e20140c580af189a2ebc58181ab17e6) (ReplayFast.packedGroup 6 0x1a9c358886b0d5e01bc147812f0ae61cc2026c6b3066a1ad442e86b110d6138c026806f087204be427801310aa198c35988490b7e08bc2be406f909e1acc189805d857a3722026c6b30d6221ac35a885d09d213b427186ab0026198c357856d0a6201341b680fd0882114c0198a03025e17441568a58809b1acc42486b510ba1ac4435833709d2352c271833510c21aac02680330642211c20f84bb10d20fb4427404d8d6615b400986ab0d6a2174357845305221102009c6b510ba1ac443586b30d5e0cc41b0801300de079c0cf86a70d560cdc298852b009a13b4274809b002a017418b835c809b01341498730833f1acc35a885d07aa05a435786b110d60d84009806f07720d7c42d81d510921a2c2098861033e21a4119843086bf079c198844b108a0a4c62c873100ba0f7c2b8835e87ab0ee435983610d6221ac35a885d0d16138c231885b07aa21a40cf8861082716c454643d5981a21221dcc6b306c2004c03781e70d6221ac35a885d06621a2c35486dd0dca1b9c4348015062e0ee441485b110c2104c27184ed0e36026c02e83d506b611240cf89f488271abc35986b510ba0cc434581690876216c0cf844a87731b943738015062e1aa40f383310ae21c840268c5900ba0d761ea835c86c31acc35a885d06621ac443586af06c2218432d83350b620794414881718ee1c8469143618d6a21741dc844b0892216c359884906621a2c1b0853306da01bc63b81d5098a067c434884f0466104a1b0c6b510ba0ee4225844910b61abc358886b0d160d8440b8433033e21a2219c6dd1a450d8635a885d0d5e1acc424833107de0794427857f04ea18cc1b043b98d5e1acc35a885d10920cc41f782a3102e0db447981e50afe213c2d8863304ea21841b0cb0f001219b42fa82b510d101be1b0806f102d0d8635986b510ba212442780fd06260af4609406f8d6221ac42786b510ba1acc32d88610d5e0cc4424866306c215fc35386ab00de0a543cc8731098a138c2198a590bbe216c1dc841393e23074004406f8d5e1acc35a885d06621ac443589110e5e01bc6a5828f12e50d861b086b30d6221ac35a885d0662244429b8651098e104c397406f80ba01ba263c6af052a3164209c05d0226352c037c06f062e00d2204c6dd10d10d8635786b30d6221ac35a885d1092196c4308331122215dc2be86a70d561944204881708260a5462c84c709d210cc1b08d4a898f1acc19886630d5e1cac21d844b14b20ee421844138e4a0a3c026440981fa31dc392831287df0fbc6eb886487df1ad442e86b307de0cc442a85af10910fbe358886b0d661fec707886085bb00cc42d419b833636cc43442af8c2218841b9419b8d960d5c3fc885115da313c37c81ab108e06cc004819b05ba0abc17142dd8bb20b7427c87128337123c2ec82e105d2066c27c891d0b8632ba0d9c2c50d9606cc3d888a505d10d5e204886906ae002436587f910a20b141f7884708260abe16182af1099104e2ec88ff0e250b163658ca3058a12521f7c3ef05c60b0c426835705530aa400443ef881221a436586f9090e06ac1c9835700121fe4428817f031e1ecc2e183ee86af104c2048869143621840d586070bce325443286cb0df210043fc885110923064462892908ae11641ab86ab07e620cc42e880f0cd221521abc40910d237c45a98c19157e06ac30388510ff223141ab82c71b2a104c50d88610d961be423d84c710aa16bc61f8348898f11344de440988121b8c70e4409882612c42638861099621946f884090bce1854314862700120dcc13783f50b9621542d489eb0a430cd44d54409898e218415682b5056e2134004884705861022268c3f51355132e39c855e898f104c26388650e720da43118009055a384442644c7886237c4209840101522122239c1cd1425006600c800888c3115c3af445f8d8e032a228c47b0e062b6a218c2b5001110261cd841307e20da439c8dc910c90fc66b8884887df08642ec8711058624c21f6c49303261fe44288c1b05d2098453381f48797187c00440d781ae107a1e4c6b315990f0e25d88348397165431d83c507960f0c0e583c9173e1c5438781db0d261a5436988bd0aca1d441738a9c8793165431d83c507960f0c26684d10ece148c5b78a470c610f1e493894c85ef21542d68864803b007c00a801d05ed0ebe002886086ff274c004436d8a660bea1a5c85d000a25d219fc5fd0cd907ee29181fa85e30b0c58189d108f6176a173c4cf1b21029605680a485cb00ac3328c10853f12c461286bf09c61cd44ee834b0a1d08fe67088590ab900ee07c803b0ede14940ec87ab047d093e29281d918f908ee2d3830317c208ec204422f8c662c4a112cc4704a9087e64287b283bb139c3908a2e836b193c1128613036901ae035875b0e9d02161ee8585010906e657e820f049e15ea079c2ed12ee0c42024c04903a2284a024ca130652168c38b8ad30b4614740e481cd06521acc2b28243007e01241f7878905e21a8404381630cd10346194866908620fb407987b2800f14740648007157e2b4c2d182e904da03440e482211b8e0fba068c6b30b460ba412d80c9157e14741948565000614e453d89fb0bce03440dc8739115d03460648abf01a222aa0dcc633067216d43404143875e0da2068c51d000e2b4c2d1826f0bf229ec6e386750392))) (q (q (ReplayFast.packedGroup 6 0x221eccd0900110f56668800887732a6c0044399965200221cac219184d09fe13f800880e301c40044207840e0022104c20900110e1630b800885070864141421184320842107c219041d084e10c8212846308c4004436d8c56002210ac21904290aee10c82ba86c3184c004435f8c4a002210ec21d139208121abc35710c90d7635f882c86af25f40028904865701445ad422180ae0ac40f982210ded096612c858086370ffc2f1423f8a6a2cca09ac399103d046e22384e30a2501ee03e807b09ba1f4c3ea87a90f8a0cac32483c8818f0fa426486d506ca1ac4387863f17da1ffc11f8bb7063631fc42c84ff08ea1e5c3b9802f026a031c3a4876b02350cee3588c4486432c0c48543178da2313437b86f90b86126c32142dd87ba16dc34442b98a7223d44848905148a20ca047c08f00110ad646e85008567179c3148c270cd90a7637b8c4f0df2311c1c987b284e3038c5e8840b17ea12142934255800a102c0718bc8846b12c41f9869c83bb066c42740f580b6213a058c5f91691016e42482b7108e10c46b8800180b6219c0268ac510d602c443282b50012213c156884d0d8208d44f7872b09c2131413782b7108e1bc40ee82c1057e0004200895d109202a4430400190ce21743fc885b16c20ba40bd88830eda03d414e8000846b0af40eec0b110ca0ad40048a97109d016e39a805a836b137c289415384e21d12058c01300b721ac026c357109d004e39c86dd00b6004c05886110c9e29b434080bf0a0e091c04d82d90e59004e43381530c4218446a584e1036a213c39c850f0dba157c43086c100261cac42a844d009a216a0dac6210c22352c27086dd0e7219e40d4c6c10e4d054e39c8a2480b71ce402d81530c2228920a9c6c10e721b7402d81530e4e19dc51241538e72016c2708d4b0c42289202dc0b10c9e1b7439c86c1036a016c394413789c627bc225854e81930ba412d8450809b066c43582d5109a0af42008849009a211c15980c8809b216c29e804d10d103265a980088163129c0d4405b8012213c15e883a8027016c0098869016204dc42780030012188c36e86c10e561ca426286330c9e0f24194885d09d2352c15c83c3108e27c442d405b802621a40588137109e000c00482bd183d004e058801305aa016a009c0b1026e032430180090026016e4268aef108e183416e401380261b0409b85970672147429c86e90ba21cac31986550c9e159c1e481d506520a5442e8c5909d2352c2da805a81931b042cb851d0b1a150c42d80c9109a1ba42e8872b0c6613141e4833b09fa124c70c40c995de00cc42340b18d8204dc0648869046a054c374884d19f61b0409b823502a61b943738d4b07ae1b2406488690df21bdc301800903ba11ec28a850f0e5a18cc32a83c902820ca44238499016108d60648869026e0ce416a884d0da21bdc2f3872f07c20b6429c86f70c06002413f85b50e39054e39489ef0c66089442e40c9826e1b74064836910b60c0c0a940c9909e1b7409b86c10c46184431080091a96138425387270c6619e428a817b0192089619483c882a70ad441a8009094e12d40248d4b0a52217209bc6c10ade08f4426813710d208d435386e50dce352c424831710c2054c31280790011054e37286e71a96213c1c288490da21fe442886f70bde180c0048bff0df2054c1eb8c4709b209520a9c685145e25b40a98224862f0224149c61d137d08d6360823d109a04dc43486d110060e544ed884f140a0af440186d10ade1fe442881731092022437b82e310c218042f78603001228bc5ff86f907c208d423f8750826f04dc42741a9896a352a09bc80b057a36c2026cb530861004e35786b10d661ad4435885d002621942b7804d10d21ccc6a0829310aa04dc42d83f30352352c31083c2852715bc3998d410dba161440d81730c42352a09bc6b110d61b7435986b510ba08bc5fd8927138a2182026c84f009a216c35986b510ba004c43286b110d615bc4248d470a521cdc09b8d41057a1cbc6a58b53051f289c00441378e6e138c396404d8026219435a885d0d6221ac359804d0d4e04dc117c73709c6264a09bc6b110d600cc45f884680bb1614414404d8d6221ac01988470d6a21741f986af0d6606a40898d4b00262194200868b009a2bb439b80b10e790136358886b0d6a21743458aed09c5004e35a885d0d6221ac009885500ba131427183c5009a21a409b885b0066211c24984fc826f0f1424584fc825f179c2ac404d8d6221ac35a885d00ba138c262804d0d661b74231885b109e27c45f7405d80ba1ad442e86b110d61a2c3578849025e29dc398872d1a9a1aa436e86e51a9621a409b884f045e216c05884af083508be200819f8df207f423d8ca0826f198c52c412f9092004c42a8633025e2c4c427412f8d6221ac3598651009a1ad442e868b0d5e04bc2bc8295086e316421a819f0e5604dc204419f8e321ab209bcc35017904be358886b0d661934328863310921ad442e83ef0d161abc531885b025e1cac35486dd0dce11144348d4b18b20f644278c35026d04be39a8869109e09d44ec833f108e01be1598008809b004c42a86b510ba1ac443583ef0d661a3435786a70d560cd4430804d025e01bc02e873113de15cc39a843b10d202c41818c5680bb0174427412f8d561a9c2b68531195101be02686b3066a) (ReplayFast.packedGroup 6 0x222c03d8885009614742c5887302c621d43fe8113111217e453d83e903a2128c3e587af0a85044e012807b110a1cdc0618a191119030e5128611032d0096445807b110a012c28e858b0d6621cc0b1887f10ea00943ef888d0552321443889c90da2179c2fa86010df2222423d875f08ae116422a8bc3111e1cdc360811302f60b8c17482bd04b62cb443e83d70d0a18cc1e48567064e075453180c282271cdc44586b302c621fc08d8a3d07a22202061c88116320a52012ca79108e21d4089807b110a21cc4458c8501861bcc264876902c6012c28e858b0d661ff40cc89d1004a0be40b0829d10d9030e06186f682271be4061c6d106cd01ee03d887302c621fc29c888b00961acc3fe886d0b320aa4438884714f2302c5f98bff13921b4438f85e70df21f941c980c30ab2155417e831910f2011402b866306920d14304891f09ee35cc2e085c30e1e220468c8113111d030e445807b02c621fc025886d10e60aa44388a7913921b4437c839308f62ffc3fe884718162fcc38f87cf0d661aac296852f083e3464191831908aa0bec43c849d166a030c02b8199064a14ec087407b90e601ec4368c2b108d01ee43981f9111a222c025816310ea1ff41f488890822058c43f888f08821cdc03d8a63088e02441ee81370c5d0fa62c8814b84de052a03dc88b18ca1acc0b1887f10ea220454c88791ae6165c1c486f90dfa1a54367860707d201ec21743899bc21d7c1c48d2a8883058c43f86a70d921b9c37286f71a3204ba208c1f9111a058c43f804b10ea32545818929111211ec22b84590bb60fa644586b302c621fc4408a9907a3026443c41f990e6012c0b1839b09ea132c44481f9111e2e1c197c2ad10e107e6025839b02c621fc03e84110c2a21f41fa85cb07360e8203ec73506d1015603e80551795012e02581f90861012e436804b03f221cc446832f06cf0aa443840878d961ac41628b03058e247404384570fde191c38741f990da012c4398b53057a07e4156880b10e20b0c44741f990e6012c5a98847057a223415d8c2b01aa223c0d58a1b0bce203c442404b90e622240fc804b10e20d9c156888c86cf222c0b188750ffa0494436404b809621b20fcc86d11120aa44398871009709d444585ab02c621fc3fe81fd05c22ffc16182c1108e2ef45f989191226021c2a687970f0e1fbc3dd8bcb00ae012c43c8d0d0f02192c44283670b860c340fc432f90ea136c44789c90bce2ffc0aa856f110a32141e882e104e60fa4197873705b21cbc1f0800887d31b4437c89c9072613646278b3487a321d426d888f0da21be44e4839317fe1ff415e82c1065e313c62387b2824b2d4c13385ab02490e7e1f989ce871f17f413785c9012e248417082e919ee1d341b781590ef61fbc0ce807d0c9632fa197c7370ade2814221872d0dce21f4273835f056b0f5c00441f58c0a24ea0dec6d91171058e4398005108d03a61308cb280f7058c53740718a3a36644128bd50f060a1c0ec81c707d22a941c78aad037a182c1b787e2805b00b40388199121501c64dc807b137600b403888b101d2242a0ddc1cd0c062a2a074c9a70316223c03c806e80e301c448540d981b625aa038c9b9132a260c220894f01d201ec4dd802d02f624dc4218663032a060c0c5888f1162015c03881011322107c35583f507ee03643f587d70ab103662d78057035a023c1338b5318ca07cc08c824112ae1b6c3a581ba80e326e4220894f0b5e0bf41a28327064626e4220894f0b5e176c4c8832901120cd42d9857511e6258c2bb86530fd6298406c8d1903aa026c26381f304ce01c2074c02d01d2242a056c0ad07a103a6002818b092e260a03dcac9005b13f4276807b005a07d4247850307161bf203dc4fd086226ec36684fd03ea01bc1cf402d932a198c0fa84fd0a4e24dc295802d0ac201bc37e8493111d00b60fa84fd0a4e14ac016807b099e242c4588d35177901ee4ea8bd6805b26e445885a5130614ac49b866303ea149c3a687d508ee1da43d482b500f6015c08780c500fe2754074802d060e284c197407f82c6137203dc99107e624dc4dc8663129e1124573841d08f601fc28184ff00f6255215ac74d0faa2db454f810b12aa0ad40b185008a5713f4276452783ea2b0c62789ba89fb13f4458452381e2036c08541f5916207d427ecabf121507d60fa84ed886226ea0fac90b116213b444782e904c22fcc626899d0a4626443638527134e321427e81f48a4f267422388b1088205544a7809100ae254a291c8b104c226e45f98c4d155e24dc421866308461ad427e84170e3e1b4418b86f90dee126c3a785ef0b8a269c54c81550436253a27ecc0b055223ba0fac937108607d424d8b8c89db22c44858abf00dd110622683dd0b6e0c646c485cb0fee2994661813d0c3a1fca07ec0fd088113264318cd90681131e093815087871c2466683c306d5114e4348005130111462cd8b3c88772154002893e841314d410485e48873189c25a8a2482af129c5d1403b82ae00ea21bc3eb01be102a21ac2a911a510ce1d7897881cb0c2c07243af875e240210cc4af174506e610c81b88063086401842cf84320b3a013c219004d0eae10c83aa801328bc004415582aa0022204c93500110ffe3d6800884a3086412843ef843227f21f6c21911b508fe11f8008806f086401b43df8cce)) (q (ReplayFast.packedGroup 6 0xab4008812a813b02e436e87391326027400980ab086228942f38382817302e406ac005000102e6009873901720f0c03a40b98dba1ce44c980130c420dac36e8075089a0fd41d040ab894e12d45d1409d80261b7439c84cb0872055a009c6dd0e72193c00981a880fb10ec47a40138dba184403e864f0a521ce427380ab14da1a14123809b0172035428284b9002e040411685e5027a14b42da835b05fa01d404e801307ce046e071840c82031b042f084e70e72193c30880ab0d0a1b74123800900fa14a41c087290202239c128801b0635040617581e51352083a06ac611106902ae30885071069027620087390dba0d74049c34b11f9016e1338395120900e64838033865a2252003c8ad0007225401981011142000c44982ad055222bc0038849013a04dc22640078156000c44982ad115e0aa401981011142200444b8849015e062c02d8aaf10a60ba46328c4d115609b400388a31532148c4538603007211bc0e881c90e91001e15e8007012600b202dc8a10b0e016c4fc88a68157000c44982ad115e0aa401981011142212404ec8931002225c057818b013a02ac0168b03092a0ba4243849b01930b1c47140ab85aa0354053c14f13c902760c5889b015e200444b86b301220ba4171826d04be31946268007005a105c531816502c2318c4514007923a181c0d540038066027406480a702022284001809d0156032425887391452229c218811b113600cc424818b000d046e39c84b10a2e0da430886210c690326019809d086222ac4298848815702742188033109202ac42988aa815700cc0018101114221240c5844d1136027425884310e7228a44538007014f21240c582e3174e0af4405802c813b00cc04e8aaf1091027642482c3005a000c4008897006622bc16082bf0156228c13288ab0e6e0af43608b2d1392179c36886f908f60a5c09982bb020222840c589e504b609ec04e80a7021e03b414a81d5152a08c4418841f08421aac354844d0ab22a4c44d8ad3114d02ae457811b000700cc0018137115d000e0ad802d006610c405588a70192226c0018abb029e221c40540c98dba064c4008339157609b412f814f04de1ccc4cf8c1b0e3e0af43e086c10e5613141e740ab8862056c0168033032604044508abb029e1ccc055861b0192193c1e1416387e61124662415b9b8200ca09bc0af1091023e18c85cb011d046e08088a102270df42ed40338226228c00b8895056e22bc6d581d70202228444b8033005a2e641618a3109a624a2089c017112a36ac15b88af02022284089802d05e22122089c101114200cc00b4101912a0014424400d838a003202dc59d0b1622ac2d9805b115e04040168737047a1f84449410180b6286c457405b8b3a22ac2d1858b0b0e14e439c805a80d30534016405b856e225444d801700b61aa436f8a5d0dc201a45e0800f0976107a02dc431112a16cc44d810100d2044c08d86110c42016c0ef84ab07ea0ab44d58893146a0b3c1a88dc10cc200b208dc4310e0e0ab425d84ab17820cdc4d78815037e06e202dc25b13ca016a089c5b309620f742268369146a143c3cf862106c60bd2080c5b3113610040918101005a0f740b989930f3e188427081de82030404016880b110e2252080c40102462252067c4a70369030e25980168143078c1038b3a80f70ca41c4404b84d617f4025402d916201ec485886b005a2ebc4da407b802e26e44588a8f137624dc421886b005a26d44858005024a01ba025c5ad1609012613585f9039a169453d866d004b17e40e682330bee06143c1878b03c1005e03d8885002e223c012888b1436223402580cf0d66012438986d7065d01260258017111e044c32280c3020205ec439807b110a00944458a1b111a162c70388890e72058c27a887f147a21e443a84c502b6144c28a8447077a220442380490652134c0ca83010ad60282089c0c3020205ec439807b110a005c44780251116286c446804b0b16381c444873902c613d443f8a3d10f2033c28e86b30e2a086c2628881088e144a067c87300f6221400b888f004a286c067888c820321cc03d8885002e223c0128a1b111a0b8c067c2c3065d030e03d8885004a1ff4445816310e6012c00b888f108e21b40cc80030a3a162c0e68b9704ce11cc5c7832b0c0a04443d287b4802f009403d888510e6058c43f80170202235c44680c30bce17e4067888906f6193c42381990191030e03d8885004a030c0254101802e009403d88850096058c46b888d09ea033c061cd8f10d9005e23d80c3019e046c23d8025111601ec442804b0a3a162c359816310fe21d46c785450a86005c0e482fd071a044c080849d067222043e58d730809046e012888b00f62214025851d0b1621cc0b18875000615142a181d102270e34186897b0f4a1f2c63284a0819f009403d88850bf2044c44440c38186222408d888d02c621fc03d888510e6012c445802508f6033c1f9813700062b9443c413794c6111c14f8090823721cc025888b004a058c43a87fd07d1030e22d845508f6044c06186f71119030e39980c28227009403d88850bce180c41a888c819f116422d804b00f6221428e888b0d661a7c22b836508f600942c581630ffa220404c811308fe223421680cf0236179c2fc88351111046e2a2854303a207243a1411388b60d9422a847b004a) (ReplayFast.packedGroup 6 0x65e04f8197005906a6450816712f217e42ce809f161e07340caca7b0049059e0b3885a80d731346428cd900d5059e0b38194832f1ccc03a4195886226020b3c97902ce0d5c154879111bd05ce16a802c82cf01d404f802d0e6e02bc078409f82ce1b2c48b882311420b1437b86f90726027c4628bb1002e0aac46f409f82ce37c4154809e82e313e4230416b870e0e2c2a541679302282414b819b1142260446f82c300ea0b844e8827514a9027e46f82c30dae1be423d809f1141056e39b802c80c3172c226831907ba16dc6c48a65003a1864355806082af11241f9858502d20cc432b84c501da140408783bd163d0536271802c818f11f406341438c6e0cfa006c02d1362339c0068d50826f26c4045802d19ce0f8400486890b6a15ba080cb3b102503961c28d52810f252c2d389a28103252c2d689b080e302040388906810301c401685870b5e16642d5808701ca0202066c0cd074626ca072c335120a0ae447a86f10632130c5328ba30b9602565a780388103021c2d585990b5e01c42c388f511f6241419a837f01ca206c2de860f14ca23f404083dd012a1a0c1ee82fd10360e042d9881512c6079c1a681410506022c279851116390206482881b11fa00b426685b312c60c9c04040e5866a2414261841311f600b45d1810101ca242430d839b14960ff440340e58de2122c0724101866a130c5d188fb012a12a415581090282194c0f385b30af503965818908812b000c484801709320c82043c5a5120201c60168df10b3216942d5809500e2248c01680e5134a040401682a90d96248c4178df116a60fbc37b8b0310c20e4c5f980868203136c47240f180de005a072c9a100060ab45cc88e4819f0fd437089aa80e300b46f885ab0b3216bc2c38335019e01c4072894913661cfc3bb866a81cb00b406780711be2166432e85990b5e0f1a067c02d00e200b46f88599066a16cc04a84230b5e161c32e8b1b121a0ccc4b186190fb60fd46f584db11b1027636587b6812b00b46f885ab0b4a16642d78587012a25044c58827130e246c19a809d131e29ac18c8a4f07fe299430e8d210366172a05dc4ad002d02760168df10b32169404a89870b5616bc4a083bb1396001407a4095805a37c42cc85b30b5616942d7809501ca25144d084490bba020c15181c10fda11ac6244095805a161c0388379005a01c41f98df10b320cd42d985af0b0e2c6c04a89ab013a2ec446c409d9bee186437687da812b0cd41bf40719be203ec4e54061895e29d2026c525035d004e22989088023198c1d88ce6801b1b9c0a64003802600b41d88739001a129c51486e106ea0adc15680010006137c1fc84790d8e0d64026801102ce03fc0b880cf052a112c048856c8023005c15680110256039403a82030246038c225827911e90136363844518ee03fc0954003800200343708739094e1c1c2f382b7002e10c4009802d07621ac451484550006039403a8123014623f436b804d098a290c0bd83e7101a038c00380370b4a103464081bd0a4604da026c00100061ce400684a71452004c016807502460ec437080a311fa0f9c36b880d056e005c07180e50e0e179c21886b108aa10b40788007006e1694552830906160bcc640869e8007000439c800d094e1b8438385e7056e005c1568431002628a4001844d141d000e016800312022e9c4724003805a0ec4026818b05d2099c001404d805a0ec41fa86e111ea1d0401b8996801b013400680bb08620adc1418095034900360268013055e1ce400684b102860f5c28c8515088e13cc04a808b050610c2026c0710e72004c01682af001a050c1eb86890d0a01342b883690dc6056c21882b7000e005c030817b013a0c4c07689e719ae23d204ec16b05b5018639c8013055e0034258807102860f5c34486850ae2146428a8447145a13cc0bb8312801b004c016809d01ca1ce4006837313c601d40918001056e005c218809d01c6018447a8741060600dc55240618e7210c41eb80710026161433f86890ca601842258283011602ec520406187ae01841db400d8e721b7c3838013005a1ce404e80750246039425c801708f6004c01683b100e2040447a880d11e20034218409d924e01c603887390736004c0168a2913c614b4258847b00ea03ec04e88fd009a1b1c35683e504a9027625c801708f6319c026407180261ce40ab83dd00e212c451e844d0d3a143c11a845c80e31ce42188013005a0ec435886f10cc6039403a812311e22034286809d13c61c1c0518bc90d92001c01b80010b16297c2f88070813b004c016873900ea048c40688f101ca0ec42c584310d621bc433185c101462f2436b8001000600dc038c09d00e1058616487b282b7145c1b4415780261ce40ab83730c420f5c2da883c82af1ce41bb8611028601d4009802d0e7218441bb814301ca0ec409188f5112a055c21840e59202048c4bc40718a3a363c07280710ee207d20abc1cd1b2d040639c8100826f0c0c184830b0ec504061ee85850f3d035628f85f10a89027607184668027027400984b5106902e644a80051141004e05c801306e502e604e84a71069027604e80130dba1ce431080d501562e8c27080b881ab188404e801306d61ce457180d500e902e605e80b8813b004c331809d09c20404310836b0a19040604e8505106902e63608a568023)))) (q (q (q (ReplayFast.packedGroup 6 0x3c2008c0030cc6179c0088075018a0b4406683d5134a242409180c3115e16940e6826714f60ba40c7817f183207bc3c1895685a301d42f3847b1655031603a85e708f6000c252834503810176002805c80eb0d7403a80c48393062c06140c583920bec19783610006179c1ba80c506a20d92062c06907ba056c343825b0baa0d842eb8011049e15ec15581d5057a0b442d280c485a30d84001835105a22692197c2fb06c2000c0e480690bce11ec2c2832f0dfa22ba197c6fd06c90c0e11a829505550bee1d2837283930e94307837280d30e94034860f06ce0dca03ac46908da0afa034c35d074a01d419782fb12f225140ad8379130e01a46aa84c5057d01a60ad83a5049e01a415588a71a920af41b080c596a6240203ac01100ea168c68d889a80eb000c17d83a507160d842e0801100ea056c181835d06f2250435a847b127e2c7455c85e706f62a2c184802f02b60de44a083e7103224340e482bf098a10b4062893b0d9e1bea1c5c075074a0c0c1ae87db08d20afa181c24704821f6a03ac2fb02b60e2c18180748717179c23d876500e90dee4a689a51302168c181876485f70044001815b074a179c25283751a360d444a68b6507aa26942eb85d3039a0de44c786b51b1e093c17d82b703aa13140f88b970a960cf457b4379829a08f415b4377800622ba1bac00306a222ba065c14d047a032a008c3a500220dd45a685d70ba60ec41bb831b846a0c6a1bbc003136e179c23d88eb0da21bea1bac3b106cf11b4234835d057d0d966c789a486bb174c1d2800306e6129400983518bce287a1a2c1dd000a0d121a6c867000a241a1a2cb2b121100760ad817700d2093c00e42bf82b60afa197c2470482352215fc235056d05de12786a7048e090400ec01d0ae905be0bb816e82d30e7c15f816880cf1814248806706020e5a119c4ab10f629fa116c905000624220b5c3f3088e08f40a6822d104103be0e685a50d620cac5f085f916ba09ac11980b115121e0c0b583cd178a1efc5f180ef0e910c963588bd90b4a17e41358bcf018e1ee2190c585145509660cb8258863705cc1554313845e05cc01642bf82ee0afa14dc05705362a7a17dc337053e0adc17ac57f029a0cca12cc2b704b20aba178c329060a086a175c4c5029a355447e42e585ae2e8a16dc1a305aa145216cc36100110aee22685090d0a0aec34442258c66089412a42bb8b6a0952099c1330575069609981a4834f04cc0d341518266130203bc13300ed04b6099812c825704cc095401782a2005a0d0c1a1002d068e0d1801685af12dc00b42d58952005a036c06d002d0b3e25f8016859312f400b4127824e005a162c7090e750afe38484f085731c2432f402d8e6200b215bc72700590abe395802c85571ca401642a58e5a00b2151c4e700590a7e326802c853b1964016429585ae00b2142c2d9005909ee274802c84f31944016426d8caa00b212fc64f005909562b7802c84a31ccc016424f8b7600b2123c6e700590906372802c847b1afc01642358d8200b2117c6e9005908b622489e081a335bc068421d978e0b9210dc6bb1505083e6b78284840f1a6424f4201843a08020e5c6b70395080e358870e83f316ac4b340278802009a0fac6b50649078e35d821a83c31aec22841d785da25ea058c5a10161074635b824e838b1b2c38840998d6a0262021c0890085039629680e4819b14e406640879a36021a091c12300b903ee07d805c8383017447d40158d5224b46538583094a00520dfc3350f0229c20dec00306ad06e6339866d078a17f44a641418282005a0dac4af06d5067e1c3891e832f138401640ff8d8e03fc272843e829312941b5414586da0e141b540818e6a00b2038c6d70d6217dc164871080cb05140a48065022d01be0388587010201bc50a89470ff60ccc1f9899b0dce26aa037c08100de219c19a894700c230ac4834081936202042ca865c813f0ddc30c406f8b0e05541cc8319128d017603782a900de017446f809f1302059e57780f0813f01d404f802d0e6622841ab8275140e0172037c8a10cf60176037897f00ba027c0168917104601d439b873506ae26041f482a880df027c01680750e6e1cd44c088df0da20d5c48b88230dee17ac2fd806f002e31341528c53133e2872037c97f00ba0d5c411891707d201ba02ec05d05522284133885b026b2794094c2ab002d0176094816700ba0d5c09a89810812027c01680750e6a0dc442d413591be059c09486d10dee179c3bf405d91be01d4094819702ce0cd44bf809f005a198c3fd856f00ba0554316873718f20c9c4c086b50da21be44d588a107ca10a427c8abe825324fc094809f005a059c0cb813506ae228442d897f0b5207f4609815904ea015c5f98d75080e09044ab413b82e210b209ac7fb045e0cca094c8a1127e059c19a809f005a067c09a81b50ff6022449383330aaa26042f383cb0c1e272437e8267157604ec46f847b0252005a0dac35704ea06d403a419f813e00b4319856f16260d5a09ac135033e01d209ac16704b609d413383570796022409a8682833f059c0cf81b594b206be55d81a9856e005a0cbc167013e00b41cd86e50dce01d409d819714b2067e044861d138d065e4bf809f005a1ba403a873706ae059c1cd89810d92067c450416792fe059c4bc81a906ae22840cb80791301) (ReplayFast.packedGroup 6 0x26cc11a8008802b01e4000800d024a062c55f8431136d0036000805900f2011c0068015007e056c432818b157e20dc49582e904c209cc09b8105855223a201fc047001a169402f8079000201640068015046a04140a4803f0d660954004c009020d00fe0008059008e01e400685a5002a04140c5814905d209cc130823500c60b8c15e8c4d190a041c31982550a3a00fc6e185670f6607ac3a9410780b2000403c82ab054a041c1518281095e0edc14781a48293062c023892b106e0aa447489e504c209cc09bc6d100c60b8c37b82c10bde31343d94105808e21443fc82a900c621346ed899f17fe313410f4015808e10045d7801501520aa200ac7911099003603c8001008e04140068d8b0029041e123824106d5005603c8001020a339c4d8800d0de209540838132801b339c03c800100b2011c4d8816b131a003428e80150c66097c00781e11295003e22683dd001e04da00ac2350012005209ec2bd05bd04de39e81490a1d002614a828501360f8414e81970011003e0cb81b5001d044e02b8b470b9d005615582a5048e09041518d51056a0daa006cce7136208d4006825506420054142829504fe04dc04d401580b20aac152824105020052082cbaf10cd039e319810681bf235440487b280c7126c11c4059800201e402381c1000a0494031886510ce056c02c800103820014023807900c62194092849919f210ec1ee815b047a0534225810502f60b8c15e82af0d92276202cc5a5093233e400287f910a20d2c55c8b1d0df21bf406f80e70612150436786d10d9a0d0449d884d0eaa376c02c81f1020e076412a4063800a018c09240b388622532031c49907b5009613681128003011c03c80b31212000c482843100b600940e084b1014600042ed80470bf2073448385a511e2203447e83830d6a19c403182270fea2e5c0c2854b07221e0c0fb8699061a083c3d284d4804b000c4828081086217e402d81cd158a241c47880011556363c47a824f004a23f40a683790662112c157829f087a02ac0ba82a0804b07342d280e3154a0c242fc8d8f15562ae4242802517a217a4676866e8167011c03c80b302b60722059c04700f2213c0d181c1120e1694406821b02d623f409e847b0936121c0b783dd147a05ec2918a3305e61df4007844d0a1d003e51e83dd02da06940cb80b3053a097c1b9800f06be0ea20b7c047120e169442780790346070410d816b11fa04f4243880d11ea0a1c02b81cd0c06061406c854b0f06217a0b5c14d02d60fcc223873d04b60dcc12384a502de0a8628980bd0349096e120825f06f104f610d804700f2213c0d181c1120e16940dd825b050e11341ee8a3d0a1e05b40cb81a5016e0a7412f8255001e04f41ad429d85b20a3c1b9428780f2011c42781a30382086c47e890704b623d419982870502089415f8009048e09041eb837280130afc152824704820a1400442818546065c13f82bb06c20a02143c8f500ae241c14384c50a1e144c1de817b0ad6109c087428791ea08d4496841b146a0f9433482550afe0a34155400980120a061af837284b712bc25283730482097c15f825f0546141c16c421b808e01e40e4c9050bea241c42781a30152272421a41a38932038c454890502b62ae447e814d047a23c4406823b11ea112c4548905157223f4478880d047623d41ee8195820a05ec085840b01da294a09cc29d060501e6003804701e2073409c85a5032a099c03c8125000a070406181a30006056c2ed898f0d6a19c40f7894d03aa11341ee88f70842106c28782fd001e1a942628a13144621020d1c195008e03c409c8079024a00140d480a9136506560ca81a1835224220cac0470272169407881cd0c0606540ad81c90186096c1ee8a3d0342068c04d826d0706093c10d425b909e06540e480c30c0616940e688f51b1e093c12a85db06660ac41408b968393056c30185a5039a07046c7824f04aa072447a83dd04371614343825b0d85072630181cd1a0d065602d89050b4a073419f8603032904e60d489b701e2011c3f0812911d50496000886882270a541524107845e0c6a043c6e11995011e4808047010e229c13389e510c1021e0238861114e099c04381c905d1021e4d18113008e229c133886108660ebc491882f1856176c4c386b5024a0ba44d0817b18ca04a447283ed13922ec45ff839302e21d7c5c9891308b228f43c3842d128a021c083821b1795044e0d489a4808f03c402382a911c9011e4308351015e10cc0238113130d011e1a886d1134602bc0c588a70866248c41786b513ca2abc0fe86f904b6098413982c3058226845c9847b0936121c23a87b30dee28cc2e285c70a46179c3a482870d3e0a841f28139008e2a7c4a24351886226921a2c4151a7d0cbe0c684fe81f306344f4404d81f21d2419481d9009a07c217dc5b706320e62033c3bf00cd072600281c103320722168c25505550a9e2ba83790665066e153808b025903362d588ae80eb01d40d480cd00ea0b4417d8c1b0006066c0c58ba716aa23a217dcddd03350b461568074819b01d415681a90586048c2008df1112610c455f8193000603320c7c3f5132d04d6224896908d605a2088c9e7000d033647280a911d101d606682e110d222bc1338074819b22bc43482c311da04d41618267154d0316088854b0a8e17143054075955e)) (q (ReplayFast.packedGroup 6 0xcca041c247032e12941fa8a7c80f30004044853e80eb00041358335129a06e402b8a870c66142c0f94071815e2414057818d09262ac447a406791a62324482406598560cb2031c001066a08bc231401b80020cd42238dd908c5002e29c80018036002c00080a9169e01d200dc01b00b2002c0008b4f0151014616480bb1a9500863c2855d00a209dc5e5400b8002002c0918907003603c4000800b02460084032405988622422023c80d11e23024166866d04c622f2010c00b0002077409188950016070424c800101c6048c40688f10d62011c2d2805915722cac1ab88fd0bde18045f0823b16c610ac20788f505e61d4449d82fd0f4e2b54042400b80020ec4054800100ce001c041844703ba01c400086b1008e1bc45d3818b155e2fcc60c8063190a31345f882c7004224742ae852300160a2c5ed4071800e019c000808303ba1ac402385a5089a111c03c86cb003623c440688fd11ea015c06c8099086a018c6428c4d0ea235743ca80b11276071c203882500e209f421287c88163000435880470b4a073c07080710165026602b80470b4a000428e81e315a635f432081d9060e217c18087c309a60262041c00100ce3854003806700020774023801b055232140418ba7155e235440480c08107001c033800103ba011c0588353035a31340318c8500f2006c478880d086a02e404180db01c224ea05cc0470a3a001c03380010d62006c21a880d11e231340318c850d9606b4210841b05fa0f94238869f039e0a2449d40b397a22fe43d94083920a203447886cb0d62020c3ee8d5d11fa18cc26b81c517a20582058c00700ce00040ee804700360aa46428063189a02c45f98c19174e2abc16380de8163000403380470d62001c6268063190a006c0ee82a900f21b2c47a88d311e21d443de8057101a16942ed8421083623f417e83e501b20d24412893b015b02b451940a9803603c203cc04700ce327c0004067800201d4032c909003610c201bc8fd174e238200dc0bf0036011c01b800100f207341d681dc803700dc00080650cc618f402385f9003601e40e6826b024a02a40f78dc7007a03ba00dc07900ce011c01b80011b7e01d448488f1101a23d447e801b038205a4370813480f3000403a889480cf011c0328037000236fc0e686630c7a1ac42fc84cd1512080c31f8a3900ce2ea200dc03704d6011c0e6800100ca198c31e85f9018e006c1928783030a152c1b781f90d2202c4185878f0c7e30245b78205030208a2033c6910d3210a41738b78806f02fc01b800100ea08b201bc0bf006e000403a8904806f02e401b8b4f000100de05c80b3031a0194000807500f2011c478880d006e22542d28a330656061424080c50b66035447a867100ce041c12e8269057a2dbc38a40d58002063402384810b4a28cc40681c10672055c47e80f90a4612440eb8464818b16940c28d8f1426181423b81d705622a840ec8c5080f30004200812311e202e40328047016601e444a40b9817202fe0238a1b000102e60008075034102ce0ee800080cb0ec4000401b8912181400d400f848e003a024c6d1109900fe07681030b9900a6073813280370c243b24001800e00a400080470166006c098804918560734562880d11e224145fe80b903822f240c680a3017e1c1c23d895f0b82097c01f8d8f14261814032824901c2036c08b8743028e088c33840bf817207040e685a5158a179c0c7850c81732ff448288f1101a07342d28ac51792038c5598073091a2a9447a88fd061208f405180d500ca095440d80b9056e09ec1b94065831a092403240798b4a07340718aa506121234559818d17a22edc06a824a803702cc0148ac50002011c4838005038204dc03c81a913620ab411a80c5022a0fcc57f80bf0e0e32344b0827b00360abc23c8285025502fe56283f315fe08d403c89b108621bbc382825f027214d415582b702f2373c04d894b017e112420e85df069e03f414c4115808e163c5628431039a000408a87070466323208ac235158a1bbc08a825f050a0aaa062cac5120e066403c84311362099c09e80c4826f241c000802904ea06ba098c4310051045656286ef09de097c15b40c5849e0b4205cc2550b0a2aa2059c0f5005101e612889b0807f2b14127803f066e0adc0bc846309dd00a6003800100f224240598d71016601e4014890900020664499883f008e26dc5198235154e07f417482e317e6302c5ff82bd08ea1c7c2ae87a50fca02e40e381ed02621d1a05cc5a5033228cc00280b9020e03142488be4820f015c5a382b0817316945ff899f0aba2a2464087830a8a041c3a340b380f200a4059890880f300a403c80b9015e0002083c68d0d32045444e40b9805201e4059c001185603c203cc047000200e448384930b4a06ec035caef086900a6424802910d1017e35583f314e100a64278001008e21443fc88670b4a017c01480f0802f107c3ac80168053124c0c98c1b189a15241748c4719b209843d9815f1272051c014806a80b3126407188a8807f093c120829f0555005625784a51699003e1208b4c801b04a4476400981722122000c00700f20004006800913ce0492004c00d024a000403c80090102056c5d789b28013011c00a800d024a000402c807908622ebc4d9816b131e002412f8225001e02ca004c00d00f200042188125175e) (ReplayFast.packedGroup 6 0x6ec0f683e5003a06a40de8003003616cc07a800900fa0174478880d008e02040328707005a017c1b1844f0a1e02f41f1404781c6103417e82ff05362f4420584851812075c0634043800a010c0d4401d800a06ec0f683e5030a060400e811505fa005c0e0811b01e9010e00b81c1037607b41f28b8b01e900760d48005802e004c0028043002e070424c8047003a0d5c29e855100c629a2023c017000a00240a881a702120aa400b804b0381010e00b81c1063a004a002c043002e07040098009008e00741ab806700fa01d4002827510a2015203ac017001200741ab807d0b5616cc0c2884f01e2015c02d833f119235d431988d303aa0bd41894067802e010c0238013003a0d5c0e0806700da001442886f70da221341c782a880db03c44648588808f005c00981c1030a122c67b8b0b05fa04ba021c6b1002e03ec0e0801303ba23c440686cb008601b403e85af00ae01d41ab8a4d01e2232402d89650bfa1fd40a98143080e120c49d804701ba0a6a03ac5af0d9616cc0c28089017608840ea8577064e008417e811480db005c0098067035501562d582e103fa24842e4809702b21d741b787790f1201540ce40678bce06ba032c1bb01c227ca031c0e31261010e12b8894803b061412a808902b6018c1ee816100860072031c063030a09540ad81b902ed018e127818504aa056c153405f8b720fe4079404b891a005c0c28cf71616179c2fe82fd06ae022406a40418f4a040a018ccb1038100b60dd80e1022e077a00bc031005a005c497885105da0bbc0428179121a006c5b98896805b00c4016403585da0bbc010890c805b00d4497893310a201040fc802c8083055407888f11256062c0fe8896806b005c018c5b30376061401880e1022e033c0ef4031837607b40c78190805b0bb417781a3121a225c010c5af16e5006e58d88ab16360eca00bc01b030a16cc484802d010a00c40bc8021136622bc13a89b7129a0334434805710a607cc03a81d5002e01040e1402d921200b44d988af006a0774006c8531762003201ac8af121221a45d780f0805b06140448155013e01e40fb8a61115e07b46458bb111d9006e00d8031010a16cc0c2802d03ca070c01a804b120e22b443389b106e22ebc020404b830a00c40f28035010a05e4200804b10921fe443282f70296213a025c5b303ca06140e18031006a0214032804102f2001c0998b1b00b6018c0df8633014e0cfc48240418186176c09481bf04f20a7c1094035847e007a018c185048e1342016c01b010a05e40168907115a219c4d8894b04ea00c402589e5002d00c604285b3030a03c4018808300430514010801e8063124c408402d803602140bc8401005a21243fc886505ee213c0a582a901e21a5c426402d810a017c0328017030a16cc041808502f204cc117806302e626ac1fb819114c20364016829f122a0c4c151812c805b0dcc01883a705a600d4108819b0081005e0c285b30106030c094806714c203640c285b30106030c03386a902f2176c1998017027201b40e2829f0afe079c146809b054600b200bc0d9006a010405b808b002d019e0f6841f048204fa032c179000e01c4032405f810a16cc0c280f10132020c00f8123004309040c88130803f04fc1b980e7018d006e0b785b3030a00840f281c3003e07e4581806708f60834105801b057206fa00fc1e503ba05e416285b3030a03c409e80a1047e026415c801f037e017c2528363088e03fc05e809a804307740b7802100ce04a40538c951209019e03384db192a23a2010c1dd02de05e4365818501e2026401089db039900860ee83b1000e2c6c35886cb05521bdc5818c4d0bce11ec24d88390bb60ccc03b85c1026a2ebc40688d311ea015c0104077830a031c06f85b306e60d6450182910afe0ae4129808d049a01dc118409982f201c203cc155011216cc0c281e50d8a070c03c81b10ca60264109416f8356179c0b741f9876207740038b4f00c907de06c811480030d1400041f1941a00020f7c2fb000107b62908000813f027c00040e581ca0002030c061000105160a2800082030404000406f80de00020dfc1bf0001058e0b18000811f023c00040a1814200020f5cd4f0001075e1598000839f0b7400041cd9aa600020e4c3d90001006600c8000825f04bc00041c79a1e00020e2c3ab000103ce0ff80008017002c0794191832200020ddc39b000106e61498000836b172c00041b193360002021c043000106be3bf8000835b27dc00041a594ca00020d1c7810001063e4938000830b0cd4000415582aa00020c0c5b1000105e632e800082eb0ed40004089811200020b7c80f000105b6005835482d334fc000416187a600020afc1b10001055e1ef8000829327e400041479702000209fcd19000104f61dc800082732adc00041379452000209ac00b0ac104c648780008257183c0004123870a000208bc615000104562ab8000820f16dc000410380160c3a07ec00b062103be30e800081cf0db400040e18c4e000206fc31f00010366191800081ab154c00040c78ab20002062c55b000103062978000817f14b400040bb86fe000205cc3cb000102ce30d800081630c5400040a986320002010cbcf142e2724626849b0bd602cc3a8813f00420b2c087409987ea37aa042c001049e0cd40448255013e05dc2ba84630cba))) (q (q (ReplayFast.packedGroup 6 0x23c404888f501960bc447e400b80b2213c00581c10f360032005c0050012241c00085910cc61acc42780030802225400e809111ea0114065805702ae072447e8d7d186e2e8c19482fd070e115412383f5032e12940408305022a002c06b802303e1007605481b5089a006444c801e8023000c4ff8065037600043318907004e045c11a807906e5003600081a900da2422004c005120e00042c886b3109e23c40018009038200840c680e300e6270c2468ab1176e042c090807f065d0026002884f0002000c010818d112a002411a800d07e6058c04888f51542015c01f810e801b1a3c484818d1466270c40688f111fa270429180a3000a07ec124893a8003001448289070d66213c40688f10006003400081c1005208b400880e30932007403e80910b2e2ae40498a21047a0534029840f0056102c30385f307ca1a643a8844501da0434085833d02fa15942b482430ab900760e08499109e038c001815b07ba2ae40498235029a112c0ca4011800a2414001802902b600040e0800d046a004403e809105d600940a0801d0062145452183e107ae31644e6837280630b54172401d84be090415f40118006056c1ee801d002203bc0958373048e065c15f851504da050200ec3dd020e056c0e7867f04be09b414180b500622e8c16b801c8063065c16d402980020704482884f0042038c3cd8909016622545598a0b11ea0bf408380c480432f2401c4001800a00344828907109e000c000803100c2024447a80cb11fa0ca4019889500420bf4014806901de04ac53983728053001403088f500060244065889511fa056c0028003018e146c01481e080670014001884f120e2414018815b00c223d404880cb11fa08d419480c3112a008417e841f08421aac1f286a9035a19a426280c70cee0ada018c003001a0004484884f006600c2000c90503762ff40598137010e257c11a8001028d00ce0028907112a16640c68401120a23c42498aed189e28cc37e86cd0bce181c61d875100161f4401988f500ae35f403f810e8067041c05480c48063241c0018033120a2ff41678136801b03c44828907109e23c40018895001a0704018822d02b60e7429e809311a608f40a6822f02e60aba018c0050d66038c2cc818d156600da006c005112a03c448280b9120e213c0018009045a056c030816b11ea23f4194802105fa057c154801706fa234a004c0f100d60162001c1dd0006002400680a7000a0034004800303ba0ec4478880d120a18ec2c88895192a016c48480470062070407181d117a21fd4339866d009617b401d8a910536173c5f481db04e100ee00283cd040e1ef420584850ea100c600283b10b2218ec0eb80278376009c1b4400d8006002400681dd031600c41748275000d00c617182c302090036004800303ba23c44068905112a00340e080310862004a018c0050762010c0e58638801b0014482843112121b2c0068bbb098a00c405481b5089a023c00c821906a500c600283b10b22203435b809111ea117c03388fc801b0014482863b013a01c40b188fc8013000c0ee80f10062053c0d4803b00120034457403b83ba000c078803100ba06a44d988ab157e066401680888063241444a805b0342002600283b10b2218ec19f400383ba198c00181c101f600c4116879b000a0ec400181c101f6198c018822d00121b2c40688f103ba03c409485890dd60574124817b07f61d241f580dd081a2a7c0204031800a000c07d88f1076207040ee86b700121664018818d1566038c01bc48d00e628cc21b803b021500c600180310352004a018c0310007198c0ee8085000601dc01b807501162ec447689e70251022e04581dc806f01dc0ee808500c200dc0d586070112062c55f8aaf189a0ba45f888970191022600283b103ba1af40d5860718ca2c0c3658ca31c2a100435b85db025201ec55f803517e62ec40b888d901a2238203dc005112e226c03d88a2806f01dc0ee808500c203c400283b11606126c62681ab03162fc45578ba71c2a0aa42ed8007006e236446a8ddb03ea247203bc0050762077404280610006100433186b711e2242447a8597112a015c0448b0308f6176c47e83291afa15ac6f080771251022600283b1010a000c484806111ea23c433180f1086a2c0c0d58c4d06fa126c09a85db03ea23f2042c0850112023404b81a9013335c4003409783ba066404acabf115d02360ee80850112022e0788ba7154d022604281dd0762242421881a90112009c09b4089837611ec4af80f9017e367447e408583ba02140cc80af17e203c461588970365021637880948103129423c4079800a0e0412c4077870e3194626875d00161eec056407586ee22aa033c00500ae18ec6e18329186e017c61c83050c620f0201ac03510a1014e0c4805280c70bf433e405f800a19a434c81e080ab034c20c404b836e17fa023c0050b2218ec359818d1b862fc40e586728083074c02086ea8087001424c86cb16f60cec59581650bd617ec071839d043900b622680c302e9007605883a880371a9c05f81de802f107c352841f0d561aa41fa8a61039a039407381de800b005c002834d12fd001600e80050086000c00d8017037a06a40dd81ed07ca07040c280f5001201f402e80e311e220340238081005a11ec0558ab9053e0de4049402d808600140c280170382) (ReplayFast.packedGroup 5 0x2409287f910a210043598003001a0fa4632886500c2024442a80cb0b2e21740088c4d10922afc5a98ddb02fe006c37c849b118a29bc122805e8023001400580090002049442884010ff200341f4886500c2215400180910196217419485970d6631941c488490df22afc5a9869302b2029417c8876801b001400086b30012002c09287f910a2000c00e80f10122215462680cb10ba0ca44248ddb001a05fc008863104c9004600283290b2e1acc0b686930d9a078c3ab81db0db50036002800b0012049400086b301e2007442a85971092000c04880cb10ba0ca4626885103fa05b41548048801700040058111000a0004004800b0316000c00e8431001a253441f80910196263c45782a911da00140fe80570652165c1748bff04e6302c6be819f068d003600280030012007404880cb0002002c0c586b305d22abc5f882370d7a0aa4011800d006a28cc02b827300222a7a006c005189a225c44988a3133e285c4e4826509360032011c0050d7a00040c586b305d22abc11b8c4d17e2000c486889b11b225045d78a3304e6267c50b8523062e11d424d8749083207642b3400d83ea04d2005c0090802030c078802d025206a42ed800d129a23b44c7800b115d008600282df057a044a005c00500ae000413383290b2e20fc0058bff12261e9408c8d7d068e0e1c07e400d800a00040788009018604a4001802d0bb610043598c650d7a003401a8267157e2d4c08c8bf30306008402b8dbd0b9e03a4203803d1226246438f8749082e006c3c6828913921be4100811d1285008600286b317e62afc632881911b2250436889c917fe092437c86070f861d2c09d400d800a1af4359807b142e224a004c00d000200241f8800d001210c44348aef126100360048001013200042188009015e00344a680050002165c0c982e3157608dc0578933107e1acc457805715e62fcc51980118ea6043c06d84750eda0132006c43100120004057819303de26cc11580008013002400681a910d1003600280090ff22144078800108021acc00183e910ca003442a8c4f0b2e31944248abf188e2d4c0c3801b0df211ec03180108037001434986d105f2105a008c0050002061c3fc8851091e13ec275874d0f660d0c1a487690eda1dd45ff82f90652013c08f869b0d3203dc0758054801b02a40838149034a06b4028841e801702540004009800206640788abf000d00060008663109e000c004800d001607040718a69121206ec4ff8065002201e45d1801b022e1e4c3834011800608d2005c00b001a0024000884f0006004448485fd0dee1bf434a847b0936008422681748043001448385910d66)) (q (ReplayFast.packedGroup 4 0x5e0068003048e0fd40cb8083002e020406c812703e1005600280030012004c4a5800d0122032c4c68007046a015c000800b04ce01bc67389b1002a00660c58020802f00341fa84a5083d00560028003046a0ca40068009018604a400a81eb001e1aac56580c6801f0024001841f01be003c0b44015800a00340618003046a002c0048381048e0fd40cb81c7083e0204012821501b2049c0f4810080270024000800b001a018401688531361004602e8866801b002443380010012002c61588ac80170024000886701e222b400580030012219c000805d001a08d405c8011018204f4041800f003e097c1044011801a0004004886700ba004400c8015002d004600280030012219c000805d001a00744a588ad0122032c4c6805700de0bf46be400d80120aa4475843102ce26da005cbaf13610026004800100ba002c07a801280170014000800900ba1fe40e086b3000600344248599157e2d4c0ac800b13b2376c00d400b8012000402e8849001a2afc0bd801116a605640e081d310a21724632836f0f3a1d743bc800b0006085c0ce4011852e1b440ae400d801203c4000805d038214f4498400b800a0004359800900ba1fe442881c1000618342458403109a2c2c5a2802f055201042cb8cb910922afc5a981870035002600280010016) (q (ReplayFast.packedGroup 1 0x252c00a800b000209bc0018007046a006400280030012004c4a5800d0122032c4c68007046a0054331804500ae164c19480c3002e003c0d68acb0841) (ReplayFast.packedGroup 0 0x80090022002443380090026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462740 : (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) p2462740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  intro h44 h58 h64 h90 h91 h92 h94 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u30 := (R u94 Z1500 94)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3899 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1046 u5 5),Z2117,Z2770⟩,⟨⟨(R u7 Z311 7),Z3972,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1224,Z2333,Z2907⟩,⟨⟨(R Z541 u76 76),(R Z4073 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,Z1724,(R (R (R Z2460 u44 44) u64 64) u176 176),(R u94 Z3199 94)⟩,⟨⟨Z762,Z4138,Z762,Z762⟩,(R u101 Z1901 101),Z2644,Z3489⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3920,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1089,(R (R Z2169 u74 74) u122 122),Z2793⟩,⟨⟨(R u7 Z336 7),(R Z3990 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1472 u30 30) u157 157),Z2354,(R u121 Z2935 121)⟩,⟨⟨(R Z625 u5 5),Z4090,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1756,(R u57 Z2497 57),Z3251⟩,⟨⟨Z788,Z4154,Z788,Z788⟩,(R u101 Z1937 101),Z2660,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3936,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1146 7),Z2220,Z2817⟩,⟨⟨Z386,Z4008,Z386,Z386⟩,Z1556,Z2378,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z667,Z4106,Z667,Z667⟩,Z1834,Z2560,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u65 Z853 65),Z2023,Z2700,Z3696⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z3954 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,Z1187,(R u37 Z2290 37),Z2858⟩,⟨⟨Z451,Z4057,Z451,Z451⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2411,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z722 7),Z4122,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1870,Z2607,Z3385⟩,⟨(R Z943 u27 27),Z2057,(R u101 Z2745 101),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3907,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1056,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2776⟩,⟨⟨(R u71 Z319 71),Z3976,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1254 57),Z2340,Z2911⟩,⟨⟨Z557,(R Z4077 u96 96),Z557,Z557⟩,Z1729,Z2466,Z3211⟩,⟨⟨Z769,Z4142,Z769,Z769⟩,(R u37 Z1907 37),Z2648,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3924,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1099 u150 150),(R (R Z2191 u44 44) u171 171),Z2797⟩,⟨⟨(R u7 Z341 7),(R Z3994 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 (R u90 Z1531 90) 94),Z2359,(R u121 Z2940 121)⟩,⟨⟨Z635,Z4094,Z635,Z635⟩,Z1773,Z2511,Z3259⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4158,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,Z1957,Z2664,Z3645⟩⟩,⟨⟨⟨Z141,(R (R Z3940 u76 76) u84 84),Z141,Z141⟩,(R u71 Z1161 71),Z2251,Z2830⟩,⟨⟨(R u1 Z395 1),Z4012,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1568,Z2385,Z3105⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4110,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R (R Z1844 u44 44) u164 164),(R (R Z2566 u58 58) u178 178),Z3321⟩,⟨Z871,Z2030,(R u37 Z2712 37),Z3743⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3958 u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1194,(R u101 Z2304 101),Z2875⟩,⟨⟨(R Z465 u26 26),Z4061,(R Z465 u26 26),(R Z465 u26 26)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2420,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z736 71),(R Z4126 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 Z1879 37),(R Z2618 u179 179),Z3415⟩,⟨(R Z966 u84 84),(R u57 Z2070 57),Z2754,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1072 u69 69),Z2144,Z2781⟩,⟨⟨(R u71 Z327 71),(R Z3980 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 (R u91 Z1375 91) 92),Z2344,(R u57 Z2922 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4082,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1737,Z2483,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨Z773,Z4146,Z773,Z773⟩,(R u37 Z1912 37),Z2652,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1125 u82 82),(R (R Z2195 u44 44) u171 171),Z2804⟩,⟨⟨(R Z360 u136 136),(R Z3998 u84 84),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u94 Z1535 94),Z2367,(R u57 Z3000 57)⟩,⟨⟨(R Z651 u69 69),(R Z4098 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1799,(R u121 Z2525 121),Z3263⟩,⟨⟨(R u1 Z817 1),(R Z4162 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 (R u7 Z1973 7) 37),Z2674,Z3663⟩⟩,⟨⟨⟨Z158,(R Z3946 u76 76),Z158,Z158⟩,(R u71 Z1169 71),(R (R Z2274 u76 76) u124 124),Z2837⟩,⟨⟨(R u1 Z402 1),Z4016,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1579 u27 27),Z2392,(R u57 Z3112 57)⟩,⟨⟨(R Z700 u74 74),Z4114,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1855,Z2579,Z3328⟩,⟨Z883,Z2035,(R Z2722 u181 181),Z3752⟩⟩,⟨⟨⟨Z287,Z3964,Z287,Z287⟩,Z1198,(R u101 Z2316 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z497,(R Z4065 u96 96),Z497,Z497⟩,(R u37 (R u1 Z1677 1) 37),Z2432,Z3158⟩,⟨⟨(R u71 Z745 71),Z4130,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 Z1889 101),Z2627,Z3430⟩,⟨(R (R Z994 u28 28) u148 148),Z2086,Z2760,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R Z2164 u122 122),Z2788⟩,⟨⟨(R u71 Z332 71),(R Z3986 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1468 u30 30) u157 157),Z2348,(R u57 Z2926 57)⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,Z1752,Z2487,Z3239⟩,⟨⟨Z777,(R Z4150 u124 124),Z777,Z777⟩,(R u101 Z1932 101),Z2656,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3932,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1139 7),Z2214,Z2810⟩,⟨⟨(R u71 Z366 71),Z4004,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u94 Z1546 94),Z2371,(R u57 Z3011 57)⟩,⟨⟨Z659,Z4102,Z659,Z659⟩,Z1818,Z2541,Z3304⟩,⟨⟨(R u1 Z825 1),(R Z4166 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u101 (R u71 Z1999 71) 101),(R (R Z2695 u84 84) u124 124),Z3670⟩⟩,⟨⟨⟨Z163,(R Z3950 u76 76),Z163,Z163⟩,(R u71 Z1175 71),(R u37 Z2281 37),Z2847⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4053,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R u91 Z1598 91),Z2404,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z713 7),Z4118,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1865,(R (R Z2592 u82 82) u122 122),Z3373⟩,⟨Z921,Z2052,(R u101 Z2736 101),Z3757⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3968,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1202,Z2325,Z2888⟩,⟨⟨(R Z519 u27 27),(R Z4069 u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,(R u101 (R u65 Z1703 65) 101),Z2439,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z751 71),Z4134,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 Z1895 101),Z2639,Z3469⟩,⟨Z1028,(R u121 Z2102 121),Z2766,(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3900 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1047 u5 5),Z2124,Z2771⟩,⟨⟨(R u7 Z315 7),Z3973,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1229 u84 84) u96 96),Z2335,Z2908⟩,⟨⟨Z547,(R Z4074 u96 96),Z547,Z547⟩,Z1726,(R (R (R Z2461 u44 44) u64 64) u176 176),(R u94 Z3200 94)⟩,⟨⟨Z764,Z4139,Z764,Z764⟩,(R u101 (R Z1904 u69 69) 101),Z2645,Z3491⟩⟩,⟨⟨⟨Z35,Z3921,Z35,Z35⟩,Z1092,Z2170,Z2794⟩,⟨⟨(R u7 Z338 7),(R Z3991 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1473 u157 157),Z2355,(R u121 Z2936 121)⟩,⟨⟨Z626,Z4091,Z626,Z626⟩,Z1758,(R u57 Z2499 57),Z3253⟩,⟨⟨Z799,(R Z4155 u124 124),Z799,Z799⟩,(R u101 Z1938 101),Z2661,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3937,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1148 7),Z2221,Z2821⟩,⟨⟨Z387,Z4009,Z387,Z387⟩,Z1557,Z2381,(R u121 Z3039 121)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4107,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R (R Z1839 u44 44) u164 164),(R (R Z2562 u58 58) u178 178),Z3317⟩,⟨(R (R Z859 u82 82) u89 89),Z2025,(R u37 Z2703 37),Z3699⟩⟩,⟨⟨⟨Z261,(R Z3955 u76 76),Z261,Z261⟩,Z1189,(R u37 Z2291 37),Z2859⟩,⟨⟨Z453,Z4058,Z453,Z453⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2414,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z723 7),Z4123,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 Z1873 37),Z2613,Z3386⟩,⟨(R u91 Z954 91),Z2060,(R u101 Z2746 101),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3908,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1060,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2777⟩,⟨⟨(R u71 Z320 71),(R Z3977 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1256 u26 26) u27 27),Z2341,(R u57 Z2919 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4078 u96 96),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1732,Z2467,Z3226⟩,⟨⟨Z770,Z4143,Z770,Z770⟩,(R u37 Z1908 37),Z2649,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3925,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1100 u30 30) u150 150),(R (R Z2192 u44 44) u171 171),Z2798⟩,⟨⟨(R u7 Z342 7),(R Z3995 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 (R u90 Z1532 90) 94),Z2361,(R u121 Z2942 121)⟩,⟨⟨(R Z646 u69 69),Z4095,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1787,(R u121 Z2516 121),Z3260⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4159 u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z1958,Z2665,Z3647⟩⟩,⟨⟨⟨Z155,(R Z3941 u76 76),Z155,Z155⟩,(R u71 Z1163 71),Z2254,Z2832⟩,⟨⟨(R u1 Z396 1),Z4013,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1569,Z2386,(R u57 Z3106 57)⟩,⟨⟨(R u94 Z681 94),(R Z4111 u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,Z1845,(R (R Z2567 u58 58) u178 178),Z3322⟩,⟨Z876,Z2031,(R u37 Z2714 37),Z3745⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3959 u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1195,(R u101 Z2307 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z466 u26 26),(R Z4062 u124 124),(R Z466 u26 26),(R Z466 u26 26)⟩,Z1659,Z2424,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z739 71),(R Z4127 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 Z1880 37),(R Z2619 u179 179),Z3424⟩,⟨Z976,(R u57 Z2074 57),Z2755,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3912,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1073 u69 69),Z2145,Z2783⟩,⟨⟨(R u71 Z328 71),(R Z3983 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u91 Z1384 91),Z2345,(R u57 Z2923 57)⟩,⟨⟨Z599,Z4083,Z599,Z599⟩,Z1749,Z2484,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨Z774,Z4147,Z774,Z774⟩,(R u37 Z1913 37),Z2653,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,Z2203,Z2806⟩,⟨⟨(R u71 Z362 71),Z4001,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u94 (R u90 Z1543 90) 94),Z2368,(R u57 Z3001 57)⟩,⟨⟨Z652,Z4099,Z652,Z652⟩,Z1813,(R u121 Z2529 121),Z3292⟩,⟨⟨(R u1 Z819 1),Z4163,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u37 (R u7 Z1974 7) 37),Z2676,Z3665⟩⟩,⟨⟨⟨Z159,(R Z3947 u76 76),Z159,Z159⟩,(R u71 Z1171 71),(R (R Z2275 u76 76) u124 124),Z2839⟩,⟨⟨(R Z410 u137 137),(R Z4050 u96 96),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u91 Z1590 91),Z2394,(R u57 Z3116 57)⟩,⟨⟨Z705,Z4115,Z705,Z705⟩,Z1858,(R Z2588 u122 122),Z3351⟩,⟨(R Z889 u26 26),Z2049,(R u101 Z2729 101),Z3753⟩⟩,⟨⟨⟨Z288,(R Z3965 u96 96),Z288,Z288⟩,Z1199,(R u101 Z2317 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z500,(R Z4066 u96 96),Z500,Z500⟩,(R u37 (R u1 Z1678 1) 37),Z2434,Z3166⟩,⟨⟨(R u71 Z746 71),Z4131,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 Z1890 101),Z2632,Z3443⟩,⟨(R (R Z995 u28 28) u148 148),(R u121 Z2093 121),Z2762,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1080,(R (R Z2166 u74 74) u122 122),Z2790⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3987 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1469 u30 30) u157 157),Z2349,(R u57 Z2927 57)⟩,⟨⟨(R Z620 u5 5),Z4087,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1753,Z2488,Z3240⟩,⟨⟨Z778,Z4151,Z778,Z778⟩,(R u101 Z1933 101),Z2657,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3933 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1141 7),Z2217,Z2811⟩,⟨⟨(R u71 Z368 71),Z4005,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u94 Z1550 94) u96 96),Z2372,(R u57 Z3013 57)⟩,⟨⟨Z661,Z4103,Z661,Z661⟩,Z1819,Z2547,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u1 Z830 1),Z4167,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u101 (R u71 Z2000 71) 101),(R (R Z2697 u84 84) u124 124),Z3689⟩⟩,⟨⟨⟨Z164,(R Z3951 u76 76),Z164,Z164⟩,Z1182,(R u37 Z2284 37),Z2850⟩,⟨⟨Z441,Z4054,Z441,Z441⟩,(R Z1603 u96 96),Z2406,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z714 7),Z4119,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1866,(R (R Z2593 u82 82) u122 122),Z3380⟩,⟨Z924,Z2053,(R u101 Z2738 101),Z3767⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3969,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1205,Z2329,Z2891⟩,⟨⟨(R u91 Z531 91),(R Z4070 u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u101 (R u65 Z1704 65) 101),Z2450,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z758,Z4135,Z758,Z758⟩,(R u101 Z1896 101),Z2641,Z3472⟩,⟨Z1032,(R u121 Z2106 121),Z2767,(R Z3896 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3901,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1049 u5 5),Z2126,Z2772⟩,⟨⟨(R u7 Z316 7),Z3974,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1233 u84 84) u96 96),Z2336,Z2909⟩,⟨⟨Z548,(R Z4075 u96 96),Z548,Z548⟩,Z1727,Z2462,(R u94 Z3204 94)⟩,⟨⟨Z765,Z4140,Z765,Z765⟩,Z1905,Z2646,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3922,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1097 u30 30) u150 150),Z2183,Z2795⟩,⟨⟨(R u7 Z339 7),(R Z3992 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 Z1475 94),Z2356,(R u121 Z2937 121)⟩,⟨⟨Z629,Z4092,Z629,Z629⟩,Z1761,(R u57 Z2503 57),Z3257⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4156,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R u101 Z1939 101),Z2662,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3938,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1149 7),Z2222,Z2824⟩,⟨⟨(R u1 Z389 1),Z4010,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1562,Z2382,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4108,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R (R Z1842 u44 44) u164 164),(R (R Z2563 u58 58) u178 178),Z3318⟩,⟨Z865,Z2028,(R u37 Z2706 37),Z3704⟩⟩,⟨⟨⟨Z264,(R Z3956 u76 76),Z264,Z264⟩,Z1191,(R u37 Z2294 37),Z2863⟩,⟨⟨Z455,Z4059,Z455,Z455⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2415,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z725 7),Z4124,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u37 Z1875 37),(R Z2615 u179 179),Z3388⟩,⟨(R u91 Z958 91),Z2064,Z2748,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3909 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1067,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2778⟩,⟨⟨(R u71 Z321 71),Z3978,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 (R u91 Z1372 91) 92),Z2342,(R u57 Z2920 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4079,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1734,Z2469,Z3231⟩,⟨⟨Z771,(R Z4144 u124 124),Z771,Z771⟩,(R u37 Z1910 37),Z2650,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1101 u30 30) u150 150),(R (R Z2193 u44 44) u171 171),Z2799⟩,⟨⟨(R u7 Z343 7),(R (R Z3996 u84 84) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 (R u90 Z1533 90) 94),Z2362,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R Z647 u69 69),Z4096,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1788,(R u121 Z2519 121),Z3261⟩,⟨⟨Z811,Z4160,Z811,Z811⟩,(R u37 (R u7 Z1962 7) 37),Z2666,Z3651⟩⟩,⟨⟨⟨Z156,(R Z3944 u76 76),Z156,Z156⟩,(R u71 Z1165 71),Z2260,Z2833⟩,⟨⟨(R u1 Z398 1),(R Z4014 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1574 u27 27),Z2388,(R u57 Z3110 57)⟩,⟨⟨(R u94 Z686 94),Z4112,(R u94 Z686 94),(R u94 Z686 94)⟩,Z1846,Z2570,Z3324⟩,⟨Z877,Z2033,(R u37 Z2716 37),Z3746⟩⟩,⟨⟨⟨Z284,(R Z3960 u84 84),Z284,Z284⟩,Z1196,(R u101 Z2310 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z493,Z4063,Z493,Z493⟩,(R u37 (R u1 Z1666 1) 37),Z2427,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z740 71),Z4128,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 Z1885 37),Z2621,Z3425⟩,⟨Z982,(R u57 Z2076 57),Z2757,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3913,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1074 u69 69),Z2148,Z2784⟩,⟨⟨(R u71 Z330 71),(R (R Z3984 u84 84) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 (R Z1393 u89 89) 91),Z2346,(R u57 Z2924 57)⟩,⟨⟨Z605,Z4084,Z605,Z605⟩,Z1750,Z2485,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z775,Z4148,Z775,Z775⟩,(R u37 Z1915 37),Z2654,Z3546⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3930,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,(R u7 Z1135 7),Z2205,Z2807⟩,⟨⟨(R u71 Z363 71),(R Z4002 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u94 (R u90 Z1544 90) 94),Z2369,(R u57 Z3002 57)⟩,⟨⟨Z653,Z4100,Z653,Z653⟩,Z1814,(R u121 Z2532 121),Z3293⟩,⟨⟨(R u1 Z821 1),Z4164,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u101 (R u71 Z1988 71) 101),Z2679,Z3666⟩⟩,⟨⟨⟨Z160,(R Z3948 u76 76),Z160,Z160⟩,(R u71 Z1172 71),Z2276,Z2841⟩,⟨⟨(R u65 Z424 65),Z4051,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u91 Z1592 91),Z2395,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z707 7),Z4116,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1859,(R (R Z2589 u82 82) u122 122),Z3353⟩,⟨Z917,Z2050,(R u101 Z2732 101),Z3754⟩⟩,⟨⟨⟨Z293,Z3966,Z293,Z293⟩,Z1200,(R u101 Z2320 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z514 u27 27),(R Z4067 u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u101 (R u65 Z1692 65) 101),Z2435,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z748 71),Z4132,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 Z1891 101),Z2633,Z3446⟩,⟨(R (R Z996 u28 28) u148 148),(R u121 Z2096 121),Z2764,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3918,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1083,(R (R Z2167 u74 74) u122 122),Z2791⟩,⟨⟨Z334,(R Z3988 u84 84),Z334,Z334⟩,(R (R Z1470 u30 30) u157 157),Z2351,(R u57 Z2928 57)⟩,⟨⟨(R Z621 u5 5),Z4088,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1754,(R u57 Z2490 57),Z3246⟩,⟨⟨Z780,Z4152,Z780,Z780⟩,(R u101 Z1934 101),Z2658,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3934 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1143 7),Z2218,Z2813⟩,⟨⟨(R u71 Z369 71),Z4006,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1553,Z2373,(R u121 Z3036 121)⟩,⟨⟨Z663,Z4104,Z663,Z663⟩,Z1822,Z2551,(R (R Z3313 u96 96) u124 124)⟩,⟨(R Z833 u145 145),Z2011,(R (R Z2698 u84 84) u124 124),Z3690⟩⟩,⟨⟨⟨Z180,(R Z3952 u76 76),Z180,Z180⟩,Z1183,(R u37 Z2285 37),Z2855⟩,⟨⟨Z444,Z4055,Z444,Z444⟩,Z1614,Z2408,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z716 7),Z4120,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1867,Z2594,Z3382⟩,⟨(R Z938 u27 27),Z2054,(R u101 Z2740 101),Z3769⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3970,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1206,Z2330,Z2896⟩,⟨⟨(R u91 Z535 91),(R Z4071 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1712,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z759,Z4136,Z759,Z759⟩,(R u101 Z1898 101),Z2642,Z3475⟩,⟨Z1034,(R u121 Z2109 121),Z2768,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3902,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1050,Z2135,Z2773⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3975,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1253 57),Z2339,Z2910⟩,⟨⟨Z551,(R (R Z4076 u96 96) u124 124),Z551,Z551⟩,Z1728,Z2463,(R Z3205 u122 122)⟩,⟨⟨Z768,Z4141,Z768,Z768⟩,(R u37 Z1906 37),Z2647,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1098 u30 30) u150 150),Z2188,Z2796⟩,⟨⟨(R u7 Z340 7),(R Z3993 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1499 u89 89),Z2358,(R u121 Z2939 121)⟩,⟨⟨Z632,Z4093,Z632,Z632⟩,Z1765,(R u57 Z2506 57),Z3258⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4157,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,(R u101 Z1941 101),Z2663,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3939 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1158 71),Z2250,Z2829⟩,⟨⟨(R u1 Z392 1),Z4011,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1563,Z2383,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4109,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R (R Z1843 u44 44) u164 164),(R (R Z2565 u58 58) u178 178),Z3319⟩,⟨Z868,Z2029,(R u37 Z2710 37),Z3742⟩⟩,⟨⟨⟨Z267,(R (R Z3957 u76 76) u124 124),Z267,Z267⟩,Z1193,(R Z2299 u173 173),Z2872⟩,⟨⟨Z458,Z4060,Z458,Z458⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2418,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z733 71),Z4125,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 Z1876 37),(R Z2616 u179 179),Z3390⟩,⟨(R u91 Z961 91),(R u57 Z2067 57),Z2753,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3910 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1070 u69 69),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2780⟩,⟨⟨(R u71 Z322 71),Z3979,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 (R u91 Z1373 91) 92),Z2343,(R u57 Z2921 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4080,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1735,Z2482,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z772,Z4145,Z772,Z772⟩,(R u37 Z1911 37),Z2651,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1102 u30 30) u150 150),(R (R Z2194 u44 44) u171 171),Z2803⟩,⟨⟨(R u7 Z344 7),(R Z3997 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 Z1534 94),Z2366,Z2999⟩,⟨⟨(R Z649 u69 69),(R Z4097 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1791,(R u121 Z2523 121),Z3262⟩,⟨⟨(R u1 Z814 1),Z4161,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u7 Z1971 7) 37),Z2667,Z3661⟩⟩,⟨⟨⟨Z157,(R (R Z3945 u76 76) u96 96),Z157,Z157⟩,(R u71 Z1167 71),(R (R Z2273 u76 76) u124 124),Z2834⟩,⟨⟨(R u1 Z401 1),Z4015,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1578 u27 27),Z2389,(R u57 Z3111 57)⟩,⟨⟨(R u94 Z694 94),Z4113,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1847,Z2573,Z3327⟩,⟨Z880,Z2034,(R u37 Z2719 37),Z3749⟩⟩,⟨⟨⟨Z286,Z3961,Z286,Z286⟩,Z1197,(R u101 Z2313 101),(R Z2882 u184 184)⟩,⟨⟨Z494,Z4064,Z494,Z494⟩,(R u37 (R u1 Z1672 1) 37),Z2430,Z3155⟩,⟨⟨(R u71 Z742 71),Z4129,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R Z1888 u5 5) 37),Z2624,Z3427⟩,⟨(R (R Z992 u28 28) u148 148),(R u57 Z2080 57),Z2758,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u69 69),Z2154,Z2786⟩,⟨⟨(R u71 Z331 71),(R Z3985 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1447,Z2347,(R u57 Z2925 57)⟩,⟨⟨Z609,Z4085,Z609,Z609⟩,Z1751,Z2486,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨Z776,Z4149,Z776,Z776⟩,(R Z1931 u166 166),Z2655,Z3555⟩⟩,⟨⟨⟨Z88,Z3931,Z88,Z88⟩,(R u7 Z1137 7),Z2211,Z2808⟩,⟨⟨(R u71 Z365 71),Z4003,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u94 (R u90 Z1545 90) 94),Z2370,(R u57 Z3010 57)⟩,⟨⟨Z656,Z4101,Z656,Z656⟩,Z1817,Z2537,Z3298⟩,⟨⟨(R u1 Z823 1),(R Z4165 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u71 Z1997 71) 101),Z2685,Z3668⟩⟩,⟨⟨⟨Z161,(R Z3949 u76 76),Z161,Z161⟩,(R u71 Z1174 71),(R u37 Z2278 37),Z2843⟩,⟨⟨(R u65 Z431 65),Z4052,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u91 Z1597 91),Z2401,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z710 7),Z4117,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1864,(R (R Z2591 u82 82) u122 122),Z3372⟩,⟨Z918,Z2051,(R u101 Z2734 101),Z3756⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3967,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1201,(R u101 Z2322 101),Z2886⟩,⟨⟨(R Z518 u27 27),(R Z4068 u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,(R u101 (R u65 Z1698 65) 101),Z2437,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z749 71),Z4133,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 Z1892 101),Z2636,Z3449⟩,⟨Z1025,(R u121 Z2100 121),Z2765,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3919,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1088,(R (R Z2168 u74 74) u122 122),Z2792⟩,⟨⟨(R u7 Z335 7),(R Z3989 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1471 u30 30) u157 157),Z2353,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R Z623 u5 5),Z4089,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1755,(R u57 Z2493 57),Z3247⟩,⟨⟨Z782,Z4153,Z782,Z782⟩,(R u101 Z1936 101),Z2659,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1145 7),Z2219,Z2815⟩,⟨⟨(R u71 Z370 71),Z4007,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1555,Z2374,(R u121 Z3037 121)⟩,⟨⟨Z665,Z4105,Z665,Z665⟩,Z1831,Z2553,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u65 Z849 65),Z2022,(R (R Z2699 u84 84) u124 124),Z3691⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z3953 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1184,(R u37 Z2287 37),Z2856⟩,⟨⟨Z447,Z4056,Z447,Z447⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2409,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z719 7),Z4121,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1869,Z2606,Z3384⟩,⟨(R Z942 u27 27),Z2055,(R u101 Z2742 101),Z3810⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3971,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1212,Z2332,Z2906⟩,⟨⟨(R u91 Z538 91),(R Z4072 u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,Z1723,(R (R (R Z2458 u44 44) u64 64) u176 176),(R u94 Z3188 94)⟩,⟨⟨Z761,(R Z4137 u124 124),Z761,Z761⟩,(R u101 Z1899 101),Z2643,Z3488⟩,⟨Z1041,Z2112,Z2769,Z3898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462740 ok2462740)
