import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1717823 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (lf 2886000675) (lf 106115489988768) (lf 68726792478765)) (node (node (lf 9887797112474236461060) (lf 10469802012) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560081976655523119240) (lf 15906513101) (lf 2089087)) (node (node (lf 85771907383428) (lf 13893058618) (lf 85771907383428) (lf 85771907383428)) (lf 106114751766697) (lf 15101272265) (lf 3227943)) (node (node (lf 121506840682645) (lf 17046683748) (lf 121506840682645) (lf 121506840682645)) (lf 103916399599773) (lf 1013431976446263456) (lf 3375445))) (node (node (node (lf 872488965) (lf 12482723847) (lf 872488965) (lf 872488965)) (lf 55528894308389) (lf 112163408068740) (lf 16040911023)) (node (node (lf 1302663) (lf 11275108392) (lf 1302663) (lf 1302663)) (lf 59926672416781) (lf 1958095) (lf 70927023841345)) (node (node (lf 100615985488019) (lf 12885917760) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 8389402717) (lf 3244337)) (node (lf 6375596059) (lf 34638576148527) (lf 13134568226422340206628) (lf 3277151))) (node (node (node (lf 13221798021) (lf 1106044) (lf 13221798021) (lf 13221798021)) (lf 30239724199971) (lf 119310502125705) (lf 974947)) (node (node (lf 10805715081) (lf 12214255668) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 712787) (lf 3514795)) (node (node (lf 84628054252200188107194376) (lf 17047249022) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407855638) (lf 53332690034719) (lf 3391803)) (node (lf 35736342749209) (lf 105015911309487) (lf 1071984270166769830) (lf 3359079))) (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1384489) (lf 1925327) (lf 1908953)) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 52232641372183) (lf 3326223)) (node (node (lf 87421711769747) (lf 15436734566) (lf 87421711769747) (lf 87421711769747)) (lf 31339772715033) (lf 70925010329693) (lf 3227975)) (node (lf 123705863954585) (lf 70922862583841) (lf 1908905) (lf 3391859)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532131) (lf 811075) (lf 13429720636300764741676)) (node (node (lf 95118293082253) (lf 94569274638376) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 15906611405) (lf 115457138711704186634747966)) (node (node (lf 30238650343447) (lf 126456320278586) (lf 30238650343447) (lf 30238650343447)) (lf 12953460909) (lf 6376104027) (lf 3408169)) (node (lf 121508719730829) (lf 103916332482716) (lf 6778806307) (lf 3490133))) (node (node (node (lf 4630618117) (lf 13422362631) (lf 4630618117) (lf 4630618117)) (lf 55528894275589) (lf 98531217785703672605851654) (lf 16040960233)) (node (node (lf 1187857) (lf 11543150636) (lf 1187857) (lf 1187857)) (lf 97318390292645) (lf 53331750363153) (lf 3187075)) (node (node (lf 18143619768341) (lf 1695811) (lf 18143619768341) (lf 18143619768341)) (lf 31339638579237) (lf 8389369933) (lf 3424565)) (node (lf 10805829787) (lf 69823216672815) (lf 1892455) (lf 3408225))) (node (node (node (lf 581639) (lf 92369177608216) (lf 581639) (lf 581639)) (lf 88859811084653856798556166) (lf 8560262142083443769540) (lf 1007699)) (node (node (lf 14027071633) (lf 1597492) (lf 14027071633) (lf 14027071633)) (lf 4228243495) (lf 5839151123) (lf 3211529)) (node (node (lf 119307280507017) (lf 123158724870216) (lf 119307280507017) (lf 119307280507017)) (lf 105015642742935) (lf 69825364451415) (lf 3309887)) (node (lf 35736342732817) (lf 140200551866527) (lf 1908841) (lf 3506535))) (node (node (node (lf 92919001325701) (lf 139648178307096) (lf 92919001325701) (lf 92919001325701)) (lf 31338833158153) (lf 1679437) (lf 8389615707)) (node (node (lf 3556941843) (lf 13893025846) (lf 3556941843) (lf 3556941843)) (lf 35737416605737) (lf 103367511432038939215052822) (lf 3375385)) (node (node (lf 120409073885339) (lf 17047347326) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 106389051217826615441096736) (lf 3424585)) (node (lf 123705863938201) (lf 11806208975238511067168) (lf 7315742819) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 10470088732) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 5167980613) (lf 1957999)) (node (node (lf 112711552966797) (lf 105564391079976) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318609451) (lf 1695823) (lf 115457101795695841518534718)) (node (node (lf 47832446984211) (lf 13087801408) (lf 47832446984211) (lf 47832446984211)) (lf 11879653521) (lf 14832853147) (lf 3522857)) (node (lf 8117414157133615939724) (lf 35738356244527) (lf 59930430972003) (lf 3424599))) (node (node (node (lf 10000343173) (lf 1106006) (lf 10000343173) (lf 10000343173)) (lf 92370051022980) (lf 44535120453701) (lf 15638077617)) (node (node (lf 3288473609) (lf 109962706092076) (lf 3288473609) (lf 3288473609)) (lf 130304812884133) (lf 15101206733) (lf 3260675)) (node (node (lf 48930482233367) (lf 15033983072) (lf 48930482233367) (lf 48930482233367)) (lf 1387139475112869908) (lf 123709890863261) (lf 3359031)) (node (lf 10671579287) (lf 106115691405487) (lf 108203214782563847118798918) (lf 3539297))) (node (node (node (lf 1630343) (lf 102264782405656) (lf 1630343) (lf 1630343)) (lf 127005338443943) (lf 8560262142083443753096) (lf 679987)) (node (node (lf 1543675923) (lf 704564) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 6241853509) (lf 3195149)) (node (node (lf 972865490711134356) (lf 139651399532616) (lf 972865490711134356) (lf 972865490711134356)) (lf 12282282134) (lf 105785658223678075989245982) (lf 3440961)) (node (lf 53330676293649) (lf 9371810785588751483038) (lf 57731139051561) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 100066027552796) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826474012186542088) (lf 5436448781) (lf 8523833403)) (node (node (lf 1677893637) (lf 126456051843126) (lf 1677893637) (lf 1677893637)) (lf 11215841098488869093392) (lf 5973401625) (lf 3522841)) (node (node (lf 981886983952621714) (lf 1015894) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 123710025212121) (lf 3162443)) (node (lf 106113677861009) (lf 96718788228421268019740704) (lf 7181459499) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 425991) (lf 1597587) (lf 1597587)) (lf 55528894275619) (lf 6778626117) (lf 13503584176538449985582)) (node (node (lf 385055) (lf 11274936360) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 909391) (lf 17114579134)) (node (node (lf 84023517546408279781031942) (lf 12885606464) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959857203) (lf 6510321755) (lf 3440941)) (node (lf 2214846487) (lf 35738356211743) (lf 59930430971941) (lf 3359067))) (node (node (node (lf 11074117765) (lf 1106020) (lf 11074117765) (lf 11074117765)) (lf 56627600613411) (lf 99135754527523827993837576) (lf 130857723101360)) (node (node (lf 5436219409) (lf 11543543852) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486540) (lf 123709085524113) (lf 3350935)) (node (node (lf 84628054144109948558278664) (lf 15436636262) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1499191) (lf 123160135041180) (lf 3506487)) (node (lf 14966579351) (lf 106115691372703) (lf 108203214782563847118569510) (lf 3424613))) (node (node (node (lf 22541666230281) (lf 109961363914776) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 1679555) (lf 8523800631)) (node (node (lf 10134659219) (lf 1015860) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 1531274456747098132) (lf 3211535)) (node (node (lf 1269787) (lf 15034081376) (lf 1269787) (lf 1269787)) (lf 31339772813353) (lf 1008928926708908190) (lf 3178821)) (node (lf 88521357631641) (lf 35738356228145) (lf 15638257865) (lf 3309935))) (node (node (node (lf 7379382255801213173892) (lf 109961632350236) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 92919941079177) (lf 7315628109) (lf 1711438235534573676)) (node (node (lf 3557007381) (lf 12482797626) (lf 3557007381) (lf 3557007381)) (lf 11879702701) (lf 6510288969) (lf 3522845)) (node (node (lf 88521223397517) (lf 15033401440) (lf 88521223397517) (lf 88521223397517)) (lf 103366643761306) (lf 123709622460577) (lf 3293515)) (node (lf 8264866511433774596240) (lf 106115624304816) (lf 16040943787) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (lf 3422871587) (lf 565315) (lf 68726792429645)) (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1044928033423917192) (lf 14027432077) (lf 70927023595583)) (node (node (lf 1237015) (lf 12482953274) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 15101272217) (lf 3260711)) (node (node (lf 121508719763613) (lf 15436054630) (lf 121508719763613) (lf 121508719763613)) (lf 106115557073053) (lf 1013430876934635680) (lf 3391829))) (node (node (node (lf 1409359877) (lf 12483354682) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 1630279) (lf 17114718383)) (node (node (lf 1433759) (lf 126455112319016) (lf 1433759) (lf 1433759)) (lf 11068262641749675245580) (lf 1712209) (lf 70927023611969)) (node (node (lf 711652314142883974) (lf 139650862661696) (lf 711652314142883974) (lf 711652314142883974)) (lf 3691405331) (lf 6510321693) (lf 3309873)) (node (lf 4228112407) (lf 34638576148511) (lf 13134550210374361710628) (lf 3318163))) (node (node (node (lf 73735) (lf 17046683655) (lf 73735) (lf 73735)) (lf 56628540137507) (lf 119311039013061) (lf 974931)) (node (node (lf 11879456905) (lf 12482723892) (lf 11879456905) (lf 11879456905)) (lf 4228259887) (lf 745555) (lf 3547567)) (node (node (lf 119307280507029) (lf 13422420040) (lf 119307280507029) (lf 119307280507029)) (lf 93696104703966975552176150) (lf 69825498701911) (lf 3440955)) (node (lf 53330676293663) (lf 105015911309471) (lf 127558852591782) (lf 3408231))) (node (node (node (lf 79791760605864921497911300) (lf 10201366552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786663461) (lf 1794243) (lf 1900760)) (node (node (lf 29138736029715) (lf 13087719478) (lf 29138736029715) (lf 29138736029715)) (lf 26941189365801) (lf 103367511432038939215151174) (lf 3211543)) (node (node (lf 102815008792731) (lf 1015887) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 53332690051105) (lf 3342663)) (node (lf 123708011454623) (lf 35737953509409) (lf 15638012073) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (lf 11476967587) (lf 1614019) (lf 15906726061)) (node (node (lf 112710479126669) (lf 11274715176) (lf 112710479126669) (lf 112710479126669)) (lf 32438613270563) (lf 14832738445) (lf 115457138711704186634616894)) (node (node (lf 47830836387863) (lf 12483264570) (lf 47830836387863) (lf 47830836387863)) (lf 11879686289) (lf 6376087579) (lf 3424553)) (node (lf 6936696433977169445004) (lf 105565801250972) (lf 7181492323) (lf 3539285))) (node (node (node (lf 2483200005) (lf 13422878792) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 927851487757353094) (lf 16040960209)) (node (node (lf 2214731789) (lf 100067101294636) (lf 2214731789) (lf 2214731789)) (lf 103915728511147) (lf 12396576851988690042896) (lf 3195139)) (node (node (lf 31337759301653) (lf 704579) (lf 31337759301653) (lf 31337759301653)) (lf 31339638579221) (lf 8389369885) (lf 3473717)) (node (lf 10805829783) (lf 69823216672799) (lf 61029808365639) (lf 3440993))) (node (node (node (lf 1122439) (lf 94568200896536) (lf 1122439) (lf 1122439)) (lf 100616656707747) (lf 8560226109437932765320) (lf 1007667)) (node (node (lf 14027202705) (lf 13422362676) (lf 14027202705) (lf 14027202705)) (lf 7449468967) (lf 5973368853) (lf 3227913)) (node (node (lf 119307280490633) (lf 13422592072) (lf 119307280490633) (lf 119307280490633)) (lf 104465886920854) (lf 69825364418591) (lf 3350935)) (node (lf 53330676293661) (lf 140200551833775) (lf 57731273498697) (lf 3539303))) (node (node (node (lf 110511187370117) (lf 92369446043676) (lf 110511187370117) (lf 110511187370117)) (lf 89462576903014139050622984) (lf 5436448837) (lf 8389615675)) (node (node (lf 29139004497941) (lf 12214517814) (lf 29139004497941) (lf 29139004497941)) (lf 26941055115281) (lf 1777753) (lf 3408153)) (node (node (lf 102815008776339) (lf 15033172054) (lf 102815008776339) (lf 102815008776339)) (lf 11511056563710617616424) (lf 106390194929471084095537184) (lf 3457353)) (node (lf 106113677893777) (lf 11806492703664705568816) (lf 8255283307) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 11274616839) (lf 1204359) (lf 1204359)) (lf 29139809902627) (lf 6778593349) (lf 69826438324327)) (node (node (lf 918828891648401540) (lf 11274838056) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318601250) (lf 663631) (lf 140203773386943)) (node (node (lf 47832447049751) (lf 109964048269376) (lf 47832447049751) (lf 47832447049751)) (lf 12953460881) (lf 14967070875) (lf 3195179)) (node (lf 8117414155484147122316) (lf 35738356244511) (lf 57731139264581) (lf 3473751))) (node (node (node (lf 11074084997) (lf 15033171975) (lf 11074084997) (lf 11074084997)) (lf 94569074278532) (lf 40136939708425) (lf 130857723298000)) (node (node (lf 5435957257) (lf 13892943916) (lf 5435957257) (lf 5435957257)) (lf 130303739076749) (lf 123709085556881) (lf 3285391)) (node (node (lf 18143619751945) (lf 819267) (lf 18143619751945) (lf 18143619751945)) (lf 11363446580124630417428) (lf 123160135155916) (lf 3408183)) (node (lf 12819095707) (lf 106115691405471) (lf 108203214782563847118798886) (lf 3228003))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 630851) (lf 13651140118577370775602)) (node (node (lf 3422724115) (lf 15033172020) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 6241853461) (lf 3244301)) (node (node (lf 972861642219094152) (lf 704591) (lf 972861642219094152) (lf 972861642219094152)) (lf 104465886920854) (lf 140202833862875) (lf 3506497)) (node (lf 87045020344130017658339344) (lf 9371810785588483047582) (lf 1908967) (lf 3309933))) (node (node (node (lf 110512261177481) (lf 102265050841116) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678582280) (lf 6241755205) (lf 70926889607261)) (node (node (lf 3556974613) (lf 12214829110) (lf 3556974613) (lf 3556974613)) (lf 11215908654132547092496) (lf 53332287348809) (lf 3195163)) (node (node (lf 1286173) (lf 17046683734) (lf 1286173) (lf 1286173)) (lf 104466222637226) (lf 123710025179345) (lf 3195211)) (node (lf 123705863905425) (lf 11806492703664302850080) (lf 109412288176133265261609002) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 1105972) (lf 1597603) (lf 1597603)) (lf 29140078370853) (lf 6778560517) (lf 16040943847)) (node (node (lf 9961593105864873607174) (lf 13892911144) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 1712335) (lf 140203706269886)) (node (node (lf 87421443301523) (lf 123158187999296) (lf 87421443301523) (lf 87421443301523)) (lf 3557187619) (lf 68725987057755) (lf 3457325)) (node (lf 4228128799) (lf 69823350956087) (lf 57731139018789) (lf 3277149))) (node (node (node (lf 13221601413) (lf 15435874311) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 99135754527527676485877768) (lf 130857454665904)) (node (node (lf 9731940489) (lf 126455380754476) (lf 9731940489) (lf 9731940489)) (lf 8707709976289488437388) (lf 14027399313) (lf 3416479)) (node (node (lf 84628054252200188107210772) (lf 1015875) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772698647) (lf 1826911) (lf 3522871)) (node (lf 14966841503) (lf 140200686117047) (lf 108203214782563297027211302) (lf 3457381))) (node (node (node (lf 40134926016521) (lf 10201194520) (lf 40134926016521) (lf 40134926016521)) (lf 6715398561535624495238) (lf 1794253) (lf 7986798679)) (node (node (lf 10403094675) (lf 17046683700) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 1531272257321074708) (lf 3244303)) (node (node (lf 10404224882845128286226) (lf 819279) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813337) (lf 1144036915530023070) (lf 3227973)) (node (lf 106113677910173) (lf 35738356228129) (lf 15638257833) (lf 3342703))) (node (node (node (lf 7379454313395251101828) (lf 13892812828) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104447402149) (lf 7315496973) (lf 1711438235534573660)) (node (node (lf 3556941829) (lf 13087752250) (lf 3556941829) (lf 3556941829)) (lf 106114751783081) (lf 6510288921) (lf 3178785)) (node (node (lf 121506840682651) (lf 139653010145376) (lf 121506840682651) (lf 121506840682651)) (lf 104466155389082) (lf 1013431976714764496) (lf 3342667)) (node (lf 2617548835) (lf 106115624304800) (lf 130857723322538) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (lf 6644129827) (lf 581699) (lf 68726792429613)) (node (node (lf 86321394720901) (lf 10469998620) (lf 86321394720901) (lf 86321394720901)) (lf 1044931881915957384) (lf 15906480325) (lf 69826438225983)) (node (node (lf 30238247673875) (lf 123157785346106) (lf 30238247673875) (lf 30238247673875)) (lf 11879686313) (lf 14564270233) (lf 3309863)) (node (node (lf 103914386137229) (lf 139653412798566) (lf 103914386137229) (lf 103914386137229)) (lf 105565801365676) (lf 6913040483) (lf 3424597))) (node (node (node (lf 2483101701) (lf 12885426183) (lf 2483101701) (lf 2483101701)) (lf 29140078338053) (lf 56630687899719) (lf 140203773452463)) (node (node (lf 1695903) (lf 11275305000) (lf 1695903) (lf 1695903)) (lf 11068532859376786292772) (lf 53331750395977) (lf 70926889394241)) (node (node (lf 819742003734659206) (lf 13422362691) (lf 819742003734659206) (lf 819742003734659206)) (lf 3959840803) (lf 68725987057741) (lf 3375413)) (node (lf 6375596055) (lf 69823216705591) (lf 13134568224772871192612) (lf 3342687))) (node (node (node (lf 188423) (lf 17046757502) (lf 188423) (lf 188423)) (lf 56628540203047) (lf 119311039013001) (lf 974899)) (node (node (lf 14026940553) (lf 12885426228) (lf 14026940553) (lf 14026940553)) (lf 7449485359) (lf 679955) (lf 3383707)) (node (node (lf 88520954929289) (lf 13893173320) (lf 88520954929289) (lf 88520954929289)) (lf 93696104730989123407757334) (lf 53332690001951) (lf 3522875)) (node (lf 35736342732825) (lf 140200551866551) (lf 1071984270166769830) (lf 3424615))) (node (node (node (lf 84122371432581) (lf 126454038577176) (lf 84122371432581) (lf 84122371432581)) (lf 31338833174565) (lf 1925339) (lf 8523849851)) (node (node (lf 1677893651) (lf 109963377180726) (lf 1677893651) (lf 1677893651)) (lf 35737416622125) (lf 103367511432038939215151126) (lf 3227927)) (node (node (lf 102814874558611) (lf 1695868) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 53332690018337) (lf 3375433)) (node (lf 88521223381137) (lf 70922862534705) (lf 15638012073) (lf 3473779)))) (node (node (node (node (lf 1204357) (lf 10200743943) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 1630403) (lf 15906480301)) (node (node (lf 112711552868493) (lf 100066832859176) (lf 112711552868493) (lf 112711552868493)) (lf 58827831877675) (lf 15906480269) (lf 115457138711704186097745982)) (node (node (lf 47832447000599) (lf 139650460008506) (lf 47832447000599) (lf 47832447000599)) (lf 106114751733905) (lf 104576584825608357357961242) (lf 3457321)) (node (lf 8117288054694580748428) (lf 1564735) (lf 6913024035) (lf 3359063))) (node (node (node (lf 4630683653) (lf 1695751) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 1035941177349128326) (lf 16040927441)) (node (node (lf 3288473613) (lf 102266124582956) (lf 3288473613) (lf 3288473613)) (lf 103915460059301) (lf 12396644407632502292496) (lf 3227907)) (node (node (lf 18143619768329) (lf 1597526) (lf 18143619768329) (lf 18143619768329)) (lf 31339638464533) (lf 105181121531399715726917660) (lf 3506485)) (node (lf 12819112095) (lf 96114251522628260181950494) (lf 61029808365607) (lf 3490145))) (node (node (node (lf 1237127) (lf 10200973336) (lf 1237127) (lf 1237127)) (lf 127004935774371) (lf 8560262138234951729288) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 647220) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 6241804309) (lf 3293449)) (node (node (lf 119307817394313) (lf 126457259802696) (lf 119307817394313) (lf 119307817394313)) (lf 12752183462) (lf 105784551419033653416149022) (lf 3375425)) (node (lf 35736342700049) (lf 140200551833759) (lf 57731273498665) (lf 3359083))) (node (node (node (lf 110512261111941) (lf 94568469331996) (lf 110512261111941) (lf 110512261111941)) (lf 89464347826477860678582308) (lf 6241787981) (lf 8523833451)) (node (node (lf 1946361877) (lf 123157516910646) (lf 1946361877) (lf 1946361877)) (lf 35737416605713) (lf 6510288983) (lf 3424537)) (node (node (lf 120409073868947) (lf 819286) (lf 120409073868947) (lf 120409073868947)) (lf 11585104751532957909034) (lf 106390194929471083827036192) (lf 3490121)) (node (lf 123705863938193) (lf 11806492703664705568800) (lf 7315742763) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 11275395112) (lf 1335431) (lf 1335431)) (lf 55528088969251) (lf 4899512325) (lf 69826438291503)) (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082665643) (lf 647239) (lf 17114710238)) (node (node (lf 84022336846697872777953286) (lf 12885549120) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7084346957107568115856) (lf 122060556427418) (lf 3244331)) (node (lf 8117414157133615890572) (lf 69823350956091) (lf 59930162520101) (lf 3490135))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 57729796874309) (lf 130857723297968)) (node (node (lf 3288604689) (lf 11543429164) (lf 3288604689) (lf 3288604689)) (lf 6936768500368374268044) (lf 14027432081) (lf 3293443)) (node (node (lf 31338296188949) (lf 1597540) (lf 31338296188949) (lf 31338296188949)) (lf 1387137825643986964) (lf 123160135155868) (lf 3424567)) (node (lf 14966579355) (lf 140200686117051) (lf 108202919607636519910162470) (lf 3375461))) (node (node (node (lf 22541666164741) (lf 10201096216) (lf 22541666164741) (lf 22541666164741)) (lf 100617059360931) (lf 12175328519692063703106) (lf 8523800679)) (node (node (lf 1812127763) (lf 819252) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 6241689621) (lf 3326221)) (node (node (lf 972865490711134344) (lf 1695830) (lf 972865490711134344) (lf 972865490711134344)) (lf 104465886920854) (lf 140202833862815) (lf 3522881)) (node (lf 87046200935750735069642768) (lf 9371806279240076607646) (lf 15638257865) (lf 3211631))) (node (node (node (lf 110512261243017) (lf 105563585773596) (lf 110512261243017) (lf 110512261243017)) (lf 89464347826477860678565896) (lf 7315497029) (lf 70926889492573)) (node (node (lf 29139004465157) (lf 139650191573046) (lf 29139004465157) (lf 29139004465157)) (lf 97318524526761) (lf 53332287348761) (lf 3391773)) (node (node (lf 10478164982626875818004) (lf 15033204832) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 104466222637210) (lf 123710025179297) (lf 3244363)) (node (lf 123708011454617) (lf 106115691421873) (lf 16040960235) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 12214255623) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528357437477) (lf 97926681079912863791333380) (lf 17114718443)) (node (node (lf 1302673) (lf 11274993704) (lf 1302673) (lf 1302673)) (lf 1053944579064422562) (lf 1695943) (lf 140203706269886)) (node (node (lf 100615582834835) (lf 12885721152) (lf 100615582834835) (lf 100615582834835)) (lf 3557187603) (lf 8389369947) (lf 3522861)) (node (lf 6375612447) (lf 69823350956079) (lf 59930162274341) (lf 3211615))) (node (node (node (lf 11074183301) (lf 15436144742) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 99135754527527676485861384) (lf 129757943038128)) (node (node (lf 10805715085) (lf 11543740460) (lf 10805715085) (lf 10805715085)) (lf 1433647) (lf 15101206673) (lf 3449251)) (node (node (lf 84628054252196339615170568) (lf 1597564) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93694038668630720082395158) (lf 53332690034775) (lf 3227961)) (node (lf 1318945) (lf 140200686117039) (lf 130857454854342) (lf 3506533))) (node (node (node (lf 40134926082057) (lf 13892780056) (lf 40134926082057) (lf 40134926082057)) (lf 8486285992611741450374) (lf 1925325) (lf 7986798647)) (node (node (lf 10403111059) (lf 102266795671606) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 1531274456344330260) (lf 3260687)) (node (node (lf 10404368998033204142098) (lf 1695844) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558569) (lf 1843297) (lf 3162439)) (node (lf 123705863954589) (lf 35738356162593) (lf 128108608430249) (lf 3482023))) (node (node (node (lf 7379454317793297612932) (lf 10469687324) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 792726454291169416) (lf 14027432133) (lf 1711436586065690716)) (node (node (lf 86321931657363) (lf 109963645616186) (lf 86321931657363) (lf 86321931657363)) (lf 11879702697) (lf 5973286937) (lf 3457315)) (node (node (lf 121506572230805) (lf 15435874404) (lf 121506572230805) (lf 121506572230805)) (lf 106115557187757) (lf 1013431976714764448) (lf 3178833)) (node (lf 2885984291) (lf 869299194305052832) (lf 1941613) (lf 3506557))))) (node (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (lf 87650737709102135901454371) (lf 680003) (lf 68726792233005)) (node (node (lf 95117487743109) (lf 139648446742556) (lf 95117487743109) (lf 95117487743109)) (lf 1044931881915941000) (lf 13758931085) (lf 115457138711704186634747998)) (node (node (lf 47830433718291) (lf 12483067962) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 123159866572952) (lf 3375401)) (node (node (lf 121506572181645) (lf 17046683772) (lf 121506572181645) (lf 121506572181645)) (lf 105565801365660) (lf 7181475939) (lf 3473749))) (node (node (node (lf 4630585349) (lf 12886007872) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 98530627489893313900199942) (lf 9372022478413690945710)) (node (node (lf 927837191354318982) (lf 139649252048936) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532859376786243596) (lf 53331750395921) (lf 3162371)) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 68725987057693) (lf 3391797)) (node (lf 6375858207) (lf 69823216705567) (lf 13134568226422339960868) (lf 3375457))) (node (node (node (lf 319495) (lf 85772107743256) (lf 319495) (lf 319495)) (lf 88858040197222780681601030) (lf 128107132035209) (lf 1007715)) (node (node (lf 11879587985) (lf 548916) (lf 11879587985) (lf 11879587985)) (lf 4228243499) (lf 6107619411) (lf 3178761)) (node (node (lf 119307817394327) (lf 13422477384) (lf 119307817394327) (lf 119307817394327)) (lf 93696104730988573316399126) (lf 69825498701855) (lf 3277119)) (node (lf 53328528777241) (lf 140200551866543) (lf 130857387475110) (lf 3457383))) (node (node (node (lf 92918464454789) (lf 10201563160) (lf 92918464454789) (lf 92918464454789)) (lf 22542605918217) (lf 1053962173398220994) (lf 8389615723)) (node (node (lf 29139004465171) (lf 12214460470) (lf 29139004465171) (lf 29139004465171)) (lf 35737416622121) (lf 103367511405016791359471638) (lf 3277079)) (node (node (lf 120407060603027) (lf 17046683727) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 106390194929471084095537232) (lf 3408201)) (node (lf 106113677893785) (lf 70922862469153) (lf 7449976939) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 10201653272) (lf 1335429) (lf 1335429)) (lf 93469629776035) (lf 1613893) (lf 130307833036972)) (node (node (lf 95118293049477) (lf 102265856147496) (lf 95118293049477) (lf 95118293049477)) (lf 10994520702001000833058) (lf 8707854109071898083468) (lf 115457138711701987074490430)) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (lf 12953460905) (lf 14967087323) (lf 3506473)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 106993846205060452603936802) (lf 3408215))) (node (node (node (lf 4630814725) (lf 704519) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 1646665) (lf 16040927409)) (node (node (lf 2214731785) (lf 105564659515436) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 14027432137) (lf 3252619)) (node (node (lf 31338296188951) (lf 15033172035) (lf 31338296188951) (lf 31338296188951)) (lf 1387139475112869924) (lf 123709890977949) (lf 3522869)) (node (lf 14966595743) (lf 106115691405495) (lf 61029808136231) (lf 3514795))) (node (node (node (lf 1368199) (lf 100065759117336) (lf 1368199) (lf 1368199)) (lf 100617059377319) (lf 8560262142083443769480) (lf 811059)) (node (node (lf 1204243) (lf 1695796) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 5570600981) (lf 3178765)) (node (node (lf 720660063086346376) (lf 13422788680) (lf 720660063086346376) (lf 720660063086346376)) (lf 12752183446) (lf 105785658228184424664121374) (lf 3408193)) (node (lf 53330676293657) (lf 7084410014100092207262) (lf 57731273269289) (lf 3506539))) (node (node (node (lf 92919001391241) (lf 10469408796) (lf 92919001391241) (lf 92919001391241)) (lf 89464347790445215167578120) (lf 7315529805) (lf 8523833435)) (node (node (lf 29138736029701) (lf 12214632502) (lf 29138736029701) (lf 29138736029701)) (lf 35737416572945) (lf 5973401673) (lf 3490073)) (node (node (lf 981871590655615122) (lf 15435874390) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104751532957909018) (lf 106390194929469984315408416) (lf 3539273)) (node (lf 123708011454621) (lf 11806492703664705503264) (lf 7449960547) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 11543085063) (lf 1335443) (lf 1335443)) (lf 29140078338083) (lf 55530236715013) (lf 13503516619794991923246)) (node (node (lf 253969) (lf 109962437656616) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 778319) (lf 17114710206)) (node (node (lf 84023517438318590189256710) (lf 13893107776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691421747) (lf 1810525) (lf 3326251)) (node (lf 2214846491) (lf 35738356211759) (lf 59930430971973) (lf 3539287))) (node (node (node (lf 10000375941) (lf 819207) (lf 10000375941) (lf 10000375941)) (lf 30239321546787) (lf 99135754527527676485877828) (lf 1071986469257216176)) (node (node (lf 5436088337) (lf 123156845821996) (lf 5436088337) (lf 5436088337)) (lf 8707655931444491223180) (lf 15101206729) (lf 3326211)) (node (node (lf 84626873552489231146975240) (lf 15435874371) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1387139475112755220) (lf 121510666272924) (lf 3473719)) (node (lf 12819095703) (lf 106115691372719) (lf 108203214755541699262988326) (lf 3391845))) (node (node (node (lf 40134925950981) (lf 13087473688) (lf 40134925950981) (lf 40134925950981)) (lf 127005875298467) (lf 1695949) (lf 8523800663)) (node (node (lf 3422773267) (lf 15435874356) (lf 3422773267) (lf 3422773267)) (lf 12819226795) (lf 1531274456747098180) (lf 3162383)) (node (node (lf 972865490711117960) (lf 15033172047) (lf 972865490711117960) (lf 972865490711117960)) (lf 35737953558581) (lf 140202699612319) (lf 3547567)) (node (lf 87046201075363972919820304) (lf 1581121) (lf 15638257833) (lf 3285391))) (node (node (node (lf 6198790635083801870468) (lf 13087506460) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121824421) (lf 5167947789) (lf 14020102025499227553884)) (node (node (lf 1946329093) (lf 105565599039546) (lf 1946329093) (lf 1946329093)) (lf 106114751783085) (lf 48934106505241) (lf 3440925)) (node (node (lf 10478164982626875768844) (lf 126458870415456) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 855787295844155546) (lf 123709890961617) (lf 3260747)) (node (lf 123708011454609) (lf 869299194305052832) (lf 15906726059) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 12214919222) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 109964384813188) (lf 17114718439)) (node (node (lf 1433745) (lf 123156577386536) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 1827023) (lf 70927023841377)) (node (node (lf 100615985504407) (lf 126456722931776) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 6510321741) (lf 3211569)) (node (lf 4228112411) (lf 69823350956063) (lf 13134568226422340206660) (lf 3244383))) (node (node (node (lf 13221666949) (lf 1015815) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 119311039013063) (lf 1007735)) (node (node (lf 14026940557) (lf 139649520484396) (lf 14026940557) (lf 14026940557)) (lf 3288719403) (lf 8265082710607389065360) (lf 3482023)) (node (node (lf 84628054252200188107210760) (lf 17046683715) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407855654) (lf 69825498701915) (lf 3359035)) (node (lf 35736342749213) (lf 140200686117023) (lf 130857454854310) (lf 3539301))) (node (node (node (lf 79790579942186610048679940) (lf 10201251864) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486322024707295297670) (lf 1794255) (lf 7986667575)) (node (node (lf 84672462880915) (lf 105565330604086) (lf 84672462880915) (lf 84672462880915)) (lf 16040583343) (lf 1531274456746983444) (lf 3293455)) (node (node (lf 10404369013426501148690) (lf 15435874383) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35737953558553) (lf 53332690051153) (lf 3211591)) (node (lf 106113677910169) (lf 70922862583857) (lf 1908937) (lf 3359091))) (node (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (lf 1044931881915957412) (lf 14832771277) (lf 1711438235534458972)) (node (node (lf 86321931657349) (lf 12482895930) (lf 86321931657349) (lf 86321931657349)) (lf 12953460911) (lf 53332287234073) (lf 3178789)) (node (node (lf 121508719730843) (lf 1015908) (lf 121508719730843) (lf 121508719730843)) (lf 106115557187741) (lf 1013431976714698912) (lf 3293521)) (node (lf 3422855203) (lf 106115624206496) (lf 68726792478821) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p1717823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a66338836c952f1914325868a952b02245434a938c8e192c548c5a3151f269c19746c18a421b02546c1e703d2246a520c2dd05a60a121f7c67b138a0fba360c6c1066a192c328867b09ba1e263fc87858fda1e12360c7290e5a1af436087f90f12290253cc30114f12a2e32c83a506812a26325867a950f29fc0538a8582c60f0c1ba4a7f852a29fa541c1ef07fd2a063b9845494ff0f041b946bb8d761e0c26d4a7d878e0f240534a7b8e5e0cd253cc22d04f91b16362873f06dd29de14b837894eb0f0c1a74a33876228ca539c5430d1529560d4837506f206b452a4a71878a0d3a537c24f14db0f041a54a6b8bca2962153c1e7029d0a4e15182a70bda0a4a534c3b907ed299e4fc87f294cb0ef41df80a694c70a14104828694c30ebc1a74a5f849e029a52ec9ef09b5296e17e828494b314143314a5793de0cd252ac2d7014d294e50683f28deb1fdc37a4a5187e6293e5068336949b0c141434a4b879a0d3a524c6650c0a19e2523c9b90b6d2916335867a948726e42d14a4189ba192433d4a23854e288c33c4a3f8fba1fea51ec24b06a128ee0fa850302a928e61dd8696946f102c206844c946b269c2d14a338766029a518c7bb0fba1e1a514c24f145128be125834a945b0b44515c1ad014d28a61db834a944f0bec1278284944b1afc39546f98d861be2511c7fb0e371f7438d4a2185f6029a3dbc7f70f6d287e1438285041208ca50ec3b506e9286e227844d08fa108250cc6bd0f55285e26084da942b14ac33e4a138b0a2192508c6e30de71fc437947198e521fb438c49fd93fa1e0a507c305061e22ba506c9930e9d1c4e3f88712941712dc22747b98fda1ee247dc8fb10460072381c7d70e0527c64f883ea941327e43d34a07836a05ba502c09b08aa1b643f88772940706e434c4a01869a0d440db812293ff1d4c3d6c7af0f591fd62b587f513fb1fdc3d449f18d1227c440047c58fda1f1239dc6c30e7527ee29181cb0ad527e6401880093ef201c39ac7ed0e6927d640389f38fda1e424f8c8030e991cbe361872e93cb04f4393c7270d5f1fdc37540bd817a17244a786950c3e253431189e51226198c34c84eb0a06232c4a58947129213042c2865b0d4a1484357859906ae23941e288fd0cd6166e329867b0fbe200c3f945998b321fe435e87290f0a0cbc2cd84d68b3319ec33f864b0b32165c19784d713df276c39649ed8a5619ea4f5c211050d27962e4894d105625144f288970b9a252a4f2c30f0e621b1c4f283fe8e630eec39849e98fbe194a363c30f03be0ffa031c09b00c61b5c3f786c693cf058c1ba46e181120aea35cc09b0d721b824f2c1f1014d278e10d832e939f0224066499b844e0cba4c5c1eb014d1f060f181f7014d1cc61df830f1336029a05ec0bd11ca253c34a861f129a20ac4a286230c221a641c6873112260efc1da80a711fa0c4c335831f11961f0444b85e113160d6c42c899b80de266a4c5c31f129a19744c5833f068208d4142806f128e043442c498b8e661aec3f089ce8f8319741ac898a8e631cc41ab88ca8e630e3432e87c110b2232c18b89e30d8a1cc41a0810d128d278e39289c181e60cc23e0c9c10f81262e11f833f0e621b14392832f0442252a3e0c38d0cba20ac4a2866309d6140c4a588cb128e25242c2831709821a9429089e30d8a1cc43e087df067e262c3298235112e19ac47e83c9014e0c44037828493c71c943c087f3065e135c4f0c59d0cfd27061c6865d0bc2252c44b8585047e16cc3e386bf0e6e0cfc18b88ca817b253c34a861f129a20ac4a2861d0c461a641c683bb078a0f3448988fd014e19ac4e080bd12921a9433d87f30d8a1f7c4e749d986322746110832e939f252c46589470b0a0c6432d86f78982194a05ec94f122623f433580a9105625144a18829097a275442c89d7017a26fc2bd81bd018e26442758879128e03b44e887830f0a1aec35e86eb0e9e1bdc3fc813b02820fa40bb867d02160084150847b0bfa020c31e86cf0bc21aa444b86d705ce026a05ec913097a275442c8945124e2764233852f10f2071405e89ce93bf0c6433e833113bb26643fc49cf90f203b448981c513ae253c47e866b139e17f4314867d0cc61ff44e889db8d821e2205ec9d510b203b403f80bd02ee160437c89d10d861e2a4ecc91313ae1224245853110f207144e749d786ca232a4eac1f30a0616024e7c87911fa03b44e786bb0e4e232c4e9c3190661274627584d90982251a4e7c4bd12261d3c1f482e10c7a178444b82e9116227361c3820a9397014c066420b85760ae4105829c938f073c4e349c9938a0fb24e3c3ed0cf627163a789c38fee1fd24e0c51710562514290852b129221e44c889bf897a15fa4dec0c1133526ee32e8585043a08fc2d085b313731ed44dbc8030f8126d63a689b390061cc24d8c287135f031431e49ad8fda1d424d5c00901361aac3f886d88d5f0c6418b88fd078a2392356c0090d5e1ab24d4c5a1134f1cac4d2c7dd0f75268e18b83308eab1b0c3aa49a18fee1e0a4cfc00908aa1ab43f58774933b119429b499b850a0a1c104825e93331af439449978cd619e24cac4bd062218ea4c9c7f70e4d0dc61c08371057126460f681dd014d263e2eb82530509263647e89070826135a4c5c23f06ba16cc327833e9313197c08684f509cd0d7e1ab835f1099) (q (ReplayFast.packedGroup 6 0xc1c562477389321dca54ac409162d295627c8ad6946f0e0454a40a5814a295250dca37143526ee2e689ba80c7010c0314b5389e22f22560c69f1581046e0ec811a8bbb178c5a9440d881a1772545c31f1515091e0238246822b011408a4249808e09222c7c4090b1d186624c86188957124c255441d8806107230bc4990c2d154624b85508a9b125c2a6454f892e153a030c04300c1017e021805e8853012421444278092109a256c493095904660228118822f011408b469d8bae2d52313c3c50d390b4e25082d280f7012c03d4077809601da03cc04b00f112fe24d84be824701340914125809a049212ec04f04b9096e027825a84bf013c12f441f8816107a2adc49f0ab5156624f8558885b1034216442b881a10aa2fcc4a10c4d01f6025807c85b30b642fc4bcf8b0a16ca5e6cb0f0cf52f2e1dd83fe9793130408684e4978f1b9c36ec6dd01352a860048aa10dc52a762958a9c978b0c7418d821f0d591aae35580089787019c13e4bc1882610e253cc06f14f11d163ab8744945b0dbc392873f90061cfa063c0c7145927a640189e8977f0c2c17c80a6977b0a5c1b949cf80e2273a3b9c4550c2e1dcc3f887d497770b7c053409580de2d940ab848b006e02525dcc34d049e1f025dbc50f0d312c065808330976b2bf433d4bb3809a013c1a54bb187020a641b94baf8c3a1a5a5d6c8490442218a5c7c47f091218e24f3c37f13ce2e3a5d5c54b0a9228125d4cb8709ad279e1da837f13ce2aa237dc6fb01352e9e2b3843109c5074e04d81d30df71b5c3f786fa974b027c04e83d4953b03e454e4ba3893e126c2c04ba18cca19ea5cfc45708be14da36ec7d70db92e7611088b8973712242994b99862e2b224e7c4bb139d2e5e044818a972b183431c4b9381f2221a562c09d03ee2b141be840096fb19943454b6d96da2df2210c40b08412e461be8b8f876a0ff25c6c5d50c3e18ea5c5c61d0c1618e22cbc5970cf9046e07e811b02a12e26199870d8e1a09b25c3c64d099e168a5c2c4c109b12e0e250849d0b89297e1a7834d023e297a5c0c42316e52dfe127834c8e5319943944b7d8c7618f424485f508cd2dee01e810096f306dc0534b77820613925bac3b9076e029a5b9c40f08912dc6113821b11412dbe18b89e296db102c206844896d729942aa869a96d30c345104b6787960f340534b6580de03324cec45d13392d8e250849b0c752d8633d864909ad2d7e2118b5d8982139a5adc4650a6514e612886250b7d14d629c845b0a692d66322864316712a7619887298e522a7433d4451881e11422fcc5f905352d5e116824d052e083a5aac2510c4216fa5a9c31100e60a125a8c31906692d3e2ea85be898f131c29e84e2969b199434f868a969302245a44b4b950e2a545a4c1e503291a9e3f786a700111d6e3f5875a968f06f42b74b458206139a365c7eb0d952d0e28285e500ea11425a0c61f0b79286621b84e30f1a1d923c8c56b14321e4259fc9850cba23d259ec9730cbe23d259dc9b70fe52ce61988b3793de136259ac66b1667149c33d477b8ef61152598c5fd0c792cbe27d80f3164d2cb611a8354965716142e68abd15d21682594c5df14b12c9e0a0872706612c9618b834294570d441a782db14552c8e58a8b218f1219ea58fc64b0c9e19f458ec6f10b412c6e26084ef0826136c518859e963314142f2807508992c5e2c5858d133d2c5629084d8936b26d457c4b138bbe2c462808662961f192426c4b0d862e0cba585c109020a26aa584c221160f0c5c19947838f0610e43fb8766960b08d41a84b0386ca0cda3efc4130fbd2c0632884d8944b1e34383470d944a1c3257fc67d15fb1e2426c4afb8496280257cc10d0cbe0d0257bc4250b6d0bde18382f7014d28fe2d886110c711eee33b86f1947e1eea376c7ed0dd91b0e36186f095eb0d9449146d98db2026a579c72702811afe35f870c95e312ac04d877d0fde1b5a577c25306991c2e3f6870a95af03b456b4aed871a0d3a4d6c9ad0e152bae11a84230b851dd63ba84548d5f1abc3c14ae98f6e1c22573c4c109ad1f7e2c2859e8def1614260865b09b61bdc3c088030fbd158e2b1813a95cb13ec0e7813a95c703e4570c52315b52b7e2d1864d09b52b6e27c8ada95bb104c50b4adb8826137a56bc1c715ad2b6627e8ad780ba050256ac0f309b505160a2827c95a7178c31e477784960d32359c4550d661dda568c2350b6d2b3e04882ba8ddf1ebc3774acd935a1bb235ec7290e561af435f87f90f7619f432385a095970c644f14ac98cba08fc19f4ac78b92167c2d38585044e088445d85db11112b1604f830707aa0ffa4c5c38307f210041df898a9587011402383429583195c33285430a421a2c533867a957f16843238678957b173411f826c93e3192c32289f0957708fc2e7827095730ffc2aa8aa8956f03cc19b478d90061e3255ac3af06e92ace0f8830d07fd1d1e04d83ad0dba1f5c3a34ab1818e029a557c39b07d5200640088030e492ab617e80a69557094c2e14aa986260bfc0534aa78976029a3b8c4bd0b010b4e06382d3014d1aa6354877108a92a9618c832e95470d0419f8111048a090c4d54aa18fe21aaa2eec42d0bba10aa54fc6650cf12a763f687f88bdf179c2f7859e9537130427240b3887202cc21b468f81e613f4198865109b51a36347863f0d19) (ReplayFast.packedGroup 6 0x2b6c6568ca509ae180c2ff86510c8613145c3877b185e088c35b4419863e1e3427d84c10fce326432f853d13d2135c07280f10b0e10643fb4c91992227745224bf78c0a2fda12dc5c30b7a0b7412d4caf89b61abc09e4cad88261744655c59f0c9a135a654c4b70a02160a653c36901da071456c4ca589861474645867a99471e5439c4c97898213c429086770fe61fe43fe878d0f0a1eb426c8c9701e6236a650c8b7070621fa64fc86f070622a250bc4f1142d327627e8405080e100c463878315a9326e3b58786993313c45c24c978a42130432b8543162a1394094856a992b0eec1fd4c9396ea0fea648c367186d323e27d8b14938f14844e34c8d938619ea645c7f90f0a135a63ac95718e9322626284da990f06640d2856a832f0e4c0cb83ec990b0b2c162826c832f065c1b74c83858a1dca640c6130b610e8e18f8109074531fe32685b698fb187434a4c7b8eea16243564adf85ce0e741f547d38f6e268420d822315bd115630484550fa531e626184d698ef210c49f8a0498eb20cc4978a0498e70bbc0e683f298e3017421c4c6f87760d3a636c4070806135a635cac3103931a660a8c3f1409319e0e686b498cb02442474c63983e09ca1d1c3a30681318607284da98bf259400d801100321f9262ec1cf07d9316e175827498b3040c5824c57846a16ca62ac103069d314e1c6869698a30eac1d486d8989f20543ba4c4d86360c7410f8c4a965b0e345964c4b8d5a301a624c059039a0502623c1cb07d914b661c84d908e614b2622c26d004a09ca621c39516a504fe0228043027d1fde3bd86a90d6e1d6419287f70839310624984970ad91e6e3ae847389b211cc26d452d8d661e6c2964c3f880e100c26d4c3d85ce0e441f54c3b8382069409d4c398986142426c4c3781e6274a08ccaa1023130d60cd819d0d15075e37d81d69867126424b86869863101c20489e8874f19c42a383a6985f08542c48b8713d130b626d841b0d5530ae37e8806985317f458d4c1d81e6088460e4c27802e048a612c4c30a3213621d3c3a70d15308e2d187bf0f7a1cbc4ed83330ca22b52610c40107f60ee417b4c1792ee305c4b74c1f846a040c1aa4c1d89fa2f5260dc5df11f9306655b872715b1305e2608bea950f00445434b9d84362e7260ac045008604f2609c4fd09e2251a608cad5005211dc0404a5394a6274a607c423181b18442de4c0b8f661caa604c21b14a1301e1ce839f0d6930162c285cd0b412fee25586a90ef92956076852317f62952601c4130872168c600c7b70ecd2ffe3c38bfd934a168a5fdc6eb13422b6a5fcc671072a29ca5e4c8cf17912fde10e85a097eb040c09e4bf3869a0d440db8bf181b2048a5f7c1cf038a21fa3f0c8e90036004400c87e097db1e343744beb89f603b429184d897d30b6c12e4be78ce229ca5f2c0e917c703ec4cf4be18d0e27d42714bdf8826168a5eec5190a3e1dea5edc4a9094a14fa539c65714e5158e08684c109f61c94396878d0dde276c2b14bd9847e2f5e2c285b68ac71f9c2b184d897ab17442098ade91f7004447d4bd3912a0cca29fc53f0a8e28125e8c4c509b12f2600d801900221f5a5e0c9f70d112e9e3a7899313c52db62e88bc096ab174c2df4a1182ba284408b4b5385d20faa47dc01b003223ea543c01b00321f1a540caf90fce0e344a0c53b0d3124f62ef86629273196419f49359132224c4d549318702022415a492d897a160a493c4bd0c791b861c086e092231ae43d248e3875e0df41fb82f7023e0d3a464c3170fde0cc444ac9930e6521de1e2837a90af01c425d80cc902b0c6c18e86ac9023058c1e183769007019c06647f78b1227a23f8c86b044222023f7c31706811fb618b833e82db05b423147eb8d4e1ab437f87750c0608aa3f4c2b9056a182c00d801104611cc61de8730814b0e0454340a1814202923f3c65f16a5007641a801c8fcb21043f347e3901e1f923f0c81f0fc51f7641387e08faf206c3ee47cf90621f5a3e6c83d0f9d1f1e40887cc8f5f20e43e347a3908a1eba3a5c8150f45119e415874a881b1274206442d893a10b2215c49d085510a624a8428884f12542134429880a10a2213c405084d006e00d84668023004423340198032119a00ec93100391f9e49e801c8fcb215c00e47e391c600723f0c91100391f76464801c8faf24b400e47cf927200723e6c87700391f1e49a801c8f5f250400e47a3912a00723a5c9270039118e231801c88b3116400e440b8816007235bc74b0d6d1c5e3a587168dab1d2c36a44558f46115204dc7a3013500263d180088eff1e8c3bf46cd8f461b32358c7d70d61163e3f5858e8e7b1fac39e47018fd61c02372c7eb0dc91d863f587608ebb1fc454046ab8fe21aaa368c7f10da11b5e3f786d68eaf1fbc3ae47118eae1c4238ec7570e391bf63f686fc8ed31fb43b446df8fee1b7a3a0c7f70e811e563d787948edb1ebc3b642078fba081a3d9c7dd0f8d1dae3ee876a8db7200c36d450d90061432329c7e50ca51e663f386528ef31fa432946fd8fc6194a36fc7e10ca517ce3e785f28db71f342f9458f8f66163a286c7990a1911563bc8454840f1bf4103409b8dbe026a36bc6d701351ad636d809a80131ad400446b18d62002235bc6b700112a8e32d8aa2969713cc5d34b1787022d2a585cb6316d92b5e0228b0a958b))) (q (q (ReplayFast.packedGroup 6 0x33da59dcb3b0b6d03be581832f01de2052071c6d90d6a1aac40a80e3066133f63178a38983706ac1a74ad183d6076c5ba8d16931b176c55542d395a213ac4858823104223e447f82d310a2141428188fd120610ac48284c10a42241c4c687810f0e1e344db876b134a043c48485d31556306c447410f8826172c2c2865b084a1f7c2d184c7016616c42db86030bfe08a410c82cb021d306e209882111f223fc11085d10b46191c2c28c2f12121a7c5a0890c85a72b44275890b19fa350c47b8365166e0b4c4834b3781e62cdc3ff87f90e5e1e145804b3781e62a2433d89c10c922cda169c365183603cc485882111f223fc28e852905a623f42098d4d0f161e1439787f916060cc4114864b102a19e42ff87749a8733f4568890b1202208c4838d43115a18141138d4b0cfe2a7c290890d157224126a5cc1b01e613ac3ff87f90e5e1e1419a8d4d0ca2104c26c82d311f9350e4838cfd183603cc0938ad1121624044118d4b1a860e341dd890d0cca353c610838310e614ac33d87f90f0a32644814d4f921607dc4828ac11205350e18480f307fe0fe40fb80c10192241431e85210bfa0ac433f82870ffe223c39783671a85352e1848b75069e0ffc1a683f903560e0c05381f905ba15e431d4cfd99fa23f40798c1b1a96353420989069a9b285c4814c238826308a60dc5e1111e241c1b38c1a9a971e2c39787810f1a33f447e80f315a213ac48588231a9623dc1b286a50d422c0c4e08905121a191432786510636240c2158d4d0a76138c2128d4e9a9b2404411869916ce35346a7cb41121135360548ad1120626dc3c684eb104223e447f842516ba040c6a6888f132a0d4430882350b75353621285cf043e16c42db82cb1985352e3c68cfd11fa03cc0938ad109d6242c4808823120e104c6a48905120610ac2608ab9121a199432b8d4b0a7635341a7834d02062d74212890904a6223c2e88c229a9b0ee45ba8aa903ee12f431e89bf0bfa145c57f4d4b8cae242c33289f90f1a13942718103084a0d3c484838d0b7a18443484ab987761a642ba8ab89a9315742834cfd95a213ac485850112062414260869f0d4a34e448688f70f020eec1a7878d020628e434c861f0a76242460ec65b09c90b4e48585170a4214ac482887305a633f260dc221156e1cb439589db134a307460d4ad18cc6174c48386630b9224242c285e10bbe223c47e89030442104c32d84ef084a168c6898b5d0f6a040c4db8ad106a1351e1dd8a39069a315e3088c569a8b03840ab4cb386c608842d38a931965350e11083369a83297419b4d3f873a0e7c5024d3d866e2f141984d3b89822c8e2908b229a7313040798b148feb1fd433d4d37806200f414145f785760ad42fb829c9a6b176c2e24c9b993610f268acd150f512cee59d8a9e9a67034408a4d318f5a2d2c26b4d0786c2341a697ca9f0736272267ec5170a0212dc654857b035e14ec67e852b10e533f6480882303de264447b8d2f0c762ab45df80c7059e223c45685bf12121734698866519f934c62c28cb50d4233f2697c6110c42188c484890d0cca1a8432a8687100a270c54f42d3904617f425b85df195218cc31e81dd05a516763bc89e90e5e1e043f9833509ba167433e4c95992a0eec0ed8d1785ee0fe262ecd1718b9347639c87350f2a201c68e49ff93fe15b2696c6d70d9e02024fec9fd09ad34963368d249a5713042714d29886e16c4693c9b70ec934963378a049a47032c1434d218c9a169268fc2c70e8d30660798c18980b08846024d1d89ca19245394be58a32147c5f24d138b9616146894d1b862e03cc2b189c09a3314ec34a4d17941a0cc24e8c31713a134564d084d89a271e3c3c987b70ed61ecc2d1843904ce16da649c5b10f921f143ca880709c619246584a219a22324c5ba81db14420fe2688c1eb061a1002687c5231a1b130426c8d0b89c634264d0878e9a0f03cc2b18b089a0b1e543964d03934a2b1a680c0f3119133fe51884d699fb1a5c4864c2381e6308a67dc5e1111d1abe0e284d90d5e04ea67cc9e90e4933de26088fd09de263267ac4e517da04ea679c1c7027532fe2128cbe99e31e543e44cef99761a52676c9ad04e533ae46e866b11e533a61bd837306fe05ba37ec6fd0ff1339e1cc8ce583860fb2671c4fb062e03cc1ad8ce1962a337e4f7833099bb073c1b28b2e99b70d941f68a0d186d336616d82dd0d2d0a6e16a829a804f03bc01381410dd6264c4d08333005e2b52665c2290665009e01280271995335e0b2837499ab2be465187e699a319641ab80f919a10a6e106829a955b0c445564c5d8d463172669c4fd01da07141b2813b199a1baa5dccbb907fd33461cd88c8999f0c5c1cd8340999b264c4d0868e98470d9c1108c230c9e1934665ca5d0665067e0ba8177033e020c36886d89993269c55b4c238442308a663c23f159216e4662c7b30e6d330e08581071355043e50287750a8a1ab40878a9a99830c8419186aa997f19742e78cbf0c9e19345648ca309c532fe32e823f06ba16dc3e587c90e761e54564865109c52e5618584b5172932f627d87910fcd32ee30885b09973278c10d872b0d7e2aea65bc30907060ff265acbf70c0a32ce4d287fb0cf132c632b85430d0d32b64ee832e981f195c3c689f909c6303c3434c2f89f2148433d87f90f721e143f984130ba2) (ReplayFast.packedGroup 6 0x373c47a869f0c6d30066e98dbf04a6373257acaf511b518de3328681192e17f431b8d390c2230043c04de78cae19942a1852114e628244028135134232626f2c8d906ca24826f1c91906ca23426f0c04f049e377e5ba80a718360ffa6eec04f12ca23641ad88f30496093c6e087e49bb723ac1ad88d09bb3233c1ad88e89b832dd46e04dd39ba6375e4678365122d374e6df824f009e374c0534dbf9b7e370c46f4dbf86ca36fa6eac7d706ca1f726e9c24b1ba6292c09087dc9ba7013c1b28dbf0496093c5b387d71b8337040534dd18942127c34a4dcf814e29941ff81af0d31373631e863b05ba372e2fa85f89b8b37146e4c4fb1b8f13c44b54dc590c213b442f4dc3918a0d6c4294dc182420d3a6dfc35f118136f62f284eb0cc536ee2f28db980ea0a1a6dbc5e5057f01cc14341fd83a20f741b681fd057e26aa6dac6a314e536ce0d881229b63154c34c425784ae0d426d7c07b02a900c60a8803102a936b66d6889106ca21226d6c36306ce214a6d5cda911220d5c4464da986c60d6446f4035806a10826d3c89706c6244a57ec0f90a562f3419a865115fa2a225e6c72d1332276c3fc8bcc9b4b14ac64c4c2389fa17446114b3586322cd26d1c87d108e34e44374da1801a005c1184b838bb6094c5c18aab0b7e0d441a6805105be06dc0538da31b420474037842b050a14140638b7b02ad368e13f80c3050536862ed825315560d342df82df170601441a881b7014e198c6cdc0511b3628041418285001a005c1818232966b03e419a872d1332276c3fc8b3512e2148c5c24d9f8a4e1fd2599c665166536761b283ec9b3711042154a879326270c197864b0cf921ee43d8a86992727f42b34ab1884a195c27985431926191c3268be0945b0c643358a2d065d06a60d48ab0841f0b5c16d820e9b33006400d87ce81b7036c28a4d97801600cc01c80cd14c935c66b883429b2b2c3c33b4d9387760fe26c8c6670bfe19e26c7c4db0c9a167a63dc58718f5363618682fb16ea029c1a9c11f06a5362e58e8a489b13089c302832f0c9619e26c3c11f02a93616161856f0ad602e40d386b49b070b1416085b29b03086411488150d56039e07383309aff0cbc32785a29ac708643564d2f8442169a5b5c1eb16d52b3e1828ace99f709e42254b6b83b6029a553cb8d111e2a9a483c1e70801223e30f869503761a5a411cac9047e193c2d942d386262aa43178b6a825b270c4d084d70c9219f2087c2d311ba043c096835b118504b616988dd1afe196448586651ac6014c411888f021e33ec47b86a1073636044d985e1120e34bc33c812d0ffe0d143aa8235155e0b8414249079046223c6bf890b0cca0b4c46e8cfb11ee0e6c35086591b0227e434485e10c2217f44838605115a0c1431a4d819afe0b4c46e8cfb11ee0e6c48586a10cb2358c087874d07da04b468088c299f7230c411888f061e358c0298823111e33ec142823505a6237418b8d7f0cb2358c0298823111e043c1438211161a1c944d98343021a240a6bfc90d11860b4c46e8317021e270439289b30f1a2a044814d7d8cce180433c4d7b839e1a941f94aaf8d422aba6b1c10f05a623746b189029af3148459b4d77806601e26b1c8c313cb13c4086831701e627944e04cfb99f6208e41189090ba6358a6bac3bd0f8135ce28d85250eb908ee11d8237135535c6133813c9ac70b4c46e810f1206043432f8d63104624241b088c3120e13c40798b090e4a26cc3c6834315d62d726b1c2d311ba0c5c461482391860b4c46e83171ac608fc32e85a9021e0d8413081271216208c2ef8903085a043403b8343120a1ccc27a89a11a71358e6b188fc9adf197408684f7084a35b427386510c9a0d0c66285b69adb19743cb87930e761ecc1a1864f0b6d35ae2e98b40931313044c44d698eaa1e5a6b3c1cf09f614842b545c58c3e171203bc501096e1124227803500ee03040618ca90b02143c5854a098d1628242b54d638b9e358a10ac5ff042a267a6b2c65d021a10945ae4d63821e230c48384fd1845353e07280f10d55345e28e8a0499ef098c3ff867a8a1308fc1cd86a10cb219941ae83170fda098c39987ff1016264c33c867b0d122df44e889e308f2184c284845484c70c5c1ae87550e5e1cec13183ea90a319642e185bd046a18445e087ec8bb317645a0410f821e23f42ef8851021e296447e4c0193f232c247fc5031abd21ce3c68b5c821f2144439888f021e230a47cc59f180210da410c669098e353c33d410f885e242c41088f911fe241c2f0866309d6140c68b8903120a1e043c38cf70f1a26dc3b589a5021e24226b0c235042209fa6afc5e10cc5345e48585031206345c4824263867e098c1974d5d8f86356e4d084d69ab3197411f8abb086616da439c87310a1355e2e8822108262a4c6174d5587d60fcc673839703a22812439c8731205354e1ac872f13a121ce439890919ee35462e9866299ef10bc411842b1216140c482852119ee1e044fc85d30b7a2d04308890d0cca1a7c6584d4d85de07441f94a19882a104454a487390e610942e782d311ba08fc32f842f1a9a241a439c4250b9e242c28b85210a562414439850303d213bc26082d311ba197c2be85830a76128c48384131431353e4e1878e9a9b161467b85b71a971ecc3c342d385a6230a6a1c9b719df14ec6774d178a42)) (q (ReplayFast.packedGroup 6 0x203c216885d0dfa214c1af884f109a219c2608443065618f425d84451b7a0a12195c2110bca198c27585fd0cfe1fe43c284d90656133c335810f078a1a5c1a6862b19f5110e22184210e3f121431e46fd8bca1bf231bc85d101e179431b886910ce1a9442986fd9bea0c3c6e78aa700e612ec6db842d089618f402083e48c6f1a7c43345978396148c68a44198cae10622b4c5e5162110662a1812e85e703b42958bb4826b1a8c3388bf9063e30aa097c4c1083204d409782f3162912ae5898860883313d4290856b0f4e1ea43c689a1153604ac64c43e5890a10821ecc37f16d60fda179cd09153502b646d835b11e900062f282e105421bf4217866309d6140457e8001015a0bcc0878dbf07b2344417083f9054237645328dee87b305cc1c18ddb07b20f8e469835b11d90f66260866b0a420f641ad88c71032233464f88d50c0a19f43f987f90f0a10621ecc8c1115623bc079860515fd0dae34f8bcd16a10bce6df837f1a220fe41c683b5146625a44aa89590d3e379a150c04b009e0a12056cafd0bca198c28084eb0dfa300417080ad021e020c6f182a1123623142908d3909821e043c2878d0f560bcc491869f0a8618dc251856685e70f141a6834f0d32094c081853b183a247a150c3e507b20d944698de715ea0f141a6834f0d32094c081853b11ae359c32d87a7019f1e3454d40ad8bca198c57e850109d61bf4170866b015a0f5c1f283d907c60d946eb8de31036234c2608de70a422bd433d87f50ff21ff429d87850f5a1a6426b856f16ce103c2518073050a112c129842c815b2bf42f286630002140427586fd18020844170842f0cd605cc05688d51036234446788d3118a37dc51088db193e1a7c3028c96815b03cc18c8b510e4a1cb44ed80ad0a4234e45e68de312aa20c434f8df712e502b661f866b106a25644ab883312d625d448d8df70982326450b897b08e6147420d865713d2161c2c287f712ee033c1298a0080032bf42f286630a0213ac37e8c0104220b841308c25170600044b588d310fe13041b280f30a56246c26c80830f16043c3978b5080030844170842f000202b408780830982378a056c66309d6193432486430a4213046f1896f11a221f44b680f3166a2d4434f87250e5a26644b989b713b61fe46a3859709bd0006108800081070ebc1a6834f07fe0fe410481ab02460df400682328003198c27580011b4621bc441887d0f021e2c1b280f30cb61e34397887516a237c40878887075e150c5bb834e8003148419c866309d603b40e38beb0f021e2c3c2878d0e5e1be43fc87ab1bda05d40bb80010c9618fc3358335021e234446d8df1078a231434c83e50a76359a000c0ad0a422bfc33d82a108f60f9417987210e3e1c8c39e86d10de61dfc1b5808309562d4400085690342142c0af4df9875e0fe26f6c6650d3e19ea612cc2510e21794331850111da2bf437e88eb09822fac3c287f90f161cbc076852111d2207c2758c0104220b846df88c1066a192c5448aff0d3e17f447a86351bea187c6f64c258bca198c28084eb0dfa0b841ad8dbf11a2234c43784c1021a197c07681c717d61e043c589b30f1a1b0c3f381390a76150c02988db050a08d434c838d076a0d1c18f810e95fb1bf4600821105c22bf42f286630a0213ac2178de511b221044c38971107e258c4b2893b12f225fc1ad80f30cae13042a188f31bf228841bf810f0ce20c6419a87250e5a1e344f489db1536161c56a8c2508e6041c20d87f69bf3261c2a184c10cae198c2758b83110a071c2918beb0f021e143c687ab153615a408184a31bd737341a84afd8bca198c28086fd18020b846f288d91ba221041ad88f3077637dc1a68699069e0ffc5c182790372048c0fc842d0ab20034064845b0842112a37ec8671bd6214c1f286fd1386300442e880f04220b842f2866309d61404426835f10c2218c57e884f0a42211c522867f021e17f4302884b0c7a12ec0524deb8dfa270c4d08deb10d20b842f2866309d61404426886310c2217c29084c1162a03e44238df510ba203c6e7898b1a22212c1bf8605021e19ac33e4df787760d341ff824f16d51bf66f5886910ba203c17085e50f1e1ea458988610cc61484275885f09821bf44298df5154e37b4432865b1be137d61de8df38c461a5a6f6cded1b9d37c61dd8699069e14ec5bb46fd8cc6217c43184eb109a2c4c43082e107ca0f8c1af856b0ade213c29d84a30d3218f45c683c50bfa2194087867f0b0a196c33583190df9314632c8c510db2151c34544cf8cee1fe43dc85a5099e166a6f5c2e10bca198c275850110c2217c2608543109a218c43385210cca1a7c509cdeb14260cac69d4def87f210045d281ad014e0b6c16f8285088a18ea68acd150ad537b6039828514c6097a6f5c7a70fe6159c33b84a31661284e32b8c0f142627a26f4c35f109d36f642e804f19b2029c6e7885306be37a2600cc011b7a17941708ddd850e09fc6db8b1310c201b42f28663088a217c42e804f0c760b7405384c1109a219c2908ddd1b9e214c1ab8de9909e092c52581210fc5377631e85fd1b9a21a4332869f0a8619dc6e9cc0f0fe530066de85e505c20a1c036827f009e36dc3318501088a30046ee8dd3119e2344469863d0c7617f416e8dcf11b6199434f8c969ba7013c1ad8b630c76378416e8ddb11da) (ReplayFast.packedGroup 6 0x18ae2f0866309d602b404280010c56184431a85fd14262164431885f13722192509cde307de0f6c31b89b98826109447cc5cb0b0a23e2315c9b91bc62bd41f783db0c5618da4dcc85910d2218c42f88650c57104c32b84250b961614694461b8bea18ac2fc8dcd013e29046bb827e8a2b199434f8686865718d431d8481019212fa056c001010a0cac2f0830f05422d8c3318507085626e42de85c30d3a186c12687c107fe284c0538a33037606cc08780ad096215dc28a8bc90fc2004400c835b0fc502b6200866309d618f42bf85fd0a2e1224307829f070602b44348867109a217c4238671098203e457f40ad815a376c33884c1156a2bfc07980ed193d2ad646c835b11e5284e04e8ac5097a18f4307845b0912156c2bf49b9861e26e413f8285006601e404f8995097a17e42fa863c93730c3c6e68579097a0ffc16d825f001e01e4531432b8bc20c3c1508b630efe2ee42158b75131a0cac25e8dea86570c3c1508b63076e2dd41a482850b86031431e8dcb0c75021600080850656178433188d91bca3744420835b11e62ae4283432b865600043bfc5e10a0e198a195c32b010a17841878df50cc60a846e887c11b9e13ac55c877f07fe265425e89271bb60ed4349861d0afe17f4260810f0a2e12243358aff0c1e03cc076838310dd0cae042800107b6375c6df83ef0dfa17841c28419065618dc6f184cf124e172c2c2865b084a26542fe86110fbe26e42d84a03878a1a5a500c4e70f331e543cc49d788020fe41de8b6a9363130429580ed15fd26be3ca87bc8bef184468c45b58cfa1fe43c287b919550e1e438838311550d7e113833482cf21f41c188b4810b00044078085109e0d7c6e181670bb60e162158b4082cf218c42c841310ba203c43285cb0b0a19742f0830f1bea373c0b387df0b4617f410889b082cf0c3c407885d1bea373c2f0866310c6161442c85cb0f6a26dc42c885f0a0e109465d8994810b0214000841910c6216442e880f0bc20cac267816714020eec1e28349070a09fc14282b1135d059e407885d083217842678663065621641a8834f04960eec1e28387070a16d403380890fc617dc062863b0c7a2e2c349860d0032059c283852f0a2917de06684bd0a0d0216431800110b2104c426886710ba203c2f0866313ae214c1af884f08320cac2da84cf14060d441a7825304960e341e28865021e172c2c2866b063217dc14382110b461ed43df873f0e5e0dbc5a8815901c203e406f88470fc602140c545f784f202ec06285f70c7618f430e86930c1e12244df85069407203c42e85e10832133c426832b0b6a198c431841314020e341e28349021e366c13f82850cd60c644c6821101760314432863d0b9616142fe85a30f6a1efc3dc873f0e5e1fe41b78b510cfa056407c85170322211a500c1030cc613ac34b834d0c22187c11a885f10ca196c2128b5d0b96161467885b28b6b218c42e880f0b6a28ac0d580a68b6b178406480c10c7618f4142898f0c2217f411a88650b9616143ef87b5136e16d4212885e93af17841878d931bea10046e780c9018218ec1428a630c3e097a3bfc30f07f235d420047018a421c043ef473d9342270c5b047018de219fa37ec013001600546ea46db809a013c1a844ab81ba21da20cc24f07960d321f7c9d7122504be13f80330509019e1818067010708bc143406d98fe139a000c419010601b42f2800106ca0fbc2558b1112360eec09744ab8ad225ea1f7c5e50cc61064036808307de12ac57a43ef89d61574036800106ca10642f28dd1025e0eec1e283cd0796209c6f1810f014e03cc260832b097618f42fe8de50a4219ac57f412f8bca1a646e88bb3069a0d3c66c82530372029c21681230ab201cc006845b084212ec22540018832020c03680010bca206c46788d911b62c44469852109f61bf4462832b0d4a073c468844107de18dc34c865b0a7604ba1f7c38d078a043c33583ee883301b404180ad0bca36fc6ec830f05421bf2041c0830cca2364041866500da0d6c20c86db0ad225e220cc0830cca23ca041c06d01061c0439e835b11d60d6c20c88f28e7b01b438080831bb6236420cc4f508311c0604186db8d0201b42f2866309d612ac36d40dd81ba36ca36dcde51bc6106634f84188957179418782a116c612ac1a685dd16e912ae18784410bca2d8c150824f1b9a12ec6ef408380da179425586630a0225d4469883512b225ac4bc836501e6130432b891b061e11044bb85850106043c18c89e90b3a1c94295833510fe089c6508a2081070ebc041834d1b6e378231bc8d706ca247a255c06d0bca2c441f143d9875e0dfc1a7834d049e0f6418680a703622ad21edc8d506ca2472036c4ab10ce2134431806d10d218dc2f286650a420f6c429830f0cc613ac42f85430982284a1edc55d1b8a148431b806d10d2199433d87fd0f5a0f6c42f42018b0a19544db8665140a1ad42ff86130db61c042dd8201048d1c8632a839d0c2a1a221edc5210a862b041ed856a8887094c6cd44418bca198c129898d08820a12036c63710ba203c2f288670a421bf4429835f109e0cac0368539154d0cae1888aad16ce110a036c5e50cc613ac6ee880f0bca10b442e86fd10a60d7c427832b001a01b40208a010896093c25d84cf96ce029c221ca03069d0cae43188650b0a1794331885f0cb6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f642fe88f30d3e19e43ff872f186e02b455c47d98ce223b431c863511e6177c2f0869f11de12fc6b880910571120631d84810c691b1603f881f11d2076c55483f880ff36dc03f4225844e28b203fc07f062610020bec225102901fe40f88e900fe237451989e706e901fe03f840081270c641af407f91d2207c36288f50ce21f64455817d05c20c3c554888d07f606cc0dd819100fe00dc04984830afe23cc476869f11de181410e8a2293cf28cc0b18aa907ed1f6640f88e91b8205f40c781b307f505f60be88c08d8b275c0c081db15510b3634582cd0d0d122604d87d8830310041fd831314c905f66ca88f302fa145c40f88e91b8a36cc6bb8dcf109e03cc55a818111da13ec24488ab166e1a7c47a89e71b7d12266d9818111da23cc6ca851702fa35dc6e7884f1b8a22341848cb70912237464886c50d3e23d2244c81f11d228cc044818b06e2144424487e08d8b0e346ca88f31b8a145c0be8d771b9e213c55a80f3103e23a44f38a6511ba33ac044831913a6062c39281590d89373e40f88e91b9a10041fd88ed15520efc47a8af111d535de6e2888d103e23a42e485df11ca23bc2098c23109e10041fd8aa9061235dc1d988ab09d633ac30285b49b6736546e2888d02fa23a422e84650a6636cc2ef88e511de308c427850302a22de40ab4db388ba11942998dc5111a145c6e6884f01e62ad447782211b662ada6e6c5030cc5370e30284130b692d6e22e8b5a9b2b23cc40f88e916d6076c55481ef11da370c0f3884f037a145c27d80f31b9e17f46ca86eb0f5215bc2518dd51b9a18ea6eac0f30bbe1784472888d156a2b626cac9a1138636526e7c1ef103e23a45b581db155207ac6e78dcd0c7218d42ef84be9b9f207c4748b6b03b62aa423f86391b9b0b7c1fc4dc38d3e37d447a4dbf9b7e23726d9c72d13b6326447541818a5e14c43f0417d918236cc455818102fa03846e188f29b8b0c3c2004dc38a2e207c47488ef1b7a23741ba83b31b832aa42004dbf91de36f630282270cd62d444ee867c9b6f0c242004db3861206042004da3852a0ad26c2c16906e92de6025840107f60b440618b789aef055c0a8804b036e2aa26bac981073623ba6b8c585111a22ac2e68cb49adf149433f44418882186a6b6c52b098213bc5da46fb843e084c35641d58df607526b3c38d0d311f162c28659047e17342db87cb0f8a1cec4038d39952e2b2239bc3590442161418b865d047e0d0c39987370f6e1afc3d98d390b45302e2e68c0a999f19646674d658c4618d2605c5850cba08fc5848c0b0b6d3566306860b18bd352e29180f9098213b459c4c3f80de053a296cc3f0a591abe07686ae99730d6465c4cbf86ba32fa680c35b1a01346e1ad8d1a93a30d644e84cb186ca30da5a5c04f00a21702578c5210d3e199433d87f313f232c4276878d0982195c2a187f90f0a135c3fe87ad169629cc1668a9b03461264022856b0ace02dc2358af08fef100c3fb452d892e14b26a3c3611ae12cee32f8b3a9a7737446e74c419882361262ec36518b934e62e78d5899730c5c65c4c7f8cb631fa09ac65702692f6e24b8bda8543195c15047018b961c02568c38315a108ee023823a9047197441149c78d4a271a661c0451985331e32e8cc69757125c5d54be18cae2f8229fc4970a7d2f4e1ad8bd29a33004c6e04d1589da34ea60cc367183132561c18c9498ef259c63b4935902624d2515c6db145518ae00a862a93cb0d6c4f24cfb89de3592679c6a51acd33a61e68c1a959f18345674ca589f634e203bc5df00ed2c261ac8b0898e719a46524c4986d231ca5fcc36918910ab61b082ac95fb0c0c57e47df8b961f7a480c6a317f1028604e80a091f7240447d440d80a21032216c051085932ee106825c97a70c5c0798bd3068532ae57c8c9b8e761de2357c52b0d5d325e2c284c1084a13bc20985b71a96136a3c4c7890cfd31fe2778425098216142e584130b461ed43de878d0eda276c273843909b6040c02980e102a530ae11a8636984b10dc2af84d6983b1f2c600c71104d92fae4f487b497af26dc31b4bc3818201ea5dcc29906f12dde3fc8a4496c3043427a8cf296770d0c6b6873709ce1ecc63f45a18de219f2156c23f0559105e4ee867e855f105c11485a2855b173c6b742a989f61a946bc417b8d4a261a0b7c5850b961682043c087001a010401982ad05520abc1ba80cd091e05ec0b741b186f606c4674430d861a0afa59ac3af06992bf61178bc28273040c09c43c1849e0f041a64afb9936135a57bc671021d2b8644b836711952b1615d82b706fa0a72560c3f907f60bec5b54ab9956a23041b0888a956b0d6c1b3888c9427228446a835911dd1bf60768ae08c6f172c5eb462b802e2bea254c5cb0b0a2f7a1f7c4a903a215ba1edc5cb0b0a2bda19dc33b0b6d04ae056812b13710a862a18db50c92138a095c2a1060a178433184eb015a0214000861b0c561bf4556880f046a04ac42c886910c6217c432885310ce212c2e585850cae10943508605167504ae1ed86371bc62bd41f784130b96161432a8425025616da407c351036e0d32095c7c30f9226843ca8a1702562d7237ec6fd101d18ae6eb885c8c372634215c05108550a862f080ad00020a8430d89b90856263230dc5e1010a000430d84a30c5526e66df8de910a5186e31e861b0c75) (ReplayFast.packedGroup 6 0x174c30f8b41111e198c34a842b087e14042ac8b8d0c66116c232860f16962e7a703c8e90c8a261c4b988a7130237ec11080f312a20ccc3968b1313b632944bd4e05984625fa701cdef010a3752494cd1101e624a2700cad1177537fe4a885e5114d37f63ef8a31113537ee4538c23130125864b08d989bef27bc44d4def930a196c4b94ded8cba25326f5c9770cba23b268ec5011a3937a62808d9a9bcf260c32e88f2913713f444d4de58cba22326cbc97d0cba23ba6c6cd8d1b2d378e48c865b123d37864a6865b128d377e472865f128d3776477865f12d9376e6ec88970b96228a6ecc5d10b9a25326eac8a30cb622726cdc9770cb625aa6ccc96d0cb625f24ffc1cf13fe0fb26c6c65d1b19365e478865f12dd344668889709b1b196c4754d1d92d6197c4764d118cb6260a5cecb71173a222222bc4571a21083e22b820e96f3115c5bc4b6988ae2da215cc4570571275e22b89d68303115c0c042b388ae0aca0d4c4570351346622b8d96992b115c6c64ac188ae2b02647c4571b310f6622b83d89843115c68c44cf88ae133a510c4571441300e22b8df695a3115c5684aa788ae2a9a169c45705a52efe22b8c9496d7115c5b54bbb88ae3082556c4571559004622b80108033115c00c42f788ae0bda00dc4570035238e22b88e296eb115c5ba40c788ae031a5b3c45716cd29f622b8a7c94cb115c5324a5f88ae297a5cfc457177d28ae22b8a2a962f115c58b4aa988ae2aa251bc457146d1f0622b87c09317115c4c540a588ae0292519c45714651cc622b8730814f115c053499188ae2642591c1a30e8d26a64d4832e95d3062c0ca851102e12aae479865f12e1258627e8961138125a66c882190fd52596079836515c925864f7889a91d31964474895d8cae23aa474c6570caa25bc4ae88e90cae25846d4898d1139258622b895d024e25842ed8253155616fc36d834d101e366c5dd496192ba13ac47486430c7e227c452869f01e62c8a03fc8df00fe21c24aec65511d235446af88a292b30314065828492ab1914394c729065d2516087810314c123a632b88e9122d24a62908b58922f251c611896c91d30d9c3218645162625c44b6896b01e6088464789ef0665233e57485a288db15ac236856c91670e541f6489b88262b5243dc5431a392176207844a905b1adc3b14627821a34022bdc42509c512860fd89aa8327023c0c9449d83ce0fda24dc543153503d607a833689230c7c19f44618a2e2e8222bc491122e12744ac845710ba140c23044578942126c22b8491122e18cc2ef89450ba625844aa84250bc2226c4ae8639061222cc10e85850b92017427b8c02893b2594250849b08ae124448b86330bc2226c4ae8639061222cc10e85d312c20b84302857b11d21274467457b92ba128424d84570922245c31985d312c2161431c83091166178444d85c910f6189c65a869f12d1124622b849b094212442f08632892312444b2449f882613042a184251a26138a248c82d113612444ac857b119d124647486a5119e128424d84570c66174c4b0863905c225744948491093e14243ec8d6712d120b644d895d08ae24a441684910936128431388cf0c66177c4a2857b12b21a94617457b8942126c22b86330bbe25144ae849f1846217428185810af607a45cf4dbf820613a25e2cbc5156d35a608e83509ab3086c19b46cb80c21b2c35a4ba385d22af2595c1d10d7123ee11f833c8fa70c7c3e9487b893e12846ec446183ea2e8a22bc45712b9117e6b484e288af118422b845f0c1d12761ac8b2a88bf23ec24e845f0942356443d8dbf12c121ee2fe887a9b8308841ac8270948f16142128a470fbd21ee43d88ce8f7714843dd87de90f7370424d84a1180a1ee43fc83b1122e0c2431d85df128a30143dc87f90cca21ec33c869f12b12d8e1ac8b9890f7199424d849f180a08843dc87f90cf219f43508517122e15fc0de887b1832217247dc89b1baa0c142f08b628c4f117c230849f08ae1284335866511f6189c4b44dd987761a6a6ebc2ed140924e61ab8317073624e26eac46108ae183a6e8c7190549373e174821b05492dbe1ac8b6e9b8337444b44dbf8ba616f243dc45f08c2115c0fa81e712b2149c43d4db78a2e15ea547c31904422a3c6024d1186fe34445198ac09b670c5c1ab832e9b53140421549c587d627145244b57834604ea55fc0f310c5204650689a287631a8454f434592fa088446b433d868a191419e42978e5626644d287f9157d083e1c08015052e20445df829707022d5c1d8820f0571365661188e49aef201434447278e4e04ea6b8c65711a133ae6d488c506ba230265bc64f0c820cfa55ac4db154327bc5844a7798da03a43554931954234ca107c381041e2ef2159c29707020dcc1bc81b3041e00541d88bbf05651fa63328a728bf7237c1e9c31715f10ace3f482b8841f0a5c00a83b107020244044801b146629f41bc81b3014a0f4c10782df056617ea3f4c297002a0e04116893106f2083c0d980a685730ae430687e8945b23544ad893311de25f4284891c93cf141421547d986ba0fac50689d08fa70e9449c46c59326270c544833081eb03d440a43b1870205a453b41db81e21f4a056c3b106ed01fe46088e900fe07ac40f86c51466237453288f50ce22dac16f82db05ae07bc47681e7109e076c5548b5511e2)) (q (ReplayFast.packedGroup 6 0x19946b64d418442104c6a04e218a0a13ac6f78de71c4137760e58ddc9c4313ac70fc6a312e2312c4424def8d4622744358c4b8a86312a043c50509d6021c7098def11a6386660688da9c27248c48c891b15e224826f7cdef108624fc4b38e1312f537be2d48e19125e227c4a4836312f21a843328def116e0e040878319072a25d411085d1082624a470ecc731c1217fc30189ad0d11386670c8de71c372bc444e4e19914a0d8c70c8de3021d38661c08971019e22f2043c505010e385e46d8843127e259c4bd89231c27229c4a88363130e1a94642cd571301021e04388d312d6227c48d89790cca1a841b18505129220cc49785a909d61b6c4ba82210ba2104c6598c730bfe180c7048e0b135a1a241c6839d069e0d345d5811f04b202a405349ad8ee62b7c4d68c849c170b343b986869c13202c402872f0f6e35fa6f7c89f11a637544ba4087810e30364688af111b1021e4f3850509d6021c48c89130a86248434f85210ba634c460685149a631304402880913421e546984087810e37ae44e8af11149021e2828363010e043c6f38de3872a0c6433886a312e224ec41f89631202202c3aa872f0e8a22cc1f589d3154a03a407d81fc952f051c68840878a0a13ac6f58971019e150c36d84eb129e22f415983711bc61f94043874d0f1a2a6c0818a6d1a22053c53a8065014d021e15983711bc61f94047801f0982258c41f85430db60d8c35184eb15be021c1c6839f069e0d34081811f028e08d412c8a9b032a029c3cb878f0f1a145c054871113421e9c2b586d909b2135c53b856707ba084c21a826c810f0acc1b8836307d60fb417081bd010d0dc607e80ff0fc9021e1598de30fca023c0ca818b02c605a42998b9b057211fc15d8371010e0292067c54306c61a8c49d883f12c6033c3a6874f0f1a27e44c98a9b13c6040c5768a96819f0ba42a183630d460fac1f9838d03a20d3c0698103019d37b607e80ff0f9d37ae2828de795e237826f1c11d164137861b186a3105e254c49589471aae25b26eec6651b3d312e260859681a7086c17483630e4a1d344f1833707d6034c18d80fb1895375610d85d11b370d8c65a86050c9e24a2604c2e91811366607c8665153a19445da4c438436310a5a6c6650d46148433d87ff0e5e1fcc4fc832f066e034c18d80fb0d561ab436c8c070a8e2d326cbc0e903f9310e1b18aa5141a310a536c25914d935c64f783369a2307945154c95806601042254bdf92a2195c4a34b3f85a635c446d4b2182ca037a02fc4390166017a2cbc0f90b2d2c7645e8383110928c631980a48c8712ec5c6464184a63252221cb1d0cf111060f881df014d0b4e22186411bde11043218d8d03ea37345e586db05a5190e22184410c8237bc3218d8d077636341a7804d139f051c08f8aa907fd190e22086411bde198c5188d971bd6379c29085df139e190c3c385e1134a37741108bde94630eec36d834f14720d3408f82dd014e07c467e83fe8883110470986419c12190232cc9870cb223ca320c4410c8225747058b211aa2140c28289e7167e2634688898112a2229c2098521044217442d18a310c85344631f86570d3e20bc4a9892b12da251c617889c967f25ec32b896a9643261c32b89708887110c59f8d8c9523079405349cf9bda23924aac0110032006c3d74645955a263a319c30b03ca273a065c633019618d2221c9550c8a11042218e1311fe11042218e131bc6366c5358d991bc2344431f86a50a422c8432145398db62d9c52f4443888629ac30d44438bb614e422146458c8a110470b8dd51bc6384c1b185030cc617246cc82210bbe2a442098de09c2f25543228e0d8ba638342158b409c1b174c5884645967e18fc3228dd51bc6366c1b18d110d4a38346cc4e1390be196c4324a918c8219145484b4b8c3e29645a54b3f9c1225523acc4ed09f2251a038c0710eb107f60e181fc967b01c4053475983ca055a3abc41d08521d5c3ac495592aa2572321c643082613e426b4655967e195432c88f092bb2cf432c895c92ab384c4aa4e1580d200c40a980c7007a09f2709cdef1c23094c4c6869d00a210ac40785dd014d383e1f58b2d04d52f7e32085d117bd25564aa8e0f0a06198c2e98dee9c1f1104705c8690cae217a5fec72b08262ff24aace0b0c7e19144aa88a712f6261c4c083630d4a38362908221195a19ea4aac65712e222744b5896d0d4214841b1822112a9382e4918657123137be6f786550cae25ba703c6050d79171e0e080e2881b171c20685be8b8b175c2e243d987b2013c59a4e0380a610e26fdc9a70b4937a61e283549bcb093c0534c8f8022323a6efc0190022006c00e49618032006c00887cc92530a5c19745d58c3e175431948e98036119a220c12711d2110449483671c0524a622086430c8a24a44b08de09bbb37944514929888224f427589291bd1347631180a696972d2c1c24b59914a38144a744cf9bf62542220c8e9024e133c5ac808508822bd25acc4cf06ce23a470488a6899f23a409386430c8a381c2ed866309d6382c2208539099e110c6ee80f313822d64396852113b6347444d8dde8883211459e8b8304a6110451083f50699382e7048e0a8887176c33186db0885133e2ed866310822aac221c4cf08862632705ce070bb6198c4748987167a248c154898d1b5225ea703ce071c13) (ReplayFast.packedGroup 6 0x21fc07c8c8192f21a846b64c4b92d614144a48425106a13ac081811f02922d743c987b30bc22ab4142823507b625d2238c0c7106a1184726847117b70d441278c4a88e3118451e80c7003a01a454b44358f66194a063c50508c2021c27580c7028628f421a88c5123e2464489854314de10942388874886b13ac351843511ae25bc26085430b2e220c07f880181fa1f3221ac50509d610d453788010f2129be2a180e101fe03f423384251a1a14841b8443581c2141427588d1105e24ac4a38ded10fa387c218c52303961a8c3328ddd17422ed43f987f90ffa19344db89f90f0a1eb439084df0ade2f6c21a84311901031e2828461010e13ac0638103009a047c0a48e59123e24644898543084a17845568a9b050a1e4c11a87b314dd39660438e591cbb38fc4b74e59818e118472c8543020614142758a9b0f261ecc72e834d046a2bc44a783db12fd397608f804d02920d2467fc5e119fd39660a4811f023a013428285e11a1e1ddc72c87ce9c9308bc7244e598d46297c0338e571c9322d44a3821112da16142e584130b461ee43fc8a4912e1343e026834919ff2ab414240c78a0a021c27580c7123e246448984251c561e4c3d98351046a29be31b891c88e303e468740c788c2021c2758a6f069e0e3472c80c711ae25bc72e8882818f396428284eb0f22200427585051cb21e441a7838d002621f40e58cff029e28ac06380a908e133fe1a78351049e004c03780a70366037a3c8c6a311a2232c43785430f2111c6558850509d60844238880195e2387a238c4eb105e24ac4a3887d19fe03e4291847109be136420886510c920cd44008e4888e31a8c3c0878b0f0a27e439786f90f560cd40bb856f0c9611c47244e5986a2093c0098e4d1897029c0b0c16101bd29be3518461147a021c2758a6f1cbe01a472c88d712de312c4414e5f8d461f5c3e78c4b0f8d3966230814f14de1b6c1a780c71cb139762a18cfe9cb32ac428284eb0422396472dc6a313f9396628288d1128e21f44b685cb08262b8c2c28bfe956317841434a6f8d46118451e808709d629bc0878671072a396446b883b126e257c4b787cd063213045f385431202007c558880b100a147c28c87450dbe0dbc1b685f1040a03544cf4e5988c229bc0878a3d0a0a13ac54b80690f9e119c480842510121e547154a97952e053a537ce4d14de0d3c1e186db014d395e55682869cab0fb41f580b505ca0752729c0ff1ca5393e7268e4e965b27e45964e5381fa0072596c78d136e138c324864d0d162cb42db4e5180d203fc726814f1c9f07640534e4d80de07940a74a9183b22a42725c211050537965d98de50695392635186890e42184c29f4cff8a46072c3518a090c92165a558c6a312121f340348671072a053c0de8a08944b16142098cff0b451e4621281cb0a461e447154461810e13ac23088c5122a243c41289231122246c48f85051232244c2a184c1084a173c271878f17522472230c08709d6049c55888d312f625dc4ab892f1066227c282836312d6252426084250b9e25e435086651b32118408783950632310c51283b1174211e428e8d771c9211526bbc58b0c261b7c6bb4a2586c61fcc3ff873f0eaa2fea230c4eb113e0d8c3508d9910fe289423088b69b3314ac6cc446189d60acc1c08a9717d2040c08e814316ba00743c7808f138611840ca4e4984421614723ccf915492ac604384eb1562236c46b888b0a0a391646888cb0a86130421284e31c872354642c4131a252ac60438ab1108624fc4b388a7130e14141b186a5190a254262cc0f91a96192c68a4be986a22fa41a74a2586c60ba410d8c5916a60e341a7834d020608d45128b5c9bbb1a8c6ee4a25944a09b2558cab106c637aa558cdeb0a0a13ac53b8e3f15623906578894e9c7f2bc44c14ab189d6141453b86a3084a173c7158ab10f1e1264578893b107e2ea44bf4a778d4620bc4a9892b128e25c44b786650a422e843f987ff0ff21ff44fc87550f0a1eb43908ce507de2d3436c86b50426087c37d8a77098a2c5262cc74d0ea21e343858b5d18b209b2580c99313422c0265dc373069a0b5616a8cba83a70b342b58567186a02de05b81d29c7b0fac1f682ef03a938ee37381149c7307640c54bfb8ce20c644598c3d032e07541ca80b507d515b6441842510f113a6022804909d111b61f8846d0ada0bbc5fd4b3d80962cf25cbc01302ca2e5c0534ae995d206cc0c54e378a86367e0e58d9e8937126c4b84e3585d20fca719c6890d1a19942a189709c63148c07c8b849c5f03fc3eb41c985de301a0dfc1bf03921ad2716c6fb01e92f8e18d831d17c533961cf8ce49c57150c6954e29856618cc052801300161f3a150c9f90f1a1014150892a9c4f01140248b5d105d389618e811481eb03d41974d97954a274c1f5821f1b2d2ea620987b7134208845d44be583fa0faa5d4c5a317522f542c3858917c92ea620987b713422ea456d49fd8a8613045788885129e25fc0e58523082627f42b54be78a862f9c4fa8a9a8de31bc42d34087810e38864f3898c810f13ac0438e2111a6231446d88d110de1a8c2a181cb0a4615ac3d3878d13f22a6c081834f071a1fa446c4e21810e384c28284eb1c42229c4b98951110e0d8c26080f91a822602710c50509d638844b5889f129221fc1b184c11c4703e46a089749adb))) (q (q (ReplayFast.packedGroup 6 0x31fc1088227078622fa08dc087019e24c45118207114e25ec491817b12ce210c19c88db0f22221c4e2806b04b22cf408f811b04ae1e8a498c207019e229c4bd892302f6259c421833911b625cc2768a2b0982033c453892306c6021c4c2893100a625ec0bd8845149a26044c38585044229bc4868a31117e366c30289a894df19ac53b4a4d930a24fc421833912a211c44c04207819e288c453897b124605ec4b388430672236c1038a2b8f22221a511c90f12f5081e067897b12e613b404380cf040e260445388db0442248c1b1897b02f621144e2898704b21c5c290811f014e01c40708bcd066d096612c8621169d27160678e16840f033c4bd892302f6033c46d88a7124625ec4b38843010e0ce410388870f22243e27689728f23148c07c81cb06c62c043a787a907e60fb44fd82ef05ce069c35c87470f4a0c646a58b3909861542103c8a7130a25ec103842d0f2214844c3479192e613b426083630f22038407f84d90f461e2c39789d3121a0acc6ac88be8f2325cc276815302061e444878950926317344c0490f92e6130448787a91342135c20785df0899243e0ab81bd0ade128c3ddc5df089d1e462128b5d190a2602218c0e115b90bf65568311023e28ac6c340cf819e021c19c8e1105fa247c4878825118a2474218805300ea244c2388918886329ac7088919123a247c4898c7f0422089c1e188ae85fb021c0678e1106720bf4497883311a625d44bb896b0862014c03a894908e310942e58127098213bc2098c7f0872086411487650ece1e344d08b5d09c6136c0d280d1126110c604380cf1c220bf4469843114d62522218ce1112d625d44bb8c7f0422089c45b83c38bc2293217ec0cf05fa235c1e1806900de01d446584f90f761e421e1c2fd019e1b6c0438a6b11a213b446a88d711961e4463f85e11446084408f8e5685fb021c06789c500ea01bc03484710db61d6417e80750eb201bc351835114560d3c1278151014e03841e1810f1c3e19c468a8430938b033c4e28a6b0eb127160678a6b138927f601f8a1a938b033c23886db138a047408f86a30bc233fc556824b050e397c4fe8e4912dd2716043847102a6038470f8e5b086321f4417892b12de10c44a34471819e11c4034806f00ea1d643ddc087019e1b6c4e282fd8206047408f80a70782043c1ca8671049e1a8c2f082fd04fe2f9c4b7896d128e1f3c4b8822d0f76181445a49c5947a27145158150938b03f46f68a6f0f9911c604380cf085a11c436d87590bca2712238c087019e10b436d8a23165a17942384b2d810e033c36d8a23023e081c5ed80a703ca055c07f8b2d17f62fdc3e64bfb94de2fde1258cfe97b7093c67f4b2d823e37b43bb8a6d8bc2343a511c207085a054c51e80ff1bda1f342058b1914dd1036308840c938b1c5c238c47114351c5e68881548ca7178c5ed4207823a03f40a940cf819e246c4bc86a1113e20cc497895711a629b44ba8207165a08841b186a1106a20cc4ab812702e602ac45b8a31120a0a46552872513321cfc3a88bfa8157199435082e91492181451189c50ffe0e7c1ce875507e602ac0ea420791a6227c4ba822112f2246c1b186650d4220cc4978957129217446ea8413196638242e986030bfe25ac21584c109de16f42e18c731a82184411a87750ef603a407d86890d5a1c5c63d8815072a0e7414882070ca529b6067897911a6246c44f83630cca1a8441a8833125e255c4bb8a6d12ea08842e68d9b0b0a25ac45b84c114ee24145188b2d90fe039e29580e70ffe2e8253bc3191c8d29b6067897711a6227c043894912d6293c4ba40e786c6039a4d4c64b0c8e26a237cc9710cca25c444e896f12da22d42c28cb4839313b44fd41758f1a36fc59640cf819e057e4908af11231033e6f5808714ee29b436d8c0d0d460d8c067866515e214844a9882f12562e8437c87ff10fa1d540af8adf021e05d40e440cf86c6378c4b8810f09da387c0678a31117929b65368c0c94eb2bc44684a6d8eb20d8c54b8de71082258c49d883f1bc625c44a78e1f021e150c26085d117521e3c06784e5117a040c1598a6d14ea0dc405381e502a129de6f5808714ee198a5edc4bb089d29de2ef8a76952f25fc578896c94ef021c3ac8a771c8a235a53bc75906c629dc71f8af112fe253c527c22118fd1be61b186a316661ffc073c7550e5e039a0afc3630d46057a2cbc3630436293c5a9415f872a057a0e4ce29116906fe0b18e3881cf06fc716831d01cd06fe56f81bf07da07241f9453d8b0a17345fb4461801602920bac6650d46148433d87ff0eaa086c71a81d11699057e18c87550e5e1d146cb83ec818f15941f64087810e1184063897b130a25cc46d892302f614144a8842509d60ce4093815f110e05d40a180ff01fa28f43d141758a0a254421284eb152e040c0a48b5d0f1e1e4c3db87b30bc226042c285cb08260f6c2d182351c95057e26081cb01f2148c2cb84d90a7a15143c0878b0f0a1e3437c87f916ba05d406a81150dc6261c3798a4502bd2a5e51e88451c9a2a5c0348bdb0f4532061ed8d270871132626480d109cd312e116827d05ea0c0c0534471823e01d45568285050e0d2464a84bb14bd031e23080c7010e25dc48d8c4b147a25ac282894911a611c40708e53190221fa238c0c708c2021c4bb891b189625ac282894908e2) (ReplayFast.packedGroup 6 0x40c1b888bd05da26cc3c689f9127238ac7198235084618442d78d351cb90dc642082b306e2054c0a880691c9e1f9414a816506f10a860438a4c83931ee43c28d2109ad02e635184eb0172072c3d8839b026a303205cc50509d61a8c0938b4f149a0e6c0e4809711a2271446540978a420e6c351831706ae2bc443a811712a624ac5d087f30ffe1ff44d989f90eaa1cbc3d68ccf127202e467389a301f6025a0e4c39b13ce141427586a3024e25c446c835701aa11ac089810f02060acc1b882a107860dc403481c885430acc11781c996421f92089c8bd12e2258c41f893b07361a8c1ab811305d90356351839b06ae0c5c43a80d4826b0d5c30a40d581aa150c260846b120227d409a8111101610243aa872f0e8a274c07d83aa81ab19c4351839b06ae0c5c43a895312560354392874d0f4e274c55288b319ce0fac07d80e903a207f43a187410e6a201466780971271044e1cd86a306ae11ac089854313ea130418b887513661e344fc82a1127238ac539868d046a19b43378611059616bc69a81c9129a25f4209846d192509260fd824881ab19c418b839b13661cfc4fc8ccf06de0e9c34580d50a162842176c7250e9a268c67380e905d90fc607d841b14ba0bd21d5c67111662f94552424181f6106c17a89ef09bd045e0748790812f025c08b8241178d02e60e883f1017215ba17ac0fb199502660748c88812f1adc35886ab0dce045c04c8097190e31443368bdc85db0d5c392874d134636cc1f580fb042e0bb417289aa849b09342e1426385ea368a05bc0b7010e234c4bc866512361a8444f88ed06ba0e6c497895704c6142418b87ff101628ac1d88ba10d12179c23c851d0d521f443048c830fb10ea6388820685330a6400842379276199461841c98c2e1dcc3ed84a70d7102de11b80b70d3e248205bc237118a08dc49085210cca021c46f81c907520eac4128915024e0c5c6d58a9d1232150c27684c1016e1e9c3c689f913d238ac28a85ab123e174c60741c9846e0724490869f0a4224642a184ed09821fa44e288051012244c4d087950f5a177c22f446b90f61fba11bc087046e049c452888b0a421994446839b0d4636ac33d87f30ffe1fe44d989f90eaa1cbc3c28ccf12722df434483ed19ca36cc16581d10aca07ec40988990d6a1b941668935022e03ec5c242cd81d22f4211dc78109ad08de16682370a8623442a1897107361a8c5184237859a0e6c35181c9046e08ec46c852116fa201440489a10f2a1eb446b88d10ba613b4260893108bf159c26b8e2b09462e0211dc35d07361a8c2d48257085a1e043d388d911a2148427684c11262159c26b85df09462dca11bc6a314ee24ec41f896312e213b4260846b12fe24c4217845f046e1ccc4c989d0846f0c5c1ae839b0d46333c3f68111022608dc11d445f81f6106c55a423b86ba08ec35582ef03a21d7c1f8842908bd24c6276835d085624c2235c4ed06ba0e6c3518cbf1732095c39a874d0f021e9c403846a94ef0e6c131880b16f9286e27c8ba893eb125424c89531c5627d4346487594ee20ba408c16517720062166c2cd010e150c47542cd810e33ac04388c111e6148433288e711c22074351867b0fe61ffc4fc8755059a23bc1108d4d16991e462628b388e4708fc5e742f181361c8c178461581f220441f6444d94360104226422384461e42236c51f0ee5064e07f819288d71a2c34686490cda19bc30a846d038611aa0e9c23f07b507260e984eb010e072448d887f0a0a25ac26088d31292227c476835d1c4507260e984eb010e072443a8919118a224446f8e3101f21e2c3978b09123907260e984eb039237bc44541c983a613ac0438505169e1ec41cd835d03911ec635188f311d6199471b41c99656072c3518523139224ec4b8894f0a8613040e48cbf14121e9c3d887a90cda19bc4fc875513421a341f88ac309ad2d3e35184eb10e2221443e887907362712596c0f913452cae0e586a311c223ac47285230a8613042b58a090f4e1ec43d4866d0cde1e344fc8755134238ac34683f109ae1094561c4111905288e0e18b2a939327245d04823808a011c19e41d3810e074c476889f1236279c4bc88d30d420d7449789570a1225dc2e9882283a7021c0e98ceb1bd5074e28284eb010e074c448888d113a225c351839b138a22920e9c50502e613ac0438127144624544128919122613042a189210d3e19942908d3103a61ea44d084d708262472511c9e70a0a13ac5268ac312630e6c35189311196271446c49318a860e6c351831715e229dc49d8963129e288c4c18a970ba624c2561c8d11bc225c253bc04510f62b0a526c8eb15e223ca05bc56b016e159a416c82d085128c6332852119ed28ae5d38b5288d7074435c8d2517ba159c23584d690470e6c3328850840f26dc4d9839b047e2b2412b88fb10460c8419181a50c2a045c37186e7040e1aaa511c4251732328c71549c58a86148469887e8926317445d48733100a1fb42e0868c84770cfc1a081110475170630882350b811e4620d85a28dbb22e420988b084af26cc4fc8d38840f1b741778c44823735cc36c4087819e236c0678087023638444c28981127e210c19c820700a601d44a8847112e5081e04380cf023638441308845085a081c4a88dff1632286c17e80411b75081e0678087023638444b989851302)) (q (ReplayFast.packedGroup 6 0x9a41d3851d073e0e74079866508be15741f98a510e9a1d3c3a8821f042627e44c986ed01c61a1c4e08bf9102a13c43cf854c81af0e9c29486130d0a035a1d3c0f30cca19ec36287ff0e9e056e3978c491382313455b40d7873e0e741ca80f301ce19941d381cd1a7e1b6428e84c30de619ec3f987ff0a1a1cbc0ad80d713810e9e1f98a510e9e087c1d344e18a5e14c4408425795be0fb40ce8e3c840f0e6c3a68751136626dc12b870b11f62f642708206882f071420b466d8bce14ec5f0461791a2254c495882f01ce21f2235c8d112a624ac41780e710fa0acc6f641618bc62ab415f824f04fd04860908160857f178c55682bf014d09a6134836906ca049c23545c1898213bc2e04615949218143fc87b90fbd05d62c2842509820ce44db89f913d205d431b872106361b9c38182468acb26dc58286368943152c2a484c10eba2eac37180b31a661aec3b3432d8a522eaa0bac4c106721e340ba89e916ba152c712426984d2128447f845e84d3128422f85031aa209a2194c0fd1c5d09a613488d706c6228a134c45f04d20f5c2b2854684d3128422f850304d2222c450889d18fe22941968665065109a61b185cf11aa234420984ef084a31fc134826519010ca630a888b1142227420984ef18fe0ca437b461586c62354468859904ca31fa304ca490c0a087437845c18a56322c4f645af8bc6282a2d6c4c109de15ea250c3d7094116ae28e867a8b33172c64b45659626369a2a3cb13119512861b8884c88f313bc2128b5d19e216e222fc68107ae011422f88d288ef073436c445f8d020f5c022845e833f199431d863d0c2217f40cf8688828303c40a0446b8256222a22fc8d90a421994043884d0d46117c679854311a1117e64687a8833f299c33b40c78826031c33b4177901e2ab413e402981da0da437586ed0dea26843a8817709be0fcc1f68adf189200a423b82e9033d10d602d8274808b021c0228853123613ec1b889210d3e35e2201c221123904de6be8dd6808b100c02289790d4210d41c6839b072a23b4087846b0422117c44f8137093622da236c9c31afa0e9a09bc34f020603cc1b283c300a611b443f8bef0a5604dc36286ea88db0e045d88acf1b0a377a235c39b11da0e3435080f306ca2adc39686ef08d6073452880b118aa04da235c6a113321fe45d0851d076211e41ce839f18ea36444ba44358cca1a8441a8833125e255c0798365086a11ac44f846d19622adc4d1810f042223b425088b7060a0de44bb84a71b3a0fac0e681c105e21c8440289c3076217f420644a78cca1a843a6874f13f2270c362868907621474294861308aa08a41d344a186ca11b455b849b844e25d2236c6650d420d94392899913f21d443fc86891b3a0fac1d88ba1058a07340e084790bce147463a446b86ca20cc4978957080e2adc22fc22112e910d6350887f17de105e29589c8881b029418586e0880f199435083650e4a26644fc87510ff21a246ce8adf18920ec45d081c10db211e42f3851d0eb901162018365010e0aa427d8045071a0e6c479834f02062594374878d0935050602a81408807021c430886707572bc442f43a793261b14198851d189d02de4d180b71b6505f61b282e904360fa45068b0282bb130c262815c823327040be8ab6808b073c27d80f306ca1a8c6ce8c5d0e9a1d3c3a8864b0ca20c5c18d831d13f2264c4d086ed1b6a1a2c56a8ab7012e01145728547005e04621bcc5db04a609fa1b8c12b1b59045e18e811686771924336852c83a330ec2a64097880e100c56a8854808b01144b2880c810f025c46d809712f6243c04b898712f6148449186a5010e23d41b881d10e9e264c4e1873d13c236ca0e8c357062e148412081170d4a259c49f884319ce0cec3f987ff0ffa26cc39787ad1b66268c10c80b70d5a0e5c35a81d118820fca19dc3570d4a339c18b85210482045c4b3893f1086364433d867f0c9219a43018b390b321dec6aa80e10d6e08646d98a930e5a103c20987ad12a2141419d88a7168601d42518b4702ad0cee177833a86e3025c4c040d19336181420b40b780561fbc06880b686770b9c63b42ed81d2337c04c42a1946a36ca126c5db049902de1ab83eb07da1fb405a82c10941025e04b88d3016e025c04388ed123625e433286a1073620cc497895704c2049c1ab81c902be25dc2ed8851085607ec392874d1b662abc10882e11b7507ee1cd89b313f224e4344823508190726260896a82bf0d5c3508665062e2a741cd8d7703921c943a687f31b66268c0af83b1174200ac074851d0a521fac54a81fb0ef21cec49c41c9862e0e6c4d989f913d224e42d6868882bf0e6c1f68e55033230d44fb8cce826b17043444113884a172c2c286df14021f0c19d40f58b0a10d206ac99b13ba292205cc6d90d6a360407a409782be025c53580b6812f303405c82a107361a8c05b8127026a1d6406a80971c3e10ac0878381022502e605c815e818f07243fc40b9816e0a8405c84f9018e29ac46540c789da0e6c351835712e214845d087f30ffe27e43aa80c716f902e605b82ed11b21484332808701720a841cd86a311a2150c26089c50fd2282440281bd1342232c58a80751a890bb6150839b0d46049c09a809705d904d60e5813485db258c41f893b010e02dc05c82a106ae0e6c3518127110a03544b8810f08d6) (ReplayFast.packedGroup 6 0x23ba0eacc231265056e13486a109fa2cdc28e85291846199422f8837122e13040ad84071382084c3ba81d5153e179c34489f110160b9c3aa850d1b39075635087f30ffe27e43aa8b7d18922b7c2a586b482b7308c35084fd1b32220441b8b370a2e0e341ca815b021e1e2c3ff8ad5153e103c2fe80e7173a0e045d88d8512aa12c463240e780ba13f40798ab718321cb4395899907ba1bbc35f87510cdd0156350826900aa250c4928829129a252c1108ddb0b0a039c55b872b080e26941d384d10b45039e13486a1166e147429480f30442376c55b872d080e0a5c37789db073a0e7c2ff8bf918d101561eb8c23145a039c611895b00a9039e02e89370b9e3272069c9530982095a02ac0f30d4209a44be883700a902ae01486a108be09a42ae80d310b2250c49288291296039c110887901560a44458810f0d0e0acc1c081e9124a250c4a6850911ca2a1453f86db17d22e7c0538a37023a12f4233811580ca0332069c02904d2117c2ae80d30ba6045433286a10856096c0cf88e7103a238447781d501ce08846ea829111560acc087419f8736214208ac5d30b521994350845f04d215746e6880d10aa216c5d6886301ce0a4405585d10826211c087884b19663824196820f0702180c2ff851d135a1a241c68d3f19ae02a423087e281a700a433286a104d20f5c0698a2d0442376c20981151c1230cc475892b0a1225ba069c02908be067c2818dcd03ba034c49b8933149e24aa0eec95f12b6293c4a9419f833e217a069c0290cca1a8422f82690aba172433082030db6034c1aa84c109de36641d4897d106e220421284e103d22a7c5d085170a5214742be81dd0cda11521d4c4ef0cca1a841348221082631fc70e8cb286ab00a4350826908be157430b882f12da1be40b984e104422e841488517021e11ac58b40d3805219943508269071a0e541a7810f020632ec1aa84ef1b320ea44be88371102034c1c088b8875313bc1108dd518fe0ea41c088ba86ab1a8430b83810df10cb633287290cf6193c3fc87b90b45080e33286a104d221945d688630b0a104c2d187bf0f721cbc3fc832f066e2e8432884d30405095e24a8499092e2f8208ac6650d4209a41108ddb082632cc70486030bfe30cc1968b7d0d12152c08a84090542238208ac6650d42088413484131c1230cc65985ff0c0613bc2608d4101d231cc3ba89ad0dca1094284811504ad0cb620984ef09820e6c1ce88f1103a23842128c8509ce1284271420390b621544068bad10c617442098d41196631cc07d80e90c0617fc63d87750b4620545f5419f8672067c43241dd8b2e28ac6be8be281a7173c13482e9043607743cb878d0e2210d406941dd871a10942e784ef098216b4273868502060d5411a8c1d0b71067e21285cf09de130442d8855101a19943508269175a218c5128413190a14a46598e090b5a139c2ff8721094100a6014888a816b0e6c33286a104d233ec3cb878f13e61d544e1880707d60fb454f8ba116fa1a2439080b50bce0cb2014c45f162600a20cec4f1098212dc280881b0ba61994179886f132232a42c085170a76374c33d4029833a080c40c88cd119600a443784fd118e174c33286a104d2117c21585bd11aa18442e884130c1231cc45481630d12202c402875513861cf462483ed15be364429481c11409063e1c086a107d60fb417081bd094e145c2bb819e82c7206c1c68395021e0e045d88d85179218342588531012218f42478b9f083e058c0ee803f031d04d63cb89f30e76201c09a833c8407117c58982028adb0fb42b681bd0a5e32a22b6c4b70a02177c1f583ed05c206f45858ca88a9b0ab44684203833a232c46b88d111aa104c02e84fd0b9a161446688c70cca1a8426084251c8610e45ae87650ede1d9c4db89f913d21d540ed83db0e42080c6248cc2805313f435080288753130444188790ada095e64284e6833b117c345819c840f145c654419d8a9a1a8422f82690d1a235c4638819119a230446a85cd040e0fac1f6819d05c206f44658ca90bbe12dc28b819e833b09a435085cd040e199422f855d07da2b7c0ce83a913da095c2e38e3c833b104c33286a10339171e5be819910161cec47d43a98fe60ea43ff41d591ca23ac2e38870833b10941f583ed15be17043e282ef033a0752346c6650d42117c46b884d11aa140c58988cb082623442e084c1084a13bc4378e4303d2139c27181030a761c5c0188581097a01ea2a6c39b08be23042a6868b909a1a1e2818d508b8f104c2e0454d88be2c4c1ca810f071a199435088d711aa232c30a84131976234445483810b8221ba286c1c118cd056e3aa815a805307142958029194d13863f987ff13f21d5412b8b7c894f0acc0ca818f011e05943eb441d82ca13840c74213978a27020a0c9dd066d035e017881480ab0154203859713822adc18d821f094e367456f8c490b8d0156332826908be15741ce839f074e14a428e805505de0f746038d3f0d721d6c309858b0f4a084c0798665066e3064392872d13f21bbc4ed86870a9a13c450b81410839015613483a70a3a14a41cf839d0cca035c28681cd180e34fc35c858b0f4a0154109c21f04261bec40a80e3098a33e202ac0f30cca09a422f855d066e1c94396872b13321cbc4fc86ef0d7e1d44343854d098213c43bc881500aa19be5fa8e0e8a1b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30220bdc6a302f50d5632d8354855f1974157446189da38c2148c4ed0521117e4118aa28227196c08944318ba2286a20ec2d30b39105e32f8caa880f13cc69843db8a3620820bbc6db02ed03be1b280ee87a3196c23c43b186c628aa1d4c40918f50e9e3528d9e873f0e045cb439b801638521cac363151d0d562e58a4686770b4c464432d87021072176c31d05d90bd60058e50855f173439142a98d3e2cca148c6571c55074e32f81d284d30054625425b8cbe189a12cc5cf0e6d095e32d859884270b4c5e9420f85a63402103c65b0b590776039865283ab196c1ed41d1870220420cec3650551064634f87e8831f07c461f416d85a61fba0afc2d30fd904d6037827c81a7193426e40b581d20c7419840ab89de268c4f78adc805300a422f868111fe02ac43188d5016a25f40ba80d2816b117c01488ff0156218c46a8681016a034e4778d750c4e25b205ac0ab12fe235433286a108be00a447f886312b624cc41b85e104d21a0436d8b131abe252c2758d99166e25b431588810a2e14a428e84c1084a02d40e883b101a622e422a816d1aee04ce18c810e81a719943508d7d0eba1dd408c8725133227e43a8872104060fb205ac0ab08be00a46af896d098225fc13486a111aa23fc43184eb166e14a428b8d99110218ac589894b0d021b6c079895b126620dc2f0838d072a0d3c087810302da139c45c878f08da105466640ab88be00a447f82690aba02ac4338971098213c446c80f3016a260c0ba88f307360c5c103810d15f233546558cd10e66161c10740b588be00a446c8971098223fc43382690aba161405a88f307360c5c1038caa816b23fc43388d901e625c42788b1302c6253a055c0b5026a117c134802902be064407986650d420984069813301560e6c4d184170c4e266443e87510ad902ae40f88f111d61304278869d05e62cdc055887081a713f4069413391ca06744a340d38cca1a8406980f3026609a42098ccd0e9e1ccc3c788051c4e063c1cd8aaf199e0fb434482c5021207520c7c6a1166e147433280d301e623840c788ea832303cc350826102ea2c4c6af895f107624dc4a684eb082631cc4b7818f83ba285a09ac18f02be00a422f82611626304c33286a104d2034c09a819111ca06761cd8626832309a43508b370a3a03cc33284130b322b7437b804703ba0c5c470418f8b0a057c07981330cca1a8401485e108be23fc13082690d021b6c5898d5f09d6366459b862b0a2e04d4260816310f222c40b6810f063233e461b416d87820e0451b80a513222a144df8067032205b42ad416389822b740fd8780826b1a8459b851d0cca034c2c280f30266251c417892b0b96104c12b41338d422924113825b0ffd02d60af802908be02d409988c111ae117c13486a1073600a434e86650bc2234409a819d085504d608685bd026a18445e08258826705d446b40b5826600a4460815f1abe2064463845f0a02232c05a88d08267057c33286a10052178422f88ff1626357c46584130c2a23442e088a910de0c140b185cb082613ac4688425098207ec3b284390e9a1a84134818f02660fb20fdc4250f1a2d142b2418f91a2199435084130b8221bc30a88a90b9613ac2c2826908be1a041eb859915ba2c6c11a878b0bfa0d344078bf30eaa18d416f818f07a1057e33286a10052117c47f826104d2203442a885b109a057c4328175109e0c5c0fd41759626186a0afc45f005223fc426885b10aa2034130855d02ea213c0af84c110bd05d62c2845f005223fc426885b10aa203433286a104c22c4c6af885909d6172c209861510be31cc0ba87810f6a1fcc04c821283f707ec39287f3134636cc4cd82f507622e846c880e9043214743f5425b8e5e2c0a103c3170736081c66a4259898213c4086833d15d6139a12bc1dd0d1e02643958999134a1fe4109c7df055e25a42d1420f934214b2103c31701e613c40868af919a21ccc4d0833a8407070423b4201862e27020cfc4ef15b9056e00c801111d100a622f8b130051015629d8db68053056c014805516b2219a0adc02911b1015622f8b130052117c45288d9129e140c4b88dcd0ba625fc52789828053117c13486a1005201540ad81270402067c03b80510406096444e84f11b322cdc055886a8407117c100819f024e10b403b4201911a0e6c313889c83a31fcc3ff878d13f21d542d687210d12367430981cd1755067e13486a1112e13f459b851d0a5203cc44c88931026199422f855d1142104c66686eb100a067c2d481dd15ba1a3c4cc87f91b221acc70587a103a10776350878b0f0a1cbc3fc89c1156e2a7c5248d9106360c7411487ea833f225c13488a10826333440287670f1e0ce435084fd166e147429480f31132224c40986651146376c390819f113907560e682f0833f104c27e8a17084a16b43c080b30a9608020adc0550052117c58988a10cca1a84134815b111a07542e9842b033d075622f88991126204c2ae88a302be130444e415b912e104c22f88490a06224c40986650d420ce46e685c90ba6228c44e84ef0b8211c40ba886b00a61e040f4843102ad015622f8b1300a902ae4c8820680ab00a4055805512862494414894b0d4209a41108ab71332101c3a887f9073a0e7c1d38c491b2214a468b405580aa174c33286a108be09a4611895b03aa056c3318da9033e) (ReplayFast.packedGroup 6 0x14ec2aa86230c3e187421686e7098213c459b85170a5615cc03b808b007e21ac43c8d411101022e09380110032006c09187cd04ba119c1038de90f2e043c3978cb0807f0e3409f86c506ca13c459b85170a561a5c30f842d024e15cc03b86230d3215546d880f30962039c44b882b0d562644045803f1296123c3048dd9044217f414b40e7871a04fc5d9838d027e1b141b284f1166e145c29586970c3e10b4093857300ee188c34c85550a7636c43558991011600fc2b68b9d156e1c943c6820701ce228a01fc41f001a003c01f812304ba06346f481708ae71a5c30e86990aaa14ec6d882d30bc2198c5d985730ca60d3c0818123153600643cb878f0dae183439789c31102362443646e78d2e187434c8db1024e323c37285e10cc613ac2b88b370dae14ac43e46e58d2e187c21681270dc701dc38546d78d3215542f08663176615d4355834f011603745f8818c8d8b0e343394369810a0da2339cdb11036049c34c86970d56234429d861f0c3a13c446b842d1792196c339886f01da14ac686842511961a3e03b81dd8a020772339c8d109e2206c35581730a6207b465488cb040e1e3c3c987b70ed619cc2fe87df11a919ce34b861f11ae2344212881b0d5636c430e8bc910de022c29884bd0dce123c445840f0b9e31c209fc38d027e0e3c46083190dca0f5c09389b911d61304362413f827e1b941eb812713720e34347864b0c921b5c352867311a603cc6e48b388daf192c34c86e3033a1b5a371c53b11a6073c2908cbd11a11a3e09f86e507ae049c4dc868f0d4a1b8c46946e591820674476468f827e0e3437288d309f61a3a372c12707ae26e40ce86e3862e1b5e100872513661e34540896a8d1f234c0e7852112821fd206bc0f30ffe1fe439787851382035c50b466f8336068c67a413f827e192c31f86490cce19a41eb812713720e3434c86971b6214ec30e86c50cde11a43478bc9191e0f8407984f10dd91b1634b861f085a187434c853b1b62230447587e111e2270427884b10e4a1cb43c689db040e2b54472840f0a02177c224466f871a1a6429d83d7024e26e41cb83990dea1b5c337468f88d214a45e48c8f09e22cda337c68f0fce1e5c397873b040231ac466866e8d1f254c347448d81e6080427882f3821a1c9a09fc38d05e60f5c09389b90d321a5c29d861f085a123409f84eb09fa13c447589470dea1b9403b448d871a1a5c30f842d0c3a1a642aa8db107be0f5c09389b905920b1c1cb88c1103e23ac3f088f101e612c4246865300ee1be2329caad0bc218f2246c5fd0c1a22ac47782271ba22ada09fc38d05e61a5c30f8d8d0d3214ec1f083d7024e26e4014813f1182239c40e881f11d603cc35584c119ea02a4591413f871a1a5c30f8d8d085a187430886990aaa14ec6d883d7024e26e41cc86f10d5604fc03b870b098204343f38cf50f2603cc3d988d711160abc46a413f897a02a43628d8d0de22ab42f089270bfa19f428e85290a561234260810d0fce04fc67a878f01e6039407888cd118e235c54a86530db112364688c8f10fa03cc18b848d03da272c59342f3871a1b8c16483971182207c47580f30d5613042788bb50d2e0bcc28b861f10e223c40f68ca90df3239412b88ee8dc71b8c27e84f11626251a372c1dd0d551b8e1eb812713720e3434c86970a76187c6c686e30732066c0d188c111d603cc2608cf48dc70f5c09389b9071a00a437c86e50e06239c40e86e28e071a6429d86f50d5602a438b8b1304021c0c3854717919a2064463868911a91c2e468891711391c0e392878d0fcd1be61c683d7024e26e401486990a761b9433c85fd0dce207c37ac0130016005440d87cf01e61f9c68289a28de3004c005801510361f3c07984c10ddb043467a46e78d3215543558aad0bc2249a372c38d0d2e187c6c686990a761fcc3c68e270d621b14371c81f0e8e1b5e05486aa8d8b1ffc39787f30f1a1f9c10088d08d77173429e821d18021efa359c9910a6226fa358c4951a56254a355c6990d2e155468e46a38ed610ea350c513140d1a3e495882f14091a2e294868a8d1b0b6434b468b8c0e19fa344c5ab1b22281429486030cfd1a1e5fc8acd18911a164e185ab134219ec33f873d18da199c23a86b28b5719a42d5466f918e281206bc0d7156d167e1d485a2842b189c1d485a3042a167a336c31919f2274a32bc2b30f99085e3568815042e0cba329ccc10dbd189e28e8c788c2f0cfc1a0824504862b5a30ac21d1745184e32785a485cb14a422a41199b3a0fac0e081cd05ca04dc35a87ff0e5e0462304c2211605074645d82b303a21f320a0c2a901d605022f3c4c11bee32c22e3c9751846234a2e0c87d10e20ab444145ad81d6167657983368a37146c2ccc6070c021dea2cbc6c30e22318c09e4565844e1592256c6d70efa12b2022c2d3008915de306863c89d330c4392413f827e2fb427442398472330a2b6c4b10c1a3192077c2d301de205467c45658c0a362a2a5c2351366057a205c041081514b63588e3a886b0bbc21a450986c60b4c174821b04da1c1c38489b7132616dc327832e89c32744269c89516c513462818b3f010d129e37d832e8943161464d8ac8808f012402385b6805300a43408b3e88f3180c2cf4477912a2c221b4c36906ca222a09bc2e5026d11c61698a6e88db172c512446b86c6)) (q (ReplayFast.packedGroup 6 0x2504679403380ba03cc169800907d2306456c817d164e0b9c0ff821f0dd21bac377864b0c9e0c6418e86ad0f1a2684580810f0e2a0c6c239851d0cea0f1414787750d2e18442f9401f8aba0024437881b119a2064465888b11a2235c33984fd00ba13042e784250cb60f2c1e28b67132202a425e801f00660fa4285874d0ea208f43c6876909ce042c1ee4033884a173c02e84fd0aba00a40e080331342035c11e82730e0e1c3c3c6876d08d5035e32d8425098213f41ee86b90eca1e943c6820709ce153c0948c388067173c384876704e608f41ee401f8152196c4658425098213f444588c7119a049c17082e705d222a40448b8b019a01f4019800f003e0a7415b85fd11aa390c1aa823909cd02d62788b370a52147416980f3052e157400483ed07d607040e680b5124a250c44b82e70a1a281406b8d91129502d627882d3058a02d4249849512be0c6c44c85cf0f26017435140b580120fb40e681c107d613c459b85290a3a0b4c07982970982046407789931342333405a8ab71382226c20a81ff0d4e038c37f82e704550b1649b88930b9e017464e40ef8dd600241f681cd03820fac2788b370a52147416980f3052e13040148119058a0174173813d0a1a28140838d3d01ae199c37d872d0cf2276c2f48ad5082a03ba162c78f0f8613c459b851d05a603cc14b88a305e2109410382c50582153c2dd879f01ae0b921eec4390876104425642e58b56191c2c2858b0cf60b9433c41378d4a0f7409b452f91ae096c478450b99da0fa2235c1bd0982196c212820709ce10ec29d81290946326428b857e8343197c0d0413789f6002409b8493092e27fa204c3c50699068633584f10982043418f834119aa105c3998739092e10243a089a10f2a0db41b78e2703410f7635283dc804f00241f683eb0382073401382f088a3353c61643e18a5e26fa0d0c50b034217c4102854f0f3a353c3cd43dd8012073c4e383ed0c9626d209bc0090052073c29089c707da192c31f86690e9a1d3c3a989b30d0a1eb41a087a119e604242a840278d1616ac09b400980520024013898686cb0c6459c4027804e03cc1b2846b071a00241f088f30ae606f40e281cf07ba22144bc8db10d321a5c29d84508aef140425c858288a31144093861d0c3e317c4c1853119521b5c4a788a5040e173c02e85970f2d15ce01380f308d60e34004845109820f84479856d86ca0b4c34c853b09b3315467a446b801225c2228c4f112e10f860138365001225c415ec2010e4a1e344d9819b862e2a0209fc905071e23b204bc4c309b1009e46c800980520f5c004884312ce236c57a893f05a603cc0cd866b07220e4c65883190e5a1bbc4ed8973098213c464c866d08e6147404b83e1004e04ec08383a91301025e65889990ff21d4418c866b027e19e42f48096833711ac01480090ada23d427884c1071a236c1eb8af5033a25ec0798573114e066c1f08981099e18241108501096e177c396859d13b6014c2288ad4833700a4004838d11b603cc0ce897b07ae2bd42b688f50ae6229c16984c109e2066c422896710862cdc34385170a561d1c44382bd132232a4267457382ea2c4c1a689851302254411a82568adb00a400488db05a60f5c57a80f3098213c40cd819d12ce210c1cb83170402043459c87250e5a14743c686ef0fce04ec2a781cd122111ae0048369805225ca09fc0f30d1207341f980b1164d00be0938368801300241c6856d098213c423582d306ca067407989571066066c017866b072232c418c866d0e4a1cb459c878d13b614742948a170d321a5c29d861f153634ac4bb8107084a162c3fb8c75039a009a017c00908d60674482813f01e60d94169856d09e213041c686990d2e14ec30f80dd005e0f8467a81031bd20b5443b81b5014b144c2ac402f801211ac0ce838d027e15b426084f106ca241434b80dd113e1a6416980f3033620cc497883512ae0ce40148b370d0e14ac3a3887f05860b1c01788b7014a0e0404e8d850ab100be1b28b370a5614740798687043600bc2cc8ab70daa1cb439589db0e36304415140dd824e1ddc538810301ba1abc43b837510fe0e0416c446b827e0024469856d09e20e3434c86970a76187c67988d70f4e196c3c68c55153500be079802908d600bc0e081cd1a3d15b600488d1033a25aa26dc53d12e9101625a830b0aed00fe2e38948805f0d9410d8dcf0e322ada004c13f071a00fc1f086c501e60d9416986990a760eb426084f119ea040c004839114e2043a004c38d027e1b1401f83ad06ca1a6429d82d301e60f8427884c119ea041c093802f03360a5c19c8029080a1ac43cb878f0e5e268455b89c11962002426d4405871a04fc362803f075a0d9434c853b05a603cc1f084f1098233d4083810303360a5c2aa8029080a19ac65883190cda1c943968b271672009c3c689db0a3a14a41d48d2b09b62a542198756880b0ce41c6810f0e8e37a40548bb319b2029a1d6c6970d3236c409386e50c3a17846478663162225b42b88947069e1b5c209810319a621f218dc4970d61025e65889990ff216ac39689db0dde03cc1b28c6908aa073409b8a52805f0b4c2028d0b012d002618d83ad005e00243a4429789e2389c5f68c148337069c337417183362d5a073c19f01173424103403f8d8a03cc1b2813f071a049c6d886990d2e) (ReplayFast.packedGroup 6 0x1404429891912362adc39689db05e50aae1ba82ab06f50c861c0831d03ca2d2420280890a6605a40c5431d94fa090434c81b506e90bce6528920852b1e043c589b30e5e0a5434c838d078a17ea173cbff033d0a564e988f6851f17f42da42818bc22d2c0434269846a1a5c1c6815e848b2c2439589a50d7e1744110858518162aec21985a284870dc4462410b8b9e0174277833702163062115ca3506690896281850106e2244c0558918808b0114491421f8cce17fc33b420f897618ea102c283050a0c14119420384360c5c1ac823f0e1a0cba063c605018d07b618c899a815b0e045b582950159072e0e583f283bb0d342ee8b66839f21dc16a8de8839b13ec6bc41c59ae232620e0c0ed16c10696014800910d1067622d84650c1d05f6125826882eb1a7c617416d8bae2d020aec1a502d904de110827482631264244861882331a3443b410597ae1d92071c2530b89037652289dd13a5035e302822702dd01de17989a280ab08a46b1402f8a3e146426a859e803f18441574009803e00a4004897b0052261c0ce88da8013002400f8029024e236c16980f312e613c44c0802f114e133c3048501096e01dc392872d08461e344ed8d2b00aa3262017c4f111b603cc1698175162626140b189508013007c014800911ea236c12d8972803f00bc00f40278eca10e200fc009003e009c06b897f01e60b4c4b88841098213c406e8979039e15b41e28b67021e046465883190bce0d94392872d19ba253c2b0878d13b6014c2ef84bb1a56285c211885c81bb21044b8812704563834216898301ba0f1408785e70d1e253a06ec4f1098203cc2b68db10d321a5c0de81c50a76187444280e718be14c4654894e81af23cc12d8970816b0ea43ba8033820e1d842148b5c804f007c0ce80f305a600240138dc9038225ac4ab883309820b9c01983c5021e32c418c85e701c60d9439283f11292161428e85290f1a0ea42ef8977020e2d7c5a04033803e009c173819d12d6130400481c11b9203cc16986990d2e14ec308861f12ee1614071810f01ba227c2e686090e4a1e344db84e5183e16ca013c01f01e60b4c09380270066383421680d7098202d41e2810f0bce038c2c2883d129a1a3c11540b59c1a10b40198127020a01dc05a894d1846228a05ace0d085a049c019810500ee1a6429d80f301ce225c304872d0e5626644ed89a50ea2326460286750169041634b861d0d32155429d8db109e2130407982d3024e357c2b4834f0ae2040c09186af153600643c786d71342067c43c40d79c1a20c41d6822b079a0f1425e810f051e049c216896f0dc620c432985690bfa1f7c4a3403381e60b4c004896d1266256c41c84c109e208ac01983c5021e19ac658831901c60d9439285170a3a14ac294873f0f1a22041b681ed040a17c42bb89bf0eea252c29d82070b1d00ce4b684f1098224cc41b80f3024e1a6434b853b0c3e10b44be80d7114201dc4a5805d0b9e081c3cb87550b2e02d41f3803281af36c434b861d12aa1a640938d5f069e15c408186d70d5e2202013c01f0012035c09b80270982096c706881f01e60b4c093842d058a1614071810f079229f4082888d00ee3652082c4bd103e194c2fe8dfd03ba2392013c00911d6080439289b302be08d4013861f16a9009e475820113321d44004820f01ae04dc21682c509c222742f0802709d613f4098894707d212dc22485af05c200d638f8034804f0024270889d0bc2254c495882f040226643fc87510e4a26cc0af8245004e090c39689db041e04240828831039a0b84556830507d20f2445a81c50406043c11286f302ba114209bc0f3024e1a6434b853b0c3e10b4162813704b6039c40f88e50d1e1aaa09bc6970c3e0b142c28db10c3a05f425886990aaa0b4c4758953106224ac100831709c21aac392872b113a02a44d989a50ca6185c2fe82290836169206bc96d04b623ba00fc8d9003e035c09b401f9c1a235446884f10ce6206c0048029024e10b446b821f01da21bc14088c104560f3425e831d00ee007a18ec65b0982206c32985690bfa232c3ef82f183f61ed2140c55d024e0684087828100ee222c15688ca8503206c53e81ed097a0f1c1e485e10ca626542fa86930d660bc210fc8d7085a235446884f1024e087c4608281063a01dc44588cb084a067c209805d0f050c7632d856902c6232a140c5cb0a8d087e46a88d109e219cc46388cd103620642ae80090052087c0d0828110de043c29d8a7d078e31f435981ed05e30f845e442818cbe043427884c100121f9c66a8cf50f2e1e3c19183210e762684228833d048a080a120c0a714fa37ca0e6c2010e56269439289b3062e161416980090502073430b82290836090433a85a48503002410087251366057c122823513321d4439589a509c2083c08483170b0a03cc1698b2707d2014c05882810c2e0bc4108841b0c0a1692173c975033a2352172c00d084107060e088ec858b14bc4b741c18382234a09bc8c111a604dc46c429781da3692147c9a7196109ce25d8ad28473029c5b386250d2d08ae5b386aa843f130408686ae83ff25d44a48c23113d070612d896a82fb1f8412d8c8e82530c5c18c88dc8233002466d810e82171c94396878d0eda276c23540ef80e6112a071c66b0cd9035e00488d3039e1a944e383ed0cd61d4c08787ad078a))) (q (q (ReplayFast.packedGroup 6 0xedc25d81838c76372c13940d1805e247c2ae80d103060e341dd82a91309060e017891f0bc20db2068c5e1005e247c187883d01a2289c531828503062dd41a4818f05ea20020c1c02f06da247a068c02f123e20f40378b7506d902e61bf83af093902de27f805d0b5900be4be802f0d4a260a017c00910ca00bc44188d7016e257c49b883b01a2148c07c84f915c62c043c5874f0f521cbc0e58c4713f60fbc16181a7017102de0178883005226141eb88d706ae02141b18b2911e2228c4be894d0bc2104c07c89830a721a94037831113d61b02017c0b712120024432802f13061a942908a450ff21e14594866312fa2534275841315ce25ba017c0b71212235c4af883b0b9217842ef897d11462534209822106c613e41768aa50e5a1cac4ed89a517aa03ec5c3802f09ad02de004886513061a9429080b71652253427c8183114617844be896f0826130426b87850ff219fc2fe8605066618f20c1c00910ca2ca44a689830d4a235c4af893710760d8c6ab897c816f002443280b701a32ca44a640b789f202dc05fc41312f902de2518029130a02dc4c185210d4a235c41e817f0e7a14ec3d4869918fa15bc1e28a7d037a23c425a80bf06ae0c5c068896082ff1a9429085670e7a1ea2068c8d702d206344c180e10d4a14845e68330816f1574014898511ae260c0688381117602dc23f8533176e0f144788357062e074205bc0d1070222ec0c1818902fe15740148985016e260c3528b5b0506235c41e838d078a0f244788653062e0ec4451428380122194014898511ae20f414d828306ae0d8c47888a314be0c445b2429b91ae0c5c1bd88f105361022141c8bb11ae07461a3897c81a315740148985016e260c28b88d7107a0744299847f050623c41ab88d7107a00a44c2828311e20c5c068809d06390346352800910ca00a44c288d712be24dc41e883b0482194c451897d01a2355c45d863312990a0e54283c50ca632ea0e8c029130a02dc4c186a50a2e002443288d7107a14445db838d078a0f1c53e83c911e22a44054835703a21c944cc89b30ea21fe40af8ce707d619ec160828283a3235c18b883d134603840c580bf0122194c4f188a2816f260c35285170aba235c169895f126e20ec2fe8b9b0cfe2edc3f987ff071a0f144d987550e5e23c41ab8ce7016d024645d8381107a023c044809103a229f46c2411586160452214c50f0a6d108609588a2882b0bfc1fc440588020fec1dc8b688807141460b8864826b092c09a853887d30474726853887cf00a44c243478d4a1484068432b8422228c19588d712fa36ec1138333860a22ea195c00910c90a0e41d895f0cce24dc3348a050a4a1a944cc87f90cfe180c4be42818cf6146c33c4249861e1cc43638ab307fe029c0fa8171829a2904195416d861e298c142825f14820b6c19583fe82771e3c27582d31c4e0c6c330850308561d9c3e1894912d6130409d897703aa172c212846d046a10e41088053050504ee27584c109ae1e143fc8787134a1e2c39787810a0620d41698661100a1ccc71085bd0b8623b430882dd046a0c5c1408d6b08820c3c4bd83ff0cca0e344f4867d0d220d1c2ca85910c061524088833501f6167a083c50309d626840838ae712d5041e4e189a10bb610ac2e1804f0a0613ac26b84df098203e443e816d05a625cc043869f08ae291408740b589ca138c083882c813713042778d4080c7161c2c280b4807700ec2438420804b0434079831705a61e043c589b30f1a1cbc36183d306862d74199813d027605c41648d47004a02bc031809b084a1c1412443e185a60c6433889e887bb0eec08e834e86cb0d9429e43ad88020fe40f88a32806300c46d7437187762ecc1b68cfd179637d4220436d9766198c4e7834e86cb18142d0424586b20912154c96f12ee260c4418191100a270c15442f389020cac31d83ff174a12fa133c3f90802110416f832a8493099c1244295925226a432784428487161420985d1119e2aea112c61f1405042e34f80d4808b042c2f0866309d62464022891308562314169824310a608944c6891d123e03cc0b14243918a0b4c02289130216178433184eb0a060a0448d891f09822484212891d0a42104c2e584d708da1e1c179876b1c05089648c88c511be011408585e10cc6049c28380f3044a247211cc0eb16c1011608585e10cc613ac5898a5910a604ac462891b05a601140798921194a1e043c582950f1a1cbc29d89d315361f9c47b810314e2237a085c2430472247c44889130216247446282211232308c63f88528217244c33084eb0472247c448810b118a0dc46e6891b1232247449084c104420d92121c239123e22442ef8a590486042a11cc8910ba6247433188c506da140452c891b008a214c042823886db23142e9882712260e1461184d110a502160428dac85e708441138a0f050d08e611c891d1846231211cc9130bbe08e44d0891905e6231211cc55d1c26042c48f878f0472237c6b584231312246211cc55d118a011430f8a0311ee30dc39689db118a011430f80f305a6049c33184eb104e223c34a82390a76246428384c109c6285c32184bb0846103c061844a8217042c46243238cd6370a085c4030cc60c8c489891906da140c42980f302150db6331832312262464275891b0982248448e83658a4211b2191c6630a0a) (ReplayFast.packedGroup 6 0xba141c5c3005d08c62de802e840b187c01742018b5210b20e8c5a90bf1065e4c7802e832b174c01741898ba220e2027c04f0096005400585e1040902fe028804b0f75029603581d30f961cbc4e8881a81430c5c07c8b38812f147404b409181c203e40a781e70f8d01ae36d881e805f01ac45d802f12ee02fc048891f107a140c0ca83831306220c295897d11ae024448f806b117620f40178977017e140c0ca837d12120c641c188831b9a17246af8b29114625341a280f908262d44115872d0c9a276c26e406b91ae25f411380a5053e00bc4bb80bf130618146e685c9032e228c03588f106b22744050872b09aa340a035c97d11ae25bc4c18091123e029407c8883017e03840c4802f12ee07d40a8815716f20dfc484866b1b9a172441e806b023e253455484ef1b862a0c28b892d16e9029605f897d1652253420981d1017e00bc4bb8dcd12fa0a7c46b8787134a02945634197805e02fc47f8976832b07d41fd84011b9a0c0417b8307037606dc2c08a3b088e00c20c4c0bf005e140c4bb409192fa235c05f802f12ee065405f802f12ee062447f894d0402260c04889090cd6235c18c895f126e20ec4518ddb13b20d14392872b13321cfc35f87510ff2065c61e84350d1106260178977017e260c46b8201012224243358319153a220c0f48189154a32a44cc851716ed08060488909130602fc017897711ae23fc45189d90e5a1cac4ed89a51626228c1a288d7129a376c20985a31a5e193433a84d709de25ba0cac36311fe228a048c3e7017e00bc4bb88ff005e25dc05f820103d2235c4c1883d11460d8c4be83450a062ca46ed80910142145c4968a7d0d55028630286bd163e278a048c02f12ee02fc0f4883d117602441c080a10566062c0df832d032a05a45cf87cd0a620a6415c420184620f5c100838b017e00bc4bb883d0052140c4c283c914fa00bc4bb80bf03e620f45cf84bd050624b45c586930aa62e3c4b0423187ae08041c5888311ae02fc0178977107a08c447880290a0623fc4c288a312fa0d143558db10d2e27444b781f306161874396872b125a25844ed89a50916215c4a680f909de2f52118c0bf005e25dc01485031abe0d341a789850d320b5408e86a110ed080646b80bf005226144c188830a56080445d802f12ee08c41e288f106ae2cb447f88a312fa0d145948dd91c0d08c634b869904620b641b94231802e1a841ba4201840208c405f802f12ee20f4014898514fa140c0f984b30b021a4c5ca4231817e00bc4bb883d005226145de88ff0c1a12c4355830b03e6023406682bb00ca08c2141c1f30ee108060148985005e25dc05f8503107a0c740f984bd125a10a44ea41a985f235920c8c2df0bf102fe0c88865005e25dc46b883d130606a44518009123e15a44a6828911060a0c2958909017e1e2c3978201156e23c41d783c112fa1f041138a0f07fd0a260d488a310ca002448f883d08ae2424141c1a9114621940c8802f12ee15a44a688d701e630dc39689db12fa07460cf896e817f13f446b80f3017e137a0d4c1a9005e2c4c4bb419190ca235c1b3842080e3150c3c689f909ca06440818aec80d720f40f3807102ae05445ba806b023a047c3e681d1014d098e5e689a284ab148452241d184aa0d320c4c345065505d6117826282370e4c1c8811b1489051e22081471451015602a877481a310041fd83071465028607e80ff0cad00be01788830142242446b897d01a2228c11081750312253407c8ae3035b27bc5a8417581422424017888311ae0c646a5896e805f260c46b80a112120c644be80d111460884017891f107a19ac2908175065e26643fc8a450cfa1a7c302898511760c241c189d682eb148405089090cd6235c06888a312fa00bc48f895f126e20f441d8359031223c44a68ddb09f205d46e18985177e22ea050c02f123e20f40a080a0835325344be88d7184621920a0c37f028207ac5b58a33082905061fd8401062628ca050c02f123e220c050837d1306050445d41898312235a0a0c97d0c0a149c46b80d1114608840a08ddb163e1af407c83348283034445188d7028206261b38188828305040c4cb2910c9050646b897d01a2228c110855d01d60cdc39685df13b6100c33140a19106028446b802f123e0c2445d883d15520ecc17f82e112fa0344451822107f606a422081ab06ee21941a7828901d623c4584872b0e360a94052c6051305028644188d712fa03444518221005e247c41e80a1130a37e41d688f110ca0d640a08982814300bc48f855d076a0ff41ba80a1014a1a620b6c30f0bc2198c6e283f9031206b45328a33014e0b6c16f8cff0c76111417940d181a200bc48f830f0aba20f42f0816d07fe0744398896f1c7e26120e8c02f123e0c3c2ae80d10bc205b41ff838d058a21920b6c8f1037a05b4432812b11ae12344b7416d8cc629ac0a6816c8313027c4de40d181a206240c6c55d0efd0626017891f061e20f40c4898518061574017891f01a206244c2830f1796364c1dd8ce9107a05840fc8273056206742ac8698831300bc48f830f0d0206240e8818d1305074601783ff123d06360688681031a06242ae81d1183607e20e8c69f005e247c06888d712fa20f422b8ad1121222ec18c812b01a90636017891f061e060e25d809f0bc6060a0c4c5e3005e247c187883d16ea)) (q (ReplayFast.packedGroup 6 0x2414335803f0422234c55287250e7e26cc18c82d307ae021c117822d003a03f41f488ed027e0d041b7810302b2037a01fc03f11a5038e12e834c81ab0c3c6dc8106819f06041fc81f101dd02ae05282f280c7038c1b98075085500fe01f80ab11da25e416988b709362ca44ba896b0856252430284ef0982018c4bd82c505e205ba031c49b12f225d4302896b16522524277801310fe130420982d312ae20cc3408665019e0504482831900c60cac44f85d11a5e370c3da87bf0f7a147429483e10e5e276c161809280c716145f5816e807f02ac45b88ed10c2371c06a849b12f20b4c4ab892f106625d4302803f085e25ac079800900260d0c260891b10fe1c94396814113661e344ed89050336025c50b847307c2106c031403f92f225d4302849b10c2252401f889f02560cac664816e81ab17842ef81fe815722dc0af89790156227c5b7872b134a035426a84db03290356055889f16de1cac35f835901aa0e34169891b010e133c30a897489ab25e4055889f16de1c941ac80d5062e0b4c33184eb13ce25ac260817110fe0504482866b074a27a44bd897507ab1614162417181f214ac59c40ab81aa0e342f08a6b0cc602ac1ab891b061e1b1c55983ff02e2013a055c0d512d629ac4a483d5015625d21eac0d50bc225ac33184c109d629ac4a4831712f2255c41989750c0a089c4cd84130e5a1cac4ed89a509ae189c2d285290585093611a828281ab25d418b886106b625e44cd872b134a0e34126889f0a7a1c943c684cf12f6035434187e712d509361ad800912360c3c1ff81bd036712344b5415f916e057c4ba835712360d6c4308b2906b2227c2f0849b12d6130433184eb129210ac1878317067225e4302801310fe079c21d83ff120a19ac089824d0576394c16283d5036e06cc17a80df0039057e45b831709ba135439589a512f225d430282270a16057c0b7894914d60f4a0afc15f046a0a6428343d387a62182285c8b709ba25d418b84d50e5626944bc889f0a7a06540af82350a0f0f4c43084e58cc6279c14143d387a625aa26ec317116e1ccc4c984d5933625d2267c2050d2d12ce08f8030895b104c37b449d89d62e144b540f5898203d40e9448b8282043a244c52b06c9121e2958dc2879f081434a40cb8d2e1a5431a80cb037606241688249079d11fe129819706a2014c5fa43fb87f60fe41db844088d70e14231c06f0535116614d83fe87f70fec20083130535115e20d80b080c3018404086d10d91109e0778698880b350c3c043e389de1304338831905a61c94396878d13d2276c10384d7059a152450c419b8012246c4bd82d30cc613ac4b584c11be223b41f1819a8687218455b83670002227a161c09901f60ea20d1c4250cb62d744d787de80db1e344db806c816308fc1ac831705a60d0c5b181a3157a370416180b10d95042611f858506b20c5c16980f304262c1c6058b89021a0424392872b084e26dc35f87631b06370402c86b885ef03441d681df05ed002e0058404828f002c0a340d180160342228c00b1c010506005814082db002c0b641078016041a18ec00b063902b600580ac8643002c190444780162a420eec00b03b9102e005840a875b002c1d642678016099a120c00b048111160058652857f002c15f416180160582206c00b08190bf600582fc8887002c67f437b80160dea220c00b08810dce00583728877002c22b443580162da2219c00b13ad06060058180885b002c560430780160c1a214c00b1a7510860058a20882b002c60142f380160bca201c00b16d50fbe0058bba87cf002c55642f780160bda1e0c00b08c50ece00584588727002c471429b80162dd2124c00b16cd06260058a7c81df002c53240bf8016297a053c00b173d02960058aa88123002c4c5406b801628ca028c00b0535013e00580a6809b0d644d1404b8bc612ec07740158c460ef434d40138a5603e400983350e5a26644ed87f9161e19f2009c64b0ca22bfa005c04f002a004c00580bf0fc62ca4233804b0f9e0054009800b014a007427c874b031201ac32f84c1009a10943d7841303a632143e187c9040e26843b68c24809b005400580130fba00a43d180510589012e00a800b002602fc3f1874b0f5e005400580131652119c3e787d700d6012c00a800b009a004c0488aa1033d02fe00a801300161f3c00a800b002601ac3a580a5003a1ebc68387d6814b00540058013014a140428184670fc6013c3a580bf0f5d029602780150016004c05287ce817f308c3eb40a5802a002c00980a51626119c026804b14761f8c3a5806b055a0e2a052c00b002a004c3a580a508ce12dc05f40a5802a004c00587dd00521e8c3e78051058a02943d741918b5206420b6c5a902d9060e2d48182820f16a4124402f820e00ba112c225005d073e2d481ce81c7038c01743918b5217021c5cd51005d0e16577802e86f30de4017424d849a00ba1bfc5a919750dee320802e86ef16a46ed43758c8600ba1b9c645005d0d162d4865486671754017432d8bb200ba16ac5a905a90cae30d802e86172d540174307870a00ba17fcb83005d0bce553802e85b3223c01742c59ad600ba160cc0f005d0aee34e802e85732e3401742b1968200ba128c251005d0aa6310802e84a7094c017429b8b521cc214cc5db005d09762d4825c84bf16a412f42898b7e) (ReplayFast.packedGroup 6 0x355a084c5cd02110ac61ad82bc82c7196c0b1402586b60092154c65d094102de1b380b680ef0d6c03b4289805e10c2050c357014109fe32d857a84730d6c11c4119878a0462134c35b0919099e1b189d883f315740fc422f8aba14ca116c55d097d07fe2ae855883ef157429a401d8b0200720fac57f003907ce2be801c83df160c00e41e983e600720f1c1f7003907860f0801c83b3078c00e41c983ea00720d9c575003906b62bc801c833712f400e4197897200720c7c4b7003905e62aa801c82eb154c00e416d896200720b2c5310039052e0f4801c828b140c00e408983de0072017c14b10b600bc44c895b0112198c4b18c23028a250c0afc5010039022604481948297258c04481950276259c6e6801d15e2254a09dc195058a279c331409b832a08141348288805f258c044829905a600bc42d895b0cc613ac0798145003a14044a18953063634240cf402f92b6022414c82d314d6198c4a184eb0a06104c18d801d0f1e1484017408992b604ec044889905a623fc00e8b2912861d6404d40898296250c2e782d312b6161404482210826290a0accdcd0039052e594813b92c6216c09d801d028b125c24a82d309f614840798d0d12a504ee42d82d312b604ec44c8569128613f404d413b98462c4c4a140ad8876043a04dc499092a124c2c285cb082634a2044c5850b96125424c85b0810f08842e6829480ab015422a407986fa0bda01fc8730e49007604d808910fe007401f88d305a602b40438079120a0e0409d8225078a0dfa09dc975011221fc04d803f00f224141598e5311a60b4c05680871236049c00e889f12ae20cc4768135032a0c8209ac9d10e561afc39289b30442161405185cd08ae0a82051c5850442173c20982a080f3028c4698079003a227c594894912ea173c2c2822117fa2762056c87f007e0a7c1848ca1120d028e43f803f053e0654051830919422ca413340a3807e234c16980a3010e02b405cc195060d02b631982d9009d028e0ca809f05f20aa431d8481165212fa04dc08910fe01e401f829f10c2002448d8ca10136234c22881bd036623b204dc03f053e02244308009123632841848079003a227c1f788d307fa23b4079838d12ea11dc1e9408991a6022443080f912f201e400e889f12ea088419b872d13b60a5c4b5408981f201e400e889f165225244b5809b12e901e600e889f007e0a7c469835906ce0d8c4768861123601e44ba8b2907f608844a48ca106fa25ac07c8905035a067a03cc01d113e234c1b1891b061200fa00ec0ad011221fc03c803f053e234c09d801d11da0d5c48d8a8d1942100200ec08910fe00fc46982d3014604d405c8087028a1ddc00e822f03010516044887f007e234c16980b9010e028c09a83cb049201bc0be801d05ea0d2457e40b9811221fc01f88d305a6028c09a813b053e32840f380b907ee052c14d801d049629e209ac11d01fa39341f4804f1bca0edc04340a38276022443f803f11a60b4c14f80a303b2047c17a8135003a394c1f48087194229a209ac11f045a28bc09a83b9010d04ee01f88d305a601e418183011236021c1ab853911d9022601f88d305a602b409d80870112060446982d3015a04ec043897902e6022417f803f045a08bc00e8975027e1614482866b063214ac07c81c9083904ee04480ad007e0c0409d8441020e28a4116822f023a007209dc97911a605cc04482ff015a00fc4ab88330726241409d8211045a08bc00e811d07ba28a41a8897b184209e40c7815501c214142958b5112920f8c4b5413b807e022405685e106da118c1e141078882093c0a28a2881bf11ac0cb4089815a25e44698089053214ac07c897514d6198c4a4849d0826268409d408991da25d403c88d306ae246c056808914d6178408386628113234c18b8979015a02244bd866514d625244b580f9095902b6095807980f202262758d5e80f302b44a4897511a60224482807910fe25e429580f90826137c4f789d2815b022448288d3063201e443f89790bca0562044c8d30112037c48d803f06fa0c046fc4089811201e443f82d301be246c01f837d060223b418b80ad10c203ac4d187251366057c04e80c107f20e3419f82350885057e06f891b007e0df4180806b07f102b606f891b007e0df418083ac8113037c48d803f06fa371203cc03f01be246c180838300f22414200803f05660e0c20180ad02ca05e40ba801c80f300fc06f891b070610b406f891b007e0e0c21088ed063e0c041c688d305a601e41088aa50e4a26cc19f82350802100c16f816d061501e60cd80df123600fc1c1815f06020ad404780890802100c16d827f04fa179403c419b81be246c01f838306020b5c201840082bf00fc06f891b07060c04483414b801a03fc0478ae881bf234c06f8974827f047453840df85a60f5c0048861010e17845948663129213ac183896b082613042c285cb01be08442d182a10f6a07ec47640df8012218416983d7010e178433180df007e0f0c0c0814b11da0c8418b815e81bf0024430803f01be00a4469897b05a6066c1e183050bc201d413f8663129208d44ba89e712d60ac409f8cc503a9066e004802912f6218406f803f03030f0c0b7c06f0a7104fe48288ed027e124206fc90511a60c6406f815f90fe25e42f081598cc613ac4b584c102e1037e4bc800910c2)))) (q (q (q (ReplayFast.packedGroup 6 0x75445e80d5117e148459488b10dba13e445a84c10a86022c26b41d583aa29ac45841d58532056445e8521027622fc014869f115e002c331895d13ce22d411885430c22101c28a40d5827622d445482d3117a22e453588b10b96161436e8681102e109427784c10bc2198c0a2852108da135c10887810f0e1e1406a878d136e1dac4d287ab115e139c0ea85b101661a9464382cb0bde04c2119c113055107762558a70834707641ff4187842209ec598801282fb172c2b2416f8bfe180c01741618c7618f42fa8190829306742ad414789e218144d841438cd626c2090c72d0e56276c4d28d8e817f18ac119406988c203e452b406399b2082201ec61107a100ee01c802d11aa02fc03781e9007600f40a4815700d2038411a8253085a095c465403d805a051201dc02d017e07a4037809d0052236c01c84c111aa018c1f3819b0402196c2c280cd0076012c46584ef0b96109401e8121029e040c27381a30f2617f43d98a3e824300e40708143006e095c51e87d7046a35a201ec1e900de03340ab803d030e07ba05fc0290a72236a034c11f023a01bc57e817d0fad00b6016811f028e01a4536814700d200b408f8103017e094c17f82991a6e048205fc8d5007213b4100865b017e232c2128b5d0f261ecc6158442817f14142f280bf089e11346914147805a04743eb824b023e00a446d853900de110a020c04b00820afa090c02d023e04743bb87d700d204841278446824300b408f812100d2110a090c06902ae00b4081823504a600e432d84ed0a0a232c2128b5d0f261ecc0ea88d4805b0d3c0b08253005a161446a402d82c2092c0a382490242148c01c84ed098201bc53888c304a6196c1008819118e049c19c816f1196109446c86a50cd609540bb859b1a2a0e9c3f9802d064a1e345ae83270a8a14b20bbc6a5191609520b7c505163217944fe815282c3058451e8d690fad05860348161079a110a0b0c39b001613420a4c06f03d205520a3c02911b5048643783291c9900e60a38039049605bc4078442807304840a380391ad205bc20581768073052414f81610bc200e20b0c1470a72027409081dd081605820eec121028e003408e8a4b03ba058420f41dd82420b9423e848504f609dc31e41498242051c00588b503ba04fc0a4853908320c0c172845d090a02344e641dd8242102c45a8181028d04862f08120829305240a3412192da051c0ee89470a72106404e806f04f216142e5803902fa0c0c03382870f9e084409f88d112060c64209822b01f2048443e403984f2051c29c806f013a22d401c83e7143d00e6037809d128e25b4005891907ce0a1c01c89710c0a1a943804279828e14e404e806283bb051c29c81dd0096080412941499bda0fa20a3c00b06d2246207ec22d0c71037e34980bc80730c440f4819b0071020e0348082807300e4401409590fa221c5788884807b02540f7400b85f609e40a3894b04f2051c4a3800b007a119c14a8a3c807b037c2c284c104f2051c465811d07ba28a4530814912a2110447e80fd02aa0f8443c81450f021182005c00b007a052414ac11f052a110a13cc00b01be01d42f28505040211320a4ca290882053a0a3c2791abe05240a3811f086a110c1a483fe849f093c22142799452110413c815509d609e419a814484f3002c13c806f05360d2a19ac00b145211046378a61021e28f410880df029e038401e830f0bc208cc14283f7046a0cd44b9825713010cd619a887d11a225c4291836a866b095c13ecaf112fd041e28289468017041c005827d05360fd40378ab084fb0d3c13e8295849e0a5213ec107001609f421a83f506a50a5608f83491566013a083c295020d0bee037829b017d0bbe571888481bf0dec06f427d84fa041c037845883c307a40f0804e832f065c02742cf870203f466b8189078e0f240f2839e852b0bec2204251853607240a283ff03a2013c167834c826f07241ff405b80b60bbc09b42239246161432686470c9e0a6446d898702b214846af84eb0a0a279c4a882830826094426b84410f161e146e2872f0ff219f43028595117e0cd41c18b9281ef181414a40d381ee106c0698222852b089c14a447385a62c92235c22111b5063e0c78b0a88c7094452d4121823a03f47268121009d117e34b819b0491115e30e8c7d02f2078a22ac3e31add11461e782d903fd10c61888182885b17940af8662883b188c02743fd860a2b4a0f1c0a70c7107660ec81e3009d0fee0cd801c835b066c0d6845887ef0e0c22843ef984e09721d1ccfd17950e86046848f083e01040078ac4866319ac4ef40d186fa03441fc81e300d509a60af842a83a3027425940af85a60c64198872513660e8c2b18af904d227941d080af03ad01560e88638805f00bc02a4135805e04d2161c02f058502c601780b0821300bc0844281805e0a0208dc02f023500960178024842b00bc10a43e3805e16621e9c02f133d0f2e0178688875300bc1d443ad805e288a0fec02f03f90e4e0178d2c86ff00bc6aa4373805e30ba0ebc02f03ad0dbe0178454868700bc3544341805e1d7219fc02f0ef50c8601786b8863700bc36c430b805e1dd2180c02f0d690be601787ea85ef00bc54a42f5805e1d1a179c02f08bd0826104825c85e3212c16bc009115d0af60cb81e3003900be01788cc83f7196c0fd42b5805e) (ReplayFast.packedGroup 6 0x50c6a488cb022a231405584250cb62354209884d09d60ab468988c1040e044429d801503b105fe0a188cb022a05fc46241138286232c08a88c5022621340bfc06d0289044e08a88c5077623041da88c3063e19ac1c68143119602ac46a84eb11a216142608113082d050e46a8115118a02ac2c284eb1652177c0af88d1109a23642608df502fe10a425d863d0c76050c34c838d07760ed446088c30cd60c7c0f584170002222a0f5c26115720aa20a1c5fd013a234434981ff07fe0fe40ce81eb06fa21bc0a188c282ff236408a88c5015623541848313014a0c3c03880ef1116181434c8697037218441a789bb118102ae0ca8df505b202ac183411584fe02e413f88cb11a22354275865b0b0a10942e5800911b221342608413028a05fc2908115080a135a13fcb2900122132128c30900e1058e30e845f05c9022e26084130ba21614212865b011503d60a2803a80ab0df4038403b81ea0154462803b1116198c2e488d5057a104c46c88c710320e2c2c288d10cb61304277842518fe07ec0b18c85099200ac3c087b50529015607a82bd00da072408880f5057a10bc036800b04a2198c2e488d911aa236c332838b0626234409b84ef00a903d607a88d4846705e421a40f5918208cc46282bd00da198c20988d91abe065444580f504fe01e40a088db00e221bc332848881eb230433181951abe222c15e88c30cd60c7c468865d01e908ce15e88d9085e00a446d82f1118619ac18f838f0172234426084ef0466357c44542f185e20af401488db082609fe15e842f064614ec0bc88d10856090426084ef058a066c0f4827f03de1e3c28b8d5a86471a641e3818903c20fea178c2bd0052236c20988d90a4213e40bf81150a760f3c34a85cb0b0a197430888d1084a13046ae85b082ff236427c85210826230c1788176822b236401488db02fe128c27c85210d4a104c39e87a913f615ac43781bd022a01c43028701027504561598381059e1f5c18e808f022905fe27c841302fd077e04e81df037200c2186c2e90d750bee0bc850f0d26029c5c7853685cb182c22b424984920d32168c6230c760b4434b42bd927a232a132c2bd084d04e607283d280ab104c1db829b03b2066c0f7851704ca16d41fb85fd133a0152076c84d0a9a0e3442688d511b206541b0805d09fa1744209842f118e2064468842b098204341418caf046a03c4072833d0e6626843db84d70a520852036c42f00da222c6af830d1a9101b609c806d109a0bec076886e8273235446c88c7103204e2069c69f0cca13e4290821d018d01b6186888b11b2235427c85211bea04ec220806d061201c410e83650c9211b2036c8d50ba2236427c85210826231c40c8bcb05ca0ffc460886f071a0ed403688c30cd60c7c1548ac90e6626843db80d3057d0c36217830f0bc2386418383039bea0144559842881db10bc09380ed031a222a076c8d911aa0504461866b09f214842e880ed05ca0c24052807106ca0b62076c8d511b219ac463881901da236a17dc8d500da2952132cdc300e101b646c88d5118e2064036813991b61994076c69f06e501b613088d911aa13e42908413118e2064076884d027604e433088d100da23041dd836c8273236446a826101da213409d8df5088213e42908413027203840ab805304ca1e1c26b82f189822342132c76b16da1094468413991aa357c44584f90a42104c26f8787134a12a4132825711a103b627c805d14aa071c07686fd15721e2c63786c302710b9646a8173028210cc4618323193d0b5e1be890a80bf1dac3d9805e8597146426b40d5898a130c1e9405f81aa017c36687048263161402386370b620b2c29f861902621f542a08340837718740dd8c7c81970b641028635014a032a0a9c32b118105460a88bc302a507ce11385a6832f07640f981ef02f2065a0ddc697037607fa0f8c1f106260332160c6670cd20c2a15fc64d098a0a5623c821484f7008c015827084f30434239427781121002123c47508de10f206ac5b10b6e0b2c1234071917a0354038812700120bc427d88a904ee222450785e10256357c13c88ab039a1a7c45f83bb08322f2c20a834d085203244368187061a352213cc0711152035445e8817116a093e27d824e84ef22a4038836704c222f406a8b9d116a32943c5872f156d093e0128ca481ab035445e41d5804a226a06ac8b501aa01c440b81d511120c3c2f08663085a13ac45884c1049e09dc19588a911561b740128ad484ef035433184eb00e2196c2128b5d19f6040c455834f035a0eec0b0424f81aa01c4093812b0f2e1e3c39789a1052e21b4044843b1b8a22b461b8c9e83ab22e44548071049e177c0ea424f80e2198c0af81d5984622c2088c3bb179602940bc869881ab0b5c038408b990a081c29d86950c2234a42d8855f1ab901c645e884b0116035408888ab028a148445a84c109d6141436e84d70f0222e445889e711520b4c5ce846d058a01c445f41119096035428288b5117a051429089e709d6022c444824f03a901b62e78425047e197c26084d70f021e1c3c689b700da1dac26385b7022210dc21c858d0b16129402b83d2849f130445888b90dba35740e941d5916a13042908195058a1b7445f84d70cca1a7c2a182c10f010356425808b11522e7442588b9116a198c594819518fe22c2045c5e102b2)) (q (ReplayFast.packedGroup 6 0x104c08a823a81cb173c0b940578ba2104c11f81d3084a0d5412b87c301ca321430184c913421edc02b8214800b001448e429f82be24f20b1c41305cd01c60b1807085330bec0384083810601c214ac3a100e1078e0f1807085270b3c03840d181a201c2147c3fd00e10a361fb807080f301e4038428b855601c20c0c18100e106a60d48070833b0a7c0ce4119853e0462140c40d00e1064e0c9807084f70f0c038426f856601c2033c06700e10996370807084bf2e4403840a7814e01c2129cb4900e10246048807084670a7c307408f811e01c210fc29f0629082e1058070843b0adc038408d811a01c210bc29f07110836305807083eb183403841eb860a01c20eec38300e1076e1c0807080b3016462d418d8c0e085c160416f87760632098c585082613e42908357062e045c3808c7305420d1c0b740b3884a13b426085210826172c26b87810f0e1e143c689b70ed626943fc8207016610dc3ef821f08de04c206ac66b0a56137c3c587850e5e1fe406a8b50834f03ac1ad833a81ab03542ca8a148287050c392415d844e01c406a810f06fa37e206ac7850ff21e0410c822905a619ac18c8a1513d217fc30180d482af0d9c6ac4155834e057206cc15501b2055a058c23f055e08843e5872f0e761c44584827b0161076622083fe839737d40ec41c38f32138a0e0c4091406077416e820d04b9063620c80ec82e713bc2128cbf0bee331a08dc5850fbe02a608a87b481031a9412a406181520bca021c98100522472011c6650c0a19f2010c3b50d31001e0ba8264800b002443140038d4a0d8c6a6821b05d2001c01180030e362a9462189dd0009001e17483630d4a35ec6a683eb0396086c16482c7073a001c3fd872b065e148454440078086086c35f871b04da0a8c15280610b9e008423d860101021b4c36786d50236205465680068237215409d893e800f0d0c33482808007010c17483630d4a0fcc0e18d4d07d6072c10d802306360c0438d87130006001c40a832f13321fe4014800480471a941b18d4d05d20fcc0e1804304360fac3958b0d154a00a417a40058d4a0fac1f981c300860c6c3898003075a072c6be800505ea001c140866908aa0dfa003c31b0e26001c22983930525001635282d3154a19ac18c84e90235000e02186a5000a000c0118021066e1cac4cc871b0ff20a4c6be811a80c30a8c152802108f60182083c42f020e04be004885e815b253c2f08543085602fc55588f3061e357c15d88d912fe08c418b8d490c22110420083ff071a02b440286910ce2043c16b843b00e222141138068815b104c26080bf11e60c5c2798aab107e26840cf8ae309ae0b2c04c80fb110a147c1d4843b15ee1b7a000c001024e0632000c0bf155623cc2f28a6b0cc6219c00084eb021a04bc2a18a9b0f2e1b0c39d81c1151602b4442412f94d6219c05f88f3130e0ac446c40bf8bc202fc17f865b110a002c433806d01d6198c187812b09d625fc2c284c1025e261c0b9854302be06b44a7863d0b9630a20b9c00b10ce02fc17f865b110a01b4075830f0256198c27584c1025e25fc073894f086210b414d81c709b104be1dd8bcb0d3231bc0de853b020633d205fc421061e01b40b98b1d017e0f64087800b10ce04bc0bfc3ff16fe100a097c3190cb60eec4c3897f0ce2089c2c284c101e629ec3bc40bf80160a641298421070605fc1bc812f017d05fe1fa838482a70c646a541499c0a236209cc521129d04b631d8481045a256404f80c5020b298c12f40f580122122078c3b3078208ba076c1a304661a62072c10516d901b601d88db11b201b446582bd14ea057a036c0f5109a00ec46d88d911aa00a4462842f00da03b44458d5f0bc20c3c095826911a2039443782970f0226cc078815305760a0c08681a3046a0e3419e40f18f1a130427e8cfb03f62302072c03b11b600a446280ed111601b446884c101ea04ac187884d09fa10bc46c88d5103205cc21d808904ee230c1ff8c9f071a181407288c102a607ec3da87de81cb130427e84130cca0c7c57c841719aa1ccc2a489a1025a03940cf40ed80da00ec46d8029118a23640bf852b10de022428e85290a2e076c468866101ea213446a88c71032050446180f108020ffc1c180ed11820ee40d681f5029218f2078c5d108260b8418480710c0a08742d387bf0f7a1c744ed82a5033e0a3414580f1027105fe01d88db005223140ed88d100da09a433080f5109a017446a85d109fa104c46c8665118e206414a817f09461c243b38b6d084a0a0c11a81eb05c20c24137821d00e107ae147863c83b703d4426805d11aa00ec46d8029118a01b427e88d9118e206433181eb02fe1d9c5b688d1084a06520bfc5d109fa104c4d087b703b605fa14ac05d0ba213f42098afb087a1d9c4d087b703b60afa0f5c05d0ba213f420988c71032145c294852b10de02240f784a3087a1d9c4d087b703b60afc630821482ff0afc26b406d8076236c014806d118903d601d88db005223140bf806d01e905fe46585050579050e32e89b3136e16e42db861118a632da08ac65b084a1e344db8cef040d039607880e50a520ea2089c1b918dd00ee0898d5f022600ec42682bd1116198c0ca8009118a01b46fa81d911a2044415688c082272364468817f0226050c08a88c51a9207ac445830f04ff37d40d141eb82fe) (ReplayFast.packedGroup 6 0x1a400a8007062603bc052869903720d3c472830f112e0944170820512960ddc101803a800f37d40348681001e001c026889710b204ac4a7804101da05bc1c683b511ca251c0d0810e808301a4003804d10b2003c44b803b01e6253c6fa84290256178400a820500fe04e403e80c5018218f41ff85fd076a0cc40874007801e00541028df51652001c01d842904020104409818310922274452824f1119005e3408048801f005c01d8df5000e09840c185df002a08141eb86810852003c25d863d0bfa30143da89b7003e012602588f2800f177c0af8197000e063a010c5cd00922034058401784c20054102861100d2003c4a3802111ca08fc15787cb009a1cec42c8361002d013600a806901be0132010c3bb009a038a00bc279007500560348a390d2e0e341df80ef014a00844728015033618ec2f0819500d2225c028803a802b1a5c07783bf014a008451c8069002a225c2f0812d0155005634b80ef077e02940108015002d00862ef820e802b1a5c1df80a5007628e403488e5004221644148015001d01465b18733132627440074021871a01a4594813b00a22394010889680d300ec03480ab001e0b8418980a504a20c3c07788a10b9e1a64089820311dd01a6217842b00d208842e882c5016e024405d837111d502ee25487bd0eda1ed43c68413084a31fc27784c1040e051421b855f08d9024604880b700d20984071884e816f10bc2158069058a02a405b891710bd02de034842f08560b14054824501c2096408183590442090c07c8053054e21f2054c1d31aa61f2a048cc2300d101f6082828480d310bc034830f1abe17840558df50852172c209807d060602742e5842f1a92217c0cd811b0bfa111203ecdf5061e10a404e8d5f09d6049c079812b1a9203b40cd83b5088a043c2fe8121186d01a603e888d01c601f444683bb00d233f41b6407d885e10ac16283770b0a227403e884900d2094411380a9095101f6409807789ee13040ea4069913a10bc21582c5009a0ef4277842f06ee05cc08d88a50a561814048886a80ab03e406a404981e6302c024801584420422007c03b12fe01a41eb8681001e012c13f400f80aa01dc450800f10c60d9c1698069175e02ec4aa80c9047e00542ef84af1616120431e86110c4617f40fa8485032e2dc42248521150e338c21187c30c9a16ea00ac077114201a45d7805510c602ec4aa80c912960ab44b6400f80d22ebc02a8863002a02ec0078954802b0f5c340804b11de044403e81b30029003e064805500ee2284431836700d20c5c05b800f0bbe252c1ff805d037a2cbc0e5400f83ea01dc0d4863d02da120c00740c9840a065424040bb8d3220dc0ba824f12d902de450823f16e2084c086896c80fb015403483d70d02068c00c804a80ef01a46af85e107fe37d4214897f09d600ec20180c1019222041438187050901a602a8863071a0eec477803b04b625b202ac13b009a0e3402883bb114223bc010803a80a304ec2f080508043134c010404d9bea0762010c35904c20c5c5b7804d13a20cbc1288abf019e2cb40ee87f0802f0b141ba842a801f0944007802100aa097c0d781ff0a262872007c017006e094410581dd001e06f403b806910be22740b389d1044202dc3928947136e007c2144069862e346c5d68069108d01de4b6888110c613d40758076801f094410581dd06720ffc1c683bf01de003c0f184bb08560b1403e8b6309c208ec39c896d10c61bbc11c407d909221ac44e810d034d00664b68d1b10c5003e0778251018a18f42ef807d001e346406d4017806e094410581dd067211041ff83bf01de005c062863d003218e201bc4650375005e00b8125029e04045bd800f01b5006629085df0eb2065430e86230c5e18a43168441019e0ffc1da83bf01de1a4c08780bd0cd6048c06b84410176053c0c2803703ee085c14a801881af06542ef87590a4211041ff83b5077e03bc05e866b024617240f8805300ca107c06b809103ee123c00c866102a1005e00b8da101b70a7410e40198202036c00c41238b920ce409280171b420a7433080d900a602ec10e80d79972370c450404b808a012c06b817f077628e4071862306da11041d140e383060eec2158a39058a188c0718c6f0246044c34c40e3802e038a0c1c3bb16520d3c34c80ab02260d346fa83ee82ff229c4c0822102ba2ca4434836701e614840e2897282bb08844a885d102ba065433184eb0a42308c434836d12e60ebc486866b0632370c03481aa82bb254411089730eb21484260846c81af0114025800b061e357c09584eb0a4201fc4348843127e26040798b010dd611fc2c2817f0306254456d878b0f0e1cbc4d28ab701ae05740d5c28d110d05fe005829b069e05fc1ff81ab03f101fe6af830f001602ac5e58df5082a080467481f900823522025c04511ea23bc03f830f1abe02ac6fa84eb040210a4290804111ca172c0b988ea80830274139804b00820f9203fc8ef11ea011444682210a420aa44278b29027623942e684a909f211b43de864913b6370c571807e855322341108367156e1cb44ed8ca511d501fe1c3807e82c305841ff421580360852152cc310f0231b2059c65b01650a8e46f8009109d007e2ef84bb06ea007c31d41e383c6033420e42158032004410a423b90f20e44423421580121f8a0b9c4c10b0a))) (q (q (ReplayFast.packedGroup 6 0xb1400784ed0012043c0018005024e001c022837700321a9429081731052225c09a8da7010e239407b8c590bfa102443c806305010066276894f01162292004c01108560b140038045001e00242608003002210ac1ea8015003223cc4a78413107e13b400281270b9604d421282a1114a006e108822704f6014c08a8026803300440038045001e0024260800308560f5400a894f000a04ec2e580bb002e084411381811149005618c82d30d4a19ac290859a8013001c0228003000a003c4b880810ffe1cbc0048267113a00e44754009801e001c02280810fe626cc290866b0d4a0c6400182d306ae037400484cb013616142cd400986ae0ce418c82d30cd6148404082a50fe600244d98c6a80070b4c0028011001e001c022894b106e24cc27c801b0006228400a813b12fe25b421286a50a420f6c260801f11de0d5c131811701f6006439287810fe6135c33f867b082206342f5836e803f04fc5388409078a14e408f824b0d320c443d781ff0a2604640414003803600444a58003062e23bc1128a710812280c4b685cf020608d401e4003803e006c008894b000a003c003804512fe0d8c3528a9d0006220414981db04de1ebc07f808f004206fc1298240803f001c0228363001e00444a584f90c96192400f8ce112fd007e00f896c8043000c0ed826f01e2023c0df8241014e0794032818b019a05a425a822e80071a941b180030762173c1c684ce803f03e444080e90c96001c0228363003600444a58005001e00dc4bf802108b6007c0178003046617242e780ca805f05a414981db04de064c1e04021806e191c3258933106e11444aa85cf08d204541608725094d007e5db850f071a0f141e780e511dd006e4b684c1000e01140878319001e00444a584f9106e0b4c05c897f084a1a94335852107b6166c68a817701f603a420882f68013148404087f90f0a0b343ff872f0eaa1fcc39f866b0d4a0c641ab838f1b66098c1f583ed01f607f2002c007008a002442a801f000e0114007802f0d4a004400d812f0166001200fc0110171000e10d82e9065e1cac4cc86bf0ea2000c13a401180422ca400884af0976001c022810f0312007a010c007008a2ca40178011007624f4083843f06322ca400382d30cd6011400786a5065a00142c285210982166a00fcbaf0d2e1a6410a86230aae013a008cb29000e0114007802f0d4a004400f810f0042001430289970ffe1cbc0f6803a8043021401d401f8022007c2ef8007008a062412084cf0d2e1a6430881b9036a008401780350c7a17f4002803f039e0a8c4dd80f4807f003c0038045025600ec1a38317069e0a8a01ac01f0312090434c8021000e011401781b90bbe0b44008800f043e04ac01d8a71000a0a8c18b83468043007c0c484cf0402177c1688011000e29ac282821f089e00d42244011803e177c0038045004208340fa803f0312090426786990aae085400882010a0a0f94224403f821e00ec18c80210bfa0b4c00f85df001e001c0228b290cc600bc00286a50cd60b440838997009e1fcc16c8585098227a2010c03b003e177c0038045066618f41478b290cc60014017808501ea00842c28221021e041c26084708043029c0c4831d05161a640ed816b0d41007e49e8505000e007c022810709d602742ef800f007e029c15c863d040217f4225840f0012008201fc007008a003c49e8505005e1a94002801f020e13ac2ef803b010a089c30280f7007e00842608347081e164c23883170896043c1518201044900fe0038009008900be00488668043219c352852109821e2426b401f927a177c06182b90c7a17f42828007000a030c0398007008a00ec0108c05072a1ed408789b70382007c1514021813a027c59e807301e9003e14f800e8037002442c4019862e26cc3c682070a76055434c8d6700c2062200ac5e11141003e01d8007008a005433180b90b921784004800f0032225c4098893113a229445084ef01761614209811b02e608a45b88219022a17fc28e878101320be200cc0070076005405c86630bc20114004800f06c60064414894b128e253c05e8585044213040ba817908e204d408788e514061024120861d0c4618bc314823505aa08240ad830d011a087200cc007008a00ec1b180150172198c00485c905a60064417896d0b0a088409a84a911d61ed43df89b70e5e2a940878a0318ae102200cc007008a00ec1b180150172198c2f08009001e1724169842509de005c00d802111de0064284823508120d440878103007e2a92010c363047e050c6d9401b802a00ec05c86630b92001c2f080450012003c00b897f09de1304212836304222dc400c88ef062e08fc59d817101ca040c440838d071e052c34b810f006218bc314826480330b4c038801919b2078412e81d1009e066c00e81ef0a7605d428b801b1a1a059407c888080330d3412481e9033607bc00e850f053205944aa4017844202ea007c00510aa203442c885f10ce2124277800e802b001c022800904d20b140038145000a161401d808509d62154406885910be172c433841305da046c0b981150c0618142ff851d0e4a1ed40178d7e801f1304169822100ae12a415181fb0f69001e03483d7002a184410280070626029418780ef0d3205e40dc834f001e2ca401d8017003201041ac80208083227468d8848801f) (ReplayFast.packedGroup 6 0x1442c806d01e60c6467c80928037004400c8007008a0504087894700062f7c4928829000225440028859032a198c275806d098203cc18c835f1b7a1c9439685290a3a1e341f089db0b0e162450b833f0616106c01986b68033001c022825103ba09da008c94700062f7c00089510cca20a40028859000e011443c806d129603cc26084f10a560a5c008814715fe00940ca82510bfa23943318015835a18f2008c001052e1e04260858513d2051c004c007008a0944068813300d90006000829f0012253a007c5cb0b0a095c6b0816280130014004814910cd00260038045001225c405f88a4801325fc0028867107e23cc4b8807700d900064bf800f0012001c02288a5000225c2007c00510cd00260028867001600240038045000601b459f8367107e24ec4b884f50a86341c26080f311e6003c44281c702a6251467a400f89820d9c003804502820a340878acb063219c4392872f07e21de43c685850b1202d2005cc2300d900260018986800f001400181a4800b01b400485e1000a0ce40018007005201145948d5f061e13ac0a2800b001e076400880ad12e10046220830f00fa0584037822d08ba0644240400f8012357c0a2830f165217840028339001e0ffc0a68463148204b2007c0091abe05141878b290bc2001419c82db05be04b4272400b8a42199434f8af10cf625b44a387f90f0a2b8c04a890703ba089c0634007800a0c5c16980090bc2000c4c08987000e01146af822302b22ca4275852112a225cc20984c109ae1e043c589e90e5e19ac087814100f2025407c835e800f000c00485e107ae001a004cb29000a0ce400180090016003c0878019003a005432c894f12e222944c3883f127600440ca84e511b208d41ac82890e661f4a00ac00300da0054128840103ce006a00cc0090006006400eca9713010066036800f021e002c00480050006006400a81dd0037006c421893f12a2221c20984f900a9006e34f82550ffe1fe4397878513a2225c571886a8033000c4a78971114a261c054835913a20e940ca84e5002f152c3924015844e0c7c302866b002a1a7c08583590a42225c27c80c6802b000c4a888a7082613e42e885210b69003e0058009000a000c0a08079001e01b44c08951114e261c2358015110d003e19c806d062e2dc4007897f14261a7c2908728801f003c44b88a510d6005627c86050025003e18b835913a21cb44ed810b05de253a006c48b1101002e0048005000601140218029114e000c022802912a201140018029130e1a941ae806d130e24fc42182b4801300140018009008a010c0148843127e254445385d106ba01b4110800b032a261c4e887250e56266420989b30d7e1fe4150805b001a08d42158282801b0d7465b826d07320e5c1ef83ca80170114001802901462542004c145000a0ce400181c90cc6065400781370012066c5d2801d03de0504287899d0a6e06445c74009828a198c007813703920054002833900620494006807b01b100160028145165200240e48d5f0cc617240ca800b001e04dc2008019002e01b200cc005028a2ca400481c91abe198c0078137002a000c0cd801d03de143c2ad4017853601ac47788e5111a043c09485850442104c254822b0f6a1ee407c83e10ff20e1c47984cd0045005604e81b70061003e0e480a50c62077c00e400b800a051433181951abe2ca4001801b12a2229c007806c80132ca40018045008600a400d895100da001c2e485e1032a005c4534005801200140018195000f13443314005801206540018b290cc6279c59f823100da184400a800b06da0e341d7810f0032001400388a702ba261a00cc009032a00541b683af021e002c03680191139001e33880030a8600140038af10d22229441f893b0512201200ac003149a23d2004c1270006002400f810f002a2ca401088f5068a23bc472888d0ce216142e58d5f09d623ac20984c10a86109405d820701ce070c0158793064a017a010c003001637ac4534015803e043c0048003008a010c014858511ea229c0168039130e130400a401f8012000c00f8045008600a449f88f5114e05ec2f0803909a2261c10080b312a201d422682fd1b75007e0018b2900f201b400f88f511de239447985850041007e005802e8013007c01480450012043c03c8b2904c2009c017c3af005d009e01388ee805f01e45948b3514c20b5408f811d014a076404f82dd0362116c0ce80fc804f239406988f280431a7c0be401f80da000c594801b001e2542008c4f3093d002603680090022006600c89708037000c4b94019801213e418c82d30a4219ac15280190d4a1a7c025401992da20bc1b9401189f20b4c0018425001e0a446428004801f173c00b898080132ca40018947000f39044a8400584fa2602001c03b002200244a3800f09f200140048971000e011435285210006104c39e87c300320b4c008813b0b0a0ddc02386a5113a24ac1b182b48033001c022800f000a00244b886a50006004401c813b128e23ac417892b0b9604c2004c009021e000c0028011001e001c02284ed08560f5416280190bc2007c4a784130b96109400d80ba803f13042768521003e172c0b9401f8a4202f400f88e5062e0d5c050834710f207ac041829304de119a00fc13f14e2102429c811f049607fc23385130232019a00cc0110856)) (q (ReplayFast.packedGroup 5 0x44001842502c2128c43184130c0a23e2006c007008a0024000800500160eac6af830f02561784332806d0a5613ac07c817115fe0c5c2fe8015109d0026000800d0016002434f801100da03cc2908adb0f0a1fe45d0400d80160004004869f002213fc003804500da14840068c9106ce043c6cc814111010036005800100121a7c00884ff000e011400288a10a4204ac03680f31b320374006400980020044007800900da181420980f3044e004c44d86510c9a37ec1af4013844e18143c587870e5e2694309835e801300440078413000e011427e8001001600140018251001200640368b3f01a203cc0878013033e1e043c5878d046e1cbc7138b51186e035409587f0802720bc49580d510f9003e009806d00320024003804504a2003c331801109fa0004005866512da220426089b102e217f400a80208027001c022800f0cc609a400884fd085e000c009883712da01b4079801b11020504044810f003a23bc01188a1061e007c1954023863201742e7836704362b2c59382830e5a1cac11a86ef0d7e09ac09e82eb05c606640eb4021800a04ac55c401380da006c0038045001e198c134801100020014001883712da22040a08089021e0074477801302560d9c450401381e613f44e9872d0e561bbc35f8013061e11fc00fc1ad02c1004e499883709fa22845b8805d04e2004c126401d81e60d6c057401b81e6001c022800f0cc6004427e80010016199441b896d052e26c43c580250bfa1cbc4778015061e055c450400f802213f400080070b9217840ca800f114220dc499805d003601b4009c0f306ce2dc42ce8ab70e5a1cac37789db0d7e04f404b827100b2066411e832103ae0f8c009401b8022178400788a100ba24cc2e484fd0002002c003804504a2002400c806d01a222040798367021e14ac0b88b0113822c9c19884c30ece1c940de824706de1cfc1ff85ed071a2a62007c1950bc2172400884fd0002001c022841300da308c07988931026003c128801901a221ac06a810e801f03cc2c28413044e181411586511bf9002e0088005000621a44c0800b000e01140018981000a21a44218011085e25cc0368c2300ee03cc45388f5061e003c195400b8bc2002c45340118002001c002800300220a7c00d884310d225cc036824f0095006e0008007008a004449e829f09d60014001869f00da006c00e810f003e366409583671c35007e0a08094803b03cc34f8521000a324406e812b1c35006e14f8001000a0eaa008c00312a20004008869f000a216403681cd000a21640958ae08023252c4a384c1003616140088019000e01140a0810f00062f7c00089510cca) (ReplayFast.packedGroup 3 0xa002442a800b002210bc000885f00061a7c6a48663032a02cc431400380120014001884910be004427784c1000a002442a880d00220004003804510c601b420985d104420034128801901a2211c02a810e801b00442098001000a0024406800b0cca001c0228605090e370c0f988470a5214743da87bf0f7a050439789db021e2d4416183e080070014004885f002210bc215800b0002001c02285e102560c3c1d584c1001a211c0a080890032043c1ff838d00da000c1958863109e0a0c00b81ec8007001c0228009000a000400583ab1abe13040068847061e022400c84eb0bc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717823 : (runProg 6 (evenMask 217) (s1717823,get4 s1717823 0) p1717823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h42 h92 h107 h120 h122 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1717823 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z823 1),(R (R Z1658 u92 92) u128 128),Z2762⟩,⟨⟨(R Z269 u5 5),(R Z3974 u114 114),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1019,(R u101 Z1934 101),Z3211⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4055,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1219,(R u124 Z2266 124),Z3501⟩,⟨⟨Z691,(R Z4157 u114 114),Z691,Z691⟩,Z1534,(R Z2486 u128 128),Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3907,(R u1 Z36 1),(R u1 Z36 1)⟩,Z879,(R (R Z1763 u106 106) u114 114),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z327 71),(R Z3993 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1092,(R u101 (R u71 Z2000 71) 101),Z3268⟩,⟨⟨Z531,(R Z4077 u126 126),Z531,Z531⟩,(R u57 Z1250 57),(R u42 Z2341 42),Z3547⟩,⟨(R u7 Z720 7),Z1564,(R Z2563 u58 58),Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3936 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,Z928,Z1853,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z365 71),(R Z4017 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),(R u57 (R u42 Z2067 42) 57),Z3337⟩,⟨⟨Z572,Z4102,Z572,Z572⟩,Z1364,Z2386,Z3591⟩,⟨Z764,Z1590,(R Z2643 u113 113),Z3784⟩⟩,⟨⟨⟨Z163,Z3953,Z163,Z163⟩,Z970,(R u101 Z1896 101),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨Z440,Z4036,Z440,Z440⟩,Z1182,Z2188,Z3390⟩,⟨⟨Z626,Z4123,Z626,Z626⟩,Z1402,Z2438,Z3645⟩,⟨Z791,Z1616,(R u124 (R u120 Z2691 120) 124),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3885,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),(R Z2776 u56 56)⟩,⟨⟨Z287,Z3980,Z287,Z287⟩,Z1023,(R u101 Z1939 101),Z3233⟩,⟨⟨Z499,Z4060,Z499,Z499⟩,(R u120 Z1223 120),(R u37 Z2278 37),Z3509⟩,⟨Z698,(R (R Z1551 u90 90) u126 126),(R u57 Z2497 57),Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,Z884,Z1788,(R u120 Z2886 120)⟩,⟨⟨Z334,(R Z3999 u90 90),Z334,Z334⟩,Z1103,Z2029,Z3318⟩,⟨⟨Z547,Z4082,Z547,Z547⟩,Z1290,(R u42 Z2346 42),Z3566⟩,⟨(R u71 Z733 71),Z1571,Z2594,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3940,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z940,Z1865,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z369 71),(R Z4021 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1146 7),(R u57 Z2080 57),Z3352⟩,⟨⟨Z581,Z4107,Z581,Z581⟩,Z1384,Z2394,Z3611⟩,⟨Z772,Z1595,Z2647,Z3791⟩⟩,⟨⟨⟨Z181,Z3959,Z181,Z181⟩,Z984,Z1905,(R u57 Z3111 57)⟩,⟨⟨(R u42 Z450 42),Z4040,(R u42 Z450 42),(R u42 Z450 42)⟩,Z1193,Z2195,Z3432⟩,⟨⟨Z635,Z4131,Z635,Z635⟩,Z1411,Z2457,Z3654⟩,⟨Z797,(R Z1627 u30 30),(R u37 Z2706 37),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3898,(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,(R u42 Z1723 42),Z2806⟩,⟨⟨Z293,Z3984,Z293,Z293⟩,(R Z1047 u5 5),Z1958,Z3237⟩,⟨⟨Z509,Z4066,Z509,Z509⟩,(R u120 Z1227 120),(R u101 Z2311 101),Z3515⟩,⟨Z702,Z1555,Z2542,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3924 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z914 u90 90) u114 114),Z1819,(R u120 Z2904 120)⟩,⟨⟨(R u7 Z340 7),Z4005,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1120,(R u120 Z2051 120),Z3323⟩,⟨⟨Z553,Z4090,Z553,Z553⟩,(R (R Z1311 u30 30) u58 58),Z2370,Z3572⟩,⟨(R u71 Z742 71),Z1581,Z2615,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3944,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z950,Z1870,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4026 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1163 71),(R u42 Z2128 42),Z3373⟩,⟨⟨(R Z595 u92 92),Z4113,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2408,Z3616⟩,⟨Z778,Z1603,Z2663,Z3810⟩⟩,⟨⟨⟨Z185,Z3963,Z185,Z185⟩,Z994,(R u37 Z1909 37),(R u57 Z3118 57)⟩,⟨⟨(R u42 Z455 42),Z4045,(R u42 Z455 42),(R u42 Z455 42)⟩,(R Z1205 u56 56),(R u42 Z2227 42),Z3439⟩,⟨⟨(R Z651 u69 69),(R (R Z4145 u107 107) u126 126),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1487,Z2462,Z3661⟩,⟨Z801,Z1631,(R u37 Z2719 37),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3903 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z873,(R u42 Z1729 42),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z314 7),Z3988,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1058,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z519,(R Z4071 u107 107),Z519,Z519⟩,(R u57 Z1242 57),(R u42 Z2330 42),Z3530⟩,⟨(R u7 Z710 7),Z1559,Z2554,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3928 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,Z921,Z1842,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u7 Z344 7),(R Z4011 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1126,Z2055,Z3328⟩,⟨⟨Z568,Z4094,Z568,Z568⟩,Z1341,(R (R Z2381 u106 106) u126 126),Z3578⟩,⟨(R u71 Z749 71),Z1585,Z2619,Z3778⟩⟩,⟨⟨⟨Z158,Z3948,Z158,Z158⟩,Z961,(R u101 Z1890 101),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4032 u90 90) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1171 71),(R (R u42 Z2140 42) u58 58),Z3384⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,Z1396,(R Z2430 u107 107),Z3632⟩,⟨Z785,Z1611,(R u124 Z2681 124),Z3824⟩⟩,⟨⟨⟨Z189,Z3968,Z189,Z189⟩,Z999,(R u37 Z1913 37),(R (R Z3180 u30 30) u58 58)⟩,⟨⟨(R u42 Z459 42),Z4051,(R u42 Z459 42),(R u42 Z459 42)⟩,(R u120 Z1212 120),(R u42 Z2234 42),Z3458⟩,⟨⟨Z680,(R Z4151 u126 126),Z680,Z680⟩,(R (R Z1498 u89 89) u125 125),Z2479,Z3668⟩,⟨Z806,(R (R Z1654 u92 92) u128 128),(R u101 Z2742 101),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z825 1),(R u37 (R u1 Z1666 1) 37),Z2770⟩,⟨⟨(R Z270 u5 5),Z3975,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1020 u92 92),(R u101 Z1935 101),Z3221⟩,⟨⟨Z493,(R Z4057 u107 107),Z493,Z493⟩,Z1220,(R u124 Z2268 124),Z3503⟩,⟨⟨Z694,(R Z4160 u126 126),Z694,Z694⟩,Z1540,(R Z2487 u128 128),Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3908,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,Z1765,(R u120 Z2841 120)⟩,⟨⟨(R u71 Z330 71),Z3994,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1097 u30 30),Z2011,Z3274⟩,⟨⟨(R Z541 u107 107),Z4078,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u57 Z1251 57),(R u42 Z2342 42),Z3550⟩,⟨(R u7 Z722 7),Z1565,(R Z2565 u58 58),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3937,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z932,Z1855,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z366 71),(R Z4018 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1137 7),(R u57 (R u42 Z2070 42) 57),Z3339⟩,⟨⟨Z576,Z4103,Z576,Z576⟩,Z1365,Z2388,Z3593⟩,⟨Z768,Z1591,(R (R Z2644 u113 113) u123 123),Z3786⟩⟩,⟨⟨⟨Z164,(R Z3954 u114 114),Z164,Z164⟩,Z971,(R u101 Z1898 101),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z443,Z4037,Z443,Z443⟩,Z1183,Z2191,Z3424⟩,⟨⟨Z628,(R Z4128 u126 126),Z628,Z628⟩,Z1405,Z2439,Z3651⟩,⟨Z794,Z1623,(R u120 Z2692 120),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),(R u120 Z2783 120)⟩,⟨⟨Z288,(R Z3981 u90 90),Z288,Z288⟩,Z1028,(R u101 Z1940 101),Z3234⟩,⟨⟨Z500,(R Z4063 u126 126),Z500,Z500⟩,(R u120 Z1224 120),(R u37 Z2291 37),Z3510⟩,⟨Z699,(R (R Z1552 u90 90) u126 126),(R u57 Z2499 57),Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,Z887,(R Z1813 u107 107),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z336 7),Z4000,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1104,(R Z2034 u56 56),Z3319⟩,⟨⟨Z549,(R Z4087 u107 107),Z549,Z549⟩,Z1291,(R u42 Z2348 42),Z3568⟩,⟨(R u71 Z736 71),Z1572,Z2606,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z945,Z1867,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z370 71),(R Z4022 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1148 7),(R u42 Z2121 42),Z3353⟩,⟨⟨Z587,(R Z4108 u114 114),Z587,Z587⟩,(R (R Z1388 u89 89) u92 92),Z2401,Z3613⟩,⟨Z774,Z1597,Z2650,Z3792⟩⟩,⟨⟨⟨Z182,Z3960,Z182,Z182⟩,Z991,(R u37 Z1906 37),(R u57 Z3112 57)⟩,⟨⟨Z452,(R Z4042 u107 107),Z452,Z452⟩,Z1194,Z2223,Z3433⟩,⟨⟨Z637,(R Z4140 u107 107),Z637,Z637⟩,(R Z1416 u60 60),Z2458,Z3656⟩,⟨Z798,(R Z1628 u30 30),(R u37 Z2708 37),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3899,(R u65 Z25 65),(R u65 Z25 65)⟩,Z866,(R u42 Z1726 42),Z2817⟩,⟨⟨(R Z296 u69 69),Z3985,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1962 7) 37),Z3257⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,(R u120 Z1228 120),(R u101 Z2317 101),Z3519⟩,⟨Z703,Z1556,Z2544,Z3721⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3925,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z915 u90 90) u114 114),Z1822,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4007,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1121,Z2052,Z3324⟩,⟨⟨Z557,(R Z4091 u114 114),Z557,Z557⟩,(R Z1312 u58 58),(R (R Z2376 u106 106) u126 126),Z3574⟩,⟨(R u71 Z745 71),Z1582,Z2616,Z3769⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,Z952,(R u37 Z1874 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z395 1),(R Z4027 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1165 71),(R u42 Z2130 42),Z3375⟩,⟨⟨(R Z596 u92 92),(R Z4116 u107 107),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1392 u92 92) u123 123),Z2411,Z3618⟩,⟨Z779,Z1604,(R u124 (R u120 Z2678 120) 124),Z3816⟩⟩,⟨⟨⟨Z186,Z3964,Z186,Z186⟩,Z995,(R u37 Z1910 37),Z3161⟩,⟨⟨(R u42 Z456 42),(R Z4048 u126 126),(R u42 Z456 42),(R u42 Z456 42)⟩,(R Z1208 u56 56),Z2228,Z3443⟩,⟨⟨Z652,(R Z4146 u107 107),Z652,Z652⟩,(R (R Z1495 u89 89) u125 125),Z2466,Z3663⟩,⟨Z802,(R Z1632 u30 30),Z2722,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3904 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,Z875,(R u42 Z1732 42),(R u120 Z2833 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3989,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z520,Z4072,Z520,Z520⟩,(R u57 Z1244 57),Z2332,Z3531⟩,⟨(R u7 Z713 7),Z1560,Z2557,Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,Z1843,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 Z361 71),Z4012,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1128,(R u120 Z2056 120),Z3331⟩,⟨⟨Z569,(R Z4099 u126 126),Z569,Z569⟩,Z1349,Z2382,Z3579⟩,⟨(R u71 Z751 71),Z1586,Z2620,Z3780⟩⟩,⟨⟨⟨Z160,Z3949,Z160,Z160⟩,Z964,(R u101 Z1891 101),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z418 65),(R Z4033 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1172 71),(R (R u42 Z2141 42) u58 58),Z3385⟩,⟨⟨(R Z620 u5 5),(R Z4120 u114 114),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1397,(R Z2434 u107 107),Z3635⟩,⟨Z787,Z1612,(R u124 Z2682 124),Z3825⟩⟩,⟨⟨⟨Z190,Z3970,Z190,Z190⟩,Z1000,(R u37 Z1915 37),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨(R u42 Z460 42),Z4052,(R u42 Z460 42),(R u42 Z460 42)⟩,Z1213,(R u42 Z2236 42),Z3469⟩,⟨⟨Z682,Z4152,Z682,Z682⟩,(R (R Z1499 u89 89) u125 125),(R Z2482 u128 128),Z3670⟩,⟨(R u1 Z814 1),(R (R Z1655 u92 92) u128 128),(R (R Z2748 u113 113) u125 125),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z830 1),(R u37 (R u1 Z1672 1) 37),Z2771⟩,⟨⟨Z284,(R Z3978 u126 126),Z284,Z284⟩,(R Z1021 u92 92),(R u101 Z1937 101),Z3231⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,(R u120 Z1221 120),(R u124 Z2269 124),Z3505⟩,⟨⟨Z695,Z4161,Z695,Z695⟩,(R (R Z1548 u90 90) u126 126),(R u57 Z2490 57),Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3909,(R u1 Z38 1),(R u1 Z38 1)⟩,Z881,Z1773,Z2850⟩,⟨⟨(R u71 Z331 71),(R Z3997 u126 126),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1098 u30 30),Z2022,Z3280⟩,⟨⟨(R Z545 u107 107),Z4079,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u57 Z1253 57),Z2343,Z3563⟩,⟨(R u7 Z723 7),Z1566,(R Z2566 u58 58),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3938,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z935,Z1862,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z367 71),(R Z4019 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1139 7),(R u57 (R u42 Z2074 42) 57),Z3341⟩,⟨⟨Z577,Z4104,Z577,Z577⟩,Z1366,Z2389,Z3596⟩,⟨Z770,Z1592,(R Z2645 u123 123),Z3787⟩⟩,⟨⟨⟨Z178,Z3955,Z178,Z178⟩,Z972,(R u101 Z1901 101),(R u57 Z3106 57)⟩,⟨⟨(R u42 Z444 42),Z4038,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1184,Z2193,Z3425⟩,⟨⟨Z631,(R Z4129 u126 126),Z631,Z631⟩,Z1406,Z2442,Z3652⟩,⟨Z795,Z1624,(R u124 Z2693 124),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),(R u120 Z2795 120)⟩,⟨⟨Z289,Z3982,Z289,Z289⟩,Z1032,(R u101 Z1941 101),Z3235⟩,⟨⟨Z503,Z4064,Z503,Z503⟩,Z1225,Z2299,Z3512⟩,⟨Z700,Z1553,(R u57 Z2503 57),Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3918,(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,(R Z1817 u107 107),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z337 7),Z4001,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1107,(R Z2035 u56 56),Z3321⟩,⟨⟨Z551,(R Z4088 u107 107),Z551,Z551⟩,Z1302,Z2353,Z3569⟩,⟨(R u71 Z739 71),Z1579,Z2607,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3942 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z947,Z1868,(R u57 Z2926 57)⟩,⟨⟨Z386,(R Z4023 u90 90),Z386,Z386⟩,(R u7 Z1149 7),(R u42 Z2124 42),Z3357⟩,⟨⟨Z590,Z4109,Z590,Z590⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2404,Z3614⟩,⟨Z775,Z1598,Z2651,Z3801⟩⟩,⟨⟨⟨Z183,Z3961,Z183,Z183⟩,Z992,(R u37 Z1907 37),(R u57 Z3116 57)⟩,⟨⟨(R u42 Z453 42),Z4043,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1196,(R u42 Z2224 42),Z3434⟩,⟨⟨Z644,(R (R Z4141 u107 107) u114 114),Z644,Z644⟩,(R Z1469 u30 30),Z2460,Z3658⟩,⟨Z799,(R Z1629 u30 30),(R u37 Z2710 37),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,Z868,(R u42 Z1727 42),Z2824⟩,⟨⟨(R Z298 u69 69),Z3986,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z514,Z4068,Z514,Z514⟩,Z1229,(R (R Z2325 u105 105) u125 125),Z3521⟩,⟨Z704,Z1557,Z2548,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,Z1830,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z4009 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1123,(R u120 Z2053 120),Z3325⟩,⟨⟨Z558,(R Z4092 u114 114),Z558,Z558⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2378 u106 106) u126 126),Z3575⟩,⟨(R u71 Z746 71),Z1583,Z2617,Z3775⟩⟩,⟨⟨⟨Z155,Z3946,Z155,Z155⟩,Z954,(R u37 (R Z1888 u5 5) 37),(R u57 Z3010 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4028 u90 90) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1167 71),(R u42 Z2135 42),Z3380⟩,⟨⟨(R Z597 u92 92),(R Z4117 u107 107),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1393 u89 89) u123 123),Z2418,Z3619⟩,⟨Z780,Z1605,(R u120 Z2679 120),Z3820⟩⟩,⟨⟨⟨Z187,Z3965,Z187,Z187⟩,Z996,(R u37 Z1911 37),Z3172⟩,⟨⟨Z457,Z4049,Z457,Z457⟩,Z1209,Z2230,Z3452⟩,⟨⟨(R Z675 u30 30),(R Z4147 u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1496 u89 89) u125 125),Z2468,Z3665⟩,⟨Z803,Z1634,(R u101 Z2729 101),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z877,Z1735,(R u120 Z2834 120)⟩,⟨⟨(R u71 Z320 71),(R Z3991 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1997 71) 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z522,(R Z4073 u114 114),Z522,Z522⟩,(R u57 Z1245 57),(R u42 Z2335 42),Z3534⟩,⟨(R u7 Z714 7),Z1562,Z2560,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,Z1844,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z4015 u126 126),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1129,(R u120 Z2057 120),Z3333⟩,⟨⟨Z570,(R Z4100 u126 126),Z570,Z570⟩,Z1362,Z2383,Z3583⟩,⟨Z758,Z1588,(R (R Z2641 u113 113) u123 123),Z3782⟩⟩,⟨⟨⟨Z161,Z3950,Z161,Z161⟩,Z966,(R u101 Z1892 101),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z424 65),Z4034,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1174 71),(R (R u42 Z2142 42) u58 58),Z3386⟩,⟨⟨(R Z621 u5 5),(R Z4121 u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1399,Z2435,Z3642⟩,⟨Z788,Z1614,Z2683,Z3830⟩⟩,⟨⟨⟨Z191,(R Z3972 u107 107),Z191,Z191⟩,(R Z1017 u92 92),(R u101 Z1932 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z467,Z4053,Z467,Z467⟩,(R u120 Z1215 120),(R u42 Z2238 42),Z3483⟩,⟨⟨Z685,(R Z4153 u114 114),Z685,Z685⟩,Z1528,(R Z2484 u128 128),Z3689⟩,⟨(R u1 Z817 1),(R Z1656 u128 128),Z2753,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,Z833,(R u37 (R u1 Z1677 1) 37),Z2773⟩,⟨⟨Z285,Z3979,Z285,Z285⟩,(R Z1022 u92 92),(R u101 Z1938 101),Z3232⟩,⟨⟨Z497,(R Z4059 u114 114),Z497,Z497⟩,Z1222,(R (R Z2271 u106 106) u107 107),Z3508⟩,⟨⟨Z696,(R Z4167 u126 126),Z696,Z696⟩,(R (R Z1549 u90 90) u126 126),(R u57 Z2493 57),Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3910,(R u1 Z39 1),(R u1 Z39 1)⟩,Z882,Z1787,Z2858⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3998,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1102 u30 30),Z2026,Z3317⟩,⟨⟨Z546,Z4080,Z546,Z546⟩,(R u57 Z1254 57),Z2345,Z3564⟩,⟨(R u7 Z725 7),Z1569,(R Z2567 u58 58),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3939,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z938,Z1863,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z368 71),(R Z4020 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1143 7),(R u57 Z2076 57),Z3351⟩,⟨⟨Z579,(R Z4106 u107 107),Z579,Z579⟩,Z1367,Z2392,Z3610⟩,⟨Z771,Z1594,(R (R Z2646 u113 113) u123 123),Z3789⟩⟩,⟨⟨⟨Z179,(R Z3958 u126 126),Z179,Z179⟩,Z973,(R u101 (R Z1904 u69 69) 101),(R u57 Z3110 57)⟩,⟨⟨Z446,Z4039,Z446,Z446⟩,Z1187,Z2194,Z3427⟩,⟨⟨Z632,Z4130,Z632,Z632⟩,Z1408,Z2456,Z3653⟩,⟨Z796,Z1626,(R u37 Z2703 37),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3896,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z859 u89 89) u113 113),Z1712,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z290,Z3983,Z290,Z290⟩,(R Z1044 u5 5),Z1957,Z3236⟩,⟨⟨Z506,Z4065,Z506,Z506⟩,(R u120 Z1226 120),(R u101 Z2304 101),Z3514⟩,⟨Z701,Z1554,Z2511,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3923 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,Z902,Z1818,(R u120 Z2892 120)⟩,⟨⟨(R u7 Z339 7),Z4002,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,(R u120 Z2049 120),Z3322⟩,⟨⟨Z552,Z4089,Z552,Z552⟩,(R (R Z1310 u30 30) u58 58),Z2359,Z3570⟩,⟨(R u71 Z740 71),Z1580,Z2613,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3943,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z948,Z1869,(R u57 Z2927 57)⟩,⟨⟨Z387,(R Z4024 u90 90),Z387,Z387⟩,(R u71 Z1161 71),(R u42 Z2126 42),Z3372⟩,⟨⟨(R Z593 u92 92),(R Z4112 u126 126),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2406,Z3615⟩,⟨Z777,Z1600,Z2657,Z3808⟩⟩,⟨⟨⟨Z184,(R Z3962 u90 90),Z184,Z184⟩,Z993,(R u37 Z1908 37),(R u57 Z3117 57)⟩,⟨⟨Z454,(R Z4044 u114 114),Z454,Z454⟩,Z1199,(R u42 Z2225 42),Z3437⟩,⟨⟨(R Z647 u69 69),(R Z4142 u107 107),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1470 u30 30),Z2461,Z3660⟩,⟨Z800,(R Z1630 u30 30),(R u37 Z2712 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,Z869,Z1728,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z304 7),Z3987,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1054,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z515,Z4069,Z515,Z515⟩,(R u57 Z1239 57),Z2329,Z3525⟩,⟨(R u7 Z707 7),Z1558,Z2553,Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3927 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,Z919,Z1839,(R u120 Z2908 120)⟩,⟨⟨(R u7 Z343 7),Z4010,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1125,(R u120 Z2054 120),Z3327⟩,⟨⟨Z567,Z4093,Z567,Z567⟩,(R (R Z1314 u30 30) u58 58),(R (R Z2380 u106 106) u126 126),Z3577⟩,⟨(R u71 Z748 71),Z1584,Z2618,Z3776⟩⟩,⟨⟨⟨Z157,Z3947,Z157,Z157⟩,Z958,(R u101 Z1889 101),(R u57 Z3011 57)⟩,⟨⟨(R u1 Z404 1),(R Z4029 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u71 Z1169 71),(R (R u42 Z2138 42) u58 58),Z3382⟩,⟨⟨(R Z598 u92 92),Z4118,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1395,Z2424,Z3620⟩,⟨Z782,Z1606,(R u120 Z2680 120),Z3823⟩⟩,⟨⟨⟨Z188,Z3967,Z188,Z188⟩,Z997,(R u37 Z1912 37),(R Z3179 u58 58)⟩,⟨⟨(R u42 Z458 42),Z4050,(R u42 Z458 42),(R u42 Z458 42)⟩,Z1210,Z2232,Z3454⟩,⟨⟨(R Z678 u30 30),Z4148,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1497 u125 125),Z2472,Z3666⟩,⟨Z804,(R Z1653 u92 92),(R u101 Z2736 101),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,Z878,(R (R Z1762 u106 106) u114 114),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z321 71),Z3992,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1076,(R u101 (R u71 Z1999 71) 101),Z3267⟩,⟨⟨Z525,Z4074,Z525,Z525⟩,(R u57 Z1248 57),(R u42 Z2340 42),Z3546⟩,⟨(R u7 Z719 7),Z1563,(R Z2562 u58 58),Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3935 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,Z1849,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z364 71),Z4016,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1132 7),Z2059,Z3335⟩,⟨⟨Z571,Z4101,Z571,Z571⟩,Z1363,Z2385,Z3589⟩,⟨Z761,Z1589,(R (R Z2642 u113 113) u123 123),Z3783⟩⟩,⟨⟨⟨Z162,(R Z3952 u107 107),Z162,Z162⟩,Z969,(R u101 Z1895 101),(R u57 Z3015 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4035,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1175 71),(R (R u42 Z2143 42) u58 58),Z3388⟩,⟨⟨(R Z625 u5 5),Z4122,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1400,Z2437,Z3644⟩,⟨Z790,Z1615,(R u124 (R u120 Z2690 120) 124),Z3833⟩⟩,⟨⟨⟨Z247,Z3973,Z247,Z247⟩,(R Z1018 u92 92),(R u101 Z1933 101),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z477,Z4054,Z477,Z477⟩,(R u120 Z1217 120),Z2241,Z3488⟩,⟨⟨Z688,(R (R Z4156 u114 114) u126 126),Z688,Z688⟩,Z1529,(R Z2485 u128 128),Z3694⟩,⟨(R u1 Z819 1),(R (R Z1657 u92 92) u128 128),Z2758,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717823 ok1717823)
