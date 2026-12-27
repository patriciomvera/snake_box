import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201071640) (lf 57349) (lf 57349)) (lf 127004935774371) (lf 876623) (lf 129757943038128)) (node (node (lf 1187857) (lf 116560312827956) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 103367511432038939215151126) (lf 3449251)) (node (node (lf 10330573015638421438472) (lf 17047347326) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 104465886920854) (lf 105181121531399715726983244) (lf 3473719)) (node (lf 14966579351) (lf 69823216705591) (lf 7047258153) (lf 3178861))) (node (node (node (lf 188423) (lf 102265050841116) (lf 188423) (lf 188423)) (lf 10920940892388331913224) (lf 15906480269) (lf 206716105719896)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 26941055115281) (lf 6510288983) (lf 3326223)) (node (node (lf 32437673615379) (lf 126459138850916) (lf 32437673615379) (lf 32437673615379)) (lf 94905178124558541550600218) (lf 8265145767599913156766) (lf 3211591)) (node (lf 123705863938201) (lf 565315) (lf 7449960491) (lf 3424633))) (node (node (node (lf 79790579942186610048679940) (lf 102265856147496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10994520702001000833058) (lf 123709085524113) (lf 16980476092)) (node (node (lf 99516339658901) (lf 1695808) (lf 99516339658901) (lf 99516339658901)) (lf 3691405347) (lf 119311441764505) (lf 3440925)) (node (lf 85837127537679366701088780) (lf 35738221977645) (lf 1925351) (lf 3195219)) (node (lf 55528894275619) (lf 1630279) (lf 15906726061) (lf 10470088732))) (node (node (node (lf 112711552966797) (lf 11543248940) (lf 112711552966797) (lf 112711552966797)) (lf 90671650296583557193433100) (lf 12544200349672429731860) (lf 1024097)) (node (node (lf 84023517438318590189256710) (lf 117661166649416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167217803412) (lf 6376087579) (lf 3162411)) (node (lf 1302559) (lf 103915996946589) (lf 57731273252903) (lf 3318163)) (node (lf 125906229469349) (lf 99135754527527676485877768) (lf 17114718439) (lf 14362402902)))) (node (node (node (node (lf 9518817198302440767492) (lf 13892780056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 1794253) (lf 1007699)) (node (node (lf 5435957257) (lf 126455917625396) (lf 5435957257) (lf 5435957257)) (lf 11879702695) (lf 122610110881943) (lf 3522821)) (node (node (lf 101715631349911) (lf 126458065109076) (lf 101715631349911) (lf 101715631349911)) (lf 101716973658265) (lf 105784551419033653416149022) (lf 3391803)) (node (lf 35736342749213) (lf 140200551866551) (lf 15638257865) (lf 3244399))) (node (node (node (lf 1237127) (lf 10469629980) (lf 1237127) (lf 1237127)) (lf 128105521160359) (lf 778319) (lf 8255135803)) (node (node (lf 29139004465171) (lf 109963645616186) (lf 29139004465171) (lf 29139004465171)) (lf 11879702701) (lf 5973401625) (lf 3211543)) (node (node (lf 102815008792731) (lf 139653412798566) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637210) (lf 106389051217826615441096736) (lf 3408201)) (node (lf 1008894837821505680) (lf 55530505183301) (lf 16040943787) (lf 3539321))) (node (node (node (lf 110511187435657) (lf 11274936360) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 5839167571) (lf 8523833407)) (node (node (lf 98966516727957) (lf 15301640256) (lf 98966516727957) (lf 98966516727957)) (lf 11363464594523139899412) (lf 123709622493385) (lf 3490079)) (node (lf 88521223397525) (lf 68723839311917) (lf 1876069) (lf 3473749)) (node (lf 55528088969221) (lf 98531217821735768159698950) (lf 15906676909) (lf 11543830572))) (node (node (node (lf 385041) (lf 117659287601196) (lf 385041) (lf 385041)) (lf 90673421238059478307602444) (lf 14497259716) (lf 1729451534465105984)) (node (node (lf 118209782210711) (lf 138551887888456) (lf 118209782210711) (lf 118209782210711)) (lf 34638307581975) (lf 53332555817045) (lf 3391789)) (node (lf 4228112407) (lf 851282596235411612) (lf 108203214782563847118569510) (lf 3514795)) (node (lf 1368103) (lf 128106595147913) (lf 9372022478413690945710) (lf 15301927012)))) (node (node (node (node (lf 1409359877) (lf 125354526933016) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 1679437) (lf 1040503)) (node (node (lf 10805715081) (lf 12214337590) (lf 10805715081) (lf 10805715081)) (lf 12819226795) (lf 122060287959190) (lf 3211529)) (node (node (lf 7969822190145161576596) (lf 125358687682646) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 140202833862875) (lf 3440961)) (node (lf 53328528777241) (lf 140200551833759) (lf 15638241449) (lf 3482023))) (node (node (node (lf 13745036271621) (lf 123155772080156) (lf 13745036271621) (lf 13745036271621)) (lf 8560081976655523119240) (lf 1827023) (lf 8389500989)) (node (node (lf 29139004497941) (lf 123157785346106) (lf 29139004497941) (lf 29139004497941)) (lf 11879686289) (lf 5973385289) (lf 3408153)) (node (lf 102265185861787) (lf 35738222026805) (lf 123709958062288) (lf 3195211)) (node (lf 11476967587) (lf 55531042021381) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 123156577386536) (lf 900812294115631238) (lf 900812294115631238)) (lf 1053937981860438178) (lf 5839151123) (lf 17114710206)) (node (node (lf 30238247673875) (lf 14227767363) (lf 30238247673875) (lf 30238247673875)) (lf 11363464594523139899412) (lf 1008925627905638600) (lf 3211559)) (node (lf 103914386186389) (lf 68723570810909) (lf 1603338648727093284) (lf 3408215)) (node (lf 88255274378863047984037892) (lf 1035945575865442438) (lf 139104127590573) (lf 12483354682))) (node (node (node (lf 9961593105864873607174) (lf 138550008840236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486540) (lf 14295793812) (lf 3219847)) (node (node (lf 1253401) (lf 14362001487) (lf 1253401) (lf 1253401)) (lf 11437512784544503578646) (lf 53332555767885) (lf 3375413)) (node (lf 10805829787) (lf 1564735) (lf 1071984270166769830) (lf 3457381)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 16040927441) (lf 17046683655)))) (node (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 7315628109) (lf 7986798679)) (node (node (lf 14027071633) (lf 116560447045686) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 48934106603593) (lf 3211535)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 67623924883483) (lf 140202833862815) (lf 3195205)) (node (lf 53330676293657) (lf 4362592305) (lf 1925227) (lf 3539315))) (node (node (node (lf 40133852209157) (lf 139648446742556) (lf 40133852209157) (lf 40133852209157)) (lf 1400875) (lf 14027432137) (lf 2072812)) (node (node (lf 46732801155093) (lf 139650460008506) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 6510288921) (lf 3195163)) (node (lf 51129505521685) (lf 33539064504365) (lf 1013431976446263456) (lf 3342667)) (node (lf 1400995) (lf 125907840344261) (lf 13429720636300764741676) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 139649252048936) (lf 42334217805837) (lf 42334217805837)) (lf 26941055082509) (lf 46734814781461) (lf 1040509)) (node (node (lf 47832447000599) (lf 17046683715) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 1794139) (lf 3408169)) (node (lf 846764701413228692) (lf 139100906021045) (lf 15369543845) (lf 3178845)) (node (lf 99517413499043) (lf 48933166948361) (lf 13503584176538449985582) (lf 1695879))) (node (node (node (lf 1302663) (lf 12080119860) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 48934106488855) (lf 3285391)) (node (node (lf 48929945346057) (lf 15302516836) (lf 48929945346057) (lf 48929945346057)) (lf 855785096552431766) (lf 68725718556749) (lf 3506485)) (node (lf 10671579287) (lf 35738356211759) (lf 57731273498665) (lf 3408231)) (node (lf 88858040197222780681601030) (lf 647245) (lf 130857723297968) (lf 94568200896536))))) (node (node (node (node (node (lf 155653) (lf 10201096216) (lf 155653) (lf 155653)) (lf 100617059377319) (lf 876635) (lf 1007735)) (node (node (lf 1140957193) (lf 117659824472116) (lf 1140957193) (lf 1140957193)) (lf 7449468967) (lf 103367511405016791359471638) (lf 3457285)) (node (node (lf 88520954929301) (lf 117661971955796) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974313) (lf 105181121531399715726917660) (lf 3506487)) (node (lf 14966841503) (lf 96114251522628260181950494) (lf 57731139051561) (lf 3309933))) (node (node (node (lf 319495) (lf 10469507100) (lf 319495) (lf 319495)) (lf 101716705222823) (lf 1062963875027648652) (lf 8389615675)) (node (node (lf 15944596496403) (lf 138550679928886) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605713) (lf 53332287348761) (lf 3490067)) (node (node (lf 10404224882845128286226) (lf 138553766936676) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178115550791936065562) (lf 9371950412022486253726) (lf 3227975)) (node (lf 123705863938193) (lf 581699) (lf 16040960235) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 11274813480) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736874783114616866) (lf 14027399313) (lf 2089087)) (node (node (lf 117108525703317) (lf 14227767360) (lf 117108525703317) (lf 117108525703317)) (lf 3691405331) (lf 123709622509769) (lf 3473693)) (node (lf 85837127663781805736280084) (lf 35738221977629) (lf 1892515) (lf 3375445)) (node (lf 29140078370853) (lf 56630687899719) (lf 139104127639725) (lf 11274616839))) (node (node (node (lf 112160656195725) (lf 109962706092076) (lf 112160656195725) (lf 112160656195725)) (lf 90673421238059478307651620) (lf 12544182333624451366932) (lf 1024065)) (node (node (lf 100615985504407) (lf 123158724870216) (lf 100615985504407) (lf 100615985504407)) (lf 103366241058964) (lf 6107586587) (lf 3195179)) (node (lf 4228128799) (lf 139100905971885) (lf 13208400242012188368966) (lf 3342687)) (node (lf 125906229502117) (lf 99135754527527676485861384) (lf 16040911023) (lf 15033171975)))) (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 1925325) (lf 1007667)) (node (node (lf 9731940489) (lf 138550545711156) (lf 9731940489) (lf 9731940489)) (lf 12819243183) (lf 119311441649815) (lf 3547567)) (node (node (lf 101715631349909) (lf 138552693194836) (lf 101715631349909) (lf 101715631349909)) (lf 101717040857240) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 35736342749209) (lf 140200551866543) (lf 15638257833) (lf 3285391))) (node (node (node (lf 1368199) (lf 13892812828) (lf 1368199) (lf 1368199)) (lf 97318121808009) (lf 909391) (lf 2072701)) (node (node (lf 46731190509587) (lf 13893058618) (lf 46731190509587) (lf 46731190509587)) (lf 11879702697) (lf 53332287332425) (lf 3227927)) (node (node (lf 120407194837147) (lf 139654889193596) (lf 120407194837147) (lf 120407194837147)) (lf 103366643761306) (lf 123710025179345) (lf 3457353)) (node (lf 2617548835) (lf 55531042054213) (lf 1941613) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 13892911144) (lf 110512261177481) (lf 110512261177481)) (lf 102815948431523) (lf 6107603027) (lf 115457101795695841518534718)) (node (node (lf 116560313417877) (lf 15435874368) (lf 116560313417877) (lf 116560313417877)) (lf 1387141674136125476) (lf 123709622493337) (lf 3359011)) (node (lf 88521223397517) (lf 68723839311901) (lf 1603340847951945796) (lf 3490133)) (node (lf 55528894341157) (lf 127008023060679) (lf 16980484301) (lf 12080701492))) (node (node (node (lf 647185) (lf 123156845821996) (lf 647185) (lf 647185)) (lf 6936768500368374268044) (lf 118761551593620) (lf 3162371)) (node (node (lf 819742003801809030) (lf 139651399532616) (lf 819742003801809030) (lf 819742003801809030)) (lf 65424633159703) (lf 53332555816989) (lf 3440941)) (node (lf 6375596055) (lf 1135011022429913260) (lf 13208400242012120989734) (lf 3375461)) (node (lf 30239321546787) (lf 119311039013061) (lf 16040960233) (lf 15436144742)))) (node (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 6241755205) (lf 974951)) (node (node (lf 11879456905) (lf 109963377180726) (lf 11879456905) (lf 11879456905)) (lf 16040452267) (lf 118761685827734) (lf 3227913)) (node (node (lf 7969822186296669536392) (lf 126458199326806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638576115739) (lf 123710025195679) (lf 3522881)) (node (lf 35736342732817) (lf 860289795624386718) (lf 128108474212521) (lf 3359091))) (node (node (node (lf 22541129293829) (lf 125354795368476) (lf 22541129293829) (lf 22541129293829)) (lf 8560118005452542083208) (lf 1958095) (lf 8389369917)) (node (node (lf 46731190542357) (lf 125356808634426) (lf 46731190542357) (lf 46731190542357)) (lf 11879653521) (lf 48933972287513) (lf 3424537)) (node (lf 119859250970779) (lf 35738222026797) (lf 1013431976446263456) (lf 3244363)) (node (lf 1351843) (lf 97926090784102505085681668) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 900812294652502150) (lf 125355600674856) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 102157552558725185994768402) (lf 17114579134)) (node (node (lf 47830433718291) (lf 15033172035) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136010772) (lf 1008925627905638552) (lf 3260711)) (node (lf 88521223348365) (lf 68723570745373) (lf 1603340847750348836) (lf 3473751)) (node (lf 95119098552483) (lf 1646665) (lf 139104127393965) (lf 524295))) (node (node (node (lf 1187975) (lf 139649520484396) (lf 1187975) (lf 1187975)) (lf 8707709974640019669132) (lf 118761551593620) (lf 3227907)) (node (node (lf 18143619768341) (lf 15033172047) (lf 18143619768341) (lf 18143619768341)) (lf 11437512780695877238806) (lf 68725987057749) (lf 3391797)) (node (lf 10805829783) (lf 35738356244535) (lf 1908841) (lf 3506533)) (node (lf 56628540153895) (lf 8560262138234951729288) (lf 15906709681) (lf 17046757502)))) (node (node (node (node (lf 4630814725) (lf 94568469331996) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929636) (lf 15906513101) (lf 7986798647)) (node (node (lf 14027202705) (lf 117659958689846) (lf 14027202705) (lf 14027202705)) (lf 1450033) (lf 5973401685) (lf 3244303)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 94902964506261946789871642) (lf 140202699612375) (lf 3227973)) (node (lf 88521357631641) (lf 4362592289) (lf 7449976939) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 94569274638376) (lf 22541666230281) (lf 22541666230281)) (lf 32438747504683) (lf 15101206733) (lf 16980476092)) (node (node (lf 46731190509573) (lf 548928) (lf 46731190509573) (lf 46731190509573)) (lf 3557187619) (lf 5973286937) (lf 3244315)) (node (lf 51129237020685) (lf 33539064504349) (lf 123709555343520) (lf 3178833)) (node (lf 1351717) (lf 125908377215173) (lf 13429788191944845393964) (lf 3178881))) (node (node (node (lf 9887797112474236461060) (lf 98967589650476) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 59926672416805) (lf 48933972254741) (lf 8523849793)) (node (node (lf 47832446984211) (lf 13422420040) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 6376104027) (lf 3424553)) (node (lf 846764701413228684) (lf 103916399599773) (lf 130307497435301) (lf 3277149)) (node (lf 125906229436579) (lf 57729259970569) (lf 16040943847) (lf 14227767303))) (node (node (node (lf 1433735) (lf 109963242962996) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 52232641470487) (lf 3326211)) (node (node (lf 10330573015638421454868) (lf 16912449615) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 104465954168998) (lf 51132995575837) (lf 3522869)) (node (lf 12819095707) (lf 35738356211743) (lf 7047274569) (lf 3457383)) (node (lf 88859811084653856798556166) (lf 745549) (lf 1071986469257216176) (lf 98966247473176))))) (node (node (node (node (node (lf 286725) (lf 109961363914776) (lf 286725) (lf 286725)) (lf 127005875314855) (lf 12175328519692063703106) (lf 974931)) (node (node (lf 2214731785) (lf 123157382692916) (lf 2214731785) (lf 2214731785)) (lf 7449600047) (lf 103367511432038939215052822) (lf 3482023)) (node (node (lf 84122774184073) (lf 123159530176596) (lf 84122774184073) (lf 84122774184073)) (lf 101717107974297) (lf 1826911) (lf 3522871)) (node (lf 1318945) (lf 105015911309487) (lf 7047028777) (lf 3162479))) (node (node (node (lf 581639) (lf 10469531676) (lf 581639) (lf 581639)) (lf 97318121824393) (lf 663631) (lf 8523833403)) (node (node (lf 29138736029715) (lf 139650191573046) (lf 29138736029715) (lf 29138736029715)) (lf 35737416572945) (lf 5973401673) (lf 3277077)) (node (node (lf 10404368998033204142098) (lf 139653278580836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559963) (lf 1843297) (lf 3342663)) (node (lf 123705863905425) (lf 680003) (lf 1941739) (lf 3473785))) (node (node (node (lf 79791760605864921497911300) (lf 11274838056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318601250) (lf 15101206673) (lf 8523833455)) (node (node (lf 117110136316053) (lf 14362001472) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 123709622509721) (lf 3522845)) (node (lf 85837127663781805736280076) (lf 68723839311925) (lf 1925283) (lf 3391829)) (node (lf 55528357437477) (lf 98530627489893313900199942) (lf 16980484325) (lf 11275395112))) (node (node (node (lf 112161729937549) (lf 13892943916) (lf 112161729937549) (lf 112161729937549)) (lf 90673421238059478307651596) (lf 12544200348022960848916) (lf 8389402689)) (node (node (lf 118208171548823) (lf 125357748158536) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 14967070875) (lf 3260715)) (node (lf 2080595991) (lf 139100905971869) (lf 13208400242012188368934) (lf 3440993)) (node (lf 1026915284316102818) (lf 114912455614661) (lf 17114718383) (lf 15033491552)))) (node (node (node (node (lf 1327238) (lf 117657945423896) (lf 1327238) (lf 1327238)) (lf 8486285992611741450374) (lf 1925339) (lf 679987)) (node (node (lf 10805715085) (lf 139650057355316) (lf 10805715085) (lf 10805715085)) (lf 16040468655) (lf 122060287959238) (lf 3383707)) (node (node (lf 6789122479188201341064) (lf 139652204838996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717040758936) (lf 105785658223678075989245982) (lf 3375425)) (node (lf 18143888220177) (lf 140200551866527) (lf 128108608430249) (lf 3309935))) (node (node (node (lf 1630343) (lf 116558702215196) (lf 1630343) (lf 1630343)) (lf 6789194545579406164104) (lf 1712335) (lf 68727732019293)) (node (node (lf 46732801122323) (lf 116560715481146) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 6510288981) (lf 3277079)) (node (lf 120409073885339) (lf 104466155389082) (lf 123710025179297) (lf 3490121)) (node (lf 10699336765825203077155) (lf 55530236715013) (lf 68726792478821) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 116559507521576) (lf 110512261243017) (lf 110512261243017)) (lf 129204227498147) (lf 5704933395) (lf 140203773386943)) (node (node (lf 1237015) (lf 16912449600) (lf 1237015) (lf 1237015)) (lf 1387141674136125460) (lf 119311307448473) (lf 3457315)) (node (lf 103914654638235) (lf 33538661785629) (lf 1603340847951945764) (lf 3539285)) (node (lf 55528357404677) (lf 963883583378350214) (lf 16980484269) (lf 12214255623))) (node (node (node (lf 647199) (lf 125355869110316) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 14497259668) (lf 3187075)) (node (node (lf 963857191877664902) (lf 14227767375) (lf 963857191877664902) (lf 963857191877664902)) (lf 11437260579116744491030) (lf 68725718605909) (lf 3457325)) (node (lf 6375858207) (lf 1135011022429847708) (lf 16040911047) (lf 3391845)) (node (lf 56627600613411) (lf 8560262142083443769540) (lf 16040960209) (lf 16912449543)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 7315497029) (lf 974935)) (node (node (lf 14026940553) (lf 12214460470) (lf 14026940553) (lf 14026940553)) (lf 12819226791) (lf 122060220711062) (lf 3178765)) (node (node (lf 7969822190145161576584) (lf 138552827412566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638576050203) (lf 140202833862871) (lf 3547567)) (node (lf 53328528777233) (lf 1144019321196232862) (lf 15638012073) (lf 3391859))) (node (node (node (lf 40133315338245) (lf 126454307012636) (lf 40133315338245) (lf 40133315338245)) (lf 8560118009301034123400) (lf 1712209) (lf 68726792364093)) (node (node (lf 29138736029701) (lf 126456320278586) (lf 29138736029701) (lf 29138736029701)) (lf 797232803100295312) (lf 5973385241) (lf 3490073)) (node (lf 1286173) (lf 35738222026781) (lf 123709958062240) (lf 3260747)) (node (lf 11476983971) (lf 97926681079912863791333380) (lf 59930162339885) (lf 3473789))) (node (node (node (lf 24740957921293) (lf 126455112319016) (lf 24740957921293) (lf 24740957921293)) (lf 26941055131685) (lf 1744981) (lf 140203706269886)) (node (node (lf 30238650343447) (lf 15301640259) (lf 30238650343447) (lf 30238650343447)) (lf 103916265447589) (lf 977398781112287384) (lf 3309863)) (node (lf 103914654638229) (lf 103916399665325) (lf 13134568226422339960868) (lf 3490135)) (node (lf 99517145063587) (lf 48933166964805) (lf 9298226494919463764140) (lf 1105984))) (node (node (node (lf 1302673) (lf 100067638165556) (lf 1302673) (lf 1302673)) (lf 8707709976289488437388) (lf 1761367) (lf 3252619)) (node (node (lf 48929945346069) (lf 15034081376) (lf 48929945346069) (lf 48929945346069)) (lf 11437512784544503480342) (lf 53332555767837) (lf 3424565)) (node (lf 12819112095) (lf 35738356244527) (lf 7047274597) (lf 3539301)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 15906513073) (lf 85772107743256)))) (node (node (node (node (lf 78582687194285503361908741) (lf 98966515908636) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940888539839889416) (lf 15906480325) (lf 7986667575)) (node (node (lf 7674638256168252833928) (lf 123157516910646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 48934106603545) (lf 3260687)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665770) (lf 140202699612319) (lf 3342661)) (node (lf 123705863954589) (lf 4362575905) (lf 7315742763) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 98967321215016) (lf 40133852274697) (lf 40133852274697)) (lf 32438613270563) (lf 14027432081) (lf 2072764)) (node (node (lf 46732801187861) (lf 13422362688) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 123709622509781) (lf 3277083)) (node (lf 51131384569877) (lf 68723570860085) (lf 1892581) (lf 3211601)) (node (lf 55528088969251) (lf 125358017413317) (lf 15906726117) (lf 10200743943))) (node (node (node (lf 95118293082253) (lf 100067101294636) (lf 95118293082253) (lf 95118293082253)) (lf 59927477723173) (lf 51132995510293) (lf 1040481)) (node (node (lf 47832447049751) (lf 13893173320) (lf 47832447049751) (lf 47832447049751)) (lf 103366442524836) (lf 6241869851) (lf 3457321)) (node (lf 846763051944411276) (lf 139100906021037) (lf 1892455) (lf 3211615)) (node (lf 99517413531813) (lf 99135754527527676485877828) (lf 17114718443) (lf 14228185172))) (node (node (node (lf 1433759) (lf 12080242740) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 52232641372183) (lf 3350935)) (node (node (lf 10330573011789929414664) (lf 16913129596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 104465954168982) (lf 68725718556701) (lf 3359031)) (node (lf 14966579355) (lf 34638576148527) (lf 7047274537) (lf 3506535)) (node (lf 96218610196643) (lf 876621) (lf 130857723101360) (lf 100065759117336))))) (node (node (node (node (node (lf 548869) (lf 10201194520) (lf 548869) (lf 548869)) (lf 100617059360931) (lf 1695949) (lf 974899)) (node (node (lf 3288473609) (lf 125356405981236) (lf 3288473609) (lf 3288473609)) (lf 11879702699) (lf 122610110881991) (lf 3514795)) (node (node (lf 119307280507029) (lf 125358553464916) (lf 119307280507029) (lf 119307280507029)) (lf 101717107875993) (lf 52232909938719) (lf 3359035)) (node (lf 18144022470681) (lf 105015911309471) (lf 15638257893) (lf 3211631))) (node (node (node (lf 1122439) (lf 109961632350236) (lf 1122439) (lf 1122439)) (lf 101716168335497) (lf 647239) (lf 8255266875)) (node (node (lf 46730922074131) (lf 12482773050) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 48934106505241) (lf 3162391)) (node (node (lf 10404369013426501148690) (lf 138553901154406) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104466222637226) (lf 53332690051105) (lf 3375433)) (node (lf 725166411895472272) (lf 1613893) (lf 15906726059) (lf 3506553))) (node (node (node (lf 92919001391241) (lf 109962437656616) (lf 92919001391241) (lf 92919001391241)) (lf 96218878664867) (lf 8265082710607389065360) (lf 8523833439)) (node (node (lf 117110136348821) (lf 15033172032) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 119311441666201) (lf 3440927)) (node (lf 85837127663781805736230924) (lf 35738221912093) (lf 128658297356450) (lf 3424597)) (node (lf 55528894308389) (lf 98531217785703672605851654) (lf 15906676941) (lf 11543085063))) (node (node (node (lf 253969) (lf 116559775957036) (lf 253969) (lf 253969)) (lf 90673421238057828838834188) (lf 12544200349672429617172) (lf 794689)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 30239992635415) (lf 14899962010) (lf 3375405)) (node (lf 6375596059) (lf 139100905906333) (lf 13208400238713586106406) (lf 3490145)) (node (lf 1026919682631049378) (lf 119311039013063) (lf 140203773452463) (lf 15301640199)))) (node (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (lf 8486322024707295297670) (lf 128657491869900) (lf 1666398940255895602)) (node (node (lf 14026940557) (lf 102266795671606) (lf 14026940557) (lf 14026940557)) (lf 11745452199) (lf 999917878962077846) (lf 3178761)) (node (node (lf 7969714099905612644488) (lf 123159664394326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716906541208) (lf 123710025195735) (lf 3408193)) (node (lf 35736342732825) (lf 140200551833775) (lf 15638241481) (lf 3342703))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 1695943) (lf 8389501021)) (node (node (lf 15944596496389) (lf 117660227125306) (lf 15944596496389) (lf 15944596496389)) (lf 11879686313) (lf 53332287332377) (lf 3375385)) (node (lf 120409073901723) (lf 1548349) (lf 123709622460577) (lf 3162443)) (node (lf 11208532131) (lf 55531042086981) (lf 59930565189677) (lf 3391869))) (node (node (node (lf 900803498022609030) (lf 117659019165736) (lf 900803498022609030) (lf 900803498022609030)) (lf 102816082649251) (lf 6107619411) (lf 17114710238)) (node (node (lf 17044108140563) (lf 17046683712) (lf 17044108140563) (lf 17044108140563)) (lf 1387137825643986964) (lf 123709622395033) (lf 3178789)) (node (lf 86322065875085) (lf 68723570810925) (lf 13134568226422339960868) (lf 3359063)) (node (lf 55528894275589) (lf 1035941177416278150) (lf 15906480301) (lf 12214919222))) (node (node (node (lf 647215) (lf 126455380754476) (lf 647215) (lf 647215)) (lf 8707655931444491223180) (lf 118761551593620) (lf 3195139)) (node (node (lf 963870386419851398) (lf 14228774996) (lf 963870386419851398) (lf 963870386419851398)) (lf 11437512784544503578662) (lf 51133398294557) (lf 3522861)) (node (lf 86441664369572614550798358) (lf 1135011022027194524) (lf 131407143297191) (lf 3424613)) (node (lf 30239724216359) (lf 7969930299079227113608) (lf 16040960177) (lf 16912539772)))) (node (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (lf 57727112241161) (lf 5167947789) (lf 974903)) (node (node (lf 11879587985) (lf 13893025846) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 1777753) (lf 3162383)) (node (node (lf 7969822190145161560200) (lf 139652339056726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 67624193450011) (lf 123710025162911) (lf 3178821)) (node (lf 35736342700049) (lf 4362592317) (lf 1049465172316979368) (lf 3473779))) (node (node (node (lf 22541666164741) (lf 138548935098396) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 12396644407632502292496) (lf 14020088513050138345532)) (node (node (lf 46730922074117) (lf 138550948364346) (lf 46730922074117) (lf 46730922074117)) (lf 3691421747) (lf 6510288969) (lf 3522841)) (node (lf 51131384569883) (lf 68723839311931) (lf 123709957996704) (lf 3293515)) (node (lf 1368227) (lf 117111747322053) (lf 13429788191944845590604) (lf 3359103))) (node (node (node (lf 24740957888517) (lf 138549740404776) (lf 24740957888517) (lf 24740957888517)) (lf 59927477723179) (lf 48933972369477) (lf 140203706269886)) (node (node (lf 47830836387863) (lf 16912449603) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447573) (lf 1008925627905540248) (lf 3375401)) (node (lf 720662262378037388) (lf 103916399665309) (lf 15906676933) (lf 3539287)) (node (lf 125905424130211) (lf 57729259986953) (lf 1957999) (lf 13422878792))) (node (node (node (lf 1433745) (lf 102266661453876) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 48934106587159) (lf 3260675)) (node (node (lf 18143619768329) (lf 15301640271) (lf 18143619768329) (lf 18143619768329)) (lf 105015642742935) (lf 53332555702301) (lf 3473717)) (node (lf 14966595743) (lf 35738356244511) (lf 57731273498697) (lf 3359079)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 130857723298000) (lf 92369177608216)))) (node (node (node (node (lf 73735) (lf 100066027552796) (lf 73735) (lf 73735)) (lf 10920940892388331929608) (lf 13758931085) (lf 860249)) (node (node (lf 82814444134824463330082835) (lf 125356540198966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605737) (lf 53332287348809) (lf 3293455)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550665754) (lf 140202699579551) (lf 3162439)) (node (lf 123705863954585) (lf 11806208975238779502624) (lf 8255299691) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 100066832859176) (lf 40134926082057) (lf 40134926082057)) (lf 58827831877675) (lf 15101206729) (lf 16980476092)) (node (node (lf 83418980840616371454885892) (lf 647232) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959873587) (lf 119311441764553) (lf 3391773)) (node (lf 85835946946058649289785356) (lf 33539064438813) (lf 1876131) (lf 3244369)) (node (lf 55528357404707) (lf 125358554316997) (lf 16980484331) (lf 10201653272))) (node (node (node (lf 112710479126669) (lf 102266124582956) (lf 112710479126669) (lf 112710479126669)) (lf 59926403915789) (lf 12544200349672429731908) (lf 1040449)) (node (node (lf 84022336846697872777953286) (lf 116561655005256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366442524820) (lf 6376087635) (lf 3522857)) (node (lf 846764701413179532) (lf 139100906021021) (lf 61029942616103) (lf 3277151)) (node (lf 125905692598437) (lf 99135754527523827993837576) (lf 16040943791) (lf 14362001415))) (node (node (node (lf 927837191354318982) (lf 13893009460) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 103367511432038939215151174) (lf 3416479)) (node (node (lf 10330573015638421454856) (lf 17046683727) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 101167352037526) (lf 68725718491165) (lf 3408183)) (node (lf 12819095703) (lf 34638576148511) (lf 7047258185) (lf 3539303)) (node (lf 100616656707747) (lf 745551) (lf 130857454665904) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x214c41e88430a021a9c19783350821140627e850087f7095c11c806700d200c401989cd05d207a408c8087010a00d4008800f005e16dc1fd88050ff220442c981df13b5279e23189d192a61e7a1fdc3fb0d4e13f44e8887b11d22784431830913cb0d8c16e49d187fa2744443885b0b26276e157823093a30c244c0c59504650fee197833507f621ec4f0898087f70cac1fd498186120b72353c147073e260435f45b7806600d4018802f13b5140642b83630ba21902229c23304620c24157885a87fb0ff444381df10b50ff64ec81dd10d90c66184887884af019c01880cd0006000422980e106320d341a3813704ae14044008033006a00bc1fe4501806600d401880130022005401786a70e921a143b8855313b5100e03480050dc6100c4e84411865621021fdc8b313b221da18cc0cd03d2019c03480310066273417482e70002000c22980e107f60bac043808500d6004c008800f000e10441cf870d0e1e1a3433f87930d7e1ba40a3826909ba1674202872f0e6a19b433c87590f021af409383190b6e16cc4c486670a01278e21f83f493c321ec0f088e4939f24dc4434411819a07a40338069006200cc4e682e905ce0004001845301c20fec043808500d6004c0088015001e001c00284110592273c37a86f70e5e1cc434086850cda19c436086eb0ee21e04368814704d207ec2ce85b713bf15d42a8462f8fba23bc03f45b78c5e16da4ebc43f0a751ab63ea800c882303340188033006a00bc2088033000201a406681e900ce00c44e682e905ce000c22980e107f600bc00780150022004c01a8085010e1ab426e82eb00d6001c22489d70e82167420287350cf21af409383190c1e1e4c34687430936118a3a0c2690aa61bac3d1876e8dcb1f4400646ad828e1b0434087470d4e104640083fd90f222f427f86d287f7021c0428033006a00c403480670026004400a800f005e001400183fb07fa104419f81270cd3091435e878b0dc91046356867f0e1e0e7c20882c90dea1a0436086eb0cd11ab635f86e90cd3051c20c82688823104435682690dda1a14361814709ee13ec3348549100221e427f86d311c6237c1de84cb08e7031423946d38abe230a356c5b5083219a40a386c10d021d1c353c49b08cd114e0338069006200cc4e682e7010e021403580130022003c00380050006000435386a90d5a19b433886790d721b8c39887410da607ec4e78403024e274418c833f00ce01a40188033139a0ba40438085006a004c008800f005e114c0a386bf0d8619fc342870f0dda0e7c13485b513b52776256846693b707a44ebc8bd100221e43ddc8430dcf276446446698cd21edc3dd86e710011eee2c788868f6f211c2c888e48dcf13fc3254669900221e427f864b108e275c472464b8abe241c4ec884c8abf0314266811289ff0c24421445380ce01a40188033139a0b9c17582e9010e0214009800f000e000c20c84f709f613fc13486e70dd21a3433f87930f6e1c3c3cf839f0c1e114c23d84770cd2192c2af86208cd31eec33449d98b260c244ebc1e10465274e4e9888093ab145432749d3899a11b423480c50776221a201c403023e09124e8c7310d7201ac03380070006049c11f8404939f0d3416486f50d021b04375814704d2106426e859d0809273600280030002037c0fc86ad0f161b4a4b7c37312dd272e4b586d6939306cc16e49c785e2271607d89c38dfa1ee435749c180e2101434c87ad0e6126fe17d82ff02fe03b23b3c7690ecd26f60f182dc93770cbc16e49b9899611b2382c68b0e0926de49b82dc8f431e8c3d049b592e21e724d9c12d09cd26c619789af8b5618ea4d6c4a911c126ae34586fa935317b429b49a78de61ec435849a5930e1be24d1c1a500fd26863c9860e8d1f01c402286970f561a3a4cfc1290651267606382e293370d5c17149998c3615924cbc1e90ac91a86125800c8cfb01c433e86a0932b070c165499383960b2a107c1b5041d264637d86210d161ea24c7c3a708c5255e4ab897f11d126360e382ca931716cc2a649898892183a4c3c6870e952616345874c93070ae416649818f621c3a3d7c7b10f5d25fe33188bc92fb111429b497792d61e724abc64f11ba17742f2865312ae18e431e85cb06ca0d642078977112625ee1c889798262139a4bbc2e5072605ec27349758c3607140f9854d0aca25ce3b589718f721dda4b7c61b053e07cc1cf82ef12db1c344b5c7b90df925a629f800c8a8f06cc2a349678f42257e3d1871092bb0024038866f0f5a1a624abc65312ae21ea339c0090cea19ca4abc95712ba224c15b86390c7a16ac2e2895f065e2394165854d12cb1bdc4b1c7910ee12586197863a92bb193c2f088e70c26255c2f287d711ba0e241c888bd115201fc15c833112ba1e7c33f86f3059618e44afc5cd0b8a218c0e588e492bb188424b866711c61114298495b856e0b32389c68b0e25256606682f092af193c2f088e70aea23944aac5c50c71254e3d8874492a301d403b8392929f0284171494d80121014339879b0e65252e34086f49293156c11b4947888a0acc2ff467b801219f433d4945888a01fa4a1c7b10f3d25063cf893f8f621bca49ec1dd05b924ee0d1819d00fd24e62f28650926f075400649358b16081411a493383e61592498c4a109722032497c90309422412496c3bb08d1) (q (ReplayFast.packedGroup 6 0xfda3dac7b512d223e43338919099e04540cf89cf00fe0a241194a1b83ba0abc11b4a178e8e1e8c36047b5846a00ac49b823683af00c40eb88008b6f1e443da41d7819a00d40098011002a00bc0eb88bd0d4e0c1c18c889114221bdc34287710b6e16342c988cb1427277c46445b7805e075c3ea8253001a074c0db85b693fb074c15381fd04611a9e3ea8a170d4e16342c988cb1192277c3b886850dee28444fe88908d4f1f5412986a7142528664d582ce942f094c43c81dd0b2a284a50ac1fd0459284e239823694230adc1674a0f83fe0032506c2cf141725942a84a09880e10b421783bf07e11086135826d0842018a503c7710f221d22502c28b13ff05d403f49fd801a27de0ff82fe93df1a1437b49eb885a10bc1fa427184e22772362c68b0d89274e3c886ec83af00d445e81d710c1250e4a1876c939b0cbc3a041d7826e021c0098015001e00bc0eb812710f11bf63d8876c883312b44ed89dc85ab1f2c4b44127826e021c042803100d6019c0098011001e001c0018001069a0b4c37886f50d1a1a0437e86c10dd6051c134826109ba10642ce840508061cd433886790d521af406f80e1024e187416a49b7846e08d40d781e683af16540eb4741861226da2ddc1d505b9075e0eb88c90faa24dc184823305ba0cbc00681ff0402224446586170aea1d042a885b30ed61dbc466868d0d020d6437e86eb114e098416ac2bf062a0bba121c3530b6613f4121826884e31d1c27a89ee83af27640158968826f021c0428033006201a40338013002a003c4e682e9026e075c2dd89ff107627ac42982710ae615443b6867f0e1e0e7c197834b05d6215a138c0330022004c042808700ce01a401889cd05d20b9c4e9883d0fee00d442380cd010200bc1fd87c51096199c42884cf087e0fdc1df841d083e27dc4fe810f033e01fc15485fb052609c416a826e93fb042c29d49f7822a067c03f800d05520764123826e93e7032c08749bb89362606224846285d7173431d4243828e1bb43c886c283af04dc0338069006200cc4e682e705d207a40438085006a004c008800f005e26040eb89d305d6201412187f885d700440098085010e019c03480310066273417482e713a607a401a8015005e0bac1fe887b10c60c240ee82330ae615443b6867f0e1e26ec1cf43fd8b2a0ff418487cb13ee216a373c6630cce222c44285cd0a0310fc30044538a2a12421fec23313e61f2449b885a85d700440098085010e019c03480310066273417482e713a607a401a802f0a02165401781e90022004c042808700ce01a40188033139a0ba417389d307fa114a0ebc02f001e00540088013010200c401a8033010a03340f4806700d22734175808705d20b9c09b89810dce075c16786f70d0a1dc44fe88610faa00340e985b6940710fc50149dd89ea2772501c3f7077e280620e860093fb15cc2a841d7805e003c0088013006200d4019808503d2019c03489cd010e0ba417381371302075a4fac6a913e31eb435c46e790021b9c4f889f4930327f44c089ff868e0e7c130870f0dd31ec437449fd869a0b2413089f993f21bd24c0c80110f222f418c898113f71f5449b49f98f461baa373c8790dce22f24edc9d10c4109064e88466826f019c03480310066273417382e9010e021401a80130022090442387f70b76274c41e813707f7133412bc0c508d904de12b83fb048216ec0198069002600540028001026e21321f9c3f507e610e41df45bb8066210a120c0690066095c0338031139a0b9c17481e9010e021401a8013002200bc12088050ff220044e982438ff607742ca89da848301a4019825707f6019c01889cd05ce0ba40f480cd010e021401a8013002200bc121824113a616ec18487cb10f6216c2ca89f7855e1a9c11845bb8b7627dc43d88df018a077417049f78b2a27cc11945bb8b76218a120c069006600d40098011002a00bc002800113ea0b3c37b86850ee209024fac8bd06321b4a4f9c1dd03a61e063e5800c8da71b4c43c45bb90b6157c433424380d200cc12b83fb00ce00c44e682e705d607a406680810026004400a802f000a00042dd82cf13e204de09b82418aa2154c2ce82430dc619c4368857503f504de12b806700d200c401989cd05d2021c0428011002a001400180010eda1dc433f86850e1e1d241cf8335026e090423286e308921b8633886a901c116ee034803300ce00c44e682e705d6004c0088015000a000c00086f10dee1be434686850d0e1e4c3b8874b0aa6167412186e10dc619b433887810d520384224898908ca18b427d85ba93e30c6443089f103ba21e24f8c233045a15cc15388c10faa01fc2a8876d0cfe1e7c3108497095a04540cf88c693df1a04360814693db1e7c31043fb80660fec42989eb8f8a25a24f4c1df0b2608c21fdc01100260214043806700d200c401989cd05d20b9c1fd89d304ae07a40ebc035005e075a4e9c34308220b24325c93f0e1d075e45e864b13a6077c0eb89e18f9200324e9c86d0fd21a9e0e9800c8c9723242c985b7846211ce157886088230d0c1cf43fb806200cc0f480cd006a00bc1fd8411108e213442987f7107a13341dd84728823104440887bf12d11046208850190f6278418487b7046510464e983090c950fee12b823900ce01a40188033139a0ba408c8087010a004400783fb1076) (ReplayFast.packedGroup 6 0x1c3c03186630cce19a427186b9818611b2271c90509bb10fc0d0853a88cb018c01880670022005400180011376038435486710d72049427184dd08c919a6043808500d2019c009800f000a000c418881f106e165421f850110360d041cf826104d20dcc2ce8669024528c601a8a3110f628fc5208a3991be132c51c4a41892e1b9c37c86870e9600d4008801508c6199c22488e3098a238251fc063006a209c066802f147b045451dc1a11473199c4714a319462133c4b98a37899a004400a86e70df21a1c3a58a358cce280a518c595146128ce3338830946300bc4f580cd022a018c04086630cce156c0d087e51449156e4f587c1106e20c421f819f03bf14042ad81df00fd28be1a0833110bd28b611a81af046d28ae4d284628dcf018c018806700260044001800105a60b3c19882b70dce048a514c35f0651289e1c482fc944b04540cd800d00fe07f4155823493cb0d041a28870852315142074137899e068408a4127852201fa031c03300c6210c0938573006600c403187f7006a211c09b80cd002600542c7858910a6215430989df0ed61db43b8868d0cfe1a143bb879f0e92159c1e089e5099a188423c8493109d27961e0803300621fdc01a884700220054017866710a2280c21f83ef077e198c1218856824f00cc0318843006600c403187f7006a211c01781270cce2144267843f07ee095c331885704861f144b483be824f018c019802f0022004c0428087006a211c01887f70f8a212c41e8343024e0b4c41d86f30cc6199c32f867f10ae214442c870f0b9a133c21f839f0bee0fd41b885e10ca614541e84403907e081c17f41d783b22792031c0350062018c40285950062018c01a880503ae02042018a250cce203a512c135099210fc20849f586c60baa201c03100c600d440281d7010e004c0088015001e202c333880f0806125c261880d0892118c3a386810dd6198c40a843f0a021fe41a3895784d21ede2d586388a030abc2e68600882314c429d8177034d100e031803103ae199c4078035100a00bc21f83f70cc620541218955077d090e20e8638841f1734157850080c7075c01980350026004400a82430686018c10782d30dee1a143b887b713be162c473420f806a018c3eb88dd03ae090c040812710c6198c333865f11d2238c47585cd055e255c2fc85190bca01fa031c59503ae199c0178063005a1f9421f84cf07e9018e0eb824306860214008801305a6021c379867f0e1e10441b8865f0cce198c37b86850ee2049c0408015005e018c4b48403041e282448e420f899a27ac1074403944a21b2107c2af087e17fc298853b0c0205dc2e6807f0bca24aa0efc2ab136d018e0eb824306860214008801305a6021c379867f0e1e10441b8865f0cce198c37c86870e96049c0668081002a00bc50189f5060e018c48e886b113a17341b9863f06ba22c2031c02f002a00440098081010a03340eb8243024e0d0c16980870de619fc38786630cce197c20883710df21a1c3a58a0313ea0c1c09a820f00c62554438406383be0abc03189e8841f00bc00a80110026020404280cd03ae090c093834305a61bdc3428771010e1bcc33f870f0cce197c20883710df21a1c3a58a03058e04d41078403144b21cc4ef886f14471784328420f93d6083a501c497099e131c4828981121d27d608a89f5140624744358a098b9a18e2501c19f0ab527d609a89f50352247c0bb865293eb27ac0cf807f0556280a373c9f501bd156e21f83f5085e01fc1558235046e0a5c2ad4403824e21b2121c0350486100c2ca887a8807090c01a84030b2a1f5a201c1d7019a00d4040802f0dce23742fd88df0cce238c4f9840310c6198c47483630e8127ce1848115033e01fc0068937139f07f4155822c8dcf165412144078d0a1e921dcc407085a10bc1df83ee8487075c0668035005e090c015802d0f961f5c4ec83090abe0fcc33384cf0fc9090e0eb80cd006a0204017824310f60c241dc85fb11be100c50d88628bf70c24062893705c1100e0eb8347092e00d404380850062019c0098011002a003c00180010cce238c26288e10892118c3a287470cfe1a0438786c10dd6051c13084fb09fa100c47486710d521d0406f835911520ff61b9839e87730c2446e8115001a24dc119866703fa273c471424383ae0334040802f0486094c5118a2114121b9c11183fc841f083c03f819f13e509be1e58492841f27f400640638b9210fc2fd83f707ea0a5c2b783b9041e018c1374a09822a00340e98233141208da511c3091435287e3d2896313bd090e0eb808104860c2443f8667110a10fc51184cf143e01fa511c2ab0cbe17fc2f2888c943f067c3dac65f0a721464446424383ae04dc0668087010a02040098011002a003c01787b50486287c08a8a21899e25ca50fc1d7005e003c00a8011002602040428087019a04dc3da82430a9226dc43f8973033e2876155807e941321fc144807f033e25ce33388848487157c4b984cf098e24dc11984970486199c48242438cce243c2248741141e090a4b9c5490abe282408a8937001a08cc0fe8973139f067c03f49738a9200341f981ff04020f04333889d1236185c2ba89df12e6159a121c32f0cce118c435889d0e8a090c33f891d0e1e0d641cf837311611ed60eb80cd010200bc3da8969110d156e21f85fb0ab6))) (q (q (ReplayFast.packedGroup 6 0x1a1434387710e961aac4dd88c509ba231c33088cd04de232c31f89df0b8a2322003c02f0102033409a84e3060e224446080070622037c430835b09e313c4093810e89e30d6c164c2c90019138e0178081019a098646084e2800f04d403180cd010e00c4040806b00ce004c0088015001e00bc00380030002138c18382d31122229c37886f50df20adc34686810d0e1c1c375874b0d5626ec07086a90ce21cc426e88c70cc212b4466846708c6098427884e90c1218fc202832306ce08fc43044e38b2a28921c0c5150ca509862d582690b9a21820a9c381119d052e06580cd010e0214040801300220054007802f02a628ea093c19b00fe0a9c124812702960982164c1d304960cac123c129029e0b2403f41df9492267a0a9c153060e138c0ef83450682091c3e487ef0cce083c3f241df82a60c1c27181df0cce13743f244e3899e1a82123c341068a0cbc12386a70b4e199c27145a78252197c006832b0652092c1c688728ab7092c19544e380fe197c2d3838b10e6247c107892a84c32914006424786620cbc517842102a60c1c4478a110df21a1c3a586f70d0a1dc445581a109c622b44dd800d115e091c03f85170a69091e0e9824703fa0a9c4fe826d13d215cc2d585551165077e0a9830705a6199c331865f0de61bd437c867f0d021a1c38786eb0e960e7c2ad837103be0dcc47a82610252169c21884330caa24022d3c5a700fd0986194832d06be0d6c11c826110e1169e2d38a490342043a2d3c6630cbe199c48e891f0b2a0aac1af85e50bfe17e419483270872169c096840e91eb137445841df89ba22720a9c13703be054c370c6670fc90e1e24987e082a70cc409b815308421a842ce838700fe199c47a4387870e0bf2350c55b0e961a1c37c8a110b27199c44e455b899a28d2210c6671161054e19781150226066c06181530842156c1dcc9eb0b260ee22adc11502260524093442186620cbc4558a2f001a01fc0e9824705930a9c13541df826e0b4c33386f90fca23d42ca8687144a1d2c2668a028197018c0668087010a02040098011001e00bc0ef80cb1045037e043803100d2019c0098011002a003c00280030002284437a86f90d021a1c375874b048a1aac37189bb0dc1032e017800f0022004c0408085010e033403181df01960c1c18c8891056e037c16488a7065e0d3443087d5118210843da40cb805e003c00880130102021404380cd00c6077c06588788283285c0a040cb805e003c00880130102021404380cd00c6077c3ea80ca81bf0ae419d82c8819700bc0078011002602040428087019a018c0ef80df065e0cec1a8834d114e032c216886511fa165428040cb8ab6043408a84cd0195156e4308a15099e29440d440df805e003c00a8011002602040428087019a018c0ef803100d2019c0028003000204fc36086c30d021a1437a87470dda284416880df0c1a0ae435486710dc6229c12286a1022a156c353c59513d5156e353855a8d43125c26684631185156e2ad885d02e228da2adc8910b3a01fc1c3886104c208e419641df83be0c1c2ad87c11056207440f8a21065e0cc41a088211036293c03f8a530d420c9a529c38d149929460b88126949f0924193838b149b197c41c4a2194221bd434086eb0de619fc387882b0f820e7c333866306e20dcc41888371042133c2ca843f0a02206c1308269047216ac1968601055601fc0b8853a8ab7077c1838123144221fc3e588750ab60cbc1a3833510b621dc5278421801a074c1258327084205ec5264a4f8f961ed6350832a8ab7048c3e5887f027e1afc36186670cc619fc342888511161c3c3768595087e0e7c280837106e6216c43b826104d208e42d5832d0c020aac03f81710f69077e0ef86670cc620c426785950ab6045250ac115024e05c403f800d054e074c50a412786520cac0ba812683bf048c3e58a21022a21fc3338663110a222c0cf8595087e077a526c2a700fd048e1a1813f02460b4a525c35f0c79083e2ca820e94930034127832702a20cb24cfc99f00fd291e1c58326948b074c1354a3780fe1676101838505f10b2609f82c90247252c36040638066018c09188190b3a20f442186631482215a2cec0330246167442144e3899a138a2cec123006600c43fb8063103200d44238667146e137442844e38186043a122c26104d21674122412380c600c409184e30fea2004521c663102a29061b2863c947f2054518c6631001138e09180cd005e0c242718741818204340d086e78dce199c33087d50d771aec46646e7918e1f94331891d0d770d943a044e3805e00d406680630246209c41183090abe1f043318667106e20c42678595087e0fdc4b4846584860efa091c12300621fec4008031101200d440286e70df21a1c3a584651016198c333865f102a203c40b84c9087e18e429885cb0b7e1444207412389c621e4031803502461be4343874b08ca22f4355c8231186133435c4675904619d426688c28ceb044c06188c28247018c018806700260044001800114220b3c06f82b90d56048c33a86ba89c728c418384e3006a21ec031881d1477199c4428669834210fc267853a89c700d437386f90d0e1d2c23284e3146e28e2271c6e70df21a1c3a5846500c6033401a802f09c6237c41380c31476043a271c6e70df21a1c3a584650dea1a0437586f30cfe) (ReplayFast.packedGroup 6 0x152a4b6c373057e0e7c4b687a2937f182423049a381aa03444ae499f838e28424cac3ab11d526161d5854a92bf0b3c4abc60d08c11b764f786dc800f18dc0038460928b07fc4df47a381b2187417847718786159a2dbc5b70a951ade2b185d70bf916de2db87708d671e8c359468b8d161ada34cc69900e124de4d381008d031a0431048f5818e0b7a46ec17d0265101e20386dc8d0b1a1436e48a992ee1882346c20505f519fe33f868c9127250c2a6488f8c2a112431089d108c11b6e3d186da8f771eec33f879f0c4218142a88a0708c5202630b88a48e671ccc20247bb8eda15423dac6fd0db11dbe07384928a4f149c07d474f805e08823a5c4f50e8f12ac1d584668e83039c17e473589661cc601f81008e5f184c494470b81ce0c1c17e46f58172118a379ca0b04891bb630984b10dd715ec31046e78b2a1802371c1ff05f519e620286790e691b8603082748da705e409946c381f61e9c35ac7690d691b0617f82fb019a0dc407d839f12be1aca35fc3390572265235dc19f13451aae07382fe8d4f186c0f982ee8d43008401182f28d1b1db42a646878af207cc10d468192820b2a33ac0b905a519c63dc874e870701c41c1869d0f161c2a336c177012e01fa334c5dd0cab16fc2fb44e38a22193a1dcc3b90f82138c3e085fb8a860032271c8350aea25a441943b989c60ee430a882f0c2620d430888390b4f1454278c5e10c9d0ee61dc88390cbe208a1dcc621092e0ee441784a1094a20c441384f10b3b10fc29844f18c420ee441784a11062144441584f1106e157e331882289e318e42df840287730ee4271c8310cce208a26ec44300fd100e2e5840e8773145424b882b0f82193c32985e50a6a14c40ba89448593039c24842478cda1cbc202424585720cc416541d785e20bbc06d81f703ea257209bc17b0261032e2cd854a80d31124240406787be02241ee4063817212cc166860d08c500d62a8803392ca0b2a018c5e5055617fa003c7b3000b1e8c3a340018066001c1648033000e00c43fb8035108e091c007801100660214031800700621fdc40c80cb010e210c000884310320c1441f8005068e20ec19782ea800b04fc35f867f0e1e0ff4420800386b218f2000c033000e1f1406580310fee00d4423884b00c603340438085010201a4033801300220054007802f000a000c000855f109a04dc42884cf022a067c006807f03ae20ec1a3813f0d7e1b04361867f0d021a1438787470dda26ec07086a90ce21b8c12283fd08050b2642b82718cc6210a130c24b064d032e0038033107a00c43fb8035108e018c04280130022003c0658819048f210c333866910a1048e33388508197048c42140078062001c0658800841f146c27340df87961252065c031000e20243df8035100a021c04080130022003c06f87fb01960cbc107881506960d2419b87f50ff21ffc0ee87b5001a092c12382e2841f032c0fec32f0c79032e0188007001e00440098085010e018c01a880501be1fec065813f14861fd20efc73108090506063846c819700c4003800f0026021c01a88050d861a143768663102a0504065414b86aa0ca206fc0df068a0d0440a87f90283199c107880e81bf0b4c33386630dea203c40a86810b2a10fc37585010197255c3fc400780c603340428033006a02040098011002a003c01780070612032c06f80c1021a06843ea88c70cc21aea06fc8bd01be1f544e6413793ba13d40a040df8faa0c2416386d301be231c138882281bf0c242af84cf104604541dc813f033e1b0403f8937001a1a040fe876f0f7608cc4ef858d1195032e0038063019a021401a808100220054007802f01961f5c4e683090e821f5c413813f0d821a043a380df0bf6237a06fc7d711ba199c4dd88e311c213144f940cb800e033401780df0195049e19988b681bf0c2409b86e68197001c06584cf0dc2273406584cf005e033400383090abe018c0428011002a003c519813f0d821a043a38a348197001c18480cb065e27343e08347127a1f22065c02f019a001c184855f00c602140098011002a003c065802b005a1f044ec813f0fd20fcc360858d0d021fac3b789de819700bc06680070612157c1dc808106120454333865f126e0034065807f033e05dc0ba8653123d032e18489ce800f018c0668087010a00d4040801300220054007802f000e21ec45e8123104e037c183889314221be4343874b024e199c47184cb098a032c46f412794221bcc33f870f024e22a43eb88dd02960cbc1a084f110c5052e3eb88dd073e199c331837111c623a40d0835f03be043a093c33107f9037e51e8a39147a052c454812701be0b4a093c7d711ba0cbc1a08863024e0b24086414b85720cc416880df8df2199c34388e30e961314065c9bb11c1001e065814b10f21f540098011002a001c26684c701be0c1c44888c3118a098450840df805e005400880130102033400384c7099a133c09a867501be00bc00a80110026001c26384dd118a229c00689bb06721d2c430868703a61be4508889103fe11cc11644dd898e133416988c3118a098637d89851375037e06f810d118e198432e88c1119a233c1af81df03370e2c1c6807e81bf066c46088c3118a01fc4dd859d0e96224434386f91421001e09a80cd0102004c0088015005e001c1978261060e224450886f70df2)) (q (ReplayFast.packedGroup 6 0x2b22585c61710e92c260de854c8eb700ec0cb81008a07104c2814759857e268239cc36306ca206a284c7390cf60b144d0441388c2104c23145038cf21d6c28144db89b61a2434e87590ebe142422489bb08c2104c2814b07874a0e842314b058536086a26dc44b09b61182581c0b913f92c0623183b10cdd2bfe22689a09097212c2074afd94160b4257dc9230a7e1e4257cc87103b21e42274c44b09d2118257bc3710bae194257ac5510eea1dcc4d58987059e183437a4247843a03f40f480cd05fd027e0e186750dee274c37c8acd04d2098c02c8057013d033e134826300b608fc1238694813f02e415c823d047608fc39987390ce619f4226811d019e027a579c8c1081d29ee0e18a7a95e3008400f80fc95df1b741104aed86ce18f2575c6c90ded2ba62bc854c95cf2b6c36c4add95ba0f7a572c7750aa107960d781e490ff21fc2074ae385f60bfc0bf80ec95c306640c78830912f225c2074adf8ce21aba257c4af016613d42304add8e522b6e37e855095b31edc2a64ad78a7a249a56ac6830e460f1a293c0d9089212bc37886f90ce21ad44c387970a4e1182569c17b0306139a568c7dd059d06b611e81ac959f00dc10e4acd85420154134486590ca100a565c62706392b2605c82cc958f076416e4ac590262b0e2a1878a9557160c5554ac18266056a55fc543085d2aee0f78aba957b0dc43294abb83d6268a55cc1c50a991ed60e287b4956f09bc48d4ab5838a0882559c9190b022142556c17901dd29de222853a946f111430049ad8f1612a43b449319262243c254880e92df0adc36782cd0fbb24fc37f47d9902e12ec47547c18f8226b440247c1894a12ec40647b98f72203c25d88e28f7312e425b88048f630e2419647ad883a11c23d5c6110e5e082439b479b87120c9a367c2b705e1074633586730d9e1ccc2d881d08f330afc4b747978c3a28da3cac7e500191e463f7800c8f171efc00647858f9e00323bdc7dd00191da63f0800c8ec31f0400647558fd2003239bc7f300191cb63e2800c8e571f64207442f805a00321e8c42f07a10f3621783cc879f10bc1e743c9884e0f221e3c427078d0f1621383c487930e8c1e443c787460f1a1e2c3a3078910163b0840480e31d8403840098f160022391c79b0e45077e3d681de8cdf1eb433747198f5a1c62344c7ab0d111c7e3d587848e2b1eac38f401d8e2a007236fc7150dbd1bbe38a86ee8d3f1ec434f47098f621c2234bc7690d2d027e3b4809e8d9b1da43aa46cb8ed21cb234dc7910d3519de3c886768d931e443bd46c78f221caa0d6c7b90359183e3cb860e8d471e64307469f8f2a183a202c737080906b636581ac8d371b340d6416f8d8e05ba34bc6c902dd027e351809e80e31a7c03846898d2e01c2341c69b00e10076344801c8cef1a0c00e40098cee00220ebc61903ad268e01089a2911f126c447496f866625ba4bac57912e91a3e00f868e946f127455649cf896a273a51ac595146919b62ba854c83f3008c0fc41fb804607ea2ecc42b0bb10ed61d083b48a1b10a4286450988521422285c4290a150ece1d083b2808b007c0224043803e010a020c01f00810f2601283c8878f00941e343c5804a0f1221bc425086d038601080e0888f10c43364051804e0142027c027009d10b6216844681db00a407640ef805203ba075c02901d50836015820c841700ac105492f94ee24ba291c4310a45148621885208bd310cc2f44053804e014a149c293146d2ac6220807e955f145429a4aad88920364240469d8d3a01c2337c66f00112aae1d583de849b09341364aa98f4a258c2aa4aa7863e1bc4383c7b90e0d281604b8a04954b14443294aa38b0a1882550c515153f10fc2618530953b0ac4154807e93431ee44d04a9b8faa2a660d9800c952f1ee422589a092af03a417e47458c421bee3d4879f0e2a1ec437d874512ae0b3254ac02900560c02527c307149d2a4e2f285fc8eef1ee43bb85629523039c2474a8f805200ac17c47d191561f42546c04d022d2a2e2ee8650951317842b84a878afe1882542c0cd09291db63d8876d0aa92a0e22c845e95030f042494a7f896212b44714a7d886210b429c469d8f161a72404c611101129ee0e3886c94f30adc3534a77895a126c4874a758c2a185c44d49898b9e17f23c9c7b90f262622539c58914e317842ff4a6f8aea1882536c5dd0b8217f24acc37112b129ae16786dd0435116622c855094d311242304a678fd60032532c53d12491cbe308872e94c7072c0e1885294c300ac016857094bf145424642c9898a0b2252ec38f072201fa164c5150591296e073811494b319c43ce4a578cc2231a524c391149128e63098a3894ab11242414a538afa294629e891a949f0bec101807f1493038c17e4a45840a0bfa521c6ed11c528863038605144128f60668490947714f448947d18fa201fa51cc53d119528de2d48250946b0acc02582348cd71eac33580088e371e6c38d4a2581b203f2349c79b0d2527464e8845e94430b344d28460942f0d1446747398e72101250ac5a30bfd280e1aa82e28f6b15e434387b50a9927fe08089a7059927f615c8331059927ce15b82f293df16042be89250a7a24a24f5c33b0599089e17e8227060127a625f846c93bb132423549d985fe0bf414a89fe939f02e408049cd889212641d58463140e) (ReplayFast.packedGroup 6 0x1e843104c3792c619b2538c58714e130d62bf8984943328643d4478d80e21e322dbc5b30b6d30ce3d4879f1356257e4a9895e986304b419445bd8b8e16f447e4c2f973a2ae2616c515098a14d24e1c9c305e12d8e36d8b62956b160c55a474f8af2071c342896315d215442d583a70c020fdc14d874e985715e430d81f3133e2bac2b34b678b9e170447e4b4b80162d9a284c3a10a11027e1a6809e89b710a426d43df8c320f7a592c3a5164924ce30d893292bb00844ae4ab188522d2a53eca7d15611dde30c8776978f0e845e34b8786862e1a5adc35b16b52d361d28b4c93b3303c4ec4945801625125c6c49917191b862e786e093d70ae44f54c298aee261258ac49b162921962e688648f571eac4044b118b9a2c42455c8ab081d0f4601683d0879f00b41e74ad1856e02e456882f2984f1e8c38286a28dbb1b741654b8988920f0c24c83ab0ace2e2423143df89320f0c2248577075615443b587730ce21b2c4c3848307be118c066802f0142044a077cbc301dd024e4b8809296cb0a744e044a381b2128c5b24c2583b21cda611c1e9009d3086480840e983f16ec39b45c386ce170c31f4c1d87861dda5bec5ab16f90f3601683cc98370d7c320474b81661d2a049c5770acd013e049804e8ee315dc3b8404f809e08ca60cc2ff02fe0bea2dbc3ab0b6d305e1c48650982b112427e80b3000d283e50782fe97fb11d45fe4c138d9a1dca608c5bb0f2116de2db8636981f00a401582fe981b080c1c782fa981706ec17046e38dc61e025f7cbef05fd302617d8a0f8056283a076c17301d9301e05082e0980b27ec16e4c0383aa1da2600c1d513c12ffe0ea873697fb1fbc5b3879097f707543ca4bf987e22fde20e83be97eb0ec43474b8383d22e0a5f9c1d50f212fc61b082da97df07fc3c045a38b4617a25f6c49d11892fae026823697d3012c11b4be782f203b25f2c4bd08d92f8e10482fe97c3014408a4bdf967e203c482885117bb24645c2c4b30b062e12049c22f012608ca5edc35106862332415c82b081d2f6625e8b5297af16341e5857097ab00343b4842f00521252219c2b70c2e1a02218c4330862193a5e9c0bd111d275e26489d6849b17041264b95972a0bca4cec36113392f463038ba6977b2ef44534bb98c2e0adc1a68bb88927039c2608492979f16ac4494bcd84362f2e203862097930eac25887ba978f19ac38b83b294bf0f2c52f4bc5860e038c08a4bc3822e05cc0894bbd826a0b1c5de4bc188da2efe23480a1074e282c1694bbd8cc62ef445b83690c792ea65d488b6977b198c50488b6977707043394bb983961a025dbc5cd06d12ed61d589ba9767071c2aa4bb187822de2370c2af0dc12ebe25f848c89bb29cc26e8bad8bc2193c0c18650975704ac2734ba98cc6229a5d3c8930c412e965ce866c974726d42b44ba18dfa2d125cfcb45173b1bf44f64b9b855e17e25ccc68b01fd2e5e1e18484972b084c07e4b9392d625c41798567019a2a02105c5e1144615c42a1829504152e463068482971f16b40de894c971b186c06c83c314a92e2e07e80b7814e02dc3374b898d921d225c3c0b1031e24de49b82d2970b0eac57a4b83805e08d25c0c0a108d9167e2cf89a096ff03141704b7d874e152a5bdc579126527164e286ce8d2b070c110405b8d121a5402d4b79889211fa393c3dd0ac625c43934b578aa200bc5ab4b7786c618ea5b9c371073d0a3630085f7051a17a2574c1c715d12c96306860516491c762bb8b72876b0ed433d871c931b0adc4c64b758dfa2ae25b9c7510ea61bf436386c90aa20f7c109856696e3175c327496f817225ba3dac29f0f69281e2a58a0708bd2dbe0e582d296db0e9c2344b6b8b86103a57ac0b915e9148e0bb852296d3120456f80fa96cf0c0c4a24b65832203ea5b1c711073d2d8612183bc96bf0d1419b887696bb26941664b59852a0a5c3284a2b851e2d6205ac0b514560404358893f12a60b3c00d86f49457004c00a8a2a96b709843c84b438f462d0c3cb4b59836a094250ec2b31439018e49f895300c52d5e1d383ee945728ac1674b558782297a57ac1c715e903ae0b980ea96a70ef42344ab18a6a14ec28c8ab093d702c44f54b518b5e2ae25a7c30505fd2d36227845112992d2e39985070d05257606b80d312b92d2616082c30cdd2626158843d13112a2e1c48a8a968f175c2b14b458b662ae239ac0b3031e1cd25a1c6cd0e05260624e898094d31274534437f83b21ab21bec37f06fa1a0a5a0c91f11d6245c21f84c30a752cfe47183cb121d2cf629e8b3b8a7e299a59cc44d08c509f6141827d04352cde162869e96370afc06a8b1a966b17743274b3383761542598c0cd07821252597c6fd165b0ec40e485508f070cdc19e88788b730afc35344058b7210143c1498f931e2462595c44b08bd2ca629f8736931f14fc3ca41e38976237a0edc1e303b627823e6c3a50742117a350c6a10f992356050898e8fcf23dc46a87e713812c9e2f08926964b0bbc55d82f0964714dc590c43f11d100de01b81c904412c7e56b8922963b08840d5821e96370dfc17848fd91fa103a477c8ef081d100e2e2840285430a841104b198b962bca47cc43b0a6d063601d818d0201100e47c8402962f18e42e28886932f265c1804b158c2a01a2589c43f0a6d2c462e2886c961f17144194b0d8572)))) (q (q (ReplayFast.packedGroup 6 0x12403f4c97919628362a186ac848f143c61041e783ce18143038a0d048e1b743978613192e248464c890915921be44c38c611542239a64cc24703ce1cbc36e8515097a12342ce83ce992f091c3098b3a9907198c4934c778b4e29d20f1c4b503c52e162c58a88848f079c50b85a71906091a50bc61118ed283650681fd0c2e310a506c1e7048e184407881fd142e28343c1838907011e0e1638b850f060d144534b85970a2332506c615118a0d145064a5794ae32561a183311041324e33388ca9923199c4614b85866222da530c8c3068a242a52bc8a70676208a506c615170a231236ec6130c2a244a0f3c1e714ae198c0f3c6170c2a184c36e8247058e283446588c511222334102853d0b161784530854303cd28363098c911419154e4b285529923185c2c982470dba320c2c585e114c20b1c10285430a7a079c647c6671239079e64282b30bfe17e404a85cd03ce08c2641c58b0bc2298453a8205144615c45d6838f079a287426e4b858c2a184c53a8913122a08145c24c6987120c02633c3ed18ab0edc2074b8586860cc441788af07122e145144bdf840601fa5c2cbe706011b763088c770e5d14e6261853884df16142c088e4848f1b7413782470c2a213c28a861309e2215256bc66310ad1b7613782470dba185446286130b4e232a36ec6630db913ce21f84f28dbb09bc36e84550c2a184c1238b8517be145456b864f0bc2319a56bc61315ad2f7e51d8c68970b297c13784c3048e14542ce4ad792aa2b5a52fc6150c26244c2a187688dbb198c36e49d78b4e0f3a36ec6150c2609bc12380f1058e275c36e89270b4e245236ec61301e20b1c5c2861511c2161401f86390c7a173419786dd10d1275e30a861313ae242c49389150992297a4ebc613170a1854309890314ea244c2648589144610fc2f089d7071e29cc2988a61088d2e1628a864f170a17844844b858a2a12f45f2863d0a6a2c160aa80c89473145462a420984122b8a279c5e10b1217da137c24704de13cc48280b90c2e2274309891b10a218540788607147224645c28ab317be071c47182cf0dee17842c48a230d0a29842b8838f09ba07a45824a398c262942279c26f0972199c4618843147223342798bdb067a0d3c64188a6947302e43038a391192071c2c082cf18d71bdc4b18ad884df09bc6358c8d94ae2332635c26f0f73199c331891c84df048c137861318d509be13780f10f7214f46468919118e238c55981c7007e2e1c418863d15da0cbc36e886a991b091c30a8667118a1784327851b191718e458cc5bf163109be13781238246210a643c5cb087217da137c61304de31ae4658a0d8cce246a137c617048e319425f83cb04de31ac6438c8b0cce283448c4c8b919228360e38a0c990f15cc2c0889f1446178417b857098cb185457ac8c514fb199c487424781e20b1c1878611119e21646458af5048e29f4532c9551919091e3088c8b15ea23ac01f858501e21f643088615122e1cbc4048be5014229941234af58c22321c4868611096a185448b84c30e5e0f2c632853d074e24942c08af4990f18446434c8d8cc624aa643c615122e130c6434c8b8c22233c644c667123d321e4968925038e16045064c8594ba194c328851f17bb179403f4b8597ba241253ecb8511d5288649d8a7c89e7233446180b909e628825c2c859124a2e1448649a5934a3182641cc7b10c12d6e1c48b5a9903246c30d889c819f136406746dd83860a7c36e4c618966318263fc3811239298e5318a7b10751e161358784886309ac39b424b8862092a135c43104d5137621884dc943b10c450e440f8862103a502c431140929762188a5c833710c40cd4a4f8862293a54ec4311539276621889d88d7710c435d407f886201fa49dc431127531f6218826b001929960e38a6498f710c413586ac98f310c413587909887310c4514c778a861cda63ac5fb125131ce451861d122931c64f288cd069e2182637c34516b52f6e5ed8837068a208a50bca1712552d865b0846898db150c3c24a0d8c0e11a423680a1074e2832635c4bf1259091e30382cf0df21bdc35a8685048d31a64708903170a2442633c921170a239a632c589087e0fb236ec6070dba0882631c541124d31861d586f48c830d743204c5986ca316262fc3a707e12b6e56d879e92df19ec39246a581b225ba2aac3c308fd02fe1d385548013002435280be987b071c61e4c598182316262ec69300851c761e1871d08fd316e0e182d298b30c1416f445d88ba154262bc0430d261a0a62ac4bd0919266e063899a98a707cc1764c5192c20b4a554c4b107562aa43104b7596ea1e7a480c1b7041923060e3821c886323042188900989f063c4b64c37986e1bda480c65f1201313614f81c304c5034616180d105e5312e0e38ae912ca0912019c1c700662ba2624c1b9064d2dae29f892493970adc165455b82d203ea17ac9cb0d0d0bb617a860705d90a464268581120d09ce4d380fa84970a44125855b06b62dac1394c478dfa2ba2622c44901b2120a5b5cb6b16cd310e1a2889086572504169426b86b609ac1304273836609ca135c26b00160cac0bd8a9c8657092c1ad832a98830adc3d1426b8522092c1ad81b304d50a462ad829096d7174c5b5429180c20a4261fc1d91339156e1ad812d0ab530f65e882ce987717fc20d85f89873) (q (ReplayFast.packedGroup 6 0x10da5c8c0d912d619c45c84d198d5e03ea68bc5cf0c012e465c887a29a2b2d2c0064d138b2a28745164d11840e0be23eec98d0fba29e2687c0250046159a686c04d13c7133c4f14d0b8b62152a684c2050601341e181868c948b0c0c5224d0583ba280a4e1c9c317e1340e61683ee9a030d7c1ae881a99ff21bc2a189e0803b02bc00e474789561d1a554c57f1551020e3098082801f007c0074b7b8c362dea0ebc41b0c7d008601081d6984f1874613401d875a0072325c3410c951e166078784810715e4617400f8106003a65ac619196901460bf8050938b00d44e24681806a1a02056c2bd015930161848c0483a7002c0e946a58c3a1a92627c335189d2e2630c8b8895a300d45684ceb8c3233aa53ec02514f932be0258cae8ee318643b846cf806a1b3a5b3c5cd16cd16f62e285bc99fb107c1de422d808e08b2659c359196533ee15e82cc99f300a4074807e99ef2d241784bf1831e02cc07d4a8f819a2952527c30917e1140e1838a8f149d0a3e304850282970a3c5f3814a99cb062c6724cf5856e2b22561cac30d262cb40214ae7853e0714573868695cb1bf44c240578bfe18042df85e8803b015c0e68039003a2b92679c595143a2fa4101822e97d3165450e8be900fd33c61e883f099df011c08b4b3396660b82676c4fb075e117a4f1c59513c52fc60ee8bf099d7112424c8554971315dc5c44ce98af22ae2673c44909361182655ccab116e0d8c42f4cab86b232aa0ecc1d91803077460041d983b220ea672c1970d3126f6451830310ad1cb61aa89bc83b307643964ce38a7e2782670c03f0b0a0882529ca531565140e28189be8f0b306450e822c80b721743c2881e801f003c02d4cdf853e2ad263dcc7b17b53376140856498df31bc638464b853e070c1cf864b05a5336e225844d0249257e49f895e99b31a4402243a5874a0e8446886f510052fc60608bf0886310c44394b5d8612307a59cc1bb140502b60568b5d1671282e50589ca85eb0bd43534cd78afe032a66ac1b70465334e1a489e099a315d42b14ccf835607ea666c3090b761dea59cc0ad167105661af8158999716fc207476d874e1db2664c871066e217a629cc530ad1331e13086ac98f731c463d878298a70f0424647818f02279251eca3d18a50396072848e998b16fc477478184d61e02661c1f30afa26621bfc37f10c1330605e895a8043008401182ec91eb0d9447a496f92de0f1a0acc12d02b132fe430837f05c532f643683ab10c5287e37683ab143d32ee1d589de94bf07cc52f4c998396154200cc2d3059615442a682bb057a006464c43e987d20f3a65cc43111711b1e36387a4996f0c1c50e82b301c627645e24cb580d232d2125c30701ce27dc1254cb5890a0f0c46f4caf8b2a32ba659c35d10b532be22183f499570d544384b458af22d12651c3bb0b1e0fb264ec35905b9295e0738113022202444ec4983914e295c4c14c99882a2f1a64ac53f0ed10ab60f483c10acd0a9e480830083a7074c11682a7055a01fa63cc66f0da207e263bc1d50ef531b61e1857b0acd2f7e5478bdf05f1283e0738307141d06be0d78b4e892b0f3c24a4b6b96d61cda0dac1b5051d31960108025090931361a08c4c985b009c64c41b5860206d4193428f86020c9c147820c984b033458a4b5f96be233c32e88c696bf199c56ac65f123d2b0e0c481930d052a0e418834110d609ac3ca4a7d884e2b523efc021004a29543ef4a5f853e2f3251dc0c30ef527964f2888b0692216a517c1e91799285e51788770666216a3a3c3ab0dfa254c5418746941b2d7c3c1888a8ccb0d143c8405180ea05d4028810c8c0f31e443842c984d61da20f3c34305a5048e0dd8221053e30944394035806a184c091891b0e5e079c40986dd0c2e0b2445041238c26324c01aca17024631dc50b81230b4e00d40918a170c2a079c40683070bc2162c4a38c9c806b048c01a8a170c2a079c3fb82c9109d10be2a088968247185c63681e7085e00d430a8af501ce328c091442f901e199c400424b885e124a01aca170496169c01a45e78cc6205201ac5e7118e00d42e9c661119900d62f3824b006a079c40084c7117a13044618a170bc2329c58c853d119225842e945e78bce092c01a853d0cce079c40789190982131c48285d311c5179e1988a170c2e199c44e8cad1161092e01a8a170c2a184c0f388c5101a319426584cf1206238412585d3147624422e9c5850c0d092e30a834506860d04198824b1229114e33188a2806b00d45618a1714be145432785e708a600a435d8c2c8497185453a882f10d222bc2e1838918362a942e9840e806b283430b824b006a227433288a2806b092c6578a7d0a7a2b0c1088a170c2a00d41a28caa849732bc53e853d1586185c2c982110c2a092c01ac667156624640e3803507562cfc3b7424b942e18ac1a08331192a199c43588b104961e5264accad192932be29e8caf0422199c5598919120a071c5e04cb18a82103a657cac30686199c48286b9106132b61c48a2294fb185453e4cab8f062f6c5ad8c708f57039c3d582fe9953110c5394b9b8b162e6a653c51b0c9d329626086b89587079c5614935943a24d2651c205060e0bfa650c3071939026e2fb809b0bf1327e03f8a5d12ad32766078a5d149d326e1b885d70a0a195a303c1c7075600d630380349933) (ReplayFast.packedGroup 6 0xf442ba8621139a1ea43cf88eb0d16254c21f8595020226040178c5e8287037c2248615016629a43a1874d0d8a050c18b831313410ed632f866303ae18f4495430f83ae197c187883887070c0c60f430f8cbe198c0eb8a411255050e0c780b3028509fe49480cd1a11027e05c865f03ae236447f87f10386027c4fc8675170e09fc37c803b0d6a0e0a06fc66703ae197c06f888d006a245c48f830f044d037e32f81d71912075c32f86631256290441c80b306e2037c48b84b5044e18f41b188730b960c3c3978d0710b217142df8925184216040e2850f0f762a7c4ca430f896a197c33181d71256172c123c5bf048e0ba62d585c5124a2a7c47582a78afe18844a18984844f075c32f8663044718e449540df8cbe075c48b8c8903ae197c45283731172198c4958a4b1072000c4468343056e2b2449f879f101212d469480cd0c4218e42df85cb0b8a3084492850f0afe15d447580df1251003e19882c704a60da409a800f04460994134823d03960ed2111c087053e1a3a106c5cb1055075e1cd8397054e089c10683711a96199c44b80b9089200d424e86530a0a2da40668475058e03c451181d704461444458891b12aa2c0c48c893f0aea27b2111c0f1058e11d405c8449006a1274329850516d203340eb8a230ca2177411188b11236103c58185cb0de20ba4338843919d6238a111ca23058e2a5417e830104522f7418781ff044628dc2e58865080622ac0e58a67057215d434041d78ca2194c6348a9503ae13943d8832883af289c1878c69044608a432885dd0ca62e241748d4f0a42103c0be81d70f631ec41ae85a89a9f28dc5ee4b898bba172c2074897912e2272515cbd10d01225e11383710ca22a9444b422985fa0c04114830e854f12d41cd82a7044e0dc46a746c3819a1b0c310443d8c4e2682153c667054e0dc411383810fca083405c82c701e2194c3288a23190a146c2ee891b081e172c21e8a2b01f603341744a2b806a1ad43d389a58c4225542ba891885d30bf4180830f0452088c30042a786e20e04106889d162e0a9c197834114550a9e106837b06f20dc41c087e50ca61944511851f0bae179448d807f01020ba2113c663096a1fbc10680b9006a0b1c1b880f11aa60a9c41b8b89031e199c23a8449123a194c3288aa517ba111428285e10bba2da41e888fd019a0bf4180830f044e08a41118adf0c020dbc2d485c7083a0c9c49183f1116e269447442a78cc6354c25a837101e20a9c5c44d5587021ee26a9c6631146083469480d9171134a61cb84b5017233d41cd82729a2f0e0448a4cc9816613d44474b1791620dcc44e490185c634a416f47638b023324491467d86e6228a106cd170cfa08344b98d170cfa08341b88aa50ca21774626887e8b271d8c1804297893a292c40e8bf10d6a1e9c3108575162d08362c98a4106e2185424e84490ca614141068069073619c45b4879d01660ee2106c3710ca2033417e830106060a5c0db8a230419164e48080030b260dcc2104c7d8b7e18e2480ca4106e2194c3288aa50a0a000c44b849d06e603643cb88210eae1a2c5f848978bba313444b476396b2240233ecd170cc631f444544db92a61a6433e84db016e1d8c162850b0c521a7a6a8c5d70bc215944934c8f8b7a215c2c0892298fb198c63e86150fde127422483711aa220dc0c780b3191e0a4e5ee80770ca6194428285e116d203341494d518cc631f424e837101e20a9e3dc805f8c2a1fbc23a845517ba01dc03a81a3088a194c3288aa50a0a17742f088fd124e017c53b84d51a7e215c2be86210f3a19c458a80cd054d31f633188a30cc60dcc45b80d90fde12741b886530a0a1e5c3ab868b17e220dc1ab8c7d0371345e1b88b891a2e353e32885dd15ea35365528c7e9a2f345c5c44d4194822b8268bc3710ca619442ee851b18ff103c626c5cb0c712e263338663122a0dc463f41b183621e42578c1e917110e0e0b1838295bf10f41588d1693f3070c62689f90ce9085610a85648fbf10a46a04725893a11d43ef8adf15e1156e0b68d4c82c7058c2ad456b861e0bf2174c7e311e619f43928cf50df21ad43788971056e02e401a89ff01f60ba42b5856507ae0f126a6c16302d22da26a5c0b919ea12746a4c0d904e5351e22480d916d135160408bdc9a8724ec4be493d860624f26a0c42716f223c25eec6530ca214645ee429386020a4c17e4d3f943a34fa560c05f158128ae43582610f290a4e18189008373194419381b9052516a62d48a2a9a63009c0158230916720e441888350b4e20ba43bc82110ee2bb433a885f039625544594bf5810e34c45fa4d3f8096027269ec30319e534ee5f982e2971f13b42a88b8f0a9534e631a8466962316ac58885811879318e1a58c62999314fc3c883370dc9049e6648349024d34de2a2840e9a6b0d946664a1b8612165450d4c638686222a595cc6311f913b62768b2a83cf02f40f34d338b2a17fa698cc2904b632ea50dc04d143506d638580e7036934be18287409a5b0bbc17881f703ea268a695c93701f60e7c06b80870c960a743474d2983ba0c32693cc5508d12d8e01f8b62934b11244d28b028f5b11c43d683bc96c70ccc5b14aef838e160c5778d25838e0912691c9f510d5348615f87a29a3f031c1b282e296c70a7c5b18ab4957f2afc1e74d1d897a050268dc6890e76))) (q (q (ReplayFast.packedGroup 6 0x31342df831f081e0464107412b8256033c00d83b90f5226ac33a8b030c7a18e44108d0103962c3a095c01b149604ac06783270df2261c05c8383049d0a3e3138629051d093e31c845501e231341da8981074e332c288864f0bc217ac2f6824f07a214c401383f109a90ed631c85bf189a1f842078d4d14ba14440d1897c870711d428a864f0c72093c0058bd4864f0b1c58188768257033c00d8383064e003c095866715ea1a9444e412b949618e462685bf081e329c28d84e70bca194c09583928707207c67a894107710c9e31c8a4b189a16fc193840f033a1444552864f05320e4a193c639189a16fc20785111352193a067c0cf12e6033c00d881d0c721f2c62685bf10fe1444327824f8bca17b449d8536819f033c1278a3285bf16fc201424f9482006a115c61d172106c60ba8392819f06c400d8a4107721e7c37e87a90dde1a2c22a80cf0142093c413822b103225544198c7d0c7a18e439c81c505bd08ae550843f060625542ca82e1106619a40dd846505be13cc30083d104560fc216fc5ab0b9619b441588350a2213c2127c65f14820ee43cf86fd0f521b7c1278615064e206401f82df0c7a337c39c432786062554170883303761edc554424f8a4a22cc4aa88330f6e30a2067c6fd12a612d45208829104a0b7c02f8827049e000c40c88210eb616045978aa1105e1124209863d0c721ce42d585bf0b96071414f80cf1055093e21f82110b2a093c3348aa1105e26ec1d386390b9620ac552839114ba2874654804b19e10b7e58786388363197c00d8a41103e0ee43cf86fd0f3a25c429281b1105e22cc4ea85d712aa20cc40f861700be15d4413856309862d520d8ca4107721e744b5800f0f46000c15f882080bf15fc3db89848037006c331883700be1ee20b0c5650b421a6a02fc88b02c212d405c803501e2017c56486f10df224fc33889870f3e18840d884b50c4215cc3f782df11d210fc018893b029224542248981074e14dc282851908fe01fc1e0831780960fc216fc6ed047715fc58f405f857222dc1c4805f1a2d05864458035001e228c67a86a5127e24543cf84b50c4215cc0b081b1861e215a0b0c7ef0b4e249c37688e9087e0524018893a829310fc28a853881ef29745ee40f38986124205ac03d007234b2029c38905f5006e02980b50cc620dc1b0887102c21ee40a489150c2a112414f84b50fde003c22a80f100be0e3c52e801b1276111447c8a770c9a053c26a830f01e6188449187a9038a1c4c36f839f01ee08820b0c053016a198c42b82e5137a03c441b8bfd02c102de05b8b00831715cc2ba8b27128d05863f78c0d122a327c3dc87ef01bd03ce2e3858f0bed02d60078663106e228c1ab8361096a185c45b8871057e1ee405a88570286245422480d90f461c0c4b586cd0f3a120c31083c10ae615f41058926816b23ec3f688a311ae22dc33387b9057e185c25a8837001e197c0a1891508921e8c5a186ff0e12254c61386270c520a3c05380b50316065c28584db0eba08ec4f88125063502d60078837096a23ec3f688a311ae22dc3dc8143122a0afc5a185050f461c0c36680d90892185c241896b0f3a18842b981b10d6a1bfc333865f12da03fc151829d07ae136c4748161087e00c41c94053816a198c41b87b905ca0b7c0a48915096a1fbc078805f07220e3c1c48a5d127609fc029801b8fde0e3c49d8a5d0292245430a84b5001e0c3c31087a912fa1c4c1cf8615096a18843cf89530f521b7c3f78a5d0102112446b88fb0a22053c47e80f701e6087c58e82211302006c2a0895d03e2249a187c5850afa16044748927124613cc2f084e30b79014e222821105360a7c438805d14da027447e80530a222c4a0a4c7b90fde14540a4838085bf26f4608885684ff1024560424f981e0c0c3e24149871e350c52e40b5801e03c405a84750892127433187ef11f6235c41b88a318e603643dc8667029222dc15f8b430f46141437f870312d6254c35a86cd0f3a295431085730362309c3138629051e028412781851276281407f829907ae2c842ff424f92a223e417182df061a0774032815e83631fbc32b8a230bca249c49d8b8d1645052623a8c73106e1fbc224845502920e2c0cd893b12fa053e22285050a22193424086710f3a18842b98947191e17da0a4c8370fde0ca4193812903620b74171830d0f2205240a7824f00fe111453b8d3f09a9089e329838b1a86066a0ebc595128d05ee58984d50a6902d605a83110cc620dc48a87b902870e0428a87ef0c9e0a642ee8393127605ec47c84e711f902d65d480b50716198c3dc87ef106e24540cd80df8a2a350a05acd550cc62452007c397001d027e1b28382801f037c24e865f0cc6075c495837102862234007818f1a960e6445282270b5617342e285bf0b9621cc4928c210396136433a809f0df21bdc42c86b512c62fc4336827e801f075c32f80df0892127430a8143111a02e42ad88d90cc624ac47f87f11072089c2d583b506be0d9c45c887306ea2c0c15c86f90dee24fc35a898713a61e7c1cd89cf01f61bd42098621016a034c1ed800e8287037c0eb865f0c2a1274331892b06e20c3c0c780b3076a0d641b188b910e60dcc452814309ea247c4aa8639124a16ac1cc831310b216040e28621179a1ea40f4868b060203345f843138c2a127423a8d071252) (ReplayFast.packedGroup 6 0x25544928a410c0217fc2d5825900ae341c1028c190729096641c80b3123e03c403b807d0532069c1898b40809f0c0c475857f075609443dd872f037608142c5804e827f006c32f8663125618e432f8809114a199c48f8a411072313425a85bf184218f41ac88b9027e245c28782e884a315fc310879f0dfa017a10bc5fb0e5d065e39280d9089212d4007848116d22d0c3ab87510ce2065c16182c10d161c144a9879d01fa0bb44dd8b070c42005433783db042e336210ac07f033624e20bdc9b50c4105960018392829f228c1158914827f003c15f80d9138502d622186e68037006c05a87b9096a053c38787110cce24fc37e86b30fca2fc40668165027e288c2f08bad071e0e2452e88b11606221452288510e6a238c26e858908862a742fb886b0b56171448c8ab31571059605a84b50036053c38886b317e2199c3f287a10f7205ec44e85e1175a185c06c8621121e15cc29e8ca7156628742fc8c3b1995053e00d80b5096a1ee4059818f001e0e7c14d866711a623cc3f2814f027e288c2f0838f14ba193c26e80810a0a238c29e8639123217342e58ccb075615fc4358ca70f760a7448781cd037e112430a895d16d1053e00d818f0cce02d425a87b90166053c44e85e10c2e193c28286390b96332c6538d47121d04fe3dc813f0e22199c3d0891b0c26269209fc01b0f7202cc0c7800f073e199c479891b0c2608542d585cd0b8a21ac48c8083053a15d431087a90f3e1a2c36286fd17e20404336854b04b22fd40b2813e842b18e43dc417b816a1ee425a814f0e221e843338c81134a246a0a7c01b016a1ee425a818f001e0e7c3338c811236227431c88f30166063c2d585cd0b8a21ac48c8083053a15d431087a90f3e1a2c37e8bf10202152c06a8bf4816b053c6268383003604d405a814f042a313425a818f001e115407886dd07a205ec22283a5081e255428886390a6225f432785eb09aa02441da417b842a03dc03c81a702f63134288822998fa1caa10acc4d0a2a2cd4207838107120e4414b414f8036198c3f784b5016a02cc0c7800f07ae245430a80f700ea1114149814f195229c447489230afe276c5da414f801e006c0c780b5096a198c1eb89150c2a1fbc07b80750526111422482e5016604d449383d1045222dc1288215029e223c2b985ff0c9a0dba0a7c0b3096a198c48a8445001e063c30a807505260854187844909de13ec1b7864d029e17fc1cf857318721c421b7c445122a185425a845501e2193c0bd85310bd6024426a83f1074e26ec3a6895313561e7c5818621111615f42ba89bd10ae2524491414f8102185446b88fb0fda14440a788fd16ce035c2cc8b6510e10c3e2d585c7083a173c49188710aea020c4e6885711d2165418b4215888a198c48a8615096a02cc0c7800f08aa03c451b85fd0ae6175c32686210f3a1ea44b887130d1614c41cf810109aa165410a885685271fbc14d8a1d073e215c388830f1871094600d86630fde03dc22283d7122a185422484b50166063c14986531116141458182b90de21be449f89ff0ce2261c3cf802f19d6260431088e9074e15cc1f84229922a1fbc0788a8b07120a4c55286510ca62f7447e85e50a0a2da40668c690b2608a40ff8adf04a20dbc3cd43d78036169c33189270a2a12d455088e9079e1bb43d4868b150a2fc21dac46507e10a5e28a8978816b02d400d8a75064a313414b83b511360f5c45085e10c9e144421743d7912a12d400d80b3031e003c4aa8639113e16ac2e6857510ba188404187a90f3e1c4c34589530dfa0e7c5f8810113020a7406b8bf4876b006c53a8325189a0e0c25a801b001e0ed415f88b5115e03645f886af0d6a25ac11587a705da158431043b5896a006c059818f001e270c06a80d911e222bc48989550c7224442d585cd0aea21a431087990f3a1ea43cf896b0e261a2c37e82ef073e04042a5827917e90e962ee85bf0cd217f42b9829b0c42259c1cf42978036063c53a8325096a02cc0078297112a226c22489550c7a18e444f835d06b216ac42e8875039619d455486f912961ad44c3871108c60ec46954297989a0a5c1c1c5e10c9e15041d2429787060adc00188831112036414b43a58a22103a1c1c4b50036003c4e180d91226255431e891106ba0d642ba8869049e220a192c66314ea12d40078915114603645f886af0d6a25ac11587a705da0f0431081e90ae615845448926816b05fc05a424f83961a020bfc3810a2a193c14c85a7049e06c41c9814902fe1252127cc4d0a2a2cd41c0840f0257139c192863c816b006c09584530166063c0078663116e0afc46b88fb070227542d385e5124e06c405a814911d104ae22989d50bae169c25a801b0c2e198c49380cf10ae0c3c079c6210f3a25c449940cf87021fbc0cd84450b4e249c4ea85d7071a115450e80f3025623a426185950096033a095c617096a1bb42bd879d0f5225c4345856505ce2fc2079c8d711f6185c28a84b50166063c00789c3019a02d407988e8816b185c25a86ed0f3a1ea44b5868b016a0402067c60107ee155c5fb401b825628cc09584b5019e02e401a801b0c5611540788a4b08422c0c15c86f10df219c44c383a5049e1f7c333828f0f26243a127c0f108aa04ac25a80cf0036292c2108b030df2261c1d286f10e0e0ae431c80b90c56003c33388f3051e)) (q (ReplayFast.packedGroup 6 0xce40e582b9006a15e401985511a1e062c5a88037043610541d0803b03e207b45e383b30e2e1c6438d87150e3e17642b18427078a1a24672895d15620ddc090816e878f00fc57742138426333a1dac32f05960b4c15c80b1114e0d7c41143a58a0a2e5a1cec487079907be06c84490f3a19c424187970f521a2c4b582f30f4607ac0f981ef02da29f41e3803b17161c821cdc6170b0226444cf43978b0218821c1c0d90ce208ac3bb8c9b09090de60dd8a0304f10dbe22185fe86970ae40e5833905950d262c08550866f0bec51a8a5c864f12e4310432589762a1a189c4bd08d10c3e204840d0ba90ba62528620859314444be42b18afe12ec34041d383fe074a149ca590c41044e01a83ab095615fc31087bb0f3e1bf422e874681df03bc0894279919221840e2884284770dcc2dc414f829e303c006814f018e06cc170414f9482053c29f800d046f1fbc0aec6630fa9053e1498279029e30fc4ce83610562031c238823719fa08ec0ae414f829e0b0643082978cc621c20a7c2791a3a0c1418180c7052e198c4918857102a24542c0814f053e185425486210f521e7c36f86fd19c223a44ee83a70a9e277c2d584f3124d0ac62648140852f23344648843100216cc2c081c5118a185414b84a90c4227743b6879e852f231430a8581117a12ec5cf42938712266c54a8a9884ff299c2ba875484f31ee4646414f85ca06ec0e2814e84e70fdc1f7858907a10576099815c847701e40064237881215641de41e183c2164411b4231834a2d7a0ebc61518d9062e0e3822082f71294309817b0ee1053e4de82e0819f10ac3c685d880131ee411380f10cc61fbc43888a30462185c48a80d9095200244f2888b06160adc0a78837019e08ec21986210376072c3ce892312d6164461182f2829f063c05881d68013198c11889150952228c06c86170fda235c00780f1058e062c310879d0f52053c4b5868b068e0e741cb80ff01f61e8c00882c3058200220a7c66304622454451879d12d6053c0c7839b106e1e8c15f8272829f1ea434587130f3a25ac48a84a91146036430b87ed11ae03fc07d801104fe053c3d182ed073e33dc160827905461a4436881fb0786011213fc0110c2e1fbc47d837106f20dec13f883701460a4c1e98d450d1d0a4e48a80d90fda235c47d88e9007a1a0c34c867316920bcc0fa8a23124d062e11887ef0476132421f80cf0526248c0c58410847723a42bd823a8527132421f828f8a7a0f44651427f86e609ce45b8bf31335091e15f83730f4508c651c8aa113ad089e00782178cc6242a0ebc27312b506e625e8aae819f165421f84c9019d0636058895a829708145c241438396272a093c483090a137c28540df9a92256a067c0311441006e0e78bba801f003c32f80cf111a006c1a18839068221cc1988cb8819f003c00d865f019e22e419b81fd1255033e007865f019e20e400d834710e60d2c4fa892a819f2904007865f003624ac1a48430816f14745d5405b816e3362007c2470036016c00780cf116e0cd441b40cf86960cdc410400f8036016c5ed832f01e2198c4458837068e21c400780cf01be1ee2067c93d1115003e02d801b17b6198c41b834710e202cc44588d711f612d400780f11146185c067830d10ae1cb449185810c421e743d4879f12d625c43458953165e06345f88b25157603642578d51122a275448e40cf8f72016c33188a3106e12d40678bf10d6a1e9c1928aa10b4e23a43768926819f016c331883701b2033c48a40df871209841c086510bc2052a02dc01b065e016c09380df0cc61fbc3dc80f700ea068c158844504fe29b447e85110a6d037e3dc805b0036198c45b88a3057e185c25a800f01be215c0a18763122a065e31089770f45037e02d801b141a049c33188b711460afc25a832f001e07741ce8143122a03643d187030d6a253c07d405b8f72016c00d834518e22d6c02d801b068a1fbc05c84b5001e310c0cb839d01be085c48a419780b631bc00d405b80b61e0400d405b8f72016c0cb826b0cc61e420cbc01b05260cbc078800d18920e2418689c880b7006c22a80f1051e016c26a8595032e09ac0ee82af1a6200320cbc32f03720a4c0cd82270c9a075a02dc01b051e04d4197829704a609ac49e81dd0592280c157805b14ea02840068197004e00ac28282310c9e17c42984297865e06e41c58293127629dc0cd42938016334c3f7428f84220cbc28a89b3044e2cd400587ef0e560d240ec86e113c109662df8864848f07f400d421781b2271206fc19b0716037a09fc51b0921018e61d840e809f00d425a857f07561884031879e8037006c007865f0cc624ac027888d017204fc41c818f042e21643258a0910e5085e00d865f009e223401a8667123e198c49584b50fe62554492825111d610fc2ca850110e6072c33a893f0f3e18842ba8c74827f006c32f804f111a00d4333891f0172198c49584b511b223fc09a8a4b027e22e4193891705721be44d58449130e0a3c351413f989a091c31c404f8cbe006c331892b096a1fcc007804f10b2290431e883906c6063c439829f073e1c443d08955124a160410b8620809f197c00d8663125612d400780f10cce247c4aa8a41124a20e40c780b3027e013c1e9843f0b2a18f412c829b073e1c4435987a117e2033452289290e5e29ba12cc3590606) (ReplayFast.packedGroup 6 0x3da0a5c14b01ed015e2ae805689e7342407b44f1948a03da271cd0701ed0fa62ae83e889bf17ec07b44dd97c603da26dc68d01ed12be65480f689572e6c07b4495926a03da243cbd701ed0a362ae828c8903137407b420b841603da231ca2301ed11765d680f688a72cfc07b443994e603da20ac56f01ed080610080f687970f2c07b43d18bc603da1e7c5db01ed0e1e2b680f68703150c07b4205840a03da13fc58b01ed08de2c680f6845315742cb415d8b1203da0a8c57101ed04ce2f080f680f715742a340798a8203da039c55d07a100b62ae83ce8057161c07b400b801608da014c97103ad009e15b8993039630da005cc7d0016118c3f9400b80560b9403d807900161ab433387e5004e1f2c31e8c4d06b21cac1c98aa4804f002c356802b12aa1fa409987610686009c3e28581131a071c635402780161ab44aa87e9004e28244f04027801604cc3b083430cce1f94321802b0c2e00b401481cb028624fc3cf80730f7e009c3eb857f0c42125c0a84027805a009c4f14073801604cc3b0834300560adc33387e500f601e4039800f056218bc06487d68267002c099845c82b302e40e58a10826704cc0ae863d0fdd04ce005813306be114c3564133846e00ac00586e5057e056409980a10c2e0b9403d807906ca1ab41c987cb0cbe0dcc4fe87370de224fc1c08955144625ac3cf87e104fe1e8c31087bf093628ea0acc02b00f601e4039800b03421e2c356800f0cbe198c114862f0fde1f2431e8a4b0192255419783650dca1f5c3f487cb057e1052099c07900e60564205840d02ba1fbc2e1806502be055c1af813282b305643ea82298cc62bb43f7415980560b9403d8079004e002c01487c902b21b9435683930cbe198c19987370fde0e044aa8a2314821fa413f87cb039610cc24b810f135905663ea86630fde056460d85cb0e55054625283868057002c01587950cce1ab2015c00b02a21dec3e7802b00521ab400787bf169e1f2c00581510ef61f3c11b84630d5a003c3df8737087201cc6268ca10f8a08a427189550c7217843f485ab189603da231c65f0fa90546005815108bb1e5433387d482a308dc21c831100161ab432f8737019218e431e8955189a16fc1de872b08e2144455284e702a204da229c6630fdd10e63e7807b00f201cc015800b00521f4463487f30cbe1ab207bc0f71195104e2588aa281ef320c31c80f71926246c3f585bf0b96103c209851109c617942f686bb0a6d10c62f289d4848b0a642f4417f896a02e401a8325009e0eac3cf89531a720a9a07bc8cb1906232c218881301ee222412287a9135605fc45a8a4b0c7a20d41ae8955016221bc1eb8920848b197c21c417f81ee222440989eb048a20d4576895502fd10e6649891b01ee22244098035019225544738325124110c64848813001e232a217c4bf09210eee1dd84708037006c3994421898e296a19ec2b9067a0b2a20fc57f17a20ac220bc2b9082b072c1584313888601dc2ca85ff0b4602d2164c4c108d906d61c4835f1452194c61881b5059105fe43781cb124103de07b817f0006249a0bfc663119503de4658663124e1edc46580f7114222d433189270c2e324c48d83131212003c4098b3b1242197c494817f189a0f44489849b0c7216fc2078511082a18843cf86fd082e26144734417899e167220ac5810afe215468688e68627232c3318927062625544904313919603dc4508663124e0dcc15f8417018a204c20a879d12d61e8c48984bd0625105649380f71142232c30b8414882f232c07b88a10cc6249c30b8373057e2f9448989b910261e8c4b5879d082b0c9432f80c911cd0b260be8520830f160419341278d3a29f43af812681ab03540c380fa83d713f42db41ad83d606b207bc8cb082e24240078813082a324c48d87eb083e313407b81a5059231f4207441f9906232a20bc8cb190610540a78c93123618f431c83590b961694207851112f62a9220ac9290cbe232a209c65f125102fe2d580be845b0c1c0ff822d19410c4e3f5800d062614fc49043138626104c2a48b6088272a7c2878c7d18a91046240847f01a625ba1c1c6130af60f0c1c140a5814a33ea201c04d0b1a08ca109c4e511b9058e20f83be810b29fc2568ab68027036405c82b7006a1d0c3a6896b0ce226ac3458c4105e6295416780fd01f6058c1408b9500260214347807107861b5410940e185e60bbc0b480e081d7040c07543db806a185444143d786822dba1e3c96515d1082646288431002232c46484a9010505be23483b71a6d03262648639189a16fc207846d0142132431e843f0c720cbc2e685ab0a6225542888469124a21cc1d380c9114a05bc44681cb056e154c168416f899210fc29885110192229431c85cd10e6143c48b87f30c7a14ec0b7832f030a05dc062835905ae0b6440b88cf082222e44b68077053e2fa442c40c9899218e42e6843f0a621444439850f122e255449287f30b5614ec0bb863d0192031416b82d9001a205c67982090952216404189288193132423483a70c72173421f85310a2221cc4aa89250fe6028431e853b02de0cbc2d5888d0396032442c858105a625945d940c9899210fc29d853102ee0f1c18380c8878f165450e89b7009a03220b7c15508d904862da8269082e153a01bc29f078e003c1a586f712c61a1437889711296))))) (q (q (q (ReplayFast.packedGroup 6 0x25c424444af894a1552244c4270856158a229c29b0d81110e2a2800c880b181c45b401b803610121ccc2b90d010e4e2a38c1d0f390c460238ca085eb16545f5427d8912139a13bc30305c1090e3d7895306a613f4285414f981619b2015c14f005507c6183814b092a01341e64189869e16cc013414f918e18ac3dc411b81c62f82015c8c70056221448e8d230236263a090c9e70c41046e08d885100562214090889d15aa053c4188189101e0c14121879503e2184c30a84dd01ce243a0f8c905101e0c141a381c50b020a7c0f8821b179a1b6c4978a7f0e221d041b8838f07220e7c6168185084107c6482880f068e07142c0829f0fc623cc0f48b4f01ce243c49782770c4214143d4879f0e261b7c37e82210b02194c327813306e2157450f81f1073e020456142778c2a126c3108bcd0f3a07a43388c25169d090e090889d005622140c4880f03530c1406281a905c107562608a56835306cc00641898242227456a814f10620d1c48e811b10a20a7c0788ae103120e7c1b884630ca618e42d585cb0106332c28d89308313046c42881c50b02247438786fd15b1053e0158885123a31640a7880f001e2412093c1330c9d048648e802b110a110c0158885123a04844078d410242203c08d88510b02090c23a829f057e07141b982f505ca2d8c32f88e308a6247c0ae820a8243046c428829f057e07141b982f506660c4430b82e50b0200ac442891d0fc6234c4798b5f08c611744a8839304ee09f41b2883103120bc406681a90c42125c093802f04421b5c36c86db0e0e1ba437e8711024106a619981c5053e1e743d4879f0e0e1c4c37786fd0241062619981c5053e1bfc4b586e90e121bf4386812182422d441cf818903262704314811f063d049e1b281a9021e0b5c08a411b805622145fd802b110a046c18488c705c21e5432f891f024e32844fb822d008e041c2b84127823600ac442830905c203144828795113a185c29f8919024e16540268cd4824f24744718a7f04a1046e4c7880f005622141cc8303113a075448780d91262185c463891d0fc623cc32f891f04fa0d641b1836511622c5c435883115c2091c62782430e060a8c14e85750afe1b3409981270c9e046c2828696890309fc0a8445b8aea137a13ec63d123907563ca88c7101e003c482802b110a24740ea8d1f123a00ac442827d0887000c458427d918e0c4432f827d123d0e664638ad5123a00ac44287950b760d941ac827d1696231c4aa891911622274121833b8aea0e0213ec91d0c72172c1078cca8487185c407890f126222a412342379456153c24b8b6c841f146c10781370ca504fe0db82fa805700ac46340f785720cec165402b8056247426f8a0910d60d044aa8919039615d431c85ab1456125c5e0402b923a231c0158851027e18e411b8243125e16ac48280350cbe247c2e685c510d6246407b81cb116228ac554857511c6118c22e819b0ada12ba121c5ab120a197c48f800f101e090c16686f712c6173443585c50b96332c48c8ca7039619b40994237918e0d0c1a08831046e21aa121c2b70572227445883890e1504fe48e813f0c7106d6099827f013504fe48280bd106200ac42888c7123a171448c81b5027d08de576891c836b03dc576886a81ef16ac48280350cbe247c0e5834b15521bc437b88e30ce2258c33682370b9604cc231845d0c9e15b42828481052a05442df840f194e0f04229892f16f100ae48e8905005602f441880f7027f292c45840f7920a0844463865f123e0ae4198895512322acc0e38d250d021bdc53f845b12c62ecc4ef85ab010b0574099809a8057247401581c70386246443585d10c7100ae48288c7123a00ac3d489ab13fa079c1698a83116100ae4828035118e197c48f800f101e1694310892f005628444fe81e7113a22c441881b501ed00ae01a88c70cbe247c2d2862114fe126c2588497001e1f8c47986f10dee25ac4b8802b123204fc2b7889d0b320214231413f92c61a1440780350102110c024813f02ba19b44ef8b2d0b560e9c1f783c10ac6175c13e859b0bfa176414d878918ba062a09fc74f08a60fd2015c035118e197c48f85a50c4229fc24b800f101e00ac2e28a51013617741cc889d01ce15bc09f84430092103c12183f687330adc53c81f3073229aa04dc6510c9e17e404d818303360a2c2ae83928b4b084452945a38f5226ac628459d869a2dba2ccc6f712c61a14378896b13be0ec40b4402b8056163c5214085892e0dc436780cd0109165e071807e8b270314164427b8786186452a8c13185105a60f982b7006a0bcc53c81690d0e230413d808718ad0cde130800c8017002c19b4215801608522c8c00b1a2916360058d3e8b17002c69e45898016344a2c3c00b17d115e60058cf28ae3002c65b44df8016137a24ac00b092915be0058c848903002c240456d801628722b0c00b140915760058a5c8337002c0cd455b80162a72223c00b088d156600586ba8aaf002c4b4407f801601fa2a3c4a50dd5150e0e28aa88a8312d4310453d869a316a20bc339082d14e62be8a5e862f165422183168a3b02c4168c35112b50036005800c800f13f405e8351000e0b4437c894b130e1ecc285c9bf0c6d001e305860d000d09162ae82448627157418941b58aba06d207bccad01ed13ee65880f68413157410444038806) (q (ReplayFast.packedGroup 6 0x202c00488df120e15d430986d910ce0a6c2b688c3044e083c0cc8667087e146410d86210f521c4c55e839e8437125c254802b1206158434b4199830a066421f85190a6d083e19983470d3a22b20c9c2b3062503ae648800911be1b64433843f1186197c48680eb030a067c0d2807f0bca064c4268663121618f41ac88ad0f3222642ae86508327165401840eb8012237c049c43f00f7133c29d40218f521e7c36f86fd16ae0882004c8c300f6226448386d910ce024c42680211016002448581930c79008601089030cbe2434483807b11320f4c01686d910ce024c4268667098a1454247853518ee03aa049c5750c2607140f98ae7053e14e410d83d501261b5a0c9c613064a1ea4389879d12d615d4468832f06ca0d6441688ad031e007415f837307fa0a8c2b740098c56196c004890c80f7184c48386d910ce01ec181830511862134405803f064a101c66f407b9186198c03d416783d21aaa03dc0211206242c344890d00f60d941ac8639041e1aca03dc2dd0c7616fc03d40219186008434489070db2219c0c9890d078612941e985750c261f6c0bd853303d21e7402982ff05f61c1c3388971115a03341b8855d0ac60ccc65a848301020a0c3068609063e0c740b3823f019d064e18183050a66213440587a9007e1b7c66f40218042047e344890c8043241c44c811f109a15d436c88670a661e743d4879f12d60e0c38986fd1016230c331890b199a0d644568021039a0eb42a840218c26234419982bf06e6198c178890b01ba34d4010882d03260a8c1fe411f83e605ea08ec11d023e1782370c3d102660e520eec1dd0606081413f82af045d1a6e1c8869a8dbb10fc46f46d98db21b1c48546db826612aa36ccb770d8e173448546cd8cbe2432363c66311851b062ad85fc8d77125c25481e30972240c21f850f0a611ace2e58cc48bf310fc1fa45df8876111403f88ef0bbe16fc2fc46af8a2a1232352c44500551a76525882c8d37146432946998bda193a2dcc5950b711a5e28a86528d1f1464326856d0bfd1a3629f877a8d13197c461411b80ea046a341c4dd0e6d19e623b82f28cd314ec32ac43b16a5192e30a8917006a223440483050f5518de32c862f8cc6233a0b9c3cb175e05740b9453d8be22434303853d10722bb4525863d10e622e4197895503860ae449285810d01181e078849709721f64254843f122e17ee31c85310b7e143c2aa453d806a14f449f879f13de188229ec0b10a7a27ac58888730c8222e22f8c00f119d17a630984de80d71444207401b80d6006a0b4c06b02d1004e03580128bc701ac5c745e180d625322edc06b1a3515be035856e8ba301ac5a6437d80d60df22e3c06b1381142603585088b6f01ac33c41df80d6077a2d3c06b0d3101c603580708b4b01ac34141d180d60742285c06b134500860358020891301ac347447f817228642a04447887614ea214c2e703ad109e22083ee884b1fe40078860880305c427341098f3a1502075c10901d60b821ffc4470a610fe61e584c307d9089621f83ec837317fc112815082e710fc264850f079601e4633406b80d623ec33188be81930c245bf409992e2169a037c43b0a6101b629a80990a6101ae45f8429084e01ac28a865f11fd01ae21481b9084e137c064887d0a6a14c404c843f005a123c0b9806b028211b406281a680d710a40dc8531087e236c26f861308020ffc1fc806f00da01ac47684b1084a16da0dcc8bf0852109c26284bd0371109e21384298cce22fa213c8f1091222fc26f86190852109c28588ed001e112424d880708fe1d4c36485a511b6170e21f84cf0a61142e28585c28b7b16f429845c38a6218e42dec43f0b8a2d82285c4df0992236c2bd850a8b6f18e42e287e68913122447f865f117d1226288851911e216dc46d85bd0912137c064887d092e126c25488ed04ae201a244c4df0c3210a421384890ef21df437e86cd16f223b4264892d0c7211a45be88f68b7b137c2b9857d0aea212416f856d0b7310fc30044898912137a2dbc4df0af623c4285c50b0b4f1e7429945a589be15ec30c84888a171864285459b899611b22ccc515152116361e885fe8adf186c6964383894e0e0a004c2110011052630c8148835b06fc0d64559804631e22aac4c91a4d151e30c85548a6718642a3417b8aee05ea292c0750b19050e1a0814289a3149426844d38a4a134a26bc52509ad10b6292842c8a431494290402b8a6600aa29bc537005514d629a802a8a6314c4015453b8a7600aa0d2c1a5005506760ce802a833f067c015450f8a1e00aa296c52d005512f625e802a898b131401544c3898600aa267c4cf005514ae295802a8a5f14bc0154445888a00aa220c441005510fe21f802a8a2f145c01545198a3200aa289c51300551446288802a8a2b1454015443b887600aa0d0c1a10055068e0d1802a8997132c01544c9899200aa1e7c3cf0ca906e60dc88068863161425d803f07c21b1c310442b931a2bac5bd44258856109c212857707561c9a0dcc00f11d905262578a590a8d032601a855711ee15d424489710f3a22fc33186670cbe188447d802b11fe05240dc88ed0192313446d8bd90add06e6007849b100e23c42188558829323fc0dc88db01920524476849b11e115c61a6899283731bb42a388ed037223c22b7c54711e1151625d86ea8a17) (ReplayFast.packedGroup 6 0x197c48b45998cce13142cc468d83a61da232dc6670b3501ae30982cd127e199c331879f122a18843768497120618e42e585bf00d616f230fc2830ab108b611682b31941181e25e86ae8be306940cf807e8363131434b864f00da06c429a45df84a60da22ddc64f0ca606c62ae819b053206c22a9c1a5088200aa05fc0bf0c7114f629b8535087e1352280c4c9087e14ea24ac4cf1519123e3ce845392e2330a205c43f0bed100e1ac88a687fb16ec00643d5839616cc20f408b811e022c1f843bf875e1782198c1c9159d09de01a89f280f710fc0d0807a8447233c52080eb1119080607588ce828302c41a8803509fa12d437d854081930f2c48b409f96d618bc49588cf0192205c007890d0282027c41c818f0606307c197860717fe09dc050800d03fe114c0a088cf0192205c007890d0a92199c317892b17fe00340ff8303045e16545b084bd02820c0c06489450e6d05064048201114a03244678141044622e4001828d8c5e24aa111c817121a198c495863d05ae199c4aa892508da132425e88eb122e0c944bb824683c312f42364141919e0784331892b0402243431e86390282032423682d912aa16fc5b086670aaa10fc298853b0a26069c03b858683c3078445c8663044507860648817114a08044868667097a245c06c84c911d6125c40482470e0625ac35a879d0cc624ac5208839031e313c07f829b005e078419289248447000c4954201819217c440b40cb87860eac3ce879f0f4e19c44b886fd0d9633ac52a87710ac6019c0b582830196033a064c0c9121a2ca419888eb009a080424b849b095a245c2ca8421087e0fd41e58bf7077e102c1464201866223ac111874912c60ff41ea8a1b10e608040268b29124a032421083a70a9616cc232892a84470cc4475804d04460e9c20183d50843165421f83f684631084073823113b1100e19888eb07fb133c1eac667119d088e19888eb0446080659489250aea0f54100873687ab2ca4492857506122ffc2014237840a306424a4223866223ac1118b29124a152c11b8b9c844708dc1ea8839173a088a1eacb29124a293c43985b312560d945ae422396522494064890d11b21fc4111845f08ce112c22684590176085c50d8872842f16d42d78216844716ac064890d09fa088a198c0c9121a2ca4492833100bf1e7c37e862f00be24aa198c237165224942bf80c9121a12c431042378612184c30a8809040a1aac48b422592a61bf422f84670896113405d8459042f06fc2f041678afe2b92064cbff019103ae331892b044a059c07588590cc624ac3338217121a003c40b833111d6133c11b43318cce198c4958167042e243401a857f075618843d4879f13561bf464c88730b9a2bb431f883906ba02f44fe8bbc846f243421f8595009a14041fb8873074e072c29d819f046206842b6807f107217fc05e83d10aea1eea10bc63d0c720cbc2d585cd10e6072c515857f11d61324236846901420e9c2a982d282cf03ac42c86631256199c24b8a65124a059c0e58873055e17342dc88eb09622d8448641678c3e125c07588590cc624ac33380350522243400784b10936205c4758917087e1654026850107ee0fd443983a707820f2c1a089df0ed6282c4b888a50ace0c1c0b340eb8cc624ac4f78217092e08dc532892501d62434148c63d065e2f02075c4df14ca249433386631256085c11b853d102e287c24d8b41034220e40f386f712c603aa10bc6631256085c11bc1c70449085e331892b13de137c10b822592aa249210bc0350c421e7c37e8663125603ae3db866c813718e42d58236810b16ac04d890b12c2021204dc11f110218ac5308085823e220444c890d08562bdc3ee4037915a00dc3338217023e220419882b90d9a047c440813301d6193c42685150a22240c59e86b3120e0a4404281c70136237a01bc11f110222b419882b9006a199c331890b006e0ff4433848f0bae255448385750696072c37886810de625c424b83a70ac60f041ea88df0b2a0892247c0370cbe2434331890b0cce123c32785110a321acc2b685fc891f0ff4433865f0cc6242c33388ad023e2204198843f11be15ec21f88df088a243408f88810c9e194428a855d12aa240c44c8907094a11760e58432872715ec1c943fd8cc62824485409b894a1a0201bc6631216255445686670cbe198c485884d006e04d42be890d023e220419882b9006a241c0e38d2500661a0437986f10b560e9c4b883fd10ce117446f822907aa2d1c04d445d892e10fc29885150a32240c03986c109520fbc2f28c2d10150ff608f8881115a0cc415c80330b56094c1b4863e862710fc1f740378afa047c4408331057220b4576895510ce241c53d86bf053e00dc34086f30dee202c24b86850342062c29d83d90db9089e0d1807e84370d6431d411f8d1a047a107c511024d047e363811e8333049c22e8520823f324448580091186197c48681270a221acc31c40eb84fe118c093845d0a221a3c2b685de8013230c33386d910ce047c46180eb1016241c00488df0cbe24340cc89030952020c2d585b30c72242a0ccc43f09861454298411f9186199c08f80eb1016213411381990012237c2ca89070aea184c21f85b90c7a17fc35983590bae144429886bb115a130c31089030f3a25ac4b882470aca22640f483030015066608f884d01d6))) (q (q (ReplayFast.packedGroup 6 0x21e44aa88c9039600d414b847108da0e9c1f58497099a20040c3822d108615b421c429786be229c1b288790f5226ac1a583bb11910a0610484de84e719fc3a8424f9186002c31e824f04e62004061859a84e7002c31e836510f20d7c13988a6849f0d9443c835f114e0cbc127880104e7105c4aa88c8849f0ae465288c5093e2554464857f049d09660e5854e835312ec153417d89ca05f4290400b801621820c6c553033501ae1bd82f08017199c331865f10e221cc005886700d6063431c400b8cc621c433381a910be197c439800b10ba1094525881b04e60cbc6598cc10dee258c4aa886d050216ac12c8c350a22170c43142818cc618e443841a9852e199c0d4895510da18e412c85110502219c0c6c18d0b7a13244314281824e15d4321800b10ba185c3e38425036221a4039849b0c421e74065896b10c608ec086883a84e7198c31e8870845b15d45ce89de831b002c42e822d0ff2185c671886d064a1ea44d5827310be063431e42738016217411687f90c2e338c43683250f3a25ac1e982c110d20a0413942c180162174123886084e712f45b0418d865e32cc0c68d00845b08b44aa886d045a0f4c2a482730503199c430427389962d82116c8710cc2002c42e8617050221b4160822d0afe188463887a9135609cc4ad42c190b60b04438428190e20a0442d82c184ae1984265428190e20a0443482c10cc2166a160c00b10ba0284061881b06a2256c49f879f0a662cf2140cce309820f4c5a983d3045a21b42bf828110e21304330843b0cc21964160853085031304005885d0c2e0b242348b530142031420e885b0c421ea44d5896112b508b61e98497045a21c44aa8b6083f725ac15b80d90f460e0c13b828103f50b0e22680179a16178a008c011002e0872160c51510e50a3e30b857d01e509ee1618afe822b112426780770092045446a811684e7132c5c0406b80d618e20dbc1e90aca08120b7c4bd08d1002e0db800b10c208b4438865f0cce03ac31c838902dd07e62b18567050607e2118c17b0c3e0e4a116c66310c107660dd8578836f002c16388610582197c33380eb0c7a18e41b482590a22193c27385ed029a14da0b7c65300d7144412c400b90c20a5c42d806b10ce2184005816f0353197c439416f82de06a43fc416f82de03c40d9c63d0c72003429f81b715c60b5c3d6416f99fe00b433386068017002c3098cfe80170b0442d806b10ce21840ec800b0c7a0b5c3338206827f10fc298400b90ce002c41d87f911ea206c0d982e1193a0284006813f031e0e040db857d0d860bfa09fc497097212a4434813f02de04dc28784e6836706cc4f0400b860600340ff865f001621ca103c4c908d907c621f84c9051d07660d4885a80d7216c035842510c2197c43981d9071e157433384cf0be2110429d41d9884a0c1417d81b713c101ae42d81d910761094430865f10e601ac430865f10e6076441d8425060a27840f8886901ce1374016859883e3278417080a110c6161425886150892048429f8cbc83b3109443082110cbe21cc0ec822d13c1004e0098c6083cb1524531816883b712f4246401b8b5a16c400d4179893a16cc60a412382f2139a08dc5130a6d04362ca85f8820f144429b406b837606a4182886703b621b42c0806b0d560bec17f88690aba033430a849b0c42199c3ce81a50ce2111458a8505024e00ac50f84cf10c501ae0ed81e4805300a40d4890c805300a45b54051860a131452b40298cce00a442c810700a21604182864b023623ac0918917093618843ce879f0ce204341d3811500d60c1417d82070e6d01ae091830500d607c417f810505c107c621f8272822b01fc61681a5084e04541e08a8e80d70bdc14a807f185a01aa091c3051a5e1aac11882951859046e18284b107562a8c3cf8953021a245c69786ab14ae0a5405080c1072a119c41c8c9d09fa24aa086c953060a301c4dd4051821a199c2628051122d043608688ea820f216408388eb021a216408388eb037616042a484550cce192c08d80cd01ce245c24d86210f3a1ea43cf86710dbe1bf452a8123078200bc1f9815d035f277c1d38312823706bc39b40e38c2a038a083c3ab03761604258864b01c72b6c5514051860a0b8439b80a1020e0bfc57884dc8053197c1828a4901c600a448680c505fa05d4028810d022100a618280e305fa199c0718b4f060a2924071868303d2060c0ba81f111d6046c37684c50f3a00a448b41f1899e10fc015410d8cce133a04ec66706420694023807505aa0c4432f888d00a62204224888708ea0c1c0f8856d088a01cc30c809d02c60c5c43d84990aee0f0c346869d021a0334241827b0ea616ac36486b68d3b0c1c0838bee8d1b069429d43118cce196c188810306421114265853a86231a3433384cb060e0c444ec81148d1b011c19045f9809a133c2fc43218cbe2234183855d0dc50c6e18d860b0641014e50780528623011c035c1a50229014e3b4806b0d3a231418381ff00a61a34457833310d101ae34e88c5060e3254488806b074e00340ff831100a622bc26f85750f0a06ec60186f3110501ae357859511c23254488827f0ae61a7446283070ed207fc11680530376300c457888305721bcc03586810756028424b846b12051a3634e83070622306434646af8ed21a746508047060e0acc516469d918a) (ReplayFast.packedGroup 6 0x126c079408585ca2dec147877909361bf400a808515d10096012863b02d225544884169865e2dec215877f11061c141ac88c5047622ba012c5ab0b8a1734038891080130a3c25086670012231200ac11f110100262ab865d051e12b41728015120e00244408b7b010a311c3bc4015851e198433384a1096e15f430b8169019a096c01283a3078a1c8400a82ff8e021b2466140158cce07cc2be861705e626645a4877f0ef2232436f86fd0392087400a89de84b707cc2b4877f0e0a0bcc13b82bf10f2063646684030c7905a614786610cce12dc24b80d103e615f430b8a810ad21dfc3bc87050dbe1bf446480f10afa06343e9816910f106362be80c508de0e9c4ef854b038a16ac0058b77119905a60f98c2b038e0046008816881a3155c06840f58afa185c5e540d185fe07cc2be861706c60eec22986d70f3a15041ee8497097612a412d8b7b0efe1c140c6811f11a22204068827701ea30aa0c6c57d0c2e114c3ce836305fe0eec2a083dd092e12ec254825b0ed61bc40c689150c7216ac2e68070831b063425d88e9087e125c29885151256197c466418d8afa05bc0f083a70142277c2a5899f038a16ac0c68b770015096e491890711ca096c48843dd8afa185c31043bb8afa185c247832686c70bfc3318661051e125c25d84a90c6e0cc646288bd01f3145409f40d18662034401283c50e422d2433782f3037a03e410e4345868a10ac33188c8868b0d1431883630ed62ba4464436392e20cce5bd88c885ff200451882ff10290c6e1b1800a85ff199c0a542558a1e14d20dac53500da16ea0a5c137102e197c40041378c7a18e42e585bf081e144412a88010a62041c0938955036a04dc3fe814b0ca620142ae84c9098602440398bf884ab172c2df840f0a221a620dac6390b9616fc2f5840f0a22193a09bc65f102e06d43338136836b199c2e288110b7e172c20785ab0cbe205c30b8511024e15d41dd879f0dfa30d440281b5087e061408341b58b8a20442e6800b0b7e172c20785ab065e200432f88170cce144409b8127004e1ed43fd87f706ca0d643fa81b50ffd04de2df85cb081e202c2e288110b9a002c2d5832f0c2e144409385bd09ce009c26482ff0ff620141c9836506b2175c09b8656836b200419982bf06e6197c40b86170f7a200c33381b50a2215d41dd879d0f521e7c4b587070e261bf4177839f0cda152c0fa81cd04aa0ebc18e831b0c4e04721ddc6210dda125c09f8804836b200432f881708c6049c13f868f0a2206d420d84fa866f0d5419b43ad87ee130c0394383812200aa0a5ca31102a2004333814b0ff618e42df85cb081e14445208653000604dc273414b946220540a589551021052e51888151002199c1e9814b005a15ec1c183ab101618e4303863d0b5617343e0832f1456072c005438394622054400866702960e0c1caca0900150e0e1e9802d0396008c50f880d0c0e202a0a5ca3f07a60e0c40083950f822cf41e68811029615fc3fb86210f3e1bf431c85ab0b9a2ae400543958cce0e521d4c98900150e8628a8656872b145409343838c262b121bdc90100150da624b853b0a02195219dc9f500150c865b6854a86270a6c14f82f78c02172400542dd95360b72161c61319a107e621f81f8836314540d8409d813a21d214ec0d9093a03f2149c61b17250a0e331887883f317c4015418d892e12e42548883096a220425d887b02d607e40c6425b887e17ea0fcc88308d20f942fd418d891a143c221855482db11a428a848d07ca14c20b5c8790cc6222a06bc58309660eac4a986fd165e035a0a4c9530dfa2cbc16140d78586117a067c55d05f502660c6865280e325d40054067887e153c33683a702ba0fe2020c9eb1779008e2528613004607341164023894a184c1168099078612942bf802300ce1b2c3d3853280471dc41e1857f0c26158c14181bf094a199c31083c3094a184c2bf879d0f3e1e9c33889710dfa1b2c68785630a960f7466b85b50ba20bdc2ed401f8cce15fc14f829d004607340df825b0a661e7c37e854b0afe184c299879d12e2343c3b887a70d9619c44b583c3094a0e841d48071003e0f842ed80cf086e05b40b58cf70e79007e2bf84a50a661e74338897107421dc403883c30c26158c4b5801f0082033c06b859f0852120a06bc60d08a211ec33982f106f61692067c3c3094a184c257848508a219cc06e85a48083007c1d483a107861294309857f0ba2010455881488083007c34986730082034c149848280470a7414f83c3094a184c2bf832107420ea41d683130cbe18840bd83930f3a1e7c3d380230ce21bf4365866d07c216bc19d85d9019e01043c380d70a0e07e206bc3c30a8e121422780d70b8d0cee2d783a907421a4434981f91562113c2a34321894a184c1164313853a129433386130afe0ea421b873b0e3e197c31083930f3e176437e85af0cd90c463ce89711a1e197c06542ff901612f440641f98b5e16d40ef40718c260f0c2b182831a1e07e42ac86d508a201c417bc48302d612ba142c28519b908962da85af12a615fc1d587cd04490b5622584ef08bd089e0ce8226858300d420942978d52038205bc00b049e230c31e88bd016e132423680b702aa140205bc36510f20cbc4aa8639119216ac0e580b701861ab440084b9067628aa05bc65d119e18e458c80b706ca)) (q (ReplayFast.packedGroup 6 0x1a8c180829b057a0a2c0c5866f04921a44040804287770fa43b740dd82ba0f2c30083f5053603721dcc9410b390e5e05e80350b3a24fc3cf845b0c41045e0e588bd0afe2f22024c0290cbe083408b84ad09620122100c035072d045e014865d041a197c01a807b117a15fc31083ab0afe072c56d4111817a1672064c1a10419030e061820c80b30d0402c40b78afe117204fc26b0419017e525820c80b30d3405b820c808f17c408b8111008e165a014c02904022232014cb29119e0164492809f10b20324475802910120ee4258805f15450ee648680c50cb50dde2d985428193233c064866307b9032604f892506ee243400788170052202445288590b02071414f8667099e10fc1dc87750dfa1b7c3cf8687044218840ae802f093603241fa43b9924a0ddc48686631256003c40b8667099e027c42c829f038a00a440488a50b020ee434287a50c42126c48b87b700cd0ee621f868704420574017846507ed0dde1bb805980b2205a1bbc66705bd0dd640a89151a4222da1b7c575026503de5de81c701ed0a662ca836e841b208c52688230cce137c3098823053220b433188370c720c34106882f0a2216f4264882716e20e4a186c607097a05b4016420d8c7216fc10642f98c520efc2a8429989be208c33382990b56208c1dc879f0dfa197c41c855f106e003c3fa85bf0b962c3c4158c290a22170c41342998abe18e441b411589361a6c3cf89530f3a19c408a828d0aba2d6432982f90a0a3092146c79f12a61e74338811500fd09a614c85f084a70854207405980b20a32111c53b0a6e143c26a405980b2088c41c818f119d034e18682528147034c05180fa80b30a341f083bb10720804446809f10b223643f8800312aa18e431e88b9124a16ac2e585bf065e233c0e28c2109b201643ba826399d2137a02cc29f0e261bbc1cf8acd04d2098c1bb83750b4e016411f81de87c30804446862f07bb0cec49543d993561bf400c43c5831a16e21ddc22305190e8e23483bd081210ec03785230a7507ae1a981ea82f30d4c0bc40dd805e062a035c0dd00d5001e2d98006851f0cbc1a0828e86f307d40f6883e86db2054007890a86d72fdc1f6436782962052009c4a70892004a1b0c2b90065065e30b819686bb00d4192880086b711340558460866f066c45343319122226400787fc84a70cc4006400b866e002a05bc253016d079612981e4849f094c12743559a0a002a1a2c6c1001507760ee800a86671b6c0054331958e002a189c4ab00150c3e129830e83a7074c005427984a609e217fc93d00150bde576800a85d7094c2d442b59436002a157c64100150aa61298a168543094c4f2428f85d6002a135c26b00150a0e5b3800a84c30984005424d849a002a13bc55b0015017602e800a84eb0aa4005426d84a6175212dc3670015019612980648493094c15a406180c2002a11dc26d0015087e13a800a843b094c1b6421b8b82002a10ac5cf001507ce2e6800a83e30d74005419b86aa002a0c6c2af001505ee1ad800a82d30d84005415384a60daa01dc03b054103ce4a0854081a3092400540719122014c421402599162332008c0c503c1002600480250022145406884c50d2e0dc417f8a3c80230044079807101eb197c32c818c80e303cc00888cf1172198c4958071043503ce15f808505fe1a9a042c37302a50046008808501d7223432f8878810b034400481b1004900460688009004a13140f9857d0c2e0adc00880f30cbe03ac28a80850d4e0dc434b4011856e034407881f30afa185c1728b7b038e0a3c3bf87790e0a1b7c37e86a11182277c1ec801081e703440048025098a23244aa88cd0cb2233c28a8475091a0cc41e9802c810b1c043648c52804b01cc01280f301ea05a430b857d03e6096c00480d10422198c32c88c910f222f4467808516f6133c062828f0efe1de438286df0dfa2d1400581f1114e0de40bd8a13043a066c1d3802f084d07c615f86230cf21a7a0bdc355198d05a607a802502d2185c2be81f304b625fa0b4c17b01ea00240f88169023d05ee0798283004903d607a802481e7009403980f301eb198c46240f381e6185c2be81f304b625fc00480d1099e10fc651834481e7185c2be81f304b60344078828f09361f6c00880f30dae25ac4b8827708f215a2079c0f30c2e15f40f9825b00120a3c24b849b11be10fc2c783f5005e087410f81c305360bda04cc823009301ec45e402580e6002406880f103e615f430b80250fda2454024888b04b623a4267843f0022248c651858f12160fd424d802f01ea2334189821e802307cc5bd81c70efe26ac38286df0022267a024c8cd122a01240b4890a80932454039800903e615f430b865f1256012449181f104b623a2024c0d1018a002426581f316f605ec3bf877911d21c1437e843f047622dc19983a707de0264024851904290cce2be8ae713be2ce40054025804a0e8c32f88c5056e07cc2be861706661c043d2827714f2188423b86490c1d0cce364895506650e8e012828f0cbe21e41d1800901a20b7c00a849b11890e8e0f9857d0c2e231412d88bc86c7197c46442df899e095a012c0250c7201c62d585c50b9a01c44924025804a18e42e6800b0b8a16ac00480d103e615f430b825b12ea239416f84cf0a2204fa12dc3c3174614ca0b4c49b051d03ce2be8617120e) (ReplayFast.packedGroup 6 0x1404264853108da144c16b82d9034e01dc2c3865f0501012601483630052197c01480f10f82184420188c5117a15fc1678891174e164413c401192aa00940a580490996004416f83a28093052c1238a4100060b1c04b8025005225541b1865f023e046c18c810d118a03d40dd82f5009222f2086c50f098a139c29a8171026103d6163811b0632091c31e8403065e18e42d58a41041a0cec04b84d9118a03d445e810d00e604ea07ac7d3117615fc07a413b84fe10fc086804d0bfe105411a411b848e18e42d5863d0676025c01280290c2225540008279155222f421f84cf0a7614c42f8850f118a126c041815d0b1903d622483ab0962153c3ba87730dde261c4dd8ced08be02ec055813b04ce08f411f85e0812f00940148611048e255404b811b067618e431e85ab0bea14ec29b85130ada000407a81a1029503d6123811b0c7a025c31c85f50a6e144c2b680010a1e14ec24b85f30bde16ac520820d06760a6c01280290c22255407880f50a020e74137865f041209e4517815081eb03c429b850f0a0a14ec24b861106c6047c11185810106197c05980f507a6150415e88bb0fa62314312879d0f3e0ec42248671166e104208dc025005218444aa8275050e0d8c08d81f305ee063431f820d020e07c42c080370a82197c05987a910f226ac4c1411b8c7a0094014824712aa0a1c1b18275012e0cbc03588791186013c25a88bd05e210fc08d856c850f09d41238955004a00a404b86390c7a0da40f985f50a6e144c2b6865f05e109d604b8955029609d4265850116c109d60a5802500522554139c3630cbe21e4461815580860e5204bc63d012e091c0aa8a4104e60c840d34273848e055431c85f30bea17bc2d5833b004a00a44aa85f105560a2400082750a62141428782570c220d8c32f811f0b020714462849b050e08941e0827316f10a1e4628449079a22f40a883ab0e3909d630881a18996133c1b1865f023e150c45e41558ac20094014895502aa17c40d08275050e177c18684cb06f30d8c32f88790086230a186c247065a139429885f50c7105561238955004a00a40a5830d02aa0c860b8817709cd055604b856d04ee069c0aa846d0cbe230c25a82f0861b025c123852d0802069c0a684e685e3232443c884304f208044a083b485cf01f40d342cf810a0afc0cb42bd84f21eea14ec085057e2d0a145c0d9010a0afc4e3424988760ffc22341ed89621bf40f64247804a00a432f8c8a842f1f4c45d85751426152c105c1cd042d070e02888c4836b072c15b80b9059e269c14e41b3838a287a0d8c3af0762142209bc5410172168a095c1cb0c2a12a45158bd108fe0162012c0250c71041e421800f109901d62ba8074804b172c0128c7d081e14440da40758c262e92012cc7d004a144463f4025804a193c2f68638804b0094329403986b204c2012c1270c56070c03b81070a6e06140d2822700720e5409580248073083409b812712aa23242ba8613117602041b8849708aa02cc03a8389066218843ce87a912d625c434580fb020203640d888c50bae130c2b288bd05ce00e42b7407580ea18e44bc8b18820f070c083800f0366052a083c1c3020e06ce0d28536820f18e40e18077024e31f42e581f3081e041c113812b8256254401b863d061a13240d985de838716ec29b4037806e230a0d8c64f0a2231f463f407b887e133c1a0865f005200d442b829f038601ec10681e7129624fc388879f0c42126c48a851503f200ac2f2818516e60e820b6c1e700f6083206dc88b0d2a215a067c0351615031e063820c8003210c000884106b22b5a000c001109a2b5c06d895510a6116c06785e90c421e7c37e86390b560c8208ac00d00460e0206dc6670002213426584bd0992036c41f81b315ad036e3338001109a2b5c30b80db097a132c264884f0fee211c123896b0f3a2554192885281b7000442680cf0cce2b5c23680c50fee0dcc15f895510a6116c32f81970052213c18684de819f199c24b8001109a033c42784a904ae1fda067c001109a125c2c987f70976211c0b6806b8cbe00a2000c8430cbe00a4000884f001e1fdc33381b08003210c000831b15ad0006421866704e2215c000820a8093126c30a8250800309c442b83591082045431486270c160d9410688430cbe00a4224849b0c2a003c3fb87c3108a2554429845b0c421e743cf87a5019e25ac4a9883f06e601ac17882ef01b601240fb837919da171c2f08055000202ec1d881cd0ced089623283ec80930f4c024411584e2215c1ac88411086197c01484490936185400787f7044a2554429845b0c421e740678759107d01260ae8048819f185418281150be206945ac80ce844b09c442b820b84162554429420b89361854128884683db089461a41e588c600a20ccc43f0871037631e8bb70c71012642380dd0092210c32f8117841e00a206ec0dd087e0f3c626884a81bb037401481990796082a06ec65f108501263338842800f072c0034043839600a432f8049017a0d3408b8397092e12b424d843f0086210c0388595009a137c15b83f70aea0e9c57e40438cbe0e5c24d88c5017a045c256843f092e0f4c3e988bb039600d407882110b02167437886f7135625ac4b8868512c6019c2d580dd13be1d3c1d8845703ca224407383bb035e0f0416185670bae19140f481ed0bfa)))) (q (q (q (ReplayFast.packedGroup 6 0x230a034c3a70841015e113820c8063155c01840378a2200a2018c6630cce000c0188497097612a447480f900d500c60348667000600dc106800f012e198c01a8057127e1e7c19282010c42197c47488570ae600a421f85010062089a02bc0690cce000c331803500ae0c9410086210cbe23a442b85730aea03ac014405780ae01a41eb80a10cce000c00780970396198c01a879f0dfa029448a84bd08d60e9c2a8822d0afe05cc47440a58f3e1bf4085805700d2199c0018663069622dc0a188a30fda072c00780350cbe00a41c48463182e15d42eb83930031016e07485170921015e03486670cc60e5401b820d080a198c0358395006e08340078097021600d415c805711d20ac419281c7039e07043d488571356029402d820f05060cca02dc7ed11ae19bc368803511d20c943ce802d0c0e24540fd823080af132421f813f0a021464288822704ee0a0c549403780b6015c0c780b1001e025c08580350cc6199c32f8029000604441eb893f0f3e0c9447484c901f212a406f81190c42046c451885706de00dc2b641118cce000c32f80290cc6063c058810b006a044408c8857031a046c3ce87a912e226ac345895b008203ec45180cd182e31a42eb836f036d046e192862111d215d40cc41198216071c19582008223125c25d84a9008603e633180f91229042e1478343041a0d043c1826b0cc9040e21d8a0081eb02cc0c8814681e70dcc17740d181a200a2076c17b041903ae231843f0d1e049a06ec357041903460688a46812f199c33180031215022e28a8028810b02c405c824f04190206464806980ae016e333800280af198c491404f82be0832024c3d1052a0542021c8bd0086078c07887c109722afc0ed4043897203c43e0851500d500e61b688cc806f14641c88656804b18042fe822907a1004e0798674802315fc1744003804a00a432f8247002218f4197863903e600dc4aa8003012e232443c889103960adc16586f712c6026c2bf8581117a210c21f84c90a02015c29885f10a262a6c185858680232554012802900060d8c32f88791186055401b802500522554001865f1122230c43c87d306c6025c0a5830b017212d41cd88430022231406c8013117a18e42ca81f3039606d45c18ad08023000c0128029048e00dc32f887911220adc461850f0022139c4d982f70232229c3128339161a02145534037804a00a432f8395006e231402788c3000621e40128029048e25541b18039012e010c0a584d50c7210fc2d5812b0ae6015c2ba85810bfe210c02485130a5a01fc2928163070e022a024c025005225540278363000621e44618043029600dc46286390b5604ac2c08575012e00e426a843f00ae15cc1e980b9039611243e988bb092e184429e818501da089c106834d022224dc37886f9135600bc33886b5130e028c4c083a707620fc41e08b790092191c0ba86a300fe0aec040805a809f00e401b8955000618e426584c90b5607cc0a58069119221e4462804f117901a6012806a809313cc2b5403992aa000c01c80f1009218f45b0846d160a1402024c395007200dc00180250052255431c85ab009210fc298850500d2083434485ab00920d8c308865f096a21e4462811102561bc42b9867117620daa034c025005225541b18039006e000c04b8049087e14ec113865f118a015c095887880af15cc2ba858c80930d8c02488811206237c027c57f025501261b186110cbe06a445e4039800600944aa814b00720bdc35c80488073052c001802512aa00e421f853b0be218e40f9804901ba11b41c2810302163444006404986f200a201cc02912aa2d841394037848e143c01b814b01ce13142484037848e143c2738003004a00a4308895500220bdc0968049097a130c01c8363006e0cbc154863f117a16ac0d44049848e143c2738535029a18f201cc4c300520d8c07586890cbe013c45e401181e2091c28784e7000600944aa86390c7a16ac0f9832f0bbe04bc01c84c3002100e629a806d034d0046014849706c603ac0e5841f0cbe22f2001c0250052091c4aa80030a1e139c52086110072095424b84bd09860d8c08f865f002100e631e81710071004612888bc8007004407882470c7216ac520820d0c7a0cec01280290c22255426c804906c6047c32f84b50166100c46286250006141429e818500d2015c145833080d311243e980b3096a000413c85810a8204845e8879d0f5210f434580a30361015e00880f100061414024853d01da25540128029023e197c4628a41041a02cc1b186390b56025c2788575139a22f421f805680070044078804912aa0094014811f0cbe18f420188c5053a2244001853d030a11243128a41041a02cc25a83630c7216ac19d80970c2209445b488bd019a10fc02b800104f216042a0879d17a2268202bc59509e2015c0c982e680070094123895500520cec31e86390b5600440248363023e197c07a85130006025c18180690ae615d42bf84db117a1b84086c43f0bfd01a6012824712aa00a419d863d0c7216ac008804906c6047c32f88c501ea0c0c2898a41041a02cc25a80970c221034086875100d2033427889cd117a10fc2ca81930bfe09145ef410d8606254c37e8bb50a9a076445e40f58052184400082790b02224c2a04049802203c4123863d0c7216ac520833b004a00a44aa8049087e) (ReplayFast.packedGroup 6 0x72445e843f029a06740d1827700fe05c41a285ff0b5601d40ae414d839222f421f8581100212d445d853b0a6e130c28281a1118a185422485410f3a1e7c33889710dfa2cbc3cb8b15112203340a685ab068a09d42eb815f132d053630a858100ea2c240a641c98b02200425a83ab0f7602840e442c18c2a185c4628891011609be0c981a8839305a465f40ed919a005c40080810b020b1c01a81c7007201ac0b688bd02220d742d587a913561b7c19e8ce1114e0a6c07681c9033a068c19441c9836612f40fc82e90a6e10d421883c305ed06ce29d8535088a06841a7416d8a0210fc264819d034614c403f811f806e05c410e8345042a2bca088c2c7100222f4021835d022201d43ce8783026625ac0d6825b05520dc44488c4105d100e601a80b9096a004c2a0847f0f3e2f4431a895e804b14bc0ce81a30f5a009200bc0170072038e0018856807300e400b80c90102047c0498003038a160447481b3075612c407180030a6a111c01b8b2a80f7000c2c0807b04f623a201cc01700720722071c4c501c6245201cc039002e06e4445816901820b1201cc081002e09bc0e380030386242c13d88e902da133c21f893f00721e7c48a849b040109ee0e3858107562b6c160426f83722332135c1b50c7907260dc8856802f198c00b41c389960954064826a819f0f6c19980ce82530ea4207405182d20344094807e802f0324421801704f2014408fc26f00d5014604080c900a2024c45e40518b66047c1ab8aa9112221e430a80c10385005e0648081065621e40b4804f00d6024c0b480c1117a014400b835f1121005e45e84b10756210c2c088bb0fa6185c551879d0f3e254c37e814908be18b41a481c904f6005a1a4c349108501461b18891060a014416d88c50376185455443638c2e04aa1afc30506fe0b6a195c0c9012602040648843117a0d5c03580c309960cac2354357838e287c64b434f80fe083e0cc820e86870f1402681fb83f610821a0c1a101f10ce621f84cf02aa096c0d8817102c6068401b8c551a050cce07382868643032406184cb008e064c190432b888e0ef2015c3e500550ca6068807e86430c1c6778502859f132c06182ce802700d400943178bae0024099404f818e0b2c23884c9009d0c4625e808b00de2d4a186c61709520364310897705e50c2e1b881b085fb055417e42fb83260bea175c2eb05f5002e1b8800a804b01fc13b80248253065c076812906510bd61598046833f082c0cf88cc8417185430b80531145067e32f83090cce067a072c4c5034203920cfc0c512160284105856d055606840cf80f911d22bec25883ab0afe048429a8449098a2452105cbf3018a242c06080a111ae1fb417a855711d2248c25881ed075615fc27787bb02421134105812a8587022c0ed81a90782175c161813285ef04cc01442f18cfa22da174c8c50062220a173c375116e0dcc46642df807e0c942038ab485b300d431042cf809e0952077c4c90612031402680ee8597031c236402180e60082162caf905c5013e67e804e857b037469d40398006233401c865f0192022c01541ed8afe12c40f689ec8577197c14642b3832606b200ac605006a0054158c3ab140d0abe30a844913a218820edc08b03b50aa60458028854f0afc09342a38cc60db214ec8570012228a14cc27f040a08ba147c43f02ba0fda0c0c3e507ce11a2091c181024502fe05f8470851b000c46641058d5a07fc1838a9b13ee04143c2428b918a12a406c8617117a0f34192803f0f3a210c4b5822b05da0f0c0f4828982661202143c4bd01161242140c4c700e508d630a88c509860f2c11a42758cb204cc0c3c15d081502163d483d90f3d006625c80350fa616040e381870d021ea43cf82b913561bf445382d30cea00642e98085055d09ce27e8bd284df132c12a826b888e14041de4267892e126c29a808b1189096e0aa81ac84ab030c2354251894e28920bec17d036106e60dc863c836f06e40db834b114d093e2eb824786e206b2122c505036108de1e58bed07820f2c62288c4846b022c24642318a6a01b4116c19d00fd08a60d18536844f165421f807f0ada089c02581030759089e2b6859502060c5a111c56d1a65087610d8344841f05c40d641f9899214ac2fe81f90c0108362eb811b026508260b8807e83f710fc28085950a6205dc01b856d142a31520fcc229026507be1a784970992132c45e83d51001078e09985f6826b04d42ef41d9826a08720d3c135034d04c609a813082b7056c106415782ae08320b4c169041906e612d820c833b067410641a38346083202ec05d041906de1af820c836b0d9410640c181820832030c061041904a6094820c8053193c01441b18ca600a20d6c651005106a632b8028834314640144199871600a20cbc38d0051064e1c7802882f70e4401441758a3600a20b9c51f005105c62f2802882c717740144133826600a20afc64d005105561c4802882a317c4146414d98ca10420a3c61d03dd04de01a8136825f186418840cb8c32032a096c031076904ae25882a6824f12a40cb411f8c2e0dda00fc2a3003d046e30c8392823309fc0dc41118976107a07ac4f501e903ce15f80f2808f0c1c02340f9899e07e2075c303046d03a625d873081bf184c2a240b5858a06b2052c2b30531025e15980b4808712ec021406b812e)) (q (ReplayFast.packedGroup 6 0x50407c8800802f00d42bf84b10e890056000808108e6005c00d806b042230040b48021100212d445d857f07560054033879d0f3e25ac383895302ce13b42d585ad0b6216dc11d821f0d7a08e402e8051114e188c03782ff112101be25a8617057e2c6c1918cdb024a029c09040678a82037c30b81dd112100560358211180205a401088010c6215fc25a81670f3e150431980148043030427f82da802f11cc0358879002e20040bf801b917a165421f83c50bfe086c10a817115e600dc114822d0a6d005e01a862b11761f4c064809918f6099c2bf83ab0c4202b43cf89530dfa13b42a8801b02cd000600080e304e20006000801700ce01bc03d80d3053e000c04081c50b020d9c03689150c2a12a416f862111d21ea4264843f0dbe0082069c06f00f6005c033800101b60cec036891501a6083401280ec81a7035c04085810002005c037807b00ce036c069808100060d9c14f81c50b02228c30b806d062e0b7c48a88e90952188429c8bcf030d034e1b380f701a60c6c65588a305e20afc093806d12290096264843f004a14c206bc1ad032605ec03f844501ae00dc01441078b42176207bc19b01a5036e33183670062041a037c067007602042c0801700f6019c26580010006222c63181c701b6228c19989150246096c08f80f7177a0a7c37b82b90d0a258c340818b094a00bc474806f00e606ba091c00302e208342f8850111d1047e12d80d107322ef206dc0810006222c0e3858109960c5c4c684330dee1a14068829f01b61a1c017806f11d21294188891481a3000c1548915094a23a421f803901f9019e00b806b00ce0182049c66306cd019e033806b002e000403d800301260aa4262808b0bae05c4099829d152203e401640938102160448a8615093618843d486df012623a4267843f0072034407e81c5053e0086110802f004201ba07ec0ab0689034624d8615062e05c4451830502a102ae14180370a61024e2c080930936112430a86210f3e254c67687a70d961bf43d4871311ae1fb41d58bb5041a0abc05580bb027215440de86730e7e091c1cf82a5043210dc1f14093865e0d1c19a88b701a217c407e809311d103f624d86150c421e7c4a983ab176a04f415740ed867623a203dc663002d01be099828f00f2061c20e826c80cf020400b800101fa198c0838581011601ac0e3827b01da1bdc4b1800300f623a403785ab00cd03f600b80810002198c07e81078006222a07ec06b01da24fc3cf82010936000c48a40ed838e079a074c17b00fd024612d815505d60cb2046c17104dd01f62d982b080df10fc01c80f902e20d1200bc01705190096280843f02ee069c01b808d01ae058c2078c55042a108a00bc081002e2004000802500d601f4036c08b050e12f40378091081e048c29a806d034d02460b182a880fb02040008017100200940358581118a185425486210f3e2e8403e84c9087e14042988177006e069c04880d702c604cc62a807307dd035e10e812880fb000404080171002009403588c5117a01f406b820d0051035e0d0803704ee07e410d825280fb22f404085810952185431087a90d1611b405080e9030a19a2012c4fd0166160444788c5011622ec3e98025009f22f401fc43f098614c2012c08b096a00fc06b86b10e5203f45988aaa802f02040008017004a00ee062859a804b000403584fd0102160401288c50c2a126c31082af0f3e0eac5d088bd099e10fc04980390a62047c2f8402581161314012403980fa0d0200bc879038e005c4668039029618e431e85ab025a0f1c64b4039802e233443c81c70b0200e403584cb052100e60e38581017a2f2445e803b099e126c01c88c48077071c2c082010f52168c4d585ab187900e60458025855214d413481b0802f21e40e3858106a2325c00b8801016200e4169806b0dee24fc4b1879f0aa208041d384a902de231200bc87906a2071c2c0801700d6132c5df801700d6132c43c8351038e160423583a70aa21dd437e81e113561e7c462807301ee26342998891067222f200bc8790b0209cc13d88c5117a022c262813e8003020400b802510861fdc0188107107a000406382e303c206ec4278615095200ec22d86210f3e1bf44c5863d10ad00ee0128843002e1fdc018883d009e041a012c0170102009401d829f0cc60d9c018800f00d6000c44580c703c2245430a82df013f081c474403b851a005c40080810b0200940e285b30076027c21f8501099206740d1853100fe022c0b882c1118a12a45d3409f900200ec2d9862b0b02071445e811110f2031c0f088c50c2a2dd4192403b8b6616040e2806b096a020c01d88bd112608d42a0403b8b6612d40418581038a00fc1d58aa90a9e185400a87750ee62b7427c86df0d960f2401d83e30e461cfc21b4025802e0094030806b0372013c331888b00620d9a027c169018e11b402784c90a5e06740d187ad04120d12030c455001e052c15140258372005c04088cd01da21e40b4806100d6031c236816d004a013a030c169100222ec3e9858108aa12d40a681bb029222f421f8061033a068c03f817101a20b04453854105520acc4628331057e051a030c1690a6e068401b82770d5a027c1268213081e01840ad4149875605340dd8581100212d40b488bb0fa60b8c05086ad0702184c06f812102921e7a0a6c801096a) (ReplayFast.packedGroup 6 0xb600784cb000e000404080391116012c012804f03b60aa40168132809f23a42bf87ed11ae0adc085861705ca24541e684a5041a1884219879d0f5207040e7896b0e0e26ac16680a90cf61e3c02788b705e203cc0f4828903ee046c2ec81071595013e0d68199032e01fc22280fc8097070c0074047822e04cc13f807900c5002e25380d909be002c1aa83c3014208ac68c402182d2031c1bd400f8006001c010800f00d6001c0008081008e022c2628039009604fc474404b88ea014c258803f06122fcc0cf82e0808f02040038001007224540238307008617c402588e9099e01345e285890f21012e1d58114808f245424d820b007e0c240cf804711d2133c0268495178617c421f81710445011e48a849b0afe0eac310879f0dfa2cca01fc8a302d60a8405b845d00fa23a201cc663000d00de21f8068802b04cc13f85fe801f001c035800f012602040008007002a198c262808b004a0aa401b8171026601fc01680e4806f06943524015802a0086030806a802b01ac01080530cc60094474857f0936185400a402194ea198c48a849b004200960c684cf087e02ac2dc402191d215fc00ac621093608340978313022e0a0a003c003000e0094010806d004a00dc0108801002a000446284a9007e21e418182dd0072076201fc015004a23341a980810b66001c01088010002072c0f783d5145601d445e857300ba01e421f81e3055609241364007804a00dc010801500020204035828d100212d40038879060600fc015856d00ba019c45e89fb0b1500fe40088c502f2188c453803981222f9c17e40258006009401b8039011612f404682308073020400a8025006e00844008001118a12a401c806f10f100e646685b30396044403a803e804b000c012402b82f6255a012c8cd006e0084400801500020204012808b009e022c035802b02fe184c43c820509e2138c09984810916064c118402580d600dc01080150002231430a8025087e00e42b682230b72058c0b88133044e09b201cc19d034214f201bc047007200844488801000202040368037099210fc28085310342069c02581fb012d011e0018039004222444008015000202040238879018e07841038037918a03642548617117a0f34192820d0f3a25ac338803703520dc411582ed078607a424040378a0a068401b84850ada0f0c0284047919a16cc0e58189022200fe0998501087e0674111403980060204000801500422004448861700d600e445e84b5119a16cc01f80b304861d443cf85410b2a10fc2ba8275046e04cc187807902320fc420e8af2807f0204000801500422004448861700d600e445e803f118a10fc023853d033a068c1048222808f185c28281a10f2e15b4338805d021100fe045803e80730a34015c5b3025500860008021099600ac082804700ee064c281402b8042000400a808100f600ac23a8065007203bc43c40399122000c4668189007215b409d406580f60004040806500fb15d421f813300d300e411140658102000418c8015004201ec015847500ca224415b85710dee258c1a681cb009a132c034809b119901a62d9806904b1019602684cb0192030c12a810f076e2ab40ab8065011e14ea015c07b1122008400080150102231404581db005602b410884ff00f900ae26580c90056095203dc891004200540008081117a15fc03d84a501762ee443c8319014d02ee45e84cb01020324167832f04ae02dc43c407b80f62312056c07d014f0084000809993f62dfa03ec8c5050e03340458879056e15c4378896b06161b3a03dc3110041019e27e81eb0c1201f2028c27f026601e461d8af2808327ec2bc4025893611d404087d3117a0f342bf8621019608341028480804301ac14680010422006c00a87d3010218ac01084fd03da22f4267804d0b2a10fc01c8421044615b4081816304da16e2010c099010216cc108801b0255005614680410002008460080150102019c400847300da0174037889100a2009445e406f96961ab2028c3d3079a23141068615095218843d4868b0f3a19c44b580d900de0afc3d18051061901be1e988c5114e0cdc1aa86ad0142098412883710515019e000821109fe2dfa020c0010042300400a80c702d20b8a010c0150102000443c80350042019c400847300da017446284a90c421ea44d580410a3a224412d8155041e06c40b1820d0266068401b8af3044e22f2033c0150996000403383431179019e040887900420004239805d002a132c1e98311118a08340338891020a0bd2033c035094a18843d489ab17020b4202ec5730aea15fc099810d1179010e10182fa8043005443c803501020004010880102da22f4021857f064a1e744b58671062223141e6820d00ba035c448405d806a0adc3d1830d01b201461b881e903520e9424040218386005200dc6150c2e01c200bc2050511005600b887900d6005427e8001010211cc00d88bd0b2a10fc1e282b50bfe086c10a880102662bcc0598575006e223c29884c31189006e27e82110afe0eac258801b100202cc1208066803715fc27e84b107560abc45d87d301e201c430b86210f3a1e7c4b589530dfa059c22f846705aa0d6c2d685b10c1a02ec22c81d103be06ac14b401780d6005427e800101020d4405e8473002e22f421f8595078a17fc10d821502e204cc5798575006e))) (q (q (ReplayFast.packedGroup 6 0x2244453848703020afc4628b4300d5001600780010ba6003c040801100061f4c1e980071002000425c800b10f200240028303003201ba002c00f0102004400187d307a6001c40080010972002c43c8009000a01ac31e8403065e184c2ba81910422224415f86210f3a1ea43458013118a12fc14981e9002e2a6c2ca8233045e00bc2b680ff02e60334217401785ae27a2009c613010212e42ba86210f3a25ac58d879f0dfa1ea43458971057e064445d87d301b20a9c251830d014603fc14280af03ea12243358055010e022438b801309d613dc1d9821680271e9c3b3879f0dfa1ea437786c5032212e43e98081028a14a42708315042e09942da8bc6800b002400780810022000c3e983d3000e200400084b9001621e40c885950422115427a80b3002e004c0218019118a134c0398ce7044a32bc002843500fe1d94294817b04890066004800f00560102009c801016613d43098575032212e445d87d30025005e05984f50fa612e400588790c2615d40c888bb04220c0c009c62119921064448879d0f521e7c3d387a5075e0ec44b8868b12a61d9c08080d506b61184274860d002619bc0ef81bf03ea0582009c6910eba011428680890a51002e309857503960d3431080130109001e26f800f0002174c00b83fb00d60004004800f00163014201821109fe006c02688bb0fa6000c0088081000e2244011800c800f15d4310879f12a613d41ad8595057e00643db85750c421e9c3b3879f0dfa1e744b8896b009a03c4336854b037606fc0e683a7046619bc00381e90d5210d42b382f301c211f42944019857e15d4310879f12a613d41ad86fd0f3a25ac0268595032a1edc33681bb037e0734119867303d20df4177400b842213fc0268497095a002c0354017801e00042e984df0102000400482110022003c43c8003069a1edc2ba81cb004e28ac2508070801703145e185890019001e1fb828107e1000e001800f000e09ac43c40078002005c0078003002200240408801039612e4003806b00be18e445385ab1632105c03a88bd04fe04cc0f280a515a6088c03f81810091001e40081cb0972044c45e80071122002c09981e5014a0acc074400b8aea01d42d58136800f20040e58113117a02e425c8159003e149c099800b118a001c0144017800600240078017036a301200bc003002e030c31c85cb003211c200bc06b0102004400788790396000c0048211000200844488071060e11d401288bd079a13441ef8016804b0024183800f009a1ab4011c1ff18321622010c4ad09be007e0e5857500ea26c42194019877a030c266846c80230e5400140098012210c007c6670001002600180010102002400786670c72071425c85810b562c640418133005205d4462861511260c9a007c009000600040408667067607cc43c81fd0031002600086670011002e099815d190d0026001808100022004005801f04f200242c0800f00d60314008830503aa231425086150c421e7c37e80be802301ac062800304f202042c08001017e224430b86fd0f3e188425085931189003e00180810002002c00f82790f6e003c44884f5095a160445d87d301062f44099825b035a229c1b88ab9067e1dac3b986fd0e0e261c3cf86210c06181418e831f08be33b411e823f07620472007c4f5095a2004004858111761f4c30b86210f3a1e7c4a986fd165a0d6c5a880110b5616d431d8403057e02d417c8a970bc100262c08879069a003c64b806b001222443db8c97006a160455c808300661dac25082b912e2231445380e709260554156830080130d34004401f80060cec04088790f6e18f419781f1192e0d8445340098fba093c004400f895a02f427a8c3305b1002e00180010102002c13c826b001d004630b8581095a30ba007c581100221e4007806b00b2030c16488c509421edc515400f8b0221e425682d90f3e1bf43d489ab036e26bc131400b8372000a003c17509f5000e00086670ba50006001800f000e000410880110062002c01c888b114626f40128043003e00b402180f10b22022c14384bd00b633e400681d3012a0e0a00fc0250102031c0b482cb01ba015c0f08471099224541d38cfd077a23a4011815708121b4c278400b800e00440788081001e000430b8039001600841a3818f00da245425480d9003e13242ca843f006e15d4039862107ea1ea40178b98803f245430b88e9064a08343d48713003e091c1cf401f8536007c0234021801e001c00880310072222c063809f00020204003800f002203c401c80311116031c0f08617064a1e744b582bd05cd002e00380110072003c00080810016132421f80ab0789002e07882e50062222c010818f0c2e23a4192879d12d601b448a800b05cd00de21f813304460684298402d83b20554604402586060ff2008c0070bce003c0038001010200ec067802d013a009402586631146014c091825b177a0d2c49f879f002200da012c007000200ec016809d0216003c06784cb0102084401c88d711460c1c0298321031a009409188e901a2096c2bf8bbd0c42047c3ce87a9037607040e7897113560a644fe81d7023602a430f403b8076003a016c00705ca003c0008081005a05ac0a182b70de225ac4b88663007e013c48a84a5024600de01b88e8809f185c14389590585012e00784cb019214040d98153059d) (ReplayFast.packedGroup 3 0x15fc2a583a7002e2244181802b001a27dc098863908d209f458c40178afe152c1d3866d037e100c00e861311760afc310879d0f5225ac4b8868b002e053c050810101f600f428582850add005e16b847080271d2c1d5874d0e921b144b18cbb0a96097c12e80f48017200405883b906b9001e000800f0cc223340048001001e001445e84b7010215fc00180110422001c035863d001613fc04c400b865e21e409a81cb08662244183824b02aa05f4048400780120844007801b000a22f43e980030022000404084f503d900160078009000e200400281330b2a0794052802906e2060c282807f0446064c0cc82950092)) (q (ReplayFast.packedGroup 2 0x40078005117a020400180110012001c0058879001a174c099827f03ca00a40c1856d002a30ec216809500ee03ac0b2400d801e000433088cd0f6e003c04080110006001445e8007000215fc25b8661119a0024400801300d6064400684d716c1003600588790c26200400686fd0f3e0c92006c63d06b2) (ReplayFast.packedGroup 0 0xaae000c000865905760002001c65d0003))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h58 h60 h64 h66 h73 h96 h110 h113 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3945 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,Z947,(R u37 Z1880 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z334,Z4025,Z334,Z334⟩,(R u7 Z1146 7),Z2193,Z3333⟩,⟨⟨(R Z572 u28 28),Z4131,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1393 u89 89) u123 123),Z2350,Z3577⟩,⟨(R u71 Z749 71),Z1566,(R u60 Z2662 60),Z3810⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3964,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z996 u28 28),(R u101 Z1941 101),(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨Z440,Z4045,Z440,Z440⟩,Z1194,(R u60 Z2229 60),Z3390⟩,⟨⟨Z611,Z4153,Z611,Z611⟩,Z1471,Z2430,Z3644⟩,⟨Z797,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37),Z3860⟩⟩,⟨⟨⟨Z162,Z3983,Z162,Z162⟩,(R Z1044 u5 5),Z2055,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z478,(R Z4069 u96 96),Z478,Z478⟩,(R u57 Z1250 57),Z2253,Z3454⟩,⟨Z674,Z1511,(R u121 (R u113 Z2525 113) 121),Z3699⟩,⟨Z873,Z1765,(R u120 Z2783 120),Z3898⟩⟩,⟨⟨⟨Z293,(R Z4002 u96 96),Z293,Z293⟩,Z1097,(R Z2140 u58 58),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z515,Z4106,Z515,Z515⟩,(R (R Z1338 u89 89) u122 122),(R u37 Z2291 37),Z3517⟩,⟨Z705,Z1543,Z2604,Z3756⟩,⟨Z905,Z1843,(R u120 Z2837 120),Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3950,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z341 7),Z4029,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1161 71),Z2203,Z3338⟩,⟨⟨Z578,Z4135,Z578,Z578⟩,Z1434,Z2404,Z3591⟩,⟨Z761,Z1592,(R u120 Z2679 120),Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3969,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1005,(R u37 (R u7 Z1973 7) 37),(R u57 Z3124 57)⟩,⟨⟨Z446,Z4053,Z446,Z446⟩,(R u120 Z1212 120),(R u60 Z2233 60),Z3424⟩,⟨⟨Z628,Z4161,Z628,Z628⟩,(R (R Z1496 u89 89) u125 125),Z2457,Z3653⟩,⟨(R Z808 u96 96),Z1724,(R u101 Z2742 101),Z3864⟩⟩,⟨⟨⟨Z185,Z3988,Z185,Z185⟩,Z1051,(R u57 Z2067 57),(R u64 Z3215 64)⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z4073 u96 96),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R Z1309 u28 28),Z2260,Z3465⟩,⟨Z679,Z1515,Z2541,Z3712⟩,⟨Z880,Z1791,(R u120 Z2792 120),Z3902⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4009,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1102,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z538,Z4112,Z538,Z538⟩,Z1358,Z2330,Z3528⟩,⟨(R u7 Z722 7),(R Z1547 u96 96),Z2619,Z3763⟩,⟨Z917,Z1854,Z2858,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,Z1905,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z365 71),(R Z4035 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1169 71),(R (R Z2219 u105 105) u123 123),Z3352⟩,⟨⟨Z595,Z4141,Z595,Z595⟩,Z1447,Z2411,Z3616⟩,⟨Z771,Z1598,(R u120 Z2686 120),Z3830⟩⟩,⟨⟨⟨Z152,Z3973,Z152,Z152⟩,Z1019,(R u101 (R u71 Z1999 71) 101),(R u64 Z3173 64)⟩,⟨⟨Z452,Z4058,Z452,Z452⟩,(R u120 Z1224 120),(R u60 Z2237 60),Z3433⟩,⟨(R (R Z646 u69 69) u73 73),Z1501,(R (R Z2482 u110 110) u128 128),Z3663⟩,⟨(R u65 Z843 65),Z1732,Z2770,Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3992,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1072 u69 69),(R u57 Z2080 57),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z496,Z4085,Z496,Z496⟩,(R Z1313 u58 58),(R Z2270 u124 124),Z3500⟩,⟨Z684,Z1519,(R (R Z2565 u49 49) u58 58),Z3718⟩,⟨Z887,(R Z1817 u97 97),Z2797,Z3908⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4015,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1126,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3320⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,(R Z1364 u28 28),Z2340,Z3563⟩,⟨(R u71 Z733 71),Z1553,(R Z2645 u123 123),Z3780⟩,⟨Z924,Z1867,(R u120 Z2891 120),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3960,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,(R u37 Z1913 37),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z369 71),Z4041,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),Z2225,Z3384⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,Z1467,Z2418,Z3633⟩,⟨Z777,(R u64 Z1615 64),Z2700,Z3841⟩⟩,⟨⟨⟨Z156,Z3979,Z156,Z156⟩,Z1023,(R u120 Z2049 120),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z456,Z4064,Z456,Z456⟩,(R u57 Z1242 57),(R u60 Z2242 60),Z3443⟩,⟨Z665,Z1505,(R Z2486 u128 128),Z3670⟩,⟨(R u113 (R u65 Z856 65) 113),Z1750,(R Z2776 u56 56),Z3881⟩⟩,⟨⟨⟨Z267,Z3998,Z267,Z267⟩,Z1088,Z2126,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z503,Z4101,Z503,Z503⟩,Z1331,Z2276,Z3509⟩,⟨(R Z701 u110 110),Z1533,(R u113 Z2577 113),Z3742⟩,⟨Z895,Z1833,(R Z2830 u56 56),Z3920⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4019 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),Z2179,Z3324⟩,⟨⟨Z555,Z4121,Z555,Z555⟩,(R Z1388 u89 89),Z2346,Z3569⟩,⟨(R u71 Z742 71),Z1558,Z2651,Z3786⟩,⟨Z938,(R u37 Z1873 37),(R (R u120 Z2907 120) u128 128),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3946,(R u1 Z5 1),(R u1 Z5 1)⟩,Z948,(R u37 Z1885 37),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z335 7),Z4026,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1148 7),Z2194,Z3334⟩,⟨⟨Z573,Z4132,Z573,Z573⟩,Z1422,Z2353,Z3578⟩,⟨(R u71 Z751 71),Z1579,Z2663,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3965 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1001,(R Z1957 u110 110),(R u57 Z3112 57)⟩,⟨⟨Z441,Z4048,Z441,Z441⟩,Z1196,Z2230,Z3408⟩,⟨⟨(R Z620 u5 5),Z4156,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1472,Z2434,Z3645⟩,⟨Z799,(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101),Z3861⟩⟩,⟨⟨⟨Z163,(R Z3984 u96 96),Z163,Z163⟩,(R Z1046 u5 5),(R u120 Z2056 120),Z3211⟩,⟨⟨Z479,(R Z4070 u96 96),Z479,Z479⟩,(R u57 Z1251 57),Z2254,Z3455⟩,⟨Z675,Z1512,(R u121 (R u113 Z2529 113) 121),Z3707⟩,⟨Z875,Z1773,Z2788,Z3899⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4005,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1098,(R Z2141 u58 58),(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z525,Z4107,Z525,Z525⟩,(R (R Z1339 u89 89) u122 122),(R u37 Z2294 37),Z3519⟩,⟨(R u7 Z713 7),Z1544,(R Z2615 u49 49),Z3757⟩,⟨Z908,Z1844,(R u120 Z2839 120),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z361 71),Z4032,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1163 71),Z2205,Z3339⟩,⟨⟨Z584,Z4138,Z584,Z584⟩,(R (R Z1443 u96 96) u124 124),Z2406,Z3610⟩,⟨Z764,Z1594,(R u120 Z2680 120),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3970,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1008,(R u37 (R u7 Z1974 7) 37),Z3158⟩,⟨⟨Z447,Z4055,Z447,Z447⟩,(R u120 Z1215 120),Z2234,Z3425⟩,⟨⟨Z629,Z4167,Z629,Z629⟩,(R (R Z1498 u89 89) u125 125),Z2466,Z3656⟩,⟨(R u1 Z814 1),Z1726,Z2753,Z3866⟩⟩,⟨⟨⟨Z186,Z3989,Z186,Z186⟩,Z1054,(R u57 Z2070 57),Z3237⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z4074 u96 96),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R Z1310 u28 28) u58 58),Z2262,Z3477⟩,⟨Z680,Z1516,(R (R Z2562 u49 49) u58 58),Z3713⟩,⟨Z882,Z1799,(R u120 Z2793 120),Z3904⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4010,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1123,(R (R Z2165 u105 105) u110 110),Z3317⟩,⟨⟨(R Z540 u73 73),Z4113,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1361,Z2333,Z3530⟩,⟨(R u7 Z723 7),(R Z1548 u96 96),(R Z2620 u49 49),Z3775⟩,⟨Z919,Z1855,(R u120 Z2886 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,Z973,(R u37 Z1910 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z366 71),Z4038,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1171 71),(R (R Z2220 u105 105) u123 123),Z3353⟩,⟨⟨Z596,Z4142,Z596,Z596⟩,Z1459,Z2412,Z3619⟩,⟨Z772,(R Z1600 u96 96),Z2689,Z3833⟩⟩,⟨⟨⟨Z153,Z3974,Z153,Z153⟩,Z1020,(R u101 (R u71 Z2000 71) 101),(R u64 Z3174 64)⟩,⟨⟨Z453,Z4059,Z453,Z453⟩,(R u120 Z1227 120),Z2238,Z3434⟩,⟨(R (R Z651 u69 69) u73 73),Z1502,(R Z2483 u110 110),Z3665⟩,⟨(R u113 (R u65 Z847 65) 113),Z1734,Z2771,Z3876⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3993,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,Z2086,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z497,Z4089,Z497,Z497⟩,(R (R Z1314 u28 28) u58 58),(R Z2272 u124 124),Z3503⟩,⟨Z689,Z1520,(R (R Z2566 u49 49) u58 58),Z3721⟩,⟨Z891,Z1818,Z2799,(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4016,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1127,(R (R Z2169 u110 110) u122 122),Z3321⟩,⟨⟨Z547,Z4118,Z547,Z547⟩,(R Z1365 u28 28),Z2341,Z3564⟩,⟨(R u71 Z736 71),Z1554,Z2647,Z3782⟩,⟨Z926,Z1868,(R u120 Z2898 120),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3961,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z992 u28 28),(R u101 Z1934 101),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z370 71),Z4042,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1182,(R u60 Z2226 60),Z3385⟩,⟨⟨Z602,Z4148,Z602,Z602⟩,Z1468,Z2420,Z3635⟩,⟨Z785,(R u64 Z1616 64),(R u37 Z2703 37),Z3854⟩⟩,⟨⟨⟨Z158,Z3980,Z158,Z158⟩,Z1025,(R u120 Z2051 120),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z458,(R Z4065 u96 96),Z458,Z458⟩,(R u57 Z1244 57),(R u60 Z2243 60),Z3445⟩,⟨Z670,Z1506,(R (R Z2487 u110 110) u128 128),Z3689⟩,⟨Z864,Z1752,(R Z2777 u56 56),Z3887⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3999,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1089,Z2132,(R u64 Z3268 64)⟩,⟨⟨Z509,Z4103,Z509,Z509⟩,(R Z1335 u89 89),(R u37 Z2278 37),Z3510⟩,⟨(R Z702 u110 110),Z1534,Z2586,Z3746⟩,⟨Z899,Z1834,(R u120 Z2833 120),Z3921⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4022,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1137 7),Z2183,Z3327⟩,⟨⟨(R Z569 u28 28),Z4128,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1389 u89 89) u123 123),Z2347,Z3570⟩,⟨(R u71 Z745 71),Z1559,(R u60 Z2655 60),Z3789⟩,⟨Z940,(R u37 Z1875 37),(R u120 Z2908 120),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3948,(R u1 Z6 1),(R u1 Z6 1)⟩,Z952,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z339 7),Z4027,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1149 7),Z2195,Z3335⟩,⟨⟨Z574,Z4133,Z574,Z574⟩,Z1423,Z2382,Z3579⟩,⟨Z758,Z1590,(R u60 Z2667 60),Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3966,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1002,(R u37 (R u7 Z1962 7) 37),(R u57 Z3118 57)⟩,⟨⟨Z443,Z4049,Z443,Z443⟩,Z1199,(R u60 Z2231 60),Z3417⟩,⟨⟨(R Z621 u5 5),Z4157,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1476,Z2435,Z3651⟩,⟨Z802,(R u37 (R u1 Z1677 1) 37),(R u113 (R u101 Z2732 101) 113),Z3862⟩⟩,⟨⟨⟨Z164,Z3985,Z164,Z164⟩,(R Z1049 u5 5),(R u120 Z2057 120),(R u64 Z3213 64)⟩,⟨⟨Z482,(R Z4071 u96 96),Z482,Z482⟩,(R u57 Z1253 57),Z2256,Z3458⟩,⟨Z676,Z1513,(R u121 (R u113 Z2532 113) 121),Z3708⟩,⟨Z877,Z1787,(R u120 Z2790 120),Z3900⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4007,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1100,(R Z2142 u58 58),(R u64 Z3280 64)⟩,⟨⟨Z526,Z4108,Z526,Z526⟩,Z1341,(R u101 Z2317 101),Z3522⟩,⟨(R u7 Z716 7),Z1545,(R Z2616 u49 49),Z3760⟩,⟨(R Z913 u66 66),Z1845,(R u120 Z2841 120),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3952,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z966,(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z362 71),Z4033,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1165 71),(R (R Z2217 u105 105) u123 123),Z3341⟩,⟨⟨Z593,Z4139,Z593,Z593⟩,(R (R Z1445 u96 96) u124 124),Z2408,Z3614⟩,⟨Z769,Z1595,Z2683,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3971,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1017,(R u101 (R u71 Z1988 71) 101),Z3166⟩,⟨⟨Z450,Z4056,Z450,Z450⟩,Z1220,(R u60 Z2235 60),Z3427⟩,⟨Z635,(R (R Z1499 u89 89) u125 125),Z2468,Z3658⟩,⟨(R Z833 u49 49),Z1728,Z2758,Z3868⟩⟩,⟨⟨⟨Z187,Z3990,Z187,Z187⟩,Z1056,(R u57 Z2074 57),Z3257⟩,⟨⟨Z493,(R Z4077 u96 96),Z493,Z493⟩,(R (R Z1311 u28 28) u58 58),Z2264,Z3483⟩,⟨Z681,Z1517,(R (R Z2563 u49 49) u58 58),Z3715⟩,⟨Z883,(R Z1813 u97 97),(R u120 Z2794 120),Z3905⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4011,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1124,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3318⟩,⟨⟨(R Z541 u73 73),Z4114,(R Z541 u73 73),(R Z541 u73 73)⟩,(R Z1362 u28 28),Z2335,Z3531⟩,⟨(R u7 Z725 7),(R Z1550 u96 96),(R u113 Z2632 113),Z3776⟩,⟨Z921,Z1865,(R u120 Z2888 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z976,(R u37 Z1911 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u71 Z367 71),Z4039,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1172 71),(R (R Z2222 u105 105) u123 123),Z3372⟩,⟨⟨Z597,Z4145,Z597,Z597⟩,Z1461,Z2414,Z3620⟩,⟨Z773,(R Z1603 u96 96),(R u120 Z2692 120),Z3835⟩⟩,⟨⟨⟨Z154,Z3975,Z154,Z154⟩,Z1021,Z2011,Z3178⟩,⟨⟨Z454,Z4060,Z454,Z454⟩,(R Z1229 u96 96),(R u60 Z2239 60),Z3437⟩,⟨Z652,Z1503,(R (R Z2484 u110 110) u128 128),Z3666⟩,⟨(R u65 Z849 65),Z1735,Z2772,Z3877⟩⟩,⟨⟨⟨Z261,Z3994,Z261,Z261⟩,Z1077,Z2117,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z499,Z4091,Z499,Z499⟩,Z1325,(R Z2273 u124 124),Z3505⟩,⟨Z690,Z1531,(R Z2567 u58 58),Z3722⟩,⟨Z892,Z1820,Z2804,(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4017,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1128,Z2170,Z3322⟩,⟨⟨Z550,Z4119,Z550,Z550⟩,(R Z1366 u28 28),Z2342,Z3566⟩,⟨(R u71 Z739 71),Z1555,(R u60 Z2649 60),Z3783⟩,⟨Z932,Z1869,(R u120 Z2901 120),Z3939⟩⟩⟩,⟨⟨⟨⟨Z61,Z3962,Z61,Z61⟩,(R Z994 u28 28),(R u101 Z1937 101),(R u57 Z3015 57)⟩,⟨⟨Z386,Z4043,Z386,Z386⟩,Z1184,Z2227,Z3386⟩,⟨⟨Z605,Z4151,Z605,Z605⟩,Z1469,Z2424,Z3641⟩,⟨Z788,(R u64 Z1622 64),(R u37 Z2710 37),Z3858⟩⟩,⟨⟨⟨Z159,Z3981,Z159,Z159⟩,Z1028,(R u120 Z2053 120),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z459,(R Z4067 u96 96),Z459,Z459⟩,(R u57 Z1245 57),Z2250,Z3446⟩,⟨Z671,Z1507,(R u121 (R u113 Z2516 113) 121),Z3690⟩,⟨Z868,(R (R Z1761 u66 66) u97 97),(R u120 Z2780 120),Z3895⟩⟩,⟨⟨⟨Z287,Z4000,Z287,Z287⟩,Z1094,Z2135,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R (R Z1336 u89 89) u122 122),(R u37 Z2285 37),Z3512⟩,⟨(R Z703 u110 110),Z1535,Z2594,Z3752⟩,⟨Z901,Z1839,(R u120 Z2834 120),Z3922⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4023,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),Z2188,Z3328⟩,⟨⟨(R Z570 u28 28),Z4129,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1390 u89 89) u123 123),Z2348,Z3572⟩,⟨(R u71 Z746 71),Z1564,(R u60 Z2656 60),Z3791⟩,⟨Z944,(R u37 Z1876 37),(R (R u120 Z2909 120) u128 128),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3949,(R u1 Z7 1),(R u1 Z7 1)⟩,Z954,(R u101 Z1889 101),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z340 7),Z4028,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1158 71),Z2201,Z3337⟩,⟨⟨Z576,Z4134,Z576,Z576⟩,Z1428,Z2395,Z3589⟩,⟨Z759,Z1591,(R u120 Z2674 120),Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3968,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,(R u37 (R u7 Z1971 7) 37),(R u57 Z3123 57)⟩,⟨⟨Z444,(R Z4050 u96 96),Z444,Z444⟩,Z1209,Z2232,Z3422⟩,⟨⟨(R Z625 u5 5),Z4160,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1495 u89 89) u125 125),Z2439,Z3652⟩,⟨(R Z805 u96 96),Z1712,(R u101 Z2736 101),Z3863⟩⟩,⟨⟨⟨Z184,Z3987,Z184,Z184⟩,Z1050,Z2059,(R u64 Z3214 64)⟩,⟨⟨Z485,(R Z4072 u96 96),Z485,Z485⟩,Z1288,Z2258,Z3463⟩,⟨Z678,Z1514,(R u113 (R Z2537 u97 97) 113),Z3710⟩,⟨Z879,Z1788,(R u120 Z2791 120),Z3901⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4008,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1101,(R Z2143 u58 58),(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z529,Z4109,Z529,Z529⟩,Z1355,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3527⟩,⟨(R u7 Z720 7),Z1546,(R Z2618 u49 49),Z3762⟩,⟨(R Z915 u66 66),Z1849,Z2850,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3953,(R u1 Z36 1),(R u1 Z36 1)⟩,Z969,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R u71 Z364 71),Z4034,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1167 71),(R Z2218 u105 105),Z3351⟩,⟨⟨Z594,Z4140,Z594,Z594⟩,(R (R Z1446 u96 96) u124 124),Z2409,Z3615⟩,⟨Z770,Z1597,(R u120 Z2685 120),Z3825⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,Z1018,(R u101 (R u71 Z1997 71) 101),(R u64 Z3172 64)⟩,⟨⟨Z451,Z4057,Z451,Z451⟩,(R u120 Z1221 120),Z2236,Z3432⟩,⟨Z641,Z1500,Z2479,Z3661⟩,⟨(R u65 Z840 65),Z1729,Z2760,Z3874⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3991,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1060,(R u57 Z2076 57),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z494,(R Z4078 u96 96),Z494,Z494⟩,(R (R Z1312 u28 28) u58 58),Z2267,Z3488⟩,⟨Z683,Z1518,(R Z2564 u49 49),Z3716⟩,⟨Z884,(R Z1814 u97 97),(R u120 Z2795 120),Z3906⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4012,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1125,(R (R Z2167 u105 105) u122 122),Z3319⟩,⟨⟨(R Z545 u73 73),Z4115,(R Z545 u73 73),(R Z545 u73 73)⟩,(R Z1363 u28 28),Z2336,Z3534⟩,⟨Z728,(R Z1552 u96 96),Z2639,Z3778⟩,⟨Z922,Z1866,(R u120 Z2889 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,(R u37 Z1912 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z368 71),Z4040,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),Z2223,Z3382⟩,⟨⟨Z598,Z4146,Z598,Z598⟩,Z1463,Z2415,Z3632⟩,⟨Z775,(R u64 Z1610 64),(R Z2697 u124 124),Z3839⟩⟩,⟨⟨⟨Z155,Z3978,Z155,Z155⟩,Z1022,(R Z2035 u56 56),(R Z3183 u58 58)⟩,⟨⟨Z455,Z4063,Z455,Z455⟩,(R u57 Z1239 57),(R u60 Z2240 60),Z3439⟩,⟨Z662,Z1504,(R (R Z2485 u110 110) u128 128),Z3668⟩,⟨(R u113 (R u65 Z853 65) 113),Z1749,(R Z2774 u56 56),Z3880⟩⟩,⟨⟨⟨Z264,Z3997,Z264,Z264⟩,Z1085,Z2119,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z500,Z4099,Z500,Z500⟩,Z1326,(R Z2274 u124 124),Z3508⟩,⟨(R Z700 u110 110),Z1532,(R u113 Z2573 113),Z3724⟩,⟨Z894,Z1828,Z2806,Z3916⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4018,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1129,Z2174,Z3323⟩,⟨⟨Z551,Z4120,Z551,Z551⟩,Z1384,Z2344,Z3568⟩,⟨(R u71 Z740 71),Z1556,Z2650,Z3784⟩,⟨Z935,Z1870,(R (R u120 Z2906 120) u128 128),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3963,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z995 u28 28),(R u101 Z1938 101),(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z410,Z4044,Z410,Z410⟩,Z1193,Z2228,Z3388⟩,⟨⟨Z609,Z4152,Z609,Z609⟩,Z1470,Z2427,Z3642⟩,⟨Z791,(R Z1627 u28 28),(R u37 Z2714 37),Z3859⟩⟩,⟨⟨⟨Z161,Z3982,Z161,Z161⟩,Z1032,(R u120 Z2054 120),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨Z465,(R Z4068 u96 96),Z465,Z465⟩,(R u57 Z1248 57),Z2251,Z3452⟩,⟨Z673,Z1508,(R u121 (R u113 Z2523 113) 121),Z3691⟩,⟨Z871,(R (R Z1763 u66 66) u97 97),(R u120 Z2781 120),Z3896⟩⟩,⟨⟨⟨Z288,Z4001,Z288,Z288⟩,Z1095,(R Z2138 u58 58),(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z514,Z4105,Z514,Z514⟩,(R (R Z1337 u89 89) u122 122),(R u37 Z2287 37),Z3515⟩,⟨(R Z704 u110 110),Z1536,Z2601,Z3754⟩,⟨Z903,Z1842,(R u120 Z2836 120),Z3923⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4024,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1143 7),Z2191,Z3331⟩,⟨⟨(R Z571 u28 28),Z4130,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1391 u89 89) u123 123),Z2349,Z3574⟩,⟨(R u71 Z748 71),Z1565,(R u60 Z2661 60),Z3792⟩,⟨Z945,(R u37 Z1879 37),(R (R u120 Z2910 120) u128 128),Z3944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
