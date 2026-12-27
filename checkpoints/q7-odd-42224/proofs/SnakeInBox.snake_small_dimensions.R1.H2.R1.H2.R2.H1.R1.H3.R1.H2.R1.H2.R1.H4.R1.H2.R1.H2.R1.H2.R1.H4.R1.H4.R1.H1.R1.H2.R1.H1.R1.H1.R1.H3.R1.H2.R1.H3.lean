import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126456051843126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239321546787) (lf 123709085524113) (lf 2023603)) (node (lf 2214731785) (lf 1369121227842879504) (lf 136903762043081) (lf 3391749)) (node (lf 84023517546408279781031942) (lf 138001260044443) (lf 6913040483) (lf 3244363)) (node (lf 6375612447) (lf 56630687899719) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 1155205) (lf 14362869846) (lf 1155205) (lf 1155205)) (lf 10920940896786848227366) (lf 14698569875) (lf 16712130775)) (node (lf 10403094675) (lf 1466419) (lf 1794139) (lf 3408153)) (node (lf 31338296188951) (lf 8388976669) (lf 1603340847951945826) (lf 3424599)) (node (lf 1318945) (lf 128107132035271) (lf 59930565189677) (lf 2031623))) (node (node (node (lf 40134926016521) (lf 126457259802696) (lf 40134926016521) (lf 40134926016521)) (lf 102815948431523) (lf 990909030104334484) (lf 1007675)) (node (lf 46731190542357) (lf 12550824083) (lf 68725987057749) (lf 3326257)) (node (lf 972861642219094152) (lf 864796144299262110) (lf 128108608413863) (lf 3506533)) (node (lf 123705863905425) (lf 1925339) (lf 9298240007368016167084) (lf 123155772080156))) (node (node (node (lf 9887797121271134814221) (lf 16644751446) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 7449485359) (lf 1777753) (lf 16980582625)) (node (lf 99516071190661) (lf 1107989974220161174) (lf 6510338139) (lf 3244349)) (node (lf 88521223397525) (lf 46734143692805) (lf 128108608659657) (lf 3359091)) (node (lf 15369347235) (lf 8707854109071898083468) (lf 16174948529) (lf 12886310956)))) (node (node (node (node (lf 1597573) (lf 12886425658) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 8855446076609906966672) (lf 1859795)) (node (lf 9731940489) (lf 132503030849705) (lf 123709622493337) (lf 3514795)) (node (lf 100615985504407) (lf 1126004372998013082) (lf 15504023779) (lf 3178833)) (node (lf 6375596055) (lf 127008023060679) (lf 1925227) (lf 3506559))) (node (node (node (lf 1613957) (lf 1966272) (lf 1613957) (lf 1613957)) (lf 10920940896786848227336) (lf 46734814781461) (lf 16577650871)) (node (lf 14161207443) (lf 3959873587) (lf 16846135515) (lf 3326235)) (node (lf 84626873552489231146975240) (lf 4228341815) (lf 128108474425541) (lf 3391835)) (node (lf 53328528777241) (lf 8560262142083443769540) (lf 68726792233005) (lf 12886147096))) (node (node (node (lf 92919001325701) (lf 1966287) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 47834326425623) (lf 1135045110511911098)) (node (lf 46731190509573) (lf 1499191) (lf 68725718556749) (lf 3473717)) (node (lf 87421711769747) (lf 106115624206496) (lf 8781695141208057757862) (lf 3424615)) (node (lf 6644097059) (lf 6241755205) (lf 7449960551) (lf 138548935098396))) (node (node (node (lf 112711552868493) (lf 126459138850916) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 53332287348809) (lf 16712081601)) (node (lf 117108525670533) (lf 31339772813353) (lf 1008928926708908190) (lf 3277119)) (node (lf 121506572230805) (lf 117111747322053) (lf 132506789404841) (lf 3252619)) (node (lf 15369347241) (lf 909391) (lf 974931) (lf 12886376500)))) (node (node (node (node (lf 1597587) (lf 16107651130) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 5704933395) (lf 2023543)) (node (lf 14026940553) (lf 106114751766673) (lf 136904298930377) (lf 3162383)) (node (lf 118209782210711) (lf 3959857181) (lf 15504007331) (lf 3375445)) (node (lf 12819112095) (lf 1646665) (lf 15906726115) (lf 12483354682))) (node (node (node (lf 581639) (lf 14362894422) (lf 581639) (lf 581639)) (lf 15637749897) (lf 12544200348022960848916) (lf 16712016089)) (node (lf 1220629) (lf 12282405043) (lf 14698569883) (lf 3424547)) (node (lf 84628054252200188107210760) (lf 11732412989545260630046) (lf 1062977070778040516) (lf 3440993)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 130307900350637) (lf 16644243480))) (node (node (node (lf 110511187435657) (lf 117661971955796) (lf 110511187435657) (lf 110511187435657)) (lf 15906218155) (lf 103367511432038939215052822) (lf 8255299647)) (node (lf 99516071190675) (lf 93694038668630720082395158) (lf 123709890863261) (lf 3408183)) (node (lf 120409073868947) (lf 811075) (lf 1908841) (lf 3211625)) (node (lf 1466531) (lf 14832771277) (lf 132507192058031) (lf 12886278184))) (node (node (node (lf 918828892453707908) (lf 16108011622) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745452199) (lf 53332287332377) (lf 138554573062336)) (node (lf 7822230218758660702340) (lf 1531963) (lf 53332690051105) (lf 3227975)) (node (lf 8117288054694580748428) (lf 125908377247941) (lf 132506789388489) (lf 3375485)) (node (lf 12148121733) (lf 1958095) (lf 1007667) (lf 126455917625396)))) (node (node (node (node (lf 9592613174099549683717) (lf 13423345736) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 1384489) (lf 14698586323) (lf 7986798679)) (node (lf 7674638256168252833928) (lf 132504104607913) (lf 8265118743802991411352) (lf 3293455)) (node (lf 1253401) (lf 8389091357) (lf 57731139264581) (lf 3490133)) (node (lf 14966579355) (lf 99135164195684672269221896) (lf 16040943787) (lf 1695879))) (node (node (node (lf 1630343) (lf 2031811) (lf 1630343) (lf 1630343)) (lf 32438747488291) (lf 117112149942421) (lf 8389615723)) (node (lf 46731190509587) (lf 12550856883) (lf 68725987057755) (lf 3506473)) (node (lf 119307280507029) (lf 106115691372719) (lf 108203214782563847118798918) (lf 3375461)) (node (lf 106113677893785) (lf 1794253) (lf 132507057627309) (lf 98966515908636))) (node (node (node (lf 7379382255801213173892) (lf 138552693194836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693907596) (lf 9076798002144061571222) (lf 1720442135247568958)) (node (lf 117110136283283) (lf 93696104730989123407757334) (lf 9298167940976811344076) (lf 3522871)) (node (lf 2214830107) (lf 1859779) (lf 57731139051561) (lf 3244399)) (node (lf 11611218083) (lf 13758931085) (lf 16175194349) (lf 126455112319016))) (node (node (node (lf 1302663) (lf 16913399932) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 119311441764553) (lf 3252619)) (node (lf 30238650343447) (lf 105015911211163) (lf 12986944727638820388896) (lf 3457353)) (node (lf 990879889489035404) (lf 7822338331541218279556) (lf 128108474212521) (lf 3473789)) (node (lf 1026915284316078212) (lf 53331750363153) (lf 13651140118577370775602) (lf 12886392886))))) (node (node (node (node (node (lf 1106053) (lf 16107618358) (lf 1106053) (lf 1106053)) (lf 56627600613411) (lf 132505178546321) (lf 2056419)) (node (lf 5435957257) (lf 106114751783085) (lf 119311441666201) (lf 3449251)) (node (lf 87421443301523) (lf 855786745484361882) (lf 7181475939) (lf 3260747)) (node (lf 2080595991) (lf 98530627489893313900199942) (lf 9150666052579048063176) (lf 3408255))) (node (node (node (lf 13221601413) (lf 15033958496) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929608) (lf 8043744303020015894674) (lf 16712130743)) (node (lf 12013707411) (lf 3691421747) (lf 104576584825608357357961242) (lf 3424537)) (node (lf 31337759301641) (lf 1423169371576303644) (lf 1603338648727339076) (lf 3473751)) (node (lf 18144022470681) (lf 119310502125705) (lf 68726792478765) (lf 2031751))) (node (node (node (lf 40134926082057) (lf 16107765832) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 990910679573102740) (lf 16980598971)) (node (lf 29138736029701) (lf 1482805) (lf 53332555767837) (lf 3375413)) (node (lf 972865490711134344) (lf 864796144030826654) (lf 131407143526599) (lf 3539301)) (node (lf 123708011454617) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 126454307012636))) (node (node (node (lf 86321394720901) (lf 138552827412566) (lf 86321394720901) (lf 86321394720901)) (lf 7449468971) (lf 53332287348821) (lf 16980582593)) (node (lf 117108257235077) (lf 1107986125593821334) (lf 6510338135) (lf 3277117)) (node (lf 88521223397517) (lf 55530236715013) (lf 128108608659625) (lf 3391859)) (node (lf 15369412771) (lf 663631) (lf 8892402629997261095088) (lf 13087637548)))) (node (node (node (node (lf 1204359) (lf 13087752250) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 1728595) (lf 1859763)) (node (lf 10805715085) (lf 106114751766697) (lf 136903762026697) (lf 3522821)) (node (lf 118208171548823) (lf 1126002723126591642) (lf 15772459235) (lf 3342673)) (node (lf 86441664369572614550798358) (lf 7896134315035445444742) (lf 7449976939) (lf 3539327))) (node (node (node (lf 73735) (lf 2031808) (lf 73735) (lf 73735)) (lf 11879653543) (lf 12544200349672429731908) (lf 1117028512710705334)) (node (lf 12013756563) (lf 3691405347) (lf 14832853147) (lf 3522847)) (node (lf 84628054144109948558278664) (lf 4228341791) (lf 15906709733) (lf 3318163)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 13429720636300764741676) (lf 10201096216))) (node (node (node (lf 110511187370117) (lf 2031695) (lf 110511187370117) (lf 110511187370117)) (lf 7315267629) (lf 103367511432038939215151174) (lf 2072701)) (node (lf 46732801187861) (lf 34638441930775) (lf 68725718556701) (lf 3506485)) (node (lf 102815008792731) (lf 565315) (lf 9076843046387410583718) (lf 3457383)) (node (lf 10699552943005631823907) (lf 7315497029) (lf 7449927727) (lf 94569274638376))) (node (node (node (lf 95118293049477) (lf 16107995236) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 53332287348761) (lf 16711950529)) (node (lf 117110136348821) (lf 31339772813337) (lf 1008928926440472734) (lf 3350935)) (node (lf 121506572230797) (lf 125907840344261) (lf 136904835915977) (lf 3449251)) (node (lf 12148088965) (lf 1712335) (lf 974899) (lf 117659824472116)))) (node (node (node (node (lf 1597603) (lf 16644522042) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 6107619411) (lf 974951)) (node (lf 11879587985) (lf 132504104607917) (lf 136904298930329) (lf 3211535)) (node (lf 6715326495144419672198) (lf 8389091381) (lf 15772442787) (lf 3391829)) (node (lf 14966595743) (lf 44535120453701) (lf 16846266603) (lf 1572871))) (node (node (node (lf 1122439) (lf 1966147) (lf 1122439) (lf 1122439)) (lf 1044931881915957384) (lf 12544200349672429617172) (lf 136905708339416)) (node (lf 15944596496403) (lf 12550840499) (lf 9224371956933029675162) (lf 3375401)) (node (lf 84628054252200188107194376) (lf 106115691405495) (lf 1892455) (lf 3490145)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 139104127639725) (lf 138548666662936))) (node (node (node (lf 110512261177481) (lf 126458065109076) (lf 110512261177481) (lf 110512261177481)) (lf 130303739125901) (lf 119311441649815) (lf 1720442135784570974)) (node (lf 117108257235091) (lf 93696104730989123407855654) (lf 121510330736797) (lf 3424567)) (node (lf 981871590655615122) (lf 1614019) (lf 57731273498697) (lf 3195245)) (node (lf 1859747) (lf 15906513101) (lf 1080995317913796814) (lf 13087604776))) (node (node (node (lf 9961593105864873607174) (lf 16644882534) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 48933972287513) (lf 3187075)) (node (lf 7822230220957683957892) (lf 4228341803) (lf 12986944728738600517712) (lf 3342663)) (node (lf 990879889489084564) (lf 117111747289221) (lf 132506789388457) (lf 3391869)) (node (lf 15369412781) (lf 1712209) (lf 811091) (lf 16107601972)))) (node (node (node (node (lf 10000343173) (lf 1572943) (lf 10000343173) (lf 10000343173)) (lf 57728185999399) (lf 14295916691) (lf 7986798647)) (node (lf 1204243) (lf 132503030800529) (lf 9150593986187843240088) (lf 3326223)) (node (lf 18143619768341) (lf 3557138461) (lf 59930162520133) (lf 3539285)) (node (lf 12819095703) (lf 99135754527523827993837576) (lf 9224444023324234498218) (lf 14362402902))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 990910679573217476) (lf 8389615707)) (node (lf 46732801122323) (lf 12282388643) (lf 53332555816989) (lf 3522857)) (node (lf 119307280507017) (lf 106115691372703) (lf 108203214782563847118798886) (lf 3391845)) (node (lf 106113677893777) (lf 1925325) (lf 130307497500845) (lf 12886179868))) (node (node (node (lf 7379454313395251101828) (lf 125358687682646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 9076770979996205891734) (lf 1720439936224313406)) (node (lf 86321931657349) (lf 105015642742935) (lf 9298167940976811278492) (lf 3391803)) (node (lf 2214830101) (lf 1613893) (lf 1621353597059760200) (lf 3285391)) (node (lf 12148088995) (lf 15906611405) (lf 16175194321) (lf 16107503656))) (node (node (node (lf 1695903) (lf 16913465468) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 136903762043093) (lf 3285391)) (node (lf 47830836387863) (lf 138001528610987) (lf 15101206689) (lf 3490121)) (node (lf 1302559) (lf 8412634141899923931268) (lf 136905372803273) (lf 3506557)) (node (lf 1026919682362589316) (lf 12396576851988690042896) (lf 2056439) (lf 117659958689846))))) (node (node (node (node (node (lf 1204357) (lf 16644489270) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 8855446076609906966728) (lf 2056403)) (node (lf 5436088337) (lf 132503030849709) (lf 136903762043033) (lf 3457285)) (node (lf 100615582834835) (lf 1126004372998078634) (lf 6778806307) (lf 3293515)) (node (lf 6375596059) (lf 98531217785703672605851654) (lf 8855486620552901755048) (lf 3441023))) (node (node (node (lf 1220741) (lf 15302393956) (lf 1220741) (lf 1220741)) (lf 10920940896786378440712) (lf 1744981) (lf 16577781975)) (node (lf 14161191059) (lf 3557187619) (lf 14967087323) (lf 3490073)) (node (lf 31338296188949) (lf 1564735) (lf 1603340847750594628) (lf 3490135)) (node (lf 53328528793625) (lf 128106595147913) (lf 68726792429645) (lf 16912539772))) (node (node (node (lf 84122371432581) (lf 16644636744) (lf 84122371432581) (lf 84122371432581)) (lf 1053937981860438178) (lf 1761367) (lf 16846250171)) (node (lf 46730922074117) (lf 1387139475112869908) (lf 68725987057741) (lf 3391797)) (node (lf 972865490711117960) (lf 12953575601) (lf 9076870068535266394310) (lf 3359079)) (node (lf 8265006124671624773776) (lf 5436448837) (lf 9298240007367613317292) (lf 16107405340))) (node (node (node (lf 95117487743109) (lf 16107962464) (lf 95117487743109) (lf 95117487743109)) (lf 4228243495) (lf 48934106603593) (lf 16980517057)) (node (lf 117110136316053) (lf 1107989974220062870) (lf 53332690001951) (lf 3326269)) (node (lf 121506840682651) (lf 55531042086981) (lf 136905372803303) (lf 3424627)) (node (lf 12148121769) (lf 647239) (lf 1007735) (lf 16107536428)))) (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 5839167571) (lf 1728691)) (node (lf 10805715081) (lf 97318390276241) (lf 119311307448473) (lf 3547567)) (node (lf 118209782161559) (lf 9224227823600260169882) (lf 15369789603) (lf 3227987)) (node (lf 10805829787) (lf 8486430125394151096454) (lf 7449960547) (lf 11275395112))) (node (node (node (lf 188423) (lf 16913006716) (lf 188423) (lf 188423)) (lf 11342766217) (lf 12544200349672429731860) (lf 16712130793)) (node (lf 14161240211) (lf 3691405331) (lf 16846151899) (lf 3178785)) (node (lf 84628054252200188107210772) (lf 4228309039) (lf 15638241477) (lf 3375457)) (node (lf 53328528744465) (lf 8560226109437932765320) (lf 132507057873125) (lf 126454038577176))) (node (node (node (lf 110512261111941) (lf 2031823) (lf 110512261111941) (lf 110512261111941)) (lf 11879686315) (lf 103367511432038939215151126) (lf 1711436586065690716)) (node (lf 46732801122309) (lf 30239992635415) (lf 121510733455517) (lf 3522869)) (node (lf 102814874558611) (lf 581699) (lf 9076870068535266164902) (lf 3506535)) (node (lf 1368227) (lf 7315496973) (lf 13503516619794991923246) (lf 98967321215016))) (node (node (node (lf 112711552966797) (lf 16644866148) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 48934106505241) (lf 16175079617)) (node (lf 117110136283269) (lf 31339772715033) (lf 1004422578034032798) (lf 3547567)) (node (lf 121506840682637) (lf 125908377215173) (lf 136904835915945) (lf 3187075)) (node (lf 15369412777) (lf 1695943) (lf 1007715) (lf 123157382692916)))) (node (node (node (node (lf 873787397950718084) (lf 1572931) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 102157552558725185994768402) (lf 974935)) (node (lf 14027071633) (lf 132503030833297) (lf 136903761928345) (lf 3244303)) (node (lf 7895918115861830975622) (lf 3959791645) (lf 1876069) (lf 3424597)) (node (lf 10671579287) (lf 57729796874311) (lf 15906726059) (lf 1572999))) (node (node (node (lf 1237127) (lf 1966275) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 119311307530437) (lf 2056315)) (node (lf 29138736029715) (lf 12148170915) (lf 1810525) (lf 3408169)) (node (lf 88520954929301) (lf 106115691405487) (lf 61029942616103) (lf 3514795)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 132507057823949) (lf 92369446043676))) (node (node (node (lf 110512261243017) (lf 16107864148) (lf 110512261243017) (lf 110512261243017)) (lf 11879686285) (lf 9076798002144061571270) (lf 1720442135784570942)) (node (lf 99516339626131) (lf 93696104730989123407855638) (lf 139103053717661) (lf 3473719)) (node (lf 981886983952621714) (lf 1630403) (lf 57731273498665) (lf 3309933)) (node (lf 11476983971) (lf 14832738501) (lf 1080995317913600174) (lf 117659019165736))) (node (node (node (lf 1302673) (lf 138553901154406) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 53332287234073) (lf 3195139)) (node (lf 1237015) (lf 4228341787) (lf 12986944728738600517664) (lf 3375433)) (node (lf 990879889489084556) (lf 125907840311429) (lf 136904835899593) (lf 3416479)) (node (lf 15369347205) (lf 53331750395977) (lf 811059) (lf 16644472884)))) (node (node (node (node (lf 1122437) (lf 1695936) (lf 1122437) (lf 1122437)) (lf 57727112241161) (lf 14698602707) (lf 7986667575)) (node (lf 5570224147) (lf 8855301943827497320592) (lf 9150593986187843141784) (lf 3277079)) (node (lf 13745439023113) (lf 8389042221) (lf 59930430971973) (lf 3359063)) (node (lf 14966579351) (lf 99135754527527676485877768) (lf 1941613) (lf 1966087))) (node (node (node (lf 22541666164741) (lf 116561655005256) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318609451) (lf 990910679573217428) (lf 1007723)) (node (lf 15944596496389) (lf 12282388627) (lf 68725718605909) (lf 3326251)) (node (lf 720660063086346376) (lf 105015911309487) (lf 108203214755541699262988326) (lf 3424613)) (node (lf 123708011454621) (lf 1794243) (lf 139104127393965) (lf 116558702215196))) (node (node (node (lf 7379454317793297612932) (lf 126458199326806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288719399) (lf 9076798002144061472918) (lf 14093861976347205419070)) (node (lf 99516339658901) (lf 855784546461073558) (lf 1826911) (lf 3522875)) (node (lf 6241394717) (lf 55530505183301) (lf 132506789404901) (lf 3342703)) (node (lf 15369314467) (lf 14832738445) (lf 16175194289) (lf 16644374568))) (node (node (lf 927837191354318982) (lf 8781505959783715651750) (lf 119311441764505) (lf 3326211)) (node (lf 47832447000599) (lf 138001528610971) (lf 8302034753247350751392) (lf 3162443)) (node (lf 2214846487) (lf 8412670172895966150788) (lf 136905372803241) (lf 3539325)) (node (lf 1026919682631024772) (lf 132505178579145) (lf 2023651) (lf 123157516910646))))) (node (node (node (node (node (lf 1335429) (lf 138550679928886) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 8265082710607389065360) (lf 2056371)) (node (lf 5436219409) (lf 106114751783081) (lf 136904298930389) (lf 3482023)) (node (lf 118207768879251) (lf 1126004372998078618) (lf 6913024035) (lf 3342667)) (node (lf 4228112407) (lf 98531217821735768159698950) (lf 9150666052578913616040) (lf 3473791))) (node (node (node (lf 13221666949) (lf 15436611686) (lf 13221666949) (lf 13221666949)) (lf 89464347826477860678582280) (lf 51132995624981) (lf 16577781943)) (node (lf 10403111059) (lf 3557187603) (lf 14832853203) (lf 3522841)) (node (lf 31338296188937) (lf 34638576148527) (lf 1603340847951945796) (lf 3539287)) (node (lf 18143888220177) (lf 128106595131529) (lf 68726792429613) (lf 85772107743256))) (node (node (node (lf 92918464454789) (lf 1966159) (lf 92918464454789) (lf 92918464454789)) (lf 1053944579064422562) (lf 48934106587159) (lf 16846119099)) (node (lf 46732801155093) (lf 12148162708) (lf 68725987057693) (lf 3424565)) (node (lf 10404368998033204142098) (lf 12953575585) (lf 9076870068535266394278) (lf 3408231)) (node (lf 8265006124671624741008) (lf 6241787981) (lf 1957999) (lf 16644276252))) (node (node (node (lf 95118293082253) (lf 16644833376) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 48934106603545) (lf 16712081633)) (node (lf 99516339626117) (lf 9076653868811560468630) (lf 6510338079) (lf 3211583)) (node (lf 86322065875085) (lf 55531042021381) (lf 132506789404873) (lf 3506547)) (node (lf 11611218053) (lf 778319) (lf 974947) (lf 16644407340)))) (node (node (node (node (lf 1335443) (lf 125356808634426) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 6107603027) (lf 1126035161941164210)) (node (lf 11879456905) (lf 132503030833321) (lf 136903762026649) (lf 3195149)) (node (lf 118209782145171) (lf 3959857197) (lf 15772475619) (lf 3277139)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 16040960235) (lf 11543830572))) (node (node (node (lf 319495) (lf 14227767363) (lf 319495) (lf 319495)) (lf 15637749927) (lf 12544182333624451366932) (lf 16712130777)) (node (lf 7748434236364146507923) (lf 3959840803) (lf 14967070875) (lf 3391779)) (node (lf 84628054252196339615170568) (lf 4228309023) (lf 15906676933) (lf 3408225)) (node (lf 10625473221738958618640) (lf 8560262138234951729288) (lf 132507057873069) (lf 16107372568))) (node (node (node (lf 92919001391241) (lf 16913129596) (lf 92919001391241) (lf 92919001391241)) (lf 97318390292621) (lf 103367511405016791359471638) (lf 139105000063196)) (node (lf 86321931657363) (lf 34638307581975) (lf 123709890928797) (lf 3359031)) (node (lf 120409073885339) (lf 680003) (lf 9076870067985174806694) (lf 3178857)) (node (lf 1400995) (lf 14027432133) (lf 132507192090855) (lf 102265856147496))) (node (node (node (lf 918828891648401540) (lf 138553766936676) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 53332287332425) (lf 138555110064352)) (node (lf 7822122132367603810436) (lf 31339638497305) (lf 1843297) (lf 3211591)) (node (lf 720662262378037388) (lf 117111478853765) (lf 136905372803301) (lf 3219847)) (node (lf 15369314437) (lf 1827023) (lf 1007699) (lf 125356405981236)))) (node (node (node (node (lf 1089541) (lf 1597632) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 14430150867) (lf 974903)) (node (lf 14027202705) (lf 106114751733905) (lf 9150593986187843240136) (lf 3260687)) (node (lf 7896026205551422750854) (lf 8389091373) (lf 59930430972003) (lf 3473749)) (node (lf 12819095707) (lf 44535120453641) (lf 16846282987) (lf 1597575))) (node (node (node (lf 1368199) (lf 2031683) (lf 1368199) (lf 1368199)) (lf 58826892337187) (lf 121510330785989) (lf 1024123)) (node (lf 46730922074131) (lf 12148170899) (lf 53332555817045) (lf 3457321)) (node (lf 84122774184073) (lf 106115691405471) (lf 61029808365639) (lf 3539297)) (node (lf 88521223381137) (lf 1679555) (lf 132507057823917) (lf 94568469331996))) (node (node (node (lf 6198790635083801870468) (lf 16644735060) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218125) (lf 8191327264458147414166) (lf 1720442135784439870)) (node (lf 117108525670547) (lf 93696104703966975552176150) (lf 139103053652125) (lf 3506487)) (node (lf 1286173) (lf 1728707) (lf 57731273269289) (lf 3211631)) (node (lf 15235113123) (lf 15906480325) (lf 1080995317645164718) (lf 125355600674856))) (node (node (node (lf 1433745) (lf 2031856) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 123709622509781) (lf 3227907)) (node (lf 30238247673875) (lf 94905178124557991190806554) (lf 12986944728738332016672) (lf 3408201)) (node (lf 990878240020267148) (lf 125908377182341) (lf 136904835899561) (lf 3441021)) (node (lf 15369412741) (lf 53331750395921) (lf 679987) (lf 138550545711156)))) (node (node (node (node (lf 13221568645) (lf 14228652116) (lf 13221568645) (lf 13221568645)) (lf 10920724719606218145800) (lf 14430134419) (lf 16712130791)) (node (lf 10134659219) (lf 8855301943827497287824) (lf 9150593986187708924056) (lf 3375385)) (node (lf 31337759301653) (lf 8389042205) (lf 13134568226422340206660) (lf 3408215)) (node (lf 14966841503) (lf 99135754527527676485861384) (lf 68726792478821) (lf 1966215))) (node (node (node (lf 22541666230281) (lf 117661166649416) (lf 22541666230281) (lf 22541666230281)) (lf 102816082665643) (lf 972894631594852500) (lf 1007707)) (node (lf 29139004497941) (lf 12550824099) (lf 53332555767885) (lf 3309873)) (node (lf 972865490711134356) (lf 105015911309471) (lf 108203214782563847118569510) (lf 3457381)) (node (lf 106113677861009) (lf 1925315) (lf 9298240007368016167116) (lf 117658213859356))) (node (node (node (lf 15944059559941) (lf 16107880534) (lf 15944059559941) (lf 15944059559941)) (lf 4228259887) (lf 9076798001593970114710) (lf 16980582641)) (node (lf 117108525703317) (lf 1107989974220161190) (lf 53332690034775) (lf 3195197)) (node (lf 6241361941) (lf 55531042054213) (lf 136904835916005) (lf 3482023)) (node (lf 12148121763) (lf 15906480269) (lf 16175177937) (lf 138549740404776))) (node (node (lf 1187857) (lf 1450033) (lf 136904298930391) (lf 3350935)) (node (lf 47832447049751) (lf 102816351084699) (lf 1859683) (lf 3195211)) (node (lf 4228128799) (lf 1630279) (lf 132506789159081) (lf 3359103)) (node (lf 1368103) (lf 132505178579089) (lf 2023635) (lf 125356540198966))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10521fdc3e307f517361f485cc870f00c41c3438580620e121c1c03107050406016810089f7188c454440786aa13ea1bcc35306f1016e019805a80af00cc02b4059806601621f5c3eb080d10261f58408880b0fac2024115806a045208bc035022d044e01a811289d309c438c4215806e0852109c0370425085e01b821687df0fbc274442386ae108a1bdc35306f5174e1f885d28bab0fc42ea45d787e2175a276c3ef09d913ae1f784ea871f0d541c7438b86aa0e2a1c6c35507190176019805c84eb09d44bd465b87de196a453c035114d14ee280853a935718941c485449353103407e844c86130c2403946078c0e0cc233ac675000123761af839a8dbb1bb436e4093812623723c0c10f05c10a36146807c8ec31e043b04285852a0a1403e49a784820c124d2c64506091bfe1da85cd0dfe1dbc3ab49a388b218242a3475b8c52044417046e987b60f7412c46ad85721a5e3228243060911764cd842a872713cc1c9844a835f01cc0d786910eda1ab222bc4570bfe1172303c6e900e50c263ad869686070c24303830293431674326499f854624a2479c4ab095205bc03588f2895312a42558306933b019c0b7437d86a60df2081c0cf020604fa35bc9270d6e0b124cdc5f30852148a4ccc40d0859265e1f883ed0a9923de17082df021223da4c6c37f1319265601280f2894f129c252845493270f541e883a89323036c0a2498f86760ce403e498d86b60ea24c5c03700721532469c29711a526260868142930f013c04c49858bde10aa4c1c40d089d26062d3886a92ff15c4298497d81ea137422c497b8b3209124bcc14d02e525de14d80530465137e20984df089525d631b865692e70154119497181ee04ba4b7c71d0de91c8627a86838d061c8220ec45b08ba1074274496d88f611624b5c4410886105c24e47078e0e0ed24b4c633112f15ec33846c588e2031c2608133112e1b124b3c5ff08750e761fc839c91b70b8c170827711b5259611682dc92c719144904961892a160402a83ae92bf1304216495d8bde10b24adc0f901ee19e2389c2a305891b16362871311ab0b142fb842c8d6f235435b4959841222da4abc0fd0c3a0b524aac34912a70a44141807c926b06a427c47798c9a1cfe3bc873e8d4f11d449a46a38ed61a8a346c68d0d4d1a4e349807292a30394163494f81d60b1a4a6c44106b60e6a343c6870d6d252e10682de9293030449a4947821e0b8a380c7010769251644b87129287043422d4941892a18ca278c4f1025924be053892e927f1214319493d8196130c49c493b8a4617cc217493988de24e2467c35f119d24e61af8432926f043417049358352010c0994933837205e2498c0c7085d1c0e10482de8cf70ed433d8702864f081419382d2925f06540aa46a58e6a1a92496c10d05c524ae2848625071215842a549298c36081c16949278aaa081c1104925860a0c0c323819502a5248e103855704491c763c0871c92430ae419983068dd31a5c3ad86e8923f042403e491d8b2e183a144c28900f9246e071843e8dfb012c1b783ae8ce719cc37e83b49233163c2ea827b04ea0c1248bc38911da18242a5465b833212bc2744659881a11322f2c65b0bca196248ac5eb0be2195a489c5fb0c6509be13c826f04651c563b58714838b063c0e249118c2e0ca416a490f920601f40a5833f060d240e11f8902921b0db4298490b8c520b82484c38908bd241e0a6880a920b1bfc1da4903867a0c12480c2410615238e19a88e291ff138c32b418d831a23c6183830b032223c247ec1cd046523ee19982e091f3160447a48f7841601f244ac895085d23d6311863291e70b0415f801491e309cc03e48ef8a1214c2476c3890c4a116a27dc61f0c420e3a0e2c4fb038923ae17088e98bf60c1a3bcc75f0ef1239e10482bb05c523961a98355075d222616288890a45238e19b807c91c31cfc3af871691b3082c46c833911bf180417248dd84da236e0c8807c91b30ce416e48d7850e082c11948d58d0e1b22469c28700f91cee3ba873a91a3106421e43cf87620ebc1e7837c8d071a0c39848c98c121434464843e919f103421748cd856e034416348cb91960a2c147882891971f8414c87e49193034c00a480b883602ba39ec76b0e791e4640587910029231e3e887db0cd21f72462c77f0e59230e15b82c69183223435948bf81ca180416348bd8652195a367c12d0d9e1e0434f48bb80e60ed4349876f0dfd22e61e084da916f0b7c171819b022922d6267843c8e671cd4399452d8c6214b421f48b3891e18ca3b9c7730eea1cba458c41708b522be4218669103122b615b80d9058d1d263b5874891570ddc22046d98d1a1b623bfc7810efd22a615882e0914f06540538112914b138c27a48a38f0a1b4e3b586d291430ac410682df0a961534287827b0ba9227e3c2889d8ed61c8244dc4190c1d1b3634686cc9133105c22a48978eea1a8244ac6890d951d863b085f88d371bcc33fc0730cfe1a6a449c4c709e91c660ea82168d8f1b1c3bb46898d121c62123c259039e091a448c7750ee5223e210860e8e8b1e043a2488d8f021b3a445c09f05c519e600080730cea1dbc3494677800219e433b48898d92221e3af873e910b1dd4389488380020ed433b87690e011b1e34186c691031dd4362487f85f2096243ec569041a08ca1dfc3bf0029) (ReplayFast.packedGroup 6 0x295e2d38520823711c408d4a558c3e152c2a2827984f2084a4a2c945025d294e23384c10c9a1dc43bb877b0e3a1c54399811a8f6f07cc0fb81e30f6d27be31089ee8f6f1edc4d884e894a3043c20f88ec948b11c42608a450c99293e3578716949b0bb43fc4a4b88ce26622c6c58d0ec1046e260840d0c2a138c4af844d023613d2524c329055227c4451895693ef0ac4163802503be27da50cc2b1058e07c40ef8a18948f11c44af4a458eee1c542194a4389ba25d2520c183028d06260be818909e91d5e3ab85cc8eab09743aa4a3f84ce09841104a3d9086217c4958870864f0aa41934a3b8be614f251cc7010a0a19da51bc6270a22083c2a3493b8e7622141b3893a946b0c4c3f44a3386521952518c32905ed1d5603986bf8d7e0a021dac5ab076a1d52517c40f085528b63ce8833117528ae0d280f9026128a61a4875b12a50f8e1f183e709e5289e2828520805700ac50b88ba921318944844a2585a6252416a484f807a08a2394c84f002600240088728834f00fc0d3813294472124009800900220052510c32f065a1a4a50fc2610ca9287615882c694370d5c1ac860e879310b41e4842e9433035400a415d82ba10b250bc34f069610ba0c0c17f0302195a50ac34f06a21d824bfc64109ce25fa509c49113b528461928348941f001c0784a0d881e12dc216497f8656195a1b5c36b12fd282e1b585610a61282629187430e821b3434482c50bee24c24dec81d137900ae016802b025d0446088845a940f0dfc2e38544940b1bc43d28383058a14e435886c88e1314042aa85208ce70fec3398708940303042618a0107e1280e23f848110462064261893906be1c5c443852294031a84442893893ff0b7c171819b13fb027c08a49fb889a27e638e869e822304441f7845493ef035438749f588e20304261842c93e709dc10a49f18c8223fa4f7c57513db120431949eb91fe1fea4f4c5450a9609e42ea49e786b6148a4f2c54504f2278e0e6821293c302ec066888293bf194c44f844a93bb12dc25f870691ff185447f49db8ad618ca4ecc9c91399275e34286f10709275630d82070aaa2742278c0fd081a11c436186cb0e3a1a9434484f093a7081c4e8c5010a7913c639584f10859273e2ac835f1275273643d89cb905a19a443c49c99376271a4adc00912b5271e41589c58cca21da4e1c4e109ce22ea4e0c03f035a04ca4dfc411085926f6009801100121c3a4d6c3890ad626b24ddc6631373197c41449b78cc61ea24dac0e701aa1c924d9c6090a8926c615b80d5058d23762ac88dc935f0dfc22b49ad8a8a26a6304845492f70ca430b82a905da1c644a482d292ef0e241d54949840a25224adc01300221c924a4c201121d24661b084328d370f9434d834c922f163c2ea49118c2e0b4a482c195014e045a474c605087920ee19988a106920a0c4a9810910752286145834890770ae416e82e10bf6189c1828241042920e612089a500251a5e1608697002120d616084a909a605340088645060d100620080988967191c25942f985f20d1412c483188ae11643128386902f142c30747e385820afc1de440380a2100c04c47d3829e191c49047a5854a0a9c33b479b8f321ba412c83d908811e661ed83d708811e5e3238763060d1e3e0a5833f06051e3614182910edd1dd630088e88d2b138427187070cf61a5400085050ec11dbe471807d02960c0a3b6c2bf06151dae302843e8ed31834220476785460b523b2c2a305a515262a485fd0a991d8e0a883bc8ebf183415f875386a611023a5c2590b5e16dc009800903f51cd640e824300122074120824300221c3a03dc627114101e603c807a8e57187448840158f3e0052394c7a50e551c963d187288e1f1e54392470d8f361c3a375c78d0e1913a63c786ea87871e641e1435580720d52203c27b122d0fb61f68406871f00dc274438d87da0e3a1c5c3ed07150e1e1f6838c869b0f941a6438587ca0e121c1c3e507050d361a68386870b0d341c24383869a0e0a1e1c7970785004e00983c2801300241e1401180220f0a00ac83500291cae41d80148e5320e400a4725902e0052387c83100291c363e980148dd71f8c00a43bd877a00521aac35500290d5e1ab8014876f0edc00a435386a600521acc3590029000637580008dcb1bac37246c18dd61b0235ec6eb0d791aa637586a8876b1cac1da40738e5601ca20ac76908291bc63b486f08e0b1dbc48246758ede19d2376c76f0ea51b7e3b786de8d1f1dbc347468b8eda1a2a0c5c6ed0315006637680188d771bb435d46ab8ed61aaa0e5c76b03951a663ba869889471dd425146918eea1a4233ec7750cf91b6e3ba86da8df71cd439246f98e6a1bea340c75f0d011ac63af874a8d5f1d7c37c45f98ece17e2355c7650bf11a663b185f889471ca425144158e1a105234ac70f08290ed638283b483971ac40e546918d5e072a0c5c6ab031501ce34c80728d171a4403946858d2a01ca00cc68b00311a0634280188cfb1a0400c40018cfa000248bc58f0bb217521c9c469072523ce1de88f2921f00b44ad48e58572243a37fc3e90dfd0fc62378948831b0fc448c407b80f60632464c35911910f3e47283ce9223119c4d448eb8c4a245a0d8c2b911d5040e0d88102920715fc4bb46fd891a1bf2454c2b91205071604a81c48e330aa44884415869e)) (q (ReplayFast.packedGroup 6 0x1f2457c866b0f7108262488a12832b0ae419982e105be082c1048b1b05160a5c03e876f032a258c12244918b021242588c3d30811047e30a84e3023d1f265678b1f162a2c0430a8a1309c62c8433487a90f92047c4cb81db03d604964568b04823f103408f812502422c444af4b21963e1ebc5808b15142618dc0ed81eb03da079400a886b0fca169c52988ad132d047e23584c1023d2c7e5678afe823f13d4396872f0e3a221432c811f14952c761eb837c96372b8c1a44b15962a2c663348b178cc621e258ac8290cbe20b2589c8710cd2209a588ca830cb12c3e3f986690fd12c363dc866912392c2e1a4827d15c52c2640f866310b12c1e412866910d52c16387866900292c0e21e843b01b20d4a580c66b0cce20a257fc82115fb19a442f427384e6091257dc2b706420b1c06a87ba95f31fb417587fc95ef185c510869315e7139c32b421791fa085a577c4b5034213d255fc6690f51284e411866910c9265e40f898b8cd22152248c4910c651ee63dc87f8923b200c17587f28f931f24410882908d6199c41147c98cd619a4432846b10bd1f063d486690f5d1ee63f482eb0f511e9e31484e310c104560ca81148a9b037c24684428a87016c0a1401b827e006c0a143a38fa20bbc3d443458fa20a7617487f8851b0aec1aa426f88e6156455f41fd800a003c0fd407b841a15b4319846100f62bbc0fe828d068a0b7c16e860b05760ae401a854b06aa29d41bf838b0746125455d8a13046609bc08a81e70bba01d414e86630a861efc3d387c10f7a1ee43e4861509c6031c2608a848a870c443f943458ada18cc146820d04f6011c2a5803907160e8c24a8233116e17741a24047841a15b42a18af3008e1774119428d841a15b42a6854713160e2c3058495116d07f6577807b0ada18cc1068997000a002c00782bd05c60b7c0cd891d0a9a151c1d18509046607f4136828c923b083403d891d0cd2197c3dd87e915eb0c7c416491d857a0b7c13d82e301522bcc48e85d495df08345778947857a251a577c56d0c662bc41068aef046609bc2ee820d15e6152c22982e305ba0d1615d82b9068a0d5455881e700ea0a72579c50f0ba92bc6106856d0a9a151c229860b05c52bbe2b68633041a011c22982e3057600741aa4047806608342b689970a9a152c301860b0a220b8c16f8a1b033609ec023807c80f715b4319820d132e0ac417182df006a066c5778af108a615342a5827b0c06144403d807d14360a24023887c95e3083415882e3006a15b445b89410716152c0f581db0c06286a577c20d05620b8c04f82c687470e8c1c54aed942619c24efc2b3060d237e30f856d0c650b7646f82dc8a730e0430a846909c614e42f685f313bd28e64ae864c816b0a9c05a82c4897712ec27084f485cb140c51c4287852e0a1c4c7807d02120b92575c10d0c5211f4458491f8c4e247a574c145031e0502571c1bb15c52b9e2e7850f13552b962e7850f0a8d2b8e0d9807c80df05cc0b783dd00dd09e6284892b04f226aa040c083010213da409ca75102528ee51d844a95c311ec31949fb882e11ec21e44e5834a13944fd81308cf30814100867895bf06740894add911a1d1416b853d01ea0dfc22d4adb8c3603f4236838115b6113c2fb85f305ae1b5429e4adb8c361c9c39186d90d620b5c2fa853c8f230ad415b879095170bb45454ad988e2130427a48c58cae231427a4ad7882e11ec3108a6f11622a940ce843d15ab12941f74ad3816e031433a4ad194be0b5a567c62114e515de2bb8632959b06e4565c0df027d2b262ff843e958f22142154ac5864a06841a44ac38c3e157c3194aaf955e13ca38bc6b10e2d2b062f6864c957f0d7c44a4abd886a29843074abb8b022ae6245863292df25bc1cd4ab7881a031c4af4ab5800a00a40128769116d2ace0d488928a9b15b42a64ab184f60d02527ca4f073d29ce2408a7287271ccc1c9842a8ee719343b984f2955f1a0c2254a7594ea2022556c57b0c652aae2b5861f0c652aa60218922954f0aec313820f05cd29f653e84508d9f1b3c3b34aa588b611540ce809f02252a3636c87368daf1b5c36986fb0f0a2a323adc45708b61074306819f0eb52a8e1c68481070d0de61bc85309543114c2a54a9b8c7a2a6a54fc40d08952a7620b843a953718fc45d4a9981ba0b1a54bc0e3087e007c0a04a958c7e194a549c36f12352a4607e846b12ae17dc2264a8f8be61492546c44d0bde23fa545c5f70bd228924f0c4b7097e27821bcc02906f12a262a985010e3e1d2639d85228a7314e43a687490df61e1422585ef14b52a1e2618a85881a10b42258a83910a1c7a470c8e1085522560638894950311344fc812c94ff06a40964a7d8df61d3253dc5090a9529e607a84dd106129de306843c94eb19a44084a738b0218ca538c809063228d418b87bb13ee1f82537c62108f622621fec3fd07c10a6e138829a934f0afc4d34a6d85820534183429b83aa0912144c29b0511282615882de91f70ae447d489585de28242fa85f3112a0b12535c6a50e6604b44be84f48dab1ac436a4a69887a299e013837a94cb00f405e813294c717c432a491f931e0b7c1708211123d298615d82bd06a5297e15582ad0ce91c8623887210e552976351873094b718542718652940f185438e877f0896281c3294a4985da292252cc45d1271) (q (ReplayFast.packedGroup 6 0x20a25a5c86b0ab2210a5a4c36909a610ea5a3c36f01d210fa1cec485092a1ee2020c041073924461948910968b0acc16348b9877622e2480c14f0c8e1f8c4804b43818e10b249dc0c5127526fe05b89be8cb7196c4014b41866a0c0a59fc4c108652cf632b82690ca528e60d6803f02612696305859a913722144488a388edb221446a469d8c8a1db232dc6691009117e323814f060d0c362ca89a4861306ec031817882030c2434e810083af0ae43148417116229bc08880350cb6191c44d84a5061a075c22f4b3b94360efc1de8648967315ec55c4b37922a24a258bc43d162e2c3259ac41711322a940ce8b0d000a044a599c6d90e851ca62dc85af0e512cc60a7817695e3090c2d785cf0b3512ce0a784b2953318242984a15809e04f23e4c60115310f9e50a83e68d2b187c3e445c58ada2bc20a8c00b02a101ee313807a8b8317041dd85c487cf0f9c34a4b2d85da2aa2512c2ed14492b9e30c8b2c86bb0d2c1ae46cf85d61b3a33cc02f0cf12a2e1a78a8a9523187454849c387ce270a22fc60908bd28b64238a2c822318a40884839857e20e246dc96311b502d617780b484f3158413c4ab788e22ada55fc2e90e251d7e160875e95470bb455f41518c8e0542090c1190241250e314894294171424505436b8b6a0daa34dc0310d3501e603a80788f4f188c3d349478c52251a509cb01142527464e887dc92b7159c5734791909a256a38bc2b30f2100e601c8aa287db00e41f6438d80720e321c3c039070d1006033840083ab075410a442f8a0210341c0846506be14f438b842e965f03d40d0813e965b11941c0840d0a02154c1af85230e721d0438e86f90d12113c1cd842f01ea00ec058814096571ce42914b29891e001431086230bfe038c0248a9715d2045a591c08d00b52be6121830a95c30db421f41c580aa05141d881c5028129fe07e846b14fd2afe103855715b52af642b841710c11e5e28085530a4109ce0328005005200741268251060e02641f0816502a5091619a830b039e09120a8c1510582003c00283c10f2e09cc1854ab5857a1c922b1c20d0c4e158a53ec0e90e4929ee19982b905bd299e31480a6949f25640ec87248ac7158c53d49d185de1fd24d0ca61113522de33188749017198c43147d792c622da3e4c5090a8a27a41dd858f06f10e2e2848499071615144f485970b1e14c41bb8abc8f7300e41c5452f8572082c19e82de88bf10ec21e8027013e0d621a0ca4f08550a5e47f87ea8457029c1704209877212944fd8a670875049e3fa82eb1009048e3eb87ef05d21ffa090c82900b319a432f80590f7220b40ed81eb160a26c43dd81e506421f8208fc62115c1016655f86670cbe19a4104862308be2be44118821105a206423a87c900b2047c012870e823f047c40f863709c60af406b809f05c20c9447f87890e662acc3dd40598c46117c3348af90f922afc32f882d04122064333882308ea208408f881f09c618541c5857d00b2209c1c0829703fe082c11581230e1e0af420d812708a203d4090880b05c2131c0cb8341029a1eea093c38108ea047c40f863709c6185438f87230e3a227444886af0d621cb43c28a5b0b8e24e44128127088212d427983f31342178a093c47506b614bc2f183f309ee049c1cc49398aa62742091c29703fe08243348abf1032117c4108af90716197c4168667104611d408f881f0c460164413838109c618540f788250246154c28084b50a7a048453e4297841219a455f89391032117c4108af90716197c4168667104611d43118059104e0e0431b8b2909c6185417182df01ea0c94228889f11fd0166311857d00f608342a4854b0bba1744305887d008e0a5c00e8059011202344a6c14d02dd1f2600787c8824318dc31180f50242231419282e1057229c2091c82115f22ad40ff820d104e0e042a985010a7a1d3437c86fb089611442058123129924e622f86670afa082447a81db093207ac1588939058d0a5e10682970a9124e606c8b0488bf188c2be8ae1132e197c334882d0c4619a422f83250e0624e459482e1165a2c8a594c2b9146a29d249cc62308be0c9438184fb021e2caa22fc669041220643338a13157e19a4260845f0f06221459487e9018e24e453981e910492ca626082b1058e07b405889391049117e31b86230afa082459485c715e22cbc005841f021e0e1c22f84dd0cae184c5894b2f8cd22cbc0ed81d914e61fa2597cb2b0e1e2cb63f48b2d03ce1f82596c24914e52cae0f58b04965318dc334857d0caa184c5948af116252ca630985dd104e184c595820d10fa007431187e90562076c5944b2b8c46209c1068a7114e60ae40f381d916530b8c0878b0495e3188c5788632964f0fe427b4b25829a05da1aec35d06c6220a591c10f0e1d2c8631b8652963f076c0f58356962f134c2668008961b10fc21e83d506f52be60058003001a1c3a4b1c035006e0b8a4acc01d04651f2615d89588e070aec38142098f821f241048b0c8edf11ac08f42098f8208243b7896316292ac610682e292c7188c55d8963103d29ce18e87e092c711c4311811f14e620823b7c7c90ede2c64334828a8edf29d433487c90c462c5c15c833305be00dc3f98849032a124618f87c4822b0fcc01d83ac814f029c08a428b86261fca104c28b0c46082214bc2df05c6066c558428b8f82) (ReplayFast.packedGroup 6 0x48c0c8800d000e240400784230c1e18d419e82fd00fa05dc0db80f0874b0904006800712021ba40b28b50874309040c882590c4e083c288829f0c96048c006800712020e8437485b3002619142c788e5146e153c27683a5080113b60068007120209040c881e103b2077c3a58123053e0e84374801304b2163c51b858709da090412c8511041e077c31381d90fde13543e644ed83b200340038901048206440f0825907421ba4009858f146e0afc288820f03be1d2c2c381230c4e10e43e8886b09da21521d0c00d000e240412082bf0a22083c0ef81d903221d2c12c86270f1e048c007817502f203c431a833d05fa01f40c68a370a9e0b8c08681370f720e8404c46358c4e083c16f443988720034003890104821e340ec819103be1d2c335887688730a7c31b8439001a048c003800f048206443c681df12020a7c32585b302f203c441d80b103b21d2c12c859d100621543f987db10ca130455f86c70c9917761338261044516ce37484d888730034003890104821e340ec819103be1d2c0f0812304b22c742ce829f037a06e457181bb1622015c19a89a70c6a10e2295c0c7098211c4326877d0eee1b3438a88d4887321ac42a87f30fb621943d78a5304de217c421843910ed135632582bf089e14ac3f484d5086e0b7c3dc833d122e153a26ac4d5103d14ae2278aec89fb18543f544ed946e153c2b587b9108610dc13787ae89af09040c88259001a001c480880710710a7614e87e88757074c2b285dd0a8d0a7e0c88241001a001c480829f075609640ef878d116a190c416429f801a001c480829f0b6621e21bec46706f9113e3118a7a86fb103407e844e853f0034120819104b21e3414f882c868719142ea429f848200340c882590f1a07640ef81d3039a048c003890103c20afc0078643060a0c2c1368197053e023c04b882b0fd21f44412881f0c9e135c1a1837d0026188c2cd860f0bae108c21b843909ab1ea41378818887312044bb44378c4624b2203c0c70f610ece49388c1133d0eae2d9872883230034003890100da1fdc41c412384820eac4d3800d000e240441c860502460ecc0c8879a8767048c00682410606052c0b0895510550eae3fb81d9001a001c48082410246077c1d5874b10ed0eae0068241024606463c6882a82470afc120805d0916048c302830b0fda182418281cd0fee00342958197076609641d5819103be22d41a38828875715ac203854683230174245800d000e240415f81df09aa14ac091860504820c1445a830b032e1fdc0f087ed15760ecc12c8191075613b421b859d0fe110de26784fc8757024421c419180ba122c09182bf0482181418287f703220034295830b032e0ecc12c859d039a1fb43048abb000e24040f081df116a13541d583d30026163c21b854f087210043f8c7f1066620a23f8c3250fb621e442f88650c6e23fc3c587830d9a1cec448864d096a05e405887f10e1221aa3f8c7f1157e200221ccb01162110de1d0854707190ece245809304da01f4047809703220eae1d983ab0ad60e320c8c439086e05e202ecb010fda0afc0ef8241001a001c480805d01be123c5a686090c0a0c1418587f7116a07644f582590322073424787fd0b0a18ca4f5c197012609b403e808f028922d615f8241060a0c2c0cb87f7001a001c48089ea80bb077c120800d000e240402e8839060601b40a588b513d70a140ec874a916b0034003890100ba20e44d38241060618140a5882912a61e6c0b0834890d30a1441445bd90f20a5e31b88fe80bb003402e87f701260a5c0cb828504821e34414452b882e11ec091429784820034003890102ea1a742698012832316c414b405d8fee1fb415f81df0482003400389010b7a076402e82590e9614ac0e681d30b0a21a400984d303220f4c03b809915c620a20c8c8e30ffa0bf40ba8191038d1ff6307818d0ff921a6322858f0c1e1ff62a784170f711fde120800d000e240403680670026238c289869d0c8a065c472834304f6095c2cd45bd83b213540ef8241001a001c48087f70f1e0ccc19e807d00ce1d2c33844d5801a001c480864309aa193c2d9c5bd0b66004a3fbc7ed023e1ee4003805d03be090400687f70ffa07340e9854b0fa2208441388190ff22a8c3d447fd868e238c033809904b20f4c20247f78482003400389010cd21d2c03680130a261a7432285af032e166c13d83428fdb17fc31781228e9709642dc874a852f16ec0094123848200340038901057e2d345a480131072144c34e8645064a065c307862303c2201c434825903be16cc2d781d910d209642ce816906b6188430f86230ffe048c45a80b10cd61f4441285270e861b343f98abf0ff1048e3ff82590b3a048c25a843d01621f6c3fb863710d6149c39c87430efe1b343fe8abf052e1fb23fec9eb0ff921a60b581670879201e1368b4e824709643a5859d02461ffe3ed886b0aaa21c2091c7db0fee18dc32687710eee223439e852702461fbc3ff899f10d11fde3fb886f100e21d4174852716670a8c5998928969f1e341a14169887605a421f4b4d83c22d34120800d000e24045868b4f0876134c0b48b518d3a004a5a7c241057e0034003837b07ae0f541ec825903a6024c136878d02ea0bf40cb860f0c460d0a5a6c241001a001c48088390606134c036814b08760f5c12c828512a6)))) (q (q (ReplayFast.packedGroup 6 0x1e361d0878c80270e8400947cd874220ea3e1c3a1131d1ed61d088f68f1f0e8446d441d874210723aac3a111e11d0e1d088e48df30e84471407d874201f2379c813146a20b2360c06d0dd200940bc468794e620b232dca71105917ae0748373088511fe57a87ba87170c4440940bf86b6110a023c047071621ec35b80470c2e20143098873017e1f74106861114f620aa1c5c047138d075e21d80270879011e30b834d017e184c02387d90716075c43a438b8742184c308831f0626209c3e188130572258c0ca41d78c26011c3318826808f0e2c10689bb03ae184423f80470bd3204c268c313162911fe30a886310420c4c227881288ef185457f438b874226ec05f86150c221f543ef831f06260c743e887b50f9e1f2c15c844f0666258c1088ae31451011e10689470b8a15b415c852f008e1e3a1a6c65b0ff1075e3098b13017e075a140c091012e08ca0ebc8df0fb619a43e840bf8c2a11fc0eb8861050211dc23c8867017e2112140c28103ae21dc30a847f10c2184c439882b0c220d3442280bf0cda219a05fc2810f9a0e2c0eb886d0c2e201441587a1109611fc23a85eb017e0c4c18e87c710261f9c26684d306661ab43c8434d92b6159c1c48899132612943c842818716075c436861108fe184c439861510c2185c4028425157a21dc3f688450ab2010c3e687a110960bbc08c85e709a2118423b88670bd602c4220835b0a461d0c3a085e90d761be41fc831d045208941cd825d069a0a0436086f28bd7156402182ef0bce17ac16286cb0d921a943438887138204bc0998229044a295c0be87548fdb11e44ad8a51071223b444c8035087a10ec013836914c21c943c88511095a183a3e6c1d70d8d1e6e41587298cca21ea2f4c3910bd61d0c3a086cd0df20b141cf80b106b625aa268c5e70bd610ec268843c83af11fc3098b150bd22c4c30b87290c2a2bfc335811f03ae1ade18988128bd318543098827104220a42b2811e8b67143c3228af089a302c41ad888883af11ec22783330a82075a1c5c4d110260c4c1c54587868e0b821c5c38b10f60e2c4e344d18c260e2c43985090c2a11fc2128abd0c2e201430882b90c1e190c322864710f61e4426884d30a9f0c7c3e344d186e2110418f87c701d2035c39281e1063a1f9a1c5c47f0c2a184c1c588270b0e20821c5c47f084a185430981190c2213442d9866b0cd20e2c42e841708f6047c4f78387116229bc0888035095a129418f854f08761f0c074852913410e2e284855f1586047c0c88ab9071600dc2a545b38c26185c30a847f10021fec2c3c55f023d134645b855f023e202a23fc4d108fe207c063882905de17a42f5865f105a1adc509447f89a2184c58986110c2e1854268866305de17a42f587290f3621e442f8855018e11fc561886b04de0b1442186cb0b661a24523886488ff185442f887905de184423f848110ca210c26083130086161c40980f511f51e6e33484d08f1f2a8417147298cd2200a36bc9c510f5134642b84d10d8f271c43d44d190560bbc189831f063a204c3e387e70c2e201406385e90bd6134443386b7948e1a7638d864f8d9a0b12268c3a106661ab43e9879100da06340de84d102f205d40508635804a1c922e9c8670ba620aa2ebc8670ba719b443b45b38ad611fc31945878bd2031c23989451685153e42e89fb10a514b64398861108a24ac43643c789ea0f1c27b452785720b8a290c56d0c3e22ca289c4e30dad0336066867489db06e445044d7890a18842bb42458702112a0afc245060d056e0af815b09e9135616f8a6705b910e60dc834882bb056c0ae440181ba28721e9c0b1157d0ece07288b30a5a078c0fb83ab88360d5a1d2c2b3129d0e8642688490cd220721a1c0f508a10bf6314893685b326a42a742d1840e0a7a14ec2a912210a160758a1c84ff138c47f8ac509e909ee174899e8323047c55c87b8831b001c13d843903be1fa2049c1870259001e006824103220634003878f01260a142dc82588127001c0c683bb0ba620a4199827e800f06341dd8123001a001c120819103c2003c049878d03b20964374859d0b720f4c0ef85d304fe0c9447181bb013205e405880f100a2200c3ed87ff10d61fcc1748abf0d861b244468887133e149c429835f108109fe120800d0f1a0734585409385b20904006827f01260c0c0a5886884ff0634120819105a20962049c00d012609fc192819103c2077c14e8343116a0bf40b780b10fd2209441387f905461ada168c5b9105109b65518842831b003400389010482064400988390a261a74322814b05a209642cd828504da06342eb434390e2200c43583b30fe506361688241001a001c48080130d3a052c0c684d685b307643e842d1801a001c48080130b5e16740ec8839064a078443588290fb610e419987ff10e2200c0ef85010fe614841748b32853f0b642f582d084f709ec21c81d905860644120800d000e240445a874b0bf607341d5882a831b09043c7800d031a0a1413dc4391051063615f8241041e077c313843903b20a7c091800d000e24040c881e104b21d2c13d83430b0e063451b434383b20904288820f03be09643e8862709aa209213dc00d000e240412082bf0a22083c0ef81d903221d2c12c862707420e242a7818d831a0d0c13d82de87430e841d282bf048214440ef86270f1e) (q (ReplayFast.packedGroup 6 0xe561e78029075d0dee0f181f70e490b6607a8625053e0b540ff85f1122a195426e85c705b1020e04184f8839f033c1d540cb86f6208c1e38461000e1fe43e8881f0f7620ac24284951042206406587e9039e138c2618793102a206c1c987ff11fe1794388871b0e2a1c7435d873112a61964279895503120fd41ca83970bba2a6a0e7c3250652202415981cf105a241e19082c70fc207c4068864383be1c3a0e7c2b30c860b1c18280d101c2073c38740cb903e1f443fc895901961c6c3668abe8fff103427184c3072627c44048959085a1fa40588b44878f0f1c1bdc48f1055008e011837a878f208c3e8882b073a1254242815708c2001c08c881b102a1e4c3fc881f1042206420684e3112e20b431b84c10eb60e4c4c783c70e5e209c442825b08560d7c412425b8c3e157c12d47f789ea25dc27943ab8582041c1d5453f93ca152a1e3c32d065e138c10383810aae254c391871d0d5e1ac439680410a7e06bc51085c9078d1d6e27184c107260a5a12dc50914aa07342a5421384b6084a32dc3670a4515e6446877f166d0eae20f87ac83ab2c34014843e827308fc0ea40078272001c415857911e900ce02a8049006603940ed81ed07562c3201ac0e5028207ac01a81db163e0d4c21f463588c6215a2bcc57d1051112e2be844a89630db42bc83ae88970a24119434381c61c9204ac0950f1d001e0038822808b18d43194007905604e400382b111ea225c46a86710ade15ec1c384b112a2207c413882510322b9c4104007905604e43f48897000e19c434380450cb506de38e8343089501163f4879508fe188c59c88b30ade037c48387ff0c461d0c3fb81b7008a0512003c8970fd21f4441586230272207c0038ac3104a1d6c4ed88188eb720b426086370f2a1e4c40d862302321564237893714e211fc3438af50e5e1e0c15c818d131e13742718821021a023422c80db019e0d5a003c897105a207c26086370fd21e4c40d882b0c4604e408c875b1042138c2318a7108fe1a1c57a8007134203d432c871d113a1cb43c2898e912f26ec41547ff8c0a19143ff404585721d0c0228a1a8eb7188c31984b1112e0e1a258c623021a1d6a211c4b10845273e280855514ad26e627188c4811b18a40868141027e02343c749438c1a0a344a1480b81962a1a225c77f08951d4e0f5870e8e1b076c0f5870c88971c743a2844b0bde17cc32b880b0a7905761ab8752827304e4230811910361e4c41188271056121424a848f1042206440f84e3081a0e04225871f0e3a2274442872d0f0a2c5431b84c109ea05744c748e18a020d7c470852293530d7c54449a18572149c4f982e08f7b1f1c24787bc90a321842478850933b0ae418282df133309c40ea498f967a13d4279818112ef02140d7496b805a00c422848b7806622da4b1c00b029a267403e49598986032c4cc495583562c9a1e3c4f5078e12dc382495389c62a7a1f2c3e513ad24fe1af873b110a148c49b89cf0a0614144f0493786be1cec4428a58827324dc09c882a880303440708724827311842428495091e1004414865f1042208c40f88190f7620b427184c30c6e0e4c32b8325143a04e427d4937926e20ac49f8822928b2cf437f8652927f1fa4247839d092a189c2308821103e2064271840d137220b426086f3057220a42b28393052e2c8419285c705c2151407a85090cb2209438f835f158d0e4e20687830f12221437d83928d2b157c34a44b3883212ca483c2b9020a241a49bc4851055249e0ed81eb0e49246e0f58b0c91ab23d431ac5650ce1115e0ed8635058d107628888d4875b007401483ac8327107422b8199032605ba420c00f108113f602384fc8f5b0534057461186ee246a143c20d050d11de10682870465011e30887ad008e11dc3d88617100a185443088f71026249c189887a924f11dc4e287ac923f06fc0da807c922f185442f458785c2161c3e18051028511de3d680470cc619a430884770f5e21e430b880311ee24461898a749203051421f801f161923de08688fa91e31f9c2dc85af0f2116b62da85ad0f2123960f781dd0e49238e2dd85b10f21236e06d80cf0e492356107854a907f205c1b8483d907a118c237883e907b2144234883c91a7036c0228144916f014403e47ad8f5a22d630b87f88ff7185c30a87fa911315b42c083868f5b20ac58087ac8a8304342a0811e8f5b011c30889bb0ce222243d6885d090a04343ad8aad070d22264dd86710aca011c30886150f5224fc57f48758c2a20822a0c41715d62a5c2a0828d086d2176309861510b91eb630987ac901b035c53e46f385861bca0cac8630626203201bc195006e29ea434c8610c3221ca429c60b041a152c4ac828c831f1334008408b82e605dc0c7808b038d213620f860e851b0af414643fb87f613ca1b8c37706e221261e1801100260d4a2f5c4d30bd5210610787d690770aec55a4839806a00dc16e4835830e04c240ec0f5101707fc19282dc900f186442f4801882e2cd422d43a195be11520c6c3a10319001e1d080068fff0e8458b47fd8742234a3a5c3a10e951fde1d088b480bb0e8402e41238742048a3f8c3a116350a1e1d08286832b0e840ca475b87421d6a3f6c3a115c51f7e1d0891e85130e8414447d9874228a2004c3a1001100461d080108fab0e8441a469787421a5a3e7c3a112a5) (ReplayFast.packedGroup 6 0x20942cf85a50106085c19682690ff2296c15c862310420b8408781e70e1d020e0638471098205b439781ad01061b1210bc8bb0c0e064c506403d8afa167431b8793102a195432b88ff0b8e162c41085e307e613e40d681e9104a16944e185cb04ce209c3b285c50ff1006600387a9018e208c23881c7105a13040b687830e5e1ad435086370a56167441583130f26205440d89c10032098410b882504de167c2d2823304be099459e821f0442138401e851d0e0210cc3d2869c846719fc4e1870b07f5085e41487a9018e11c40e3816d0f061ad42b7821704650986273817f15b1085e12f826504d2087c52d8043042d08ce3d480c708e205b435089c10d6a1e4c40d86070e261b2c2788689104210cc4f7835b103223bc59688268033031c23884c102da1a844e08783105618dc295831d0f26205440d86550cae23fc2e3858b09ba138427388210c42006413785a51032270c24085cb135a209a00cc58b018e05b435a83b507960f34219871b0d9a0b1415282a700321e9433a86850ea2098451f85cb04ce156c021821e803300f400c4217904227bc40c41c7874620a402c882a838b02040984197807a04ca0c9c71b0d9a1c4a0c7c365086505b6440876c80f301e40e340cb8c7e138432b405d869e0d2c41789310f55001e0038822806b032421840078196064c00382170196225c415848f0a4200d41c6805d00aa160455d853b12c2244c1d886fd0bfa17fc1b485db0bc2177c47e8233160a0e3c069859b087a063c0e2405d80ba032c10b87e9112e001c3fc882b006a20842718521104e123c4168819105211a41c0857d1166244c30085ff032e0a5c192832905962024228871d0e5a228c0b68905060d065e27187890df61ccc22880f5114605b621e8aef027d017606582170fd2225c003882b006a14841c6848f0f2a228c02e80550b022aec29d81c5028a2ba41d885ff08960a242ef843d0d0e0e3c0b6825880bb085c3f480070ff2225c45180cb105600d4410848f105a18dc40c882908d215f445985ff165210f425a8197064a0ca402e8808832f138c4628b2f032d00d616c811e806703940198035083607b448d453b891e025e02a858112c20ec41b4809689ff29a454e4217842e207a16cc57d0ce1085e065821703261fa210bc0cb1056085c06588971056001c3fc84ff054620b42608637023214ec57a868705b201542c081e9072a0fb44b442d9904210342718793103620643dc839314b6263c2e382d88a77225c57a87bb0196225c34381e70de6073c0c6870e8a6f0a043bb44ff854620b426086370f26206c08c8461090a12541ce88211032138c206875b07262c8459e8af5065e171c3fb82d98e5a1c743b0895309fe14dc413856d0c3e1512140c73d0e2a2a3c215421788c611bc4108acf1031025e2048077012e085c140419383b623343a9412383b6100416382b7124d032e41180cb1056225c0228897105a064c41587950fa2001c3fc80cb104e048c3f480e505b210f421f83d506b6194441285550a021ac4410853b052e1d243c1453b864a0ca4404853b056612a426d46b181ca241a328c82d05b218440f981e30fc2112657d870e868b1e243c386fb0d620f1a16cc0e50c1a0b1a091c7d1000e1fe44138207112e20b40c9882b01960d14151865102462084224832506522024451843f06b60b644128611104a10f421f836d00bb1a1c23f805d0faa1c3a091c651000e1fe441388a3087e1d1c1ad88250aaa14042918739024611fa451c0df08fd1d1e31089fb087e0db41c38a6f08b6067456a4651905a001c3fc8827082e2084224832910120c9441687950d0e17ac18f87ba88930a5c451899e85b3155428085230e7222343a282d905ae11244e943c788d2155c1c08a3a85b3155428087450ec219441e34123882e20b416c83291012105c06f843f0d0e00a409142d985461e54446877f0e8e267c16c88268247073c091870e808b187c0224907882e18844b483b303a917ae091860d0c0a106420d8357060a17ac121800882a70c140a9830a8af322342bc897d05a123862ba890c87ef173437f875d07ee19fa3a3c88d0efe0b5453c897485b323b41c482d88327001c3fc88e10652202444b882d03261fa429d82b3120e1eea0c9c829103e225c41684c10c6e001c3fc88e1065a0cbc3c9881b10560464151831f032620842718463081a1fdc396871d0efe1d844a98b2109fe14dc413861f0aca281a0c9c0070ff2207c44b882d0c6e0d1418f87bb11c20ca440487d10d0e063441580cb0c42073c38780db00d625dc4128193104e188402241938546081c2aa893f0da21d1c16b89d301ea0dfc0c9493f8aaa140415188810e7624fc34c4977839e25da49fc99b157d238640f882b0196225c41684c11052238441084e308c6103414b875b0f061e2440c88850df61ccc2bd893e91c320a440f8897105a130441580cb0c4225a40228633162620641c385510ade11bc412898d09ba115420588e0931b11bc2608975126e1e0a3b3c6d10f061d9c3b2865501ea07fc2e389a292ef06340fa870e92ab2c5441541978a261d9a0a9c19702a524fe279842b12a60fcc4c6488f8582223a3ffc46f127d1a6e2b589408bcb1ee412d45dd8582053457c80108a7703745a243c7840e14ea1d5c3270d350e5e103829c84bb09741308a6305a5))) (q (ReplayFast.packedGroup 6 0x228c387806b10160364004837309a616e41f08769088205e41ff860500f103665098b011052088c3d4808b012a1fe445a81210cbe1bcc23f818d05b21c3c06c88190b66209c1c381e715ae225c3e840d98f2a122c5a384170bd6208419282a4812b022c580882914262c5431182230cbe29c415c80d90fd2006423f88a3031a0b64387806b101603bc1b984d30b7227ec0bc817707c2029c04a40ef8f2a26f439a86450b5e096414a874281b329c431182230f5218dc4fb8a1d01b207940f987bb03e2077c40f87d1104a131c0d480ef08e2027c27d89a1064a235401688190902208443a89b8805b11c40168a0081172c0441482230f522c5431b8a130cbe1f84095833f06421eec140808b0ff2287406c8afb01ce207c3878437098211c40e6882504d21db415388188503076c0f5844881170acc4a787d104461ea416481210fc218dc3c9881b102a207c2608471039220842938621104a169c134864d10321ddc240857b0e7a0a04384835b104e0e2404541c98982185c31b84e3081a0a9407e87210e560cbc19681ad0e4e1c7c34986d9110a291c06281c88243048452687d08acb26c4387408b8752022c2ed89b28a4f07dc21bc9b103c61c3a19fc8290cbe1a1c3f4433d8e7e273a111c0071071036606c8a1c825720a432f882c81c31cb4559408d8dbe0c8a003c0e11602001c43a88b5090a0ac404640e181a2038438782b51602001c3098875116a209c1078436807b187c34d402d8632202415984cb084a055c3ca881b0232030419082c70fc200940f981df03ca03bc41287d10136027c0508a4d05da06c43118527064a0cfc19e89a103fe18dc03e807f1052159433388f5104606a43b788210902206401e855900861a8435a872f0f06280c0958223005a179c50f46398c72167c32648f78c8a183a37ec625082e183c15a86fc8ebf138c2284697831a01b4033806b0df205743af845f0d2d09a62d3826891c71be418648cf84861e3412c48a58fda08fc5a048a3831a0b64074870e913f15d44a0489795462082424c31d1629036601280d90e1e077c42487e09103122c555485388f62a72424c0eb12aa0c843dd48418c8a054a41cc007008e1fa216cc0d705b1043e158810e906b07dc0f18356905b20b43f08317101120be0e681d105bd07060e0891f000d205e0bf8834886b10d454c434b915a0d2a16cc2c105b1202e2668b308f030af43c045b586e216d23ffc2cf12711e5e2668a228bbb169c3cb4247848e019c03e402d831200b225fc0fd0bb9108e3fa87dd0f8e0ac4211418f897e063a36ac9290daa2752049c17f01251fde10b8a83076107265698a5f03921a622ccc8e30fcd043e087890a8537166414d41c98bce072416b47d984ce19523b2c6450ec912f625e87d785ca148a3eac64515f112f625e8a2e8f9707c446687668f5711ac45247a5915a0fca3c3c0bd02510a9607e846b09c60a923b6c623056226c43eb4057891615d402b41d783ae10ec1b488488af3155428085791655022e1c488ed08aa2a94453819d15aa022a3b3c01503be1f9202bc36d075e0ea4048801d00ad144e30485110df90a962898957054a2a42170c2b105c11d962ca830a8eb703b406c87248ea7191440b42e1915a115a09cc2b902720b822dac5b50a611d26323860e8033011c00c4139814e04e2385c0e902f11bf60eb8b028dd703b406c8014822311ec20b8a6f02220ee425284fe8bc318dc02386c311021dfc52185e08687034c1a146cf80520d4a294c43b0a52183a071c0e300291b16242849309fa001a16cc2d9085f134c266842e89e3188c27846b18b4a147a313c6271561108e4d88456815b02b4211468582fa06042f882d489d3236c27441858c4a1424426837a83071dfc44681850306245416a465182a20dea2f0c6170bc109ce1dc827288ef189c23b44e588d613922efc0470bbd18fe23189588b8b118c2e2457d8c4e15f21f1c62911ed08ce1f182328bfb011c50245e18c4a1d9a139c07504e50fde2ac87fe87d30fa41fb439388d20e4a1e3c619078d139607d84e486a320e43ec43458c320d12172c35105c9177e231880a8bbb011c36745c58c2a254a143c627050d15f615d88408a83180442943e5890a15021d1c61907450ec630c83b0806300c41f2456f891a2a4a29dc1bf142914de0238764883b189c20e419187da0642011c3d9004513c6313887284fb08fc13e44e982f201ac39244658992169432644318c5224b210bc465119d071e3e281db042e071a09cc2b905be2674181864502720a6a217c5dd0c8a0042210c0250029012e025899087f7013c0a243f383e2077c39243cd88020b1a1dac1e303ee00521d8c40d08ca09121d1c553085d09c61388924871f249c3ee434f8c4e252a1a5c34b03ca076c0f584e886971f2c0f881df0dd50b660a6808b164a02bc036860508421772165c9b50f8d0b163f382890f8d040616389b1004a077c59d402d805a0402153c621090225a2152c89f1229065e0628196851306344da426986be099629b864c84c3260c4fc812e84bf07ac0ed8014842f03540738014838f076c16381eb03ca0adc274403d8ab224da00cc81f112e001c41181c70f5211c441684c108fe1bcc343818d063a0c4c31b80c70f26205440d852b02da20ac368872f0f0600643e88829119600f4192826103d2) (q (ReplayFast.packedGroup 6 0x10fc45c848710ed16fe074849080c7094441486eb00c6009418185bf0dbe18343b487990956288a36fc3050c0a1b7a031c7a30fe61bcc3cf87c501d2018c184880b07b6288a3d1c005076a07c42e0479f863e21e23cbc87700661eba128c82904a21bae331887687bf1f6429b42518b2a20a412883df07b61e5a1efc0e90b2a16fc43c83090ed21bcc22f8a2307be05e43aa823f0fca17040fb831d0fe516fe1bb83d70b7d132e37582c684a31f1443c825106421f92001c003099505860018160886f000c21b43b380060eca19fc003067d070600181c08f2b000c4674793800620d23c6c00311c51de600188a48d2f000c34b4533800614ca367c0030d9d091e00182468a27000c289444b8006112a0aec00302b90a1e00182868edb000c48f4477800611da3b5c0030ff91d8e00187f08ebb000c581475580061fb23a3c00314c1173e00185ce8e87000c50d473f80061d8a39ac0030fc51cae00187ce86a7000c1a9435980060d621dec00307790efe00183be86af000c1ab472180061e321dbc003076d1c5e00188308e1f000c3e6470b80061f0a384c0030f691bf600188f28df3000c3aa46f380061be2370c003119101f6001807c8dbf1e6451185bf095222aa360c79914450bfe07380d50ecd09ce00183d107b601ac0a581650f9e1b0443f823f06020bfc139807c8303139c0c084f48d37122c21f46438cd218c432143a18742116a1a7c92302da1ad201ec03d069d14ce37e834e825704ac1a741398a6604e2289c513069d17862f0834e830b06141a746278c4e0d3a2b1c563069d14fe29f834e8bcb17941a746958d2a0d3a12dc25b069d0a1e143834e8afb15f41a746878a6621a22a0c541069d19fe299885c883b10741a7447788ee0d3a1f2c3e5069d19c629989988ccf237c1a745b38b660d3a330c909069d01ee03d834e807314cc01c465f93560d3a321c9e9069d18ee477834e8c572a9c1a7427984f20d3a312c95b069d187e572834e8bd72b0c1a745e7940e0d3a2e8ca55069d173e3ef834e8b0f282c1a7458591d60d3a2c1c92b069d15ee476834e842308441a7420f841e0d3a1c4c389069d15e62e8834e8ae3173c1a745118a220d3a106c20d069d15b629985848abf157c1a7456b8c4a0d3a2b4c61f069d159e2b4834e8acb15b41a745618ad60d3a2aec561069d15362b3834e842b14cc10a45498a920d3a2a3c547069d152e2a5834e8a8b15141a7450f8a1e0d3a284c509069d0e36299838c8a8714cc2c143878a660e1a293c87d069d14862ae834e89af14cc315400b8cee002a0e2c4e3078500360d681c480171b841914003801a000c005870f0f4619a43cf426d8f5e1f6c42f826d1005132e02a810d08fe236448f448386660ae4182447f890626220b0c161114910be217817288930ccc21c44378fda229411f816304b10d3e1a7882687ff15c448643e18c7612e43264099803a02621e1c64111790dce2e6875d09c2139c1f486ff098a13e40d6867e834703e40d1812c869f0d3c4384369898624d21a7c66910e5011638a8044868b01ac385433f914a05d2153c46907f213ca043c1ad007e13e404382288447134c1b4854c8327031c0c9412b8ad215041a74107883e041c22d4033806619a409541d18036150a095c85504462204111848f0fb61e7c438812b082e18844f78b150ade21ac31b81d110060cfc07289fb054e12d44e785a70ef10cfe43584170fb61fcc1748579063e0d6c3e280df087d074608689430b0d04ae0e8812b01be1f143f982d9863e2c52095c1d10fe6217c3ed82231426138c4388613091e0b6413d88030c462ae458a85510aea25d443587830e7604ac1ad876b06262044199899c85b3217c50986d30f0a0a5c58a41d18446039416388cd0c1a07442b78b04854f1f2c3f242238cc621e4247822315860a9c20b833f0f8a0a040ea42a790f2284c421848f15fe245c271829708d21e2437d8733054e03d4226840b05b21f1419fc0df0372240216cc8790632204418f87f301ca2d12153cacd0f8a224c18f81a10fe6039409f422394262c04421848f0fb621c4309822315fe138c14b846907020d143c481ff040e1bec401875f089e03d44088acd052b0c643e24223891e1e7c08f84170c4216143a383b301be12443f94033932e123c2908b130cd22c545808a1300662bfc26b811f082e1884567888911621154085820984120fba019c48f0c2614842228297071a1e2437d8097108611a41c0875f01ea2b343e280330445025e290848f11f2025a140c0e504470c7c3f9412b8a46140443841218786004c004801106a60d5c21d41018c8228ca00cc661003103be2778670812b132c326877b01821a24219408b805a20aa03cc0c51231011639887aa805b2c04045807900321fa40f88b151602022c03c80190fd200b402287bb03be1592022c3190e2e0b1a016c81510361e4c58a8a13160220a411187a9012a1fe40908079103e072441080190fd2022c32f802d008a107c321402d8c42207c3d48481103203bc3dd81f303ca209401687d081df1e5406a870f056a06340804045902a206c3c98b1514262c0441482230f5202543fc812100f2207c0e488210c42197c55282a7008903660508306808b01141c34079811601e43f481df03e222b4387407981162c0441482230cbe1bcc23f818d05b2) (ReplayFast.packedGroup 6 0xe8445d402b874200aa2b1c3a10cf514f61d087048a770e84383452787421a4a039c3a100e5141e1d0868a89ff0e844a444fb87421c0227bc3a112f513be1d0890e880f101c42b44ed839a0852275c563041a251c3dc40198cc6006226dc663138913662fa82cd0a7909fe2b4827e89a3105c27f44cf8aba1424486432b8ac20caa0e4c76f0391064e175819282ff05fc34243f787420fda265c3b90b690a9630e82a48307185c0c142458c32091225fc6150ebd0e662bf83988203185c08043c38c2e0f0a259c4cd0965070603b81c089731994045449f89de19ba24bc4ef092d1276277849e893713bc24d449989de136a249c4ef09b11246277849c891313bc24c43eb89de0faa204c4ef08111016277840487df13bc1f7420989de13aa0e1c1c30411121e2678208885f19b410443fb891208221f4c493041106f60de8208876715ac1c4854a876319ac10443a19036212c334884687330a644b9437d87ea131427c409381262bca19fc36d091a1b82198c43706910cae31083890ba2003c1d0430d8d2a0e742f541118222149a17ac14d085d0b7e2788a7a855f085416f42a7837e0fea135c26b13c50a2e0df85ce85030ac446c853b0eda1c2c4b2813c84ff15843194235841a0a64481870b025508265098866840704240e841c7919a039424782c70c1a0ad4367843e838b17ac1ce825a836f106c3c9418788f215ea0bec5ff0c1a1db40df83390e1105a63798306822304ac027870a817f042403e4097812e047c444847b0c4215dc5808110812f11ec3108417023e02fc2bb8889100229bc0858b0104110036212800d091e121c3d780f5017e217c07e88030c4623ec4088b15012e0a14070c4d10fe5025e43280f5017e217c3e2809700f5003642a80f5017e217c333800d0c46200c07e87af159a1f143358b15012e284a006c0f5017e199c403885f0c662aec2a88843162a2c04509838108d2138c04b87c5001a05a40db80e0817f188423d811f111222c204bc445071a02fc245809711f203863d780fd100502fe27184450c2618dc07a8843070211a405f87450efe195c192831f0fe6038427d886b0ffe200a05fc72d1566224c3d781a1091e0a0409f400d8e5a210c1c08a1309c611143098b15001a09141d8875f0816215407a80be82d3123c56640bf82ae05f43ed80bf0fca071c3f9831304a220440f38063002a035c3d6400d82ae1cb438888430702111450984e30c262c5431b8829113a1e1432b865302d20c942e4817d0fb602fc3f281c7119613b43f9827f0f5e2adc0068854817f0c743f980819362097a006c4e30c6e22743c28b3d0e5a1bd425a84b9098a003451687af01020fe424780df017e0e62006c63709c622743c286570e3a1cb4393868d108e20cc25c84c50e0a28b4373800d113a1e140e28803050a0a2a006c81106620b2407e83a5123a00320b4c3250c2618dc197832b0302200c40884c10c4600dc0b4885482fb080c42a87c510be155c29c85c90b960864234838109c618dc4148807108e1e74419823509721314382817d0ebe1c8c44e86af0f0a010432b8af7145a0c94401832b0c4620440b4c169023204e20bec833108e1c1442a846902fa13dc1fc8a2d01f6061c3cb417d81ea211c3ce81a102fa1a4c0d687af091e2b2a11ac85f0aae14e42e485cb08d20e04271880709e613d415383f5046a1d7c26f817d145908d642f846909c613cc1fa82a709ea155c29c85c90b96201c423879d0e3e22743c28657030206bc5168aa30826128c17a86068407217c2ab85390b92172c234838109c618dc40388470f3a20cc20685c509820e4c5428aaf0e3e1c744d4865707f20fd4448872d0c9a13d40c081af0d262a8c3768ad30c0e16ac15782350406141c34840e19086217c1c08807061a188c1d987af03da11b43ed8557162a284c14284e3036e03843e2430d861a22fc1d9430d83da09b2138c4dd09c629bc42f41698c4623ec227833305721ebc0828169037209c43b641698c461ebc58a830d0fe61c3c0b4430d86660ae441784ca84a30c4c128881082a70dfc1c4837d10bd0016408830d0009044e0078241031a054a002c879000a0fa43f9882902260054128c31f063a1f140c687e48227018c1f487f30226003c20d825110ee21e42128589064a0ccc3cb8803097e288c2e186470616094c19f84cd09210cfe19f8490897f106c1ed83d70f32214c21d80b101ae217c23084870f8a12fc0d488648b13106c183864714461e6406b849087d322b41da876704921702128c0150e7e028436041138dd6018c3b285950b260f0443c81130fe609440a6849084a316542c980630782044c3f98879002a054c0c68169863a1f92089c8ad129e054a031c2bf05820052002c82904a2018c1e08593090605a418583030c0218341598337064a200c0028425105221dc3cb8119123a044c509861709de0fbc152896d10bd05a6414825102d2018a186c64b06132c5443b41698dd600a42ce85930906200c43c87a30fe616fc31b8589000a1b7c18484b5099e219432687710ef61c743bf8733061a18340b488770c2e21e431b846103021e74419847b0916123c42f88430f5e03f42de84e30ebe296c196844d09e60e0420983e8861b21e42c88593061a0c9414b885f082e21dc310860e86131da4184878c8dbf0f04420860d0ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x62a0ccc199095d065631c864d0b4a14ea0bec50d057e183a09dc5f308221ac425e41378c6e099c536400b8556002a09ac5890b21044620b8479022104ae1b784428243083c288854d0765043e278810e82230e242bd81051131043e28788f6821b142429f4109891609fa082c19d07dd03462af863a80ab1f9402a87e6817f103423184e30bcd01c6086847d15d618a420b8387152e116414682fd0862070413b819f116d015633487e0809f22b41c740339056175c05f87dd00e2013c0198055071a21840ff81ed10da08b411781eb05c2287442b849b01620f3c1d1405581a2204c05f87dd0586079402a87e681a302fc15887dd10560ccc0878456817f1f74068882b017e01c2079c31306920ccc40940bf938e21ec3fa80f3138e21ec3fa820b063e0d243aa87c680e31b1c03887f5105600cc05f80f386661ada05fc7f50d6e0ae453d84d50ee901c63ee807105c2215a038c7dd10560e3c0f287e7058601c42fd8a1d0142248402a881280e300cc3d887dd10560e3c4a3886108ce07b4436804f0c260ac450482e30e1603d403880bf108903463ee8287105502a6287859a80ab0c54211404f89e21f74106803310ee159c02781e5051e1fd4023882b05be08d452785410256204c422894709d60b8c192886113fe1ee443680a90a9219042e3842f09c6124432e81d50f06215c2038885042d013e3ee804f0562189c1c7809f1439013e3f387dd0fea20ac16f830f102500ce3ee882b0007013c00180330cd2210a001c6230222015400185811576227c24a838d0729013e0278033108a03cc06888da81e7013c019884500aa0484084876b08721c2c16d80bf920621da027c219009e0e3c3fa87c70716013c019884501e61b3c3928105004a123405f8ac90a5d041602787c704320e3c019884500aa2654082812191b21db409e410580662114001886110ae103410c804f071e1fd4088868701ea0a6431a84e30c7e2a0c22640f380662114068c1cd073221da027c033108a015406881050fea23643b6813d019e02843e3831110260ccc0d840338066043431483e311b20b7447388130eda050c09e84850802236c3fa83110f8d00ce1c88111068603d408281090ed600cc230813b009e2184343838111ca21b4038885707f6048439281d911fa1f9c2a180f3097d048602781e70fce00cc088834301ea11843438861020a2394436807110ae0fec1c084bf10ee03ce38f873b0bba1ca2027c343020a19a402781ef03ba0052027c343006619a4088867f091e118407a804f10d62154038c3811352260a027c033068604243b583e9020a0444428885b0e1a0d7c28085530fd6148c3a08689127a1efc2248663032900ce1a1810907220444027803302fa1db409a820b00e2188c2bb844b03aa217c4358ae710a901c602780330eda235c0df870b068604d40be81b903860414088821910c20e3c3e387f501e61c24381883b0d9e07bc21f807110d903ce1c083910f4e177c42b88770ae60752027c343020a0e44088801d009e08c409b870b11ea20ec43087250e1207742ff886d161a01c6573885680670d0c084876b00661c2c1a44033828a00941a181090ed604141c8811105320c6c0198725092e23f2019c2990636051405881110c4615dc47a822f089e00cc06f80dd0cc611dc271885e80670d0c084876b004a04141c8803303ca076c1db80708067188c0128343020a03cc212866302421c0c192803280e31014038898682430efc1de83b70932048218dc1450cd2044401280b10686041410c8861071e1c943fa81d903ba138c3f3886d0fee215c06f831b0f8d11de23b885f0fee215224bc72503ba150a1a1c8d90eda0b740a185350bae14d446c876d05ba04f41c88497084a0d0c07280df0f7a07643fa831b0fcd14d623082dd091e14d41f442dd845a013c38582dc8a6b23643b6813d0cd2215431188e70222009429a87c5098619fc058885f0702138c5424535819e00521d1c3a310890a6621783b110ed02fe3b682a7017e04fa013c0270e8d0a1e14c887682230a1c088804f046215042e744778fde21bc189880e822311dc2b28287022221da1abc41b06ad0dbe20d836f06ad038e071843e88ff07fc2a885c70a6a15ac23f40638c1a15bc03140e381a6038a0d7c085035e13d22c6c77f0c7a163452d4673870a1bc427d415b89821c44396895f010a13d40ad81ae81b31a0c3d540a381460362042c08509e919be02a848d028919b64628085810a13ca2c5c60b0a8d099e19286f312ea1954169807f0b16099c4e1465b865a195216fc20d05bd17c615b884c8187030c38945ed8cee0b9415582010d21147e31c8a270c9a17b428f865b06ca17020b2c1650ef114ae23884c1018e14ac2f8869d12b919ae2af847f8a12151a140c32504f5070623f810d03821e3a068c0d1020a0a02329c65310a9199e37983048caf0374499465390ae19a440f46198ad60e2425346078976170a1f5c07707d50aee16e82bb0429173610382a905da2aa446082d28a671d642e6420380ea080a257c4af07dd144e2898532874300643f4437387420dca0e4c3a10391170e1d08672897b0e8425e45c18742220a2dfc3a10fad0b961d082e48b6b0e8430341af874206ba1aec3a106b916ae1d089dc8b2b0e8433c459387422a2a2c8c3a1144916261d08a208aff) (q (ReplayFast.packedGroup 6 0x63c02e8a2b138206a407b802b0a4e1654281868f06ce149434085a100c102fe063898a817701fc1038017059202ec2b48551043219a40c8810d169502ee00b8207021101fe016801680d301a400b8551040e0b2410c87af00fe07145a5407f8ad22502034c017005a19a400bc0bb10da21dc41580bf00aa0a4c2ac88450c2e154410381ff005e0864217866510f605242d9809d0f8e0c7c3fa807f002e1284270879114220d243d289750de6215c3c18069081e221420189f50f6101fe415866510f610bc1a387a510ae0fcc41b82c9119a1ec407f81c910c1005e05d886d10ee20ac217866510f607fc10385510c2e156442280bf00aa05240648637052620dc102802f14220d2414786f30b3e169400b807f1386251207fc3b3083e180c4ef88a70332198204ec82b0b66063404e80ff02521e440a78647030e1c94035802502dd061e5368337066a258c14481fc825301b409481fd01aa2532094c06d031a1c94367802507fa09cc0b740ff905603242d9866510f616742dc85d9051e1e44192814f08be1dd42c5409d85260272064c66510f610bc14984b5098e13043e38857006a027621b8755068e176413e4035831a20341a282f50e49005e3c180bf1056052417880bb10da21dc332887b0c6e10bc2ac8617106e087410d8551040200bc28b851d0b3e169429d86e5002e027434c82a1055a0a8c2e087f506461e0c442878b0d1a131c06487b112a200d442b40c983521e1a04ec551017621b42ac80bf0292145c28e882b10ee199443d859f0b4a005c103883709f61bc41c2853d0f161b6402a842f0526185c10d802f0bee0b541928589013a0c7c3fa82b303be03241e687b0819306ac27d87890df61e2c346821d043609a451c812908e202cc20a409d8b3a015441583310f8d005e3c586cd0f0620ac43b866510f618dc02a8617106e081c100820503fe00bc07a82cf059a1a64205809d0b82005c06487c7031a1c941608187029a1fd41e980ae8193027407a883709f61e243998783110a20ac43b866510f618dc2178845098e03fc43084150b0a0324230843281ff185c271844701fe19b4119418785661f1c16287ac829320ac05d886d10ee199443d8637085e02fc02a8559108a185c41b821b0aa2081c100820503fe204c154832906320c4c3fa8149096a0a3c28b859f0b4a061c37f853b02021aa435e878b0f0608ec36c86dd0d320bdc38c809d1481061e154861709c20f0c3c587830db21a6438c840b0826103c07a8861030e215a0a4c82b102610bc149820703fe1f1c0e7886114921ec43e480dd0372195c16d85470c3e0fcc12b81730af2052412341cf8f8e0a4c1d983890c4a14442a481f1059615e42ec82350eaa091c0a48172817f02ec4368559108a21dc4158551040e07fc01782190492073c3fa842f0cca21ec05f87b105be0b7406642df90ee20ac332832110f50b763e382dd10c20ecc1c485110a92176c1d681f885bb20ac332887b085e20dc0e483a510ad02fe2d3863705b60ecc430831710260acc4a8885709820c8432687c70ee21f2405f42db8c1614441e6428f8c6e20ac217864d0ee21dfc14b865510c2171c1c48548839f21dc415831d0e5102ee43b882b085e1b1c0e782070436080405d81f300aa1944066c317102502ee284882b0aa207fc3fa831f0f8e02ec26680cd063a0c4c3898055102602c434b880a819b185c361877f0626204c259814f09ba25d459083250b8e1dd42a340bb8fea12841dc85090a2a15440ff802f063a01542db80bb07220de205dc857106e14b42ad86350ea20a3c05d80cc851f0a8c20686170e261b0c365871d0b1a1a242e283c90ce5073e2a8820703fe073c43b828d8a1216b4486828c839f21dc10385d310ae1b1c41588370aa200bc2d681cf03921ec414787f5063e0c4c18e87c7102601540dc85b3031a1e4446d81f500da05bc0a683b6851f078c46686cf0c75073e2d682070436174c42b86c7098218dc32585090a2a185c41b855103fe00bc16488610a5a15ac2c1847f08de151c30f85790f22073c0f981e300aa18ec13a86cf083e17c446686490f62127403c877f1642195426e83250e2e229c18141cf90561fd418f87c706260c744098055052607d40c683b7039e101c24e87130ec60c942f0428d8c760dc430f85710ad61ee42a4428783c2015213fcac70e3d004e009800900220d5213bc8cd06f509a607e861d043a086c102802f08d628ac26f8a390afd099e1658b44849707cc02a42358a220d62118c61b15b908be0f48054843f0edc1de849283872c3c3fa4085967a0214293407980861acc388877100f219342ce85a30b52092c31d821f06b608040e1422d8b1e151210bc4c10c99083630b832f0b12165456842098ab211cc1af88850e7624ec104413b80861564239835f06820e7c37b88850e7624ec09d4209827610aa0e8c29300a906d60ce820907de0ee425284d0833b01d40da819d03a1082e3068605083e269c0fa874283df1304442873b112226fc1f0851e83d718dc23784c104d103ee1c0824508a2104c07d857e83af138454a41cd896e10aa0e1c42b0822103c2e04141827e2c8c0a041c18916075a0dfc2c313a21ec20d8c1270f610696019880481f3069419780f8833f131c49a41178836105c08b41118ad6044209ac675026903e607c818309ce) (ReplayFast.packedGroup 6 0x6e45668145087a234400f85ff11660e9c02d8075011e022408b8171089224ba12dc2470005096625a84c70886095e06f81f08457121c0f841bd83c208aa0cdc1bd03e102be0a68a6d0df20c2c05781090336079a0f8c1f10f8d095601e834883fb224439d8a570b4e2b020fcc6e50a7507c612387c480730fb401c86328357091c2a74009863a0c4c12387b1102606e40c681f111b606ac392806b02de053c0fe800901c207e20d5c2c1029a07d40b7806700da1bcc0d5879083e3063446d897903e1094e0d682b90515094606584e1167a16d2046c08d0b11093e1f585e2849b0a8c1a6424986260c5c0928b0e848f19a40164243801e0af4157405980b200ca120c0030fb502e620880b9085908fe0928724808b0114525423b8cc60092092cb15024a192c11ac02d0cd20092092c09f00fe049210ec1a90f56297453f412b825610f2064c3d707b610ea02ac0c900a902fe05f805480bb017402a409d813a0152094c12900a900d601a80548417082c02a41138226015210dc43700a908262d9805483fb09cc02a41f98f2a01520fac7d500a907ce124829a83e313a402a41e987e601520f3c96300a906360c6805483cb1d2c02a415f8492057a0a8c24902a107861a8805483bf228402a41d98e5601520e9c72100a9073e17c8054838b1ba402a41ad8e1e01520d5c6fd00a9063e3568054831722a402a406780ce0152032c06500a906261298054830f095402a4183849a01520bfc24f00a90596141805482c3090c02a406b80d601520a9c24100a9052612481f8827f096402a406d80da015209bc5bb00a903862d78054814b076402a409f83e2015203dc1f500a900f61488054804b21dc42a887901b200b401280790f8a07cc1908054804b21dc01288030c4601ec01e881280f70ccc47d8b45105e027c210403d862e0c6402a8a190f8900964358877004a204c01e80a50f5e01ec18b8054814b185c26080030fb620cc3ce81c905da11c442f86210c66120442182090276010c36886a10dee0fe446e8a2b072e0eaa01ec0e100aa00f416381f1056e1d9a01ec0e105fe0a52012c2c910d6130400187db10661e745a280b1004a00f431680e10c62015417f876700f61f1405287af03520724176847110be28045358aa510861d341bf89d50ac100f65a2802510d6000c3ed88330f3a00f402a82ff00f61f143d781c905da217c500862113da210a01ec617059221ac31b84c100061f6c12481eb130207e4421864d03a61dc43bb871d0e7a273c2b4853f007a054c3d740e190d618dc26080030fb607ac4c088430c9a0cf42b040d9942621da04bc92905a203d44d784d881031304442873b08ba2cfa03dc8cd03e2077c00a406f94721654024c20d053d00de05b8970800721dc41480030fe602040a487c4801b217c0e48802800705243e28003026e2c540b080fe8007262c04b885f001a204c0018803006e1fcc58a83b100922474152831f064a1f1418e8055119601741a44049931600dc3f9804905b21f1201bc8ad04bd000e00688131316188c01b80030f8900364c5806f1006000c3e2808101c1000e00187af012e217c3118abb108611b4006815700f60e0458a83b1098e12fc0d480d880df01bc3e28319162901be4c58097001a020402487f305d60ca438c86d30f0a01bc58a4097959e025a037c85f052e0ec2024cb1501021fcc02481370626204c18e8055031a079c00a40498f5e000c0dc898b0f2e037c247866f064a0a9c09f8145012e2284482804900dd04de58a831d1196015458a86370762130402382c310661e741898813029a1de41a480f30de60cdc19a880300ce258c15180b1019e1ebc238891d02ca19342ce81e904b221ac17d846502da1b443c1813682cb0a8c327877c82c302043f98b15063a079c02a414990ee2c5408687f30642050e0f28054821b0b6443b4019884a006443b4109847e015207fc251002903de0a1809f0289038e304856f067d03260fa81e106ae038a05fc5b10b76288a039c0730d7d02ee4db87b0814322444428365130a119203fc1df00a901a62db805480c31034023827f0cb101760c6816503761d543bc8161047e0534367876908821814333402f8efe2234273832f0312060c0bf818a805723341da4017802e01fc05d866910aa01a403f801700562c3c1038669005e15a42a8863300ba0184060886b0f8a01e64d883b480c314545a5848115fd017605883b1149200c65a28812805f005c05d89970592081c00b85690aa201fc319802f09021fec1c88461076201a410e821b040a017407e84e3081a13945408261035a00c202ec207002e15a42a8807f0c6600bc2408afc805f081c00b856900562c3c2a8807f0c6611841d8866900d2086c0ff802f059208645a5825b0bca19ac222847f147a2c5441984c10c6e01743c5877f0d1a01e41f887b680bb185c080865510260c940f181f3168a07dc1aa827501420c0a015c0bb00fe01a400b821d0436081c102802f0592086433483b100c21c4c01586c30d961dfc352868910aa11c450b812f1456270416780f70b2a02fc5a585e508fe017205fc5070e9e0e442ad4061802e01fc05d80bf00d10176283874f00ba0d842ad405d808e24c42f786548057086c38986c9110e1b2c34486a5017601fc0348119002e0874102802f131611c45068133025e))) (q (ReplayFast.packedGroup 6 0x2340cf8595023a01220cfc59500e6089a046c9c112be13dc046859280e7067c039421b835e01b4079416982d2052c03e417787b205da04cc14b060d019603283d10131084e003887a840711e42898619022107f6066887a83eb019c0ba41f182ea05fc18141e98ad2157c11680d083cf0e04236839a80a70ebc1d480530811074e0a98113029e0c2a0e6c38710010416082845a838f05340fa40ad8c1e02b418341bb8a12157c0f185d082af055c24c416f82de07c20bac17503e105de0bb81f082e705cc0f841b3836607c2033c06703e101ae03581f081b7036c0f840e981d207c2073c0e703e106e60dd81f0836b06e40f840cf819e07c206bc0d703e1035606a81f081bb03740f8406d80da07c20d7c4d303e1053e0a781f082cf059c0f8416b82d607c20a5c14b03e1058e0b181f0829b05340f840fb92d603ea042c1810109025e30d8096805f185c01741ab85d20d3a072c4c501c9067e196825c833b120419540a1899202820ccc61b0b990636317864280ab091c02a417d881e0732061c2ef018505ee23883688007000c13641798c8e223a054c6450151044e15f8112821f0ae40874171824a0b120adc3570eb9056612388f080b30b0c02c4147848e16b20a0c12503d102fe03480be826718a43c04129915e2112093c7a1048e1e7208bc7c10f61045641b82471065042e1dd84ca815305840544107960e21b2081c45f03e103de2ca822081e705e40f840ef813e233403f823e81d7147459f871b0e2a1a3439881a70c0e067a04ac1a908e2030404a889b06b61a843978133022a067a02ac4c10e51000644888850db60ca4154861708e219043d088370182031405b80010d32109c394897512fe040431c805504c60dca000c5f30a0a140c28c80010b5610aa04ec313063a02741048812813b11c44368119043206fc02387a1106e0e4431b84c106260c7418f80830a5605b440981d103e216742cf85a50e5e1e0c0c6821b025206043c8809d04661f4c10940e587960f143b94019848e0062004c119001206aa071c5ad099d037e0e1809f00fe22b411f40d383e20c5c1d2881281930a140f8406f83860c7c0f884cd0069017626384e308d60bb407e821d054a2acc05e80b3065e1cb439b888d0d1a01ba01ac1f103860c4c01a805d102502be18f81c28113022443d4035863e07c4189803510250246135824f13c5022618e81c280f32d2c12388450ab221b203bc557108501d6123879a80e30ae43a44063899a07c2030c247085e20aa02cc247037e0bbc02c812680b703ac0f840558c6e0aa41948a310196051c354819480a31bcc181404b848e0902015c41708f22b8200fcb3d0a65006e43b8007848e007c003882900762c3c331887900a20c741238829021a07c40dc801b00fa07641a483350bd1006e1238829021a198c43c8a13098218dc023879d1066090408c817b0036118424a84851086217c1fb84e30e5e1e0c015401b848e20a408681f10cc621e450984c10372040c00d80f50216217c271846300c203fc1af804b1085006e12388290372006c07f4051848e20a401d8b0f021a07c40dc884904aa0c940288a13003e001c123882900762c3c331879d1066090424a84851086217c1fb87830b79014601d8b0f109201d403b8247105204340f8866310f206e446980ff0492033c0f388128077091c414801f084a08ea015cb3d035d001e1238007005621aa003c03b000e0fa4242849508c2007c212824702322c3c27e879d108621ac42f810d061a0e0427185c50e3a227439687850cc621e431b84c1167a06040d74007800e1b1201dc08b003e00ec212824710d6227c30085ff0bf6198c58a8235161e092418e831f102607c40dc807b01fe03dc0678051015d00ee509801f048e109401d830d10d500ee1c3801f007601543108107048e192c212802510d62c3c07f831d00f5015630984c1048e18dc2128119107a210c120879d10be155c20684e3070214e454f83930b961c74396818102b500ee4e586631396007c21280070741007e58a8247003e123c42a401f9426265c325824701de046401d8797064a015400f82491025007e12381c7161e0c7412d8063003e066418f81f503e2088c22f8a2280ab0c9428a864b048e03bc12d81b500aa200c1948813003f007c0e38b0e803f091c18e831f03e206e400f84b309a60d24511816103a5015612382410a2a2d2c421864b01de096c02d8623116615b40e383e5161e1ee442f827100aa1cbc0fe831f062607c440981b90359015623484f50342080c079831d03b100ee325824701de096c01d84170c42091c08c879710d617ac4f786110c2601c41c3880314de041c194819d002a204c1f7864702f900ee325824701de096c02d8aff048220cc3ce886b0bd60e3401d81f101120ddc1b6884308d20e0402a84bf01ea01e40a040898bd6091c0448843113e038c47085750bfe03241d483af01221022044c2470f3a20cc12084e308d20154122840b0c2210fc03cc0e501a603fc58740558aae14e42e485cb070211a430a84e30c6e1c7c391871d113a1abc3968785008213d4279818107ea15fc2098159094500ee2f5824701be06e4566814501ea00ec03c8b0f01120c7402a408984820d6c1b688430aae11a41c0896f097d007e06f801f0885016e25a8259003e131c0f8401f81be) (q (ReplayFast.packedGroup 6 0x1a3444288910e66069c50686390b8605ea005c6170182005c0958471003a130431b81070036002c4428891127602e44fa8a0d0c72065417285f70b821af41008691047a098c32d400b803a04ac1768617018206a4238801b0da21a8435a81a7034604b40cb807309fe0882000c01b025603bc3d8801d0432192c24f80010042002c01889d0804303bc00e810700f2155401b81c3004204842be4037820e00742aa80790aa203bc3d884250256101c04e400b8c9604ac24f82c90016070c00d8031943a01fc1654017825618dc08385a506ca2912005c12b01de1ec423887a1106e00742608637084a041c0238313080e09bc44a80830a5605b4422836506ce146c2cf86a10d6a1e0c069809304a22cf451f84fb09c617f42a6809c800304ac07787b108e21e8441b801d0982006c08388050c2e0bb40008559043a010c09d83f90da21a8435a8783145600dc039884f033d0006095807503861e8441b80ef0f62201400e82ed08e21304083800b002e000401886d1110a226c28e84328063006c14e803102e2204a000c837025603bc3d88471100a007417680750f42002c01f8017038602c40188a8d000100fe00e80170256130431b810700361e2c3c186d9110a2244050829d007d00060588107003a20dc3d080ef0f62192c095849f100a01d40058555002e070c1768471098218dc00d80310da2221444880a1000200fe10b863906461474371817d0ac500c614e803080170074176812b08e2006c083800b010200fc39687370e5e2234346804881030074176812b08e2006c083878b0f061a3436c8049910a24ec046403f8016041c06c85a50b3e0074176812b0392185c23884c10c6e006c0c0803f110a224449d89bf148e28340ca85f70a7a13ec2e086e50dde17b4191838305e608e408086d50dfd00fe17686170256006c36886a1138208cc193832d0646032c0fc400b81b200741768617025611c431b81070036031405b800b0e5a1cdc3978733111a1dfc34686bb01f2221404080490a3610a401f8a390bf20b34112400b816e031406c801d05da185c0958471098218dc083801b010a1e2c3c187850db21aec040851b0852021c35584f70015021605b80c50c2e04ac238801d098218dc0838181010a141415580f70d321cec4cd4085816e031408385a50b3e04ac23884c10c6e2b4c2e084e1010903de35a86d105da185c095801b010e01cc07b40d9825611c408381ef0da21a8406c812b0c6e085c3bb8715003a0bb4238801b020e29141b3808c81b30074083812b0c6e085c3bb847109821c544df81ef0f06185c39781810d6a1a8436882ed00360314043804880eb007407787b1100a0bb409584710f4220dc2128107049a101c137807501b22252077c0ef10550076212801d025503be095864b003603bc0e1815f8012127a0adc1f103b10526079817300da01ac0a6814f0f22048c392412b8532022a076c15b01da04aa089c6050832044a0a1c357038104d60928a1d00fe1d6a091c6450225046e47481d301e6110c0b9806b029a0d4a082c0d70291009e53b8027153901662538055820a115200ec8c70096006c08d824100aa1ec40d288570f4220dc00e8107080e0164091835f01b1048e00e885700aa1ec42388407058600cc0918b3e81b311c430b84c10c6e041c295816d0b3e1b443c180d9065a0f7a091c71b0d9a071208dc14303850366083861706ca034e23884c10c6e020c0b686a10e5e1e0c049823280eb11c403a869d167d01d628e852a80c301f4084830280ab007400d80ef0386022c0048240803b022c00e8240805f0114431401b805e006c06c402f80c2006e017832100360c22017c22700360c2432580d30049006e03a832100ea091c113801b01a6215a00dc123044e01d431b81070b4e091c00d8117042e07ac3b887770ef6211438e87150e7a1ccc4e7811b0a9a21841c4802f069a1074010402f848e041c091807503d621142d38637042e1ddc39e89cf0e2a006c08b87710e3a1dec399811b10c218942a68471044e022c02a89bf0efa1aec3bf888d04ca0d9c10c864b024e0454176861703fa057c0178a27010e04d2017c1070b4e18dc10b87710036045c238877b0e661df4176802f0d1a09941b383650eee07ac0938115002e14640e5415f8566185c16483890ad611c431b8a5f010a137429f86030c12064c0af41cb8c2e0bb4446847105a60b5c3b0832d0852270411984ef046e072a091c227048e231c0ed82cb11860e3a00ec6651399006e00d801d09720c844e6401d848e089c04581230039007e3bf81070a06141417283e70cee007c0eb422783860c744ec4223939a2c544e2401581d2035c00a421f863a273210ec35f0101058e0b18302829303a4392413d80c6288a06ec48b0a02105c118869b0e72279a010c2cb143900760da80dd058e2d1415a8149003a008409e80f302de12ac49740e781aa039c1df41c5838606940d884070e25003e0078a0e823b21840e18805023a215a0bfc12501de1ec20a2c16f060e0f7403587350925023e033806502de023c0a2813d090a2412032c06701e605bc0a7814d09260714032821c829706d41a481d902960c0c0a9817f02de05d406d80cf043d08760a9821e83e3052c0f841d3857e074a0c4c14f03ea05d437981890605064e4538660823b031c0c98a4a8093) (ReplayFast.packedGroup 6 0xa43a3808e817300142b48093013e096c0c8853e800b271c002808a80470c74043400590f6008c18e8004804721dc002887b00ea025404f803f009e1b3c189831f1026035c0228034800b027c0028247161e024c2b48023056202940c880bb0c1d008e0498191001602e2002c0050046070a05dc4f1013e152c2a282110b2e1752000c1e9000102e60dd8000805700ac00040b7828e000205ac599000102ce05f80008163034400040a984160002052c1b7000102861ff8000813f1424000409d8aba000204dc2790001025e2c18000812b148400040938abe0002048c5870001023e41f8000811b10d40004087845e0002042c7530001020e1bc800080af015c0004081830a000203fc529000101ee03d800080fb0dec00040798962000203ac287000101ce4f7800080df0dac000406b83ba0002034c1f70001017e0f1800080bb0dd40004051826e0002027c531000101262858000807f01a4000403786da0002018c5750001008e00081e30eb6287200fc2770001002e0f68000800b21ec41580050386002c00dc321002d002e000801700b6002c115819b02e60c5c409814d06f5005e12580008017000410c8877049607f400085210a12042c125837b02a20a340718791028e15c404840058002070c0f687dc8003045400086530116002c331801b000a04d400f81c28017001400d808b026a005c0e140058002002c002801b10ae0494587831f1611007e002801d863e273200ac31f10f5002e00581c30116005458c800b0386022c00bc6d7002b0c7c002400b8116006c092880500161b5c002801700360494027817f003a211400a86b31659005600d8125003a2114083804f040e15540bf87a100860bb400a86b90449007600d8125000a04ac083804f02fe1e8402e886100022af42aa850108f2007439c807f0eb6279c21f401d80360494002812b009e05fc3d0805d10c2000455e864b00fe1d1444684790566041c00d8125009e15540bf82ed000a04ac076875b087e0f540ab84a509520c9404b400b80360494402800b10f6022c00d81251389002e002800b002f0c64409400b803604940bf87a1009e04ac002805d10c2131c17681a9013e002c422807908ea010c00b869f0d661cb45328131044a021c27f40178efe006c09280050256131c083817f0f42010c23a86370c2e0bb40d48001002a1dec35c87410c72193411282290b4a0814100807f0e4a026c00e8523002e17d43508a65003d0076095810706c60d7433a875703ad005e3bf888d000a04ac2638637020e185c17681a90002006c29185f5003e02f4532867d0d46017c398818100e500563bf8043025611d400284c70c6e041c30b82ed0352000435287330d4e2994515837d09762acc05980f70e7622442df863906ba0aac1f3400b8256080c3238110800b022c08a84db139a002c00b801b006e005400e813503860c4c409801d0432046400d8023000a091c018402386660ae402280230c46078409c4031803604d443b806f02b2008e199818f0061005600086530016006c09a81c30626204c00d8135002a0014123806f02b1005600d8333031e01140188247089e008c10780148063011443b803103a204140a9830302ce04fa01bc00b009600ca005c9cd00360074005834b0386012c12088c70d6e02940828035036606e4022807d0de60564084814f060500d60e88149006203840b0813f00ce05ac02840318292086c03187908017273400e801b0016037c1a682c3024e0c4c4098035048e012400d8107002e0bbc1898247000a011410382a30aaa0464011803110be11ec31080dd039900c600d81610c8a0bbc09582a500620c942e389a5060900d610c801b006a21dc0d7806303a200da005c01d0036037c00b801d0036002c123834d024e0c4c4098005008a00fc024c0e901ae03fa01fc03f004501160d981b903b21bcc03e810902c604fa011c2470036008c10d813c807f091c10c81190036143c05485c70062217c23d8417033a0752018c2ef025618dc23582a501fa296c3c586cd0d1a1b6406180b514720832011c01b023605cc079848b029a01ac011815d02261102005c2c30256007400d8035062606bc031800b1025005e0188117003a001c0da801b025605fc00b81c3007e1f740ef849f0d6e095c00381b502921bcc031806702b2073c0b7403f8386006c0da82570436001c10c803510ee0c4c03181d1102600de3c881610246079403581fa806302ec00389c48043019c379401d8002194a005c7910412127a000c001162a002a00bc2130f65002e36380018256006c0838637098200740008247005a0494587804700160c4c23880c705de09bc041852b102605b408a8127002e167c368872f0f06034c59e84e309c2217c29e85c309f20684010834d05720ccc0f040218b12081429b400b803600040928b0f048e043408b8425000200b40da801b024a2c3c123812b0c960c4c409814b035a1bcc04780db019e03fa000c08b0036002c07787b10256000406084c103520114430831f0632070c409833302660502005c0ef0f6204ac00080c10982041c0d4804510c21e8441b801d100a0bb45008845004200c418c800a8063041c00e812b1402030400b81a908e2130431b85510aaa0e2404a859f01d50086083801d02562804060801708e213043c587830f12)))) (q (q (ReplayFast.packedGroup 5 0x11403a807b02da1c94368814d04f60c941818183069100160008471018e21ec26084250c8e053c00981d3000a008403d816d0e4a1b4414080a2802700a4022803c8023215c01b801100b600ac0528441035e018c3c8801703fa000405280c90566135c042401190f6070c008831d00e9004601b8105063a00440d78063016a1e4402480a1093d0046220807b06ad0006011802d0046198c0118011048e0004012401180462c3c00e801100260174016802280bb008c04988f5013e287402f805100d2039c02e4013804615a40498001013e00b4319801300c20e742a2818d0776163c041406180462c3c10f8013004600b40088b0f139a008c04983b1000215a431984891222008c04985690c66027c199818f11f6114c0c6401380462c3c10f8023005a00445878061002629d418989cc8027008c04985690c66027c199808d031e004c0c6401180460044016802300d215a4049809f00be18cc02883bf00bb0d540c64051856e03541634011802227340118033863a2c3a008c9cd004600b45878313102601ec011801100ea014403683b7016201140a683d502e900460118093013e004416082bf06aa0172008c0230ad2027c01981c702f20042019c0230126027c01986450c8e01d4009805d810e1742019c0230ad2074c3a14023939221ec0198023009f005c1908a1d01aa01f2019c9c9038621ec18e882b0bae20ac43d81c3011e070c415802310f60c4c4098333031e0ae40198071108a1ec40218219037e0004203885708de1304278809f063e023405a8791008a01b40b686a10d6a04bc07a862b05ce07fc027805d07aa02041a9404f809e1544112406586660ae40c58921013205a40a681d900ca024603d80f0811f008c12986b680e321ec0e1831d011e181435b802309e2027c038810f016a02443c8408f8046070c047882b0626204c199809f09e2183c04e8001090602b432f809703e602a2047c2b90d6d023615c8333020500f601e83490de6019c0e781f4804720ac0118298810305340ba403d807a1bcc0ad4023938e20ac011800110ae21ec4028017011a21841908017010221da046c87b106e1e840e4801f0f61020606682b3013e025402f807d01020b2c0a8814d0c8a02dc3c8804f07aa05da011c1c30046057c43d40218c8e053c0a2802102dd008e40281c310f6008c3ee82e90002215c18f84c10f62101c189831d023a204c046849d093e025401f81d1008a0d2419285e10e25023603a809a8047002c43d80230385018602880908053053c0c48005837206cc37980608003001401680b90ad2024c123809f032218cc2a2818d01760f042c78001011a) (q (ReplayFast.packedGroup 4 0x1ec03a867102de222c392400f80021ec400288450fba010c0e18425080e06ac402400d9392003442b887b03860c7443b86b7007e011403a81050069003600a81c2800b272414c800d000e001400787b30022216406084c303520034039802e80230044006400f80020034018824700262c3c01c800f0049004e18f8004802300c40c8800f80ae122c01b8031048e014c55d899312cd003643d800d00360012006c0af000b00140038005076200040028031048e003401c800f004900364e6800d00660012007c031048e00dc245805700f2014c035804d07720eec0d78142801b27340028b0f001e06e4039800d010e1c2c000862302722442007c001000a00440098219001a188c039801d06661c2c19c833b00ce008400789fd042a0b8c15e8090804300040b780f30956029c0aa80ab09da0b8a00ec00100e6188c1a481650486061c00e809102dd0076000834902ca06f405382ba801b00140088073048e265c08b879d10660032009c04b00090046008808700ad0046000838d005603a406b807506a900162eb8005003e070c43d8005001221da002c00500a201f2002c00510f61adc0e14005811200442128005066602340c780b50f220114032860300de127a002c00100221ec423881c3018e21ec26081b1100a021c3ee8005016a) (ReplayFast.packedGroup 3 0x6ac40140038012198c001400f80020ccc09c4003800200141c380090006003c587824700961ebc421885f00ee00041c084e308ea012c02182ef048e20cc3ce82c9008e273429c86370b961724008869f0dea01040f380e501f622743c288ff102e0c4c2da401180020e04271871d0e8a1dfc1e38451103a23fa007c62314de105c23d811f00aa0164256802700fd000e00080050012091c1c38003001b188420b847b00b22a9421e40098532271443d81c3063a21dc43d81c30012000443b81d1007e0034002884508de21ec26081c3084a0c7c1898813010e01140078333057202340c7879100da019409f85fb0602))) (q (ReplayFast.packedGroup 2 0x2b6c0078247004a003442f400f80be099c000881306520662005c8c70016000a004c0170005001e00281288007000c0038008800700241d8800300122c3c123825b132e1ebc2388019139a0c7c189831d098229d400882b90666023405980450c460784007401180020024587804b048e00144218043018e) (q (ReplayFast.packedGroup 1 0xc00080c90469001636b8003009e000611182990006000401d801e8003000419080088003000400180070016155c3258005070e0d34103811705da) (ReplayFast.packedGroup 0 0x8b0446000c002801b0c96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h30 h32 h56 h58 h60 h63 h82 h92 h122 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z919,Z2055,(R u121 Z2938 121)⟩,⟨(R u7 Z339 7),(R (R Z1206 u32 32) u56 56),Z2257,Z3330⟩,⟨Z519,Z1493,(R u57 Z2490 57),Z3665⟩,⟨(R u7 Z714 7),Z1773,Z2693,Z3881⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4071 u32 32),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R Z992 u18 18),(R u121 Z2109 121),(R u121 Z3028 121)⟩,⟨(R u65 Z418 65),Z1235,Z2276,Z3433⟩,⟨Z552,(R u30 Z1520 30),(R (R Z2563 u18 18) u58 58),Z3719⟩,⟨Z758,Z1850,Z2760,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z160,Z4109,Z160,Z160⟩,Z1054,(R Z2168 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z453,(R u121 Z1280 121),Z2341,Z3551⟩,⟨(R Z596 u92 92),(R Z1603 u127 127),Z2630,Z3782⟩,⟨Z802,(R u101 Z1901 101),Z2801,Z3973⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z4144 u60 60),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u7 Z1139 7),Z2223,(R u128 Z3302 128)⟩,⟨Z480,(R Z1390 u92 92),(R u63 Z2385 63),Z3601⟩,⟨Z679,Z1727,Z2676,Z3833⟩,⟨(R u82 Z897 82),Z1957,(R u128 Z2905 128),(R Z4002 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4050 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,Z2061,(R u121 Z2942 121)⟩,⟨(R u71 Z361 71),Z1215,Z2262,Z3337⟩,⟨Z525,(R Z1497 u94 94),(R u121 Z2516 121),Z3689⟩,⟨(R u7 Z723 7),Z1799,Z2700,Z3885⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4075 u32 32) u56 56),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R Z996 u18 18),Z2126,(R u121 Z3041 121)⟩,⟨(R u65 Z428 65),(R u57 Z1248 57),(R u101 Z2310 101),Z3449⟩,⟨Z567,(R u63 Z1566 63),Z2570,Z3735⟩,⟨Z771,Z1865,Z2773,(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z181,(R Z4125 u56 56),Z181,Z181⟩,Z1076,Z2185,(R Z3155 u127 127)⟩,⟨Z458,Z1341,Z2346,Z3568⟩,⟨Z626,(R (R Z1653 u92 92) u94 94),Z2643,Z3787⟩,⟨(R u1 Z827 1),(R u37 Z1910 37),(R u63 Z2817 63),Z3978⟩⟩,⟨⟨⟨Z289,Z4153,Z289,Z289⟩,(R u7 Z1149 7),Z2228,(R u128 Z3308 128)⟩,⟨Z484,Z1396,(R Z2432 u127 127),Z3610⟩,⟨Z685,Z1749,Z2680,Z3854⟩,⟨(R u82 Z903 82),(R u37 (R u7 Z1974 7) 37),(R u57 Z2921 57),(R Z4019 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4061 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,(R u57 Z2074 57),Z2999⟩,⟨(R u71 Z367 71),Z1222,Z2266,Z3382⟩,⟨Z538,(R u30 Z1506 30),(R u121 Z2529 121),Z3707⟩,⟨(R u71 Z739 71),Z1818,(R u101 Z2732 101),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4088,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1012 82),(R Z2142 u58 58),(R u128 Z3095 128)⟩,⟨Z440,(R u121 Z1265 121),(R u101 Z2320 101),Z3481⟩,⟨Z571,(R Z1574 u32 32),(R Z2588 u122 122),Z3760⟩,⟨Z785,Z1869,Z2786,(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z185,Z4132,Z185,Z185⟩,(R u82 Z1109 82),Z2195,(R u63 Z3226 63)⟩,⟨Z469,Z1362,Z2370,Z3574⟩,⟨Z644,(R u37 (R u1 Z1678 1) 37),Z2647,Z3794⟩,⟨(R u82 (R u65 Z845 65) 82),(R u101 Z1933 101),Z2839,(R Z3984 u32 32)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4158 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1167 71),Z2236,(R u128 (R Z3314 u127 127) 128)⟩,⟨Z490,Z1447,Z2439,Z3645⟩,⟨Z700,Z1755,Z2685,Z3873⟩,⟨(R u82 Z907 82),(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57),Z4029⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),(R Z4067 u32 32),(R Z61 u18 18),(R Z61 u18 18)⟩,Z970,(R u121 Z2096 121),(R u57 Z3013 57)⟩,⟨Z386,Z1226,Z2271,Z3388⟩,⟨Z546,(R u30 Z1510 30),Z2544,Z3713⟩,⟨(R u71 Z746 71),Z1840,(R u101 Z2742 101),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4098 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1034,Z2152,(R u57 Z3110 57)⟩,⟨Z447,(R u121 Z1274 121),Z2332,Z3514⟩,⟨Z576,Z1584,Z2615,Z3775⟩,⟨Z796,(R u101 Z1891 101),Z2795,Z3962⟩⟩,⟨⟨⟨Z189,Z4138,Z189,Z189⟩,(R Z1126 u94 94),Z2219,(R (R u63 Z3235 63) u64 64)⟩,⟨Z476,Z1366,Z2376,Z3579⟩,⟨(R u30 Z655 30),(R u101 (R u65 Z1704 65) 101),Z2663,Z3821⟩,⟨(R u82 Z891 82),(R u101 Z1938 101),(R u128 Z2887 128),Z3994⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4163 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),Z2251,Z3322⟩,⟨Z499,Z1487,(R Z2461 u64 64),Z3656⟩,⟨(R Z704 u94 94),Z1760,Z2689,Z3877⟩,⟨(R u82 Z913 82),Z2029,(R (R u57 Z2929 57) u58 58),(R Z4035 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4046 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,Z2056,(R u121 Z2939 121)⟩,⟨(R u7 Z341 7),Z1210,Z2258,Z3333⟩,⟨Z520,(R Z1494 u94 94),(R u57 Z2493 57),Z3666⟩,⟨(R u7 Z716 7),Z1787,Z2694,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4072 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z993 u18 18),Z2112,(R u121 Z3029 121)⟩,⟨(R u65 Z421 65),(R u57 Z1239 57),Z2299,Z3434⟩,⟨Z554,(R (R u30 Z1521 30) u32 32),(R (R Z2565 u18 18) u58 58),Z3721⟩,⟨Z759,Z1853,Z2762,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z161,(R Z4110 u56 56),Z161,Z161⟩,Z1058,(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨Z454,Z1288,Z2342,Z3563⟩,⟨(R Z597 u92 92),(R Z1604 u127 127),Z2632,Z3783⟩,⟨Z803,(R u101 (R Z1904 u69 69) 101),Z2803,Z3975⟩⟩,⟨⟨⟨Z284,Z4145,Z284,Z284⟩,(R u7 Z1145 7),Z2224,(R u128 Z3303 128)⟩,⟨Z481,(R Z1391 u92 92),(R u63 Z2388 63),Z3602⟩,⟨Z680,Z1728,Z2677,Z3835⟩,⟨(R u82 Z899 82),(R u37 (R u7 Z1962 7) 37),Z2908,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,Z2064,(R u121 Z2943 121)⟩,⟨(R u71 Z362 71),Z1219,Z2263,Z3338⟩,⟨Z526,(R Z1498 u94 94),(R u121 Z2519 121),Z3696⟩,⟨Z728,Z1813,(R u37 Z2703 37),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4076 u32 32) u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z997 82),(R Z2138 u58 58),(R Z3050 u127 127)⟩,⟨(R u65 Z430 65),(R u57 Z1250 57),(R u101 Z2311 101),Z3467⟩,⟨Z568,(R u63 Z1569 63),(R u82 Z2580 82),Z3756⟩,⟨Z773,Z1866,(R Z2776 u56 56),Z3946⟩⟩,⟨⟨⟨Z182,(R Z4126 u60 60),Z182,Z182⟩,(R u30 Z1091 30),Z2191,Z3158⟩,⟨Z459,Z1347,Z2348,Z3569⟩,⟨Z628,(R u37 (R u1 Z1666 1) 37),Z2644,Z3789⟩,⟨(R Z833 u18 18),(R u37 Z1911 37),(R u63 Z2824 63),Z3980⟩⟩,⟨⟨⟨Z290,(R Z4154 u56 56),Z290,Z290⟩,(R u71 Z1161 71),Z2230,(R u128 Z3309 128)⟩,⟨Z485,Z1397,(R Z2433 u127 127),Z3613⟩,⟨Z687,Z1750,Z2681,Z3861⟩,⟨(R u82 Z904 82),(R u101 (R u71 Z1988 71) 101),(R u57 Z2922 57),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4062 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z964,(R u57 Z2076 57),(R u63 (R u57 Z3010 57) 63)⟩,⟨(R u71 Z368 71),Z1223,Z2268,Z3384⟩,⟨Z540,(R u30 Z1507 30),(R u121 Z2532 121),Z3708⟩,⟨(R u71 Z740 71),Z1819,(R u101 Z2734 101),(R Z3909 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4095 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1021 u92 92),(R Z2143 u58 58),(R (R Z3102 u92 92) u122 122)⟩,⟨Z441,(R u121 Z1268 121),Z2325,Z3508⟩,⟨Z572,Z1580,Z2594,Z3762⟩,⟨Z787,Z1870,Z2788,Z3958⟩⟩,⟨⟨⟨Z186,Z4135,Z186,Z186⟩,Z1112,Z2205,(R (R u63 Z3232 63) u64 64)⟩,⟨Z470,Z1363,Z2373,Z3575⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1692 65) 101),Z2650,Z3811⟩,⟨(R u82 (R u65 Z847 65) 82),(R u101 Z1934 101),(R Z2853 u127 127),Z3986⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4159 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),Z2238,Z3318⟩,⟨Z491,(R u30 Z1449 30),(R Z2456 u64 64),Z3651⟩,⟨(R Z701 u94 94),Z1756,Z2686,Z3874⟩,⟨(R u82 Z908 82),Z2011,(R u57 Z2926 57),(R Z4030 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4068 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,Z979,(R u121 Z2100 121),(R u57 Z3014 57)⟩,⟨Z387,Z1227,Z2272,Z3390⟩,⟨Z547,(R u30 Z1517 30),Z2547,Z3715⟩,⟨(R u71 Z748 71),Z1842,Z2748,Z3924⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,(R Z1046 u5 5),(R Z2164 u122 122),(R u57 Z3111 57)⟩,⟨Z450,(R u121 Z1276 121),Z2333,Z3515⟩,⟨Z581,Z1585,Z2616,Z3776⟩,⟨Z798,(R u101 Z1892 101),Z2798,(R Z3965 u32 32)⟩⟩,⟨⟨⟨Z190,Z4141,Z190,Z190⟩,Z1129,Z2220,(R (R u63 Z3236 63) u64 64)⟩,⟨Z477,Z1384,Z2379,Z3591⟩,⟨(R u30 Z664 30),Z1712,(R (R Z2668 u56 56) u60 60),Z3823⟩,⟨(R u82 Z892 82),(R u101 Z1939 101),(R u128 Z2893 128),(R Z3995 u56 56)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4165 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1175 71),Z2252,Z3324⟩,⟨Z500,Z1488,(R u128 Z2481 128),Z3658⟩,⟨Z705,Z1761,Z2690,Z3878⟩,⟨(R u82 Z914 82),(R Z2034 u56 56),(R u121 Z2935 121),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4047 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,Z2058,(R u121 Z2940 121)⟩,⟨(R u7 Z343 7),Z1212,Z2259,Z3334⟩,⟨Z522,(R Z1495 u94 94),(R u57 Z2497 57),Z3668⟩,⟨(R u7 Z720 7),Z1788,Z2696,Z3883⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4073 u32 32),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R Z994 u18 18),Z2117,(R u121 Z3039 121)⟩,⟨(R u65 Z422 65),(R u57 Z1244 57),(R u101 Z2304 101),Z3437⟩,⟨Z558,Z1553,(R (R Z2566 u18 18) u58 58),Z3722⟩,⟨Z765,Z1854,Z2770,Z3936⟩⟩,⟨⟨⟨Z178,(R Z4111 u60 60),Z178,Z178⟩,(R Z1072 u69 69),Z2170,(R u121 Z3149 121)⟩,⟨Z455,(R (R Z1312 u18 18) u58 58),Z2343,Z3564⟩,⟨(R Z598 u92 92),(R u128 Z1641 128),Z2641,Z3784⟩,⟨Z808,(R u37 Z1906 37),Z2805,(R Z3976 u56 56)⟩⟩,⟨⟨⟨Z285,(R Z4149 u56 56),Z285,Z285⟩,(R u7 Z1146 7),Z2225,(R u128 Z3305 128)⟩,⟨Z482,(R Z1392 u92 92),Z2389,Z3604⟩,⟨Z682,Z1729,Z2678,Z3837⟩,⟨(R u82 Z901 82),(R u37 (R u7 Z1971 7) 37),(R u57 Z2919 57),(R Z4013 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨(R u71 Z365 71),Z1220,Z2264,Z3339⟩,⟨Z529,Z1499,(R u121 Z2523 121),Z3701⟩,⟨(R u71 Z733 71),Z1814,(R u37 Z2712 37),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4077 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z999 82),(R Z2140 u58 58),(R u128 Z3083 128)⟩,⟨(R u65 Z431 65),(R u57 Z1251 57),(R u101 Z2316 101),Z3469⟩,⟨Z569,(R u63 Z1571 63),(R u82 Z2583 82),Z3758⟩,⟨Z776,Z1867,Z2780,Z3955⟩⟩,⟨⟨⟨Z183,(R Z4127 u60 60),Z183,Z183⟩,(R u82 Z1103 82),Z2193,(R (R Z3179 u58 58) u64 64)⟩,⟨Z460,Z1355,Z2362,Z3570⟩,⟨Z631,(R u37 (R u1 Z1672 1) 37),Z2645,Z3791⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z1915 37),(R Z2829 u56 56),Z3981⟩⟩,⟨⟨⟨Z293,(R Z4155 u60 60),Z293,Z293⟩,(R u71 Z1163 71),Z2232,(R u128 Z3310 128)⟩,⟨Z486,Z1402,(R Z2434 u127 127),Z3620⟩,⟨Z693,Z1752,Z2682,Z3866⟩,⟨(R u82 Z905 82),(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4065 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z966,Z2086,(R u63 (R u57 Z3011 57) 63)⟩,⟨(R u71 Z369 71),Z1224,Z2269,Z3385⟩,⟨Z541,(R u30 Z1508 30),Z2541,Z3710⟩,⟨(R u71 Z742 71),Z1824,(R u101 Z2736 101),(R Z3910 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4096 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,Z2145,Z3105⟩,⟨Z443,(R u121 Z1270 121),Z2329,Z3509⟩,⟨Z573,Z1581,Z2601,Z3763⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),Z2791,Z3960⟩⟩,⟨⟨⟨Z187,(R Z4136 u56 56),Z187,Z187⟩,(R u82 Z1114 82),Z2217,(R (R u63 Z3233 63) u64 64)⟩,⟨Z472,Z1364,Z2374,Z3577⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1698 65) 101),Z2651,Z3816⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),(R Z2856 u127 127),Z3991⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4160,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2241,Z3319⟩,⟨Z493,(R u30 Z1450 30),(R Z2458 u64 64),Z3652⟩,⟨(R Z702 u94 94),Z1757,Z2687,Z3875⟩,⟨(R u82 Z909 82),Z2022,(R u57 Z2927 57),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4069 u32 32),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,Z980,(R u121 Z2102 121),(R u57 Z3015 57)⟩,⟨(R u1 Z402 1),Z1232,Z2274,Z3427⟩,⟨Z548,(R u30 Z1518 30),Z2553,Z3716⟩,⟨(R u71 Z749 71),Z1843,Z2753,(R Z3931 u56 56)⟩⟩,⟨⟨⟨Z155,Z4105,Z155,Z155⟩,(R Z1047 u5 5),(R Z2166 u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z451,(R u121 Z1277 121),Z2335,Z3525⟩,⟨(R Z593 u92 92),Z1590,Z2618,Z3778⟩,⟨Z800,(R u101 Z1898 101),Z2799,Z3971⟩⟩,⟨⟨⟨Z191,Z4142,Z191,Z191⟩,(R u7 Z1135 7),Z2221,(R u63 Z3237 63)⟩,⟨Z478,(R Z1388 u92 92),Z2382,Z3596⟩,⟨(R u30 Z668 30),Z1724,Z2674,Z3825⟩,⟨(R u82 Z894 82),(R u101 Z1940 101),(R u128 Z2894 128),(R Z3996 u60 60)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1177,Z2253,Z3327⟩,⟨Z503,Z1489,Z2483,Z3661⟩,⟨(R u7 Z710 7),Z1763,Z2691,Z3879⟩,⟨(R u82 Z915 82),Z2049,(R u121 Z2936 121),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,Z2059,(R u121 Z2941 121)⟩,⟨(R u7 Z344 7),Z1213,Z2261,Z3335⟩,⟨Z523,(R Z1496 u94 94),(R u57 Z2503 57),Z3670⟩,⟨(R u7 Z722 7),Z1791,Z2699,Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4074 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,Z995,Z2124,(R u121 Z3040 121)⟩,⟨(R u65 Z424 65),(R u57 Z1245 57),(R u101 Z2307 101),Z3439⟩,⟨Z563,Z1564,(R (R Z2567 u18 18) u58 58),Z3724⟩,⟨Z769,Z1860,Z2771,Z3939⟩⟩,⟨⟨⟨Z179,(R Z4124 u56 56),Z179,Z179⟩,(R Z1075 u69 69),Z2174,(R u121 Z3150 121)⟩,⟨Z456,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2345,Z3566⟩,⟨(R Z621 u5 5),(R u128 Z1642 128),Z2642,Z3786⟩,⟨Z809,(R u37 Z1907 37),Z2806,(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z287,(R Z4150 u60 60),Z287,Z287⟩,(R u7 Z1148 7),Z2227,(R u128 Z3307 128)⟩,⟨Z483,Z1393,(R u63 Z2392 63),Z3608⟩,⟨Z683,Z1732,Z2679,Z3840⟩,⟨(R u82 Z902 82),(R u37 (R u7 Z1973 7) 37),(R u57 Z2920 57),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z366 71),Z1221,Z2265,Z3373⟩,⟨Z535,(R u30 Z1505 30),(R u121 Z2525 121),Z3703⟩,⟨(R u71 Z736 71),Z1817,(R u101 Z2729 101),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4085,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1000 82),(R Z2141 u58 58),(R u128 Z3084 128)⟩,⟨Z436,(R u57 Z1253 57),(R u101 Z2317 101),Z3479⟩,⟨Z570,(R u63 Z1572 63),(R u82 Z2586 82),Z3759⟩,⟨(R Z779 u32 32),Z1868,Z2783,(R Z3956 u56 56)⟩⟩,⟨⟨⟨Z184,Z4129,Z184,Z184⟩,Z1105,Z2194,(R (R Z3209 u94 94) u122 122)⟩,⟨Z467,Z1358,Z2368,Z3572⟩,⟨Z635,(R u37 (R u1 Z1677 1) 37),Z2646,Z3793⟩,⟨(R u82 (R u65 Z843 65) 82),(R u101 Z1932 101),Z2833,Z3983⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4156,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),Z2234,(R u128 (R Z3311 u127 127) 128)⟩,⟨Z488,Z1408,Z2435,Z3644⟩,⟨(R Z699 u94 94),Z1753,Z2684,Z3868⟩,⟨(R u82 Z906 82),(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57),Z4028⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4066 u32 32),Z35,Z35⟩,Z969,(R u121 Z2093 121),(R u63 (R u57 Z3012 57) 63)⟩,⟨(R u71 Z370 71),Z1225,Z2270,Z3386⟩,⟨Z545,(R u30 Z1509 30),Z2542,Z3712⟩,⟨(R u71 Z745 71),Z1825,(R u101 Z2740 101),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4097 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1030,Z2148,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z444,(R u121 Z1271 121),Z2330,Z3512⟩,⟨Z574,Z1582,Z2606,Z3764⟩,⟨Z795,(R u101 Z1890 101),Z2792,Z3961⟩⟩,⟨⟨⟨Z188,(R Z4137 u60 60),Z188,Z188⟩,(R u82 Z1121 82),Z2218,(R (R u63 Z3234 63) u64 64)⟩,⟨Z473,Z1365,Z2375,Z3578⟩,⟨Z652,(R u101 (R u65 Z1703 65) 101),Z2657,Z3820⟩,⟨(R u65 Z856 65),(R u101 Z1937 101),(R Z2857 u127 127),Z3993⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4162 u56 56) u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2250,Z3321⟩,⟨Z496,Z1473,(R Z2460 u64 64),Z3653⟩,⟨(R Z703 u94 94),Z1758,Z2688,Z3876⟩,⟨(R u82 Z910 82),Z2026,(R u57 Z2928 57),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4070 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z991 u18 18),(R u121 Z2106 121),(R u121 Z3027 121)⟩,⟨(R u65 Z415 65),Z1233,Z2275,Z3432⟩,⟨Z549,(R u30 Z1519 30),(R Z2562 u58 58),Z3718⟩,⟨(R u71 Z751 71),Z1844,Z2758,(R Z3932 u56 56)⟩⟩,⟨⟨⟨Z158,Z4106,Z158,Z158⟩,Z1051,(R Z2167 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z452,(R u121 Z1279 121),Z2340,Z3550⟩,⟨(R Z595 u92 92),Z1591,Z2619,Z3780⟩,⟨Z801,(R u101 Z1899 101),Z2800,Z3972⟩⟩,⟨⟨⟨Z258,(R Z4143 u56 56),Z258,Z258⟩,(R u7 Z1137 7),Z2222,(R u128 Z3301 128)⟩,⟨Z479,(R Z1389 u92 92),Z2383,Z3599⟩,⟨(R u30 Z671 30),Z1726,Z2675,Z3830⟩,⟨(R u82 Z895 82),(R u101 Z1941 101),(R u128 Z2899 128),Z3997⟩⟩,⟨⟨Z334,Z1182,Z2255,Z3328⟩,⟨Z512,Z1490,Z2488,Z3663⟩,⟨(R u7 Z713 7),Z1765,Z2692,Z3880⟩,⟨Z917,Z2053,(R u121 Z2937 121),Z4044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
