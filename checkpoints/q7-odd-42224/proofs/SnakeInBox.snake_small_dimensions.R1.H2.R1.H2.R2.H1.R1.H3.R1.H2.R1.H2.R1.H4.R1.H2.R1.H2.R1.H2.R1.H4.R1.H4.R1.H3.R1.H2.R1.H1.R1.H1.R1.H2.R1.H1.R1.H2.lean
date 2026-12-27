import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2479468 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (lf 1026915284316102818) (lf 55530505183301) (lf 9076870068535266394278)) (node (node (lf 5435957257) (lf 100066832859176) (lf 5435957257) (lf 5435957257)) (lf 59926672416811) (lf 62128917192781) (lf 62129722466349)) (node (node (lf 101715631349911) (lf 131955757547606) (lf 101715631349911) (lf 101715631349911)) (lf 132504104607917) (lf 794697) (lf 132506789224625)) (node (lf 8191210140627843104918) (lf 68723839311901) (lf 140202699612375) (lf 140754468831452))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 1026932878649892996) (lf 7584161893)) (node (node (lf 1812111379) (lf 131952938975276) (lf 1812111379) (lf 1812111379)) (lf 1062946280693858444) (lf 5839167571) (lf 139104396091597)) (node (lf 102814874558611) (lf 12282388643) (lf 68725987057755) (lf 2007267)) (node (lf 106113677910169) (lf 69823216705591) (lf 141302345474257) (lf 1153061708313116862))) (node (node (node (lf 92919001325701) (lf 3162463) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277356552) (lf 128107132035271) (lf 132506789388489)) (node (node (lf 86321931657349) (lf 109963377180726) (lf 86321931657349) (lf 86321931657349)) (lf 12819226791) (lf 1098999269653364932) (lf 69826572574823)) (node (lf 3394471143134332141580) (lf 135801968320663) (lf 139103053766813) (lf 974935)) (node (lf 2617548835) (lf 140200686117023) (lf 15772459235) (lf 1157563658807279808))) (node (node (node (lf 112711552835717) (lf 85772107743256) (lf 112711552835717) (lf 112711552835717)) (lf 10994520702001000833058) (lf 7315529805) (lf 15906726059)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 35737416572945) (lf 1108007568553853078) (lf 140203773452463)) (node (lf 6375612447) (lf 4501284810151336230938) (lf 53332690034775) (lf 8389615707)) (node (lf 55528088969251) (lf 35738289143856) (lf 130307766132933) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 55531042021381) (lf 9076870067985174806694)) (node (node (lf 9731940489) (lf 116559507521576) (lf 9731940489) (lf 9731940489)) (lf 3984712917445207425036) (lf 12396644407632368042000) (lf 68726792233005)) (node (node (lf 6789122479188201341064) (lf 126459138850916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030800529) (lf 6376104027) (lf 9445818464107209818288)) (node (lf 53330676293663) (lf 1564735) (lf 1144037465621479582) (lf 572024230805094494))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (lf 127005875298467) (lf 179226167279687) (lf 7047258153)) (node (node (lf 10403094675) (lf 1523770) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 14698586323) (lf 139104127590573)) (node (lf 120409073868947) (lf 837769598262853778) (lf 68725987057741) (lf 2023635)) (node (lf 106113677893785) (lf 69823216672799) (lf 1153045214564941984) (lf 141304359002305))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (lf 97318121808009) (lf 8560226109437932765320) (lf 1080992019110461640)) (node (node (lf 702645114753925252) (lf 138550679928886) (lf 702645114753925252) (lf 702645114753925252)) (lf 1450033) (lf 9003002017000365523092) (lf 13503521126143666995246)) (node (lf 121506572230797) (lf 9076626847213796245654) (lf 139103322218701) (lf 8523800631)) (node (lf 11208532131) (lf 140200551866543) (lf 15772442787) (lf 3227907))) (node (node (node (lf 918828892453732493) (lf 109961363914776) (lf 918828892453732493) (lf 918828892453732493)) (lf 102815948431523) (lf 14027432133) (lf 1941613)) (node (node (lf 100615985488019) (lf 123158724870216) (lf 100615985488019) (lf 100615985488019)) (lf 91880723694654925561987088) (lf 712789) (lf 1144045712696983726)) (node (lf 6375596055) (lf 102816351084699) (lf 69825498701855) (lf 8523833403)) (node (lf 55528357404677) (lf 35738154827808) (lf 9003056068993060733092) (lf 3277079)))) (node (node (node (node (lf 2483101701) (lf 3178813) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 112713432342661) (lf 57731273498697)) (node (node (lf 10805715081) (lf 138549740404776) (lf 10805715081) (lf 10805715081)) (lf 130303739125901) (lf 132506252353737) (lf 139104396091627)) (node (node (lf 828750302635278472) (lf 131956831289446) (lf 828750302635278472) (lf 828750302635278472)) (lf 8855301943827497287824) (lf 14967087323) (lf 974947)) (node (lf 53330676293661) (lf 69823350956091) (lf 53332690051105) (lf 572022031244836926))) (node (node (node (lf 22541129293829) (lf 3260747) (lf 22541129293829) (lf 22541129293829)) (lf 1035927981128999074) (lf 15436792007) (lf 62129453998121)) (node (node (lf 7748434236364146507923) (lf 1753174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 14698569875) (lf 9298240007368016167084)) (node (lf 981886983952621714) (lf 531458844581576726) (lf 68725718556701) (lf 1728691)) (node (lf 123708011454621) (lf 106115691405495) (lf 1859683) (lf 141304224686305))) (node (node (node (lf 900812294115631236) (lf 3309933) (lf 900812294115631236) (lf 900812294115631236)) (lf 128105521225897) (lf 181426532859980) (lf 1925227)) (node (node (lf 30238650343447) (lf 125356808634426) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688745) (lf 47834326425623) (lf 140203907735787)) (node (lf 990879889489084564) (lf 106115288719513) (lf 121510330736797) (lf 17114783975)) (node (lf 11476983971) (lf 7084410014100092207262) (lf 59930162520101) (lf 3350935))) (node (node (node (lf 1302673) (lf 92369446043676) (lf 1302673) (lf 1302673)) (lf 129204361715875) (lf 14832738501) (lf 68726792478821)) (node (node (lf 963857191877664914) (lf 138551887888456) (lf 963857191877664914) (lf 963857191877664914)) (lf 132503030849709) (lf 712777) (lf 508967238281003088)) (node (lf 12819112095) (lf 102816283967642) (lf 12913153249393756520478) (lf 68727664771132)) (node (lf 95119098552483) (lf 141300197695665) (lf 4353927054535982596166) (lf 3178785)))) (node (node (node (node (lf 9463472261) (lf 3326269) (lf 9463472261) (lf 9463472261)) (lf 96218610196643) (lf 125908377247941) (lf 62129454243881)) (node (node (lf 14027071633) (lf 109962706092076) (lf 14027071633) (lf 14027071633)) (lf 1062946280693907620) (lf 1080987069898653896) (lf 139104127639725)) (node (lf 10404368998033204142098) (lf 3691405347) (lf 14967070875) (lf 811091)) (node (lf 87046200935750735069642768) (lf 69823350956079) (lf 123710025212113) (lf 140203773386943))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663461) (lf 44535120453641) (lf 128108608659625)) (node (node (lf 10182981046451145187332) (lf 1966192) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 16040468655) (lf 121510330785989) (lf 1957999)) (node (lf 33537319477269) (lf 101717107957927) (lf 139103322218715) (lf 16443547861)) (node (lf 123708011454609) (lf 106115691372719) (lf 7181492323) (lf 1157564759124345056))) (node (node (node (lf 95117487743109) (lf 3342703) (lf 95117487743109) (lf 95117487743109)) (lf 8560118005452542083208) (lf 15705260236) (lf 7449960491)) (node (node (lf 47832447049751) (lf 117660629778496) (lf 47832447049751) (lf 47832447049751)) (lf 62125695672361) (lf 1108007568553951430) (lf 140203907735727)) (node (lf 1302559) (lf 101717040758936) (lf 8265136760400524181660) (lf 16577781943)) (node (lf 15235113123) (lf 1581121) (lf 468429893160960036) (lf 3162383))) (node (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 14832738445) (lf 62129722662989)) (node (node (lf 88520954929301) (lf 131955623329876) (lf 88520954929301) (lf 88520954929301)) (lf 106114751766697) (lf 794709) (lf 508966138500743216)) (node (lf 14966579355) (lf 68723570860077) (lf 123710025195679) (lf 139104664527069)) (node (lf 125905692598437) (lf 1153027620231053472) (lf 135805726957799) (lf 3309861))))) (node (node (node (node (node (lf 286739) (lf 3326247) (lf 286739) (lf 286739)) (lf 1026913085091496068) (lf 55531042054213) (lf 8781695141208057757862)) (node (node (lf 3288604689) (lf 102265856147496) (lf 3288604689) (lf 3288604689)) (lf 33538393350181) (lf 62128917192777) (lf 68726792429645)) (node (node (lf 101715094462601) (lf 138552827412566) (lf 101715094462601) (lf 101715094462601)) (lf 132503030833297) (lf 794649) (lf 9445818464107210014928)) (node (lf 1318945) (lf 68723570745373) (lf 122610245099679) (lf 139104597410012))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 1026937276964839556) (lf 62129454227529)) (node (node (lf 1812127763) (lf 138550008840236) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 6107603027) (lf 139104396091565)) (node (lf 120409073885339) (lf 12282388627) (lf 68725718605909) (lf 2007251)) (node (lf 123705863954585) (lf 69823216705583) (lf 123709890896033) (lf 1148553160883421374))) (node (node (node (lf 110511187370117) (lf 3211615) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824421) (lf 114912455598217) (lf 132506789388457)) (node (node (lf 117108525703317) (lf 116560447045686) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 990909030104334484) (lf 62129856897071)) (node (lf 3394471143134332092428) (lf 7010591510958326464662) (lf 123709890928845) (lf 974903)) (node (lf 2885984291) (lf 105015911309487) (lf 15369789603) (lf 3162371))) (node (node (node (lf 112711552966797) (lf 92369177608216) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 6241755205) (lf 16040943787)) (node (node (lf 100615985504407) (lf 139650862661696) (lf 100615985504407) (lf 100615985504407)) (lf 62126769446953) (lf 9076798001593970114710) (lf 1080995317913796782)) (node (lf 2080595991) (lf 4501284809600976371738) (lf 69825498701915) (lf 8389615675)) (node (lf 24741763391493) (lf 35738289143840) (lf 9003074085041039229124) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (lf 30239321546787) (lf 11953868503918762827780) (lf 1908841)) (node (node (lf 10805715085) (lf 125355600674856) (lf 10805715085) (lf 10805715085)) (lf 3984766962290204639244) (lf 123709085556937) (lf 110016382146554406048989228)) (node (node (lf 720660063086346376) (lf 131956697071716) (lf 720660063086346376) (lf 720660063086346376)) (lf 132504104607889) (lf 8255152219) (lf 9445818464106941382832)) (node (lf 35736342732825) (lf 35738356244535) (lf 1144036915530088606) (lf 572024230805094462))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 127008023060679) (lf 57731139051561)) (node (node (lf 12013707411) (lf 1572928) (lf 12013707411) (lf 12013707411)) (lf 7449468971) (lf 14295916691) (lf 130307497500845)) (node (lf 837756402579759250) (lf 1499191) (lf 68725987057693) (lf 2023603)) (node (lf 123705863938201) (lf 96111964126363120197550110) (lf 9445746397716005126304) (lf 141304358904033))) (node (node (node (lf 110512261177481) (lf 3342687) (lf 110512261177481) (lf 110512261177481)) (lf 128104984289445) (lf 1044945627757707400) (lf 1049465172316979368)) (node (node (lf 954848892909928580) (lf 109963645616186) (lf 954848892909928580) (lf 954848892909928580)) (lf 35737416622125) (lf 1098999269653250196) (lf 13503584177088541573166)) (node (lf 121506840682637) (lf 9076653869361651826838) (lf 123709890863261) (lf 7986798679)) (node (lf 11476967587) (lf 140200551866527) (lf 1053968771944571042) (lf 3252619))) (node (node (node (lf 918828892453707908) (lf 116558433779736) (lf 918828892453707908) (lf 918828892453707908)) (lf 129204227498147) (lf 14832771277) (lf 62129722712165)) (node (node (lf 118209782145171) (lf 125357748158536) (lf 118209782145171) (lf 118209782145171)) (lf 91882494582086001678942224) (lf 5839167513) (lf 1974385)) (node (lf 6375858207) (lf 104466155454634) (lf 69825364451415) (lf 2072701)) (node (lf 10773096719422698307588) (lf 106115691389105) (lf 9003074083391570215076) (lf 3326231)))) (node (node (node (node (lf 4630585349) (lf 3195197) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 125908377215173) (lf 57731273498665)) (node (node (lf 11879456905) (lf 139649252048936) (lf 11879456905) (lf 11879456905)) (lf 130304007577765) (lf 123709085524113) (lf 132507057873069)) (node (node (lf 828750302635262088) (lf 138553901154406) (lf 828750302635262088) (lf 828750302635262088)) (lf 8855301943827363070096) (lf 14832853203) (lf 974899)) (node (lf 35736342700049) (lf 35738356211759) (lf 53332689952801) (lf 141304358887647))) (node (node (node (lf 22541666164741) (lf 3293515) (lf 22541666164741) (lf 22541666164741)) (lf 1035927981531660455) (lf 1646665) (lf 7047028777)) (node (node (lf 1220629) (lf 1835104) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 981902380739747986) (lf 8855504637150434525356)) (node (lf 1286173) (lf 531454995955236886) (lf 68725718491165) (lf 1108019663920054450)) (node (lf 106113677861009) (lf 106115691405487) (lf 6913040483) (lf 141304224686273))) (node (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (lf 6789194545579406164104) (lf 1794253) (lf 7449976939)) (node (node (lf 47832447000599) (lf 131953878499386) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446959) (lf 52232641372183) (lf 132507192090799)) (node (lf 990879889489084556) (lf 101717107875993) (lf 139103053717661) (lf 17114783959)) (node (lf 12013854883) (lf 9371810785588751483038) (lf 59930162274341) (lf 3227913))) (node (node (node (lf 1433745) (lf 94568469331996) (lf 1433745) (lf 1433745)) (lf 129205167055019) (lf 15906480325) (lf 59930565189677)) (node (node (lf 963870386419851410) (lf 139651399532616) (lf 963870386419851410) (lf 963870386419851410)) (lf 106114751783081) (lf 5839069209) (lf 508967238281003056)) (node (lf 14966595743) (lf 35738222026797) (lf 12913288357382577635358) (lf 563017030879117372)) (node (lf 125905424130211) (lf 869299194036617376) (lf 4353927054535982596134) (lf 3277089)))) (node (node (node (node (lf 10000343173) (lf 3277119) (lf 10000343173) (lf 10000343173)) (lf 100616656707747) (lf 125907840311429) (lf 7047274569)) (node (node (lf 14027202705) (lf 117659287601196) (lf 14027202705) (lf 14027202705)) (lf 8707655931444491223180) (lf 1008921229187940496) (lf 139104396091621)) (node (lf 10404369013426501148690) (lf 3691405331) (lf 14698569883) (lf 811059)) (node (lf 88521357631641) (lf 69823350956063) (lf 141302345490653) (lf 1153061708850118878))) (node (node (node (lf 9740205143287027277828) (lf 3244369) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 468400752277372964) (lf 44535120437257) (lf 132506789404873)) (node (node (lf 86321931657363) (lf 2064508) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 117112149942421) (lf 62129856929895)) (node (lf 51131384602653) (lf 105015642841255) (lf 123709890977949) (lf 138554908639444)) (node (lf 7084274890716363292816) (lf 106115691372703) (lf 6913024035) (lf 1157564759124345024))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123400) (lf 1679437) (lf 4501501009324950700074)) (node (node (lf 10256777031044749778962) (lf 123158187999296) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416605713) (lf 999917328870719638) (lf 140203773485287)) (node (lf 2214846491) (lf 105565532782744) (lf 9298167940976811278492) (lf 16577650871)) (node (lf 8338730055520019054755) (lf 35738356260913) (lf 486445941139210276) (lf 3211535))) (node (node (node (lf 3288473613) (lf 138548935098396) (lf 3288473613) (lf 3288473613)) (lf 1053944579064430763) (lf 8707854109071898083468) (lf 62129722662957)) (node (node (lf 84122774184073) (lf 138552693194836) (lf 84122774184073) (lf 84122774184073)) (lf 97318390276241) (lf 6510256153) (lf 132507192107217)) (node (lf 12819095703) (lf 68723570860061) (lf 140202833862871) (lf 1153060609204256988)) (node (lf 125905424130181) (lf 9445602264933327044768) (lf 128108608413863) (lf 3326245))))) (node (node (node (node (node (lf 141839281831940) (lf 3260715) (lf 141839281831940) (lf 141839281831940)) (lf 1026915284114751620) (lf 55530236715013) (lf 9076843046387410583718)) (node (node (lf 5436088337) (lf 105564391079976) (lf 5436088337) (lf 5436088337)) (lf 59927477755949) (lf 62127843385361) (lf 68726792429613)) (node (node (lf 88520954912905) (lf 139652339056726) (lf 88520954912905) (lf 88520954912905)) (lf 106114751733905) (lf 598041) (lf 9445818464107210014896)) (node (lf 35736342749213) (lf 11658630518499585654812) (lf 140202699579551) (lf 2089087))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (lf 100617059360931) (lf 1630279) (lf 62129454227497)) (node (node (lf 3025491222364862709779) (lf 139649520484396) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719399) (lf 5704933395) (lf 132507057627309)) (node (lf 102815008776339) (lf 12550824099) (lf 68725718605853) (lf 2007219)) (node (lf 123708011454623) (lf 69823216705567) (lf 1153045214564942032) (lf 141304359002353))) (node (node (node (lf 110512261111941) (lf 3244383) (lf 110512261111941) (lf 110512261111941)) (lf 92919941079177) (lf 1044949476249747652) (lf 128108474212521)) (node (node (lf 117108257235077) (lf 117659958689846) (lf 117108257235077) (lf 117108257235077)) (lf 16040583343) (lf 1098999269653364884) (lf 69826572574767)) (node (lf 121506840682651) (lf 9076653869361651925158) (lf 139103322218709) (lf 8523800679)) (node (lf 6644080675) (lf 105015911309471) (lf 15772475619) (lf 3187075))) (node (node (node (lf 918820095555379332) (lf 1245208) (lf 918820095555379332) (lf 918820095555379332)) (lf 96218878664867) (lf 7315628109) (lf 15772442795)) (node (node (lf 118208171548823) (lf 116561655005256) (lf 118208171548823) (lf 118208171548823)) (lf 62125695639569) (lf 6510272597) (lf 1144046262788374702)) (node (lf 4228112411) (lf 105015911276699) (lf 69825498701911) (lf 8523833451)) (node (lf 55528357437477) (lf 292768064666468384) (lf 9003074085041039229092) (lf 3227925)))) (node (node (node (node (lf 10872832132) (lf 3260721) (lf 10872832132) (lf 10872832132)) (lf 30239724216359) (lf 117111747322053) (lf 62129454243941)) (node (node (lf 11879456909) (lf 126455112319016) (lf 11879456909) (lf 11879456909)) (lf 97318390292645) (lf 132506252353741) (lf 110016824868412175078228012)) (node (node (lf 828750302635278484) (lf 138553766936676) (lf 828750302635278484) (lf 828750302635278484)) (lf 8855301943827497320616) (lf 6241869851) (lf 9445818463007429755056)) (node (lf 35736342732817) (lf 35738356244527) (lf 1843297) (lf 572024230804963390))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 819750800968704162) (lf 14362935495) (lf 7584161865)) (node (node (lf 14161191059) (lf 1638472) (lf 14161191059) (lf 14161191059)) (lf 4228243495) (lf 14698602707) (lf 139104127393965)) (node (lf 981871590655615122) (lf 279253416822489110) (lf 68725718556749) (lf 1859795)) (node (lf 106113677893777) (lf 96114251527134608856825886) (lf 1153045214564843680) (lf 141304358904001))) (node (node (node (lf 110512261243017) (lf 3228003) (lf 110512261243017) (lf 110512261243017)) (lf 101716168319113) (lf 1044949476249747592) (lf 1080992019110232232)) (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (lf 62125695688749) (lf 1761367) (lf 13503584176538450182190)) (node (lf 720662262378037388) (lf 9076653868811560468630) (lf 139103322218653) (lf 7986798647)) (node (lf 12013838499) (lf 140200551833775) (lf 1876069) (lf 3285391))) (node (node (node (lf 385041) (lf 117657945423896) (lf 385041) (lf 385041)) (lf 129205167038635) (lf 15906513101) (lf 68727060930667)) (node (node (lf 118209782210711) (lf 126457259802696) (lf 118209782210711) (lf 118209782210711)) (lf 97318524526761) (lf 6510272585) (lf 62129856946225)) (node (lf 3468267126628559306774) (lf 104466155454618) (lf 69825364451359) (lf 68727664902236)) (node (lf 88255274378863047984037892) (lf 106115691389089) (lf 9003074085041038983332) (lf 3195163)))) (node (node (node (node (lf 1409392645) (lf 3244349) (lf 1409392645) (lf 1409392645)) (lf 10847144907794660253730) (lf 117111478853765) (lf 7584161895)) (node (node (lf 14026940553) (lf 1409068) (lf 14026940553) (lf 14026940553)) (lf 130303739076749) (lf 132505178546321) (lf 139104127639781)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 1466419) (lf 14832853147) (lf 1007715)) (node (lf 53330676293657) (lf 35738356211743) (lf 53332555735073) (lf 141304358756543))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 22541666230281) (lf 22541666230281)) (lf 1035927981531652258) (lf 44535120453701) (lf 132506789404901)) (node (node (lf 46731190509587) (lf 1867876) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 1744981) (lf 9298240007368015970476)) (node (lf 51129505521691) (lf 531458844581478422) (lf 105180088500219139439820828) (lf 16980549861)) (node (lf 123705863905425) (lf 106115691405471) (lf 7181475939) (lf 141304224555201))) (node (node (node (lf 9887797121270329483268) (lf 3285391) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034123428) (lf 1925325) (lf 7315742763)) (node (node (lf 30238650327059) (lf 138550948364346) (lf 30238650327059) (lf 30238650327059)) (lf 35737416605737) (lf 122609976631495) (lf 140203907735783)) (node (lf 990878240020267148) (lf 106115288604825) (lf 139103053652125) (lf 17114783927)) (node (lf 15235080355) (lf 9371810785588483047582) (lf 486445941139456068) (lf 3326217))) (node (node (node (lf 1433759) (lf 1277980) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 13758931085) (lf 68726792478765)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 132503030849705) (lf 712729) (lf 508967238280806448)) (node (lf 10671579287) (lf 35738222026781) (lf 123710025195735) (lf 68726725247036)) (node (lf 125905692565667) (lf 1153027620231119024) (lf 4353900032388126785574) (lf 3178789)))) (node (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (lf 127004935774371) (lf 125908377182341) (lf 7047274537)) (node (node (lf 7674638256168252833928) (lf 125355869110316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693907596) (lf 1080978823225868432) (lf 132507057823949)) (node (lf 87421711769747) (lf 3959840787) (lf 999920078253867162) (lf 549504032302579762)) (node (lf 106113677910173) (lf 34638576148527) (lf 123710025212065) (lf 1153061708850118846))) (node (node (node (lf 84122371432581) (lf 3342673) (lf 84122371432581) (lf 84122371432581)) (lf 468396903785332744) (lf 114912455614661) (lf 132506789404841)) (node (node (lf 117108257235091) (lf 2080894) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 134705007206597) (lf 69826572574827)) (node (lf 51131384569877) (lf 105015642841239) (lf 139103053766869) (lf 1040503)) (node (lf 8265006124671624773776) (lf 140200686117047) (lf 13060772241828668530722) (lf 1157564759124213952))) (node (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034107016) (lf 5436448837) (lf 16040960235)) (node (node (lf 87421443301523) (lf 125357211287616) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446957) (lf 1108007568553951382) (lf 131407411994799)) (node (lf 2214846487) (lf 1531963) (lf 9298154428528259072156) (lf 8523849851)) (node (lf 1351717) (lf 35738356162593) (lf 125909316706469) (lf 3244303))) (node (node (node (lf 2214731785) (lf 94569274638376) (lf 2214731785) (lf 2214731785)) (lf 1053944579064422562) (lf 1712209) (lf 68727060930637)) (node (node (lf 101715094462613) (lf 123159664394326) (lf 101715094462613) (lf 101715094462613)) (lf 132503030833321) (lf 696393) (lf 132507191877809)) (node (lf 14966579351) (lf 35738221912093) (lf 123710025162911) (lf 140754468897004)) (node (lf 125905692565637) (lf 1153027619828400288) (lf 131407143297191) (lf 3211559))))) (node (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (lf 1026915284316102788) (lf 55531042086981) (lf 9076870068535266164902)) (node (node (lf 5436219409) (lf 109962437656616) (lf 5436219409) (lf 5436219409)) (lf 59927477723173) (lf 62128917192721) (lf 59930162339885)) (node (node (lf 101715094446217) (lf 139653010145376) (lf 101715094446217) (lf 101715094446217)) (lf 132504104607913) (lf 1794139) (lf 8892402629997261095088)) (node (lf 35736342749209) (lf 11658900734477227884572) (lf 1008928926708973726) (lf 69827243663455))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (lf 127005338427555) (lf 56630687899719) (lf 7047258185)) (node (node (lf 10134659219) (lf 1490998) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 14430150867) (lf 139104127590605)) (node (lf 120409073901723) (lf 12550824083) (lf 68725987057749) (lf 2023651)) (node (lf 88521223381137) (lf 69823216672815) (lf 1013431976714698912) (lf 141304359002337))) (node (node (node (lf 92919001391241) (lf 3277151) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824393) (lf 936859236700815496) (lf 132506789159081)) (node (node (lf 117108525670533) (lf 131953610063926) (lf 117108525670533) (lf 117108525670533)) (lf 8781505959783715651750) (lf 1098995421161226388) (lf 69826438291503)) (node (lf 121506572230805) (lf 9076653869361651925142) (lf 123709890928797) (lf 8523800663)) (node (lf 3615787041520735256611) (lf 140200551866551) (lf 15504007331) (lf 3195139))) (node (node (node (lf 918828891648401540) (lf 102264782405656) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082665643) (lf 6241755149) (lf 1071986469458690218)) (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (lf 62126769446929) (lf 5839167561) (lf 1144046262788341934)) (node (lf 4228112407) (lf 105015911211163) (lf 53332690001951) (lf 8523833435)) (node (lf 55528088969221) (lf 35738289045536) (lf 8707908163813707907236) (lf 3211543)))) (node (node (node (node (lf 1089541) (lf 3326257) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 125907840344261) (lf 7047274597)) (node (node (lf 14026940557) (lf 131952670539816) (lf 14026940557) (lf 14026940557)) (lf 130303739125925) (lf 132505178579089) (lf 132507057873125)) (node (node (lf 828746454143238280) (lf 139653278580836) (lf 828746454143238280) (lf 828746454143238280)) (lf 8855234388183685070992) (lf 6376087579) (lf 1007735)) (node (lf 53328528777233) (lf 35738356244511) (lf 6510338141) (lf 572024230268092478))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (lf 1035923583082487970) (lf 15436677319) (lf 7584161833)) (node (node (lf 10403111059) (lf 1736788) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 14430134419) (lf 9298240007368016167116)) (node (lf 981886983952629915) (lf 531458844581576742) (lf 51132995575837) (lf 1859763)) (node (lf 123705863938193) (lf 96114251522628260181950494) (lf 1153045214430625952) (lf 141304358772929))) (node (node (node (lf 900803498022609028) (lf 3195245) (lf 900803498022609028) (lf 900803498022609028)) (lf 128104447385737) (lf 1044949476249731208) (lf 1080992018976014504)) (node (node (lf 30238247673875) (lf 117660227125306) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 6376054855) (lf 132507192090855)) (node (lf 8117288054694580748428) (lf 106115288719529) (lf 139103053717709) (lf 7986667575)) (node (lf 15235063971) (lf 140200551833759) (lf 59930162520133) (lf 3293443))) (node (node (node (lf 148437157003280) (lf 138548666662936) (lf 148437157003280) (lf 148437157003280)) (lf 102816082649251) (lf 14027432077) (lf 62129722712109)) (node (node (lf 819742003801809042) (lf 131954818023496) (lf 819742003801809042) (lf 819742003801809042)) (lf 106114751783085) (lf 794711) (lf 62129722499121)) (node (lf 10805829783) (lf 104466155389082) (lf 69825364418591) (lf 68727664902204)) (node (lf 10773348923200854310916) (lf 141300197744817) (lf 1892455) (lf 3326235)))) (node (node (node (node (lf 4630814725) (lf 3277117) (lf 4630814725) (lf 4630814725)) (lf 10847144912193109418018) (lf 125907571875973) (lf 62129454243913)) (node (node (lf 11879587985) (lf 102266124582956) (lf 11879587985) (lf 11879587985)) (lf 792728653582860428) (lf 132506252353681) (lf 130307900350637)) (node (node (lf 50031738724379) (lf 139654889193596) (lf 50031738724379) (lf 50031738724379)) (lf 3959873587) (lf 14967070931) (lf 1007667)) (node (lf 53330676293649) (lf 69823350956087) (lf 436900847076114464) (lf 140204310257855))) (node (node (node (lf 40134926016521) (lf 3178833) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 40136939708425) (lf 128108608659657)) (node (node (lf 46731190509573) (lf 1884262) (lf 46731190509573) (lf 46731190509573)) (lf 12819243183) (lf 414377900465750036) (lf 9298240007367613317292)) (node (lf 51131384569883) (lf 4353710854812276670486) (lf 123709890978005) (lf 16980549845)) (node (lf 123708011454617) (lf 140200686117051) (lf 6778806307) (lf 141303419248833))) (node (node (node (lf 86321394720901) (lf 3309935) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 1925339) (lf 7449960547)) (node (node (lf 47832446984211) (lf 116561118134336) (lf 47832446984211) (lf 47832446984211)) (lf 26941055115281) (lf 122609976533143) (lf 132507192058031)) (node (lf 990879889489035404) (lf 105565532897448) (lf 9298167940976811344076) (lf 16577781975)) (node (lf 12013887651) (lf 9371806279240076607646) (lf 486445941139456036) (lf 3178765))) (node (node (node (lf 11678236816) (lf 117658213859356) (lf 11678236816) (lf 11678236816)) (lf 837765199746654370) (lf 15906611405) (lf 68727060930661)) (node (node (lf 18143619768329) (lf 123159530176596) (lf 18143619768329) (lf 18143619768329)) (lf 132504104607919) (lf 6510256201) (lf 508967238012370992)) (node (lf 12819095707) (lf 68723839311931) (lf 140202833862875) (lf 141304224653533)) (node (lf 95119098552453) (lf 1153027620231119008) (lf 4353927054535982366758) (lf 3227941)))) (node (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 954875284611965060) (lf 57731273269289)) (node (node (lf 1204243) (lf 126455380754476) (lf 1204243) (lf 1204243)) (lf 1062944631225090188) (lf 1080987069898653840) (lf 132507057823917)) (node (lf 102815008792731) (lf 12550856883) (lf 1810525) (lf 2023669)) (node (lf 123705863954589) (lf 34638576148511) (lf 123710025113761) (lf 1153061708849987774))) (node (node (node (lf 92918464454789) (lf 3277149) (lf 92918464454789) (lf 92918464454789)) (lf 468400752277372936) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 117108525670547) (lf 102266795671606) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 121510330671253) (lf 62129856929839)) (node (lf 3394471143134332141588) (lf 105015642742935) (lf 121510733455517) (lf 974951)) (node (lf 1335331) (lf 140200686117039) (lf 15504023779) (lf 1157564758318907584))) (node (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (lf 1400875) (lf 6241787981) (lf 15906726115)) (node (node (lf 100615582834835) (lf 131954281152576) (lf 100615582834835) (lf 100615582834835)) (lf 62125695672337) (lf 1108003719927611542) (lf 140203773485231)) (node (lf 4228128799) (lf 4501284810151336230954) (lf 1826911) (lf 8389615723)) (node (lf 24741763391523) (lf 35738221944865) (lf 134706081112293) (lf 3260687))) (node (node (node (lf 3288473609) (lf 1376296) (lf 3288473609) (lf 3288473609)) (lf 1417261) (lf 62127843418185) (lf 68727060930605)) (node (node (lf 88520954929289) (lf 125358687682646) (lf 88520954929289) (lf 88520954929289)) (lf 106114751766673) (lf 696345) (lf 141303419347177)) (node (lf 14966841503) (lf 68723839311917) (lf 140202833862815) (lf 140754468896988)) (node (lf 774711505958748292) (lf 1613893) (lf 9076870068535266394310) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p2479468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1372579c6b90e152bc628f8ad095df0d1c1a280e313952bb610f834495d71c2c3868ae988ee197422c45138a26144426c4ae788e211ac2224ae58d72257a4cdc3f707fa05ec4cd4ae38182044a570c3bb077201da56fc30513350f3e1e683cf00ed2b76073811095b7011c04e4ad98e3e1e6a2f6c5ed0e42179a56bc4830df12b5632085e2948701145214ad38cfe1dd2568c75d0ee12b3e06684dc957316fc55c4acd8eb61cca13cc66304f12b2e39a81fb0bc92b260f88269052d2b1e13481da958b1c7c39082210dae1802561c04b04b52b063ae878c957f016c0d381568f8721743e180049047216c4114abd854a0cba55dc04d04b51f4e42d87d295731d4436a85fe956f1d442e38732956b1c7c559c6a10ef5267e1a7899e9563137c27084ad0b112abe3b18aad8a561dc241ac83508a12aae32e870a955319a43ba4aa784120d32552c72909812a8e2a984c4954314f428e49a186920d1c16089a0953f1c7c39184dc89971cc426344c389861c8c2654a9d809a112a54dc209047d2a66069874f06612a5e21385f4952b0bfc177807692570ba4495806e95270b741f447db8fb601ba548c2dd15052a3e2138a8d8b6617c2545c2d507d12a260bc8130950f03840584a8584460d12541c19107d12a0631a85e494ff03ac1a44a7d86ea29ea417c82f08a129ee0c583e294f316cc2ea4a7781ce137a53ac4030c46176a539c209047500be017824094bf02bc52f4a7181ce0d1a537c0e706a60d1a536c6390bc929ae07f825294d3191c3864a6784360d12532c4190bd5078e0f1824094c70dcc1f04831907e1f3622887cd1061298610485f4873b08341ce832e94bf05d40984a5d882e17a252dc77314b31c542eb4a5784da0a7a515c5bf0c7228aa52aca3903f609642f285e908e6007c20f494f8346253a529c0e7069129462df8757085618dc302494b8e9a252a527c63904a929362eb87150edd292e30982110475187e108861f047928f629e8a3c840f0c7c1d8836c840308040048206949302a4523c51502590ebe03783af10371f7c42a881a948b19dc3b74a4383f60962520c173012e01da51fc419098128f625484c8947716fc20986370bd128e639c81fb083a17a251bc0e509b928d63688a338d221c0a518c6cf0b8a17fa517c0e300ed28b625484c0945707cc2f24a29872e1e3217ac2f500ed289e3ae876c944b1a3c2e085e2944703142634a21808610542254a1f8042009408584d7088d287618582f700ed20ae04b82b900ed1f163e2882b08a1286e073842b09bd28662d985d6942f10c431f842c942b1d743b74a138cba1b9416282bf06d5284603f807d07cd195e32986570ba91e460bc85190b111e3e3c8870f0f1d283e38987170f19283636c82f50e15282e16182b904b527ce17c89f294131d241d08330940f1c5c3b84a0593f627ac03b49fb84ce27ea501c2c104b5280620985e293ff1b0437844e38856138a4fec82d08a127ee1e1836a93f31d541a349f787920f2c03b49f58af61d4c3cf49f383e2094a4f8c26906e127be06185530e6e27b625384c493d7047c1e2836c934f0ecc4d349e98aca1e324f3c36d06e2271e0b889c693cb0bb403b49e38eb622c24f0c71f0efd277e1e3834693bb087c1e1834293b71cb426249d98e6e25aa287c50f0a1a165a4ebc54d0356275624885ae93a7261c45a49d1877e0f0403b49cf84b6072412e49cd87620d1a4e5c21f00ed272617e81f904b9271e15e8076938b07cc12c49c38b7e178a4e0c6a90bc926fe34d85e4937b0bf4351870c937711cc238877a9373088c12c49b78daa1e724dac42b0eae137a4d9c75d0d0a1dba4d8c37d07d126be3b18770935b1ce420985e89357086412b49a984360c841a449a7876a01da4cfc21f133e0ee44d2c72b0695268e15b89a182e201da4cfc3b906852676179821f04b5266e1798076933319ec37c499784ba096c0e48204932b12a42624993889a112c234842293071ce439685c31306131a4c8c42b0c091fb642f87ec931f1cd4354877c931b02f4087498b86aa22aa4c4c4910899261e2d9860f0bb1261639c84130bc61cb42604983817a00324c0c4ab0161236e3d388da900b2154402497f860e1c124bec8b50c8222e24bdc3070e1525e62e4873292ef0e843c649758d861aec4b9c06f08a21f6c4b8c85f105925be1a2834902f603c24b6c3ff098d25ae2a9877e92d30e5c1f04967894e137a4b2c5bf0c7218024b1c175015e03ba4b0c6c10de5257e2af878892bb129c26e495b8aa61e0a4acc2110be5255e27a88e692ab129c26c4953817a12ac26249518a621dc24a7c1b500ed1f8e3a685f30e360cca3e8c06f0fa21f8a4a6c1d10469252e108832e924b1d344924949805e02724a3c2a1053a072c13e4945832a0f8a4a1c19107c525062588732927f16cc49ec1e50bad1f2e002806f0f8e217c3ed47c9800a1f2c3e4493b8a7a153c22c493980e201cc1e84937800a11443e4885b105d24d63b1876e92671d8c1bb876e92630364198492f810624b603782eb12571f6442e880a92530d9c14e49278c7a088c12d4925842217cc38d832e9247084c36185f291d323a4277850111cd23a647e84f111d12486277850310d923de47a84ef11ed247e277850111ce23d448ec4130981246e48d89090c2a242a48dc6210c1e244248cc2dd07c1) (ReplayFast.packedGroup 6 0x1f22608c2cf07320f82607c63b181b1d642e382290c01302e18b8362981313fc4574c0786ee22aa602c317129521461d0878a86c70e841b1468b8d1611444284c0385921bca600c6bd0f1520c6418853493f30ef44fc416382c60d825ffc52d0cfa1db25fec16702c60d8a41bc83709112f562db8bd489c716fc31b85e483c71d5c271403383be1f2401981e283bf077c105823a97f7170c2f54bf98482070411f4bf7842e08fa5fac06308f51afe35f86f297e70e7c1984bf1842e08ea5f7cbd3115d2fb62af847d0b4d2fae39a869b0ef52fa65f486a708b12fa65bf890a97cf1b5445b4be58e6a22d25f1c6a911292f8616483f897bf06541f44bdd89d622c25edcb7d11292f663a188a697af0ea41d387da97ab07842eb4bd389fe2192531c3751285004611d8011047d241e3e387c90fb61afc41748e38722298a01cc03904791ed63d487b5120d236e46d88e28ba70b4415682b10476174c3794b918eae18dc5c84bd1871e0f8a1c6c2cf071a0f825e7c8bd0f5222aa5e6c6a917971cd43c14bc991562f1e3da88b2978b210c2b843a58ed205a41d24bc382be05843c64bc194a222da1d1c76907461b143c54bbf8d521e0a5dec679105d2eee1c8878c97730e445c94bb787120fca5dac7ff042d2ece1048b4e9763157c5d7c6c10e8a1e225d6c42b0c112eae33585b50bad2ea637b85930f1d2e9e35e866b0de50e961d2878c95ab103c56a4ba5881e18dc2f149618c3225825d1c6950f0529f61c88a7c8faf1f143eb4ba187fa0fdc1dd8a9481db03b426f4b9f87320e6c3e74b9d8d4e1a5422c4b9b8ed20e444f44b99916627d445e40ed81da162426c4b97858208ba5cac76913d12e4e3b48b3c972310ac2df8a510bfe0b0c372822d0cba07242f24b8f880617625c6c39107c12e2e23e85aa93d31d1c4f44b3d8e8a2cf25c4c74d0422184c5c3c5b30be92e1635187809707158c2b48972970300e43188240914322845bfc6a108b12df6356869908b12dee3f7884a96f303345044b778abe109426d4b75800a201c1314b738e5a1362531c2d514c52dc616c86f896df0b7437c4b6d8e920cba09fc52b032204fa5b5c175015e03ca083c257020e09525b4c2d30cda25ca5b3c75d15820f8c1f0877102c214242b880830fa2212a5b2c6db0b8a199a4edc72113b52d8e2d787950b4d279617d89e496c30c7c13481f10436076c3938349068a038c1e18077008e0bec1294b5f808e01da58bc3b106a22d741f982ef152a038c58b4b5d85f20d541f94b17863e0d0c1a3875906d609a41174957864e2c5c22c436786ce0fbc14e486996ba255c4344b5d89e214144364b5b89b613743ab842e96b31ce42e087328feb0c9c3fa4b578092125404e491d8e722472543c0bd150d081e0918206899311dc23984c896ab047c1e2836e96a70c7c1e3836a93fb0bbc17f884e90bf1cac1b6485d8e7217aa42dc3270956037409280b0909f269c03b811f06dd21363ba876f0a4a14cc3af882e90930c941b848418e4a1cc426446038c061c9c3034129825200323fac325001907b63e187c90fea20bc34181ec903b1a4c22c4819903a2062407c81d101d202640e88089007207440147fb903a1fea3f7c81d0fdd1fae40e87ea8fab20743ea445190921142037c84900dd00164248004904b212441245bd90b616f23ffc85b0ffd1fde42d87f68fcb216c3f2482790b6209a419c85f13f91f1e42f87c69043217c427481390be20823f0c85f10251f6642e87d88fbb217442045bd909a16f2228c83308a101be3f0806e8fb31f6403747cf8fba01ba002c7cf0009177e2df85de875b0b8c1d64aef86a62bba50fc019143d281618f8a0495230df4548493f8c2624fa48fc4f9123d248e3a689228bcf18e42f34aa189522a8252bc69914ad28d63d28a34958b183c50c49fb863e27ea4eec31f13b9282618b8a089393190c4e4499d869e267251ec63d158928ee39c8a3a929b1cdc51e48fd8576253247bc8fd11ed09e615f82789493051c5244b518d822d3e2d985f2969b15ec2d44b4b8eae10ac2ff4a9d88562a725a4c7e90fbf1f7c0374b478d721e8a1d5c78b0de60b441d5481b894a1c721d5c7890de605ac172881b07552d1611082c692e311444b888428f8f1f1c0024b43807e094a5a0c669166d2cfe3ae8b36967b1b043c545df8eb218042ef8732967718a4317890a967309ac14c4b378a4e1db24d1c4030bb5025e04b89a2966b170c0ed4b338e36175a598c57b09221692597c30305e201da596c20906652cae134836a9653157c3c6482d88a21b24416885f10a5215624885a6901b203442a87f288f3011c56d811308f200840354b278abe1362592c75b01da0d1a591c47708f20a72590c6d90e112c7e07384da963b01340894b1b8e5a199a58cc31f162f09b41b54b158d3e17b2588c65d0cc22c443ce4b1383aa074e0e9873296231cac1b54b0f86b20ff2586c56f0ad625ca3f8c7f100dd071e10581c68fe31f6442e87f096171a7c0fc85ec96131ae43824b0780e601c41eb44e19532233a26dc4db0e521382582c75708561382581c7c5103d0eb616882e5075a206e40d806e8fbf21543ef4b0189a617d247ec4f909d223f257fc05b02992bf6352870895f70e241fc455d8266157257cc35507f9173e2e7871c95ef038426e45e783f216fc2f34af581ce)) (q (ReplayFast.packedGroup 6 0x2d0e17d8b429a3f191468f4d158f5a345266ec7551a612da63a98b6894ef1d6c53b4a818b7e2a024dfc735137d31361928c4c974b16fc5d24ad58d3a2b52543c4af150d22865be88a094ff1d6c53f4cd58c7633525d1c69b19b9236e39a8ba28f6b1ed446d485b817a216a59cc1f5167135a639382bd058a199a6b3c1d1045d359615e83d49ac7099c1b54b8f8a22162a308c5b30c222e3a6b0c16f01e5357e04880509abb09b41b84d5b8826131a6acc6990ef9355e03880471aab03cc0884d538a6e150c22c4d51915a185c4584d4f88d21272147c059000e00ac00e828d051e0db404e847b028a04b26a6c17f0a2e1622236c08501061bd2022c645082e011423685ec9a97088c3ac8c6e9a8b0ec418f8344968707dc5a14d258eb603c24c8c63f0eb2088c21589910c0a0c141798d449323088c31f8d25132131762b2856318b9290e3228a429a4b1cbc39382230c7e34926a4c0bf001931be31c8c6e9a8f1a543be4d458e5e2c965708b2500ed013e67b804f04b1350e18f821f07860d126a0c4c1098a00a4053800c9a7f1cc426c4cef8cf6343230bc6170d8233ba5c3c611170d2a5e30885b3152d10162008405126d34f61a4817b068934ee1e3879c9a7312cc3994d3780ae053269ac5510a7e1162699c4c7098a11c42104d31843e0f341a24d2f84aa007412d4d2d85f600fc695c1f704b9299e1908a66808b011420b84489a5322ec1bc88949a4f19fc50a40f1815e03c2692c34504b6012c5704ae588562d2c57284d89a471b0461e4d218e8a0e64363878a9a3f011468ec1fb04b911b6236849e9a371d7459e4d198cee285268bc37f136534561df8d138db21e72688c6771a19343e3a48bd70fb615a43c64d0d8b6618342eb4d0b8e8a2d42684c677166d341e32e86e89a0b013412e40f182ea03c2681c5c50d9e1822680c32104520d2267fc10d003604422fdc5fb085d33f6004822e99f70c840064cf9800e002c1014cf784aa024c12c4cf588ae198c1b880af02592ab63ae8aac94ff0c8c53f4cf383f633c60f9800c934b0b8c1f04343934a0d0a677c4270e8e15942f887150f1128a639e8a288c0f1d5c31f842b0c0d33b615e82c103b533ae25880a90a3933a63af86710edd339e38c85d4982716d4609434b86aa0c141798ae100ee038c1a54ce581be263265fc6770ee931462928cbe903f1d6462847c38f86207c20548978cf6225a4dcc3531371338e062800c99c30d4c071811082df044c0b7810e99bf088c3ac8353068926de3a889b6937b1ec44de4cdd8c6a336e2df8cd98e6a178a66bc5550d421e0a66ac6cf0b8a2d2a669c6cf0b8a1802667c541199d31de39b8c7694a316fc5288c39169531ce39a8c7299a31cd43bf407f80fe020437c4ccf8aaa116255cc635157132ee65d876e999b10ac6274b698af61eac3cd4a018e722802405c2fd0e091f661c983950fa21f644058b690a4214a465a883505d6332e3af86750edd2da63ec880b0ee21dd43af876116d225cc34482ea96d319f45b44cc98ade2b023e5c20d04161f2a663c3330bea033421284de998b030c2614cc38e52131a660c521197f1d843b84cbd87c20fa46338393032e25ca2b3c2e1032e0fa22b0c5670ac225ca65dc7150ba932e665185d4996f0e641cd8972996719b46594cb585a62da44b98cb38ebe1dba658c4c3098a1054657c4ab001932b636286bd12e532ae00d802704b109f6330827c995302fc063800c994f13741a482c102fe0f4a652c60d0e8a1b045464b518c1a2d42547c7470d822a3a651c7150ed932861ff85d4993f0dfc1f04c9d86421d64114834c8dff1dfc37f878281df137c26c817d014e03ba64dc4710845326659e87150be1324626d84df15621cc40bf8b249907320c2f14bbd8eca3242335c66b1779325e28f8c95894e1302649c6c1167a1e3c3b28b8299231d9c4b947e18fc20e1a647c0cd09b532362e2873299170314263801f021d322629e84c4990f1d9c3c44c85882a288a641c02b083d32060c8859698ff109c2f84c7d890618c437b4c7b8cf61bca63cc53d0efd31de3be869112761dfa63ac30507f931ce34d877c98e307d40fe800c98df16fc3024c6d819a157c5ad4c6b8e6213124dfc643137d31a645f87631191319e1ca8c6583120f8a631c37711513186088810f034e032a595c3251655317e193812106d90bd618482f4939b0c7c4e64c5d8852209c4174c5b82de03ba62cc491089d315e2608c55898a00a42104c538e2e1e2a628c35115c20d141a3822b145d307e3398c1e989f1d6c0738966989b09d40ed4c4b86420c8c0064afd83ca0b64525448f86320c6c3e343038606123c57e4c498e72104c62285e8988f15ec4aa4c458e421cb42634c438dbe1e72620c211047d30fe18083f8987b1d1c2b2878898771a1449e4c39858608b261bc361014619561af83610caa04643f78834986b148c3b84c338cfe1dba618c0eb095e26d24bac6f90de6121c2408974985f1a74616c68f08b130ae39185e2985314c45684c27887a1c0a612c37915a1308e35c878898431d8c2938770983f16d449e4c1d8da61c2240dc0270019056e1c7815b07c50c7618e881a98370abc154823a98331d8c1bd895082b7056c1b04c17855220b25f9c5b50ba90e7618b839c81a30c5c0688bf28d7f0b4435f4c158da21e6a609c82f0b6e) (ReplayFast.packedGroup 6 0x2ea45b1807300e20f545954c9d801227c413482951b8222d2483c523120d2ed63a1832e975309a45aa8ba9165e00244f882951b820c942e3822903b607745a98dcf01da1dac13f8133116a22e443f88bd0cee18942c9c59316552ea6192826916a6373c00489f1052a370414e8d971752193c5098c0c975300244f88269064a171c11482951b2e0a743ac8b5301da1dac0178dc10e762ea42158a130c112ea619285c70eb200bc00489f1001634e25c0c7590452327407e834496c7373c43f8b63064a09a414a800913e2370401780ed13fa0a5c0ee829d0cd236741ec827f06ba04cc45a88af117a18946e28a150a4614b41c2881717561f325b1c00913e209a44fe82951b2e22e23a3c74711612c9e1348295053a00244f8845916562d946d4494988ee054a388c71b0e220cba48bcca5175e109459340ed81da36e445c40ed801227c413482951b8222d4076832504d20dac4fb8079052a0f2c6e58b531b3a00244f8827f06ba22ec5be829f053a07741648097013621fc455862104760e241f083e702660e1c4538817041a1f7c0c488b30a9a2d8a41bc23b0bae08242d881da81ef0a7414b866903ba1be4120847d129103b600489f104d20a5407b80ec8f8b2ed45cf40f7801227c413482951b8222d401788af117a03dc315c389165503de48b862f059218ac0ee80f7048208ec1f383e114221f1436286c104d209fc192835d037e04cc1b5837102ee36a419582170fc21ff23e2cbab0e7a1bcc626878b175219e438a87670bb2100c3e28836922f0b2431581f110fd18ae07b800913e209a414a8dc1064a0a7c3348b7d121a245c31588911b96047c1b8462b8e7a188437c86f30d8a1b0448985c703b60824114823f002223240408397065e0cd41f3848f02ba1f6a07bc8ab001227c4134829513fa03b614e8b7d117500be6d888bb001227c4134829501da365c45c800913e209a414a8dc11b66373c43f832501da365c59585c701ee076c0ee829d0cd22cec1c48db104fe04cc45a8593117a36744fb88ab05c61be41f3847d030600bc04e459387121e1439e862b0f7622ac51382e307ce147c37c8183158211f42c9855f12df16ac459462b8e7a1d741c4835d07b2289c50a838515821e2c40b85090d7a369423187cc81db0c941348db30b8e03dc0ed8b2b1b9e0a546d8800913e2370416489fd0526025c15b8db502ee01dc597809b1ba203b40ab851f0aa218ac5b284588c5722e445a8677144e22f223dc677144d03b60bb85c703b6077400580c3149203b45b2845908f60ffc206862a81db0d6c1ea87bb0eb225bc25385af01da10ac5c04dd19b6222ea113c55102ad03de59583891b66373c14a887f1b6200244f882691b8208240e4822704520a5c14f82c913fa19a46da817700ee22ec45a88a7115618a43a183e7065e0cd411f871701ee1db4432851f01862afa14ac2951655373e10e8ac69b9b21fc6e5c9e5159136ce59582951b6200244f882691b8236cc14b8d9703ba22dc45a88b91a2222ea6d9cdb3001227c413482951b8236c40df82c9056e27f46da81771b7201dc4848dca9b631cdc6d84db3852a2b2417d82b71b6636d26e5c0791172371e43f8d9f871222d445d88ab116e346c39f85b3117a0f9c1e388a712962494491821106361aec19a815d1b3d36ee1c48dc7078e36ec4554dc9916e22e468688b49b8f371c6e4890b158a24426e4c8b71a3622f26e3c915121a34344894dc58eda1c543ae85d7121d370e45e88b91a3622da449c88f1126346c4464dc183ea36b414f4dbb9b7636fe45c8dbd85c621fa6ddc8b5114e21fc52588b69b730c94134836b06e205dc14a800913e236de5978d9694cb07d43558a649703219445c88ad170221fa6dac269109136b634b8dac852b09a400489f1064a018c02d8459134e27dc2e4884902ee28141ea8ced058a0a543334db382ee01da6d8c00913e2154c6d7cb7d0f0536b635584589b5722e459e88b69b530adc6d449099b5636b44848619121536b63098625122136ae445888f0c1a22326d4c9fd07a9369e2608147098d18ae31588871116223c3118da48c57369c31586250c6223aa315c90b0c5623ba6d3c8b9116a369633b85da9b4710342a884c09b431df423b877e9b3f1f6c03787c710ae004417186ca96db0e845b649f182461fd44f84d9d876e0daa6cdc54d0efd366620e88409b2f207414e4d9584ea21226c9c12302a5364634887809b1f1e3415887889b1b01bc42b4d8b876609cc1b547738d0a1dca6c4c68f0bc9361e13382969b0b048c1b64d83835a015c0ab4d818d22116257bc4af15ed35fe3098c3a9afb1a0c6bdc5290ee935e63ae8ce9142a1dc4341852112e535de69e834503b60af41e94d7586a20d1a3f8c7f1033135ce507894a958f0c942e381f1158d35c669a84c49acb0dc40bf8d64903b1a9440e4d6f84da1a4c36786669adb048c28e4c2b8e5a30aa6b5c739188a178a6a0ca0108263112626c6210ded2d8639b853d0ef5286e3908b608d6f1d6c50d46b18b923132189c6b108aa1ada186c30d00e60c4a65ac2e719691f661ed87d895cb1d5c57245d38c4a174a022c1fb008926461a7899096c31cb46a040ed8eb603b252ac35316c1290e5218a54955f0dec5574a8f8c1a2a3a698c3791151294631b8a50986b1d8461a413f870204fa59cc6971671))) (q (q (ReplayFast.packedGroup 6 0x38be45d88751c5b14ac715c38115a138a61c888a89c4f22a443a839114c538961be82d5150511c62388e109c471dfc3c18e218d461efa70fc121001934063ac8d009c3b22ec1bf889494e70d340ee8a729c3722a41b988949c33155470bc05f02ad385663188ba9c2700f40064e1197461a6c20f802b1501363e6c7882d0f11383e05d8b46986f12a46b6416382c630da6dcc323095e03ac6dc80b09be3171c6f847478e8e22f2706c1210161322e0738c8b0019290e392872f0446290c6254e0b818200f40d3810a94471ce45114de786a6088c6f38c4b069138261a982230685288e20e8a228697088c1a54e0784460d2c12d4e05883a07f442e4e038366068403b4e0181ce2732405c63d1015270639a81f913812d7e086811301ca2d7a6ffc39305a60f826fec1a700ed2d961368b649bf703941e84df985ea249a6fbc6e11bc137d62a98cc49be7026c3824b478182003237acb470de937c61148604938b0f3c57744f784362712276c1fb00ae00b20dec0730379139627684e509ee239a276c8f509da23926f7c0c11bdb00f40894de9809237a26f5c04900ed37a60d3811298fb0b8c63e4de780820d4c1118343069234bc65580970211290e31c8a429bcb010467f810f012e009c1294de38ca6305a6f0c609142e180236ac63d0daa180a5b9c63f08562dcc3024b77819a2dda6efc6950bd534be1118d2f189537763d2877e9bb33764485862711dd376e09184589bb318b431088ea9baf374c2f44da3894e368a6eac6330c5223aa6e9c41908b125ae3d4896a9ba3170c3994b698daa2da24efc31f13bd373605380c89b9710542614dc9863e1cca6e3c6330c5e23ba116c1c90459371636a860093eb0e244fa44b98e5a12e42f54dc385c60fa26e0c4a7123936ee2df869f14012ade1928ab69b731e4426e4b2380c60a5c591802702ad369e2538da69b6b33cc527404f8c72013a6d9c4c100521312027c5bf19e6290c0274db18c4a175a6d4c63b092211126cfc913114624546b7c5c51add34d620984c290f723ec69a887a9b3b0c7c1a44d7b85ba0dcc69cc38b07c129be3ad831f14dd349617383e69a23020437b4197832e0b9c1f44d0d8a3e289a3fcc0050ff207aa676c67d1af52f7e33e8774976b01740aa4bad880e17525d4c3ff0bb52db633e85330ee92d8e06b87c696a308445a84b55868a34941a14b5383a208b2593c52b15930e0c5684a7581be0d22538c75b14e1292e2a6878094330e2c5314a118fa61f3a4f8cb730c11252616a8bde9213065c3e8490784220cb2268c71d09a217d246fc76306f21dba449c75b12a9212616d89728f8720cc16582db0fb51cee3c283d48e270c6c067833289670c5c5b642958a8211620e7c2c50dcd06fe69e8d4300ed03de2938774805f09a414a8713064a073c1b583cb0f8622e464e80ed064a00244f88269052a00bc38981bf1b9e2d8c5d481cf06d627dc1e5884910fe1f0c1c487510b8e37043b5800b0cee229c45788ab0e7636fc07b8ab7053e12cc0ee81c90de629d435c8bad1159212600489f104d20a546e081bf1b9e18aa0e7c1bf1b9e00244f88269052a37040e7862b916a164e314887e839f073c37581bf1b9e164c43f41cf837e2ea45b18dcf001227c413482951b8203b4389845b114e22d443f88b9115622f435287c31b2e0e5c3ae8749053e047c16481dd06de025c560878b0482054c60d8a110a3e152c3b688b30ce22e0a0dfc269052a1c4c0df8b550f8618ac0e747c3965e1a9414e41cf84d206fc5a98dc301d906fe389800913e209a414a8dc1037e27f414e82970cd21a940ee8dc8837f1c4c076800913e209a414a8dc1037e2cac0e780970f8607c46e5829f023e25223e1c1bf10fd073e1348ac9053a0a5c35281cf0f86223a0dfc849037e1c4c134829511260a72424c1bf0e2609a414a8849053e224e35288b890930b2400489f104d20a546e081dd120d20de15a8232837f03b41348295106e224c45b88a7037e22f41cb8d1a837f00244f88269052a370441b832501da224c11b86eb05c624243b581bf06d627dc03c8dc6906f00244f88269052a370445582e3120d1c4e00489f104d20a546e0845916561724424811f0e260a7c14e866703ba0b2459782b7106e237c3738b53120f22d445b8a4b114d237e38982691092047c5d48b26906f09a4424811f052a3732389c29504d21c4c41b889383ba0a5c4fe88aa906f1c4c4558837001227c4334829504d237045b188b51a1a22da41bc713001227c422c86930cd20a541348849023e372c6e0890b11be27f45b18297121224440ee8a188e2700244f884590d2622e414a82691092047c6e5871310fd1f0e445888d0f86077468847c3871209a419281db19da08cc5a988928e271c4c17183d9001227c422c86930cd20a541348849023e372c2e48b2b01da1dac6e0890904d20c940df8dbb03ba367403c8d9e8e2700244f884590d262cac1c485c901da09a414a8325193a164c69c80f713ed0cd631281e708123692196c3350e260cb207bc0790cee0b8c31281bf0e860f9c0c180f70df21bcc14981db106e08240f38bb50e220cd411f8717063617540ae876d08ba10ec48387c29a732ea4453459381da327433b862516c6373c2e3876b052a09a413f8325026634e42c98d9d852e076c15a83108b2707742c988bc9a73) (ReplayFast.packedGroup 6 0x283c3c5855f0d7227c25dac0c117692e4621587570c6e16fc5c88cf31c9934fe3958d3e9c5f0b840c683e692130b541be83e0831306244844e0d8aca3832713c02508412a7e1938a9e9c470e5c4534a9f81c22a7a706c75d145137d63ae8bff195937a60b883d49bcb0b5464f4d1f82463902679c6050bfe072461c4b01810a1fc2483c2110c3a35cc483871116012a8e1cb8211129635cc483892506320c6c0b486c701b61f9c3f48aa30f8d1f2e197833101ae1f2a648c4090bb12f46204803a8ad318741cb8568968f0e5c1c888be8ad308444a58907124a0c6c50786c70ad2036c3f387e9091e2a8e3ef82e100212a7e2578e0c932f34cc01584c6808b011445e45dd8e6a392a07ec18917a102462f98715175d011645988ab01fa17740228e7501fa1d6c0488e2e91d326346714045915623a402248f78c7233cc4dc48e981fa177673a82230eb20d4c0738a7f1c1226a46f2800c808b011439a87370e3e1c9407e8353116a23dc0738c910692109410485dc81230d4c04880bb168d011627789e30089112e026844a89ef013445a844b8826191422541bd81862a8a022ce7501fa0d4c27b80e711d2013408881bd0412011464884250bbb2a7c45b41bd9b3a06f41a144f781fa23a402680450b9a0d4c7288b47015a030c2a98df51c4637a40b78113098a276c20a840d00ee1cc4254800d043e350c57784591aee025c15e82c503ba265c333860b0cd22ea46fa40ad9c6e22c2022c0fd008a23a40568431116a075602683530c8a13dc226844b082e003462580df022202644d040ad86a6024445a8353009a039c08885dd037a025c0568d1f131a07522eec353009a039c088834706861cc4625821f09ba290468f40ad8c8a0d4c02680e702220c7c53789a1012e026468f825d089e032c2ee80ad0e6523a607e8353085e3244474404581fa389c02288b4968f0d4c073809113522d1a022c353009a394432284f7001a393c060843102de0112728c0df0176043a727ce0f0121389e07e8353085e324471384ef11fd389e07e8e4f0f7e389a727c353085e3244727864306a60c7c6a189eb00ee0bd402381a7139e097408881fb01be0032713c77f0efa15045ce4db98b8a39526d7c2e3171932460738c9098530e0461440fd81fa22ca6bfc25f03b5359e43a80c3115d329e061887498c3171c45b4ab189f222ba07ec0fd09de2ac25cbcdaf11292ac645b88b10eb2039c27c88af12ce10ac3c8c50111590f4e08f8e5081fb03f445940918eb6039c6488091021e398421740fd91561e441e980fd156203145cb8e4e97370dd44544b978eb6039c2538c4b194e0d1a558c3d301fa17bc73a8db90e4a02423c8c3d301fa17bc73a831f0eb6039c2538d9d172e13741128d670f21075618f875b01ce129c6ce800d03aa39c22c1c5b31afd10fe209864108890f4e5cd8ab101fa393c073875b192217bc217842501ce1d6c71380c1017600346258347069222a443f82c1041207540e48bb911c618741e988950bea066c2d9811112fa22d421f8582973717bc07e88f7063e1d6c0738c91172e36741a3842f0016002411283c500ee37ac6304ab181fa39dc2f788a91736389c55888b09cef0c7c04888f69563039c5588091021e39860218c4a81231d6c073810f021a02444d040fd81fa22aa6dcc0e71b7135063208d4081fb13e407e8e61115e22a406183911c8f391c43a4e6181fa13e42f788af11520e445cd88b10eb6039c2538db909ba1cdc2af8e609b731d6c4b384a7085e137426284c70a2210fc2c48173021503f627c88af1b7203f406180c5017a21d40068e771c5a22ea73bce771ce938861be877f0f06388444a4e778e6e0c7c3ad84a70e6613740ec87918f220dc26dccdb901ce39d26dcc87f0c3a13e4457831f1b7222ec73a85ef0eb6259c2538425085e13742af8ac107120d3410485f50b66356c45a4db989f222bc18f85ef1b7239d627788b09ce70df45454db98e6e1d6c6dc8967094e1ccc21784dd098a131c288854f082a00342e484589ce31cdc3994d5b8e72356a71fc31f1c7d35363ad8731063e1374454855f17752a7e2d9860f0be9160e2f685e91b5a160c54f4cfd8e6a17a2558c0e70eb610bc53b8ab109b61cc403a807103363534085834d19fa0142737c8530d9539b60f889e504a539ae38a8b3c837b05c40de83d29cd30dd443a4e658082399417681f71ccf087c12944ed87c60f8404182cb0fe1011620b84ed008a0bd468f4e65808203047318109033601da731c047034e04226fec19b1bf9398656088ba9cbf386c1f04e5d93ba01da4e5c9cb06851e1e38a87870be52eee3b48bba9cb716441f14e598d3e2cbc1504b97863e36745cb83469caf0c7c1b583450576359a72ac26d0ccd394e1f083e305c21fc2728c19b029938ce6088e329c9301f43f84e3f9c9238fa727c8b1173622a2711c5530e6e388a57fc12115fe01da726c69b0c821792725c6a917f539261a681d106d5391e53188a89c7b38f4722c8951c870df443a4e418a82054271fc34d06d60aec1174e3d87c20f8c16a819110e52b1e1a982230eb20df41ba889511522b1c18f81bf9b3a06fc06f8b43001938ee1a982230eb20c7c6ce8d3d01be0bd46798e399c6a22e271bc4e9115d38d631088b49c6738c41f483e305c22e7a718c185031a1f3a632c39b18c9)) (q (ReplayFast.packedGroup 6 0x22a41c4886514e729bc188c4e91161049e37986f708c21222030c39111520e242d584fb07b20c7c432887f1b7e18bc6938079031a39cc44a8b1913f62cac1b6831100ee038c0928127001a11642a486ad00c21e0c150871f14e5349e1c4886507320e5c5cf87ff0fa613a418f887f0c5e22c4073875b1c7e0d342f7820917ee004427e803a9a4b0b9c64ec18d07d116ae2d588ba96cf1e3c20287170ece0cc426985708b5716ac45c492f8eba1e2c27d858d125e0f841548b66925f2b44291852d0eba2b043c583e107c615bc1548849125d064e0c98d248b5713fc2d588651a4e38543ae8c9d0f15349e27d8c290eba2cf43c58d270d7221d444a88b7035600bc7078e1f0a3e14ec2a5876d08b219a46dc4c9d9d3a1dba2d5c5ab07120e441cb8399073630a427d8d27114e327470a8daf863e219443a88950356361452a8b191c1e36ba64ecad10a4622a43ae8bff196a0c7c27d858d193a0fa43f8807910ca2bbc72ac759116d388636085f30f1e1bdc1078161160132763ae84fb0b1a1b0430a83e912a22c0437b4b8b850e09022d5c5ab11752cee59d86790cf6388259dc715127a1be42ea845d1c4116ae2d588b895c72b8c3c645ab89fe21fc3ae85ab0f0a0f643dd84fb05c62cec2e6862f12a2349c74d878b0f1a0f841f386b90abe0ddc0c18b8b0cd2219445b88a9112a21d42df8c9d1c1e387c29d854b1caa116274dcd270eba25442e6838907220e5c43288a9112a21d44538c9d163206ac18f8e0f1b0a36be7548e1e96770b8c3ae85ab0f0a0f643dd84fb167625445ff88b510ca21d433b8ba7035636bc5948b8b944e1be428f8b8a9b5f0e641cb82e30cee289c5ea86f90a4620d44018217047e020474d45ab89fe16aa30cc3771b5d16ae45d878507b21eec45c875d0b5618644408aa3872e2cf230ccaa3114d16ae43f86c10eba13ec30c82e31a4e2ee459e8baf12a21bdc1c4855f08fa2194454889510ea0c7c58c81ab1b0a16ac754c54b08b13a9e29686830ed93a963ad8a529d4717545f985b70e223a1e41987fd0429061e0c38e869d4300ec3ea84889c87152435687809b37366c72188950efa1dfc6d086991c9714e422c4d978702318c43a802f0356383c70f853b0a96392c22c800d04da01746cb814d023e2cba74fc1610fe12fde5fc8bf69d3b1bb41f04e1f805e055c0a8805d1c3d3a6e1718ba7196d3a6642585709c9714ec2a58e4a95c730441f181611ca504760218ae281d303a408e80b099cf339c25b4e978862262274ac647009a096412e82b505ea253c07281109d27011c0894e9185ba31ea036c06d03313a3e4a7810d0226038c6f54e8d8cd22b121f2c37d031a0f92745c7270ccd0f9616d83e49313191c4c44d2786fe349a4a8c38112a13a260f28cee90f319fc43c4a858eb22a1227dc4fb11653a1e0c987da9cb7009420f44fb8f0a0f6427d4e5983fa3962723c69f0e19377e15f89468aab15546ef4e218ed21d943b383871033206441a44fb89f6003c4324e0d855a17ca6efc6a70f051f563ea883c9093332c4244d939046102a238cbeb08e22e8a64cc69904da0a62644c5411b252e362e085e4953f15544a1c6ad0f0523163b385630f191f0e63387c31979003e00788bc8caf319c6658849197915a60628982801f003c45944058d8232621eac1f1043a095a0f6c2dd171906f62e08dde801f003c45540458e6e12a4644400f837a01147068045156206f42b488bb114e396c45d83971c5a21d4061875d094e08dc1bf8c631c3a2a7c017800d001e01040fb805d144600b445a83ff082a22b43138a290ac6391c3c5871b06320c6c202865703da17520dec0450ad22ac41ea88a7072e06f44a18874837b06f455843d58e6e06f443a8b9b06fa2254710853d0a9e116434c826d0efa1efc17e829d053207c40fb800d00ca216c1ea8956837b1cdc0de855313b212a43df878319ae360230bc8c7118a185c4604c5598aa3252742cc2911753a0e311867b16df120c5b74e4f824615045da4a8d8c1e2a325a4c2db05962d2406d4de98ed603b46f4800c880b22b445a86270809361e1768d868ad315a44594aa3872e393a483c3970c3a241c5514ce3817a338a636cc6d0f1915a62b488aa9ca30dac72883709d03116446d889c8b8f171c1928e709cff064471ec38107c5383645388bb1c1a22c22b4ce7510fe38f402285689c8f0cc46368ac08ad315a445349f1936a10ac4f8456981ea15a41cb88bb116e2b042af8b050f2138f671e887e87ab01cc1ea4e3d808a2ac407a88a7072e15a473c89ef03220f9c17183e30e6e22dc72388b91c7a388429e854f1cfb35bc22c4b91916e2e444564e7b8a7a374a73cc9ef10e915a61cb89070ad1396e3ae839715a2396c5144e77882e17b2048c6c1012132b66568bbd0f1512963c7878d0ece32b2250c4a1094a036a730c043005939460bb812c9c9f2cf438b894a9c9b039426d4941864e25026f4c0bb064e048462f837104da099c6f4814d02a2018c14a48a18d222282725c3270242357422c4c8f842218742fb87e3084a323a5a7c211169d0a9615282a918a7314c1974acf8e562b3a648c1e71921101638b871b06320c6c599878b0bb2194c2024acf862a1cc456783309c83004401d4b0588562c144f8c0cd13e10abe157832e97231cd45c849f18eae0cb419882090e2e) (ReplayFast.packedGroup 6 0x1c5437685d703821fe209dc16902760cc433c84070e3617520b6c4fb0dd616ac1be82c905c612941e183df05a6123c2978137114e21fc09d8a0f0f1e05b419786b90d82036410488b709fa06fc45844a590fe133c44a448f8dd616ac171854109d20b4c3fe88a710fe22c409d8a0f0f1e0cbc35c86c1041213f445b81bf8c0e22b209dc56d02d20cc4196871706321e2c59e86bd1d0d04e6346837d01da13ec2c686eb00c216ac1f381390276061425b854109d206fc3628820837f13a441086c1091e21fc44a88b7037e22d2247c4e90ffa229c3ed87d1094a212c41e848e896f0614375806101da16ac27d858d0f0a08dc31784e910421b043628e310fa61ffc45884b7116a13f45c848218f1e1e2c37986f70eca1d9c23085cf92e215c225bc7d1107a212c3ed862f09d21ff441084a5091f1ff42b884a30ece13f425b848908121be424785ce904318bc3fe8bbd195a2cf425184fd17ee2f4425b47fd880e19e4673468d81da1bac03083e107c606141e1454190fe0f6e346889487871bac2d582dd05a60b9c27d8dbd114e2254346858d0fa2212c0e888b7037e22d41e1878d0f1e129438a86ed17590f0e2af858d0fa2212c0e888b7078615ac4588b05129d0f0e3e8884b09d215c20e8c6c116ce2cf20dfc63907b503b61e1886501da0d4c0df84fb0b1a1bac03085ab03a222a443a8e1b0ed2153434683a30f1a1e2c6d586b90d7a1d64111854105ce1bb43fe80e71a9a0d223fec965116a22c46f08b0d0b622eb22a0c54107cd1a3630586150c4227022a0c76906a61bac1d1878b1b562f0c35c875904462c0437c86690f061c843928a531bc107461e181bf09f61634375806107c20b4c0e888a8878713ec37585ab00c221940df80ed06a62fc41e283c30a820b741f38077008e1a343058615116e088c4dc8e3b04b51a3643280ed0dd616ac27d8061037e060c2a0831f06a61a3445b875904460d2407383108d1b21d42a682dd1425150644a8875005e28142a68e0f157d074664787690f1903b607686eb00c236f41f083e710fe22a470d88e30c5e1bac2d584fb037e21d42a680ed11521da46de832b0ed6163403081d107461e2c5e186bd1602392437c824117f22fdc3fe8821063a22d434688db0a82116c22c431d83ce174418e87c681db06fc43286eb0b5613ec18f80ed0c5e1854310862d1bb621c4446888b110e0f141e181ab0a9a1d6439a85bf00ee236c2aa87330926116428b85a6837f35dc37581bf00c21bac45487690f1a36ac2af822309fa22b42748b73116135de37581bf1736018452a4c8f87c60f840418e9e8f970b2c3e5428f88a60a3a5f6c74d191d1d163ac87449347189c4d147878eb21e1a309c74d0c2527163aa89c4953b18fc54e45dd83ea1772532c75b17d9150639a854090931ce453247cb86fe212232bc37f0cad1d3e3a787ca851f01c41474b058e922c12645c3211aed1d161a78e0681231d1404844058e8a10125a7c4a719151e1e31c8de68e1f1c3c3c346138c262d3a6d7c7351c210d2e3ac834a96e71d5c5b94b518e8a2d42074c32301d12a5e3a58a9697db0d4470044b98e4612e24b5c73712d52e061908b80977f18d46dd45418a822efa532c5c314c906f639a81bc93bf1d544ef4b538eb237c259dc4751c4d2b1e15d8b5294271b0437b8bed0f1d03b60df85ab00c213ec43280ed14a907467358e2081db1dac0e8889510ea15340d580ed0bbf383c70f41d18b1a21d42a6887f10ea0b741f38183063e1e1456388b50e6a3aa43c18d1f024619a45098e0f06e21bcc2e181d10d8222dc3ac8c0d0bbe182431b84ad08592b1e16e876b16763a445e186c51d3529566de83e0837f06fc52a8db910ca185456388b694ab06fc30580610b5636e430a862107c20b7444a89c1916a22dc1edc5bf138106fe030886507b606fc56388b70d8210143c784250abe2c7c18841bf8b56018443283db09f60f841f182dd05ce0b4c0c1818506a622544fd81bf01663a3c4a7c4fd1159133e45a8bcd03f2152429c8c9908b106fe4fd835302660c7c2c681bf0a9214e42748459116209b45af8371015239420dfca5506a60c7c5e688b5129e1e0c38f84cf044606fa267c7df108e22dc6d586c1194a1d9c3c784cf0ae1253e33486ad0d3211642838cad0a5e101c67343db863e16ac27d83db1b5e27ec6df887f07ce38bc4a7818509d222c4073875b1c2e152429c84590d3209b458c8371078a292403b810b0126022414e4e17979a22d470b87830e4613742af878d094a1c5433c8bac9c2f19a435686990df2116423e85750b4d36be1be889487b736fc1f04061872e229c71483db00c216ac1c48bf1863e13ec4328353150a21d445b854d0d8218546d78d851d223aa445a43db872222a403083890b5613ec18f8ddb07b63a724f5ce81113a155639a855487b70e2418f836b0ed6219443a887f0a9a06ac6c28c5f13d63aa445a83db00f201dc13782731c1e00345cfce1708b10f6e1ed839b07320e5c1c88b9f0fbe1ffc40b8bf1070d3aa639a8b9d0f052fc6744867b17aa07945f84ddb8c5e1884438888b0a9a0db439a855511b6376a74ec06107360e642d584fb0b1a36fc43a887f07d215343178e9b90ea1fc458080790df22814334889517cb1e0c33d8be49b7318bc43f4061872e01844534d278c5e08fa030c39100c2)))) (q (q (q (ReplayFast.packedGroup 6 0x18a4036876b000a229c102806f08121e2c3c787170e2a1d9c3b48331065e3244105838702d2205440887c90fba035c2b844098e7a003c09c886500da00142c688a700de1024102876b091e1c5c3b28769065e083436487e110a5123e39e878d0abe1ae4007858d000a219403688a700de04e427e848f117101be314873d03ca0b5411d83e7048208340b68e48800b003c432806d0e7a18a42c68e2f114e1024002878b0f1e1c5c38a876706620cbc6488169041a1f7c423874f0ae10016037873d0c5238bc09c87170e2a1d94198832f1922083410586c910b2215c3e880d5000901be35c873d09fa242409c878d0abe123c274806e891f1ec445684910b5a16940c1853907ce0b2427d406f922223bc582890080db1cf42d5806f114e22ec2c6873d040a10246f284fd115a1d743c58ac11d4e365c2af858d10e6227c0d58b0510aa226c29d854b00da194422c406d827215ac2b787cd182e20b43f9806d07cd102639e8906840b1cf460883e302da394a037c73d0b5608dc09c8909185223244518907122601bc1ba88d51b3e13f4478863b09d2240c3ab8b0513e210ac2ba857d0e5a36a46798459103a2cbc23a82a080df1cf461488c9120e244c717813918220f8c27e818511e201bc42b82050abe1e343c787650d91081658284e91205070645a8865091e00ec0078a13038221fc1a984fd115a1244323804d096e26f42e88c590c2200ac10241c18f6218a40e088750a9a10245c288ad112a100c0f285db0cd2292a0e0c2370f6204e40998909112a1a8c4a786b71736390c3c0831f03820f1429c8b2f08b209b464c8cf91ca11ade24887b107c20f8c164818313aa16b429c855f0f1e1ae427dc8a10e1112b6323870a8823335435b8c31085612b46d48b53001a104422c44a58552323a175c78b07c20f8c154808317860666175880d0331123e74288650e7a16ac01d800f0b1a22ec27d875d0e7a04e4571892e807722bc1cb88a7072222a445a831f001e0e2443588650272123c01d85d888131ec44eb403b88660c7c1c481391172129443f862b03820df401d41c18f622c3201dce330fa615b40e081e505aa102401d8240891f0c7c09c8389001e123c2ecc8b910ea1ec42a68a4b1b0a36445bf448f863e04e41c4800f0bb20df41b588b9112a09b43d88e431c96123a2ecc00f14261ec41c488ed115a100c2ec887f03822c3644a848f1c862c6472545d9871229bc2dbc4e7116107062b68e330fa60702247cb85112907061cb81e505aa07042ec823b0b6e123a509c139117121ae4578865001e284c28f88bb0e7a16ac56884fb9b2e3872007c73d0f0a0f6400784fb10d52afe4d988ba9427284c45a4a539c3a09fc70a88bb0702177a509c8af14260e4443288a911761d744a885df912a21d40d5802f0bbd23b618f88ec9427345c45d48ed8c1e18a431388ed19be221a4b8c60d12e1283e296868a940b281c19849eb89822706206845892e31b04748488f85ba223a2e3c5c712e123be472813911dd26e618b8a98935b14f422c49719ce2238e193800c9133285456884650a12378a425c5211095223650a8ad119961194418484b8d1219d441a483d8d3a178a410c653100716e42f848018412342a3fcc7f909891ffe3b48c6d14111ff659d84c28ff336cc6a447c58d0632da3acc48d0d4a2fd2346c647137919e62e08d888cab2cec2108473053515a62098645135a15a462446118c8e0bd44e745d1834633822e5c0c51b95150620e85408adb0b8464e4541818a130a297c5bf0c6a2a042f18b53099f00ac00644b7809a26241a989b91d2a10c2252c353009a29bc5428e96891f0e643e243db8d46292a1e1c4a91ba6130c062800d109211621d2c6a11b0108560628dec83b301340208d3283a3119432a41c18c3a16cc64881e505aa39cc3088241031a00ea0dfc80310b104ee3ac8223069904e627f806081db19940ec85ca816b1cf42d540618e7a0182046cdeb088d018604686eb00c216ac07681bf07b61bac030808d0b5604ec27d858d016a21d409c81bf0a9a22a43b484b314120e8c3c6878b1b56082406683a50abe1ae40e882e707ce0f0c33487830e421c7c39184dd1bc106fe09d887e81db09fc16e8e5e811b21943c284fb0dd616ac076813b07b208540d5854d0382182c30a86210c5a129424781bf113e227444c808d13d512962a681ab04fe21fc45b88b5115a3aa4046c555009a347c6448e0f018207cc10e8067011a095a247c1bf10f9070637585ab00c213ec2c680b5027208542a6848f0dd613ec05a87850b5603b443281ab07b20702247c2dd07ce0f7c1e186c50de50f7e3348be4842b02d443a41d180de1f443ef880110961fa40e88215000613a406d43c382da0c7658086f8827702d427d858d0dd601842d582e3027604e431780b707ce05b45808e490df209045fc88750a9a19a445483170ed2282418e8bcb11690c762e8831d0e3a1f9c250413b85c602d407684fb0b1a1bac03085ab0f0a0f6409c862f016e0f841f3818302da04ec43281c190ea22542a681bf9bd2030470f416d82ba2f0c38b833082772c047248b8b0df102d605a8b9b0d1904e607688a6816f1b141068c52816b1a3407686eb00c202d41f3818d027102d61be86eb0b5613ec16482d305c60f0c2a084a502da02d405b88a70276283c3c6878f065e) (ReplayFast.packedGroup 6 0xff418589a696530d544ea4687892a01cc323870b1a0e1a1a586c0411a391f4e10d87d292b71cdc4ad4b05870226ea580c7a50ef52b8e3208a00957b1d84290876c954b19fc5b840b7874e02da4bbc76912ed2a7e1bc8c32953719a45134a938a620dec5684a8980e2024c6aa4a738a6211ea536c7530f391d6603c84888a1b0ff41fb83bb15bd074625484bb0eb1056e3348ba8826b18a452640a38ec60ddc1c583170e860cc41b0815b07c61dbc3b880a30a1a04d40e8416982d20cc23b3c94d08b1165633f8cb30ede1dd437c87610b2a1d9a3acc7390e5a1d62425c77110961dba156c3e1047609040af82ad1c91293634281e51499294e3d9877c8c4719dc31185d4949715442068cc481170c9c090808a942736b442e4a0f8b7e29b2474c04d06a61d6c07389a911d2043a4fac6451ced11d628c8a888847009423a842293e318f46978a848fbf0b4417287de93cf12bc07084de93af14ac41d49d587fa0fd40d989a6937b06cc1fe40db86660cbc0b380da937737fc5b689b1072a22724d8ccb318a22db44b98cb51939262638f8aa4928b03e40538c5a925f15a43228a3919e1244e45d837b10e91d063a088b0840308040e48de092230b9411f490787421ffa428c76910a123be3ce88ed857a199a46ac2e505a225ca41dc67f07061dd23afc75f0ce21db2411c8231075228e24a870a91330e441bb88218eba1cf4560878b07c2285437688988d17105400644658ede1dc423288210d15228618b832f06be08246bf489f8e4a0ecc6b146c38de61be43618b0090071aec401489d98a20f841f181851969226e13689fd0539223e0c889b0910718846d2487d84ea0daa43cc7511b8921ce05480ab1ab913b616c84ec90e3086c736486b8c86391a3e2c75d070215b462887c50edd21666b0810e90ab08846fb48478716301237ac2d5111d0a8e6748ccb11390a063b1876f06be056c1f082a3050224b2302c1c9039a0d1223fc741084e186c2fa43dd88fe12146564195914e20f470e88950c0a0f740ca88b28d97363436543dd8f5615ec3a98847030622e433f87750a3e169c23e891907120f7437a4847952622e2302c6050a0622ca302c6051175022e04589e68c0b3024302883d89ea22c2408c4f51201203618b838b15310b2e1c982cb193d18163028e1d112a20340c1818b169a147c2a388790ee920364fa83e28c0b15ec3a98c47182a354c3028b69085d06561bf819507d20b6c3ec89448fe71df43bf853d16f91fc625484588fc31a5c5c647dd9ba620f236ac2230da91f4e0f982548ecf117c41847599b5a17aa045c15501160542371cca30bad00fe01f81f700591b2628b858a8d6f01dc4fb8d128d1b113c50b84468d0f125453446118eaa01dc1e786e10f390f465ce8be90d22242a0b8c17107a1112602584488c0b1eac59845b9986a1c542d985b90ee2283c3b7460393761a9c66d45df8c2a17ca2ecc605116d17463108e908b572a7c22c44fb8cc60afc37144ed8c4a12de0f2823a8837184c45a44118a5a0f96344877487b71a0c3ba43878a5a2f7a175c8751c3e2252102c9a311e1070630188b680df21fc70e86430d3e07e417e82a1162a01b623a8e5a8077320c2f2400f827222e4002803b0e6a01b4007403b917630a401d8387038221940078ad10a3e177c714403b838201bc39e85ab10ca0014007858d10e221f40d58ad10076147c1c48391072e220c440802f063e2c646c284590eb211d420d800d0176055a0e0cc29001e16340e0800f10ca01bc102887f05aa16341c4839707360e6471484e91162229c5458e49063e039c3ad88ad069a18cc54d4205801e1cf42d5820505d50e1e3ae873d001e163457142eb8e7a2b4428f8ac107c6157c0c18854840b30a4714820515e221942ef800e840b003c2c681c1072222a42748397114e0e24432800f000a1cf42d5864100de22c4208875b01ce38fa037c8bb040a01bc11b800f0b1a00ee3ae8139185200ea102c8bb00de003c2c681c18eba1cf461483e107c60b6c1658bc30fe106660208c4a80df0e44454839710ca229c1c48a7280db1a6c3d8877c80771cf41754005915e22d40e08139001e1e141c3806f000a00ec45c87b110ea0f6c44a403b87b209fc45c87b110ea386c6cd854d14961c943918d910d42176422c81231aca35b2002c06f00da00ec0e08005001e1634102873d02720f841f18083033205b438b8abd0fe10816037806d0076003c2c6873d07c605b4276406f870e00ec0e080050272003c037837d117221fc44a84fd115a1244346406f80da00ec0e0800502720814509838700760704002800f00de13f4456864707c9129645b842b11610f9624887b107c901be3d884fd110e1244037860b07cb0f841f182c90306275429c8aea80df1cf41f083e307ca0b2c0c181850b5a01bc5944387807607040028865001e3a141c388ba891f09fc70e4387870e1cf42d5848f0c1e0dfc252448f870e0dfc39e85ab091e129670a8875112a294c45b853b0a9639f2247c73d06fe16cc27e887f115a191c026898918b210941ff85f5130e08240ee825708130bf444a4387917616341c3419981061e2c5e182a903310e1e3ae873d15821e2c25283e0854b0e0445d42058e7a0f841f1818d030a0a94496406f8e2a2ef420386870ba901b60e088a6800b219439e800f0b1a)) (q (ReplayFast.packedGroup 6 0x1c326cdc045098a16242a24d978af61e6a6b0c5450efd340603b8a1d0dae1c2a66ac1b70b5d0a061bb8280913b0e0444e484d8cee21323ffc7490ffd065611b819482db057c0b640b78e9202da3eec4530fb927c61aa89f0924f0d54493438f86a234021bac375071d25261bf8948986f0d546b04b7383663352428c74910a125de3a4897696170d445b9450d869e14322f7c7ad0bdd22ce29f8c368f73190c585458d8b1a1ee23dec58d0f79156e2c6855a8ab316342ac45578b1a155a3dfc58d0f7d1f062c687c08937163424d449f8b1a127a24cc58d093116262c685888b0f16342c345ad8b5a22ca2d3c5a7116516a62d488b28b4b169445945af8b5e22ca0dac1b5116506e60dc88b2833f067c45941a3834622ca0d2c1a5116515d62ba88b28a7714ec45945398a7222ca29bc537116506de0db88b28b43168445945a38b4622ca24bc4971165167e2cf88b28927124c4594491892222ca2cec59d116516662cc88b28afb15f4459457f8afe22ca2bcc579116515de2bb88b28af715ec459459b8b3622ca246c48d1165150e2a188b28a97152c45945498a9222ca245c48b11651eae3d588b28a8f151c45941ab835622ca0d7c1af116515362a688b28f6f1edc45945458a8a22ca3d8c7b111651e9e3d388b28f5f1ebc45941b1836222ca6c9c07500e2213a519c6cf146531361718c4c9b1b1a545004d898e6a1a9c5d24d858f660c1c5944d81860e0fe26bfc757085617626bbc6410c3e280269ccad10a4214a463287ca91430e844504437886e261a30fc413130510de30f84371711330e38f8cc28fc321cc63887e094d70ddc69c49fd93fa0a5a146c28d13f927c6701821f14d6267a493c9f1124d35be3ab842b01dd34163238d0494eb0c8c53a4d6584da1a5c14f4d459caa3512019c033047e00d43e7482388ba102c41184889ac71ae4304484d8c421dbc38a85d50bae1dd45b6884d002e14c46c94a5d8c8a29726b0c1b31d252b9631d842c952718fc57241638eba0c5c1bc83a11526282450a8c350822058a6aac1b3103d354e31f804d0e891b561a986d518b60134216456988261ce42b4844b03e607ec218800d094e02f42634d159a2a01da55dc355157535362df87329a0334046a5c1a11439279e21589e69a931a6c5404d4797ce1e6a4f5c737127627aa69dc5c50d9e199a699c63d0f660c1c34886cf0e0934be023811095671ecc5594d1d98c2395419087329a2723a42178c4e9a0f1d5469d438f871e06141f14d03934e0db2680ccf307ea0ee470149f193e2011c5704cf386a20fdc1fe830b15c133c639a8d4687df0d541f78adf19cf038c1a14cdf86a62a1266dc0d314112a9623e8aa493ab2d4c4ea81a1152933561828ada99a7002c134802f1ca10c4e13f8312999b129c3ab8732998b14c43ba4cb58a561dd2494c1e513450a3e62580e706a233fa0e0c21d03810516235847700ba047c0a28a9516460a84494826706d20a3c03b48b785b21bca224c647092a11222f7c6d9077e1e820e7c5ef039d1a1e2f7868681db17bc07644fb8bde13ea42ac855116d080610088b6941f283c45b49f193e222da43cc879116d184630888b68dab1b5445b46038c0622da2e3c5c7116d28c651888b6827704ec45b452f8a5e22da542ca85116d328e6a588b687ab0f5445b447188e222da64ec5ef1cad23de47b88b6992317bc71f4c8f99e622da646cdaf116d322666688b69907340445b4c6f991a22da1a5c34b116d25964b288b69487290c45b4b6596ca22da636cd2f116d202e40588b698b737e445b4c599c1222da4e1c9c3116d2a7654e88b68e8b1d1445b47878f0e22da624cde1116d20de2f7883697032e0445b4c479b6a22da55bcab7116d2efe5df88b6809f013c45b4991932222da619cd6f116d078e0f188b6986317bc6d54c299b9e22da572cae5116d181e30388b6981f31bc45b4c0d9a0622da5a5cb4b116d26de4db88b6980b336c45b4a5194a222da5fcccd5116d2fde66988b695032a0445b4ba3974622da55ccab9116d207e40f88b697eb30c445b4ba5974a22da271c4e3116d2fc660788b697d3303445b4a3d947a22da5a2cb45116d179e2f388b6945728ac45b4a3b947622da527ca4f116d26d64da88b6845708ac45b4221844222da2fec5fd116d087610e88b6845308a445b442b885622da36bc6d7116d1b8637088b68db71b6c45b46cf8d9e22da36ec6dd116d088e11188b68ea31d4445b47578eae22da31ec63d116d18e631c88b68c7f18fc45b464b8bde192a31bc637116d18ee31d88b691fb17bc47e42338bde08ca117c5ef045d08d62f782348c13182445b46018c0222da2ffc5ff116d246e2f7891a8bf317e445b46e78bde1b9a2e2c5c5116d16fe2df88b6886317bc21846e98bde1ba2118c5ef046119262f78648885f17bc2174927924e22da31ac635116d19362f7864c97cb1a3c3814bdf860e190c3864bd187f20fdc17c835888df11bc24e4bad902e0e125c8c14506dd2e3655e8974801f13fc0074b8b815211d25c2c37b12692df61aa89d507ee0c144d341bf837e1b32156c2ad07d12a7e3b18a9e96e701340738add133e380a523cb1713f6380a0e7c4571ca21cbc33381cf0dce0dbc03a8a4696e307f42f54b6987620c7c1b54b67809a0d5412e4b5387fa0fdc17f89a6969b1cdc3c14b3187ee) (ReplayFast.packedGroup 6 0x2b8424f800d08d626245334199849e2c2c218844706a633940db849315c206642d0898913e127e61a983bd0eaa27c6533800c924f19141ff8926933f1da461e4927849e03ec0ee89d29223162c2d348f7886200ac01388af0b960d2461b844708d6127a44bc897115d23ce23c85ae912f093c2178c4f0e8b22b41a5c4f111610d260db81128683037c05e810986a6267c7018108867f03ec1a98245008e2b841a142479172190c45a41d5809a044207dc0fb0a1a39dc4f8419986a60fec6708ade81f706641a5821f1c060cfc07d81d5048e241219fc35301ce34bc576424786a627141de830507e5075607d834b043e380c0cc835309e20cfc1a989f911e6044207dc74509e20d2c10f824707de037c10d800d018a0d2c10f83ef048e03ec1a980e315be097430580770682037c1278745099a10c43c2821b041213a4472800d03aa34140148348848f0d2c10f8e0306a604441238747808e2b841f94349888e0d2424947458696087c701819906a61d14088804715da22c23a2c34b043e380c1a9833f81c60cfc56f83f287df380c1a98c37145e04321a5c35307de094c0238ae113e20fca1a4c3d90b1a2f3c1a489011a1623fa1a4c565012222e219dc5110b0d06661a981990692094c4f8833b07e50d260cc8adf0342338219ec0291895093e1a982230696093c1298041008e312c40f424f86960d4c19e8047049e31b440f433d91ee07741118e5506a60cf466f8ea507120ef41a481f118c2080435c87470e8a182c47b8911124e22d445e84e58f1629643b488968693088c1a9833d1caa0d2406f84e5036600340138112867b0c8419184e503660d4c758833d10360422758c4e503660d2c6a9c35307e513961a58353103e2b84392873106460c8462c84cf09ca0fca493c34b124e22e2272c0e71aa606dc07c84c709c9353e26184691a9e108403880950e72044c085895313da0d440794e43894e1d4c72148e9836a068c03b444b809a23a4225843111ed3ab63a98e210f36026475685a89ac31cdc6b04eaf8f361e7c756c3cf13ee0b140b84eab836a124c2d6415b82b61dea74fc9f71c412bfe05d8c5f13ee0f241e581a715fd3a76630821d1afd3a6e67184c69d2f157c2d44e95892216ba749c7370efd36063db8d809d1f15144a94e8b986e269a743c39710413a1624887029cfb0d5473e4e81898a276c38f86089cfb0c1c1f94e7785e6380a737c51f153507062df863914720704006402182a200840a94a5d83f62972736c5bf0bc913de457886510fe13dc4564e6b8d361e0a620c7b7036e0fea170c2e1188110ee1a78bc70a1a10ec0d28adf07e9397e1a783071cbe1edc1fa4e5f8f6e10ea4bfc7b712fd24461a782231a890c66246841e838f1f2460981e10632071a01ac0351221396e24881ab0b5d2c962fe870691e701344794aed8eb62b845768b249caf304c2ea4c9787fe325a15ac2b50469113e3238491089d394e4198e6e81d3037c05d8e6301d201da728c7370a8a1dea725c23b04121802018c2e50062090247bc78701be23da63fc61b18fd39262ca8c9e9a8f157c23e85a496c706bc03b41df8a52148432b407d86fe0b5430e821107d23794165823f0022077c665839500fa1b2c3ed8b630fc5343e4d3836a984f15dc6a34b8797ce2ae431a8c2713852bae0d2857d0b591a1e1848686941b191c506493d856e0acc7458c4290af191c1838aea904b16a423585ac9027056456f440b95fa0b640f286210cf60dcc37c86f30482306c60f85db0906120400986cd0816209442b443585b20794310867b06e602dc37c8241127a176c2418481090e004c38a840b1026343a0f4c5b30e7e01e4310867b158a175437c81dd03d2208c21a8433170e19241048cf688772b840dc850c86e7188433d81e505b209042ed86f900fe004c21d882283db0dcc0f64a6985fa29a2723c37b18a1390e2bd84d89bbf377c14e4e3f8856193a71dc45308ae1aba719c7570856144a70bce1714f70e0453d4e318e7a2b02717cb2f0e1138a60d281b900ed36c633b876d0e2a36c2713c491089929ae24b85ac850306c41fc408394d60f8c04182809b3f191c6cf4e218ea615ec3cf4b5396a60fd40dc89a69c2f0e04708cce90f89382629c854908b12fe639a87b108e11a3e2df86cf0cf228943478667186607fc0e584ce9783039c5e0842b09b608ac5fc4e07944a1162700c0e706a206dc088828f00922b845384dff8a3216226fcc4911a031edc0dc81a51a01375e39c86791bad37de2548537123937c62098dc1144a379a222c4a70eae10ac26c863b08892f963678be49bdb06e418583f89a8f1d446a34de98abe36ae3ab84a71b552c0e581840a95b32b643be416195820f841f1850902c20b844b9459586fe0fa40af867f0de6165415889b09bcf150c6f1c53708b1378633f8a269bb7003c4574dcf891a16ba0ffc007001607fa6e5cca3044629fc2164dc58c5a221a6d4cae11ae933ce5e38da8908b04cc064438f871e33ca28bc5170e65146e28d8732900715cc4228843104e20cc21488029b7b124c0dc85ac97f315f403b8deb09261132222c4910aea10ac5fc89c1088936ee0db810c9b7328745754c55894e31526dac48d0a8616926d7c49713a1280631b85bf140136ae21584d8813316a404c85a4982b1d4c2bd8c149b5315243c04d9f8922))) (q (q (ReplayFast.packedGroup 6 0x184410f86d90572094c45c81dd03ee092a034c00f01ea018400288bd115e22d440d87ab0f4e22e445d86210cee01a403789c5063e04964548e15126901be33b80e9099a0d4c02382fb00d636942ea81dd0b66088c129406b808e0ffc20188ad09261a32034c00f00c203d400288bd103622d43d588b90c4222bc3d388bb0cee225470e82a305ba2a7c3b78c3508221be4454871510660c7c2ea8839138a100c3ac4061801e22d440d80e9099a0d4c03080c5017a030c006806900de038c07c8871112a3914092812f0b66183c0a781e900d6299c3aa88bd136622ec2a285af13121ec41ff88b90cf61752035c1e9116a183c2d98431112a01ac18488b90c9219ec650844680d7027423c88f300d6169c22987950b1507a624983ee829f003c097812500d20d4c03080c5017a003403780e310e2225410d84b5116a206c12d82c9061207a445c412f80d20d4c03080c5017a003403780e310e2225410d800f116a03a42668e5518b6318462488b90d721742092c06f01c6018406280bd001a086c07484cd00ee049472a8c6117020b146244125903603a400788b500d20d4c03080c5017a003403780e310e222540618e45099a0c844e288bd00ee1f4c4d988bb0a8a1cdc30580f90436049457782b704a607744e983ff09821b243c186ff0b4e19a445c847d13fd049640d800f116a01a41a98061018a02f4006806f01c621c444a80c31c8a0c844e288bd00ee26cc45d854504361c9c4c483ff024a094c15981da824b07744c3406f80d2018406280bd001a086c19080c31036003c45a8353078a04444d08343190627140d189c70e4e22f443881db112a39140ee89b3117635843d8824e80d303a4026846a80c3206c1a98061008e01a403b80e303460432034c0610082013440d800f06a6087c0378069024a00342558a750e3e0762092c07513ca087c19081f104ca076c32a8c4480df010402683530356151c08684c301be2cec0068421029e09242298a5e80d32254030804100de22f400788b5103639140348abe80df087c1a9875519ba29d467d40698082013439b854509861084239878280c3206c00788b501d2133407d8353021e05bc08980df035606d403b821f00d200341908871138a225472288bd136622ec39b8545098613144ed83ff0e5201846a18c8b058a07744c38c4880d30d4c40d816f022606d403b81ab021e037c00788b5001201a426781f71986130c44a8e451a86147c2a288a911761d8c3b9406986a6206c0b78113036a01dc10f81ab001e22d407484cd0486096412988951c8a285c17a80971056018403485450b3a22ec27289b3117901a62e586491d010186398872915dd003e40d8353001e01040fd8061115e031451185410226107425484b90a86151c0da84590d2e01a2030c4e901d1003e2e6800f01be038c03088b9048e225a030c8a501d203d4030844b115d003e45285cd01d2133407a82370f0e10c4007806109e213da007c8a511ee03a426687870862173440d8353046e22e412380ff001a0c8c487800f0e7202f42558981021a131409281ab034614dc097400f915e003c485806e921f0134713490b8f6231ca47bc81b06a60f12452c81b06a622f4452821b001a0c8c06f83c5138922961a988bd0eaa03a453a800d114a1914235444b889611aa452c353064207cc67b89c4912f0d4c17a80ff161a003240dc4ef01d11f4e10f80e9099a0d4c505825904b6077417a89e5056e22e444a8cef1caa31243978cde8e8f1cc4642800c89cb1d541e787a284f7038c06f8353008e09ea257c1f71129107620e81fb00590d1e457800f11790cfe00288bc81d322c4257834703060e2419f80e907c512be1a388b101ce0d4c0888cff009a011c6258ea5043e088c03b817f085e2c7a1e2c047036a04421a3c8b10eb6039c1a98a710e620d1c62584dd19fe15f40da89ca868f22c40738c5906a60d0c1048a710e620d1c2d9873f0c1e17d42128a76868f1e44458835314e21c943978c4b14ba22d2074c0e9067f03ec45540e986a61d6c07389a9067e0d747348e1b01d23994006433f91520d4c3ad80e7135203d453789df1a8636741e280770446011c689833f0266391445e88af000a04e44e488b8867f21d47078e6285db11dc22c427b968621c4006424984360c841a98d4304de1c9c38f872903b607cc0ec40e986460d4c75284af043e03a2092c32313ba049403b80b1078a1ca41a34125824a3972121c2ed1ccd04260208d2a81ff0d4c190821b03e62cd43e982b305ea0bf40718d3d06861c7c1e2867904f503ee1a98109067e03ec12480ff0e8d066621388ac821303ec1a982430332039c3ad8a7f021226a440d4199862206621f7c4970c91093e67788b8849733bc44a424381f6087c121821b01be206c1f74243843e380c0cc81090486143410d8e0f07620ef41c4824f117a22a43b48b3d1172397c3d98913184222ea121c0fb043e380c1a9824307e506660cc88af049e344c125874488d713c445643418776339a125c24f1a2610c41a0899d1c060d4c5108ce1001a2b7c4e74199849e03ec1a9860b0496225c58586470c8a10c447b88af19ca249c223847d033227e4235800d01f6077412781f113e20e241d88a59121622e433d88a50e7e1b04272490b921e242c5c988d094b32b1448789ff121527c60d98d5288d7) (ReplayFast.packedGroup 6 0xdb200dc42b17ea2c644e0844709862cac00d8ca9019106be3608b51075505861e7875d0f0a1edc248844508422bac43a8a1d070622545a9816106b20ec41fc89fb1c5105862d98a690d0e19a403b876d0baa227c64b408b835e22f40b0808b1c29058645d81af117a1cf428184f5116213fc4578505115a0e6c43a85471b8222d43ae81611366225450a86690ce21a0c33b88b90ee2124417e864710621c1c2848c22879f183c525416189fe22bc28288ad09ea22c4281839b10ea151c6e088b5117606bc45e875d0e7a21fc50a86710d0630443b881610722022c454439b835e22f445d8505115a13fc45784f511620a940c583cf1b8222d41cd887f1c2238f21e7c2a5035e22f457888ba835f22ec27f88af09ea22c42538505115a140c3a9857b12aa12940d78875054a062c1e785370a86116443888b9109a2c1445a83e9114e2d6439c85c11b7e297462543cf915a06bc43a82a50af61d4c45d8dc1116a21341f188b907121eac3cf41af8e7e1d4c2bd8955084a22ec2a38dc1116a183c2d985f10d7206bc34588a91c2a1d8c0518a45114e22e41e787ab0f411a2e4fb87a2835f06bc24985a6811722ec28288ad09fe22bc27a88b10d1621fc5168dc1116a0e6c43a808b112a38744d94a4b888a188445c408b8a0a22b427f808b115d0e6e45d875d0e7a141445684f50a060a940c5884d11721244323876f07d20f8c33486710d060b241cd870718a21ae44198bc50f1128b645d875d09fe22bc281851f0a8e21d415287708d1722ec27f88af0a061a2c28f854715a20a9443a468b8a0a22b427f88af09ea22c46e088b51a2e385c44a8875011700bc6548e1f01161a2c2614a1b962a225250bcb711129282e5d08894809f372c111804e93ff152c22c48e3894e2adc4718ccc93f311f44b749f1876e1e724efcb9d1ca10c06180889493bb153c55949c78eba1db437887890a3e351a0f5c71f0f3e0f244fb88e914d5070e0e181ea8faf14ac64046c98d921bca02ac7d700a925ae1e4879d0d72184c3704921856e1e720bdc3f707fa2c1c0bd82b700ed0aee13c8277057618023f9c7370fe5241e253890692371a1446f47f1872e22f23b3c00f10c9158e2b18c8685630ac47064681833e2d8a18cc4910631126e27788d887bb37cc24d427b821a357c087420787ba1be2100c4350815018663082291caa2fc403040bf938e22b445789d9115e26a44558921115e09ec05f87370aa627b473a40bf840e229c3d980bf018e1cdc4ad86b30cbe1974330800d16d20c845e788a90ed208042538acc84030c843408e55045208040ed420788261d9c06385531b82236c3d988a70fe23aa410389dd11511fc672a8c4b0fe20a8a13dc8af0aa609ec6e08e7484f71ecc45c8895115e25ac3d98e7506561cdc2a989ef192a09ec1ff891b116a19ec53c4921915e248445549dd916222e45e7899f8d82267a4e9c669139722d44e4c93f10fd24861f78a4b0e6e368c49046819162348c45c466f8d8210a441488270cde27fc379808709021f441d48c928cdf19bc3408c5d190e20ba4ccc2d91331271e4e388ae852b33442aa8cf10529271e28089a8938b088412948a18ed222823b3c55311b61d9a4d4c3ef1155121624286f89083151c0d880c702a2055c6c1811f004a01dc4208d8a90fb0c9443e478f8b8a1df46d086b2883b39dc5be44058c5e1b0420e43318c2a1b043a18b3d0e2e10141988b770f1d26763ab84d91a7e1cb4304870f958e0daa20ec2110e1d0e9e1d3841c92eb088455d49598af638846de89d0925712ac25380f284f7129c6b7804504f5249e28c81790b0d243e3d985451bf23a5213dc75704f5242e50d8a9291ef1eac72d48f38cee188465d48a58b5e1e542d34897830a25ca438c7ab182920e630a8974855f0e4c157481b9246084c1c987108fa73904693478789fe0012035c54d00d51dce68f80c10fe91d665e387808e4f1b6c3d1470f8122157c5f646ff82f237fa36ac5c3064a1cca366c72518d51b262ea8bf30b661b32346c1b30616027232acbe70f4518463d589b6883b1bcc20e86f08bdf287457d44e78abe169a272c7430c3a256225cc48d08b111e650e83f8807318cc01c44498f6e0fdc22483f4889706dc70083f707fa0ef41dd8ae101363aac5c785ae8893069450e41e9844618fc0f444238f6e367a13dc4a704f510863db81b10a8e3a5220ec087125510461908dd087df2f1c6b043c58f5a17bc714896e841f1b1c10783991a421c3c3c743438c7e3a72184c39107c50ace2a987f885471cd46a6427b885626d44aa817d0b1108e611c86f284cb14f4516425986a22192125c3791a3109261f983f50b1a38a2121cdb31b9a131210dcb5510bd07de0ba851c83d30d3c1dd8ae115be2b0a0a7c5c50ccd04be28d851c80df191c487406b8f4e1dfa034c87917ce18ec030c42d0c11003e1a9881b001e01a403083c5008e0d4c038887113ca06d406f827b001a088c696805903d20272030c81b00d206d40238071001e03d40308005117a03a445784cd00d622e436a82f5092e10c404e84230892139c456406b912a03a4266881b001e22d403088af00d201ac07a8005117a1d54310867b099a175474885b10b661ae41118c4880d301a400780f500c2001445e8755116a206c1a989c5079e0c8c190879d0f3e00342bf804100ee)) (q (ReplayFast.packedGroup 6 0xe1e27e88ae868f1cfc54642498922092219ec00f114d03e662a89ed091a03e42d3432d814622a20fcc64503f22d9a194c5c50eae1a4432e86091c7e1802055c0ab06510c762488d01059614442d642fd97461cd45f58e7b08e10b2e2488cd485171edc680870d12de15e450e41f583ea2252121cd5b1a6a12a4176423598c200320efc74d198d073e0fc8894832b273c11a41878cfe1bca0aeca43150903de3168ad680fb03dc03e846a81df060c273407d91560dfc66580f7074e13340e7876b05960574568877501de22f433486850cfe1a243b088b5117220cc0ef87ab030e2e1c432843100fa01bc43f415d91560e9c1bf851f032a057422f852d0a661a242318467115e21d444688df1152090c16e86f911e60a2c30a88b503ba28ea121c8bd115603dc1d3837f117212443d582430b5e26dc340807d141a21fa0cac51f06fe30d428588af0ede19a4342867f116a25f44c2415d8a3e22ac165837f199603dc1d388330f9a20fc0ef818710ca05744b987cb031a25a443a88bd032a23dc45c415d830a05720efc37f07c60fa41ca87ca832b0dfc66587cd107e0e9c582815d89d214d207bc8ab11620b2c07b815d03be057428f837f05fa285445e87530af6065445c82dd067a392445786211b8222d20cac49103290bf61bf86850cfe22d445c8dc109220d1c2bd81958f5616920aec2cb06fe1dac568877501de22f433486850cfe1a243b0875312fa22e432b87ab092215ec3cf85ad012e1c3207bc8ab05960dfc07b8cc1073503de455837f01ee057445e88b10ea610bc3a1857b1c8622bc19e88b90f56136c3cf8ead019a0e2428f8a0482bb0dfc3a183970eba2854718896915a20f8c5e186890a121f2a07bc8ad02ba22d445888ab06fe0cac13f876b0eae3a1c45e80f710ca13fc0ca887f0c66379416a8949071216542bd865511710576455837f1162073c34286270ede1dd438a851f0baa0ffc2018c95115d03de07a88ab014622a41bf8e87117a22c4456815d07120e5417e80f711710bf6165837f0cfe0b743168b0507d22b5c18e40f78b7e1d5c0e788ab1572195430884d501ee22bc51188e282bb16fc2e6837f0e86379464f83e310fe0b7412388b910f20824196832f02ba0c6c5a4424991d216b20e7c8ab0ed61c7c0e786eb049202d445e82fd067b0b7433f837f0596327c1f48ccb070e30d41c483950f4625cc35c846c83d722d431388ac839f22e445581cf0e3e0dfc0f580ad0e7222d434289b311be1dd445e88a90a3e1eac121833d0f3d090e1c489f707c6125c0c188a483d722ac0e787230e3e0dfc1958243116a1ce4457834709fe15ec3d588651c421e6c36c84dd03d637ea121c1cf06fe09fc34282431366237c3ba88bd1152147c3d580991d3d073e1bf80f7115e1ce445a868505962af40e7877484871dac12140f786fe03dc344867519821f0a1d3c37f19820b2c1cdc6570a520f9219ec2fd11721e14195827f0ed615ec3d588b1136e10c403e887f032a2194037846a85fb0dfc33f824901ee0ace2bd831084930b744578e490e7238d2121c8bb112a387468b868505961dd445e876f0af61d840e7c5290cad06be26384c502c30ffc28f8cb881df1dc445d408b8b9a129c48b8baf0e3e1d6c4c4855f13da31545ad8469128a169a00dc0f50a0613d427f8505116222bc456801b0a8a370445a808b117a05845e387b1115622e40d780ef084a329425241af8eb61d5c45383970661058628184f5116213fc4578505115a006c2a28dc1116a0f3c39b8c9507fe03d43bd866902c203bc53c875682c31cdc2a2877b0cd222c46e088b5079e32541ff8a79094903be39b8545192a27b425384d912ce03bc2ba8243067a27ac4bc82b281171cdc2a28c950ea615ec3d38955087a169200dc505115a13d44588503011622ac00d80c9917a1ebc4ac401b917613fc45784f51162129c28288ad0036032445a8af11239032600d88bb0eba1cf404588ab09fe22bc27a88b1094e14144568503079e03242d98d1911721edc2488aeb143a285433484230e1221fc35c86130be21e2445384250abe1d6c26c40c98a0613d445884ff115e1414456801b11761d742228a451171006e45d875d011622ac27f88af09ea22c42538505115a140c07a801b1152244c6948547084206c46e088b9116a03243ab89b5085613642be857514be054c0a8805b00c632a46b7807708b2318411486dd0c11032645784a70d82245c428875b114d006e3c288bb09fe22bc27a88b1094e14144568503003622d439c84131bee247426385470a8621d422c8383112a1f846d6826d10e619040e78636803722ec3ae808b115613fc45784f51162129c28288ad0a0603d40b088b900360e0c43a8547036203244da81af132235bc4b18150835f13fc281837310fd03260d885470e7a1b043c48b3d0abe0e2445985a70916116443e884118be003200dc8bb1172140c27a88b109fe22bc28288ad079e022c44a801b019222e4360889511560be411b88bb0cee1d7439e87850f122cf40b58389035e0d3c3ad8d43049106be1d388a6819319dc3ae873d094e26d46148a270a3e242a00dc8bb0cee140c27a88b109fe22bc28288ad079e0d743ae873d0116129c07a887f144e147c0d78757085613642af85750f1a0e240648b190036122c22c40c9894e26d46b789630d9a) (ReplayFast.packedGroup 6 0x17262e4826b84d6199a33cc6430cf112fe25f8029193520c620a85450981209e5a085ea857b19dc65c42b7857a0adc093481d8d0e1792168c2d1112917c62f8889483f307e444a480f987e225215dcdb711290426084889484ff09fc15d40bf84fe02fa3c7c27f0f1d1fce3f98894901709fc69447fb9c5e22523f5caff11291fa64a188948fcf2d4c44a47e39bbe22523f0ce0511291f7e6b288948fab275444a47d399a622523e7c9fd11291f2e4f28894851b0a3444a41ff84fe07fa2f3c5e7112907460e8889487ab0f5444a47c3985222523dccd5911291ed652388948ecb2d9444a4753986622523a6cbbf11291c7640588948e272f4444a4145828a2252376c89b11291aee44f88948d6b21ac44a403f807e2252359cd8711291ab63dc88948b5716ac44a46ab9aba22521e1c3c311291aa664c88948d4b393c44a46a39cb2225234fc27f1c351a665da88948bbb177444a469796462252017c02f11291a4e40e88948d0f36b444a466f96722252335cb2b1129195e4248894861b09fc186465598e22252329c9571129187e5ae88948c232a5444a436786ce22522fbcb17112909e613f82788bdf2cbc44a45bb963222522b1ca57112913964fd889489a727cc44a405b80b6225202cc05911290a46148889485e30bc444a42ef85de2252136c26d112909ae135889489a309fc35a429385262252251c6991129128634b8894891309fc359405d80ba2252134c26911290be617c889480cf09fc033430f84fe0c3a13bc27f04ed11c64a38894853f0a7c44a429b8536225214ec29d1129018e031889488d31aac44a44678d5a225214cc29911290a86150889488731a4c44a441d8d4a2252202c6a3112907c60f8889483fb07f444a42fb85f6225217fc2ff11290e9e000894b055e0e54365439f8ea6365a1bcc3b119390b5e54c8900856712742d64227818e017c113429795be2eda138c98f112908662e4821904e2076a133c35500ea06845af423d84ce22520f7c4a712a636cc00641df883a2ca20e2c25304aa01343244127852e225206dc75713ce10ac31f834314420032069c6c10001030e3b28c00812b2dac07980711a0500d63db855f0afa17bc3c64003800600d411e80950e86187427c84ef10ea22c4457875304220c5c19980cd0186129c23381df0b6622d204ac003074e211c455823d00060c5c4a5838900021ae43d48a6d1ce900d64328503000708442598003117900ce16c82d68007211c10884b3062e000c4a5838900021ae401a87a1056600ca01ac7b50f5e2382019c8ab0f5e22bc6b088ba80070c5c3a18211066612cc1ce8847000218743b18405006603d4093803506f6391c2388a450ede32cc54f8b6d0dda20cc41a823b00221f9c3fd81ef0006071426880da806b0c5c19980cd046e22ac3d788af036e21d42a380c30b5e130c0858443012a007c0284033880a1d0c10884b30002187445e8211062e0ccc066894b073e0e24259839d108e1ae401a847110ca1c4c0698469087222541bc8ccb00660b5e16b86ca88e31d8c1bd8e470ede1dc432985331ca500d635c82110d76219454f8895019a034c01a846908720dec7238b6d12e511a646b88d9094e1d4c2bd84dc88731ebc3d0857b0afe2a54140886101a621da202c31712960e2442380010d72101411e441b894612843f58834880b22ac3d782b30f410b4654a83f8847b0844093c4b31179000609388ab047a11c4000846907122e64000874309ca2fb438a895e847b11c400087b70f5e22e420288bc824f11c40008469072e22f42bd8bec8123044405381128003106c30e82110122000411f4091883611c423180f5042218743a180910bee08f437b84390fa61f5409340918836000617188ab08c611c40db8001059211a41c483f9178e22ea000c41b042218743a185f70ac6000404884271161024623482110c3a1d0c3f18167047a17dc23180f508e2122416887d110520b240db83890852134c04883f909171ebc45e4489847a1bcc37b867d087212243ea87d2847b0b94688400188c6187410880f5083611a43a187e302ce13942dd871b0c2608f411f82d905ca1f7c16887cf0fd21fdc24580db000207ba245c7430c3a084420d823f05b2225411e81dd09ca16c4309847109d222d424585f18be222ba2b1c61d0422118c07a841b08d21d0c2fb87e302ce158c45545f1882637dc509456387260b8c37b823f010210e450887d2883722c42188471042218743a1841b1172122c248843f1c6d14d624886410e19142e39c872d190a187a27accaf1d35139e4748dce89ab33c4704448b916206642fb44878d221a842bb845888e3139438a87431cea2fb42af8789042218743f185f7019a109427c88af12ce11b63a988bc88d31874492445f8cd21aa422f86f288cf129c3a989671ab610ba231c01b10c90a1e1ac83fa850b0a1c142823a88bf0b6444a444588561d5c2ec8b4b04121ae462942e98b661b043a48ca51246158c214866f1052209c407866b0de21bcc24382e8884712cc3c582091ac5108616c8c7a88072b841fa4399862e1c721c5c5750b5105760f4815c84cb1cdc13243778c8600ea041c31707160ddc0414303860622520c4c3990eba34e4425818907d10e663ae8d21073220821f2cbcd11290f3e34f8894875715143c143a7955e22ea1cdc4f31161))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaec3df876510fe0004453401d818201741e9819b00ee06ac00e802f02ae053428a8369021e0aec18f87310e4a151c6428227022612641ab828d0139051602e80c107a600bc0a68369063e066c03b81ab02ae0d94102801d00ba0514455828d05a2168404e41458a2a155c0a288aa840b01dc02e810f07b20d5c6f7419b835607f402e80c1005e055c0a6851506d20f4c15d83650e56066c16d84590a96089c34b814505721a2c07a8250833700bc060805d029a0da410284a30335081639786170ccd066e18f80c100ba0f4c0178157029a0c9419381ab099e0adc45e801d03fa077428a8369021e0aec1b2851f0cd20a4c32e82c70462066c2a382c105a2166c0858b6b133a10ac1028a2712190ca63a488a6840b289c10288fa85831cac239419b90e6066a15bc45500e60da428a872b0e4a1cbc36f836306520b04333833b0eee369c2ab41ab80ba03040178157029a14541b483d3021e0aec14f87cf0cd211dc22c856309420adc0d544738a3e03d42a382c1117a001451388e0858301cc1b1859b06510ade039851f0e5622ec51388bd06c60ca42b8859a83570174060802f029a0da43e783d3021e0c7c03b803d03370d5c089410f8f9612bc093402f9bfa00bc08786b282970c7c3f6410f83520c7c3f681a911561c940878ccf0f060b6c0178dfd01821cc4395872f0336155466b84c90296126a0cdc725021e333c3c1866905b600bc0d580c10e5e11640918155004600940cd89bf14ba33f445c860b16de22b20cdc725021e333c3c182db034e066c160414b80820304334848900be11cc01681dd116a22bc4d18ac5115a2a7442a402f821e069c0cd80c10e621c94017814b05b60adc4ad85531b321324160c49b0582122216dc7250d4a16aa160c72b0f4a1ada15bcab10355052e0d488aa805f06a4455819b03520c7c160802f0fda0174351402f8582043c6fe8183005e22f405a88b9029613b402e823d03fa1a6414f812305b5052e099851f029621ec37a823d03fa0adc5c846f5891e2b4a017c1ab034e06a46fe872b13ee00bc5c882bf0d171f043ce402f8582043c6fe818309da017411e81fd005e0a7c16dc46908b10b060d481ab1bfa0b6c0c182c08c2f0ae414e4571863e1cac43f88a7116a1f044b542db8936066c0d581a71bfa060c18f872b0db21a2c16d814b0a2215c216dc49b063e06ac0c1861705b600ba30bcdfd033606ac0878183063e116402f85718ae20b6e24782da8ae308f415d449b821e0304398872501ea22f46b88004821f37f40d581a9030615c424d810f0c2e1d4c37a88ab091e0c7c3a982db87d20f8c16a82db11021f6444846f58e561cbc110863d0c01185e087849b1bfa09cc39785710cce1cac30b822112ca0c4c359c05d0d65185e0d4810f1bfa09cc39785710cce06ac0c182c1094222ac276c48f0dea0fa2194c9f718850b0618f88a70f8222ac45a872b117221fc171896b0fe20f9a087c49b1bfa09cc39785710cce069c0d4869509461a44087830d058227dc1638209117222d4276887e85831a4434a8dfd04e606ac0d4872501ea22f43df877f13b22e4400282c109de0ca446c410f9bfa09cc39785710cce1a5424d81a70352030439580f50082088462486090c0227bc08782518c2e22f2087c9f70d162d1426b8251021d126e6fe82730ae2115c0d381ab033603043958725093622f44fb868b1722161c4f68ab08d6712bc35947ed914e01f445d449b9bfa09cc39785710cce19a422b81ab035203d424d87ed108630bc002883e90871fb4334883f016a001447d88f9120a128241fc8e1167e235a3f6c6950c2f0014455449b88ae066c0d587850b1237f4139872f0ae2199c0d4831f0e621cac3928c85085e255424d89d90d221efa24dc6690c2e10e424d848f09de285448146178f0a185c27788d9107e2a8c48045719bfa09cc0d486d3058a1b7c5c888bd0ae2196645c88af027222aa2b8c7250e620c943fc43638dbe1a2a08cc3170ae2210c3f68833023219641b1418986fe06224c1c0df04f525f62538d5a92f31ec46b04967984e22f2403c09115111146228880692b306ac43a4957808e02446ab494985f20ff24a3c51f0a56329c261494590ea32bc3fc49438a720e2a497c417153924ae39c8413125e02f425584c6924b07cc4d543438eae0d0a491c54710e924764748113021a011c517421785b219fc10b43a78e860e9a318c685125101460288071125506c60d88874842f18c456b41bf8cf607942768c1b183e2f540df8216922f0d5443f491386f626ba3f5cbc71ca111263db87eb0891242e13483251a1e0bfc14c4197832e25ca482c61505ba392247bc7a71ca1238e1e78a80916733042b389728b2b379416a862f0b29229625389b483f30be40fc43438686279c006489f836e17da44dc4091b3d206640c838485971edc16548958712300c1f9488d86a2282c70183b905de0fd243cc2c511d121de1bf8a4c90e716341fc486f8bee0c7c6aa486b800622a2430c1e50d0a0e0c52d484b8762203a34eca1d05010eae39b83aa887f124439c8641082610fc6fb884b144a1164218869d1749212e39c8df08fd7269c0dc8b308bc70f3c50d85e31ad6009c4c1441d883a1162017c1230fd600bc34c800c909321bc27f88fa832b065412d4847892a2bca420c1dd054120fe481875d1209) (ReplayFast.packedGroup 6 0x1c946788069003a0e3c08e814b07ad05ee0a286910f621df438f8cf10fd60b2450e8301181221941c788b5114e07940a5823b041208446068ae517ed052e391871f0afa28da0a2c06b10fd047605f83f9134e0ed424b87090e1a1b3c3318cf50c960dc40248a49021501ae34887eb115e1ec43488d33007a10bc3be87230e3e01aa087c6d311d902fe71485a31839024e0db8af880d710ec00e87b109fa13a427f88e710ca137c0db8d8506aa05ea034c7b10a9a364202fc69108aa170439a837680af124431d8a32807b0c1c6cf403b874a33cc22c4023922e310200ec03d090e007401187b1078a36bc01d401d803a382201ec023003a1ec401e849713a23824580803b0e3e15fc68a403d804600743d8803d1c5238242d7403d85ee2c82011c7b1007a23dc0118549091a2ad46e7805711d22fba02bc6d912421c2201ec6a1004700743d884590aee14e42d48099004500ee3cf87a10e3e1bec3bd402f9ac222ba011ceaf0e3e377200ec7b1003a1b44011401d8d221b443d8801d0cce1c843be401d8f621b44348802f0e1215fc49e80770126290417a8a1d10e2015c3aa8357100e00ec368869111ee21c4432801d11ea13cc472403b80ae1d542bf87b10da21a440178709143a0bd449e88f7146a01dc049803b0ea221c421883571482190422384bf0079015e332857f0f621b44348802f0e120bd449e87fb10e2017c02b877c80bf01a456382291a0e09da02bc73500761ec43688691005e1c242bf893d00ee024c52082f5143a28d43fd88f710e210c43258447097e326c00482771a0e0d5c01ec11310ca22bc00ec4eb003900ee3d88d90805f15fc34887b10b32125c58080770e421c7c47740238d222b6200ec7b1073e22c2002c325064e00340028023003a017c27c80be8047017c00287250a9a2f243bf401986aa0bcc1f94005800a1c943988325035614043928731190a22b2002c0c1005e001400c8023156214ec4ff40238e6235b45cf402193f21be200cc0c1005e0074002805f00d622f422a803b028a22ec00c86690042047445587b7007a1274513851f0b4d008600c86610cd222ec0a2803b00ae0c7c060802f003a001402f806b117a0ca418a88ab114e22bc48b810f0f6e0fc445c803d05b218bc4278de1058e148c104832f047e1bcc1d4807f1be9006645d81450076015c060802f003a017c392872f0cce0da4010814d0a3e00640118025022617ac4558917116a1edc0f28db11171051602b80c1005e0074002805f00d622f422b84550e5e155c0a883690cce19a445d875d02072cdc457403b80ae0c7c060802f003a001402f806b117a115c22a87250e5e22ac08783f707f20d54164803b0aae055c0a88023004a047c1b48a1d0cce19a418985e902061d7441388ae8207182c4648891122a034c37c8637090623c201dc8bb115e0304017801d000a017c03588bd1156015c081802f0182043c1fb835507f21154002801d0e4a1cbc2d6809b109e0c3c48b86610e02092401d88ad0c6222d2081c72f04e6199c3348d0d0b51015e02f88ab00ae0c9400e8279018200bc002805f00d622f40878d9307ee0fe41aa8a1d05720c3c6c1851f051a22e202bc325003a09e4060802f00be0c7c455803d021e213c08188a6807b115c22a80c1007a015c6c185570b42044c1f8809c82071ae436e82b90002245c1f9406b864a1cac0a2879f0f4609e436f88ab08ae11543d7884f0aae360a02fc01d063e0f643f687250e620c9402f81ab005e030407a87731c321534035845911b60cfa02fc005063e017c45e8329114e13bc1cb8acf1161017e017805f0ee6030470c845907b2001400e83250e561c94397814503361c9c3d187a50d7209e432e86df06de1e0c08f814900ee00f445c82dd0c2a3a4437b847d0906027418688b514ba22b202fc3d902960072002c01d063e017c1ec87ed00be0f6401780c1063e1c9439780f50ee6386422c810302260d5c113869112b61df43d288bd000a190c565422780be030401787731c321164398872501ea089c45e823102a2236c08f8d9b000908c645e83d90a9a154c3df82950009089e060802f0ee6386422c872f028a066c3c982270462055c0a6877706d2199a118c02f00ae094403b4227818200bc0a287731c3211640cd87930e4a01ac02f801d11720b74397807300ea09cc24f85870cce19a43bb869502ae287c6ec8ad71159040e01787730182386422c801f007a00640ab814d07a6153437f82b700ed017e00e802f01820c7c3958725062a1cbc4558205044e08c408781031b0605440ab811f0246017c00c858b00ee116408580cd09ae0a4c1408bc70efd0a4e3db869c850322f445c88bb10fe19fc19482d9114e258436e8b2d0c11040e01788ab0462089c00e851f0a9a16642cd82510502040c45c88bd051b378445d410f821e269a081ca1d08920fe408189a700ae1a32140c53b0a9611642a6851f0e5e382c4d38077050209cc15c86670cd222f451388ba84a303040be83d30032042a118c227115600bc0608327063e1cac0a2857b0afe1ebc079828113e20ae47058076844f13e43988725115e32143c8420586aa010408941ab8a8e1fe20cdc72516221df20a2c9f7021f0d9469b401d80ba03041e9802f029a0da4087831f003a051416d84a30dda1c943be872f0cce1ae40ab854d0a2a)) (q (ReplayFast.packedGroup 6 0x229c1cb862d05ba1cf43aa86c507ce05b41ef82068ecb39546e447558c5a0b743b247518ea222b430d875502721b0416e88af0a7a1d961ef86f28ea31d443aac8b9003a2ac429e84b88ea30f643758139115e14f46fb86a31d251d2e236830d12b91cb602d815283c7157c06681e2833f1c344b7819f0bdd1c9e31d8e848e1f329c49184c48e03329c4f646ff84da115c355836b02ee04b237dc22713291bd61e386648ddb329c49184c28dd3198415046e784d212ec09183708dcb14642c446e1894e22946d58d6f02fa01142c444df89be1b7e0be85888dbb048400646db8d72198a36cc1210d55010e02180c102251b5e2e2864b0d161824186842c8097012c24986d380b60272368c0bb00191ade2d48099033e01da35ac6b90d1512b62a5845885eb0bd425646b388721fea352c6250cc915662488e950c8e16940b983f105ea2aac4e04133826615622adc1330ab506ee09981ba819704cc065406582660192096c133025904ae099812a829b053443a415382a621d20aac15510e905460a88874833f067c43a454d8a9a21d22a5c54b10e914ee29d8874833b067443a405b80b621d202ec05d10e9051e0a388748183030443a40c7818e21d20d6c1ad10e9069e0d38874835306a443a45538aa621d205dc0bb10e9018e03188748aa3154443a4123824621d20a4c14910e9047e08f88748243048443a46a38f0a1efa2c6c7850b191a863c287bc8d3b1e143dd45898f0a162234cc7850dcd1a5e3c286e88d1f1e14372458b8f0a162a346c7a311791a2e3cd88bc8d031e7c45e46658f3a22f2331c7a1117915fe2bf88bc8c971b6c45e43c9879222f21e5c3cb11790f061e088bc877f0efc45e43cd879a22f22c0c581117916162c288bc8c871b8445e43b7876e22f21dec3bd117918c63cb88bc8c571e5445e46258db222f230bc6d11179182e5f388bc8c071e6445e43c7878e22f22f1c7ad1179177e3d288bc8b571ea445e45a38ea222f22d0c7551179166e1c089b08b0f1d24450427d84fa16ba058c323016115f639e87888af70e0465a42e1800e0b820d5c72d035515e639c85e2863b1edc18e4033855200ca222c62f116d013e222804e8aef1c843c745718e9631fa2b1c6350d1d05b63a4816c878712ac1e145578e7e177a2aac1f51215151e1a9891c8a7f18944cc44218c4a108228ac1f51039112e1a8844a89e710145e544ed8c6e2f0226bc75d0f15135639a860289971cdc41844bf8e6e27720aec34f02b912ee19287d281ff190c07f44b98e6a39aa258c63517c9126e2e08d8c80b3102435a403f80b200fa149c5c105250d061a88340891b1cdc74744898eae279a243c7351a9107ee0fd89f488df023c23744738e521c7c2cc8c5688bb007445c44518efe1df42518e08889b142c495444581d2328c266842c85c302f44c14037806e0b82211c68110e90aee6748c6705750fc62bb88bc87bb1cb425d885c87af1cdc2a787e887a71e9c45e400598c60e040028874857735f466082ba87a31ce422a87dc878b1cf45dd439f914e003c43f407180e21f2c02c84af05410dde3b388a6832f33b46598cc118ce065a1b2c8fd053501566288ce91afa01521b1c38d01fa22ca1b0c4af00590d7e0be8110829f09b40a7433f88ba11842ed43298f5622f2186c57b11790bce18387b7012509f63d3891080d71d7439e87b7092e06e46f68035071225bc3c5851f0d72289c334806a8407080c093827d05410b6e1ee8702858f12a429b84c485832dac085415782ae21d215dccbd059e25ca15bc389134e0fac423878a852b15d42d640f380e2124c024844d0222024421580f2852712843f0428b8f6e1ce44e186d70d9e38a46e985370516125c03b85790b510a3656386668503038413d4277978e135466840b18962395428d80b101be03ac43642738e4211146bf83890e1d094645c8231803a22ea113c53f10e906ae209872315aa12a4703419b8e521cb43b48422803f03141a882150226207c00f8725099505ee28f85471c5621d20a5c743120d051639c8543147d04761d087fe822f105c50b410f8ec6291205fc35f06c2098c08b845080d7125c1858708803b00744bc803b929e22ba00ec03b0a721ec4248801d0aea169200ec979003a01a60cd8864803b1ec401d801d036e25e44a180ac803b1ec46b0803b003a22f43d8853917d600f202fc787115d015e39e8c2280771ec4639803a807b00f4457403b80761ec402b84590d42017c72888ae80bf00ec00e88bd096a00f202bc7b10d223944457801d117a1ec43488e51007b1e1c455403b807600f402b861d10fd015e01d803d00be182c3d880690e6a180c5fc805708b101a601e862b0075017e30587b10a8a2fac02f890f1baa221c313888a80bf183c30e888a807b00ec3d886eb00be15145f580690c36183c1e8803d11d501a63d883070076182c6998b7f00d1017e1d2805f1a660c1c01d860b0f6201a625c870c80bf0c1c01d860b0f621bac30d860f07a200f438688eb091a017c22c403b80d200ea02bc7b100ad01a603487b10d221fac00e8cf10f021df439087250e3e01ac0a2817b017e0fe4087814b033621941c7811d07ae05fc124842d044e06ac45342278d2234ec5638c0c835700043258b0883372f74457414b82f61a4403587eb17de1a443d8877d0e421e0405f83f9021e) (ReplayFast.packedGroup 6 0xc94373412382461cb40a989a705220dba3dec3b70cc90e2e29c81b707151eee50e89bc88ef11dc2d747b18c0625ba3d7c96f00d21c2223cc6b90002182a08fc11f036211e227dc66306d61a0427d85a28f5b198c332846d124d018e2a8806302ad1eae30a86c1030d18ee31d82728f53340c08f80768f4f182c38584970d45100e505819d035a184420147a5835a01da3d1c3f507ee0bbc7144799837231d23cac3050f111e361e5878c843f0f2410f478d823e0db23c2c05b00ed1bf635c801d11761d7439e895f0dfa06dc23146fd8f6e16b437e801d11761ae424b878507121e2439e84d68f0b1edc1fc46938cc615fc50e86930e1612443c288ac8d27198c2bf8a1d07e21e14456843f0c8e124431d87090cd2272c34947858cc60c341a547778c161e5a3b2c73d07123a5c56045f1915e104c28587391bee17c40fa86870fc213d2354c46313d21cfc27884e9115a22bc6188491003a22ec3c6855f0d2222ac0bd85a7030638f44ac4691836e1edc2d644f789e213a427b413388ae11542ad86a90d2204cc39b8a52806700cc11d4751892a1c22374c3bd0b421992354c45708aa156c34881330d52170457187908d53115c22a855b0d221dac0998737115602142ef877c8d47168c3c482b48c0f15fc72645d18afe2b7a189c097062515be374812689a3185c33244c998ee22ba21cc5df18ed0da6091845882ab017406387310e4a12bc20482a1024e132421c836908b2089c0aa44cb8fea22a40518c4b114d12de2d1864b051a18221d1c5bf0b4639b4268864b072317fc3d0842c86ef06fc210435d8616178c1fd42b58c16178c332422380ba03040ab421f847a0daa10dc00919560ad458641ed925e0d0a0c9c9751c05062e18f821f0436350a078c7fd02ad021645d808501e222b4280801c81e3017c078855307b203b43518463194e256409dc4b70dd903c61ec88b9115a22d402f8737096a03c43f986a30a8a1e141eb84590952315a078c2dd1d060dcc1be83e912d221fc0c5837681db1cdc2a9877e810b03b40c9801d1172017c2a287370e7a22d431080850f061e141eb866908b212a413284cb07fe1fd42ea85db0b621c6c2d981dd0eca333445388b1072e0cbc54c820910ca1234006826903b5021639e8621086612d416e83730cf625c42e886f910fe1ae423e80f107ce060c04285a70abe1e3438a85d50bae005c41140f187120e5c453831f001e088c09d836d0c0e03c20c9c01d1172064c0f688a88327017c00e88b90a8a1cdc39e835d115222c41c883c517720e8c061855f0ad615bc3548865032629f44068973114e116c3c2845909521bec67584cb0dcb347400646a98a8a007424685cb001a1aa45cd83e1059236fc026863f07a91aa639b8517994e01145cb435d803a22e445483c5177237a2076c0ed02ef140c43240ed8ea239d402f8737099a129c11a835d063e03a43ad80e712ba39c40768c9106e205dc3724235894e32143678dab09121d5c3fa82350a2d0d7602f88a7072e1cdc2538c85099a0f643ca819106ba0f8c1be833107ae22e41f3840505922d3429e84bb08b2003435480bd03ba131c1ff87768f2b1cdc2a98ca70df61e543c1475180be22a41c887370ea2298c2538553194e13123cac77f074a1a8a3c2c4a307551b8606d86e0858338cc367408987ce0f840c1837d02ae0544033808905811dde22c805f07b21ddc4c388ff11a2038442d86530e7616246b4895c8eef12243a988ce896f2cec0ab4477812e16b438485110b16180a176c30d0b5901a67378068852b0e046ed409780d219a428f8a27046101a600e83290f3a025c31282ed0a2214dc29d824900d21e5442440698652025c312879d05da14441248537092222ac3c2829500d10bb65748097812e14ec17686690a3e007445582a50eea22ea176c79d012e0ca428886630eee1e1c3c283c10f1228747558b0e812f11dc3ce849106520bb43d1870b012e0c2c50e87890afe198a04bc439003a19a404b84b70f4a1e6225bc79d09220ca438582c90cbe10e400e85a30c0219941048389096e18a44868de511b912de21c801d0f4e12dc48647a788721e96334851f05eb1dd41bf88aa812f1e7424883290e1619a428f801d09220ca43d282f50afe198c04b85ac8f4b2244442837f0ee91e8e3ce863b0c8e0bb421c847713a51e1671483bf0f0911de23b8c2c8f3f378c457479d915a0e1c00e832908ee14dc3cf88f108b219743ce87a1861a11b4345479f8f3e147c491838315511e7e29b8477087211623cec4f112051e6e186846d12a91bd62d086f48f0b1edc2ce87851c511e6649f890c8f2f168c33247958cd2147c1c087748f270b1434b81950f1f011c3c4c3c1077e01da3c3c64709221edc4bd477786521dda3c2c6250cc51dde2d0868a8ee71edc1c747678b420ef43404755925221fa0fbc0bd129905f60be81f68ea322a45ca88b083a731840e946df87ea0fe470183588d9f229436f8daa8d8b1ecc63b44d58e6e31e217ec7b318ee081a16dc01d05fa1a6c31a84d50d9e0b6a0adc7370a7a056c4a6462d860e121e1aa81a907f90f7e0a682a119f204c2103c8af09f200720b6c63b114500ae29e84a90e6e114c4568c570ea216fc39a8453086605b445c801d090e2e8c646802b0fea333473a416d8ea216fc39a8507027222bc254853d0eca))) (q (q (ReplayFast.packedGroup 6 0x110e46f88668807237c454407980f222ea1bfc5a30c96199203cc07910fd0dd62a18dce836b06dc24583c1036a1e2203cc8b500f200841ba823106fe0f6e24583cb917211e4349437f89160f043c4861103720c0a118c6290656122c33b8b8511520edc3d18359036e08c21bac07900420dd4195848b055a1e8c1ac81b707f20bfc457809906210dd601083b7055906d624b81b5061a11da181c8b908f2125c18186b30f5e0fc422c435b89263352156c8af011b3064454407980420cac04688b510fe06c42458079055a0fe41a3c30111710ab60d8832b09160edc1e08789077e18441fe8359055a14ec2a588b908f2125c3598458855b016c0ab872d017611d435b40798c5206c4245867700f208c61fc821385921844379857f0db501e633b862909160f641c483b70f120efc03c88af021e084c28f830d0d6d084e3a18335115222c418b89310e9d05c624581b706a20ef41fb40e99c520fe2046c0210362122c04683590e261efc1fe408d924600840d8848b194e04ec37685af02a2110c2d2402d86a2100a010c02d06fe0082038c9af1151008600d88651156008419e832b0fda22ec45580710702023419489bb117102364558071070222d40168021046e2c1445c80830ab222a445684e702fe16cc217879b116211fc6748c510ae2084c7294071805a22ac0108959194e248c03886cd18c605f409d4071805a22d4369808c805b22ac45784ff005a0f4c00e8865117201c4056846d061a1a041e683890a9a0df448c4071804222ac45784ff10ca003c010802d116a22bc27f8865015a0f4c18687a108da1a0416288e90b5a11f435c84cd003a22e431086f10cd201c475580770c0e10941a384a480e30f4c18687a108da1a0416288e90b5a0f342a4853915ee00740b8849d097601c4006402d915e13fc43280e90059058635c868c81d322ac0108069801e1fb2016cbef116a008445588bb015a22bc034832911721334074830d08da2bdc11886770c42256445380a311520a4400680c100ba0104257802d02c2055a034c4cd01d20c344578237055a22e42048069036a026427e88c10106232a0dac1b514d501a624880691b3d0ace29d84ac855b22bc27e8677061a133407482ad07023312156c9590b52147c65f88a7014622b4454800502f908c61c0823084931e3410f807682fb25643c6821f0f9601dc02d849315b505c600e83d308da0c341e687a10d021524162817112720aca04cc30d08da1e841e58680811b1bb445c83ff11e5008643f8021116a22ac0be808d055a18a41ad83db049222e419480990e82229c2d08375078e0c7c37a83450d722ecc30543db87020e540bf856d18a233a44328973072629ea046c08d02fa0ab61bf88ba82ff14cc1ed408d915605f401088b5049222e419488b506ea0ab445385a10fd21bd41e4860b11d210c4046817e86eb22a41ba859282ff185c6f3817e8b270e046748c510ada22a41c689130a6625ca156c3810c5233a42b6887708f2028c45482ad059e139c00086cb072b06141ca8e3c89cf168c4b38753079211642a184e6855b15b41f483e1030a0e241c986650d9600042d14249870233a4628856d11e626946e18b6d0ba6225a0bec8af09fe219445a88ab004205f41e988bb07a60a9419488af117208c627e884c82fb22d44558021015a11b4186817d117611743d08681058a23a4156417d861a22d445783810a6213f44568775109a19a4342817d117106ee1248625046105f62488407049218943fd4099861a1d2c2538db508e6116429b817d0b5202640dd44738c2e1e82203c0750fd50f361e9830d0f4216a443c8680804300842314231879a198a0bfc3291b9e16bc2d484970afe11cc1e48076821f101c3ba402190fe043c11880210b260f4c2a688b503ca18a44ac88b90cf622ac7488ac50d72168c3d086650d1614fc0bf83f108fa09f22c9c10f1175008643f810f046200821bfc3d31ac1008645a810f115618a44ac88b905c622ec1e9854d0f0219a4251846708b20fc401042ad861a16b43d0847d0d723132092c5a30dad043e07a88b51156043c2c9887f06fe079416a82ac821f043c45786d3024a22e2369c92312b20ca474a813a824b043c4578ca712b2049409d410f92b2043c194894f092216bc2d680970afe17bc3fd86251bd61b4c03b410f915622e44a788b50ed6049406080bb001a0a444548e15021d049645a867711561dac4ac87f902ae054402e81250ffb0a4436e47f9916a19dc455876b12b2147c29d854b08b21fe445385bb1c2a1dd23fcc32b12660d5c3ba88a90086001414886d900191e163c6821f0f0a055a352cba90dd916962d4810b061a2daa203ccb90eda1d7c20387610ec620621e5c2c5079601da1e4c3c90d490ec62f1816d0d45062e1a780fb07621b940c58e2880d301a42d24559913601340348559089d1fc61a88c4085e30bc42f787eb8afe0922046c4910b420f1c37a86810c4a185c2bf83f1138202323f4c0e70e951e9e1868b1e8c7b0c1c31e87a68fbb06c41db8d808f4f122c3d347d38362122c1db83f68b770f1c2dd47cf87ee1efe1e086108dcb0be41a783f2815f248c65386ed0276044c0868151088602bc23a85a68277248c653813a8cbf1a041fc857f0c21031e2a98737094e27b406386e483d30e245c981e88cbb197c32e8b4a8523) (ReplayFast.packedGroup 6 0x21fa02ac05d1cc1005602a88ab034a0b54010888f116a06940f28015004218a455887370aa6084c45c85df0ef621941d28ca702b5084e55884b50c52079433d840b158a0dda0d2c015034a22bc39b88ab004221940dc8213117210142ef8b610ef6153c0998458842700840c8873705c6084c5418b9b07ae1e0c29e850109761164456826d07ce0e24329874706d5084e45a866908ce128c22c853d05c618a40c8873707ce0fa41c48b9b0cd62b5c45685cb12a600320dcc865034f1cdc2a98516834b12d404741278c96053a07ec4f9040102b604d8784802b005402ac5030041005643f88bb1156023c01088b5015a219401088b5034a00540938e151152159c6748d7d19820e3407e8972802b14ac0c883811cfe31443af83e90ace35f4167897302ca04fc0a0801500a906962478134824f329c18f83c7013616ec1b6806306d102b61ab8127015a2192093c32d114d02b609381a50c5221dc04d80ac834b14ac1c088a71cfe1d7c0bf856718a20e541c98972824f00142b382bb114d02b6653862910ee0a44124805b029a048470981128137069c124408f95620082040c081047d00e632187968043023c01c80210136122c1fb81a50cc619942ce89e08137008424580390f1206e404783fd1ac2026c01081b909160bb405640e98916084c2e883ca811f0084126808e813b2f6c3c0408f8042122c04783bd06a22e6441e8864811f023c1ac4099891615fc2ce82d0811f00e40478021036e026445a809d0b4603a4453409d914e0084047848b0cca00840478039003a06dc04c848b116a35841fc82b9061e03a41bf8e0906b61e0445786690eaa22b204cc0390042122c1fc86110afe1a0438f8450811f0d6401c802109160fb445a808f013202741c587a1104a229c074864b08b1027645380210f12122c04c8eab085a00e400e864f011e0edc1c488b501d2168c2bb85ff0d7202744544099804200e4245809881d3117457e8916811f008401c801d09160fac1f68789076e0e2445480991d56193c45380e9071611b43d083cd104a16b404781270e461de426c87e3085e17f409241278f721162074c4510e421c7c34586b9013b10b45ec8317065e082443f80010bb102661868d61015900e601c88ba81270be41e54039812600e4010848b013222e418383f5004200e404c88b90126122c1aa8d811c5218940748663061a21a204cc0930072008445a8127013a049c245824d05ae0e0c18183fb036e06e4432809907362132181c48b0c4202a616480a885af0be43f3424d86aa118a093c62109160f2c16482f901532b7c2bf86630d72061a049c09305ae00843c481b900720f0456f83b7091602a424b87af12de185c6f382ac8153024c01083b7116a22e404ec8a90ec60dec522409380420edc45a830305ae00843c481b900720f0456f83bf077a0edc245805b0126027424b847312de025c238409d8042122c01c83b7077a0f043c483bf05ae024c236879903722b7c45a88b90c4219dc04e847d0d6a1bc204ec05b12de02742a5824d0542049c33086ae81272b7c04981b907120c4c02d8adf116a22e433b8865068e1db428f872d02ae02a409884571c7611c216bc0210f1200e424582d70f310d1e38b876309c231a21a0ca9f11510b5e010830d0f1206e401c83c115be0edc45a848b05ae22a43b1837b148a22e4189c49708ed0b5e45a802100720fc43c481b907822b7c1db82d706071a1420142d780b609642cc854b013a09342b7845884b3016c3968b8b02ad08c629b84a9058e33ac095851c834b0fdc1fa81a51055084e24587dd0d021cac27d40e98c4a1e1a03cc35512ad00e645d887f00f203a445a802100721a1424582310cc6084c49f860a8427008445a8213117108c645a80210072084c342848b061a204449f87768073084c342848b07821e240dc8039127e22e424b860b143a1eba01cc3c1077a0edc1c48213061a00e450e88d3118e26e44804039877a0c3430186310712084c0f286290d0a24fc5998c3b0b6208c41d8842d0c12082401c8711118108c616b88c684270794342848b158a168c21086b90cca1a1446f83b7077a22fc27f820081d321fc03c80e9046200842458767042508c6010807901d2084c12c8e2911721894118425989160c341f888b9116213ac45782310c2e0dd422c423189161ba2109c0f50042122c10982310cc609647148347050d096635c86250c860004463423181ea122c2bf83f10c220a1c714859f0462231c31287fb0d661072118c30d11620f6c27588ae842700841e08789004206e4308848b0606229a074c8b50c520084245867704620ef410983cb170a22a427280e88427122c1094231916a19dc0108259062608c44534313916a18a4010848b04260f2a12cc07901ea008424583c10f1218440dc8b0e80f321941898021036e01e424588a704b20fda189c07906260082117c0e3068208bc1908d74879706c41fc4313877a229a03cc8bb10fe01e42218865116a00842458313096a0dcc1e54313804206dc1894443892622d403c868500420edc22188b50042152425a8373117206d61e08a1d0369152631488af0a622182249c07910ca00840d888b503ca18a434286a5062722d43428021091622bc49488ad092622e423c84070922287474a83130e11124e0f286291b6211fe28f8aa519a9)) (q (ReplayFast.packedGroup 6 0x1b8c441852707fe251c45740ed802a06a4019808f0042178c18083f9076e1e24454805b0ec604d43b680ed0cd2210209ac51f0a4e359c0ab40ed802a06a401983010bc60fe445a808f025a18a401082370dc613e433488af194e00cc00a83b70f120efc1f580ed00b6115c238412d826a0674432808f0ed600cc00a802110fe0be40a481af11520edc30f8e030342087c11e87f5064e0dbc257812d1c760a620d7c08f155e00820a4c5e30faa2abc454407b87f60e243c4804704a601ec0884135806600540108135033a05242f18865035221fc457861f194e056c3c480630932016c5b9419d90ca245c00a4135916a023c019801507b200842938135033a05242f188b90cee043a0cec91710c904d60198015116a183c3138e39026a22b20a4c14902820be44314149828206a43e7408f811e052445d419386f221ba0b7c5a30b8a192c3004149806600542d587f2826b182c18083b081db00cc00a83b707821e24308805b07bd03364cb81d904ce044c56f89c51c0501e6026863f0292044a019c0cd116a0054010803300f222ec1c1813480f316ac17e88b90cf6111435c86e9114e13e42054033819a008445a81c500660054010846310fe245c27c8501115e01e445640cd8066168c00a8021116a03b445d80cd02de22a41db82b5117218a40f286851b62149c222840b037d05be45d8685101624d2066c0ed1176005443f80cd02de22e2060c1a9018105be0b7846282e70edc2d187bd00721ae40c382c907f206743d2416f90fe06a448b80c1953e22a41db801907e60c143d487f501820812066c02101da22ec45a8685002a033420140ed802a00842d580ed1561055644480fb118502862f180a0829305bc56f819280f316ac2d1804d01b601e43c480390d02380c1af807682830fd41fe81ad0f11033618385e3076e03341fc872b10be06b41b587ad0f5209bc13c40338066118a066c5e3076e0f241fc868102e61e92050c0a107ea352c1fb40338066005401088b502aa052433d88ad117603dc54f8e8902820b244548917035203320a4c149117221fc2f188bb028218b20aac8b50c1e00cc00a80210b5606bc375867b0c9222b42418e89158a21fc48b81dd0df20b2412a825d0412011c54b878902aa22c20d7c0150b5600cc45c88ad09fa13220a1c1d9132e0972066c3b707e502861e087bb0f1100ce05088b50286005405080cd037200cc45c85e3035d00ce45a8015004222e44538033038b050445d40338422000423c81e50c1e16ac56286690ce6071433286630e3e11b43bd833b02b200ca0e2c3c10f1228743a841b9814221fa0d7c1af0c4a1ba20d7c351077a1684701835d045e01da066c0a1116a03340a1c67b1391033645c8015014206a42f181430b420ef41a880cc8293160c45d4143802a178c45a860f114e21fc0f2847904222b1411d866905920fe438484950f1103361fd8a1d05ee08ba03dc0cd00f5028645a8021029222e400a81430866028445d83831099055623688b9002a0d5445a85b30cca1a0435c85850aae2b7c10481c48143005445a8021029222e4306867b009a16cc2d584f9115e05540ee80a1086217541ff844708fa1bc435c80790f12127c332854f131101e607d81b300f1028639b8015009a0d5423684a7190a02840e28b13001a03844c640a188da16ac1828adf0f1202820aac8b5049e052645a8015009a0d5407d83070bc6191c682819503ba18947468704828701341aa80fb0352050c45c814902b622ec0aa88ae82b7329c58e41558cf6149c6848ac5123632fc3b088a905060edc41c881307e505260d483550b560fdc3ca848682870c1c2f18647007e0fea0a0c685070632d200ac015115502862c28680807f280c0ca4015814200fc00a80211522050403481768283008455884391171028623188ab0042028401f8015116a2ac439b8553194e1c040a188b905ba0cf40078d7b1d0622a445685cb098632c4206814101120e2443e41438142008455885df01d9050665386fb138102860108177007e005403488aa80f7082419b403f804200fc03d88b90bbe1fcc558407b80f622ac00a833d08c501ee4558021014200fc00a88b508c628643108ab10e6e0f5c454807b0b6605044d684590f0612a433485d507fe13020a0c73708ae128c13684bb0efa140445684ef116211b42538c850fea00341b5862b15ed01ee1eb8a1900f626b450c873711521f0c0f78e7480f701ec45440a18036028208dc3270db1028601f81b9011d01ee2518126807f008428188bb1156005401088b502922ac401f886502aa0cf411b857b0ce21a0c1c08cc1106a1fbc1c08cc1155e06442958e7f18ce0fa43ec807b02860504050811a82ab183c45c8237067a020c0aa88a90aa2089c3a98458807f2ac443288b90a0208dc01f833d070206441f48e7f054e14ac5578c67198224b4043807b0b2e050c0a084ef0142046c5bd8572807f00fc334815a807f21942bd803e82b7102419e80a3115205542a8822708b2185c136815a82ab329c45480ad02aa1fd20a4c8ab0042005445a88650c4219dc5588501007e14ac1c08cbe807f329c19e88ad0146013445481a505221544113803f08b21c9425e86d90d5600340a48360834b329c36680ac82b70a74333805b0e5e092201fc291194e06bc3988caf0492105401f4015802a) (ReplayFast.packedGroup 6 0x2eac2eb883316061c6c01887db17ae05a40a440ef88a612ea032c01304d204a414f80650531029605288b5002603bc33b801501ab22a41bd8a14814b22d400980ef0cee0054686801308c6227c45a80ef0cee005401786290e7a06dc45688a7142a289c09b85330a4a04f405b8bd5011604d409d84c307fe220c3118bf303ce1c6c38c8973126e0354052413b8026118c077876b0dd606dc0628ce30fea09a425d866b06e238ec28c836708de169a09ac5a9138e157c35e88330291019617f80648253004c71d84ba80f3194c0a7838900f1047e0098015124606c445c83010f6e1d941fc410386f6161a063c8b50c5200543608ac50472342a045c2e5090900be017887e810702f406f8dba805f020c00a88b50116118c017811f0cee031c0818a14818f22d433b80150eba004c455833d144e2c14551851f194e25643e180c6823f00540178152822301cc032402f836e0d5458e804d0026005445a8ce3005e20042694103980e22a2045c08308c604440ad80151156003c453808b02063a1a088c08308c622d407e80f30cee06dc0098015142a0dec30f808b1152269c3e18ce3186d043e5e3894881f3017400640f3802603be45d809d978e151426a809c818f055c0a8805d0db9022e45688b50cee0054513851f0eba2a3c04588b0810721fc23180ef1172013422784150026102432388b504a20054063873d00de10941ff80f3115603e41ea800d017a103419e808311521d4c3fa885b08b214dc4ca8129147a1cec1b640f98b66183c4c381dd14c2095a077c0f308c622e412880ef020603e408780150eba0cf445883970d5103e608180f9021f0054743833c82070e0407e40f9802a1cf4217817b01f2157c7118ac081f3129c4aa8b5b0e3e03e207ec959027503ce231832b018e0cf445540ef818e22aa075c8a901d603bc1e240eb915622a470a8308818f22e4179846280f31ae426b40458a26137c26c4033857e1a5a017c21d09a5004e019802f008a043c45a80151d1222ac231824b1152004c4578435114e0d4472a8a651a8a273418f88b1045208ac06f881f09de00347148214802700bc0228463021e22ac27c84fd09d2004c45688b11c02229a022c0790a0a219403c850101d610cc022802f01e60e0c06340f3836e04ea075c38700f301e423140c7802a05040174079808a22b403c80c710fd01e603c887e818f0054017875d006622d403f8383148901fe1aa811e80f322bc02288b5006619ec00a802f0eba040c0db8355115a01e402183830edd01e60228015005e22b445a80330cf61d7408181b709d20d540ea80790c7e0134252899280f30d5400a802f0eba00cc37588b101ca0a5c6184045805e043c455402f808a22ec00a8085115614045e384fd005d011600a8085006622d402288bb115601e41b98013114e2f1c45684ff08962192009c03305b222d40f286eb1c7219ec10084ff0a7e09042ed833f002501e643f8015010a22ac45d804500f210ec4534079802a021445d804508c60cac43f88ab178e22b448b804d036e077c08888a9026a18fc079899a802701fc0098ea0808b00cc00a88b500f23a2445d88ad01fa229c27c88af0e6e13bc45880c71912129c45286cf01d614f40228db3108903f645a80fd006501e603c815b10fe229c07d846280f322b400a84ef0656021401986eb1c7222d427c88af10fe22ec45882e90dc100a64c58a9d068600a403c415b802a054e04288aa82931d245eb8ac0826b00541d0813482831d740198a45116904d60198b93002904b65a5865d1afe0b0c34740c797ea031a08fc1a902b5043e00a8d17116903b63b48398817310ac047c3a112ee28240cd81e280ab0cac392863a80a710ac647403380a6005445a8033070626ca029c055002a00cc45a86851172289c46f851f1152345c45581b10f6e023c1e5811f1b020b240a9836f10fe014c12f81e50511023e45c87b70a3e1d9202ac1770066015400a875d116a1a1445c8b37115e329c04781e50c52289c28f85db07fe130a047c75d166e22bc65381a910fe237c4548e8b1cf9015600a8189115500ce45c8015010a22ec17e88aa80431b3c6d582270a32054200ac01b011e00cc00a8021116a04b405c886501da22e402a8237155e22a41db866b021e16840c9410f8c522abc2958db103ce19dc3b58bd9114e2af43af82bd021e1db2076c14900ab01540d4851f0a4e04d4457805b194e1e240a883f30c2205d4086405581da22e431483d91b6207740f381e100a903b62f18301028102e6432812d116a18a4010808f0ed600cc00a835117b202e429588a7155e1d7c45483b70cd603b445c86771b620af455e876d03ce043e38b84f9115e043c2d18ce30f220ffc2198b030986116c240855b0de214440b041678b460edc01c87bd1c061ae45f086f2821f08444a5833302ce0eb441c40ed876e08dc2f1830108f21b7c332872b043d02e645a808f025a18a4010801506a22f6401983d90352229c07688b90cee2f5455e819d03ba079c02a851f0a4e14a409a88af00ba329c0a881150ffa22a43b18317073a02e41ff894681732f542ea8bf30e32304c419882f106a214c3f288090d9202e413188d517fa029202ac677157a1d7c3b6810f197e0af43b188af07fe22a41c28ca70522205440b87c90f9a027c200800d00aa22b20cec6290cee)))) (q (q (q (ReplayFast.packedGroup 6 0x84462e84290d8e35cc41483a90fa2063c2cb8087010100860098003002e14ac05788b9060222c425388ad116a245c014887f1a0a01343238aaf03ba07c40ca88a9130e338c35d896c8023005c00a873d00aa08d2005c8b50c4e183c00b84ef0051000e0018015006e000c0108011002e005439e809d115e22d4022809f0b66183c05f800b10ca017c00284ef11621d6c0738c4f00fe10941c48aa70be902fe022801106560e7c052c177002d027e0088017013a22bc0058865013e22c4644879080ff00543ae801713d238c4458855f094e2bd202fc015116a005c608856718ca35e2008c003002a004401bc76b02a5004601b88b50022183c2d980150006008400b809d115e002c4328a271942251a01bc8b50022183c00180210ce21a0c02f88ab114e00541078017116a0e5c5c48d73170600dc62e405f802a000c01088b50cee22e433480170d421cf4009887f008a1024453839709ae1ae438286470f21011600188aa802300540018021002e22ac0088a27114e0e5c2c78e308023000c02288ab0042229c45a86830ce219dc00a873d002e18a41cb84d7118a305c416882f055e0834155831b0022071a022c0450016219400a800300421d7400b873d116a0274457887f1156229c1cb84ef1162036c0f58a270a4214a44a38a2907fe164426b8ea305520f9a022c003004222d433486771172000c0108015002e1a8439e801310fe1c7435c88ab114e0e5c26b4021802a021447040038006002e2818016800702fc43280030026005c00a802d03520d4407d85f70042329c2c6830107e60ee457083bb00b6055c0a682270262001c00582028043004c00181a9005a0d4400a809d002e163418083f315c2016c5ab850111c9000e4328021014a005c00184ef194e06a400b801510fe245c458807f094e10bc08981d901e21c7c0224003814a008445a8017114e13bc0018b89084a329c0d48013002e005445888a9094e0bac0228501198622b420a805e817f02944328013034d02be00a847b11690086432809f0352005c00a80a5194e140445680211161029604e88ae813f13bc00b409d89f2005a02fc291001a1fd40908d0300b6017a046c1b3134100a643f88b1005222b2035c2910019017e0d6814c807b22c453288a88063082c05f402f80d6269a00bc02f115e00c404f805f011a005c45c8015007a06c4009873d0f6e203c0328389092e2b042af8690802f023402f8017013e08dc45c803d0362004c3db884b002a00f40d8873d00260c043db828700ca0e2424b84d715821ae42af87ae811b004c01e81b100be023404f8015115222e418087b7005a229c42889770d72157c3d78491129d017e0178bef00be253c700831080bf0054017805f007a005c45a8629013e1d7475386770e7a29145ea8a270a4602940638335114e027450480d7116202e44a740a580262eb40098015116a20143e685b50d7a196c35f8260813f00f40098bd3014a005401e81b1002622ec5e3854d005a229c4548e9712ed02360178bee802f00c400b808d1172397c43f408d802e21fc00a803d0362004c372818b115207a44a74017807a06c4009801711720c043db83fd122e118a00bc87f011a22d404f86770c420054513852d0a461d74522803d036200bc02f801310ca229c00b84fd06aa0e144568b7903a9023645a809f0cee0054513852d0a4622d433b8621002a1d74522803d005e017c00988a7002e02341c2409f802a004c017805f013e2f4a052c8bb0a9a06c445d875902462f6a046c73d19b60344504897710a2033c08c4017916a004c00a8815102e1fdc3e685b517562fcc35e865b002e070a01ec02f115e2f4c01881b7011a14c400a80310e7a004c01e8a270cd2306445c88a90f6e203c0328389076a125c26b808f8d721fea046c08d0062005439e801311762f1c22e888d114e034c27e88ad09d22f1c009888d114e005445884a5071612240478bdb115233cc3be84590e4a1bfa046c0a50062004c48b803d11721edc3ea808c814b00c400a802f00be004c04fc1b710fe22ec4c5810e813b005445a89370f8e030c5d382e517ad00f600a8a73116900c600a803d005f02940188013005e248c23188b9194e256404e8015013e1dac07e82eb092203aa04fc031115500be04e802f0062005445a809f115628540bf8671182215b462888b5002a25cc3e281851c79029605289230062005404e876b0dd61a7445a8677005e18a445582e30df211f42d7895908c5029604e88b50cee00540188a15013f0e04455409d82b600c601880f3023e00bc45a8629002a004c0188463036e248c65382eb015e03cc1a8875d02a2045437683ff13b61b3407e85cb0cee369445388a917aa2fcc0ee81e7016e12cc6058b750412097c04f81db001901964d3880e8063004c23180150062027403288b906021edc1658491012e1bf4384409d8062118c3b988b880cb03cc018802f116a004c23181b7096a229c45c88ad06021edc1ba80650a3e025c3cf8913115209b43a9829903ba10da032c7b70026118c0db80150eca203a018c8b5002a03cc33b80d50026029404e80f308c600bc44f88b50cee005468688b50cee10cc3758629096a00542e588a7144e14cc292803103ba079c0328ce3001a130c04f83ff1cad019600980ef00c900c645a8629002a02dc33b873d1106) (ReplayFast.packedGroup 6 0x28e4001408b8942000a043c695000502162f08002810707cc00140818c82000a03fc417000501e6234800280ef1a9c001406b8832000a030c5e50005017e2f6800280ab170c001404f8b82000a023c91f000500de1e7800280631a6c00140298e6a000a00fc40f0005005620980028027191400140118e72000a007c013096a22ec00888ab08c6003c43f8015003e00a42ca88b88053000c72a85bf0e7218d43058be90bfe18046718029085a129c0738a2304f60ce46664029800618d439c841314022894121401f800622ac007887f1caa16fc39c84b50b2a22e431a83d1113222a401b856308b100560018013002222ac45d8463001e21fc2df8739003e00544568031117236fc023804f115238540148933007a1c3c33489530a820f0c006864b04d5013e0018e550b7e1ce418f80370e661a1c25587e100a9011e45c8633115622ec3e08c7d0d721bd456b88a91c2a19f433683628063000c2df8739079e011c3f08c4b1999007e00188ab08c6003c43f8e550b7e1ce400f88b90c3222a401b868714021f84456850102f6254c00681f50452195c3588458803f000c07a8e550b7e1ce41e788e3008e1f840fa84cd094e039c625800d19c607bc26e80b1150e05ec0bc8588802322ec0098e5508c6013c00883bd056a22e40b880030cfe1ce4018887f05b20d4472a80f7115a28ec4eb81ff0c0a06a400f800c8023000c39c801106a2017c0db8083003e00341148d451152018454f88b880c31bf4030405f80061ce4008803110fe395402f84131402251c54d405f800622c42b2875d0b7e22b4216857d0d7217fc10b86351171013e0018739002222c400a846a808f000c72a85bf0e7218d41e8874d079e10b43f0852f189628c405e80df1302146c22c403d8a3e244c491403780061ce42548dc88063000c0ae834f009d004e00988ba80530b8c1f48185071a166a009c01b10ca229c00988ab0fda00a401880a3115200dc45c8b051246069201bc32909cd00c63f680308053000c4558739072e01dc051817b104222a42a08953070201aa009c013008e00f4245802910fe00dc45c867f0c5e237c0b388a88053000c24585bf0e7218e451c8355089a18f401481f319c632bc1638349028a1164122816e807b000c2d185bf007a21fc01b88b90cfe0b6431780f7115a28ec31b818703ba1ae4725403d86aa00f41c1852b01422b4c45c403d800611341aa86390b4616fc01e842d0bfe182c06088b8808f004c5ec875d008e06dc02f8383142a1a2433f867511722b4462887b70a3e3a5c6c7405f80061ce465389230e1e1bb416387011a6a15043948caf08321164216805f0c6a28c202fc0031a6a150439c82c7036e22e46a78a9f0b4e22a42c581791b29011e593800309de22c42538a230eae1ce465387010df6147c2a88459184a22a43fa8b58807b000c1aa8ca70352099c0868b5f15be03841108c468027000c0098015006206dc245803d006e01fc02f873114461fd44548b85122619a428f86cd0b52338c1f881f5008d017e00185a30b7e1ce402f86870fc2011c0fa8caf0e65011e00185bf0e7217ac7368dd3096e17ec092403d800618e40e782f906aa09743c783fa80631e4400ac003140228ec25081f519c6090a009c00317b2229c3ae804710fe01dc009803d117202dc03f8079002a0c543988a230fea22a406a837b074212cc33e866d006101e6001873903ea07f46718caf001a0b1c0a284c50d0e116428f891300f222a200ac0030026229c023803d00fe22b45ec887f1172005445880b71b8e16fc39c80810a0e0b1c671810311521554334866b144e022c1c48533199232b2040c003114e21fc05b875d0b7e1ce434385eb1cda374c32880811152035418b837b074212cc33e80308103000c2df87e10e7215540a78caf0bf21cca03fc003036e1ce4653892302a2088c4a982eb08ea353c2d34077800616fc39c84ef1162129c5118077023a22a43fa8ccc80ef000c2df8a010c6e1d340964047800616fc31c8a39039e0be41aa8a4f04ba088410e80471c0601dc671800d01ba043202fc0030e720fc429b84a9025d00a600185bf0e7200a202ac00d024e195c22c40458cfe0e0c50a401580061ce4253814b0eae00540a288a90a6e116463782930fe900f600187b70c6a0f3c180828b0e0900560018739094e052c6d988a90fea005201bc0030b7e18d42d1860b0bc61a8c30085ff0d1601cc185816d045a10b42c08dd6805317a420c83a280432a7c43f88a9002f0edc0744015800616fc39c8ccc8027000c6fb86871401002e2e680038016005c00a80031c5a0212005c09d115e22ac00580a50026005c00a802111761ed436288a9117200a401b899f116100de00a88b5189e10946524029804222ec39b8017002239d2010c0171cea005c00184cd155e00f2008c0fb06a2322407382e119062d3a005c8ab014a00440058021002a22d445386c516a222e2010c0170e6e229c27788b10f22005c00a873d046a02e4454400b8026004439b80a5002e005445a8917114e1b1443f800b09de22e417c88b1094e00841748d0b066210cc10483890c92096c30f8105028500862538013002a036c08e80cd11521f0c6714011814a005c00a8003116a22ec29580af0a0213bc45688b1114e22e401082370c522abc51388a90ce21a0c0088b890c26)) (q (ReplayFast.packedGroup 6 0x14c44538bd91832289c454866900560c4201dc0171176003c45785311592003c14a88ab115e14c401d8a270cd2011a01dc1b317a5005e01d801700ee003c45788a71176021445587ed17a6256405188a9014214ec2a580e9024e1162050c29105d6088c36840938c160ca401b8726810b21fc03b848b010a024c04fc8b901e2027c04340938cfe18bc46f81731151021603b81b10916168c0f280850b5206c4245857f04b218443c483ca810b048c29d854b01d21164325828d024900ee01d8077010a003c45788ab0fda229c45d8bd3016a014c3ae895909221d4c514855f0566169a042c08500ee040c00b800f024622bc45d887f0096024c45c862f05b2061c35c8b4b0621024e08187b70596124418e814b0959021600b80770096040c04e80f517b2003c45788a7117621fc3ae809311520e8445c84b30172082c5048977018622c45ff80d9083615ac042409d8f6e124418080370e19024e00788af09d202844584017802e00ea043c5a30246182c194839080df24d446640539c2a376a025c00f17dd00661d98018802f01dc0298017001e22bc09188ab0fda229c45d84ff10ca028c454817d0e4a05043fa401780ee014c04e8423013e22ec00b88b90682122c17c809300961e22029c07700a6003c457813111561fb427f8865016a06e401b804d092201bc2048b2504ad014e02988a711522f6400788af09d202e44584053815601dc5ec8087036204c445d80af00a60c42057c75d089236043db82b6815701dc0d8846301c21fd41aa804d03c60754048809481430a4407b401f803e017a04fc60b07620c2c351409d8b46190c0974087801e22ba015c10301ee00ac1928272810b03b4050882e808f003c0dc82f9008e068203bc00f156100ee007803a80a7048c081812c808f01b4150402b8eae048c081842b191e043a007c00f0056011c08380fd0f21011e72a8463002212a429e8d1d02ce0c8c03b800c8057003c2318011024600ac2d1804707a6077c0f683f103e2068c1188958808f014c015800f01fa10b40238085013a153c22c8123010e12da04ec00f002207ac042c0fd0056003c0e6804703ce22e4029842d0b46118c0088123095214f40b38077013a1e0c04281f7001a074c30486b9034e21fa04ec123026901de06281d0808f00ac00780fd00a610b42d18123026217fc3258047018e047c03b8458808f00ac2d1800f024604c404e805301fa10b4082821d195e004429e804680a7118c00781230056168c0728053094e03340088ccd0156027c3fa80af0a9e1164043864b0cce04640eb8357001a02f41404119824604c408c827e815f004464a80af018d039625380110a7a16040f8870112a60394550405388c60714029402b801e05840158107814a0eaa028c0d70022131442c805104f500ae055800f02c2056c095842d020e007445c809f115600ac34f81f4805700ac4d4410788c6151406b801d091a00440918131020e02940948119099e03aa083c13108c6004422b82c7001a054c10e8083020d04ae231800f091a151400881230eae129c666870103de0c941d580a50aea1474072c4dd01ca04aa0b0ce75001e05bc0f481fc8157003c23181fb0b5602ac0db814383da077a09ac5d903a6058207ec00f002a040c09a814304ca1162029c1230206014c07e40ab801e07ec2d180ab0f2107ee00783d9135239d40f481fb03fb129c08ec8a7023a22a2083c68f0572041a0fdc00f07de39d40b7c463094e03340b7409f813e003a0fcc553031107d65a38a5482df048c3ab85c6825f08840974125824a040c0b741f3836e07920f8c011095225040b680cd001907b61f885370b51079624583b70cbd058609185d9187217fa055c0fd02c2005405580a4839b177c0f240ab895225340b38027039a1fd4055415b82c2056c09a808708b107ae0528782813f06941d581a502c21e42045c09f011611620f4c2c10181079e45c8dc71b89000e10d800283cb0b6c001400b801613da0f1c1ed000507862f8800283bf277c00141dd887e000a0d5c1ab0005076e13b8002822f045c00141d987ba000a0e8cd990005073e5ef8002838f19e400141c5889a000a0e1c579000507064be8002837f249400141bd83fa000a0dcc1cf000506ce0fc8002835f142c00141ad8caa000a0d3c45f000506965f180028343179c001419d8a6a000a0cdc2710005064e28a8002831f07d4001418b8486000a0c4c3e5000505fe6ad800282eb1044001416d8daa000a07fc0ff000505a6279800282cf0a8c00141619402000a0aec4b90005056e6fb800282af13b400141538382000a0a7cdd70005052e25880028293002c12341458fbe000a0a1c49b0005050652e8002827b15a4001413b944a000a09bcd77000504d66c48002826318e4001412f92ca000a094ca0f0005048e2df8002823f301400141199456000a08ac1d10005043e2718002820b303c00141038c6e000a07eca3b000503de528800281e734d400140f18c6a000a077cb35000503ae66c800281d31a1c00140e183f6000a06fc00b08c9016602c800281bb2fec00140db8d5a000a06bc541000503566a0800281a306f400140cf8bba000a066ca230005031e6e980028183370400140bf8cde000a05bc657000502c66158002815f236c00140a5973a000a050c00b0b79027e42e8002813b) (ReplayFast.packedGroup 6 0x1a443f402982be1b0a013c00f0e2a1d8c15883ae8047318c0384013865200dc0408491033a067c2bf85ee801704cc49d400391560006009800108c605c40098001000622ec24580388007004c23180010916000c456800b0046012c1db8b990695008e24583550046009c3cc8788804f003c1aa8003115a186c0db848b01520fea011c00f06aa229c245873f05f206e416b88a9062e0d540db848b00f5002e4538003115a122c45c800b10fe11e427888b1061a06d4331400b836e08dc0a483070016008a010c7a11161002e183848b00061e2424b81cf0e161e743d840018026008400784630016004c000806f00021d7411b8003115a01dc44f88a900520dec27880268053003c11b8077000622b459e838909e2278c0144001800222e43db838f000622b41a5800f114e08443db875d036e1cfc01a85a90a3e010a000c00f0eba06dc39f88b90602000401787f08003003c01b87b7046e012c453880f00ca0ed40158000805f00dc3db838907762b843c5802b892e023a010c1db1175002e010802b01ea003c001842f001500ae0108003099a21a2013c00f0eba1b0439f84d7175e31446598b6d02d6173a010c01311620084015801303b6009c45d402b801e004c458802110fe00ac45d802f036e346c1c4861e805f003c009802b11761d74001842f10ca2cf45d784ff0712157c45784a71126136c69f896306da0472013c00f0cfe1d743d58b3d175e289c16682df02d614243e88e988043003c001887f085e22e40a4801d11761d74013802105e60e0c3b8851f0a6222bc00884a713da28546d988450cd2029c4bf805709b500863db81b1004222bc183802f0a1a229a017c01d11761edc0b188a9005e0f2a010c011094e248c6d985a9004215d402a8083029d009e007887f11720c1c0a48037037225fc231891701f6310401387930022071a014c00f03520d4401f4027801e000c1aa88b902920c1c0dc80db006e09540368364804300444a2401980aa063c0304017823612ec00640138f22000e00181db00262ac400180171ce9004e5588003002a099400985ab005202943be4013801e0084009813d00310086001817703b5005e00a8029094e03040e0875b0a7a153c00b84590e6603440138c4a803301dc45c4013802a000c04087b3006212fc0758b61002d000e45d8463008a011c0108171001e0124010848b036e006400188af0a6220ec453887f009600040f983b70d72217c1fc866302f21842001c00f004206dc00c801306aa000a024c00f009e019a023c00f0042077445c8615096a122c02381e10042006423f883a808f003c09e887e808b118c01081b70032012403180448007013458e8003008d011602281b300ee17dc1564077801e21fc06988a680c712d40248021003201140f04049801e0084031804900cf10c445c802100320b2c248808115ce1a44288855c8093008445c82cb09221edc024406383ba22e2024caeb012e0122027c0210191012650e819c8077013c045402d802a00b2010ce75004222ea016c0810385008623180191562129c066802106a201243ad80e718960232010c00f0382129c09e8015004211b40088ce302da012a010c0110a561d74568876d19c60e0c334818f01b9006645d801908c600b403381b1091600ec03c8063004222e403b83510fa60d0203bc48b046e012c1db807680f3122c16584910102101c6dc40678042019c00788b900df0b643d540678eba0b2c24887b701021a4404b870300af157c02b4063915e329c49180f2805b003c00c84630042187403180671c0200b4245875d001e00b42458351036222e445886c10d520e245d783f30abe0b2430886f701c611f40868181028e169a033c8a7001e00640318463004208dc00086b900ce122c0d8804b01420edc04c866280cf003c06988b8804301bc03388b9004201bc03381b1001e22e4360867f0c2a346c48b889480df06cc43f4067859612443db853b10ae21fa031c0810139006623184f9003101261a8875b01ce2b74024828f1b51010e007861d15a20a14513403f87e60bbc1178610803322ec031800f007e0d4400c8237035222bc0088015194e330c07986fb0086043408983790aa2297c0248067029900fe00c8237115e012c0d48011002a329c0e084c701e61bec39884ab0aa2116404a8d8b021601243d4401983520064195835102aa004400a8ca7098e330c021810d02261cc465780e3009237ac1128ae1068900660d4803f117219fc43f8019038a34c40374019801e185433f887f00260d540268019032a0b2456f815900f100fe0d48081007e22240088015194e035409d818a807f003c0408355009a39f4183803e80c706a44578011002a329c0d7817f00c61bec255808b835a022a03ccb8d001d007e0dc801300f2007a043c5a102e9012e00788a710d621fa00bc04f08b1003e00b804b001e22bc558894f02ae0c4203fc8bb052a22aa03bc4e9173222c202fc07f037a017a01dc3f10a7616a200bc077002e00ec042c3d3007100ee0078077002e007401d8658808f0244065403b80ee076c00b403980521df43bf8539014900ae5e3819a802f005c03b88a7117600ac01c88ab0fda2c1445c80f10126021a01cc09f0916168c00788af0a62306445483b7107600e471481e48057005c00788af117600ec4a7800f115e))) (q (q (ReplayFast.packedGroup 5 0x3c0058ca70006001445c801d054a077421780150c3a02f4062873f04a20034456856d18a200bc4538c4f1162109c0188e731212332c0c18389006a0ca42d0837503da134422c403595a214cc65b403188c6003c6538c51002200dc0c780df03b21d74043402f88c60004007800b018a000c00a84cb017a003411b8ca7065601f40258037031e09a405b80ef046620dc01840158006005401a8463000a007445c800b194e000c00c82dd06fa001400183e912d2060c015c3d302850066002854503110056231800b194e000c00a8017854a22ec4dd8034802b118c0058003017a031400888b910fe00bc0a4800d006e0062005c00f08c6001400882c7001608dc00b801d091a15140ef80f301ae27b426184c50d9a276c00a83d30c9a003403580c70e52029403081cb0392199c34c82c500e601d4302834d093a040413e4017801600ac00b800f00060b8c39f800512460a941f0861d07d2057c692851f117626ec0bd80270ee1005e001800b00561bac11b84b5002e00b62ca88ba80570014001802b12460a9400780050a86248c28f88b900160044163800304a211640bd86510652185c2b6803d140e0e9c45486f5114d00560008357002900ae008800513da22e40ee87448017002c43f800f08c600142a28011058e130c063801d1172077c1e984c50d9a0294035848d01ae00344f68003010608642a386991636172413a82dd168e022200bc463001e001400882c701e6254c06b89db0c9a064c006400b801600d4001400b8006002c2318005117600bc0518b051152248c4ac82ea801721fc00288b900220b1c0a4802b00150056231801112a627b4028400b88c600440e181b9038e031a002c0390016005c00282d9111e000a002c005117614044568463034a004400a81af022e033c27a400b8072000c0058e251172001445d855302b9002e45c8005005a22ec0b48005001622ea01cc463001e21fc09e8790806b0e7c231402d800a07e445d4017800a22ec2318e791ce90016231800f005a1cfc30a80050166329c295800303220e041f1850107d21dd417382d30dde19f4336813f0fae143c0b28aad0ac2200a002c02d000a000c171801707022a0a00bc00f005a000c25a89050f22004400a80f302fe1bec2a884ab00761162002c76b0056003c01686150006003c231802d0dd621fc09e833d01462c1440d88a9032e001400b8d51049202b404d82fb00b6154424c8ada802f118c00884a713da033437d8551002e1162018c111053500b6231800100620314653852b11721e4409b802d0cd20bd2015c00108c600ac455403191721e440bf8081035500be00084630057) (ReplayFast.packedGroup 4 0x4c006401d88c60ca401b82f10339004e005800f002222e400e83290e7e094443f861d0056318c454801f0ec6306421287710032147c4588013033100ae005800f0642063c13482910dea03bc15286b9041216e42f9401d80020014029807f0521003645c800d003a00964a7800a803f002c007873f18c622a461a876301bd00663d38462802b118c0a4840906a603fc084800c8013001445c8207002a004400c800910fe229c45c8329006e11e400f849101021c0a004c0050012000c45d8053052a1fd43734019803206f40064019802a004445c8019001a0074010c87f114e007e45c8479065222b42788020803b00dc040805e8033000400284630022000c029807f001a256402e8223028a0aca00ac005117200dc0a481b90812036c0088015001a0c6402c87070652006400e801f017e116200ec005001e01b420f829b08aa00ca00cc005001e118c2298457083e1a5c02681be802b118c00781b9008200941b2825680230014558400b915e00160078463000a00442a28003003a005430e800b194e00641be8a8b030606140c6802b001e0b8c00286c1041e1bdc379847d08c2169c5de8bb08023118c007800b017a0314006801500060074171861d194e12d415288bb005a0fa4582818f030a229c08a859b041e0044043401d88c6)) (q (ReplayFast.packedGroup 3 0xc5588959000e04e4236830d0142169c02588a901ce006449984dd085e110421e866901610006002800108c622ec0018007156208dc034833d002e06e405189591152028414882b3028a046c07c4007800a22e41038003000e004c00280031562002445c800d003a0092003c0010fda001400480031562003445c801d000e0ca400a80051562008200ac00501b60c6402c400d80020014231805300fe048408d895901760acc0a84009800a22e41038009001a000c009c0050016003c2478ddb156222e4009842f115a00642db401388c6002c19481bb061a0c42006c0010fda002600288b9040e22e400480150006) (q (ReplayFast.packedGroup 2 0x1c30a8ab10dd622ec000887f1b7e0034004848f0cfe2a2c0148de48013002445884e900150036007800b000221fc45d8003000e185439f8139054a2c144a88b6d113a34946e18185004d00260058463000a000c5588007027211b41868af70012147c1598023035a0a4407c81448013002c0028463001e) (ReplayFast.packedGroup 0 0x70006001400880850001001609c800a80030014007801b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479468 : (runProg 6 (evenMask 217) (s2479468,get4 s2479468 0) p2479468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h44 h58 h60 h64 h90 h94 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479468 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z912 u90 90),Z1724,Z2642⟩,⟨⟨(R u7 Z341 7),Z3982,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1080,Z2025,Z2769⟩,⟨⟨Z578,Z4143,Z578,Z578⟩,Z1223,(R u60 (R u44 Z2240 44) 60),Z2904⟩,⟨Z754,Z1516,Z2420,(R (R Z3208 u94 94) u125 125)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,Z950,(R Z1761 u97 97),(R u60 Z2658 60)⟩,⟨⟨(R u1 Z392 1),Z4013,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1128 u94 94),(R u57 Z2067 57),Z2793⟩,⟨Z631,(R u121 Z1276 121),Z2332,(R u121 Z2932 121)⟩,⟨Z790,Z1566,Z2475,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z181,Z3750,Z181,Z181⟩,(R (R Z996 u28 28) u148 148),Z1850,Z2685⟩,⟨⟨Z477,Z4038,Z477,Z477⟩,(R u71 Z1172 71),(R Z2164 u108 108),Z2811⟩,⟨(R Z676 u142 142),Z1387,Z2365,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u1 Z814 1),Z1589,(R u121 Z2519 121),(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z292,Z3939,Z292,Z292⟩,(R Z1044 u5 5),(R u37 Z1908 37),(R u101 Z2736 101)⟩,⟨⟨Z523,Z4077,Z523,Z523⟩,Z1199,(R Z2221 u108 108),Z2850⟩,⟨(R u7 Z714 7),(R Z1470 u157 157),Z2383,(R u57 Z3111 57)⟩,⟨Z868,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2579,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,Z1732,Z2646⟩,⟨⟨(R u71 Z361 71),Z3990,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1099 u150 150),(R Z2033 u39 39),Z2773⟩,⟨⟨Z593,Z4153,Z593,Z593⟩,Z1227,(R u37 Z2278 37),Z2909⟩,⟨Z768,Z1553,(R Z2432 u103 103),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,Z958,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u60 Z2662 60)⟩,⟨⟨(R u65 Z418 65),(R (R Z4018 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1139 7),(R u121 Z2096 121),Z2797⟩,⟨Z644,(R Z1282 u90 90),Z2343,(R u121 Z2937 121)⟩,⟨Z796,Z1572,(R Z2484 u108 108),Z3294⟩⟩,⟨⟨⟨Z185,Z3756,Z185,Z185⟩,Z1008,Z1867,(R Z2694 u124 124)⟩,⟨⟨(R Z487 u90 90),Z4048,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1182,Z2168,(R Z2829 u39 39)⟩,⟨Z687,Z1391,Z2369,(R u57 Z3012 57)⟩,⟨(R u65 Z840 65),Z1594,(R u121 Z2532 121),Z3321⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3948,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1054,(R u101 Z1932 101),Z2753⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,Z1203,(R u60 (R u44 Z2226 44) 60),(R Z2858 u103 103)⟩,⟨(R u7 Z723 7),Z1490,Z2392,(R u57 Z3118 57)⟩,⟨Z883,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2591,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3598,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,Z1751,Z2650⟩,⟨⟨(R u71 Z365 71),Z3997,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1112,Z2054,Z2781⟩,⟨⟨(R Z597 u108 108),Z4158,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1233,(R u101 Z2304 101),(R u57 Z2920 57)⟩,⟨Z774,Z1557,Z2439,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z153,Z3666,Z153,Z153⟩,(R Z967 u67 67),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2666⟩,⟨⟨Z436,(R (R Z4026 u26 26) u90 90),Z436,Z436⟩,(R u7 Z1149 7),(R u121 Z2109 121),Z2801⟩,⟨(R Z651 u69 69),(R (R Z1364 u28 28) u155 155),Z2348,(R u121 Z2944 121)⟩,⟨Z800,Z1580,Z2488,Z3304⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3816,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1014,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2700⟩,⟨⟨Z499,Z4059,Z499,Z499⟩,Z1189,Z2185,Z2834⟩,⟨(R Z701 u94 94),Z1426,Z2373,(R u121 Z3036 121)⟩,⟨(R u65 Z849 65),Z1600,Z2548,Z3328⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3960,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1062,(R u101 Z1936 101),Z2758⟩,⟨⟨(R Z541 u67 67),Z4112,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1212,(R u60 (R u44 Z2231 44) 60),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z739 71),(R (R Z1498 u94 94) u125 125),(R Z2404 u39 39),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z891,Z1650,(R Z2615 u179 179),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3604,(R u65 Z62 65),(R u65 Z62 65)⟩,Z944,Z1755,Z2654⟩,⟨⟨(R u71 Z369 71),Z4005,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1124 u94 94),(R Z2058 u103 103),Z2788⟩,⟨(R Z621 u5 5),(R u57 Z1250 57),(R u101 Z2317 101),(R u57 Z2926 57)⟩,⟨Z780,Z1562,Z2463,Z3257⟩⟩,⟨⟨⟨Z161,Z3690,Z161,Z161⟩,Z971,Z1825,Z2677⟩,⟨⟨(R Z466 u26 26),(R (R Z4030 u26 26) u90 90),(R Z466 u26 26),(R Z466 u26 26)⟩,(R u71 Z1165 71),Z2148,Z2806⟩,⟨Z664,Z1369,Z2358,(R u121 Z2980 121)⟩,⟨Z804,Z1584,(R u57 Z2499 57),(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z285,Z3825,Z285,Z285⟩,Z1020,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2716 37)⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,Z1195,(R Z2217 u108 108),Z2841⟩,⟨Z705,(R (R Z1444 u90 90) u124 124),Z2377,(R u121 Z3040 121)⟩,⟨(R u65 Z856 65),Z1606,(R (R Z2565 u58 58) u178 178),Z3382⟩⟩,⟨⟨⟨Z334,Z3976,Z334,Z334⟩,(R Z1072 u69 69),(R u101 Z1940 101),Z2765⟩,⟨⟨Z573,Z4136,Z573,Z573⟩,Z1219,(R u60 (R u44 Z2235 44) 60),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 Z746 71),Z1509,Z2412,Z3201⟩,⟨Z903,(R Z1656 u94 94),Z2625,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z914 u90 90),Z1726,Z2643⟩,⟨⟨(R u7 Z342 7),Z3983,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1087,Z2028,Z2770⟩,⟨⟨Z580,Z4145,Z580,Z580⟩,Z1224,(R u60 (R u44 Z2242 44) 60),Z2906⟩,⟨Z758,Z1520,Z2421,(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,Z952,(R Z1763 u97 97),Z2659⟩,⟨⟨(R u1 Z398 1),Z4015,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1132 7),(R u57 Z2070 57),Z2794⟩,⟨Z635,(R u121 Z1277 121),Z2335,(R u121 Z2933 121)⟩,⟨Z791,Z1568,Z2476,(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z182,Z3752,Z182,Z182⟩,Z997,Z1857,Z2686⟩,⟨⟨Z479,Z4041,Z479,Z479⟩,(R u71 Z1174 71),(R Z2165 u108 108),Z2813⟩,⟨(R Z678 u142 142),Z1388,Z2366,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u1 Z817 1),Z1590,(R u121 Z2523 121),Z3317⟩⟩,⟨⟨⟨Z293,Z3940,Z293,Z293⟩,(R Z1046 u5 5),(R u37 Z1910 37),(R u101 Z2742 101)⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,Z1200,Z2222,(R Z2855 u103 103)⟩,⟨(R u7 Z716 7),(R Z1473 u157 157),Z2385,(R u57 Z3112 57)⟩,⟨Z876,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2588,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,Z919,(R Z1734 u33 33),Z2647⟩,⟨⟨(R u71 Z362 71),Z3993,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1102 u150 150),Z2048,Z2776⟩,⟨⟨(R Z594 u108 108),Z4154,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1228,(R u37 Z2284 37),Z2910⟩,⟨Z770,Z1554,(R Z2434 u103 103),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,Z961,Z1799,Z2663⟩,⟨⟨(R u65 Z421 65),(R (R Z4019 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1145 7),(R u121 Z2100 121),Z2798⟩,⟨(R Z646 u69 69),Z1341,Z2345,(R u121 Z2938 121)⟩,⟨Z797,Z1574,Z2485,Z3298⟩⟩,⟨⟨⟨Z186,Z3757,Z186,Z186⟩,Z1009,(R Z1868 u108 108),(R Z2697 u124 124)⟩,⟨⟨(R Z491 u90 90),Z4053,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1184,(R Z2169 u108 108),(R Z2830 u39 39)⟩,⟨Z693,Z1392,Z2370,(R u57 Z3013 57)⟩,⟨(R u65 Z843 65),Z1595,(R Z2537 u97 97),Z3322⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3951,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1056,(R u101 Z1933 101),Z2754⟩,⟨⟨Z535,Z4108,Z535,Z535⟩,Z1205,(R u44 Z2227 44),Z2859⟩,⟨(R u7 Z725 7),(R (R Z1495 u94 94) u125 125),Z2394,Z3158⟩,⟨(R Z885 u26 26),Z1637,Z2592,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3599,(R u1 Z39 1),(R u1 Z39 1)⟩,Z935,Z1752,Z2651⟩,⟨⟨(R u71 Z366 71),Z3998,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1115,Z2055,Z2783⟩,⟨⟨(R Z598 u108 108),Z4160,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1234,(R u101 Z2307 101),(R u57 Z2922 57)⟩,⟨Z775,Z1558,Z2444,Z3245⟩⟩,⟨⟨⟨Z155,Z3668,Z155,Z155⟩,(R Z968 u67 67),Z1818,(R u60 Z2667 60)⟩,⟨⟨Z440,(R (R Z4027 u26 26) u90 90),Z440,Z440⟩,(R u71 Z1158 71),(R Z2112 u97 97),Z2802⟩,⟨Z652,(R (R Z1365 u28 28) u155 155),Z2349,(R (R u121 Z2945 121) u125 125)⟩,⟨Z801,Z1581,(R u57 Z2490 57),Z3305⟩⟩,⟨⟨⟨Z247,Z3820,Z247,Z247⟩,Z1017,(R u101 Z1891 101),(R u37 Z2703 37)⟩,⟨⟨Z503,Z4061,Z503,Z503⟩,Z1191,Z2188,Z2836⟩,⟨(R Z702 u94 94),Z1428,Z2374,(R u121 Z3037 121)⟩,⟨(R u65 Z851 65),Z1603,Z2560,Z3353⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3961,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1064,(R u101 Z1937 101),Z2760⟩,⟨⟨(R Z545 u67 67),Z4113,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1213,(R u44 Z2232 44),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z740 71),Z1502,(R Z2408 u39 39),(R (R Z3183 u58 58) u190 190)⟩,⟨Z894,(R Z1653 u94 94),(R Z2616 u179 179),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3610,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,Z1757,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z370 71),Z4009,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1125,(R Z2059 u103 103),Z2790⟩,⟨(R Z625 u5 5),(R u57 Z1251 57),(R u101 Z2320 101),(R u57 Z2927 57)⟩,⟨Z785,Z1563,Z2464,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3691,(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z992 u28 28) u148 148),Z1831,Z2679⟩,⟨⟨Z467,(R (R Z4032 u26 26) u90 90),Z467,Z467⟩,(R u71 Z1167 71),Z2152,Z2807⟩,⟨Z668,Z1378,Z2359,(R (R Z2998 u90 90) u124 124)⟩,⟨Z805,Z1585,(R u57 Z2503 57),(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z287,Z3854,Z287,Z287⟩,Z1021,Z1905,(R Z2722 u181 181)⟩,⟨⟨(R Z515 u3 3),Z4072,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1196,(R Z2218 u108 108),Z2843⟩,⟨(R u7 Z707 7),(R (R Z1446 u90 90) u124 124),Z2379,(R u121 Z3041 121)⟩,⟨Z859,Z1608,(R (R Z2567 u58 58) u178 178),Z3384⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3978,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1073 u69 69),Z1957,Z2766⟩,⟨⟨Z574,Z4138,Z574,Z574⟩,Z1220,(R u44 Z2236 44),Z2888⟩,⟨(R u71 Z748 71),Z1510,Z2414,(R Z3205 u125 125)⟩,⟨Z906,Z1657,Z2630,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3522,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z915 u90 90),Z1728,Z2644⟩,⟨⟨(R u7 Z343 7),Z3984,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1091,Z2030,Z2771⟩,⟨⟨Z583,Z4146,Z583,Z583⟩,Z1225,(R u60 (R u44 Z2243 44) 60),Z2907⟩,⟨Z761,(R Z1521 u26 26),Z2427,Z3211⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,Z1765,Z2660⟩,⟨⟨(R Z410 u137 137),Z4016,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1135 7),(R u57 Z2074 57),Z2795⟩,⟨Z637,(R u121 Z1279 121),Z2339,(R u121 Z2934 121)⟩,⟨Z794,Z1569,(R Z2482 u108 108),Z3292⟩⟩,⟨⟨⟨Z183,Z3753,Z183,Z183⟩,Z999,(R Z1865 u108 108),Z2689⟩,⟨⟨Z481,Z4042,Z481,Z481⟩,(R u71 Z1175 71),(R Z2166 u108 108),Z2815⟩,⟨Z682,Z1389,Z2367,(R u57 Z3010 57)⟩,⟨(R u1 Z821 1),Z1591,(R u121 Z2525 121),Z3318⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z3942 u26 26) u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1050,(R u37 Z1913 37),(R u101 Z2745 101)⟩,⟨⟨Z526,Z4105,Z526,Z526⟩,Z1201,(R u44 Z2224 44),(R Z2856 u103 103)⟩,⟨(R u7 Z719 7),Z1485,Z2388,(R u57 Z3116 57)⟩,⟨Z877,(R (R Z1630 u64 64) u160 160),Z2589,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3548,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z922,Z1749,Z2648⟩,⟨⟨(R u71 Z363 71),Z3994,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1103,Z2051,Z2778⟩,⟨⟨(R Z595 u108 108),Z4156,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1230,(R u37 Z2285 37),Z2911⟩,⟨Z772,Z1555,Z2435,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,(R Z964 u67 67),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u60 Z2664 60)⟩,⟨⟨(R u65 Z422 65),(R (R Z4022 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1146 7),(R u121 Z2102 121),Z2799⟩,⟨(R Z647 u69 69),(R (R Z1362 u28 28) u155 155),Z2346,(R u121 Z2942 121)⟩,⟨Z798,Z1577,(R Z2486 u108 108),Z3299⟩⟩,⟨⟨⟨Z187,Z3769,Z187,Z187⟩,Z1010,(R Z1869 u108 108),(R Z2698 u124 124)⟩,⟨⟨Z493,Z4056,Z493,Z493⟩,Z1186,Z2170,(R Z2832 u39 39)⟩,⟨(R Z699 u94 94),Z1393,Z2371,(R u57 Z3014 57)⟩,⟨(R u65 Z845 65),Z1597,Z2541,Z3324⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3952,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1058,(R u101 Z1934 101),Z2755⟩,⟨⟨Z538,Z4109,Z538,Z538⟩,Z1209,(R u44 Z2228 44),Z2863⟩,⟨(R Z728 u143 143),(R (R Z1496 u94 94) u125 125),Z2398,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z887,Z1638,Z2593,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3601,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z940 u3 3),Z1753,(R u60 Z2652 60)⟩,⟨⟨(R u71 Z367 71),(R (R Z3999 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1121,Z2056,Z2784⟩,⟨⟨Z599,Z4163,Z599,Z599⟩,Z1235,(R u101 Z2311 101),(R u57 Z2923 57)⟩,⟨Z777,Z1559,Z2450,Z3247⟩⟩,⟨⟨⟨Z158,Z3670,Z158,Z158⟩,(R Z969 u67 67),Z1819,Z2674⟩,⟨⟨Z447,(R (R Z4028 u26 26) u90 90),Z447,Z447⟩,(R u71 Z1161 71),Z2117,Z2803⟩,⟨Z656,(R (R Z1366 u28 28) u155 155),Z2351,(R u121 Z2977 121)⟩,⟨Z802,Z1582,(R u57 Z2493 57),Z3306⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3823,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1018,(R u101 Z1892 101),(R u37 Z2710 37)⟩,⟨⟨Z505,Z4063,Z505,Z505⟩,Z1193,Z2207,Z2837⟩,⟨(R Z703 u94 94),Z1437,Z2375,(R u121 Z3038 121)⟩,⟨(R u65 Z853 65),Z1604,(R (R Z2562 u58 58) u178 178),Z3359⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z3962 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1067,(R u101 Z1938 101),Z2762⟩,⟨⟨Z546,Z4132,Z546,Z546⟩,Z1215,(R u60 (R u44 Z2233 44) 60),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u71 Z742 71),Z1503,Z2409,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z897,(R Z1654 u94 94),(R Z2618 u179 179),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,Z947,Z1758,(R u60 Z2656 60)⟩,⟨⟨Z386,Z4011,Z386,Z386⟩,(R Z1126 u94 94),(R Z2060 u103 103),Z2791⟩,⟨Z626,(R u57 Z1254 57),(R Z2325 u125 125),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z787,Z1564,Z2465,(R Z3259 u125 125)⟩⟩,⟨⟨⟨Z178,Z3696,Z178,Z178⟩,(R (R Z994 u28 28) u148 148),Z1845,Z2680⟩,⟨⟨Z470,(R (R Z4033 u26 26) u90 90),Z470,Z470⟩,(R u71 Z1169 71),Z2160,Z2808⟩,⟨Z671,Z1379,Z2361,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z808,Z1586,(R Z2511 u33 33),(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z290,Z3866,Z290,Z290⟩,Z1022,(R u37 Z1906 37),(R u101 Z2729 101)⟩,⟨⟨Z520,Z4073,Z520,Z520⟩,Z1197,(R Z2219 u108 108),Z2845⟩,⟨(R u7 Z710 7),Z1447,Z2380,(R u57 Z3106 57)⟩,⟨Z864,Z1614,Z2577,Z3385⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3980,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1075 u69 69),Z2011,Z2767⟩,⟨⟨Z575,Z4140,Z575,Z575⟩,Z1221,(R u60 (R u44 Z2237 44) 60),Z2895⟩,⟨(R u71 Z749 71),Z1514,Z2415,(R (R Z3206 u94 94) u125 125)⟩,⟨Z909,(R Z1658 u94 94),Z2639,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z916 u90 90),Z1729,Z2645⟩,⟨⟨(R u7 Z344 7),Z3987,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1094,Z2031,Z2772⟩,⟨⟨Z586,Z4152,Z586,Z586⟩,Z1226,Z2276,Z2908⟩,⟨Z764,(R Z1525 u26 26),(R Z2430 u103 103),Z3225⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,Z1773,(R u60 Z2661 60)⟩,⟨⟨(R u65 Z415 65),(R (R Z4017 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1137 7),(R u121 Z2093 121),Z2796⟩,⟨Z641,(R u121 Z1280 121),Z2341,(R u121 Z2936 121)⟩,⟨Z795,Z1571,(R Z2483 u108 108),Z3293⟩⟩,⟨⟨⟨Z184,Z3754,Z184,Z184⟩,Z1002,(R Z1866 u108 108),Z2692⟩,⟨⟨Z484,Z4046,Z484,Z484⟩,Z1177,(R Z2167 u108 108),Z2824⟩,⟨Z685,Z1390,Z2368,(R u57 Z3011 57)⟩,⟨(R Z833 u145 145),Z1592,(R u121 Z2529 121),Z3319⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3944,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1051,(R u37 Z1914 37),(R Z2748 u125 125)⟩,⟨⟨Z529,Z4106,Z529,Z529⟩,Z1202,(R u44 Z2225 44),(R Z2857 u103 103)⟩,⟨(R u7 Z722 7),Z1487,Z2389,(R u57 Z3117 57)⟩,⟨Z880,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2590,Z3424⟩⟩⟩,⟨⟨⟨⟨Z35,Z3551,Z35,Z35⟩,Z924,Z1750,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z364 71),Z3995,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1109,Z2053,Z2780⟩,⟨⟨(R Z596 u108 108),Z4157,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1231,(R u37 Z2291 37),(R u57 Z2919 57)⟩,⟨Z773,Z1556,(R u44 Z2436 44),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,(R Z966 u67 67),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u60 Z2665 60)⟩,⟨⟨(R u65 Z424 65),(R (R Z4025 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1148 7),(R u121 Z2106 121),Z2800⟩,⟨(R Z649 u69 69),(R (R Z1363 u28 28) u155 155),Z2347,(R u121 Z2943 121)⟩,⟨Z799,Z1579,(R Z2487 u108 108),Z3300⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3811,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1012,(R Z1870 u108 108),(R Z2699 u124 124)⟩,⟨⟨Z496,Z4057,Z496,Z496⟩,Z1187,(R u44 Z2175 44),Z2833⟩,⟨Z700,Z1425,Z2372,(R u57 Z3015 57)⟩,⟨(R u65 Z847 65),Z1598,Z2547,Z3325⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3958,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1060,(R u101 Z1935 101),Z2757⟩,⟨⟨(R Z540 u67 67),Z4110,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1210,(R u60 (R u44 Z2229 44) 60),Z2875⟩,⟨(R u71 Z736 71),(R (R Z1497 u94 94) u125 125),Z2401,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z889 u26 26),Z1641,Z2594,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3602,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z943 u3 3),Z1754,Z2653⟩,⟨⟨(R u71 Z368 71),Z4001,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1123 u94 94),Z2057,Z2786⟩,⟨⟨Z609,Z4167,Z609,Z609⟩,(R u57 Z1248 57),(R u101 Z2313 101),(R u57 Z2925 57)⟩,⟨Z778,Z1560,(R (R Z2459 u64 64) u176 176),Z3256⟩⟩,⟨⟨⟨Z160,Z3689,Z160,Z160⟩,Z970,Z1822,Z2676⟩,⟨⟨Z458,(R (R Z4029 u26 26) u90 90),Z458,Z458⟩,(R u71 Z1163 71),(R (R Z2142 u58 58) u170 170),Z2805⟩,⟨Z662,(R Z1367 u155 155),Z2356,(R u121 Z2978 121)⟩,⟨Z803,Z1583,(R u57 Z2497 57),Z3310⟩⟩,⟨⟨⟨Z284,Z3824,Z284,Z284⟩,Z1019,(R u101 Z1901 101),(R u37 Z2712 37)⟩,⟨⟨Z509,Z4070,Z509,Z509⟩,Z1194,Z2214,Z2839⟩,⟨(R Z704 u94 94),(R (R Z1442 u90 90) u124 124),Z2376,(R u121 Z3039 121)⟩,⟨(R u65 Z854 65),Z1605,(R (R Z2563 u58 58) u178 178),Z3372⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3972,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1070 u69 69),(R u101 Z1939 101),Z2764⟩,⟨⟨Z551,Z4133,Z551,Z551⟩,Z1217,(R u44 Z2234 44),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z745 71),Z1504,Z2411,Z3198⟩,⟨Z902,(R Z1655 u94 94),(R Z2619 u179 179),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,Z948,(R Z1760 u97 97),Z2657⟩,⟨⟨Z387,Z4012,Z387,Z387⟩,(R Z1127 u94 94),(R Z2061 u103 103),Z2792⟩,⟨Z628,(R u121 Z1274 121),Z2329,(R u121 Z2930 121)⟩,⟨Z788,Z1565,Z2470,(R Z3260 u125 125)⟩⟩,⟨⟨⟨Z179,Z3746,Z179,Z179⟩,(R (R Z995 u28 28) u148 148),Z1848,Z2683⟩,⟨⟨Z473,Z4034,Z473,Z473⟩,(R u71 Z1171 71),Z2161,Z2810⟩,⟨(R Z675 u142 142),Z1384,Z2362,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z811,Z1588,(R u121 Z2516 121),(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z291,Z3868,Z291,Z291⟩,Z1023,(R u37 Z1907 37),(R u101 Z2732 101)⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,Z1198,(R Z2220 u108 108),Z2847⟩,⟨(R u7 Z713 7),(R Z1469 u157 157),Z2382,(R u57 Z3110 57)⟩,⟨Z865,Z1620,Z2578,Z3386⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z3981 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1076,Z2023,Z2768⟩,⟨⟨Z577,Z4141,Z577,Z577⟩,Z1222,(R u60 (R u44 Z2239 44) 60),Z2896⟩,⟨(R u71 Z751 71),Z1515,Z2418,(R (R Z3207 u94 94) u125 125)⟩,⟨(R Z911 u90 90),Z1712,Z2641,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479468 ok2479468)
