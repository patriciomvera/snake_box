import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1570206 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 35737416605737) (lf 16846135515) (lf 3178761)) (node (lf 7748434236364146507923) (lf 9224218816401005428890) (lf 15772459235) (lf 3227973)) (node (lf 14966579351) (lf 12953575601) (lf 139104396091565) (lf 3539327)) (node (lf 1035923583082487970) (lf 62128917192781) (lf 7852564565) (lf 1035923583082487970))) (node (node (lf 13221798021) (lf 132503030833297) (lf 68725987057693) (lf 3326231)) (node (lf 10256777044239291965458) (lf 139101174472891) (lf 1892455) (lf 3424597)) (node (lf 53330676293649) (lf 125907840311429) (lf 132507192090855) (lf 1523770)) (node (lf 58827831894059) (lf 5839167571) (lf 16980599019) (lf 58827831894059))) (node (node (lf 9887797121270329483268) (lf 837769598262853778) (lf 1826911) (lf 3260711)) (node (lf 10404368998033204142098) (lf 69823350956079) (lf 6778593321) (lf 3490145)) (node (lf 12013854883) (lf 4899528713) (lf 7584194609) (lf 123159664394326)) (node (lf 130304007577771) (lf 12544308434414017740820) (lf 14020088509751603462204) (lf 130304007577771))) (node (node (lf 2214731785) (lf 1581209) (lf 1008928926708973726) (lf 3359035)) (node (lf 8117414155484147122316) (lf 140200551866551) (lf 62129722662957) (lf 3539315)) (node (lf 125905692598437) (lf 6241787981) (lf 974931) (lf 125905692598437)) (node (lf 7449468967) (lf 1761493) (lf 140203773386943) (lf 7449468967)))) (node (node (node (lf 10872832132) (lf 62126769446953) (lf 14967070875) (lf 3195149)) (node (lf 46731190542357) (lf 35738222026781) (lf 15772442787) (lf 3457353)) (node (lf 35736342749213) (lf 869299194305052832) (lf 130307497500845) (lf 1277980)) (node (lf 2751782921) (lf 62128917192721) (lf 7986798679) (lf 2751782921))) (node (node (lf 40133852209157) (lf 8855301943827497320616) (lf 123709890977949) (lf 3473689)) (node (lf 963870386419859607) (lf 139101174472877) (lf 130857387704518) (lf 3424599)) (node (lf 123705863938193) (lf 1026937276964839556) (lf 140203907735727) (lf 1753174)) (node (lf 102815948431523) (lf 14698586323) (lf 17114816731) (lf 102815948431523))) (node (node (lf 95118293082253) (lf 11437512784544503578646) (lf 53332690001951) (lf 3522857)) (node (lf 102814874558611) (lf 69823216705591) (lf 7181459499) (lf 3424613)) (node (lf 1351717) (lf 5436416009) (lf 132507124990160) (lf 126458870415456)) (node (lf 103915728511141) (lf 14832804037) (lf 139104999932092) (lf 103915728511141))) (node (node (lf 5436219409) (lf 94905178124558541550665770) (lf 12986944728738600452128) (lf 3277117)) (node (lf 2080595991) (lf 140200551833759) (lf 68726792429613) (lf 3219847)) (node (lf 1368103) (lf 5167947789) (lf 811091) (lf 1368103)) (node (lf 12819243183) (lf 1761433) (lf 1148555359906676926) (lf 12819243183)))) (node (node (node (lf 4630585349) (lf 106114751783085) (lf 1810525) (lf 3260687)) (node (lf 954846693886673028) (lf 68723570860061) (lf 7315693605) (lf 3260747)) (node (lf 18143888220177) (lf 46734143692805) (lf 1957999) (lf 109962437656616)) (node (lf 11342766245) (lf 132506252353741) (lf 8523849851) (lf 11342766245))) (node (node (lf 9740205152083120300036) (lf 3691405331) (lf 139103322218701) (lf 3244315)) (node (lf 1261025489527685140) (lf 1564735) (lf 7584145509) (lf 3211615)) (node (lf 2885984291) (lf 179227241136199) (lf 1080995317913796782) (lf 1966192)) (node (lf 1417261) (lf 14698569875) (lf 2072701) (lf 1417261))) (node (node (lf 918828891648401540) (lf 12282388647) (lf 12913288357932669026334) (lf 3178801)) (node (lf 1286173) (lf 96114251522628260181950494) (lf 16040943787) (lf 3285391)) (node (lf 24741763391493) (lf 13490512009) (lf 132507124760752) (lf 138553901154406)) (node (lf 8707709976289488486540) (lf 12617996332616565440534) (lf 69826975096895) (lf 8707709976289488486540))) (node (node (lf 7674638256168252833928) (lf 94905178124557991190806554) (lf 15101321437) (lf 3375425)) (node (lf 6375858207) (lf 35738356260913) (lf 132507057873069) (lf 3441021)) (node (lf 56628540153895) (lf 14832738501) (lf 2056403) (lf 56628540153895)) (node (lf 16040452267) (lf 1843401) (lf 3252619) (lf 16040452267)))) (node (node (node (lf 11074117765) (lf 97318390276241) (lf 68725718605909) (lf 3227925)) (node (lf 30238650343447) (lf 68723570745373) (lf 129757741859012) (lf 3211601)) (node (lf 53330676293661) (lf 125907840344261) (lf 69826438324271) (lf 138549740404776)) (node (lf 32438747504683) (lf 132506252353681) (lf 8523833451) (lf 32438747504683))) (node (node (lf 1155085) (lf 12282388643) (lf 121510330736797) (lf 3522845)) (node (lf 1269787) (lf 69823350956091) (lf 7584145449) (lf 3375457)) (node (lf 11208532131) (lf 15436792007) (lf 1974385) (lf 126456051843126)) (node (lf 90673421238059478307651620) (lf 64327672045589) (lf 14020088513050675347548) (lf 90673421238059478307651620))) (node (node (lf 1433759) (lf 1581239) (lf 140202833862815) (lf 3408183)) (node (lf 121506840682651) (lf 140200686117047) (lf 68727060930667) (lf 3482023)) (node (lf 95119098552483) (lf 1925325) (lf 958547) (lf 95119098552483)) (node (lf 3288719399) (lf 14967038163) (lf 14093884496544902398014) (lf 3288719399))) (node (node (lf 3422740499) (lf 7010609527555859234970) (lf 7181475939) (lf 3506497)) (node (lf 12819112095) (lf 1441187619047702560) (lf 139104396091621) (lf 3383707)) (node (lf 127005338443943) (lf 15906480269) (lf 1728691) (lf 127005338443943)) (node (lf 1450033) (lf 1794139) (lf 3326211) (lf 1450033))))) (node (node (node (node (lf 1204357) (lf 35737416605713) (lf 14832853147) (lf 3227913)) (node (lf 1220629) (lf 9224227823600260169882) (lf 15369789603) (lf 3211591)) (node (lf 14966841503) (lf 12953559217) (lf 132507057627309) (lf 92369177608216)) (node (lf 1035927981531652258) (lf 53331750395921) (lf 8523800679) (lf 1035927981531652258))) (node (node (lf 7231862348606289805445) (lf 132503030800529) (lf 68725718556749) (lf 3375385)) (node (lf 118209782145171) (lf 103916399599773) (lf 7449927719) (lf 3539285)) (node (lf 106113677910173) (lf 954875284611965060) (lf 140203907735787) (lf 1572928)) (node (lf 58827831861283) (lf 6107603027) (lf 16980599003) (lf 58827831861283))) (node (node (lf 9887797121271134789636) (lf 1499191) (lf 53332690034775) (lf 3375401)) (node (lf 10404369013426366930962) (lf 69823350956063) (lf 7583899689) (lf 3514795)) (node (lf 15235080355) (lf 5436416069) (lf 7583965233) (lf 126458199326806)) (node (lf 103915460059301) (lf 12544308438262509764628) (lf 139104127525053) (lf 103915460059301))) (node (node (lf 5435957257) (lf 1384601) (lf 1843297) (lf 3391803)) (node (lf 8117414157133615890572) (lf 140200551866543) (lf 68727060930637) (lf 3252619)) (node (lf 125905424130181) (lf 7315529805) (lf 974899) (lf 125905424130181)) (node (lf 7449600047) (lf 15101255881) (lf 140204511707358) (lf 7449600047)))) (node (node (node (lf 1089541) (lf 62126769446929) (lf 14698569883) (lf 3162383)) (node (lf 46730922074117) (lf 68723839311931) (lf 1053968771944571042) (lf 3162443)) (node (lf 35736342749209) (lf 1613893) (lf 139104127393965) (lf 138548935098396)) (node (lf 26940786647049) (lf 12396716465226405969936) (lf 7986798647) (lf 26940786647049))) (node (node (lf 22541666230281) (lf 8855301943827363070096) (lf 139103053766869) (lf 3490073)) (node (lf 1253401) (lf 139101174472861) (lf 130857387704486) (lf 3473751)) (node (lf 8265006124671624773784) (lf 1630279) (lf 140203773485287) (lf 1835104)) (node (lf 129205167038635) (lf 14295916691) (lf 17114816699) (lf 129205167038635))) (node (node (lf 112711552868493) (lf 11437512780695877238806) (lf 69825498701855) (lf 3260715)) (node (lf 120409073885339) (lf 69823216705567) (lf 109412288176133265261609002) (lf 3359083)) (node (lf 24741763391523) (lf 12101424440460528091144) (lf 132507124990128) (lf 138553498501216)) (node (lf 130303739076749) (lf 990909030104334484) (lf 1139548160517701820) (lf 130303739076749))) (node (node (lf 82209907429036952849055752) (lf 94905178124558541550665754) (lf 1585320401457348640) (lf 3326269)) (node (lf 4228112411) (lf 7084410014100092207262) (lf 68726792233005) (lf 3375485)) (node (lf 30239321546787) (lf 14027432133) (lf 679987) (lf 30239321546787)) (node (lf 16040468655) (lf 1843413) (lf 3187075) (lf 16040468655)))) (node (node (node (lf 4630618117) (lf 132503030849709) (lf 53332555817045) (lf 3293455)) (node (lf 1237015) (lf 35738221912093) (lf 6778560549) (lf 3293515)) (node (lf 35736342732825) (lf 55531042086981) (lf 69826572574827) (lf 117659019165736)) (node (lf 11879653543) (lf 123709085556881) (lf 8389615723) (lf 11879653543))) (node (node (lf 92918464454789) (lf 3959840803) (lf 123709890863261) (lf 3277083)) (node (lf 1261021641035644936) (lf 35738356244535) (lf 6913040457) (lf 3277151)) (node (lf 2886000675) (lf 127008023060679) (lf 1144046262788374702) (lf 2064508)) (node (lf 33538393350181) (lf 981902380739747986) (lf 68727732019261) (lf 33538393350181))) (node (node (lf 148437157003280) (lf 12819292327) (lf 12913288357382577635358) (lf 3309873)) (node (lf 85837127663781805736280084) (lf 106115691405487) (lf 15772442795) (lf 3309935)) (node (lf 55528357437477) (lf 936859236700815496) (lf 132506990543024) (lf 55528357437477)) (node (lf 8707709974640019669132) (lf 12618104422856248672278) (lf 69826438225983) (lf 8707709974640019669132))) (node (node (lf 1543675923) (lf 105016045559963) (lf 1013431976714698912) (lf 3408193)) (node (lf 86441664369572614550798358) (lf 35738356260897) (lf 139104127639781) (lf 3506557)) (node (lf 56628540203047) (lf 15906480325) (lf 2056371) (lf 56628540203047)) (node (lf 12819226791) (lf 1843353) (lf 3260675) (lf 12819226791)))) (node (node (node (lf 13221601413) (lf 132503030833321) (lf 53332555767885) (lf 3211543)) (node (lf 47830836387863) (lf 11658900734477227884572) (lf 129757741858980) (lf 3342673)) (node (lf 35736342700049) (lf 112713432342661) (lf 69826438291503) (lf 1409068)) (node (lf 32438613270563) (lf 1008921229187940496) (lf 8523833435) (lf 32438613270563))) (node (node (lf 24740957921293) (lf 12282388627) (lf 139103053717661) (lf 3440927)) (node (lf 32437673631771) (lf 35738356211759) (lf 6912811049) (lf 3408225)) (node (lf 11476967587) (lf 1646665) (lf 62129856946257) (lf 139650191573046)) (node (lf 90673421238059478307651596) (lf 12544308438262509879364) (lf 14020088513050675347516) (lf 90673421238059478307651596))) (node (node (lf 11678236816) (lf 1499305) (lf 140202699612375) (lf 3424567)) (node (lf 6936696433977169445004) (lf 140200686117039) (lf 68726792478821) (lf 3359091)) (node (lf 125905424130211) (lf 15705260236) (lf 958515) (lf 125905424130211)) (node (lf 4228259887) (lf 14430134471) (lf 14093884496544365527102) (lf 4228259887))) (node (node (lf 10403094675) (lf 9224227824150620029098) (lf 6778806307) (lf 3522881)) (node (lf 10671579287) (lf 1441187619047604256) (lf 132507057823949) (lf 3408255)) (node (lf 127005875298467) (lf 8707854109071898083468) (lf 137454121795762) (lf 127005875298467)) (node (lf 35737416622125) (lf 6376087579) (lf 3350935) (lf 35737416622125))))) (node (node (node (node (lf 1335429) (lf 62126769446957) (lf 14967070931) (lf 3326217)) (node (lf 46730922074131) (lf 1548349) (lf 15772475619) (lf 3227975)) (node (lf 1318945) (lf 12953559201) (lf 139104127590605) (lf 1245208)) (node (lf 1384489) (lf 62128917192777) (lf 8523800663) (lf 1384489))) (node (node (lf 1122313) (lf 132504104607889) (lf 68725718556701) (lf 3408153)) (node (lf 819742003801809042) (lf 139100906021037) (lf 6912794663) (lf 3359063)) (node (lf 123705863954589) (lf 1026932878649892996) (lf 140203907735783) (lf 1638472)) (node (lf 10994520702001000833058) (lf 5704933395) (lf 16980598971) (lf 10994520702001000833058))) (node (node (lf 86321394720901) (lf 11437260579116744491030) (lf 69825498701915) (lf 3408169)) (node (lf 102815008792731) (lf 34638576148527) (lf 1925227) (lf 3539297)) (node (lf 15235113123) (lf 44535120437257) (lf 13577312605488510795824) (lf 138552827412566)) (node (lf 130303739125925) (lf 14832804051) (lf 139105000063196) (lf 130303739125925))) (node (node (lf 3288604689) (lf 105565331456152) (lf 53332690051153) (lf 3506491)) (node (lf 1302559) (lf 140200551866527) (lf 68727060930605) (lf 3449251)) (node (lf 125905692565637) (lf 6241755205) (lf 1007699) (lf 125905692565637)) (node (lf 91277957943850287122169894) (lf 1843415) (lf 140204511707326) (lf 91277957943850287122169894)))) (node (node (node (lf 1409359877) (lf 91882494582086001678942224) (lf 16846119067) (lf 3211535)) (node (lf 10182981046450943836164) (lf 33539064438813) (lf 1876069) (lf 3195211)) (node (lf 53328528793625) (lf 46734412161093) (lf 9298240007368016167116) (lf 1376296)) (node (lf 2751766537) (lf 132505178579145) (lf 7986667575) (lf 2751766537))) (node (node (lf 40133852274697) (lf 3959873587) (lf 121510733455517) (lf 3522841)) (node (lf 18143619768341) (lf 139100905906333) (lf 127008761233574) (lf 3490135)) (node (lf 8265006124671624741008) (lf 56630687899719) (lf 131407411994799) (lf 1867876)) (node (lf 129205167022243) (lf 14698602707) (lf 16846250171) (lf 129205167022243))) (node (node (lf 95118293049477) (lf 11437512784544503480342) (lf 69825364451415) (lf 3391789)) (node (lf 120409073868947) (lf 69823216672815) (lf 16040960235) (lf 3391851)) (node (lf 55528088969251) (lf 13490512069) (lf 1085498367919390896) (lf 139653010145376)) (node (lf 6936768500368374268044) (lf 1761367) (lf 139104060407996) (lf 6936768500368374268044))) (node (node (lf 10805715085) (lf 94905178124558541550600218) (lf 1585320401457250336) (lf 3277119)) (node (lf 6375596059) (lf 9371810785588483047582) (lf 132507057873125) (lf 3391869)) (node (lf 30239724216359) (lf 14832771277) (lf 111830139851395718072385586) (lf 30239724216359)) (node (lf 11745452199) (lf 1745097) (lf 3195139) (lf 11745452199)))) (node (node (node (lf 10000343173) (lf 132503030849705) (lf 68725987057755) (lf 3326223)) (node (lf 30238247673875) (lf 68723839311917) (lf 59930162274341) (lf 3342667)) (node (lf 53328528777241) (lf 55531042021381) (lf 69826572574823) (lf 123156577386536)) (node (lf 11879653541) (lf 132505178579089) (lf 8389615707) (lf 11879653541))) (node (node (lf 110510650499205) (lf 11289668611578869858322) (lf 139103322218653) (lf 3326235)) (node (lf 1261025489527685128) (lf 35738356244527) (lf 6913040425) (lf 3318163)) (node (lf 6644097059) (lf 14362935495) (lf 1144046262788341934) (lf 2080894)) (node (lf 59927477755949) (lf 1744981) (lf 68727731888189) (lf 59927477755949))) (node (node (lf 1302673) (lf 12282290327) (lf 140202833862875) (lf 3277107)) (node (lf 85837127663781805736230924) (lf 106115691405471) (lf 9224444023324234498218) (lf 3342703)) (node (lf 55528088969221) (lf 181426532859980) (lf 974965) (lf 55528088969221)) (node (lf 8707709976289488437388) (lf 12618104419007622332438) (lf 14093884496544902529118) (lf 8707709976289488437388))) (node (node (lf 1812111379) (lf 105015911211163) (lf 1859683) (lf 3440961)) (node (lf 10805829787) (lf 11806208975238779502624) (lf 130307900350637) (lf 3539325)) (node (lf 10847144907794660253730) (lf 13758931085) (lf 1859795) (lf 10847144907794660253730)) (node (lf 16040452263) (lf 1646745) (lf 3285391) (lf 16040452263)))) (node (node (node (lf 11074183301) (lf 106114751766673) (lf 68725987057749) (lf 3227927)) (node (lf 47832447000599) (lf 106115557187757) (lf 125909249589412) (lf 3375445)) (node (lf 53328528744465) (lf 125907571875973) (lf 13503521126143666995246) (lf 102266124582956)) (node (lf 58826892337187) (lf 1080978823225868432) (lf 8523833403) (lf 58826892337187))) (node (node (lf 24740957888517) (lf 12550824099) (lf 139103053652125) (lf 3309861)) (node (lf 32437539397651) (lf 35738356211743) (lf 7584129097) (lf 3440993)) (node (lf 15235063971) (lf 44535120453701) (lf 7584210993) (lf 138550948364346)) (node (lf 90673421238059478307602444) (lf 12544200348022960848916) (lf 14020088513050675216444) (lf 90673421238059478307602444))) (node (node (lf 1187857) (lf 1499289) (lf 140202699612319) (lf 3506487)) (node (lf 8117414157133615939732) (lf 105015911309487) (lf 68726792478765) (lf 3391859)) (node (lf 125905692565667) (lf 1679437) (lf 1007735) (lf 125905692565667)) (node (lf 7449485359) (lf 14967038151) (lf 14093884494345342271550) (lf 7449485359))) (node (node (lf 10403111059) (lf 9224227824150620029082) (lf 6913024035) (lf 3547567)) (node (lf 12819095707) (lf 1441187618913386528) (lf 132507057823917) (lf 3441023)) (node (lf 127005875364007) (lf 1712209) (lf 8389566565) (lf 127005875364007)) (node (lf 35737416622121) (lf 14967087323) (lf 3449251) (lf 35737416622121))))) (node (node (node (node (lf 1335443) (lf 35737416572945) (lf 16846151899) (lf 3178765)) (node (lf 15944596496389) (lf 35738222026797) (lf 15504007331) (lf 3424585)) (node (lf 18144022470681) (lf 12953460897) (lf 139104127590573) (lf 94568469331996)) (node (lf 2751782949) (lf 53331750363153) (lf 8523800631) (lf 2751782949))) (node (node (lf 22541666164741) (lf 7084346957107568115856) (lf 139103322218715) (lf 3424537)) (node (lf 963857191877664914) (lf 139100906021021) (lf 131407143526567) (lf 3408215)) (node (lf 106113677893777) (lf 1026937276696404100) (lf 132507192058031) (lf 1736788)) (node (lf 102816082665643) (lf 6107619411) (lf 17114816747) (lf 102816082665643))) (node (node (lf 95117487743109) (lf 11437512784544503578662) (lf 69825498701911) (lf 3424553)) (node (lf 120407194837147) (lf 34638576148511) (lf 7449976939) (lf 3375461)) (node (lf 8338730055520019054755) (lf 4899512329) (lf 132507192107217) (lf 139652339056726)) (node (lf 130303739125901) (lf 14295916741) (lf 139105000063164) (lf 130303739125901))) (node (node (lf 5436088337) (lf 1531963) (lf 1585320401457348688) (lf 3195197)) (node (lf 4228128799) (lf 140200551833775) (lf 68726792429645) (lf 3187075)) (node (lf 774711505958748292) (lf 7315497029) (lf 1007667) (lf 774711505958748292)) (node (lf 11879702695) (lf 1761481) (lf 140204511576254) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 97318524526761) (lf 9224371956933029675162) (lf 3244303)) (node (lf 117108525670533) (lf 68723570860077) (lf 59930162520101) (lf 3244363)) (node (lf 53330676293663) (lf 55531042054213) (lf 8855504637150434525356) (lf 100066832859176)) (node (lf 10920688686960707141640) (lf 114912724066449) (lf 2056315) (lf 10920688686960707141640))) (node (node (lf 40134926082057) (lf 3691405347) (lf 139103053766813) (lf 3195163)) (node (lf 13745439023113) (lf 864795044787617948) (lf 130857387475110) (lf 3539287)) (node (lf 8265006124671490523280) (lf 179227241021511) (lf 140203773452463) (lf 1884262)) (node (lf 1053937981860438178) (lf 14430134419) (lf 16846119099) (lf 1053937981860438178))) (node (node (lf 112711552966797) (lf 12819292339) (lf 69825364418591) (lf 3359023)) (node (lf 981871590655615122) (lf 69823216672799) (lf 15906726059) (lf 3211631)) (node (lf 55528357404707) (lf 14027399367) (lf 1085498367919390896) (lf 139653278580836)) (node (lf 8707709976289488486564) (lf 12618104422856248672326) (lf 2089087) (lf 8707709976289488486564))) (node (node (lf 11879587985) (lf 94905178115550791936065562) (lf 1585320401323032608) (lf 3350935)) (node (lf 4228112407) (lf 1581121) (lf 139104396091627) (lf 3416479)) (node (lf 56628003282983) (lf 15906513101) (lf 2056419) (lf 56628003282983)) (node (lf 12819226795) (lf 1745049) (lf 3227907) (lf 12819226795)))) (node (node (node (lf 11074084997) (lf 132504104607919) (lf 53332555816989) (lf 3522833)) (node (lf 47830433718291) (lf 68723839311901) (lf 107598678076771388835266596) (lf 3178833)) (node (lf 35736342732817) (lf 11953940561512800755716) (lf 69826572574767) (lf 126455112319016)) (node (lf 792726454291169416) (lf 132505178546321) (lf 8389615675) (lf 792726454291169416))) (node (node (lf 110512261177481) (lf 12550856883) (lf 139103053717709) (lf 3391773)) (node (lf 1261025489527668744) (lf 35738356244511) (lf 7584145481) (lf 3342687)) (node (lf 6644129827) (lf 15436677319) (lf 1144045712696983726) (lf 117659958689846)) (node (lf 59927477723173) (lf 51132995624981) (lf 68726792364093) (lf 59927477723173))) (node (node (lf 1433745) (lf 855784546461073558) (lf 140202833862871) (lf 3359031)) (node (lf 88521223397525) (lf 140200686117051) (lf 1941613) (lf 3457393)) (node (lf 10773096719422698307588) (lf 1794253) (lf 1007733) (lf 10773096719422698307588)) (node (lf 1433647) (lf 12618104422856248573974) (lf 14093884496544902529086) (lf 1433647))) (node (node (lf 1812127763) (lf 102816351084699) (lf 6913040483) (lf 3473729)) (node (lf 10805829783) (lf 1441187619047702576) (lf 139104127639725) (lf 3359103)) (node (lf 127004935774371) (lf 15906611405) (lf 1859763) (lf 127004935774371)) (node (lf 16040583343) (lf 1008923978503880856) (lf 3293443) (lf 16040583343)))) (node (node (node (lf 13221666949) (lf 132504104607917) (lf 53332555767837) (lf 3277079)) (node (lf 47832447049751) (lf 106115557187741) (lf 129757741613220) (lf 3391829)) (node (lf 53330676293657) (lf 125908377247941) (lf 13503584176538450182190) (lf 1490998)) (node (lf 58827831877675) (lf 1728595) (lf 17114833147) (lf 58827831877675))) (node (node (lf 9887797112474236461060) (lf 12550824083) (lf 8265136760400524181660) (lf 3227943)) (node (lf 50031738724379) (lf 69823350956087) (lf 7584129065) (lf 3473761)) (node (lf 11476983971) (lf 44535120453641) (lf 62129856716849) (lf 123158724870216)) (node (lf 97318390292645) (lf 12544308438262509879316) (lf 14020088513050138345532) (lf 97318390292645))) (node (node (lf 3288473613) (lf 1581225) (lf 140202699579551) (lf 3522871)) (node (lf 8117414157133615939724) (lf 105015911309471) (lf 68727060930661) (lf 3506547)) (node (lf 95119098552453) (lf 5436448837) (lf 974947) (lf 95119098552453)) (node (lf 7449468971) (lf 999917328870719638) (lf 115457101795695841518534718) (lf 7449468971))) (node (node (lf 14161240211) (lf 9224227824150619963546) (lf 15504023779) (lf 3178821)) (node (lf 12819095703) (lf 12953575613) (lf 139104396091597) (lf 3506559)) (node (lf 819750800968704162) (lf 53331750395977) (lf 8389566549) (lf 819750800968704162)) (node (lf 62126769446959) (lf 14832853203) (lf 3547567) (lf 62126769446959))))))
set_option maxRecDepth 524288 in
private def p1570206 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22349c1d109e20d6a344c2a30fbd19be2c688568bf319bc2fc466b8cde19aa31ac66f0c691816337860486ab1ad41aa40538d6a014a000c6b5000117ce36885f28c7f1b8c31f461d8dc6187230cc6e30c311a1637186848cfb1ba43ec45ed8dd217b2333c6e90ccd182637486088c171b9c305406b8cfa01aa324c67d0c911a1e37286868c271bbc309460f8dde183a331c6ef0cc5195636186ac8c9f1b6436b463b8db21a22265c6f90995079637c81e48adb1b7c2b646178dc215b2309c6dd0ad9132e36584ca8c1f1b3426543558d260d5211ac6550469079632781e481e718ec079406b8c2e01aa029c61300a5182e30580528bef183c02940018bee00022f9c5f3000117e62fc8000807b0a3401e4309907e0c223efc2370fbd027e2c6809e907f087c41f42dd846e0b723f2c22d0fc906be0f881ae90af0e8404e83d28ae715cc02947af8a2217a22f6c5ed0001198637c866080df01bc3d748558432016a36dc6f90db5084e110821300b5214e0d4827a90a316b413d46cf86160eea2f7c0c1000217bc318468d86aa147434686e90d9d100620083fd0bcd213e40a85bc909708dc151884a909b08dc425c5ad035609ea424c05d0f3d211e27e849e908716b426685e486130a7c4218308908b113c226879e8f83175c2dc85110f81210e2d582d7053e085c11280c504f209f411e81af0bc92106292854a867b119c19e83ce8fdf058424f467f8b2216f2308c67f06a915ce368861084ff14943f7874684f309fc2b98278907f0a74184c2d7061120f6292855090770e841df4839899a0d6a174c5110bad0b9e17382e900b520de2de8565077520d61d083d4906711fc3a3483188fe120429b41af89a206ba0b1c163093520be0ac81a9039920b60d48146874f0e9c22183ce90571bc42dc48298b221762340c6e30d011a7e377830b0d3e0eea301c6e30c051d1e29284a8849f15cc12785e48d53027408a83d30bfb11ac2fe86a8899f15c42e485c707fe133a39dc7470b1a1cea413c4210b791a5634a83548fc3156c3f047678ca21d9c17c4825831e208e0b48256904302d405e82fc8fcf207c3f385bc903f15fc20e83be903b0acc11682f510371d9c32848198aca0efa40bc099012a1d8a40ac7e7077d194604e858d049118b632880528c4f1b9431345ff8bfe18b2306c60d00a5191e3728646900b022440248138f3211ba408c38508dd203e144880e8d1f1a3c1aa480f82260be23c0c7810d3d20362cf87349017047c0584809883e201a3d5c30f0f55201e18783bc900b0454401c02f016d14ce0fa85328d230a1c17b45f586aa17d43484801809e07523ffc16d058a091a315c6c30c551d762b784810eba171205ec0bd0c4d1ece2be87b28ffb159c2b187828d4b04bc2e383710f990f2e21583ca8cdb1be435244cf86ee133c1ad42d180a60b4430886d10cd91fee037805a87970ea41e5431f863e0d6a3fcc52309de15223fbc521090a12a23fac2bf05ed085610a805a8fe713b43f8c48109311fbe2b785e48f6f167c3db4225844a085c02d468b872e016a33fc3170d161b9c33f45eb8bd61a2c1aa47ed8b2216ea3e5c4cd0a6607dc0f8827a825f17342e484ef09fe1f2a095c12b00aa04ba2eec3a107a5176e2ee855d0bb51fae2ce82688fd3158c2b385d88fcf1bc4350c6e50d411f962c382c904911f8e26b81d08fc3159c2de47df85ba016c3eec0c505be09f216ec1a705b91f6e06483aa8fb31a341aa42dd85ba09ea3ebc4590bcd1f5617182e500b5188622b85e68bf706a414042d58c420d542fd869485a70b4c16a47d3888e17623e8c20f00b51f3e15385c88f9b16843e5c5a306b51f2611f823d00111f1e39385810e591f1623f84988f87141c24d46378dde18da3e0c4d70a991efe27c849a8f7b086c28085528f770dcc1b885c48f73167c2e247b78a4a17923dac5ab05051ece2c884e90b751ec62b285bc85b30b642f242d585aa016a3d7c1e901f2016a31cc5ff0c711eb628085c68bfb17f435e47ab87420f023d4c61b0c5f1ba4317464d8dde19323d3c46f0f2b1e5434f47a58a0e171a3d1c161032d1dce3b9863687570eac04046c98dca1b22325c6d10c95190636886408f071e0c17b47a18f221ae232bc6570df2188a3cfc05306aa1834374868c878f15d41e3849c8f3b10ec2e4479b8ede0bf23ccc6790d831b0c360479788d61bb637687958dde1aea3c1c5d70def1e0c37b465f8bfe197a3c9c41f023211aa3c8c6f90ded029607d807d01491e3e08982fc8f1b11fc255478b8dfa196e372865a8f131bf43c3c6e50d511e161d4857a8f071be433847818dde18923bfc4250b791b6e36d856c8efb014c018860b0dce18023bdc04903a9185602985fb0c291de6210846a8eef13f424d4771823e1dc23bac76f05f11dce37786728ee30be42de876f8ce61db637786ec8ed70e642394769876215ea3b3c6710ecb1be432b40bd8dca19d201ec0d501a600f405e80bb0ec7000402985ed0dd218322f8c0010bdf17c42f7467b8bfe19ea3b0c42b086e0d6a3afc6ef0d3d1d76213843106b51d6e02a805705d51d6600083550bde1b8c34747578732088c2a846518c161b9c32847558b4e16a41ad41258252049402d43c38b1a02741ea43bd877a15641e14753887a0d6a04fc09f08920af41e9856b0491105e20b844308d5) (q (ReplayFast.packedGroup 6 0x35407580410c121832043c027010e02da465c5670bad232604d80970ec5231e11782310bd917f62fe866e8f371e6c2e048c58b0a111c2ea42278b0a19b43c883cf044e1752461c4ad095223060fa817e917f0f043c080b2917b02240898802916f15fc1d18419116e16f245dc6550cb922e62bf841d0b721bac37886f30cda1a8436088bb0e691e3e2bf841d117216e2083c2090f1d02ee05d810701a50b1e2bf841d058d22ee20e83a10b0a111c40f83d3015a11aa433c2c9045a219c3c586508ee315fc20e8770858f165c145811f04121e6c2de42c5858e0b142fb48b98de21a841de48b78de21a841dd48b5815e092a459c23308f6184a148c59705221dfa3ffc22d0ffd227e1168099113d22c629185a70bc522be347847b0be109be119826e915b07f416082f691570e8c1dd45198a32175a454c207114f046c17e48a5821a026405a48a3805a02da01ec247007a0922450c11b0bed06ee2418008807f06e40dd8151007d227e1638248913b11042ec489b823e0be244cc4f90b89225e1c88472822300ac08880b6912b14141ad48938e6213e439648918cde1ca2447c50b09ee0d6a079c88d102e1834225810d01e5223616782cd0c19208e158882291170a2408c82f89113104c235488786c20d7c1de436586ca19f2442c3810836119a1b2c3bf06ca0f02165c59d08960b2a01dc03b0e19190628884aa826716742c382b3045a0be433887650cc21e443f282470fd609ac43185d90bae025404c81e102660fec06081750c8218ca431c2b910c500ee01d8732910711b429f85da91030e8c20983be85970b2c2ec487d8632126243bc5a109e6172a01dc03b0e4d1e0e15c880e837b06f40dc803f033e17ac303422786561444254404585820b0c2fb403b80761c1402287210e3e1ba439882270e521cc409782850f061cb443b871b0402054c43d833b07e21cac08f82fd0ce219cc33c87910c9a1b0443c8735101a171426b84ef09fe06e41ad819f07f221f4292887f896a1cba43ec5e30bca1104173846b08da017420d838b0bd61a5a43dc4c10e4921de09782850a020ab42e28709101a044c04482b905f219c433a87910c4e21e4401872b10e70fc43924783825e0a1427c85c50ade163c2d085a3101a12641ad858505720dac2a485530a2207e43c1422787ca0f9c3958725023e089c438c4c10e591ff6044841f10e22012113c2ef025e0a1427c85c50ade163c2d085a3101a126424d835b05720d741b582f90a92154c338851103f207240f586610f221ff42ed871b044e09a4225844500ba06640cf879e90e318943af8806808b00ec022871f0dd3096439140458e421c1438f883f10e6011443843518a0a13cc1ad404590ee19e436086770c9e19cc32686710f2220fc39484c30e4a21e439a880d0b8a21d426b811f050a082417785070a0a13cc157835b008a093e25c872e808b1c6c29c847f0dd2110422e840508da15ec1be823b04a208e412784ad001214bc1a8822900b6011403846e988fe14e42f185e70a2207dc12982e70a8a08a4256837d069a0d4424e807102921ba243cc59d05721f4a43bc28504120bdc17e82b10572047c39a880d0e5617942e285e7099a11541ad850510eb12fc39648738b92163c40682b90e520a3438d86910ce21e443e9887190ba1caa437c3e50e5521b61d0880b07a621ae336862290d3022420f83be90cf16743e9486588fe126a431c59d10ad218618e84988a6712a429984ac90b7104c20d86948def167415c82f70dee215a3e9c5850fa5215e2c185150bad00ee399803b0e412146222844b0f3d1bbe015811d016d00ee377803b0e090aa61d283be80770aa442882c9101a172439182ab0e4e00ec38d485185521c8c393871b10a2203442b85c890a31c6c39388510e56217442d485f87ca1ca242ec3f110b1214638d872710a2216e398812f10af0aac01d48518b3a08b442b865110a12166261872490af161c32d86fd0bb2111c428c729107f130c38542a98e460aa414647df8ade178a3ecc2090e611ed61c0879e8e970eb41ad470b87ce1c92377c2ef04860992374c03903791a4610086908d531c941a1c3e70e510a362e485cd0b42168c285835a807b05b43da403b8e420a343548721045a1c2c044834307e20f9c3a58745083e04542c6809d0162188c312803d0eca18dc162803b04951aa6390822d0e120d0c1f883e70e5202741d0858d01121cac20f81150d5202c422084470c4620343b2865105621ba21a1c73301121bbc1a147d18882179a1a1c72907ca1cac37c8115083e022405b86250c4e1d7c35e83bd08de0d0c39246e3823e2072146c28d0e1100f611686230c4a1d943308637048e1b8c01dc0d502d600ec01e47b582d6205a3bdc31107791bbe04e86ef0c4602cc37cc02f0e491bbe04e822d0eca19b432887e50cde0ac440684410dd3179c39a46e788fe127424d837306451b962c382468dc708b40b68199048e157413446e18a5612a236fc1ff09b21e7a36ec3990aa51b66151877a8daf14ac24284d48da308643e846cd835221441ad46cb8b5e103a361c4810af51ad611b82e10f690b7e06282df04f10a7611b82e10b5609ea10ec03300e1084614e8211043a100a1d5c23f0755100e169805b018a09e2066c4030b5e0334356c23d050103362d78009019a08fc14040cd819a) (ReplayFast.packedGroup 6 0x6a407e82a303a200142fd835b0d9a1b5c4c2413d835208440ac813d0546084c25682df07d20992416c37701bd1f662d285c681fb00142fd82a3009e03f4366471982ee20b238bc6d1105d1c562d2879c82bb057416981d28e270afc38f47118fb21c32387c5910fa5072e0e582fa85a713d44c341cb823e1c120a3c209102903f60d480050bf60a8c11e804f00920d6c16987d509121ab42d680fd0d120bb40a381f703961352349c1d10a061a4a381c7150e221c4c38c870f0e2e1c0c223832d013a24424c3c50906b5215e39888570e5d26160f4821105d9260e39889818e4a25fe261870c87d30fa41fa833492fb167c4bdc5c706ee1722028c0dd01c201b402846e585921b922fdc2a3019616bc3e485fa855302141544979886a20342e449778b560b6a4bac55106de152a4b9c0a112dd25c620e83bc8bab01340ea41e38bb2078c2ea496f823a00ac05a490d8ebe1db448646ad8b5a1ab24b6c4ed093525ae0d381cc928316bc065827c91c3171c4a0842f11c1252e2b9861f0141245644d89150ce1250e01780b485b312bc254856f090e0b644a1817e91e713ec276835a8caf195c12448df85620acc2f385ab0e4120b611e848702b220b2320c1690c811b2e0d584f10a42135229bc0cb0d95119e406842b0b890cf604488de84571614479422989f614da033c41d0afe16442de86eb0f22231433683a10b0a111c1e786f10d420eec37986c1067a1f4c0f185dd01de11ac23380670bee1a14197835f0c161a5c28a838a80af08a402b822a9237082c48d48df8afe237a479c44711e522762b0889c921b15fc4a54327921a0c9a47cc58d11f110e62bf8438920f001448347b18afe1ec2201c29f08051b3611e86cc916f165445b49498afa252243ec4fb10f925a627c87c48daf169c36b46e1890a1b820f9c5ad03e52596328865f0c2d237e21288de91af06ac14041c5813a235a0e1c0bd016103662728964819f12dc39240478cea0bea00bc0470006008400b81c3037e071413e807106f60364067490188fe12a42998359099a24024b3c2ab0b92171c3d3c42f06a1045608a841f0f4e2026044880892cb1db42df4963870e04842374831906212624b0c2a3019203824afc3eb0e5517061c285c0906f0f742f146ed8bc6040c23044398ebe1db441b43ab81920eaa216c439085a0d6a2e0c115084211bc37685bf8b82155c2df495d89ae1262147c72f09621cb207dc28f0e3501f603e80fa92b70fc4395451b8b060b0428d85d691d3046420f88e88a7710742bf84470b221bc435e86fd0b72119c29d88c48343156c2c0831704d21a040d04959852a1eca427c57f109d255e031877c86530dcc19444cb8afa1cb20cec19d099525562f384411265254e116872085b70b6c29485e491d323a423547e78afe1f9a4a8c75f10751a3e08f880281f703ec05341a18d1e06842fb494f88aa16a42f3494d884a20ea141c23708fe12b429984a902f616b426684d10af6219424c828300fe1fee010800881eb03d43fd489d873e159444e840e83e716bc1ad414783de07cc0a3494b903216e24a4c59309b616ea4a3c38508cd22be23c88ae928b159c2dd42258b3e24f43db822505b61a2a4a1c52f05b617920edc1db08de11ac03480f10bed250621e84ff0b95048e093812300b51a2e41e893d0d1524fe22b85e2927b14942f181030bc90186031806108d9031e063840e9277164c26e85ba9273047c17e49378d66114a3d8c76d0ebe10743d8881e8dbf082c27186de926b0cb41eb476382da05ac3b1421f843e13f424c849b0aa605941b583229267047c498c41d08d524be292827f0e8e12bc24381f302fd0f562b583d4925b17643d0846a9257175c3c5824c906b162c04e832d106924a6042808b0bd9249e463824a92431db432243a78b2a0e9c49085bc924b0bdc17e88cf057604843cf4923840e048417e49218eda1a9a48fc44908861e7a2efc5110bbd247616082c30f3d246626c8918923707fc36f879f1233164c2dd49178a2e144c3cf47e7874210743f347978f2e16f248ac7911051244e17c80bd0169023e04780088ef304543bc48e991d21aea113c47f044d2446414878907ad243e14a82f6921b0c8c28283711217172c484c56f0935241e241849d093614141914905870a11b229fc53f0f6a16642eb48f18cba196c32a86fd11e1240e19c83e7066d240643288ef91de126229ec6b90d8a1e4433d85db0a7a0bea40ac2fb102a15123cac41b061a22143ca83ba91f7166447d48ff87420f3a47ec2c103fe0bea47dc59b0f3d199e306866705351ed61c487b491f30274328856b07a523de2b484968a6f12641b585530a9207ac29b48f58aa615240f5883091e7226c338866d0f2223c61e985650fa500f62b58561007923be010832291db178c2f28441056211b4475c79905f51c763c0880a851b0a3438e48e98ebe0efa473c11f05f5236e217843d11b523962e485cd11c7168c1a848e189de0d6a46fc113077e23763c080b091b716841ad486b87a621ac05848d98b3e15ea46bc11501611a9627c85c70d4a15bc24c48d582ba059400448d388fe12b2468c80d1131233e15e810f05f123361458720902b193c33b42918afe02242128815052107d60f981f50bc9214e11e8852917708fc064827c8447194445d866e842b088c10a40eb81a6))) (q (q (ReplayFast.packedGroup 6 0x26a603080b4931313f424d856f12491dd62128774924b1a2411086d8804f009c05b48c18b4a26a2096c0cb11820384024812c91b722644c48968839f13dc0d581ce8c7b12f425f877c8c5b16940e38237120e032c31e420d8c5a08321c0c41b070211ba467c91711f6236c0ff84651029220e47e82fb11f6112c441431d8896245a0e3c43d0a16172a07cc0cb1182038402481c7025a03e413c405380a6175a0acc8cf02b106ee24f849b063a06ea0acc1591249269e4ce85d6864f141c0b0832689e71204279816291ef1bc4364c6c90d4223dc1dd496b80de002212ec26304b90c9e193849e821f112c087405385f611bc0ee8052928f048417d806908dd1e4e3cc879282331c6c08c870891830a9c460420f841e25aa08cc11905260be2383c447128d1b5638387088a3b046414b82f887071ed428e868d0daa0e0c30a43ef823210841f748fb922e23ec2eb48db8bb617642cd891691af1b0440887248ea70ab438d87530e6104be46d812e8ca70cd4373453f847e032446b835a80a701a4029853f0ca608324c9c4470f2523ae031846e9117082447589048eeb15fc1f7c29707dd1c1e08c888b05f60be439082850b4a1c1c3d6871087df1dd433f425d87de09721d7c23f075d243e100890e9183032c4c94139895a12a409c88c084bb09741fa83e9134e1c324d4c2a711c323842e449a793461b9c4d2c8710e490ab6156871a8dcf11fc46184ad000a04e437349a38e5e268625d8724933f141c0f6499d8a221d360b484ae875f0ebc3a647ab8b021eaa067c0cf0e5d266e152871a90f3102c1d941178e4221e43944109915a042417c811705f904fe11b813e9113111444440cf819e1cc2144c2890e111d4e3d685010b42168c3a985cc933312cc396482389fa084c0ea41ed8b4a208a09fc1ed04ae04fc13d47078e0e265e38d899585261c224c9c42f01b907b612b827b03da0602383c2f705f2080408c87068e8b175c2ed8591088e1d124c8c2ad0f39045e10380448213042408b85f691ff111c47f498f8bee01140fe82fa93130dc44c4498d8e660a5438d42878e420a1c38d410f821e11aa4c5c8cd0e6526264b484f90646008443245558042059a243c11f0aba155420e87710ba21e5a0bdc48702f5261e261873083a3074439a474d819202023a0c74d0b0a1d024c2c5e307ba12a24aec5a908b6178a3e1c1610f8524fe15d81ff05ed208e15285c68f5f167c2f2473b8f5e15120bdc17b09591ce62c185870e711cde39d85870b0a1cda296c2f71046063a074c0e90a592446170823704ad03de06e80e101ee01b40964907854e09f2478c42f0b9121fe1d7857a8a0b10c42824877886e141628287b8905f149449f482d8a4a1522413c5ab046e15ea3e5c2e70bce179422f87b38a52016a3cec80d0f391ea609c817e8f0b167c2f1474f840a24e238bc52509551b9637287168e8711842f3471987921264240835a8dcb162c37247178e7216343a1471584fe149412984ae8dcb162439b46cb82c211fc3bb46ad8aba155441346938a120c860b28321093d18f6426835a8a6711fc43b8532880f101c2bd45fb890a16b43654535875a14da296c07701821ea4050450f86162572267c5a50b950d86235836108d9122622388f08907048410582fc82af003c3be4001800218f40ab43cf865a0f3a1ecc4e30b7d0bb63b1824a851f0e8422388e883f7080449c41ad82e209120d4c15f0ba9056e11686e482b319f40fd82030c19033612f872280a31ccc06681590b9e1694153823d0a72056c2e5843d00a212240d684d5035209ea108c4350b9106a60fb853482b7056c02884f3051d05de153871482b70a9c2d2897a828b12cc392405180de0a9c2d2823d000a001c1ad80cb085e0a0402881450f0a098c04841598e660a9c2d2823d000a001c037817702b21d3c241815b0af6126c28284f306b61e140d4890707ea02420acc5a5054e08f4003897d0e2a171c2e4842f06b6122426681590af505de2468733054e169429c873512fa171c28784890e66123429c85a5047a15ec15380070e6a25f438a85c70b92143c21784cd02b30ecc1ec85e2819b14e424381770956097c12d8733090e08f400285a5054e15ec0ac897d0a56172426780cd06b5056615385a5047a05620d4c35701960ffc02841598f9605620aec3f107ca0cd20acc487047a15c42e583ff087a0d6c0d686ad09aa14b413d80c505d904f614a890f0ede1eca037c06f0e321c340378211122204f428189850e6103f607780b080df084415181a901fa05742fd869300de20bc0ac871703a60314416482f82ba1c32349c82f0e1917ee0ae82a3035203f413c80c5130d13c625a872c82bb0a8c00285fb035203f40ae84f084230a8c00285fb035203f40ae8989042213c643f872c842313c40d482a3000a17ec1ad86ad018a1a4c108498983520a8c00285fb06b61ab406280fd130f1c5c38644f1800a17ec1ad84f10e6200142fd835b054603f40d486ad018a1c5c4c2870c849b1d94122c24d0ac609124c2c4bf12230a8c00285fb035203f40ae872c827b03f40d482a303a604e409e4693854606a416f869304261c6400285fb01fa05744884693854600142fd81a901fa0574349871912231cb439886d7897e1c32366c261012107462c28728827b06a407e82a303a204f425f87308423) (ReplayFast.packedGroup 6 0xed404381be83bb07640ee892a85bf1e243f440278116009a0dfc25d09b60afc38f825b0e0a1c340df82b90e420afc38f823705820b0c15887330afe10742c886b90d8a1aec33685ff0c921d7c3b682a90b7a0bc42ea87290e421c7c11b811f079a155c1f38542837f1ccc3828933088e1ca40df821387ce260a0dfc7331266111c394811f083a11bc38682b90e420afc38f82c1058615fc29c81bf0cfe1bd4378867b0bfe1a8449182a90a7a0dfc38541bf8a721ccc20e846f06fa0a144c682970e120f9c3928963064e1cb427e88f50aa6126c10981bf05bd175622383a110760f4c05780931049155e04980a104ae187c0b485730056063a2a6c1651045136e399857f083a164412e8705023e24b4222844b09b6043e08787330b221ae436286bb0f2219ec3b685d7039616e428881f909ae1b7c2a58730821f1ccc2c88705083a047c49684470e52043c39881d790221c2a087c25b0e3e061439985910e0a107408f892d088e1ca4087871b04360f9c0eb872489b71c3426d87050e6610742bf88e10b221ae436286bb0f2219ec3b685d7039616e428881f909ae152a26dc7050e6610742bf88e10b22047c496844b08de0df426d86710ce61e443b685d70b72144426b854889b71c1408f8733083a11bc1be8539021e1c6c0e5894703f207f4193872d09fa154a0ebc5390e661644382841d023e24b42258445021e15fc237896306fa136c0e58053041a1c0437d81d703b2197c3af876d048e16e42b584d707761534185830f10621cb22a1c6f90169136e2c886710ce61e443b687c0864f185434d857f083a1644444846f064e1e7c1c584db061e23dc2dc43278afe139c193882a8a7b0b0416182bf008a185430e869b0142250c1c5410f8b220a543b84053821e014a0e1c1c305f504561c28114840f14f404dc6790d82047c28c809a808f047c37782070c4e011a29ec6750cf2189c36088eb016d14d6105838910260bea008c0110412245c18680308a671674496844507020c7228cc44b021e24b435d85178ebe0d8a04dc46f111219c433986750f221d7c31380b7077a0d8c443809a8a2b0a4c17e877301a50a362e485a50519026e1a2831d01350d8e2ab881886bf16742cc859b053619ac34a432786be0d8c364409b87161a6434b867d0c16166428c408792161cac043870d013604640cfc285023e067c38483270e6204cc1c1c79905f10c9e20f8089023e14e417c86730cea19e431b875f0c4e1b0406a85350779067e142870d01a20a9c15687210b3a047c17c825b0ce219e438f87650cc21e44360822d113e1f940ad80950bae045c444826b0fd607841f380c1033e1c94319863510b6258c2b9409b810e1c3404d8119857e08fa04dc72b1216021c386828f0e62047c04d87090112107c09986b90d8a1aec3c8867b0ebe0bec08c83bd04160c2c19387c70e5a21a444083130aca0c72193c5070fdd04ce20f811f13262044354409b8e56242c043870d051e1cc408f83270836104c04d86b90d8a1e4433d82fb11fa082c29e88fa81371cac48580870e1a0a3c193841308220344398811f02661c94199872d01360424380867b05f60f9c39484470a29026e3958731023e16c413385330ce219b43c884b107ce1ca422383a107a61f4c23685db0136166428b83828a67047c17d820b09e6112c28ac54308d90cce386872b0e62047c11380510e36081417d86710cda1e442ed85150e5e0ccc29941338e56242c043870d051e0c9c2088731023e241434080518e56111c394844101a21cc4386811f00a21c841138287026608fe12d871e844f05843e740518b620144113823e864f0344398811f0b62199c35c86c50f2219ec17d81f9040a082c38d83270676042413384f30a7b112c29e43278e4a1a04193850702c21752340c4bd0e59199e08f864788d62044302c4470d5113ce08f889b05f623f41028666847f16941a885cb087a0d6c24084f3001208fc43f428f8d4a04bc12d87c70e5a1c2438f8089051e0afc39483e70e4a202408a86a306fa19ec3de81188a6b004c302431785f6082c4414227885e14d2043c90b0e56021c11341098e4a0f9c08b4087850a047c32387090112107c34888bd010e1c941f3872913260a3c36286bb0b0219ec31c875f021203541de868106d20c5a348c0890c4a189c31b875f0cea03541de82fd05f222b4454801306d208040754647854e0ab439082010b3a0ae434886710cea1e4432385d7022e14441f38725005e13040c784bb0e5a05a43c6c78d0e5d089e485872b04ba2184384841f0ffa1cc448382b1057e0ae438f87210b4a21d411b827d0e5606144c1808907ce1ca403e84470742264c147813f0d72155c113490791c21caa3fec0890d4a1f1c396828f0ffa1aa2430c90b0e5604bc3988861082226ac15882bf05721c7c39085a5099e08dc48380cb06a221d24d5c4110e62061438888e7098619c4392866d09721cbc47fc3330a6621d2199c32b066623fc39448618e56242c0c2812f13061cc447082b1057e0ae438f8721046e169445d890704f6032c43a84d386a2172c0dd843d02760d6c00484d310c1238639881850e22047c47384c30cf21c94360846b088e0d0a097c12f11c1242e12e87048c0b0ef423780b700c6221c1a2838b0062181434d47cf8a0e242a2ecc5a50f9d0c762eb831d0bb1)) (q (ReplayFast.packedGroup 6 0x9440b481550e120ae439080970e360a8c03d4097874200bc2c8857f036208040a4830b020e025c0a886f50fda135c2aa886482a3080433d8649115214b40228151029617c2083c8b704020b04017857f117e208408380850116055c2f8814b031e19143b684391276108c48e414988fe1f1424e84d7029216ec490818e838f1abc3c3865f0dfa06fe4d382448367078434641a5801e0fc44d1419f89761cba0c5c4d70fd905f6007815b87e61c120abc10b114105360a6873082ab044c2128691117905360a6870c80f701bc11b817d04a604944a0884b06b610cc0278509064204c406f807b0011053e09280de829b2174007413382ba2402098c06f01c6037402680c900110426084870c825b10a4219810f8a7e16b41ad4109849e1cc2083c11b005a208207cc1130ee903de45e80bd020d01e63b7807881cb10c42e2409b89f21d7424c408787220c8a040c423108901e62bf82970efd01de1d083ce80cf13e43ae87be80c310642de400f801e1caa029c3730045014608d860c808f1d943c8815b0c82175a008c0c901ee2584040804f0ae20ec429f400f84ba0ed4382811f00ce1ccc043814900ee011c386819f051e1cc400880790ce219d433c87910c4e1b0444483810c8e10440298051016e003c04d802d0c0a018204dc31d119e166422585eb120a1804018405389ae13842e589090e59014612e83b50e0a022c042811f00ce021c3998077008e1c340cf828f0e62004403c86790d82191c20886770c9e081404d870900a60e242a2846d0a26014442d872d029e17e2029c5cf04ba0ed4382808b010a047c03380870e6601dc023870d033e0a3c398801100f219c433c86c10c8e10441c088890f22026c384831d119e1664225885b120a17e4392814f06661cb2008c3b504ba019c3998705008e1c340438077033e0a3c398811f0e36014c07287210b3a004420884130836089c39680f90ce219d43c886270212228c18e40f98b3a1c3408f82fb11fa082c18e87010bfe197c05b800f0c7a227c11f4011823e146400840e580a60ed438d808704ba1c14033873300ee011c386819f051e1cc404d870904ce16940e380e50822104c20d84cf044e135c27b87c70e5a0d6c06580f90ce219cc3c8875f113a124c1e040f9823e226c17d88fd05360d7c1058669063a192c2fa86fb0a2611e430781310349039608f8519021e14d42794053876a1c6c043825d0e0a019c3998077008e1c340cf828f0e62026c08f8083010a022c07287210b3a014c208841308360edc1dc82270e5a000445986730d761bec18b4053823e14d402986710cf21e44360853280a7167408f892d088a112c29a808511fa18343178929018208cc09882710cca198c36086fb00a5039617783b5010e097438280670e6601dc023870d033e0a3c398809b0e1216940e380e50822133c27b80f906b5039603383b50e66021c12e870500ee011c386819f051e1cc404d87090b4a071c08f81490a6a039433c86c10c8d039613387090e0a047c39982ef05f613cc0fc80e5039e0d6c217812c8137047c044841f0266146435d85170021011e12e808700ce1ccc03b8705023e011c384809b055a0a141538151029601e439086710cea19e42ce86610f22189c36087d30bae045c1658889029a200c385414d810a24a42f7861b04d609b411681df0315026e2e780670e660974382808700ee011c3848185025e1cc438884c30972239c392872f0ce2241c336841111fd011e0c280d10112107c36a8047013501de38282bf0e3e01dc05cc25b0e1901de15c872105860b0415f811f01720a1415382a50e121c6c044841f0d220544100814b0a2a1bbc05880771192252a05cc2bf0e3e0ae439082370b4a0ac413e827b0172053410081530e5a1a9439881550e1222ec06584d310b1055608f8089083e14520a6c2b105721c842d282bf0e3e047c38d862d0f5a1c243988089029a1b142ff818d016d0536261872513260d0a087c11f040d01e608f889b03660bea008c11f0a6a026c47e860b0c020bec496844500f21ae436286bb0f2217fc3af85d7016e00441de4079823e14d404d88fd10220e0418b87010bfe055c05b40678b9e01e4386841d0b220974382811f00ce24b4222844b0afe16c408740798b620bbc12e87050b22019c3b8898d119a15fc1f78709083a021c0a4818511c2099429c824300f226243964079883a164408f892d0896111c2bf8155029a01e42fc85f30be21a6c30f80a1092200ac017898f0ce619e43b686c10b7211bc273838a80cf0afc38f82c30582097438285b1010e052412d870d00ce263414b8709037e1cb415f871f05721c8420e85910afe173c4c4873110b20f9c39488b9074214ec26b86a10d9e127a0dfc2bf0572047c20e85910afe173c0aa814d00f217cc11a81bf11720e84223848f08d61b042b641bf8b220c9c03cc41d0afe02141d282a9037e1a7435080790de21b6c24785b8864f05340aa82bf05820b0c2c885f30c3e0284193449589fa127c40081d50037006c1914491829a055408f841d016a06fc31380850cea1af42f88947131d0c9e20e857f029a06fc494860d12de18943b684910b7106fe20e81be831725cc3064067823e10742bf80670cfe1bd4378867b0bfe1a8445489390552062c4a580b4837f202c312875f121a12541de40878b9e) (ReplayFast.packedGroup 6 0x45c03983e1023316940d985830e4e1cbc0ad88db0e6101ce00882b90e42045c15f82b10b9e07440d985a50e3e08dc08c8899086e10ac1e2807282330cd42e78283019d045e08c81c8814b0f7c052840e81f313ac26e8694817310641d1884e811b013c0a7401180221cca039c35b03e61b0a008c90b01f206fc00883e104b61cac2e787370b221c7c39482bf013a111c0ef87d2802306fc07c80b912160f84008872105160ae4395889b0ce21e4408b401187c20cd4008804501561c4c0398154808b11fc25481391186126c24e83c7047a0112039c0110e261644039807b088e1f4c38086ff0cbe195447c871e80f70f8439440738e7e12ec3a44045899a15ec2d7831e802308dc1f083350b2202ac2e782ef041611fc0bd84a90a220114039872b023e1c2439281d10e1a1ca43a284470e022454496888b0bfe0a144c684110e621a3c27e808300220652039c5910b9e044c14b82f90ce219cc3c8876d0bae01ec3a04045846e0f841da859104261cac08f87090e4a1c34394802f088e231438086ff0bfe1b0434780b508da020c0398093070e011430c808d00161f6c00442138e561ca42c88447118a1e843bc420b8e4a073e0cf870c837f0fac07c41bb813a06ea023c587008d06ee3b2866d039d03e60c581bf0172242c07c872105720a2c39385910ee21caa07cc20b0e4e00042c3871f000216142c185610afe16440dd80f90e56107408f87710e5e1ca4392870d131a1c2423f84fd00de1ddc3e28165061600241dd80a30d46020c2ff880284171c9c0ad80010ba2160c2b0857f0e62082c179872f0e56263420e893109fa1aec34f87c484170004243872a840f1c9c0e8800083c3140c2a940b98e6602e439641cf87aa194205cc1cf121621ec1f085cf0e52074405c871f057e02741f5872b088e1c3c0efc4890f1223e20eec7290e3e1cac15f809d0455073e0c581c98e5a1c940e3c4c10e19062e0c58726837f173c0d983e503a1058e04e876502c6267412241bb82b61cc20d9c0010e4d0696240896c832b11fc432849902f61fea0c8c5390425062e0008587047d05f632b806482c7161c3b287911196194203fc07f10f1056e00085870e3e02e400085cf107e0742051c0a3075d005e1ab80168243048429a41558e721c0a00bc055002d041e1518106826716344b24131882a0e9a096c2a30261043e151812c80ef162403b409b846e1f72043c2a3021d01ee14b86ac80cf231c12440658226022405840318236082c17d400f811600c405a4001801e01ec0008065010e026c0998066829306542a941338e5e05740c888d2813705f4007807b0002021c12d83e500ca1ccc394872f0e3e15fc2c8809d0d960afc4c6815d11a606cc0c886eb03162192043c0650002003c2e783b510e61cbc19d8132810316bc00487c90ed101d6283875d0f850196250807b0002123400785cf076a01d429c80651126026c3ae8163027a0fc41914065801e21cc007807b000201d439983f30e0a096c38f82bf01f21c241f28729076a0cec0328285131a086c0b0849480eb01ec007807507ca096c39480f70e621c7c15f809d01021c840438862820f127c0dd8319021d01d60078873001e0f9403a409785a6126a03ac17d034a1ca438984a10e661c7c2c888350f12215a000c72d0b02003c000807b029221cc04b83f304b60f94382871f0e520afc04e83a102a21c24097814d050a1c842ce822d0fca041c111865908f6113422786630ebe09ac3d58075011617ba0a8c113011223743d54097801e01ec0ad85810e621cbc12d83e50e3e057439482bf013a0e8404087210b3a025a040c14d01021c2410281130112070a0a4c00f000205f4439800f00f60f9412d871f0e52027441a86af0d4e197c3af87e50f561c840448150820f08b44b2408193360522000c72d0e6605540e4800f00f6096c397871f057e05f42c885810a7206141f283f10e521c9419a83a1013a0c3c0e3866f089a113c040810703661a7436387ab0776021404584230b6e22bc24b8965045e00020d9c7650f2206fa083c2bf0b22041c33886730eca1e443b68439048a175c4a484230365041e15f85910fea0be40ee81068393003c1f88144834b096c03d41558e6205543964051821601420aac00f097a21ca07bc2630e0901ee386800f07e205f4007807b0b9e0ed44d2872502aa04cc39887110e5e03dc1428157050e06943e687a481ef1bdc07b81510e410696218850b0b9902f645e80bd0f05055e142814d132a05220aac6a509f20f943ae833509361264010832306b20e4411485530ca607240bd816682931c6c13385a503da0a344bd84f702910546384814d886a17620a4c42706b501ee03d8732827b0d6411441078236083206fc0c901bd01ee03d870c812f08b43f289650cb611d437e82e90951020604e82bf0b2204f44ac81dd04061bac2fb87650c7e1944122822f02e9019615f85910afe20d435786a70f0e19ec3b686fd05ee0be43f6867f1052175c28d8065098e0202043c78b0fc901ee00783f1029a05f40d280ab001e021c1428297119a2634384815d05de0994392887108fe01ec256408781560bbc132800f07ca0cd40bd87290e4a16442bf800f076a269423f84a9095a144404b85d70e021bec33d876d121e0bdc3f6871b03f2135c3bb85530f8a0594043409784aa)))) (q (q (ReplayFast.packedGroup 6 0x1cc400f828b0b2e0ad415b82c70b7a1bd437886f30cf617fc35086c11272120c15481db1022252c301800f1015007e035872901ce1cc4395841d023e010c39080a3050a0a740eb82970e121c841588237050a09f406285b1131a0b7402d80cb109a0d6c1ae80490192214c004811f04861b1435d85ff003e028404180530e1a130c392838f063600d40784053809200cc02940a18afe10743af82a91016220448680a109b20b5200fc98d0e420ac411b828504fa031416e805b009203244298009019621341ad80ef003e02d4041802500a61c340178725071e0c6c078c0170045014e368815f00a62002051c06b0e52039c398872b083a047c0218001014603c408382fd0ce61db40b18061126d028e20e811f126605ec36286bb0106022433d876d0e1224e43a785bf014607e4388871b00e6135c0d4896a81cf01ac395841d023e010c2bf82b10bce17943e5844108b6148c1ad80e70516165c3cb40e7872a0ac402185e7088201ac39585b10e4208dc0738285052e263414e827d0e1201bc28189250192005c00440e792661aec3b686c50cf6107449c85bf03f2135c2a9407f8d6a01fc413401f81ce03f200ac5b1050a0a5c466898d053a1c242d5823705ba1a24426806f009222ec4a0812506b600242198393025a007c00a837b038201c2035c04300d605942b7873107e2057412d87250e1a1d1c0cf406b80d6010c0c4c73102cb0fc412d8980820f096c388406b8562018e2f2894f0a4614941ad872f07e21c9403184fb1331018e2f285250e5e07bc25d870c8087010c159871e808715fc2d882b100021c842d580630e3e0aec15e8189050a0bc41798297052a263442987090e5622ec20e8009001605942b3855d0aca164c2ca85b303161cc43da846f0d721b1435d86bf0eca1d7c486864f0776151428885e9088217f4394845b00860d743ca831306b61c9439684f511aa041a021c79f0bd60d5430386d30086147c03584a31169062e2f385e50882148c29485fd0e52116c22f835b00b60d7442441658b62263414b87090b560a1442988bb00120134395871f03161cc420e85ab0afe179c2f2844112661aec3b685b909ae137c396816503aa074c43281eb035614c20c5c5b1131a0a5c384804d083a0a142bf85e70bca110429185290a4a24cc2fe872f0d761ca43b6845b08be16e41ad805b0a9a135c1ca872d036612d4386418980c61c7c15e82bb0e4216ac15881890b2a164c0ef87310b2a164c2bf872b023e10743da846f0d8a1aec33d876d02aa062a0efc5e70bca14a4220872b023e107449985fd0d761ca43b6843908be16fc02d83671091077622088de8313018c39085ab056215fc395811f083a053e3e8879680c7053c39085ab0afe16c415880630ace15742b281dd050a0bc41798297131a16cc2da87090e3e214c45d862105760af400487290bce1794005809d0882144433786af0d4e1aac2ff865f0ebe193c05a824b077615140c4834712ad077638f85950b26157415882bb057a07720c5c5950b26062a0eec57f0c421ca42f3809d088217740e486af02aa246c33d867d03b9018e0a787210b5615fc2d882b103be0a1417882f3052e2634384871f10a6188445d82bb057a002439485e70bca002c02683a1013a163422084590a22177443586af0d4e1aac2ff865f0c9e02d409a860d00ba018c02d854503e207ac3f141359252231c09a861283bf053c390871f05620aec15e85ab0afe18842f38441039224640aa80610b761ca433786af0cf619f436f81dd80a20bf20a7c7210b56053c2c985950e620ac42f2894f0a461c7c0ef82b105760af40ee879e83bf0d741ad41b3842a154a0a7c721029e077c15d871e829f16ac15882f3052e0a5439887090e3e18840d9812911be1ca42f2894f08820e8404e858d0a460d6c4358433029d077e0ef82bd0e3d077e39882ef0156099415887210b5615fc00081df0b76135c0f7c5e708b206cc10a86dc83bf0ac431085e70882072416881dd80ba06ca0e4c6eb0cda22420d1c0c1034609ba0dfc12508661daa0d9c5e70bca11643d9418b8f3e246c45341358abe04d4125417b8f621aec49841638eda01842bf85bd0b7e10e42c983670be901862bf806082ab108c1ec40618b2a01820a7c0830e1204b438d40818b5e032c03785750af202044a08281009a07bc0a7413d852e1cca00dc2850e1a263427e816104360754423837500350466477849a822f106445540e9811223a2008c09d088e0042000c00107ce00041f68116817b19c433987650eda1f8432840738e120a8c38d40118912194416f88f8800302f41f0800100e6004448580e902321c8412d87290e56219c38f41198b4a046412d88c10e12077414982850f5a1c6a08cc335019e1c94398825b0e521cac08f8447120a1ae40b1871e81d30fac05ec18b00031c3409e83e1039204f41e680730022242c05582ef02321c94390898307ca1a94142826504861c9c2ce802f0002158c395811f1136244c05e86710cf21984360826b111203a209ec0730022242c0e4870d066a173c0e8800102f61c9c0aa813d12d21fdc1e4831f0b46226209ec4f9027a17143b083c90fe104f62b785a10b4604f41ad41558e62055439241958ea61c220bdc3eb022d056e215835a82ab1ca43958447023e222a08bc5cf040d01ce00882b90e42) (q (ReplayFast.packedGroup 6 0xe142a2851111d9029601487090e62041c030872b00022034177812f054e1c84052842f0b860d6c29188b10bca040c3ad82eb08c207a41f3839b0a9d029638f822d00021cc408f880d001602ac3dc84ef06b6029c2928903014a1d9c39440a792ba178c3948441044502961d6845b014901863848029014e01840c4405180a21cba030c43500c21ee2053c0290e12053421a87b9000225e4156880d014e14e410287210e3e08b400582ef07ca0fc43948223103a110408285e708e61d6c1b7839c814f10d43dc873100c3041c277835b08aa1e142948547024a11ca021c58d037500a639980290086014e005872b023e1dc417c858f0b2e19e439086c105c22552021c02900860622028c1450e59010e0ae871501dd00a6028805307e200a2018c525095e12ac1ee87de80530bbc035871f08c615fc00587250e620f94394809d0062042c17c89130ce219cc01487650eda194448c815500c2029a018c57f000203a408d80310ce219cc336876d0cde24640aa80610bea1acc22840318afe002c000893f05ee185402186b7039211442ca803081d3163404e800b05f2244c3388341037501ae0ae892f0a4a1d1c13f84af0eae15bc0bc87d5127a0baa028c05107e2014a028c05100a60f9438f80b90afe002c392872f0e621ca441a82f905ee1a9c085876d0085014602880538e3e1cac025c06b009501461f2800b00021c7c23187090e4a1cbc39484bb00a21c3439085ab00c60b8c3ea812500a617843ab40b98ce219b4392872f106a1ca2028c58d0afe0142053c231045e1d62051c525106e24ba028c597074202741168249044604cc32c86630ebe09a4028826a80ff081427282f70ce219cc3b2876d00fb2514328405380a601de214876a80a30fec07684c9026e1144358892906c900c6035800b0dea014433d803080d7002c08f877105f2159c40d4051813a002c00086eb0dea1d9433d8651048a0be417b822f02160764028861512521adc05c84508097002c000804a80a7178c291835b0866225a025c11f083a1dc417c85670aba165433886730cf21d940b186c104921acc499809908a5010e0aa80611235002e000800b0e6900ae2f387af005603a403e8101054a1ad40538007035d00ae2f387af046e2444074825b00860a9405181af094e01fa007c04b01ae014a005c001001e20340058285056203a200fc8f101ce1eba005c01f001e01ac38f8001101a0e8415885e7088203c4395811f04b600ac3848089007e1edc005872f01261624435403f8e221e4c49c400b8056007c00783b5079a01ac38f80f104b61c34395811f0562000440685e70f5e0bbc3db8523014615dc11c823b046e0024390800b056a00fc28084ff055e0d6c1fe85c8807f0ac43db872f0e561c2420f80890bce11041d083b50b8e1ee41578401087e06c41ae803f0d461abc43480770f8e21f4392403f8bfe18e408880ea8057007c007806b0e3e03c412d870d0e56047c1588001101a179c22083a101a2050c09f82090986208417e802b0ce219cc33a86790cda193431386c10bba0f44405836108d6162419784110d0617642e485c50c1224a439082ad09ae066c01f413f8f5e203409f414381a2007c007806b0e3e03c412d870d0e56047c1588001101a179c220814304120bf433986750cf2193431386c1004e0d84235846d0822104c1c485d90b92171439082ad09ae0ad40de814b1191050e38682b10f5e04fe39887b70a461cbc083835b085e171425a8892820f13fc21e87b881fb1d7408c40f1801e0ac4035871f01e20622073c97d01cd028e2f380a304ad03c63db80ef87e2096c105406b803e003c15882b30e4203bc395809d0b1a000440685e7088221b40448709054e1764217806a81df0274000880d0bce110433786af0bfe019438482a7042103a62f285c9080225ec073c8390b8d034e26881f10a61028e0fa81810087001c0a1857b080a0eca00fc729001e010c00f82b30e3e028612d8190803f0ac4000880d05661c7c13382ef0e621f2c2f385e508b6148c1ad84ff12fa1ee421e801f055d01a61d183be801f003c399404380d2003c02187290e420ac400787330c421cac2f3844108b601ac153899b0e121e4c3a7406b92fa171c421835a80d301a4035873080e7107c069406b801e010c158872907ce179412d87250a4a073a034c7310562003c02182ef0e52179c2f2845b08be14a429180ab0e660d6c02d84ff072a06cc13240438b3e16ac39e400f80021cd42d8800f0b56262c2d385a90b1e01ac02182430afe1cac390835b023e107415a82b706ba1e5c2de86eb0dea1bc437986610cf617fc35086c1055211bc17e807300d20e843f384430ae6183448f8291125218cc0d14073823e000417e80690ae6182c4a586b30d2e02c405a8453011622dc1a2838b058e1df2007c06b0afe0ac4395811f083a003c1458597029d003e035872b001e0f3402182b10e4208dc03980a1050a0a5c13e8709019603143a140a18e62107408f857f04b61c4438689390f36130c33984e309be13643b687b108720184045861080e7010c390806b0e56003c1d0857f0562179c2f284410a4a24cc074872f0d721b142c4866d0cf61774049825b0e1a04fc14281fb00e5012e02586d103520dbc10e401f872a08840f0400f80d61cac20e811f0e52010c121857f01ce) (ReplayFast.packedGroup 6 0x17f401484490116009c3b28043048a019c341860d02e60cba013c11f0156188c33880b5004e072a01cc58d013a004c398813d0e1215fc4c6898b050a002c055872500721cac08f841d102204842fe80290d721b14224808b0eca19ec03380b9039500e603785ab007200fc020800902be0134107804b0432016c3ea87d68097057c026820f024a07340ea81ab0a1a0dbc219821d08e6116402d40418b56032408788bb010e0b8c046403f80de058404b848106b610cc0278693041e002409280de8073115421480810a6d00de38f873107ca1cac385800b083a048408f80130e1a04f4384898d13160a1405588110d721b1435d86bd0eca19ec2ff8687039607e40ff8037048a02d40b480250f461a0201bc76d070a10741e6806f0afe024c04c85f70c2a1a1425b8331006e00240d484d7121a16e405785930b2a0d2c1868694806f1d7c20e83af006e020c0b088070e5900de2d588bb075e1f5404186d909ae2432013c1ff0ef9006e3998013131616ac09e898d050a1c24037801b046e0b8414e86891096250445d835b00120e5428180171249006e17780ab004e1cac20e82650e56047c38f8013131a262c09e870900de16ac1da80ab0436006c39483f70bfa11042f185e70a5214943ea8183067200dc1cb80eb0f46065c1a9815f0651006e009898d0436262c1f3801b0a4a17ec4ae897506b5006e1da8013030a006c028403389661cba018c03302be008a013c013027a1c244c585ab05de0fc4031806b0e4a009c0e740298e3a20ea009c00100261cd2013c7d502520e6417182e503661d5c26685e1037e01dc1ad4013800200a4044811301a2002c1da82ef0156019409580310026009c0308733101a096c395841f0e5200fc38880410742110417a85e70ce619d433c82e70c6e1d7c31386c101aa0ef443480b708de00e418587c7004a0df403887c50a0e015a020c0270062096c084402780ca1cac020833b00ca00c405583b50026014c014841f04b60004044811300161ca4386873307422034015872100960bd433886730cea198431b875f0c4e01cc06a80bb077a0d8c43486ef004e02fc1b481a0809707e4100871b0a0217142a585530a460db41cb835b05ce1002020c06501560ed41fb80138062019401481130016096c1f3872b00a61ccc00982f50cea189c0534013883e0f9c0448113009618dc3af80d5077a1c94386805f00260da4187820103fa0104396871b0c0e267c076404b87ce1c9431288bd0e1900c603280290112044c00580310e560be433a86270e52071438f403180f2019400080290226002c025880d07ce00c4395841f0e620be446b8678806300c429280a3032625744c28975090a0d6a03cc065005201e437280a480f301e4032802907ce1cac392841f0226002c3988383102101e603c86e500ca00a4052c71f0e56107c044800b0e561ca404e80a1838a05f4312855b12a101e617780ab04ca00041f3804b101a0cdc032802901a20ed4392872f0e3e1cac2c5807913322344052843e80f3002c22d83ad01420f7c2ad8078814b13e43dd836d0292127a050c45b075a02841ef8869012603a2025c0650e3e1cac025873280cb0194052818902ba1c5203ac6250ebe01d2052c0a507e2033a05cc1ff0c19029642f80650052096c1f880a50e4a022438688bd0c4a1d7c3d5872c814f1c3445e8724814b0fc442f8065076a029427c850501f9029612d80290e1a1c9445e86250ebe01d425d875080eb02242bf894c80cb00a41f8807507ca0cd4394871f00160274077806511a6188c0b4824c80eb0fc405380a50052044c1f280750e3e002c05c871105e901d6394871f0226002c05c80ef05ea1cc403a82050e35029e00080a5101a00a41da82ef07e2039405380f109f203f2078c7290e3e03be04e872502a21cb2052c02907ca1ccc39480a50e3d018621282f900c2145c33940ed8e4202ec30540eb872e154a074c78100c9039631084570f0a07dc458882f014e039417583e301fe0cdc3a583de81cb029c22b88b10c420d6c21383ad081e09cc2e440a789fe0392052c3a1013a0cf2050c00b073e15ac1ef8079812605f2030c07905f100ae170802a80531c240008029101a002c030872b023e029405382f90ce219e4360838101d2104421e842f024211ac1ad8441098a178c2f3851101ce14ac17082ad0e5e1c8410280a10e52096c48f870d033205bc0f240e980c21cac05280a70016047c17c86750cf21b041c086270e120004014880d0b921ee42ec82ad0e420284394825b0e1a009c43a820509ae047c17c86730c9a19c41a883f909721cbc23f80e90a22051c1c481bd031a052c0c38913119206640f240e98bca094c25540a7814a0184395811f0e1200a40058731020e096c0ca812f0e1a0a9c100872105ea19e436080a7082210bc1ad88b1088211a41be87f8814f1cc412d870d0016080417a86750c4e009c339864d0ce219b4000880d0f72135c44984c102a612d439281b90e5e0f9c0cd81990f6e149438a872905ce178c19583a100ba110446483d0814b0184395811f0e120004014880d00161c7c05282f90ce219dc33c87650c9e1b041c080a7082210f42178121102211ac1ad8725088213141f385e30e5214ac04e891f0e5e05cc12240a78e3e047c2e487b90bb20ab426b8721040a207439483e70e4a))) (q (q (ReplayFast.packedGroup 6 0x101a04fc40b081a15ea04dc04d0aa1009e2c580268053163401440118b1a004204bc463087d024e23183f6811f118c1cd408d88c6118202cc4710e55015602c8055080501be1848977024500361f6800c808f0b24023406380de018a03cc03f04b201e202bc07d007e015c24d808983ce1ea203ec03f00f9021e02085e4810706140044005800a001c3664081807e127203fc4a101a500ce019872e80fb1c5c3974045808a1cba023c0470e5d01ee46d872e80f304e439740778ca61cba03ac6e70e5d01ce3e2872e80e320b4397406f8e2a1cba036c4ab0e5d01ae2fd872e80cb1a2c3974063925e1cba030c9690e5d017e112872e80bb20cc397405b91861cba02bc8410e5d014e432872e80a31b84397404f907a1cba026c5270e5d012e297872e809314843974043895a1cba020c5250e5d00fe23f872e80730b5c2d585e4806f04744d440358b4a0a842e440338a4a0b62013c47702e2009a016c02d023a02d2018c08b0ef500a61d0809d0026188c31287650ebe092c2ad8868804f185c32f824a804b01d40094023883a15fc2c38591088e0e84008809d0bfa19bc16782cd023a1abc353860d0cbe1d7c40f801f811604d200ac2a10fb1004e04481c4801b0f8419a40098e1a0024006801f00261c8412d85cf13221c241f0871f0e5208b415986510eca19c440740138b3e0a940f6897d0b9213dc0ad40098e1a096c004400f89521cba004c01f00121c841f0898b004900260118083003e003405585ab0e3e1ccc1f0872900121c2414b800f05620fac39584210025003e38f83eb001e1caa009c0bd0a39003e2108729022616341f68725066a003c39885e704fe1104397846b065a005435c400f852e108408985c110221b1433d854105f900262d5806f0546004c17287d501520864024800f039a057c1d58008801f0a8c0d58275085a003a011c01f0e66008c01382b100160b8c172871f00b601741f08729002e02742c6811f038602c431187650cda06ec328809f048a08bc0ec85f70c7e12940ba4023803e008c013c721119a0f84012c3eb0e3e1cac39482b3045a047c3b34023803e00340d885ab0e3e0f8439480130e12044c14b83eb0e56071421086230c4a189c3b2866d0c6e1db433a86bd013e03542df851d05fa105c02f82bb0dbe0832009c06f054622ec011802500260024096815f009a083c070827701ea0732012c06f054622ec21680090356057c0268279039a083c0628854804701bc15188bb011d0036386825b0019005604e866d008607741eb400d802a00340118025003e265c38f871b0226167c10283ed12be1d3c33c87250d820e14408890511da104422085110b8a237c0134023801a0054384871f0052007c39883ed066a00c4089859f0e52163404e87250e5a008c31180b5006612cc3978525095e178c0b48441048a197432a834107ad00ce15887b70065008e392809d066a1d94336803500460914292874c806b163415888df0f6e110449a872e80631cc4015c8770b9e13e400d84670e3100a61f0801e804b1c2400ac70d04b61c6c005800d0b9e009400a871e804b0a143ce8726802b003400f81770e42167c21d8177005208b415985c505de1c341f5872b023e0f84394809d0ca2207432e81f9040a18ac39880b1016a0fb408384ef010600941ad83cb07520c9400a8003000a0084120819711b207d424582eb0f6d00a62cf85c5091a224c10283eb07c21cac3718728804f135c40a401b8b3e2262006c71f0e36006c4c68733023e003417c86710ce61d943b6801f004e0f84265872d0e5213a403e4027823e0be43388765004e156c328807a804f0f84013872900fe1cc2013c11f05f219c41f683351066008e39487250e5e0cb4021400d803e0f84394800d0ab202742c6811f07da237c392844107a61abc33685ff0d7202d41a4846c801b02742c682b30e4216ac158800d00461cc401386710ce619dc27282050cda1db432785bb0aca0f4c22084650e75003604e858d05661c842d582bd05760ac408f83ed11be17942208525001a24ec2c687250e5e0cb409883d70d5e19b433d86b906c20562006c11f0dd61bd4379866d0cf617fc36083d7127202c405a846d0406003419f877c804f008c39880d90ce5008e3a78730803f002c393401b8016005e4af8726801700040058734802b11740634013802a1c32007c0e100da0372005c00f0026005c00f80230002203400982850b92104400583b5015600ac00d83f10e561c7c3848729013a02242c680a0803f004c00f802385121c8200fc3e7003700044068013050a055c39587250e120a4c38d87ad0f4a1cc408a872c802f003c000880d00260a142e48211085e005c1f3801f01ce1bb200bc00f0002203400982850b9210bc2e3888f001e004c1428001101a17242178211025e1cac07387250e361cc408f8385040a23b200ac06f117609ec4a0827d0012069c0d5835b018a013402d821903520dbc1b9821d01ae00c2007c7330026262c2d5813d131a006c142800b015615fc398870900de009c11b82e1053a1a2404d8015109622ec4a0827d00921cac1ad8009083a003c38687110986072c3928673071e0c6c01a875f002e008c1f3808310761ca2013c2ef0156009c0c28264804f1c7c398857f00161c3401b8729013a163401c833b07e21cac08f841d0242) (ReplayFast.packedGroup 6 0x1c8c01f821f0e3602ac2dc85bd09ae0a1414c805300e604643848003004201ac1b883750122013405240178afe00bc321869d0dd600c42dc85bd09ae137427581b5036e01cc0c7830b02d6029a00ac59d002a011c3754007800e01ea00ac41d0afe03ec2de4013800a1cd4000872304b202ac386800d0e3e002419d83cd09760cd4049804510ce1c82006c0050e6a00043918259001221bc00687288023001439a80090002009c391400b800a1cd400087230036002426080050e6a002400580110c5218ec312876d005e06141da824306761cb40098387098612ec398807506560d2c185807300c2135c3998591083a15fc2dc40138e5a001439a800900160044312875f0c461e4439080010e4600540098311006225c420880350e65004e00287350e42002c00480110c461e4439680150c4a1d7c31380010e46005c00983a5103e1ccc26182a10b4a028a00bc5870492091401e80670ab608c4117816d01e621a444085f10c62030a00ac587011602140098249048a06b42b381690ec61e3422585de8027161c167888d0ec6249a008c02f0b0e00b405988a5011602143b18245016a092a005c721001621bc394400b800a1cd4000872300160024121825f0e1a01dc438400b8012001439a80010e46111c011866f0e661abc33682a1006a17fc35c841100261c1c384812f0e610026002873500021c8c392801707da0f9c4ad87050e4e1ca422380090e5a007c38f8023013a19bc39986af0bfe197c00987e50e121c8401a87a700290026002873500021c8c04380050e6a000439180090e66009439283ed0e4e256c2c7800b0b32166c2c083e70e520e8422380170e0a027433786af0d4e19b42ff875f0d720eec189867d002200dc446402580121ccc39283ed0e4e16041f387290742256c0028735088e074400b870500021c8c00f871f013a19bc35786a70cda1e1c2ff865f0ebe1ae437e88690e120aac097873100222214462803703c60b3c44685130c2a1e7c42d80a900d20c5409a401f800a1cd400086e880131c941f3872907da1c9c00b870512b6001439a80010e46008c0434005800a1c1400b80090e62098c4bf401787ea1c92007c2610e09002e208841f012a1722002c00b000a021a006c25f00ee1c32002c00512b61c94005800d0976006a006c00b000a090c4ad872512be0124004873104be01d43404005802e1c941f683e70e4e1ca41d0802b00661c7c04e858d000a0cac1a683c30d5e1a9c33685ff0cbe1d7c3b686b9016e1c34006896f0b1e16ac2cf87210e66227c3ff857f103e007c306400d8e3e163404e83a100160024398870d002625bc38480250bce110425f872d004a00fc24c84d7001a1ccc2bf841d103e16e449882a90116159c08682ec801b0aac472840106a1001638f87270e4a002c028803904be00fc006800f0086016c025831902d200141ad81410eaa00a404f857b01421c241ff85e702460bfc06e403980160024398872d04be1b5a019c259001500ae00b872507ce0fb4005825f0e52162439383a100160024386803300fe096438f809d02e200a4384802b0e4216ac16b829f00aa09e42f38409011900ae0048731045a092c32c84b10e5a00ac399859f12cd00ce38687290e4e13c400580390e421c342c483a10156096438f809d02e208b412586590cba1954058802b08821e14399402b8eda1d7c2bf841d0b2e184c1dd85b908ea143a013c25f12fd003e12f800e804b0ac416b89530491005e00580170037097c38640178012261a007c0790101003601f800e8017002439887230016020c393870d07da2162004c0090e0a03dc1fa83e90e1a1c9425d80628013005c39180b7001600240068726802f097c12c870d0066006c3968017004a010402b895d11e5009612f870d002e0f9c4d0401784be1c3400b800d87da2684006401784c21c1412c871f0e5202742c6825f0e1a00cc00d872d002e1c9c049857f083a0e84012870900de1c842cb822d004e05c412586590cba198c3af86130c56195441d83bb055211d423e896f0162022c18585f30be2110c22484990c660b1406084fd01f609aa013c05d008201f41a6834f0aa20224040401b84c21c1400b82590e3e06142be84c10e4a0fb41f387270e520e8404e8065004a15bc2c785ab0b4e16a4384872106b608b41c68027008201c4027806d06ee0de410b8303060e02bc0bf40178e66006c01580170e66006c015800b0e4600ce0c2895b00921c9425d803280571ccc05d872507da0f9c393872900161c8c02f82590e3e05c401480b88037167c29c872d112600ac352801b0e4e002c39182ff06060aac2f384010aa601641b68096817702dc0e340b98e120aac09740b784be020c391408784b21c7a032c09d0742008c01287350e120b6c03787210b2e08b401380870602019205ac8c7111902c638283ed0cde1c9a057c00501c502a620983ba814f0eec1d283a30eb10036006806280ef06141e6833b0976257c03b40a39126171a04ac2ab0e11019e4638067048e02540b585ec80d712641b585488093256c4378334807700fc02481a50fe613b42d684d500d6000c09d87fa800f203400080cd0b4a203400088e30146168c2d0856f0b620d6c391849906e209842e683050075000e001800702cd029609180e2814716842d1831f0ade225424c40a1880a)) (q (ReplayFast.packedGroup 3 0x3c004870d0976004c39483e10e4e0024386802f000a1cd4000872300221cc412c800d0e3e0cec01f8075043e0cac1ed871b000e1ccc20e857f002a1644390803b002e1d94005809900061bd437886f30bfe1a1c35086c1100a00c4384801906160d2c1dd811700360e1c07c803d059a185200cc0050e6a0004391829f007e0044398800d00120cec040807309f60d6c06585af0af61f2400e801901b60c1c0938123011e026a00dc41d00621d942c8857f005e1e3c1a583bb015a0e1c1bf856908d600f416685d310a2067440b4003800a1cd4008873100261ca41f080090676001c39985910e4e15fc006841d0002) (ReplayFast.packedGroup 1 0x12001439a80010e46097c3868871000a1cd4000872304be001439a80010e46)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570206 : (runProg 6 (evenMask 217) (s1570206,get4 s1570206 0) p1570206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h26 h44 h52 h60 h64 h90 h122 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s1570206 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1193,(R u101 Z2310 101),Z3351⟩,⟨Z436,Z1498,(R u121 Z2519 121),Z3635⟩,⟨(R u71 Z749 71),(R u92 Z1637 92),Z2794,Z3886⟩,⟨(R Z966 u67 67),Z2025,(R u57 Z2954 57),(R Z966 u67 67)⟩⟩,⟨⟨(R u65 Z71 65),Z1224,Z2345,Z3430⟩,⟨(R Z519 u3 3),Z1530,Z2594,Z3710⟩,⟨Z778,Z1757,Z2833,(R (R Z4018 u26 26) u90 90)⟩,⟨Z1038,(R u57 Z2067 57),(R u121 Z3136 121),Z1038⟩⟩,⟨⟨(R Z270 u5 5),(R Z1282 u90 90),Z2382,Z3503⟩,⟨(R Z621 u5 5),Z1562,(R u52 Z2663 52),Z3762⟩,⟨(R u65 Z851 65),(R u52 Z1828 52),(R u52 Z2872 52),Z4140⟩,⟨Z1106,(R Z2141 u44 44),(R Z3184 u64 64),Z1106⟩⟩,⟨⟨(R u7 Z339 7),(R u124 (R u92 Z1439 92) 124),(R Z2430 u103 103),Z3589⟩,⟨Z703,Z1592,Z2766,Z3841⟩,⟨Z903,(R u37 Z1907 37),(R u57 Z2921 57),Z903⟩,⟨(R u7 Z1148 7),(R u124 (R u108 Z2252 108) 124),Z3257,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1200,(R u101 Z2317 101),Z3373⟩,⟨Z453,Z1503,(R u121 Z2532 121),Z3656⟩,⟨Z761,(R Z1656 u128 128),Z2798,(R (R Z3962 u26 26) u90 90)⟩,⟨(R u52 Z980 52),Z2031,(R u57 Z3013 57),(R u52 Z980 52)⟩⟩,⟨⟨Z156,Z1230,Z2359,Z3436⟩,⟨(R Z544 u67 67),Z1541,(R (R Z2641 u116 116) u123 123),Z3719⟩,⟨Z799,(R Z1763 u97 97),Z2841,(R (R Z4026 u26 26) u90 90)⟩,⟨Z1054,(R u121 Z2096 121),(R u121 Z3143 121),Z1054⟩⟩,⟨⟨Z287,(R Z1364 u28 28),Z2389,Z3515⟩,⟨Z631,Z1566,(R u37 Z2719 37),Z3778⟩,⟨Z864,(R u52 Z1837 52),(R (R Z2906 u116 116) u128 128),Z4148⟩,⟨Z1113,(R u108 Z2154 108),(R (R Z3207 u122 122) u128 128),Z1113⟩⟩,⟨⟨(R u7 Z344 7),Z1469,(R Z2457 u44 44),Z3602⟩,⟨(R u7 Z716 7),Z1598,Z2771,Z3868⟩,⟨Z917,(R u37 Z1912 37),(R u57 Z2926 57),Z917⟩,⟨(R u71 Z1163 71),(R u124 (R u108 Z2259 108) 124),(R Z3263 u123 123),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1210,Z2329,Z3386⟩,⟨(R Z490 u90 90),Z1510,(R u52 Z2554 52),Z3666⟩,⟨Z769,Z1727,Z2806,Z3987⟩,⟨(R u92 Z998 92),Z2051,(R u57 Z3106 57),(R u92 Z998 92)⟩⟩,⟨⟨(R Z164 u3 3),(R u57 Z1251 57),Z2369,Z3445⟩,⟨(R (R Z569 u28 28) u44 44),Z1553,(R u52 Z2648 52),Z3752⟩,⟨(R u1 Z817 1),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2855 u103 103),(R (R Z4030 u26 26) u90 90)⟩,⟨Z1076,(R u121 Z2109 121),Z3158,Z1076⟩⟩,⟨⟨(R Z296 u69 69),(R u92 Z1369 92),(R Z2406 u39 39),Z3545⟩,⟨Z652,Z1579,(R u101 Z2742 101),Z3823⟩,⟨Z876,(R u108 Z1853 108),(R (R Z2910 u116 116) u128 128),Z4160⟩,⟨Z1126,(R Z2192 u44 44),Z3230,Z1126⟩⟩,⟨⟨Z386,Z1473,(R u108 Z2462 108),Z3614⟩,⟨(R u7 Z725 7),Z1608,Z2783,Z3876⟩,⟨Z926,(R u101 Z1936 101),(R u121 Z2940 121),Z926⟩,⟨(R u71 Z1171 71),(R u124 (R u108 Z2266 108) 124),Z3322,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1220,Z2335,Z3415⟩,⟨Z499,Z1520,(R (R Z2588 u116 116) u122 122),Z3690⟩,⟨Z774,Z1750,Z2821,Z3997⟩,⟨Z1025,Z2057,(R u57 Z3116 57),Z1025⟩⟩,⟨⟨Z247,(R u121 Z1276 121),Z2373,Z3458⟩,⟨Z599,Z1557,(R u52 Z2654 52),Z3758⟩,⟨(R u65 Z840 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2859,Z4045⟩,⟨Z1098,Z2136,(R Z3179 u64 64),Z1098⟩⟩,⟨⟨(R u71 Z330 71),(R u124 (R u92 Z1427 92) 124),Z2418,Z3574⟩,⟨Z682,Z1586,Z2755,Z3830⟩,⟨Z891,(R u101 Z1892 101),(R u57 Z2917 57),Z891⟩,⟨(R u7 Z1135 7),(R u108 Z2197 108),(R Z3234 u64 64),(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z401 1),Z1494,(R u57 Z2493 57),Z3618⟩,⟨(R u71 Z739 71),(R (R Z1629 u28 28) u64 64),Z2790,Z3881⟩,⟨Z950,(R u101 Z1941 101),(R u121 Z2944 121),Z950⟩,⟨Z1182,Z2276,Z3327,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1196,(R u101 Z2311 101),Z3353⟩,⟨Z440,Z1499,(R u121 Z2523 121),Z3644⟩,⟨(R u71 Z751 71),(R u92 Z1643 92),Z2795,Z3940⟩,⟨(R Z969 u67 67),Z2026,(R u57 Z3010 57),(R Z969 u67 67)⟩⟩,⟨⟨Z87,Z1227,Z2346,Z3432⟩,⟨Z535,Z1534,(R u52 Z2601 52),Z3715⟩,⟨Z787,(R Z1760 u97 97),Z2834,(R (R Z4019 u26 26) u90 90)⟩,⟨Z1041,(R u57 Z2070 57),(R u121 Z3137 121),Z1041⟩⟩,⟨⟨(R Z272 u5 5),Z1341,Z2383,Z3508⟩,⟨(R Z624 u5 5),Z1563,(R u52 Z2666 52),Z3763⟩,⟨(R u65 Z853 65),(R u52 Z1830 52),(R u52 Z2878 52),Z4142⟩,⟨Z1107,(R Z2143 u44 44),Z3204,Z1107⟩⟩,⟨⟨(R u7 Z341 7),(R u124 (R u92 Z1440 92) 124),Z2435,Z3591⟩,⟨Z704,Z1594,Z2767,Z3854⟩,⟨Z906,(R u37 Z1908 37),(R u57 Z2922 57),Z906⟩,⟨(R u7 Z1149 7),(R u108 Z2254 108),(R (R Z3258 u123 123) u128 128),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨Z35,Z1202,(R u101 Z2320 101),Z3382⟩,⟨Z455,Z1504,(R Z2537 u97 97),Z3661⟩,⟨Z764,Z1712,Z2799,Z3978⟩,⟨Z982,(R Z2034 u39 39),(R u57 Z3014 57),Z982⟩⟩,⟨⟨Z158,Z1234,Z2361,Z3437⟩,⟨Z546,Z1542,(R (R Z2642 u116 116) u123 123),Z3721⟩,⟨Z807,Z1765,Z2843,(R (R Z4027 u26 26) u90 90)⟩,⟨Z1058,(R u121 Z2100 121),(R u121 Z3144 121),Z1058⟩⟩,⟨⟨Z289,(R Z1365 u28 28),Z2392,Z3522⟩,⟨Z635,Z1569,Z2722,Z3801⟩,⟨Z865,(R Z1840 u44 44),(R (R Z2907 u116 116) u128 128),Z4151⟩,⟨Z1121,(R Z2168 u122 122),(R Z3209 u122 122),Z1121⟩⟩,⟨⟨Z360,Z1470,(R (R Z2458 u44 44) u64 64),Z3604⟩,⟨(R u7 Z719 7),Z1600,Z2773,Z3873⟩,⟨Z919,(R u101 Z1932 101),(R u57 Z2928 57),Z919⟩,⟨(R u71 Z1165 71),(R u124 (R u108 Z2261 108) 124),Z3318,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1212,Z2330,Z3388⟩,⟨Z493,Z1514,(R u52 Z2557 52),Z3668⟩,⟨Z770,Z1729,Z2808,Z3991⟩,⟨(R u92 Z1001 92),Z2052,(R u57 Z3110 57),(R u92 Z1001 92)⟩⟩,⟨⟨Z179,(R u57 Z1253 57),Z2370,Z3446⟩,⟨(R (R Z570 u28 28) u44 44),Z1554,(R u52 Z2650 52),Z3754⟩,⟨(R u1 Z823 1),Z1799,(R Z2856 u103 103),(R (R Z4032 u26 26) u90 90)⟩,⟨Z1087,(R Z2112 u97 97),Z3167,Z1087⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u92 Z1372 92),(R Z2408 u39 39),Z3550⟩,⟨Z675,Z1581,(R u101 Z2745 101),Z3824⟩,⟨Z877,(R Z1867 u116 116),(R (R Z2911 u116 116) u128 128),Z877⟩,⟨Z1127,(R Z2193 u44 44),Z3231,Z1127⟩⟩,⟨⟨(R u1 Z389 1),Z1476,(R Z2485 u128 128),Z3615⟩,⟨Z728,Z1609,Z2784,Z3878⟩,⟨Z935,(R u101 Z1937 101),(R u121 Z2941 121),Z935⟩,⟨(R u71 Z1172 71),(R u124 (R u108 Z2268 108) 124),Z3323,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1221,Z2340,Z3424⟩,⟨Z500,(R Z1525 u26 26),(R (R Z2589 u116 116) u122 122),Z3696⟩,⟨Z775,Z1751,Z2824,(R (R Z3999 u26 26) u90 90)⟩,⟨Z1028,(R Z2059 u103 103),(R u57 Z3117 57),Z1028⟩⟩,⟨⟨Z261,(R u121 Z1277 121),Z2374,Z3463⟩,⟨Z602,Z1558,(R u52 Z2657 52),Z3759⟩,⟨(R u65 Z843 65),Z1818,Z2862,Z4049⟩,⟨Z1100,(R Z2138 u44 44),(R Z3180 u64 64),Z1100⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u124 (R u92 Z1429 92) 124),Z2420,Z3575⟩,⟨Z699,Z1588,Z2758,Z3833⟩,⟨Z894,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2918 57),Z894⟩,⟨(R u7 Z1137 7),(R u108 Z2198 108),(R Z3235 u64 64),(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z418 65),Z1495,(R u57 Z2497 57),Z3619⟩,⟨(R u71 Z742 71),(R (R Z1631 u28 28) u64 64),Z2791,Z3882⟩,⟨Z958,Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123),Z958⟩,⟨Z1184,(R u37 Z2291 37),Z3328,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1197,(R u101 Z2313 101),Z3359⟩,⟨Z444,Z1500,(R u121 Z2525 121),Z3645⟩,⟨Z758,(R u92 Z1644 92),Z2796,(R (R Z3942 u26 26) u90 90)⟩,⟨Z970,Z2028,(R u57 Z3011 57),Z970⟩⟩,⟨⟨Z141,Z1228,Z2348,Z3433⟩,⟨(R Z540 u67 67),Z1535,(R u52 Z2604 52),Z3716⟩,⟨Z788,(R Z1761 u97 97),Z2837,(R (R Z4022 u26 26) u90 90)⟩,⟨(R Z1044 u5 5),(R u57 Z2074 57),(R u121 Z3138 121),(R Z1044 u5 5)⟩⟩,⟨⟨Z284,(R Z1362 u28 28),Z2385,Z3509⟩,⟨Z628,Z1564,Z2700,Z3764⟩,⟨(R u65 Z856 65),Z1831,(R Z2883 u64 64),Z4145⟩,⟨Z1109,(R u108 Z2144 108),(R (R Z3205 u122 122) u128 128),Z1109⟩⟩,⟨⟨(R u7 Z342 7),(R u92 (R Z1441 u90 90) 92),Z2437,Z3595⟩,⟨Z705,Z1595,Z2768,Z3861⟩,⟨Z909,(R u37 Z1910 37),(R u57 Z2924 57),Z909⟩,⟨Z1151,(R u124 (R u108 Z2255 108) 124),(R (R Z3259 u123 123) u128 128),Z1151⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1205,(R u101 Z2322 101),Z3384⟩,⟨(R Z465 u26 26),Z1508,Z2541,Z3663⟩,⟨Z765,Z1723,Z2800,(R (R Z3981 u26 26) u90 90)⟩,⟨(R u52 Z986 52),Z2049,(R u57 Z3015 57),(R u52 Z986 52)⟩⟩,⟨⟨Z159,(R u57 Z1248 57),Z2362,Z3439⟩,⟨Z547,Z1546,(R (R Z2644 u116 116) u123 123),Z3722⟩,⟨Z809,Z1773,Z2845,(R (R Z4028 u26 26) u90 90)⟩,⟨Z1067,(R u121 Z2102 121),(R u121 Z3149 121),Z1067⟩⟩,⟨⟨Z290,(R Z1366 u28 28),Z2394,Z3528⟩,⟨Z644,Z1571,(R u101 Z2729 101),Z3803⟩,⟨Z868,(R u108 Z1846 108),(R Z2908 u116 116),Z4152⟩,⟨Z1123,Z2170,(R (R Z3210 u122 122) u128 128),Z1123⟩⟩,⟨⟨(R u71 Z362 71),Z1471,(R (R Z2460 u44 44) u64 64),Z3610⟩,⟨(R u7 Z720 7),Z1604,Z2780,Z3874⟩,⟨Z922,(R u101 Z1933 101),(R u57 Z2929 57),Z922⟩,⟨(R u71 Z1167 71),(R u124 (R u108 Z2263 108) 124),Z3319,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1215,Z2332,Z3390⟩,⟨Z496,Z1515,Z2560,Z3670⟩,⟨Z771,Z1732,Z2811,Z3992⟩,⟨(R u92 Z1007 92),Z2053,(R u57 Z3111 57),(R u92 Z1007 92)⟩⟩,⟨⟨Z180,(R Z1256 u26 26),Z2371,Z3449⟩,⟨(R (R Z571 u28 28) u44 44),Z1555,(R u52 Z2651 52),Z3756⟩,⟨(R u1 Z827 1),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2857 u103 103),(R (R Z4033 u26 26) u90 90)⟩,⟨Z1091,Z2117,Z3168,Z1091⟩⟩,⟨⟨(R u71 Z320 71),(R u92 Z1375 92),Z2411,Z3559⟩,⟨Z678,Z1582,Z2748,Z3825⟩,⟨Z880,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2914 57),Z880⟩,⟨Z1128,(R Z2194 u44 44),(R Z3232 u64 64),Z1128⟩⟩,⟨⟨(R u1 Z392 1),Z1487,Z2488,Z3616⟩,⟨(R u71 Z733 71),(R Z1627 u28 28),Z2786,Z3879⟩,⟨(R Z940 u3 3),(R u101 Z1938 101),(R u121 Z2942 121),(R Z940 u3 3)⟩,⟨(R u71 Z1174 71),(R u124 (R u108 Z2269 108) 124),Z3324,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1222,Z2341,Z3425⟩,⟨Z503,Z1528,(R (R Z2591 u116 116) u122 122),Z3707⟩,⟨Z776,Z1754,(R Z2829 u39 39),Z4001⟩,⟨Z1030,(R Z2060 u103 103),(R u57 Z3118 57),Z1030⟩⟩,⟨⟨Z264,(R u121 Z1279 121),Z2375,Z3495⟩,⟨Z605,Z1559,(R u52 Z2659 52),Z3760⟩,⟨(R u65 Z847 65),Z1819,(R u52 Z2866 52),Z4063⟩,⟨Z1102,(R Z2139 u44 44),(R Z3181 u64 64),Z1102⟩⟩,⟨⟨Z334,(R u124 (R u92 Z1430 92) 124),Z2424,Z3578⟩,⟨Z701,Z1590,Z2762,Z3835⟩,⟨Z897,Z1905,(R u57 Z2919 57),Z897⟩,⟨(R u7 Z1139 7),(R u108 Z2201 108),(R Z3236 u64 64),(R u7 Z1139 7)⟩⟩,⟨⟨(R u65 Z424 65),Z1496,(R u57 Z2503 57),Z3620⟩,⟨(R u71 Z745 71),(R (R Z1632 u28 28) u64 64),Z2792,Z3883⟩,⟨Z961,Z2011,(R u57 Z2951 57),Z961⟩,⟨Z1187,(R u101 Z2304 101),Z3333,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1199,(R u101 Z2316 101),Z3372⟩,⟨Z451,Z1502,(R u121 Z2529 121),Z3654⟩,⟨Z759,(R u92 Z1649 92),Z2797,Z3961⟩,⟨(R u52 Z974 52),Z2029,(R u57 Z3012 57),(R u52 Z974 52)⟩⟩,⟨⟨Z155,Z1229,Z2358,Z3434⟩,⟨(R Z541 u67 67),Z1536,Z2633,Z3718⟩,⟨Z798,(R Z1762 u97 97),Z2839,(R (R Z4025 u26 26) u90 90)⟩,⟨Z1051,(R u57 Z2076 57),(R u121 Z3142 121),Z1051⟩⟩,⟨⟨Z285,(R Z1363 u28 28),Z2388,Z3510⟩,⟨Z629,Z1565,(R u37 Z2703 37),Z3775⟩,⟨Z859,(R u52 Z1834 52),Z2888,Z4146⟩,⟨Z1112,(R u108 Z2145 108),(R (R Z3206 u122 122) u128 128),Z1112⟩⟩,⟨⟨(R u7 Z343 7),Z1447,(R (R Z2456 u44 44) u64 64),Z3599⟩,⟨(R u7 Z713 7),Z1597,Z2770,Z3866⟩,⟨(R Z911 u90 90),(R u37 Z1911 37),(R u57 Z2925 57),(R Z911 u90 90)⟩,⟨(R u71 Z1161 71),(R u124 (R u108 Z2257 108) 124),(R (R Z3260 u123 123) u128 128),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1209,Z2325,Z3385⟩,⟨Z484,Z1509,Z2548,Z3665⟩,⟨Z768,Z1726,Z2802,Z3982⟩,⟨(R Z991 u28 28),Z2050,Z3105,(R Z991 u28 28)⟩⟩,⟨⟨Z161,(R u57 Z1250 57),Z2365,Z3443⟩,⟨Z548,(R Z1547 u90 90),(R (R Z2645 u116 116) u123 123),Z3724⟩,⟨Z810,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2850,(R (R Z4029 u26 26) u90 90)⟩,⟨(R Z1072 u69 69),(R u121 Z2106 121),(R u121 Z3150 121),(R Z1072 u69 69)⟩⟩,⟨⟨Z293,(R u92 Z1368 92),Z2401,Z3536⟩,⟨(R Z647 u69 69),Z1572,(R u101 Z2736 101),Z3820⟩,⟨Z871,(R u108 Z1849 108),(R Z2909 u128 128),Z4157⟩,⟨Z1124,(R Z2191 u44 44),Z3211,Z1124⟩⟩,⟨⟨(R u71 Z368 71),Z1472,(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨(R u7 Z722 7),Z1606,Z2781,Z3875⟩,⟨Z924,(R u101 Z1934 101),(R u121 Z2939 121),Z924⟩,⟨(R u71 Z1169 71),(R u124 (R u108 Z2265 108) 124),Z3321,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1217,Z2333,Z3399⟩,⟨Z497,Z1516,Z2566,Z3689⟩,⟨Z772,(R Z1735 u33 33),Z2815,Z3994⟩,⟨(R Z1019 u116 116),Z2056,(R u57 Z3112 57),(R Z1019 u116 116)⟩⟩,⟨⟨Z186,(R u121 Z1274 121),Z2372,Z3452⟩,⟨(R (R Z572 u28 28) u44 44),Z1556,(R u52 Z2653 52),Z3757⟩,⟨(R u1 Z830 1),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2858 u103 103),Z4042⟩,⟨Z1094,Z2124,Z3178,Z1094⟩⟩,⟨⟨(R u71 Z321 71),(R Z1393 u123 123),Z2414,Z3572⟩,⟨Z679,Z1583,Z2753,Z3829⟩,⟨(R Z885 u26 26),(R u101 Z1891 101),(R u57 Z2915 57),(R Z885 u26 26)⟩,⟨Z1129,(R Z2195 u44 44),(R Z3233 u64 64),Z1129⟩⟩,⟨⟨(R u1 Z398 1),Z1490,(R u57 Z2490 57),Z3617⟩,⟨(R u71 Z736 71),(R (R Z1628 u28 28) u64 64),Z2788,Z3880⟩,⟨Z947,(R u101 Z1939 101),(R u121 Z2943 121),Z947⟩,⟨(R u71 Z1175 71),(R u108 Z2271 108),Z3325,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1223,Z2342,Z3427⟩,⟨Z512,Z1529,(R (R Z2593 u116 116) u122 122),Z3708⟩,⟨Z777,Z1755,(R Z2832 u39 39),(R (R Z4017 u26 26) u90 90)⟩,⟨Z1032,Z2064,(R u121 Z3132 121),Z1032⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1280 121),Z2377,Z3501⟩,⟨Z609,Z1560,(R u52 Z2660 52),Z3761⟩,⟨(R u65 Z849 65),Z1825,Z2869,Z4107⟩,⟨Z1103,(R Z2140 u44 44),(R Z3182 u64 64),Z1103⟩⟩,⟨⟨(R u7 Z337 7),(R u124 (R u92 Z1438 92) 124),Z2427,Z3579⟩,⟨Z702,Z1591,Z2764,Z3840⟩,⟨Z902,(R u37 Z1906 37),(R u57 Z2920 57),Z902⟩,⟨(R u7 Z1145 7),(R Z2222 u123 123),Z3237,(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z431 65),Z1497,(R u121 Z2516 121),Z3632⟩,⟨(R u71 Z748 71),(R u92 Z1633 92),Z2793,Z3885⟩,⟨(R Z964 u67 67),Z2022,(R u57 Z2952 57),(R Z964 u67 67)⟩,⟨Z1191,(R u101 Z2307 101),Z3339,Z1191⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570206 ok1570206)
